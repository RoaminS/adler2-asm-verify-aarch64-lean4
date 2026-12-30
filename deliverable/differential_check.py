#!/usr/bin/env python3
"""Check the exact AArch64 artifact, reciprocal arithmetic and native Rust FFI."""
import hashlib
import random
import re
import struct
import subprocess
import tempfile
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
BUILD = SRC / "aarch64_binary"
P = 65521
D = 22208

def require(ok, label):
    if not ok:
        raise ValueError(label)

def read_checked(file, digest):
    data = file.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, file.name)
    return data

def artifacts():
    archive = read_checked(BUILD / "libadler2_ffi.a",
        "42782ce18b0251008136bffccb64ff2c39aaaba65ad0fa05de1572f786986a49")
    leaf = read_checked(ROOT / "lean_project" / "Adler2Atoms.bin",
        "39247e44d14a66068f8ad278535b388cf27b0734ba8dfa734c5f3c8cd150893f")
    words = (0xb4000060, 0xb4000041, 0x14000000, 0x52800020, 0xd65f03c0)
    wrapper = struct.pack("<5I", *words)
    require(len(leaf) == 740 and len(wrapper) == 20, "atom size")
    # Match the entire relocatable ELF member and read its section table.
    start = archive.index(b"\x7fELF")
    obj = archive[start:start+2160]
    require(hashlib.sha256(obj).hexdigest() ==
            "df6cb9aa4e515d053d50b7934e969363d9ec0df5d31af13f67f6f33654a370f4", "ELF member")
    require(obj[4:6] == b"\x02\x01" and struct.unpack_from("<HH", obj, 16) == (1, 183),
            "expected AArch64 ELF64 LE relocatable object")
    offset, = struct.unpack_from("<Q", obj, 40)
    stride, count, names = struct.unpack_from("<HHH", obj, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", obj, offset+i*stride) for i in range(count)]
    def body(sh):
        return obj[sh[4]:sh[4]+sh[5]]
    strings = body(sections[names])
    index = {strings[sh[0]:].split(b"\0", 1)[0].decode(): i for i, sh in enumerate(sections)}
    w = index[".text.adler2_compute_slice"]
    f = index[".text._RNvCs3GHKI0D0HqD_6adler213adler32_slice"]
    require(body(sections[w]) == wrapper and body(sections[f]) == leaf, "atom bytes")
    rel, = [s for s in sections if s[1] == 4 and s[7] == w]
    pos, info, addend = struct.unpack("<QQq", body(rel))
    sym = body(sections[rel[6]])
    _, _, _, sec, val, _ = struct.unpack_from("<IBBHQQ", sym, 24*(info >> 32))
    require((pos, info & 0xffffffff, sec, val+addend) == (8, 282, f, 0), "JUMP26 target")
    asm = (BUILD / "adler2_aarch64.disasm.txt").read_text()
    raw = b"".join(struct.pack("<I", int(h, 16)) for h in
                   re.findall(r"^\s*[0-9a-f]+:\s+([0-9a-f]{8})\s", asm, re.M))
    require(raw == wrapper + leaf, "disassembly bytes")
    for marker in ("#0x8071", "#0x8007", "#0xfff1", "#0x16df", "#0x6c73",
                   "#0x54d7", "#0x2f37", "#0x2f, lsl #12", "#0xfd3", "orr\tw0, w8, w9, lsl #16"):
        require(marker in asm, marker)
    return words

def route(words, ptr, length):
    """Interpret only the wrapper's two forward CBZs and the injected NOP."""
    pc = 0
    while pc < 2:
        inst = words[pc]
        if inst == 0xd503201f:
            pc += 1
            continue
        require(inst >> 24 == 0xb4 and (inst & 31) < 2, "CBZ X register")
        delta = (inst >> 5) & 0x7ffff
        require(0 < delta < 4, "branch offset")
        pc += delta if (ptr, length)[inst & 31] == 0 else 1
    require(pc in (2, 3), "wrapper destination")
    return "return 1" if pc == 3 else "tail call"

def lowering(words, rng):
    def bar(x, m=0x80078071):
        q = (x*m) >> 47
        return q, x-q*P
    def div(x, m=0x2f3754d76c7316df):
        return (x*m) >> 76
    xs = [0, 1, P-1, P, P+1, 2*P-1, 2*P, 4294690200, 2**32-1]
    ys = [0, 4, D-4, D, D+4, 2*D, 2**32-4, 2**63-4]
    xs += [rng.getrandbits(32) for _ in range(4096)]
    ys += [rng.getrandbits(63) & ~3 for _ in range(4096)]
    for x in xs:
        require(bar(x) == divmod(x, P), ("Barrett", x))
    for y in ys:
        require(div(y) == y//D, ("Magic64", y))
    for p in (0, 65536):
        for n in (0, 9):
            require(route(words,p,n) == ("tail call" if p and n else "return 1"), "guard")
    expected = zlib.adler32(bytes([0,0,1,0])) >> 16
    require((8+0x2ffd3-2)%P == expected, "fold constant")
    bad = (0xd503201f,) + words[1:]
    caught = [bar(P,0x80078070)[1] != P%P, div(D,0x2f3754d76c7316de) != D//D,
              (8+0x2ffd2-2)%P != expected, route(bad,0,9) != route(words,0,9)]
    require(len(xs) >= 4096 and len(ys) >= 4096 and sum(caught) == 4, caught)
    print(f"ELF 740+20 bytes, Barrett {len(xs)}, Magic64 {len(ys)}, mutants {sum(caught)}/4")

DRIVER = r"""
use std::io::{self, Read};
fn main() {
    unsafe {
        assert_eq!(adler2_compute_slice(std::ptr::null(), 9), 1);
        assert_eq!(adler2_compute_slice(std::ptr::null(), 0), 1);
        assert_eq!(adler2_compute_slice(b"a".as_ptr(), 0), 1);
    }
    let mut bytes = vec![];
    io::stdin().read_to_end(&mut bytes).unwrap();
    let mut rest = bytes.as_slice();
    while !rest.is_empty() {
        let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        let (input, next) = rest[4..].split_at(n);
        println!("{}", unsafe { adler2_compute_slice(input.as_ptr(), n) });
        rest = next;
    }
}
"""

def native(rng):
    cases = [b"", b"a", b"ab", b"abc", b"Wikipedia", bytes([0,0,1,0])]
    cases += [b"\xff"*n for base in (D, 2*D, 3*D) for n in range(base-5,base+9)]
    cases += [rng.randbytes(rng.randrange(1025)) for _ in range(1024-len(cases))]
    payload = b"".join(struct.pack("<I",len(b))+b for b in cases)
    ffi = (SRC / "ffi_crate/src/lib.rs").read_text()
    # Use the original FFI function verbatim with the host's standard panic runtime.
    source = ffi[ffi.index("use core::slice;"):ffi.index("#[panic_handler]")]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp/"main.rs").write_text(source+DRIVER)
        cmd = ["rustc", "--edition=2021", "-O", "-Dwarnings"]
        subprocess.run(cmd+["--crate-type=rlib", "--crate-name=adler2",
                            str(SRC/"adler2/src/lib.rs"), "-o", "libadler2.rlib"], cwd=tmp, check=True)
        subprocess.run(cmd+["main.rs", "--extern", "adler2=libadler2.rlib", "-o", "driver"],
                       cwd=tmp, check=True)
        results = subprocess.check_output([str(tmp/"driver")], input=payload).splitlines()
    require(len(results) == len(cases) == 1024, "Rust response count")
    for i, (line, case) in enumerate(zip(results, cases)):
        require(int(line) == zlib.adler32(case), ("Rust", i, len(case)))
    require(int(results[4]) == 0x11e60398, "Wikipedia")
    print(f"Native Rust FFI {len(results)} vectors plus three guard checks")

if __name__ == "__main__":
    rng = random.Random(2026123006)
    lowering(artifacts(), rng)
    native(rng)
