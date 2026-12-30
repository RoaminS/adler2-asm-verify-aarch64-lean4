/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.VDec.Lift.FnSound
public import ProofLib.Arm64.VDec.Lift.FnCert
public import Adler2Atoms

/-!
# Decompiled `LowIR` + Translation Certificate for `adler32Slice` (`.text._RNvCs3GHKI0D0HqD_6adler213adler32_slice`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Adler32SliceDecomp

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VcAdler2Asm

private def adler32Slice_blkBytes_0 : List (BitVec 8) :=
  [0xf8#8, 0x5f#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xe8#8, 0xdb#8, 0x82#8, 0xd2#8, 0x29#8, 0xf0#8, 0x7e#8, 0x92#8, 0x03#8, 0xd8#8, 0x8a#8, 0x52#8, 0x68#8, 0x8e#8, 0xad#8, 0xf2#8, 0xe8#8, 0x9a#8, 0xca#8, 0xf2#8, 0xe8#8, 0xe6#8, 0xe5#8, 0xf2#8, 0x28#8, 0x7d#8, 0xc8#8, 0x9b#8, 0x08#8, 0xfd#8, 0x4c#8, 0xd3#8, 0x02#8, 0x7d#8, 0x03#8, 0x9b#8, 0x48#8, 0xfc#8, 0x46#8, 0xd3#8, 0x31#8, 0x01#8, 0x02#8, 0xcb#8, 0x1f#8, 0x6d#8, 0x05#8, 0xf1#8, 0x28#8, 0x04#8, 0x40#8, 0x92#8, 0x62#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def adler32Slice_blk_0 : FnMachBlock :=
  { startOff := 0,
    insts := [
      { inst := .stp .W64 (.gpr 24#5) (.gpr 23#5) (.PreIndex (.sp) 0xffffffffffffffd0#64) },
      { inst := .stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .moveWide .W64 .MOVZ (.gpr 8#5) 0x16df#16 0 },
      { inst := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 1#5) 0x7ffffffffffffffc#64 },
      { inst := .moveWide .W32 .MOVZ (.gpr 3#5) 0x56c0#16 0 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x6c73#16 16 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x54d7#16 32 },
      { inst := .moveWide .W64 .MOVK (.gpr 8#5) 0x2f37#16 48 },
      { inst := .dataProc3 .W64 .UMULH (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 12 63 },
      { inst := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 8#5) (.gpr 3#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 2#5) 6 63 },
      { inst := .addSubShift .W64 .SUB (.gpr 17#5) (.gpr 9#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 347#12 false },
      { inst := .logicalImm .W64 .AND (.gpr 8#5) (.gpr 1#5) 0x3#64 }
    ],
    term := some { inst := .bCond .CS 0x2c#64 } }

private def adler32Slice_blkBytes_1 : List (BitVec 8) :=
  [0xef#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0xea#8, 0x03#8, 0x1f#8, 0x2a#8, 0xec#8, 0x03#8, 0x1f#8, 0x2a#8, 0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0x42#8, 0x00#8, 0x00#8, 0x14#8]

@[expose] def adler32Slice_blk_1 : FnMachBlock :=
  { startOff := 68,
    insts := [
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := some { inst := .b 0x108#64 } }

private def adler32Slice_blkBytes_2 : List (BitVec 8) :=
  [0x25#8, 0x0e#8, 0x90#8, 0x52#8, 0xeb#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf0#8, 0x03#8, 0x1f#8, 0x2a#8, 0xef#8, 0x03#8, 0x1f#8, 0x2a#8, 0xea#8, 0x03#8, 0x1f#8, 0x2a#8, 0xec#8, 0x03#8, 0x1f#8, 0x2a#8, 0xed#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xee#8, 0x03#8, 0x1f#8, 0x2a#8, 0xf2#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe4#8, 0xd7#8, 0x8a#8, 0x92#8, 0xe5#8, 0x00#8, 0xb0#8, 0x72#8, 0x26#8, 0xfe#8, 0x9f#8, 0x52#8, 0xe7#8, 0x03#8, 0x00#8, 0xaa#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8]

@[expose] def adler32Slice_blk_2 : FnMachBlock :=
  { startOff := 108,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 5#5) 0x8071#16 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 11#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 16#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 15#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 12#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 13#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 1#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 14#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .logicalShift .W32 .ORR (.gpr 18#5) (.xzr) (.xzr) .LSL 0 },
      { inst := .moveWide .W64 .MOVN (.gpr 4#5) 0x56bf#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 5#5) 0x8007#16 16 },
      { inst := .moveWide .W32 .MOVZ (.gpr 6#5) 0xfff1#16 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 7#5) (.xzr) (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) (.xzr) (.gpr 2#5) .LSL 0 }
    ],
    term := none }

private def adler32Slice_blkBytes_3 : List (BitVec 8) :=
  [0xf4#8, 0x03#8, 0x1f#8, 0xaa#8]

@[expose] def adler32Slice_blk_3 : FnMachBlock :=
  { startOff := 168,
    insts := [
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) (.xzr) (.xzr) .LSL 0 }
    ],
    term := none }

private def adler32Slice_blkBytes_4 : List (BitVec 8) :=
  [0xf5#8, 0x00#8, 0x14#8, 0x8b#8, 0x94#8, 0x12#8, 0x00#8, 0x91#8, 0xb6#8, 0x02#8, 0x40#8, 0x39#8, 0xb7#8, 0x06#8, 0x40#8, 0x39#8, 0xb8#8, 0x0a#8, 0x40#8, 0x39#8, 0xb5#8, 0x0e#8, 0x40#8, 0x39#8, 0x9f#8, 0x02#8, 0x03#8, 0xeb#8, 0xce#8, 0x01#8, 0x16#8, 0x0b#8, 0xad#8, 0x01#8, 0x17#8, 0x0b#8, 0x8c#8, 0x01#8, 0x18#8, 0x0b#8, 0x4a#8, 0x01#8, 0x15#8, 0x0b#8, 0xd2#8, 0x01#8, 0x12#8, 0x0b#8, 0xaf#8, 0x01#8, 0x0f#8, 0x0b#8, 0x90#8, 0x01#8, 0x10#8, 0x0b#8, 0x4b#8, 0x01#8, 0x0b#8, 0x0b#8, 0x21#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def adler32Slice_blk_4 : FnMachBlock :=
  { startOff := 172,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 21#5) (.gpr 7#5) (.gpr 20#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 4#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 22#5) (.Offset (.gpr 21#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 23#5) (.Offset (.gpr 21#5) 0x1#64) },
      { inst := .ldr .W32 .B8 false (.gpr 24#5) (.Offset (.gpr 21#5) 0x2#64) },
      { inst := .ldr .W32 .B8 false (.gpr 21#5) (.Offset (.gpr 21#5) 0x3#64) },
      { inst := .addSubShift .W64 .SUBS (.xzr) (.gpr 20#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 22#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 23#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 24#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 21#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 14#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 13#5) (.gpr 15#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 12#5) (.gpr 16#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffc4#64 } }

private def adler32Slice_blkBytes_5 : List (BitVec 8) :=
  [0xd4#8, 0x7d#8, 0xa5#8, 0x9b#8, 0x21#8, 0x00#8, 0x03#8, 0x0b#8, 0x73#8, 0x02#8, 0x04#8, 0x8b#8, 0x57#8, 0x7d#8, 0xa5#8, 0x9b#8, 0xe7#8, 0x00#8, 0x03#8, 0x8b#8, 0xb5#8, 0x7d#8, 0xa5#8, 0x9b#8, 0x94#8, 0xfe#8, 0x6f#8, 0xd3#8, 0x96#8, 0x7d#8, 0xa5#8, 0x9b#8, 0x38#8, 0x7c#8, 0xa5#8, 0x9b#8, 0x8e#8, 0xba#8, 0x06#8, 0x1b#8, 0xf4#8, 0xfe#8, 0x6f#8, 0xd3#8, 0xb5#8, 0xfe#8, 0x6f#8, 0xd3#8, 0xd6#8, 0xfe#8, 0x6f#8, 0xd3#8, 0x77#8, 0x7d#8, 0xa5#8, 0x9b#8, 0x8a#8, 0xaa#8, 0x06#8, 0x1b#8, 0x54#8, 0x7e#8, 0xa5#8, 0x9b#8, 0xad#8, 0xb6#8, 0x06#8, 0x1b#8, 0xcc#8, 0xb2#8, 0x06#8, 0x1b#8, 0xf5#8, 0x7d#8, 0xa5#8, 0x9b#8, 0x94#8, 0xfe#8, 0x6f#8, 0xd3#8, 0x16#8, 0x7e#8, 0xa5#8, 0x9b#8, 0x92#8, 0xca#8, 0x06#8, 0x1b#8, 0xb5#8, 0xfe#8, 0x6f#8, 0xd3#8, 0xd4#8, 0xfe#8, 0x6f#8, 0xd3#8, 0xaf#8, 0xbe#8, 0x06#8, 0x1b#8, 0xf5#8, 0xfe#8, 0x6f#8, 0xd3#8, 0x90#8, 0xc2#8, 0x06#8, 0x1b#8, 0x14#8, 0xff#8, 0x6f#8, 0xd3#8, 0xab#8, 0xae#8, 0x06#8, 0x1b#8, 0x75#8, 0xfe#8, 0x46#8, 0xd3#8, 0x81#8, 0x86#8, 0x06#8, 0x1b#8, 0xbf#8, 0x6e#8, 0x05#8, 0xf1#8, 0xe2#8, 0xf9#8, 0xff#8, 0x54#8]

@[expose] def adler32Slice_blk_5 : FnMachBlock :=
  { startOff := 236,
    insts := [
      { inst := .dataProc3 .W64 .UMADDL (.gpr 20#5) (.gpr 14#5) (.gpr 5#5) (.xzr) },
      { inst := .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 },
      { inst := .addSubShift .W64 .ADD (.gpr 19#5) (.gpr 19#5) (.gpr 4#5) .LSL 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 23#5) (.gpr 10#5) (.gpr 5#5) (.xzr) },
      { inst := .addSubShift .W64 .ADD (.gpr 7#5) (.gpr 7#5) (.gpr 3#5) .LSL 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 21#5) (.gpr 13#5) (.gpr 5#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 20#5) 47 63 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 22#5) (.gpr 12#5) (.gpr 5#5) (.xzr) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 24#5) (.gpr 1#5) (.gpr 5#5) (.xzr) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 14#5) (.gpr 20#5) (.gpr 6#5) (.gpr 14#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 23#5) 47 63 },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 21#5) 47 63 },
      { inst := .bitfield .W64 .UBFM (.gpr 22#5) (.gpr 22#5) 47 63 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 23#5) (.gpr 11#5) (.gpr 5#5) (.xzr) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 10#5) (.gpr 20#5) (.gpr 6#5) (.gpr 10#5) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 20#5) (.gpr 18#5) (.gpr 5#5) (.xzr) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 13#5) (.gpr 21#5) (.gpr 6#5) (.gpr 13#5) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 12#5) (.gpr 22#5) (.gpr 6#5) (.gpr 12#5) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 21#5) (.gpr 15#5) (.gpr 5#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 20#5) 47 63 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 22#5) (.gpr 16#5) (.gpr 5#5) (.xzr) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 18#5) (.gpr 20#5) (.gpr 6#5) (.gpr 18#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 21#5) 47 63 },
      { inst := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 22#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 15#5) (.gpr 21#5) (.gpr 6#5) (.gpr 15#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 23#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 16#5) (.gpr 20#5) (.gpr 6#5) (.gpr 16#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 24#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 11#5) (.gpr 21#5) (.gpr 6#5) (.gpr 11#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 19#5) 6 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 1#5) (.gpr 20#5) (.gpr 6#5) (.gpr 1#5) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 21#5) 347#12 false }
    ],
    term := some { inst := .bCond .CS 0xffffffffffffff3c#64 } }

private def adler32Slice_blkBytes_6 : List (BitVec 8) :=
  [0xb1#8, 0x05#8, 0x00#8, 0xb4#8]

@[expose] def adler32Slice_blk_6 : FnMachBlock :=
  { startOff := 368,
    insts := [
    ],
    term := some { inst := .cbz .W64 false (.gpr 17#5) 0xb4#64 } }

private def adler32Slice_blkBytes_7 : List (BitVec 8) :=
  [0x03#8, 0x00#8, 0x02#8, 0x8b#8, 0x42#8, 0x00#8, 0x09#8, 0xcb#8]

@[expose] def adler32Slice_blk_7 : FnMachBlock :=
  { startOff := 372,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 0#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 2#5) (.gpr 9#5) .LSL 0 }
    ],
    term := none }

private def adler32Slice_blkBytes_8 : List (BitVec 8) :=
  [0x64#8, 0x00#8, 0x40#8, 0x39#8, 0x65#8, 0x04#8, 0x40#8, 0x39#8, 0x42#8, 0x10#8, 0x00#8, 0xb1#8, 0x66#8, 0x08#8, 0x40#8, 0x39#8, 0x67#8, 0x0c#8, 0x40#8, 0x39#8, 0x63#8, 0x10#8, 0x00#8, 0x91#8, 0xce#8, 0x01#8, 0x04#8, 0x0b#8, 0xad#8, 0x01#8, 0x05#8, 0x0b#8, 0x8c#8, 0x01#8, 0x06#8, 0x0b#8, 0x4a#8, 0x01#8, 0x07#8, 0x0b#8, 0xd2#8, 0x01#8, 0x12#8, 0x0b#8, 0xaf#8, 0x01#8, 0x0f#8, 0x0b#8, 0x90#8, 0x01#8, 0x10#8, 0x0b#8, 0x4b#8, 0x01#8, 0x0b#8, 0x0b#8, 0x41#8, 0xfe#8, 0xff#8, 0x54#8]

@[expose] def adler32Slice_blk_8 : FnMachBlock :=
  { startOff := 380,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 4#5) (.Offset (.gpr 3#5) 0x0#64) },
      { inst := .ldr .W32 .B8 false (.gpr 5#5) (.Offset (.gpr 3#5) 0x1#64) },
      { inst := .addSubImm .W64 .ADDS (.gpr 2#5) (.gpr 2#5) 4#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 6#5) (.Offset (.gpr 3#5) 0x2#64) },
      { inst := .ldr .W32 .B8 false (.gpr 7#5) (.Offset (.gpr 3#5) 0x3#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 4#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 14#5) (.gpr 4#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 5#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 6#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 7#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 18#5) (.gpr 14#5) (.gpr 18#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 13#5) (.gpr 15#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 12#5) (.gpr 16#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 10#5) (.gpr 11#5) .LSL 0 }
    ],
    term := some { inst := .bCond .NE 0xffffffffffffffc8#64 } }

private def adler32Slice_blkBytes_9 : List (BitVec 8) :=
  [0x22#8, 0x0e#8, 0x90#8, 0x52#8, 0x26#8, 0xfe#8, 0x9f#8, 0x52#8, 0xe2#8, 0x00#8, 0xb0#8, 0x72#8, 0xc3#8, 0x7d#8, 0xa2#8, 0x9b#8, 0xa4#8, 0x7d#8, 0xa2#8, 0x9b#8, 0x85#8, 0x7d#8, 0xa2#8, 0x9b#8, 0x63#8, 0xfc#8, 0x6f#8, 0xd3#8, 0x47#8, 0x7d#8, 0xa2#8, 0x9b#8, 0x84#8, 0xfc#8, 0x6f#8, 0xd3#8, 0xa5#8, 0xfc#8, 0x6f#8, 0xd3#8, 0x6e#8, 0xb8#8, 0x06#8, 0x1b#8, 0x43#8, 0x7e#8, 0xa2#8, 0x9b#8, 0x8d#8, 0xb4#8, 0x06#8, 0x1b#8, 0xac#8, 0xb0#8, 0x06#8, 0x1b#8, 0xe5#8, 0xfc#8, 0x6f#8, 0xd3#8, 0xe4#8, 0x7d#8, 0xa2#8, 0x9b#8, 0x63#8, 0xfc#8, 0x6f#8, 0xd3#8, 0x07#8, 0x7e#8, 0xa2#8, 0x9b#8, 0x62#8, 0x7d#8, 0xa2#8, 0x9b#8, 0x84#8, 0xfc#8, 0x6f#8, 0xd3#8, 0x72#8, 0xc8#8, 0x06#8, 0x1b#8, 0xe3#8, 0xfc#8, 0x6f#8, 0xd3#8, 0xaa#8, 0xa8#8, 0x06#8, 0x1b#8, 0x42#8, 0xfc#8, 0x6f#8, 0xd3#8, 0x8f#8, 0xbc#8, 0x06#8, 0x1b#8, 0x70#8, 0xc0#8, 0x06#8, 0x1b#8, 0x4b#8, 0xac#8, 0x06#8, 0x1b#8]

@[expose] def adler32Slice_blk_9 : FnMachBlock :=
  { startOff := 440,
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x8071#16 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 6#5) 0xfff1#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 2#5) 0x8007#16 16 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 3#5) (.gpr 14#5) (.gpr 2#5) (.xzr) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 4#5) (.gpr 13#5) (.gpr 2#5) (.xzr) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 5#5) (.gpr 12#5) (.gpr 2#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 47 63 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 7#5) (.gpr 10#5) (.gpr 2#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 4#5) 47 63 },
      { inst := .bitfield .W64 .UBFM (.gpr 5#5) (.gpr 5#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 14#5) (.gpr 3#5) (.gpr 6#5) (.gpr 14#5) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 3#5) (.gpr 18#5) (.gpr 2#5) (.xzr) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 13#5) (.gpr 4#5) (.gpr 6#5) (.gpr 13#5) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 12#5) (.gpr 5#5) (.gpr 6#5) (.gpr 12#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 5#5) (.gpr 7#5) 47 63 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 4#5) (.gpr 15#5) (.gpr 2#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) 47 63 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 7#5) (.gpr 16#5) (.gpr 2#5) (.xzr) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 2#5) (.gpr 11#5) (.gpr 2#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 4#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 18#5) (.gpr 3#5) (.gpr 6#5) (.gpr 18#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 7#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 10#5) (.gpr 5#5) (.gpr 6#5) (.gpr 10#5) },
      { inst := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 15#5) (.gpr 4#5) (.gpr 6#5) (.gpr 15#5) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 16#5) (.gpr 3#5) (.gpr 6#5) (.gpr 16#5) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 11#5) (.gpr 2#5) (.gpr 6#5) (.gpr 11#5) }
    ],
    term := none }

private def adler32Slice_blkBytes_10 : List (BitVec 8) :=
  [0x22#8, 0x00#8, 0x11#8, 0x0b#8, 0x21#8, 0x0e#8, 0x90#8, 0x52#8, 0xef#8, 0x01#8, 0x10#8, 0x0b#8, 0xe1#8, 0x00#8, 0xb0#8, 0x72#8, 0x4b#8, 0x02#8, 0x0b#8, 0x0b#8, 0x51#8, 0x7c#8, 0xa1#8, 0x9b#8, 0x23#8, 0xfe#8, 0x6f#8, 0xd3#8, 0x31#8, 0xfe#8, 0x9f#8, 0x52#8, 0x62#8, 0x88#8, 0x11#8, 0x1b#8, 0x23#8, 0x02#8, 0x0a#8, 0x4b#8, 0x4a#8, 0x01#8, 0x0c#8, 0x0b#8, 0x70#8, 0x04#8, 0x03#8, 0x0b#8, 0x4f#8, 0x08#8, 0x0f#8, 0x0b#8, 0xa2#8, 0x05#8, 0x0c#8, 0x0b#8, 0xac#8, 0x01#8, 0x0e#8, 0x0b#8, 0x4c#8, 0x01#8, 0x0c#8, 0x0b#8, 0xef#8, 0x01#8, 0x10#8, 0x0b#8, 0xef#8, 0x01#8, 0x02#8, 0x4b#8, 0xeb#8, 0x09#8, 0x0b#8, 0x0b#8, 0x6b#8, 0xbd#8, 0x40#8, 0x11#8, 0x6a#8, 0x4d#8, 0x3f#8, 0x11#8, 0x8b#8, 0x05#8, 0x00#8, 0x11#8, 0xe8#8, 0x01#8, 0x00#8, 0xb4#8]

@[expose] def adler32Slice_blk_10 : FnMachBlock :=
  { startOff := 548,
    insts := [
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 1#5) (.gpr 17#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVZ (.gpr 1#5) 0x8071#16 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 16#5) .LSL 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 1#5) 0x8007#16 16 },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 18#5) (.gpr 11#5) .LSL 0 },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 17#5) (.gpr 2#5) (.gpr 1#5) (.xzr) },
      { inst := .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 17#5) 47 63 },
      { inst := .moveWide .W32 .MOVZ (.gpr 17#5) 0xfff1#16 0 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 2#5) (.gpr 3#5) (.gpr 17#5) (.gpr 2#5) },
      { inst := .addSubShift .W32 .SUB (.gpr 3#5) (.gpr 17#5) (.gpr 10#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 3#5) (.gpr 3#5) .LSL 1 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 2#5) (.gpr 15#5) .LSL 2 },
      { inst := .addSubShift .W32 .ADD (.gpr 2#5) (.gpr 13#5) (.gpr 12#5) .LSL 1 },
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 13#5) (.gpr 14#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 10#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 15#5) (.gpr 16#5) .LSL 0 },
      { inst := .addSubShift .W32 .SUB (.gpr 15#5) (.gpr 15#5) (.gpr 2#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 15#5) (.gpr 11#5) .LSL 2 },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 11#5) 47#12 true },
      { inst := .addSubImm .W32 .ADD (.gpr 10#5) (.gpr 11#5) 4051#12 false },
      { inst := .addSubImm .W32 .ADD (.gpr 11#5) (.gpr 12#5) 1#12 false }
    ],
    term := some { inst := .cbz .W64 false (.gpr 8#5) 0x3c#64 } }

private def adler32Slice_blkBytes_11 : List (BitVec 8) :=
  [0x09#8, 0x00#8, 0x09#8, 0x8b#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x2c#8, 0x01#8, 0x40#8, 0x39#8, 0x6b#8, 0x01#8, 0x0c#8, 0x0b#8, 0x6a#8, 0x01#8, 0x0a#8, 0x0b#8, 0x20#8, 0x01#8, 0x00#8, 0x54#8]

@[expose] def adler32Slice_blk_11 : FnMachBlock :=
  { startOff := 640,
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 1#12 false },
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x24#64 } }

private def adler32Slice_blkBytes_12 : List (BitVec 8) :=
  [0x2c#8, 0x05#8, 0x40#8, 0x39#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x6b#8, 0x01#8, 0x0c#8, 0x0b#8, 0x6a#8, 0x01#8, 0x0a#8, 0x0b#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8]

@[expose] def adler32Slice_blk_12 : FnMachBlock :=
  { startOff := 664,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x1#64) },
      { inst := .addSubImm .W64 .SUBS (.xzr) (.gpr 8#5) 2#12 false },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := some { inst := .bCond .EQ 0x10#64 } }

private def adler32Slice_blkBytes_13 : List (BitVec 8) :=
  [0x28#8, 0x09#8, 0x40#8, 0x39#8, 0x6b#8, 0x01#8, 0x08#8, 0x0b#8, 0x6a#8, 0x01#8, 0x0a#8, 0x0b#8]

@[expose] def adler32Slice_blk_13 : FnMachBlock :=
  { startOff := 684,
    insts := [
      { inst := .ldr .W32 .B8 false (.gpr 8#5) (.Offset (.gpr 9#5) 0x2#64) },
      { inst := .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 8#5) .LSL 0 },
      { inst := .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 11#5) (.gpr 10#5) .LSL 0 }
    ],
    term := none }

private def adler32Slice_blkBytes_14 : List (BitVec 8) :=
  [0x68#8, 0x7d#8, 0xa1#8, 0x9b#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0x49#8, 0x7d#8, 0xa1#8, 0x9b#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8, 0x08#8, 0xfd#8, 0x6f#8, 0xd3#8, 0x29#8, 0xfd#8, 0x6f#8, 0xd3#8, 0x08#8, 0xad#8, 0x11#8, 0x1b#8, 0x29#8, 0xa9#8, 0x11#8, 0x1b#8, 0x00#8, 0x41#8, 0x09#8, 0x2a#8, 0xf8#8, 0x5f#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

@[expose] def adler32Slice_blk_14 : FnMachBlock :=
  { startOff := 696,
    insts := [
      { inst := .dataProc3 .W64 .UMADDL (.gpr 8#5) (.gpr 11#5) (.gpr 1#5) (.xzr) },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset (.sp) 0x20#64) },
      { inst := .dataProc3 .W64 .UMADDL (.gpr 9#5) (.gpr 10#5) (.gpr 1#5) (.xzr) },
      { inst := .ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset (.sp) 0x10#64) },
      { inst := .bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 47 63 },
      { inst := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 47 63 },
      { inst := .dataProc3 .W32 .MSUB (.gpr 8#5) (.gpr 8#5) (.gpr 17#5) (.gpr 11#5) },
      { inst := .dataProc3 .W32 .MSUB (.gpr 9#5) (.gpr 9#5) (.gpr 17#5) (.gpr 10#5) },
      { inst := .logicalShift .W32 .ORR (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 16 },
      { inst := .ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.PostIndex (.sp) 0x30#64) }
    ],
    term := some { inst := .ret (.gpr 30#5) } }

@[expose] def adler32SliceMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [],
    blocks := [adler32Slice_blk_0, adler32Slice_blk_1, adler32Slice_blk_2, adler32Slice_blk_3, adler32Slice_blk_4, adler32Slice_blk_5, adler32Slice_blk_6, adler32Slice_blk_7, adler32Slice_blk_8, adler32Slice_blk_9, adler32Slice_blk_10, adler32Slice_blk_11, adler32Slice_blk_12, adler32Slice_blk_13, adler32Slice_blk_14] }

@[expose] def adler32SliceHints : FnHints :=
  { layout := {
      frameSize := 48,
      maxCalleeStack := 0,
      regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8, .slot 4 32 8, .slot 5 40 8] },
    blockIns := [
      { spOff := 0, symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20), (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22), (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24), (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 7#5, .i64), (.gpr 3#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 7#5, .i64), (.gpr 20#5, .i64), (.gpr 3#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 6#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 5#5, .i64), (.gpr 1#5, .i64), (.gpr 3#5, .i64), (.gpr 19#5, .i64), (.gpr 4#5, .i64), (.gpr 10#5, .i64), (.gpr 7#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 6#5, .i64), (.gpr 11#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 17#5, .i64), (.gpr 1#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 9#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 3#5, .i64), (.gpr 2#5, .i64), (.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 14#5, .i64), (.gpr 13#5, .i64), (.gpr 12#5, .i64), (.gpr 10#5, .i64), (.gpr 18#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 17#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 1#5, .i64), (.gpr 17#5, .i64), (.gpr 15#5, .i64), (.gpr 16#5, .i64), (.gpr 18#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 12#5, .i64), (.gpr 13#5, .i64), (.gpr 14#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 9#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 0#5, .i64), (.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 17#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 8#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 17#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 9#5, .i64), (.gpr 11#5, .i64), (.gpr 10#5, .i64), (.gpr 1#5, .i64), (.gpr 17#5, .i64)], hasFlags := false },
      { spOff := (-48), symLocs := [(.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26), (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28), (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30), (.slot 0, .savedCallee .x24), (.slot 1, .savedCallee .x23), (.slot 2, .savedCallee .x22), (.slot 3, .savedCallee .x21), (.slot 4, .savedCallee .x20), (.slot 5, .savedCallee .x19)], ssaLocs := [(.gpr 11#5, .i64), (.gpr 1#5, .i64), (.gpr 10#5, .i64), (.gpr 17#5, .i64)], hasFlags := false }
    ],
    retRegs := [(.gpr 0#5, .i64)] }

-- Block 0 (%0=x0, %1=x1)
@[expose] def adler32Slice_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x16df#64) [],  -- %2
      .pure (.const64 0x7ffffffffffffffc#64) [],  -- %3
      .pure .and64 [2, 0],  -- %4
      .pure (.const32 0x56c0#32) [],  -- %5
      .pure (.const64 0xffffffff0000ffff#64) [],  -- %6
      .pure .and64 [4, 0],  -- %7
      .pure (.const64 0x6c730000#64) [],  -- %8
      .pure .or64 [1, 0],  -- %9
      .pure (.const64 0xffff0000ffffffff#64) [],  -- %10
      .pure .and64 [1, 0],  -- %11
      .pure (.const64 0x54d700000000#64) [],  -- %12
      .pure .or64 [1, 0],  -- %13
      .pure (.const64 0xffffffffffff#64) [],  -- %14
      .pure .and64 [1, 0],  -- %15
      .pure (.const64 0x2f37000000000000#64) [],  -- %16
      .pure .or64 [1, 0],  -- %17
      .pure .umulh [13, 0],  -- %18
      .pure (.lsr64Imm 12) [0],  -- %19
      .pure .zext32to64 [14],  -- %20
      .pure .mul64 [1, 0],  -- %21
      .pure (.lsr64Imm 6) [0],  -- %22
      .pure .sub64 [18, 1],  -- %23
      .pure (.const64 0x15b#64) [],  -- %24
      .pure .sub64 [2, 0],  -- %25
      .pure .subFlags64 [3, 1],  -- %26
      .pure (.const64 0x3#64) [],  -- %27
      .pure .and64 [26, 0],  -- %28
      .pure .zext32to64 [23]  -- %29
    ],
    term := .condBr (.flags .CS 3) 2 [29, 8, 0, 6, 1, 25] 1 [6, 1, 29, 8, 25] }

-- Block 1 (%0=x17, %1=x8, %2=x0, %3=x2, %4=x9)
@[expose] def adler32Slice_ir_1 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x0#32) [],  -- %5
      .pure (.const32 0x0#32) [],  -- %6
      .pure .or32 [1, 0],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure (.const32 0x0#32) [],  -- %9
      .pure .or32 [1, 0],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure (.const32 0x0#32) [],  -- %12
      .pure .or32 [1, 0],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure (.const32 0x0#32) [],  -- %15
      .pure .or32 [1, 0],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure (.const32 0x0#32) [],  -- %18
      .pure .or32 [1, 0],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure (.const32 0x0#32) [],  -- %21
      .pure .or32 [1, 0],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure (.const32 0x0#32) [],  -- %24
      .pure .or32 [1, 0],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure (.const32 0x0#32) [],  -- %27
      .pure .or32 [1, 0],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure (.const32 0x0#32) [],  -- %30
      .pure .or32 [1, 0],  -- %31
      .pure .zext32to64 [0],  -- %32
      .pure .zext32to64 [25],  -- %33
      .pure .zext32to64 [23],  -- %34
      .pure .zext32to64 [9],  -- %35
      .pure .zext32to64 [22],  -- %36
      .pure .zext32to64 [20],  -- %37
      .pure .zext32to64 [18],  -- %38
      .pure .zext32to64 [16],  -- %39
      .pure .zext32to64 [11]  -- %40
    ],
    term := .jump 6 [40, 8, 7, 6, 5, 4, 3, 2, 1, 0, 39, 38, 37, 36] }

-- Block 2 (%0=x0, %1=x2, %2=x3, %3=x17, %4=x8, %5=x9)
@[expose] def adler32Slice_ir_2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x8071#32) [],  -- %6
      .pure (.const32 0x0#32) [],  -- %7
      .pure (.const32 0x0#32) [],  -- %8
      .pure .or32 [1, 0],  -- %9
      .pure (.const32 0x0#32) [],  -- %10
      .pure (.const32 0x0#32) [],  -- %11
      .pure .or32 [1, 0],  -- %12
      .pure (.const32 0x0#32) [],  -- %13
      .pure (.const32 0x0#32) [],  -- %14
      .pure .or32 [1, 0],  -- %15
      .pure (.const32 0x0#32) [],  -- %16
      .pure (.const32 0x0#32) [],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure (.const32 0x0#32) [],  -- %19
      .pure (.const32 0x0#32) [],  -- %20
      .pure .or32 [1, 0],  -- %21
      .pure (.const32 0x0#32) [],  -- %22
      .pure (.const32 0x0#32) [],  -- %23
      .pure .or32 [1, 0],  -- %24
      .pure (.const32 0x0#32) [],  -- %25
      .pure (.const32 0x0#32) [],  -- %26
      .pure .or32 [1, 0],  -- %27
      .pure (.const32 0x0#32) [],  -- %28
      .pure (.const32 0x0#32) [],  -- %29
      .pure .or32 [1, 0],  -- %30
      .pure (.const32 0x0#32) [],  -- %31
      .pure (.const32 0x0#32) [],  -- %32
      .pure .or32 [1, 0],  -- %33
      .pure (.const64 0xffffffffffffa940#64) [],  -- %34
      .pure (.const32 0xffff#32) [],  -- %35
      .pure .and32 [29, 0],  -- %36
      .pure (.const32 0x80070000#32) [],  -- %37
      .pure .or32 [1, 0],  -- %38
      .pure (.const32 0xfff1#32) [],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .or64 [0, 40],  -- %41
      .pure (.const64 0x0#64) [],  -- %42
      .pure .or64 [0, 41],  -- %43
      .pure .zext32to64 [13],  -- %44
      .pure .zext32to64 [20],  -- %45
      .pure .zext32to64 [24],  -- %46
      .pure .zext32to64 [28],  -- %47
      .pure .zext32to64 [14],  -- %48
      .pure .zext32to64 [33],  -- %49
      .pure .zext32to64 [37],  -- %50
      .pure .zext32to64 [41],  -- %51
      .pure .zext32to64 [13],  -- %52
      .pure .zext32to64 [25],  -- %53
      .pure .zext32to64 [14]  -- %54
    ],
    term := .jump 3 [13, 52, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 11, 20, 0, 51, 50, 54, 53, 49] }

-- Block 3 (%0=x7, %1=x3, %2=x14, %3=x13, %4=x12, %5=x10, %6=x18, %7=x15, %8=x16, %9=x11, %10=x5, %11=x1, %12=x19, %13=x4, %14=x6, %15=x17, %16=x8, %17=x0, %18=x2, %19=x9)
@[expose] def adler32Slice_ir_3 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [],  -- %20
      .pure (.const64 0x0#64) [],  -- %21
      .pure .or64 [1, 0]  -- %22
    ],
    term := .jump 4 [22, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3] }

-- Block 4 (%0=x7, %1=x20, %2=x3, %3=x14, %4=x13, %5=x12, %6=x10, %7=x18, %8=x15, %9=x16, %10=x11, %11=x5, %12=x1, %13=x19, %14=x4, %15=x6, %16=x17, %17=x8, %18=x0, %19=x2, %20=x9)
@[expose] def adler32Slice_ir_4 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [20, 19],  -- %21
      .pure (.const64 0x4#64) [],  -- %22
      .pure .add64 [21, 0],  -- %23
      .load .B8 false false 2,  -- %24
      .pure (.const64 0x1#64) [],  -- %25
      .pure .add64 [4, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const64 0x2#64) [],  -- %28
      .pure .add64 [7, 0],  -- %29
      .load .B8 false false 0,  -- %30
      .pure (.const64 0x3#64) [],  -- %31
      .pure .add64 [10, 0],  -- %32
      .load .B8 false false 0,  -- %33
      .pure .sub64 [10, 31],  -- %34
      .pure .subFlags64 [11, 32],  -- %35
      .pure .trunc64to32 [32],  -- %36
      .pure .add32 [0, 12],  -- %37
      .pure .trunc64to32 [33],  -- %38
      .pure .add32 [0, 11],  -- %39
      .pure .trunc64to32 [34],  -- %40
      .pure .add32 [0, 10],  -- %41
      .pure .trunc64to32 [35],  -- %42
      .pure .add32 [0, 9],  -- %43
      .pure .trunc64to32 [36],  -- %44
      .pure .add32 [7, 0],  -- %45
      .pure .trunc64to32 [37],  -- %46
      .pure .add32 [7, 0],  -- %47
      .pure .trunc64to32 [38],  -- %48
      .pure .add32 [7, 0],  -- %49
      .pure .trunc64to32 [39],  -- %50
      .pure .add32 [7, 0],  -- %51
      .pure .zext32to64 [14],  -- %52
      .pure .zext32to64 [13],  -- %53
      .pure .zext32to64 [12],  -- %54
      .pure .zext32to64 [11],  -- %55
      .pure .zext32to64 [10],  -- %56
      .pure .zext32to64 [9],  -- %57
      .pure .zext32to64 [8],  -- %58
      .pure .zext32to64 [7],  -- %59
      .pure .zext32to64 [22],  -- %60
      .pure .zext32to64 [17],  -- %61
      .pure .zext32to64 [22],  -- %62
      .pure .zext32to64 [21],  -- %63
      .pure .zext32to64 [12],  -- %64
      .pure .zext32to64 [19],  -- %65
      .pure .zext32to64 [18],  -- %66
      .pure .zext32to64 [17]  -- %67
    ],
    term := .condBr (.flags .NE 32) 4 [67, 44, 65, 15, 14, 13, 12, 11, 10, 9, 8, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47] 5 [7, 56, 55, 65, 54, 53, 6, 67, 5, 4, 52, 3, 2, 1, 0, 51, 50, 49, 48, 47] }

-- Block 5 (%0=x14, %1=x5, %2=x1, %3=x3, %4=x19, %5=x4, %6=x10, %7=x7, %8=x13, %9=x12, %10=x6, %11=x11, %12=x18, %13=x15, %14=x16, %15=x17, %16=x8, %17=x0, %18=x2, %19=x9)
@[expose] def adler32Slice_ir_5 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [19],  -- %20
      .pure .trunc64to32 [19],  -- %21
      .pure (.const64 0x0#64) [],  -- %22
      .pure .umaddl [2, 1, 0],  -- %23
      .pure .trunc64to32 [21],  -- %24
      .pure .trunc64to32 [21],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure .add64 [22, 21],  -- %27
      .pure .trunc64to32 [21],  -- %28
      .pure .trunc64to32 [27],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .umaddl [2, 1, 0],  -- %31
      .pure .add64 [24, 28],  -- %32
      .pure .trunc64to32 [24],  -- %33
      .pure .trunc64to32 [32],  -- %34
      .pure (.const64 0x0#64) [],  -- %35
      .pure .umaddl [2, 1, 0],  -- %36
      .pure (.lsr64Imm 47) [13],  -- %37
      .pure .trunc64to32 [28],  -- %38
      .pure .trunc64to32 [37],  -- %39
      .pure (.const64 0x0#64) [],  -- %40
      .pure .umaddl [2, 1, 0],  -- %41
      .pure .trunc64to32 [40],  -- %42
      .pure (.const64 0x0#64) [],  -- %43
      .pure .umaddl [17, 1, 0],  -- %44
      .pure .trunc64to32 [7],  -- %45
      .pure .trunc64to32 [35],  -- %46
      .pure .trunc64to32 [46],  -- %47
      .pure .msub32 [2, 1, 0],  -- %48
      .pure (.lsr64Imm 47) [17],  -- %49
      .pure (.lsr64Imm 47) [13],  -- %50
      .pure (.lsr64Imm 47) [9],  -- %51
      .pure .trunc64to32 [40],  -- %52
      .pure .trunc64to32 [51],  -- %53
      .pure (.const64 0x0#64) [],  -- %54
      .pure .umaddl [2, 1, 0],  -- %55
      .pure .trunc64to32 [6],  -- %56
      .pure .trunc64to32 [46],  -- %57
      .pure .trunc64to32 [51],  -- %58
      .pure .msub32 [2, 1, 0],  -- %59
      .pure .trunc64to32 [47],  -- %60
      .pure .trunc64to32 [59],  -- %61
      .pure (.const64 0x0#64) [],  -- %62
      .pure .umaddl [2, 1, 0],  -- %63
      .pure .trunc64to32 [13],  -- %64
      .pure .trunc64to32 [54],  -- %65
      .pure .trunc64to32 [57],  -- %66
      .pure .msub32 [2, 1, 0],  -- %67
      .pure .trunc64to32 [16],  -- %68
      .pure .trunc64to32 [58],  -- %69
      .pure .trunc64to32 [60],  -- %70
      .pure .msub32 [2, 1, 0],  -- %71
      .pure .trunc64to32 [58],  -- %72
      .pure .trunc64to32 [71],  -- %73
      .pure (.const64 0x0#64) [],  -- %74
      .pure .umaddl [2, 1, 0],  -- %75
      .pure (.lsr64Imm 47) [12],  -- %76
      .pure .trunc64to32 [62],  -- %77
      .pure .trunc64to32 [76],  -- %78
      .pure (.const64 0x0#64) [],  -- %79
      .pure .umaddl [2, 1, 0],  -- %80
      .pure .trunc64to32 [4],  -- %81
      .pure .trunc64to32 [71],  -- %82
      .pure .trunc64to32 [70],  -- %83
      .pure .msub32 [2, 1, 0],  -- %84
      .pure (.lsr64Imm 47) [9],  -- %85
      .pure (.lsr64Imm 47) [5],  -- %86
      .pure .trunc64to32 [1],  -- %87
      .pure .trunc64to32 [77],  -- %88
      .pure .trunc64to32 [75],  -- %89
      .pure .msub32 [2, 1, 0],  -- %90
      .pure (.lsr64Imm 47) [35],  -- %91
      .pure .trunc64to32 [5],  -- %92
      .pure .trunc64to32 [82],  -- %93
      .pure .trunc64to32 [79],  -- %94
      .pure .msub32 [2, 1, 0],  -- %95
      .pure (.lsr64Imm 47) [51],  -- %96
      .pure .trunc64to32 [5],  -- %97
      .pure .trunc64to32 [87],  -- %98
      .pure .trunc64to32 [87],  -- %99
      .pure .msub32 [2, 1, 0],  -- %100
      .pure (.lsr64Imm 6) [73],  -- %101
      .pure .trunc64to32 [5],  -- %102
      .pure .trunc64to32 [92],  -- %103
      .pure .msub32 [1, 0, 77],  -- %104
      .pure (.const64 0x15b#64) [],  -- %105
      .pure .sub64 [4, 0],  -- %106
      .pure .subFlags64 [5, 1],  -- %107
      .pure .zext32to64 [59],  -- %108
      .pure .zext32to64 [41],  -- %109
      .pure .zext32to64 [38],  -- %110
      .pure .zext32to64 [51],  -- %111
      .pure .zext32to64 [27],  -- %112
      .pure .zext32to64 [22],  -- %113
      .pure .zext32to64 [18],  -- %114
      .pure .zext32to64 [14],  -- %115
      .pure .zext32to64 [11],  -- %116
      .pure .zext32to64 [12],  -- %117
      .pure .zext32to64 [27],  -- %118
      .pure .zext32to64 [23],  -- %119
      .pure .zext32to64 [35],  -- %120
      .pure .zext32to64 [20],  -- %121
      .pure .zext32to64 [62],  -- %122
      .pure .zext32to64 [51],  -- %123
      .pure .zext32to64 [56],  -- %124
      .pure .zext32to64 [76]  -- %125
    ],
    term := .condBr (.flags .CS 18) 3 [93, 122, 17, 16, 15, 14, 13, 12, 11, 10, 124, 9, 98, 120, 115, 110, 109, 108, 107, 106] 6 [110, 8, 7, 6, 5, 4, 3, 2, 1, 0, 109, 108, 107, 106] }

-- Block 6 (%0=x17, %1=x1, %2=x15, %3=x16, %4=x18, %5=x11, %6=x10, %7=x12, %8=x13, %9=x14, %10=x8, %11=x0, %12=x2, %13=x9)
@[expose] def adler32Slice_ir_6 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
    ],
    term := .condBr (.eqZero64 13) 10 [12, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0] 7 [2, 1, 0, 4, 5, 6, 7, 9, 11, 10, 8, 12, 13, 3] }

-- Block 7 (%0=x0, %1=x2, %2=x9, %3=x14, %4=x13, %5=x12, %6=x10, %7=x18, %8=x15, %9=x16, %10=x11, %11=x1, %12=x17, %13=x8)
@[expose] def adler32Slice_ir_7 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [13, 12],  -- %14
      .pure .sub64 [13, 12]  -- %15
    ],
    term := .jump 8 [1, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 15, 13] }

-- Block 8 (%0=x3, %1=x2, %2=x14, %3=x13, %4=x12, %5=x10, %6=x18, %7=x15, %8=x16, %9=x11, %10=x1, %11=x17, %12=x8, %13=x0, %14=x9)
@[expose] def adler32Slice_ir_8 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .load .B8 false false 14,  -- %15
      .pure (.const64 0x1#64) [],  -- %16
      .pure .add64 [16, 0],  -- %17
      .load .B8 false false 0,  -- %18
      .pure (.const64 0x4#64) [],  -- %19
      .pure .add64 [18, 0],  -- %20
      .pure .addFlags64 [19, 1],  -- %21
      .pure (.const64 0x2#64) [],  -- %22
      .pure .add64 [22, 0],  -- %23
      .load .B8 false false 0,  -- %24
      .pure (.const64 0x3#64) [],  -- %25
      .pure .add64 [25, 0],  -- %26
      .load .B8 false false 0,  -- %27
      .pure (.const64 0x4#64) [],  -- %28
      .pure .add64 [28, 0],  -- %29
      .pure .trunc64to32 [27],  -- %30
      .pure .add32 [0, 15],  -- %31
      .pure .trunc64to32 [28],  -- %32
      .pure .add32 [0, 14],  -- %33
      .pure .trunc64to32 [29],  -- %34
      .pure .add32 [0, 10],  -- %35
      .pure .trunc64to32 [30],  -- %36
      .pure .add32 [0, 9],  -- %37
      .pure .trunc64to32 [31],  -- %38
      .pure .add32 [7, 0],  -- %39
      .pure .trunc64to32 [32],  -- %40
      .pure .add32 [7, 0],  -- %41
      .pure .trunc64to32 [33],  -- %42
      .pure .add32 [7, 0],  -- %43
      .pure .trunc64to32 [34],  -- %44
      .pure .add32 [7, 0],  -- %45
      .pure .zext32to64 [14],  -- %46
      .pure .zext32to64 [13],  -- %47
      .pure .zext32to64 [12],  -- %48
      .pure .zext32to64 [11],  -- %49
      .pure .zext32to64 [10],  -- %50
      .pure .zext32to64 [9],  -- %51
      .pure .zext32to64 [8],  -- %52
      .pure .zext32to64 [7],  -- %53
      .pure .zext32to64 [22],  -- %54
      .pure .zext32to64 [21],  -- %55
      .pure .zext32to64 [20],  -- %56
      .pure .zext32to64 [19],  -- %57
      .pure .zext32to64 [18],  -- %58
      .pure .zext32to64 [17],  -- %59
      .pure .zext32to64 [16],  -- %60
      .pure .zext32to64 [15]  -- %61
    ],
    term := .condBr (.flags .NE 40) 8 [32, 41, 15, 14, 13, 12, 11, 10, 9, 8, 51, 50, 49, 48, 47] 9 [7, 6, 5, 4, 3, 2, 1, 0, 51, 50, 49, 48, 47] }

-- Block 9 (%0=x14, %1=x13, %2=x12, %3=x10, %4=x18, %5=x15, %6=x16, %7=x11, %8=x1, %9=x17, %10=x8, %11=x0, %12=x9)
@[expose] def adler32Slice_ir_9 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const32 0x8071#32) [],  -- %13
      .pure (.const32 0xfff1#32) [],  -- %14
      .pure (.const32 0xffff#32) [],  -- %15
      .pure .and32 [2, 0],  -- %16
      .pure (.const32 0x80070000#32) [],  -- %17
      .pure .or32 [1, 0],  -- %18
      .pure .trunc64to32 [18],  -- %19
      .pure (.const64 0x0#64) [],  -- %20
      .pure .umaddl [1, 2, 0],  -- %21
      .pure .trunc64to32 [20],  -- %22
      .pure (.const64 0x0#64) [],  -- %23
      .pure .umaddl [1, 5, 0],  -- %24
      .pure .trunc64to32 [22],  -- %25
      .pure (.const64 0x0#64) [],  -- %26
      .pure .umaddl [1, 8, 0],  -- %27
      .pure (.lsr64Imm 47) [6],  -- %28
      .pure .trunc64to32 [25],  -- %29
      .pure (.const64 0x0#64) [],  -- %30
      .pure .umaddl [1, 12, 0],  -- %31
      .pure (.lsr64Imm 47) [7],  -- %32
      .pure (.lsr64Imm 47) [5],  -- %33
      .pure .trunc64to32 [5],  -- %34
      .pure .trunc64to32 [34],  -- %35
      .pure .msub32 [1, 21, 0],  -- %36
      .pure .trunc64to32 [32],  -- %37
      .pure (.const64 0x0#64) [],  -- %38
      .pure .umaddl [1, 20, 0],  -- %39
      .pure .trunc64to32 [7],  -- %40
      .pure .trunc64to32 [39],  -- %41
      .pure .msub32 [1, 27, 0],  -- %42
      .pure .trunc64to32 [9],  -- %43
      .pure .trunc64to32 [41],  -- %44
      .pure .msub32 [1, 30, 0],  -- %45
      .pure (.lsr64Imm 47) [14],  -- %46
      .pure .trunc64to32 [41],  -- %47
      .pure (.const64 0x0#64) [],  -- %48
      .pure .umaddl [1, 30, 0],  -- %49
      .pure (.lsr64Imm 47) [10],  -- %50
      .pure .trunc64to32 [44],  -- %51
      .pure (.const64 0x0#64) [],  -- %52
      .pure .umaddl [1, 34, 0],  -- %53
      .pure .trunc64to32 [46],  -- %54
      .pure (.const64 0x0#64) [],  -- %55
      .pure .umaddl [1, 37, 0],  -- %56
      .pure (.lsr64Imm 47) [7],  -- %57
      .pure .trunc64to32 [7],  -- %58
      .pure .trunc64to32 [54],  -- %59
      .pure .msub32 [1, 45, 0],  -- %60
      .pure (.lsr64Imm 47) [7],  -- %61
      .pure .trunc64to32 [15],  -- %62
      .pure .trunc64to32 [59],  -- %63
      .pure .msub32 [1, 49, 0],  -- %64
      .pure (.lsr64Imm 47) [8],  -- %65
      .pure .trunc64to32 [8],  -- %66
      .pure .trunc64to32 [61],  -- %67
      .pure .msub32 [1, 53, 0],  -- %68
      .pure .trunc64to32 [7],  -- %69
      .pure .trunc64to32 [63],  -- %70
      .pure .msub32 [1, 56, 0],  -- %71
      .pure .trunc64to32 [6],  -- %72
      .pure .trunc64to32 [65],  -- %73
      .pure .msub32 [1, 59, 0],  -- %74
      .pure .zext32to64 [6],  -- %75
      .pure .zext32to64 [4],  -- %76
      .pure .zext32to64 [16],  -- %77
      .pure .zext32to64 [3],  -- %78
      .pure .zext32to64 [14],  -- %79
      .pure .zext32to64 [34],  -- %80
      .pure .zext32to64 [38],  -- %81
      .pure .zext32to64 [45]  -- %82
    ],
    term := .jump 10 [74, 73, 7, 6, 5, 4, 3, 2, 1, 0, 72, 71, 70] }

-- Block 10 (%0=x1, %1=x17, %2=x15, %3=x16, %4=x18, %5=x11, %6=x10, %7=x12, %8=x13, %9=x14, %10=x8, %11=x0, %12=x9)
@[expose] def adler32Slice_ir_10 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [12],  -- %13
      .pure .trunc64to32 [12],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure (.const32 0x8071#32) [],  -- %16
      .pure .trunc64to32 [14],  -- %17
      .pure .trunc64to32 [14],  -- %18
      .pure .add32 [1, 0],  -- %19
      .pure (.const32 0xffff#32) [],  -- %20
      .pure .and32 [4, 0],  -- %21
      .pure (.const32 0x80070000#32) [],  -- %22
      .pure .or32 [1, 0],  -- %23
      .pure .trunc64to32 [19],  -- %24
      .pure .trunc64to32 [19],  -- %25
      .pure .add32 [1, 0],  -- %26
      .pure (.const64 0x0#64) [],  -- %27
      .pure .umaddl [12, 4, 0],  -- %28
      .pure (.lsr64Imm 47) [0],  -- %29
      .pure (.const32 0xfff1#32) [],  -- %30
      .pure .trunc64to32 [1],  -- %31
      .pure .msub32 [0, 1, 16],  -- %32
      .pure .trunc64to32 [26],  -- %33
      .pure .sub32 [3, 0],  -- %34
      .pure .trunc64to32 [28],  -- %35
      .pure .trunc64to32 [28],  -- %36
      .pure .add32 [1, 0],  -- %37
      .pure (.shl32Imm 1) [3],  -- %38
      .pure .add32 [4, 0],  -- %39
      .pure (.shl32Imm 2) [20],  -- %40
      .pure .add32 [8, 0],  -- %41
      .pure .trunc64to32 [33],  -- %42
      .pure .trunc64to32 [35],  -- %43
      .pure (.shl32Imm 1) [0],  -- %44
      .pure .add32 [2, 0],  -- %45
      .pure .trunc64to32 [37],  -- %46
      .pure .trunc64to32 [37],  -- %47
      .pure .add32 [1, 0],  -- %48
      .pure .add32 [11, 0],  -- %49
      .pure .add32 [8, 10],  -- %50
      .pure .sub32 [0, 5],  -- %51
      .pure (.shl32Imm 2) [25],  -- %52
      .pure .add32 [1, 0],  -- %53
      .pure (.const32 0x2f000#32) [],  -- %54
      .pure .add32 [1, 0],  -- %55
      .pure (.const32 0xfd3#32) [],  -- %56
      .pure .add32 [1, 0],  -- %57
      .pure (.const32 0x1#32) [],  -- %58
      .pure .add32 [9, 0],  -- %59
      .pure .zext32to64 [0],  -- %60
      .pure .zext32to64 [37],  -- %61
      .pure .zext32to64 [4],  -- %62
      .pure .zext32to64 [32],  -- %63
      .pure .zext32to64 [4],  -- %64
      .pure .zext32to64 [7],  -- %65
      .pure .zext32to64 [42],  -- %66
      .pure .zext32to64 [36]  -- %67
    ],
    term := .condBr (.eqZero64 57) 14 [7, 6, 5, 4] 11 [56, 55, 57, 3, 2, 1, 0] }

-- Block 11 (%0=x0, %1=x9, %2=x8, %3=x11, %4=x10, %5=x1, %6=x17)
@[expose] def adler32Slice_ir_11 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure .add64 [6, 5],  -- %7
      .pure (.const64 0x1#64) [],  -- %8
      .pure .sub64 [6, 0],  -- %9
      .pure .subFlags64 [7, 1],  -- %10
      .load .B8 false false 3,  -- %11
      .pure .trunc64to32 [8],  -- %12
      .pure .add32 [0, 1],  -- %13
      .pure .trunc64to32 [9],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .zext32to64 [2],  -- %16
      .pure .zext32to64 [1],  -- %17
      .pure .zext32to64 [4],  -- %18
      .pure .zext32to64 [3]  -- %19
    ],
    term := .condBr (.flags .EQ 9) 14 [3, 14, 2, 13] 12 [12, 17, 1, 0, 14, 13] }

-- Block 12 (%0=x9, %1=x8, %2=x11, %3=x10, %4=x1, %5=x17)
@[expose] def adler32Slice_ir_12 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x1#64) [],  -- %6
      .pure .add64 [6, 0],  -- %7
      .load .B8 false false 0,  -- %8
      .pure (.const64 0x2#64) [],  -- %9
      .pure .sub64 [8, 0],  -- %10
      .pure .subFlags64 [9, 1],  -- %11
      .pure .trunc64to32 [9],  -- %12
      .pure .add32 [0, 4],  -- %13
      .pure .trunc64to32 [10],  -- %14
      .pure .add32 [1, 0],  -- %15
      .pure .zext32to64 [2],  -- %16
      .pure .zext32to64 [1],  -- %17
      .pure .zext32to64 [4],  -- %18
      .pure .zext32to64 [3]  -- %19
    ],
    term := .condBr (.flags .EQ 8) 14 [3, 15, 2, 14] 13 [19, 1, 0, 15, 14] }

-- Block 13 (%0=x9, %1=x11, %2=x10, %3=x1, %4=x17)
@[expose] def adler32Slice_ir_13 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 0x2#64) [],  -- %5
      .pure .add64 [5, 0],  -- %6
      .load .B8 false false 0,  -- %7
      .pure .trunc64to32 [6],  -- %8
      .pure .add32 [0, 1],  -- %9
      .pure .trunc64to32 [7],  -- %10
      .pure .add32 [1, 0],  -- %11
      .pure .zext32to64 [2],  -- %12
      .pure .zext32to64 [1]  -- %13
    ],
    term := .jump 14 [1, 10, 0, 9] }

-- Block 14 (%0=x11, %1=x1, %2=x10, %3=x17)
@[expose] def adler32Slice_ir_14 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure .trunc64to32 [3],  -- %4
      .pure .trunc64to32 [3],  -- %5
      .pure (.const64 0x0#64) [],  -- %6
      .pure .umaddl [2, 1, 0],  -- %7
      .pure .trunc64to32 [5],  -- %8
      .pure .trunc64to32 [7],  -- %9
      .pure (.const64 0x0#64) [],  -- %10
      .pure .umaddl [2, 1, 0],  -- %11
      .pure (.lsr64Imm 47) [4],  -- %12
      .pure (.lsr64Imm 47) [1],  -- %13
      .pure .trunc64to32 [1],  -- %14
      .pure .trunc64to32 [11],  -- %15
      .pure .trunc64to32 [15],  -- %16
      .pure .msub32 [2, 1, 0],  -- %17
      .pure .trunc64to32 [4],  -- %18
      .pure .trunc64to32 [15],  -- %19
      .pure .trunc64to32 [17],  -- %20
      .pure .msub32 [2, 1, 0],  -- %21
      .pure (.shl32Imm 16) [0],  -- %22
      .pure .or32 [5, 0],  -- %23
      .pure .zext32to64 [0]  -- %24
    ],
    term := .ret [0] }

@[expose] def adler32SliceIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64, .i64],
    retTys := [.i64],
    allocas := [],
    blocks := [adler32Slice_ir_0, adler32Slice_ir_1, adler32Slice_ir_2, adler32Slice_ir_3, adler32Slice_ir_4, adler32Slice_ir_5, adler32Slice_ir_6, adler32Slice_ir_7, adler32Slice_ir_8, adler32Slice_ir_9, adler32Slice_ir_10, adler32Slice_ir_11, adler32Slice_ir_12, adler32Slice_ir_13, adler32Slice_ir_14] }

private def adler32SliceBlockOffs : List Nat := [0, 68, 108, 168, 172, 236, 368, 372, 380, 440, 548, 640, 664, 684, 696]

private def adler32SliceChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], adler32Slice_blkBytes_0), ([], adler32Slice_blkBytes_1), ([], adler32Slice_blkBytes_2), ([], adler32Slice_blkBytes_3), ([], adler32Slice_blkBytes_4), ([], adler32Slice_blkBytes_5), ([], adler32Slice_blkBytes_6), ([], adler32Slice_blkBytes_7), ([], adler32Slice_blkBytes_8), ([], adler32Slice_blkBytes_9), ([], adler32Slice_blkBytes_10), ([], adler32Slice_blkBytes_11), ([], adler32Slice_blkBytes_12), ([], adler32Slice_blkBytes_13), ([], adler32Slice_blkBytes_14)]

private def adler32SliceTail : List (BitVec 8) := []

private theorem adler32Slice_meta_ok :
    checkFnCertMeta rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom adler32SliceMachCFG adler32SliceHints adler32SliceIR adler32SliceChunks adler32SliceTail adler32SliceBlockOffs = true := by
  decide +kernel

private theorem adler32Slice_blk0_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_0 adler32Slice_blk_0 = true := by
  decide +kernel
private theorem adler32Slice_blk0_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 0 adler32Slice_blk_0 == some adler32Slice_ir_0) = true := by
  decide +kernel
private theorem adler32Slice_blk1_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_1 adler32Slice_blk_1 = true := by
  decide +kernel
private theorem adler32Slice_blk1_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 1 adler32Slice_blk_1 == some adler32Slice_ir_1) = true := by
  decide +kernel
private theorem adler32Slice_blk2_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_2 adler32Slice_blk_2 = true := by
  decide +kernel
private theorem adler32Slice_blk2_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 2 adler32Slice_blk_2 == some adler32Slice_ir_2) = true := by
  decide +kernel
private theorem adler32Slice_blk3_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_3 adler32Slice_blk_3 = true := by
  decide +kernel
private theorem adler32Slice_blk3_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 3 adler32Slice_blk_3 == some adler32Slice_ir_3) = true := by
  decide +kernel
private theorem adler32Slice_blk4_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_4 adler32Slice_blk_4 = true := by
  decide +kernel
private theorem adler32Slice_blk4_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 4 adler32Slice_blk_4 == some adler32Slice_ir_4) = true := by
  decide +kernel
private theorem adler32Slice_blk5_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_5 adler32Slice_blk_5 = true := by
  decide +kernel
private theorem adler32Slice_blk5_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 5 adler32Slice_blk_5 == some adler32Slice_ir_5) = true := by
  decide +kernel
private theorem adler32Slice_blk6_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_6 adler32Slice_blk_6 = true := by
  decide +kernel
private theorem adler32Slice_blk6_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 6 adler32Slice_blk_6 == some adler32Slice_ir_6) = true := by
  decide +kernel
private theorem adler32Slice_blk7_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_7 adler32Slice_blk_7 = true := by
  decide +kernel
private theorem adler32Slice_blk7_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 7 adler32Slice_blk_7 == some adler32Slice_ir_7) = true := by
  decide +kernel
private theorem adler32Slice_blk8_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_8 adler32Slice_blk_8 = true := by
  decide +kernel
private theorem adler32Slice_blk8_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 8 adler32Slice_blk_8 == some adler32Slice_ir_8) = true := by
  decide +kernel
private theorem adler32Slice_blk9_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_9 adler32Slice_blk_9 = true := by
  decide +kernel
private theorem adler32Slice_blk9_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 9 adler32Slice_blk_9 == some adler32Slice_ir_9) = true := by
  decide +kernel
private theorem adler32Slice_blk10_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_10 adler32Slice_blk_10 = true := by
  decide +kernel
private theorem adler32Slice_blk10_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 10 adler32Slice_blk_10 == some adler32Slice_ir_10) = true := by
  decide +kernel
private theorem adler32Slice_blk11_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_11 adler32Slice_blk_11 = true := by
  decide +kernel
private theorem adler32Slice_blk11_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 11 adler32Slice_blk_11 == some adler32Slice_ir_11) = true := by
  decide +kernel
private theorem adler32Slice_blk12_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_12 adler32Slice_blk_12 = true := by
  decide +kernel
private theorem adler32Slice_blk12_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 12 adler32Slice_blk_12 == some adler32Slice_ir_12) = true := by
  decide +kernel
private theorem adler32Slice_blk13_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_13 adler32Slice_blk_13 = true := by
  decide +kernel
private theorem adler32Slice_blk13_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 13 adler32Slice_blk_13 == some adler32Slice_ir_13) = true := by
  decide +kernel
private theorem adler32Slice_blk14_mach :
    checkFnMachBlockBytes rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs adler32Slice_blkBytes_14 adler32Slice_blk_14 = true := by
  decide +kernel
private theorem adler32Slice_blk14_lift :
    (liftFnBlockFast adler32SliceBlockOffs adler32SliceHints 14 adler32Slice_blk_14 == some adler32Slice_ir_14) = true := by
  decide +kernel

theorem adler32Slice_decompiled :
    checkFnDecompiled rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom adler32SliceMachCFG adler32SliceHints adler32SliceIR = true :=
  checkFnDecompiled_of_perBlock adler32SliceChunks adler32SliceTail adler32SliceBlockOffs adler32Slice_meta_ok
    (.cons adler32Slice_blk0_mach (.cons adler32Slice_blk1_mach (.cons adler32Slice_blk2_mach (.cons adler32Slice_blk3_mach (.cons adler32Slice_blk4_mach (.cons adler32Slice_blk5_mach (.cons adler32Slice_blk6_mach (.cons adler32Slice_blk7_mach (.cons adler32Slice_blk8_mach (.cons adler32Slice_blk9_mach (.cons adler32Slice_blk10_mach (.cons adler32Slice_blk11_mach (.cons adler32Slice_blk12_mach (.cons adler32Slice_blk13_mach (.cons adler32Slice_blk14_mach .nil)))))))))))))))
    (.cons adler32Slice_blk0_lift (.cons adler32Slice_blk1_lift (.cons adler32Slice_blk2_lift (.cons adler32Slice_blk3_lift (.cons adler32Slice_blk4_lift (.cons adler32Slice_blk5_lift (.cons adler32Slice_blk6_lift (.cons adler32Slice_blk7_lift (.cons adler32Slice_blk8_lift (.cons adler32Slice_blk9_lift (.cons adler32Slice_blk10_lift (.cons adler32Slice_blk11_lift (.cons adler32Slice_blk12_lift (.cons adler32Slice_blk13_lift (.cons adler32Slice_blk14_lift .nil)))))))))))))))

theorem adler32Slice_all64 : adler32SliceHints.allBlockIn64 = true := by
  decide +kernel

theorem adler32Slice_relocs_eq : rNvCs3GHKI0D0HqD_6adler213adler32_sliceAtom.relocs = [] := rfl

end Adler32SliceDecomp
