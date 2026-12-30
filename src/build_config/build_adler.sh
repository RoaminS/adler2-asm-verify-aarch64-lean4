#!/bin/sh
set -eu
mkdir -p build
(cd ../../crate && cargo +1.98.1 rustc --release --target aarch64-unknown-linux-gnu -- --emit=obj -C target-feature=-neon -C relocation-model=static -C force-unwind-tables=no)
OBJ=$(ls ../../crate/target/aarch64-unknown-linux-gnu/release/deps/adler2_ffi-*.o | head -n 1)
llvm-ar rcsD build/libadler2_ffi.a "$OBJ"
