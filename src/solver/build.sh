#!/bin/sh
cd "$(dirname "$0")" && clang --target=wasm32 -O3 -msimd128 -mbulk-memory -nostdlib -ffreestanding -fno-math-errno -Wall -Wno-unused -Wl,--no-entry -Wl,-z,stack-size=65536 -Wl,--strip-all -o core.wasm core.c && ls -l core.wasm
