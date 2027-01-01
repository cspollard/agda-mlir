#!/bin/sh
# M3 benchmark: the emitted f32 matmul (Signature.Linalg.Named, at
# each size in SIZES) under two lowerings, against NumPy (OpenBLAS):
#   loops   linalg to scalar loops (the test pipeline), clang -O3
#   vector  bench/matmul.transform.mlir: 64x256x256 cache tiles, 8x16
#           register tiles, vector.contract as FMAs, accumulators kept
#           in registers; clang -O3
# Every run's checked entries must equal NumPy's (exact: small-integer
# inputs).  Single-threaded except the last column.
set -eu
SIZES=${SIZES:-64 128 256 512 1024}
printf "| n | loops GF/s | vector GF/s | NumPy 1 thread GF/s | NumPy (3 threads) GF/s |\n|---|---|---|---|---|\n"
for n in $SIZES; do
  reps=$("${PYTHON:-python3}" -c "print(max(1, int(4e8 / (2 * $n ** 3))))")
  lreps=$("${PYTHON:-python3}" -c "print(max(1, int(1e8 / (2 * $n ** 3))))")
  want=$(OPENBLAS_NUM_THREADS=1 "${PYTHON:-python3}" bench/numpy_matmul.py "$n" "$reps")
  many=$("${PYTHON:-python3}" bench/numpy_matmul.py "$n" "$reps" | head -1)
  vec=$(bench/run.sh vector "$n" "$reps")
  lop=$(bench/run.sh loops "$n" "$lreps")
  for got in "$vec" "$lop"; do
    if [ "$(echo "$got" | tail -3)" != "$(echo "$want" | tail -3)" ]; then
      echo "FAIL n=$n: entries differ from NumPy"; exit 1
    fi
  done
  gf() { "${PYTHON:-python3}" -c "print(f'{2 * $n ** 3 / $1 / 1e9:.1f}')"; }
  printf "| %s | %s | %s | %s | %s |\n" "$n" "$(gf "$(echo "$lop" | head -1)")" "$(gf "$(echo "$vec" | head -1)")" \
    "$(gf "$(echo "$want" | head -1)")" "$(gf "$many")"
done
