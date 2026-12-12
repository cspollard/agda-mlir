#!/bin/sh
# M5: MNIST inference with weights loaded at run time.
#  1. Download MNIST into build/mnist/raw (once).
#  2. Train a 784 -> 128 -> 10 MLP in NumPy (test/mnist_train.py) and
#     write the test images and parameters as CSV (once).
#  3. Generate, compile and run Testing.MLP.mnist: it reads the CSVs and
#     writes logits.csv and probs.csv.
#  4. Compare with NumPy on the same CSV values, and report accuracy.
set -eu
B=build/mnist
RAW=$B/raw
URL=https://storage.googleapis.com/cvdf-datasets/mnist
mkdir -p $RAW
for f in train-images-idx3-ubyte train-labels-idx1-ubyte t10k-images-idx3-ubyte t10k-labels-idx1-ubyte; do
  [ -f $RAW/$f.gz ] || curl -sSfL --max-time 300 -o $RAW/$f.gz $URL/$f.gz
done
[ -f $B/w1.csv ] || python3 -I test/mnist_train.py $RAW $B
build/agda-mlir-gen mnist > $B.mlir
"$MLIR_OPT" $B.mlir $LINALG_PIPELINE | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
"$CLANG" -O2 -Wno-override-module $B.ll runtime/rt.c -o $B.exe
rm -f $B/logits.csv $B/probs.csv
start=$(python3 -c 'import time; print(time.time())')
./$B.exe
python3 -I test/mnist_check.py $B "$start"
