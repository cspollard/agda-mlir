#!/bin/sh
# M5: MNIST inference with weights loaded at run time.
#  1. Download MNIST into build/mnist/raw (once).
#  2. Train, in NumPy, a 784 -> 128 -> 10 MLP (test/mnist_train.py) and
#     a small CNN (test/mnist_train_cnn.py), and write the test images
#     and parameters as CSV (once).
#  3. Generate, compile and run Testing.MLP.mnist and Testing.CNN.mnist:
#     each reads the CSVs and writes its logits and probabilities.
#     Elementwise maps are fused first (bias + ReLU: one loop instead of
#     two full-size intermediates; the CNN's peak memory 1.4 GB -> 0.6 GB).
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
[ -f $B/cnn_k.csv ] || python3 -I test/mnist_train_cnn.py $RAW $B
for NET in mlp cnn; do
  case $NET in mlp) CMD=mnist; OUT=logits;; cnn) CMD=cnn-mnist; OUT=cnn_logits;; esac
  E=build/mnist_$NET
  build/agda-mlir-gen $CMD > $E.mlir
  "$MLIR_OPT" $E.mlir --linalg-fuse-elementwise-ops $LINALG_PIPELINE | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $E.ll
  "$CLANG" -O2 -Wno-override-module $E.ll runtime/rt.c -o $E.exe
  rm -f $B/$OUT.csv
  /usr/bin/time -l ./$E.exe 2> $E.time
  python3 -I test/mnist_check.py $NET $B $E.time
done
