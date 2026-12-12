#!/bin/sh
# M6: train a 784 -> 128 -> 10 MLP on MNIST from scratch with the
# generated program (Testing.Train.mnist: minibatch SGD, gradients by
# AD.Full), then
#  1. replay the same SGD in NumPy and compare parameters and accuracy
#     (test/mnist_train_check.py; exit criterion: test accuracy > 97%);
#  2. run the inference program (Testing.MLP.mnistTrained) on the trained
#     parameters and check it against NumPy (test/mnist_check.py).
# Needs build/mnist from `make mnist` (the raw data and test set).
set -eu
B=build/mnist
D=$B/trained
[ -f $D/train_x.csv ] || python3 -I test/mnist_train_data.py $B/raw $B $D
E=build/mnist_train
build/agda-mlir-gen mnist-train > $E.mlir
eval "\"\$MLIR_OPT\" $E.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $E.ll
"$CLANG" -O2 -Wno-override-module $E.ll runtime/rt.c -o $E.exe
rm -f $D/w1.csv
/usr/bin/time -l ./$E.exe 2> $E.time
python3 -I test/mnist_train_check.py $D 5 100 0.5 $E.time
I=build/mnist_trained
build/agda-mlir-gen mnist-trained > $I.mlir
eval "\"\$MLIR_OPT\" $I.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $I.ll
"$CLANG" -O2 -Wno-override-module $I.ll runtime/rt.c -o $I.exe
/usr/bin/time -l ./$I.exe 2> $I.time
python3 -I test/mnist_check.py mlp $D $I.time
