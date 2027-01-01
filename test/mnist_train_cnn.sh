#!/bin/sh
# M6: train the CNN of NN.CNN (3x3 conv, 8 filters, ReLU, 2x2 max-pool,
# dense 1352 -> 10) on MNIST from scratch with the generated program
# (Testing.TrainCNN.mnist: minibatch SGD, gradients by grad, the
# window reads differentiated by scatter), then
#  1. replay the same SGD in NumPy and compare parameters and accuracy
#     (test/mnist_train_cnn_check.py; exit criterion: test accuracy >= 97%);
#  2. run the inference program (Testing.CNN.mnistTrained) on the trained
#     parameters and check it against NumPy (test/mnist_check.py).
# Needs build/mnist from `make mnist` (the raw data and test set).
set -eu
B=build/mnist
D=$B/trained_cnn
[ -f $B/trained/train_x.csv ] || "${PYTHON:-python3}" -I test/mnist_train_data.py $B/raw $B $B/trained
[ -e $D/train_x.csv ] || "${PYTHON:-python3}" -I test/mnist_train_cnn_data.py $B/trained $D
E=build/mnist_train_cnn
build/agda-mlir-gen mnist-train-cnn > $E.mlir
eval "\"\$MLIR_OPT\" $E.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $E.ll
test/cc.sh $E.ll $E.exe
rm -f $D/cnn_k.csv $D/init_*.csv
/usr/bin/time -l ./$E.exe 2> $E.time
"${PYTHON:-python3}" -I test/mnist_train_cnn_check.py $D 5 100 1 5 0 $E.time
I=build/mnist_trained_cnn
build/agda-mlir-gen cnn-mnist-trained > $I.mlir
eval "\"\$MLIR_OPT\" $I.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $I.ll
test/cc.sh $I.ll $I.exe
/usr/bin/time -l ./$I.exe 2> $I.time
"${PYTHON:-python3}" -I test/mnist_check.py cnn $D $I.time
