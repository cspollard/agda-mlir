#!/bin/sh
# M6: train a 784 -> 128 -> 10 MLP on MNIST from scratch with the
# generated program (Testing.Train.mnist: minibatch SGD, gradients by
# grad), then
#  1. replay the same SGD in NumPy and compare parameters and accuracy
#     (test/mnist_train_check.py; exit criterion: test accuracy > 97%);
#  2. run the inference program (Testing.MLP.mnistTrained) on the trained
#     parameters and check it against NumPy (test/mnist_check.py).
# Needs build/mnist from `make mnist` (the raw data and test set).
# With the argument `adamw`, step 1 only, for Testing.Train.mnistAdamW
# (AdamW at rate 0.001, weight decay 0.01; parameters in adamw_*.csv).
set -eu
B=build/mnist
D=$B/trained
[ -f $D/train_x.csv ] || "${PYTHON:-python3}" -I test/mnist_train_data.py $B/raw $B $D
if [ "${1:-}" = adamw ]; then
  E=build/mnist_train_adam; P=mnist-train-adam; OUT=adamw_w1.csv; LR=0.001; EXTRA="adamw_ 0.01"
else
  E=build/mnist_train; P=mnist-train; OUT=w1.csv; LR=0.5; EXTRA=""
fi
build/agda-mlir-gen $P > $E.mlir
eval "\"\$MLIR_OPT\" $E.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $E.ll
test/cc.sh $E.ll $E.exe
rm -f $D/$OUT $D/init_*.csv
/usr/bin/time -l ./$E.exe 2> $E.time
"${PYTHON:-python3}" -I test/mnist_train_check.py $D 5 100 $LR 0 $E.time $EXTRA
[ "${1:-}" = adamw ] && exit 0
I=build/mnist_trained
build/agda-mlir-gen mnist-trained > $I.mlir
eval "\"\$MLIR_OPT\" $I.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $I.ll
test/cc.sh $I.ll $I.exe
/usr/bin/time -l ./$I.exe 2> $I.time
"${PYTHON:-python3}" -I test/mnist_check.py mlp $D $I.time
