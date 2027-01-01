#!/bin/sh
# M4/M5 tests: effectful programs (Testing.IO: control flow and files;
# Testing.TensorIO: tensor CSV output and input; Testing.MLP and Testing.CNN: networks; Testing.Argmax: argmax with ties
# whose inputs and weights, written by test/mlp_data.py, are read at
# run time and given to the reference handler as its initial world) emitted with scf
# control flow and rt_* I/O calls must produce the world the reference
# handler predicts: the same stdout, stderr, file contents and exit
# code.  Each program writes its files under build/<name>/.
set -eu
for P in io tio mlp cnn am train train-adam train-adamw train-cnn; do
  B=build/$P
  rm -rf $B; mkdir -p $B
  # Programs that read existing files get them first.
  case $P in train-adam*) DATA=test/train_data.py ;; *) DATA=test/${P}_data.py ;; esac
  if [ -f $DATA ]; then "${PYTHON:-python3}" $DATA $B; fi
  build/agda-mlir-gen $P            > $B.mlir
  build/agda-mlir-gen $P-expected   > $B.expected
  eval "\"\$MLIR_OPT\" $B.mlir $LINALG_PIPELINE" | "$MLIR_TRANSLATE" --mlir-to-llvmir -o $B.ll
  test/cc.sh $B.ll $B.exe
  set +e
  ./$B.exe > $B.stdout 2> $B.stderr
  code=$?
  set -e
  printf "%s: " $P
  "${PYTHON:-python3}" test/io_compare.py $B.expected $B.stdout $B.stderr $code
  # Adam and AdamW: also an independent replay in NumPy.
  case $P in
    train-adam)  "${PYTHON:-python3}" test/train_adam_check.py $B 0.1 0 ;;
    train-adamw) "${PYTHON:-python3}" test/train_adam_check.py $B 0.1 0.1 ;;
  esac
done
