#!/bin/sh
# Phase 3: verify upstream MLIR GPU lowering (NVVM PTX & ROCDL AMDGPU ISA)
# on standalone kernels, 256x256 matmul, and the full linalg test suite.
#
# Uses runtime/linalg-gpu.transform.mlir to tile contractions into 16x16
# GPU blocks and 16x16 threads (preserving exact reduction order and
# leaving window scatters untouched), then lowers through:
#   - NVIDIA NVVM (--gpu-lower-to-nvvm-pipeline=cubin-format=isa)
#   - AMD ROCDL   (--gpu-lower-to-rocdl-pipeline=binary-format=isa chip=gfx90a)
set -eu

GEN=build/agda-mlir-gen
MLIR_OPT="${MLIR_OPT:-$(brew --prefix llvm 2>/dev/null)/bin/mlir-opt}"
GPU_SCHEDULE="${GPU_SCHEDULE:-runtime/linalg-gpu.transform.mlir}"
ROCDL_CHIP="${ROCDL_CHIP:-gfx90a}"

mkdir -p build

run_gpu_lower() {
  in_mlir="$1"
  out_mlir="$2"
  target="$3"
  if [ "$target" = "nvvm" ]; then
    gpu_pipe="--gpu-lower-to-nvvm-pipeline=cubin-format=isa"
  else
    gpu_pipe="--gpu-lower-to-rocdl-pipeline=binary-format=isa chip=${ROCDL_CHIP}"
  fi
  "$MLIR_OPT" "$in_mlir" \
    --canonicalize --cse --linalg-fuse-elementwise-ops --canonicalize --cse \
    --transform-preload-library="transform-library-paths=${GPU_SCHEDULE}" \
    --transform-interpreter=entry-point=gpu_tile --canonicalize --cse \
    '--one-shot-bufferize=bufferize-function-boundaries allow-return-allocs-from-loops' \
    --buffer-deallocation-pipeline \
    --convert-linalg-to-loops \
    --transform-interpreter=entry-point=gpu_map --canonicalize --cse \
    --lower-affine --convert-scf-to-cf \
    --gpu-kernel-outlining \
    --convert-math-to-libm \
    "$gpu_pipe" \
    -o "$out_mlir"
}

"$GEN" kernel > build/gpu_kernels.mlir
"$GEN" kernel-matmul 256 > build/gpu_mm256.mlir
"$GEN" linalg > build/gpu_linalg.mlir

for target in nvvm rocdl; do
  run_gpu_lower build/gpu_kernels.mlir "build/gpu_kernels.${target}.mlir" "$target"
  n_kern=$(grep -c 'gpu\.binary ' "build/gpu_kernels.${target}.mlir")
  if [ "$n_kern" -lt 4 ]; then
    echo "FAIL: expected >=4 gpu.binary kernels in gpu_kernels.${target}.mlir, got $n_kern" >&2
    exit 1
  fi

  run_gpu_lower build/gpu_mm256.mlir "build/gpu_mm256.${target}.mlir" "$target"
  n_mm=$(grep -c 'gpu\.binary ' "build/gpu_mm256.${target}.mlir")
  if [ "$n_mm" -ne 1 ]; then
    echo "FAIL: expected 1 gpu.binary kernel in gpu_mm256.${target}.mlir, got $n_mm" >&2
    exit 1
  fi

  if [ "$target" = "nvvm" ]; then
    grep -q '\.maxntid 16, 16, 1' "build/gpu_mm256.${target}.mlir"
    grep -q 'mul\.rn\.f32' "build/gpu_mm256.${target}.mlir"
  else
    grep -q 's_endpgm' "build/gpu_mm256.${target}.mlir"
    grep -q 'v_mul_f32' "build/gpu_mm256.${target}.mlir"
  fi

  run_gpu_lower build/gpu_linalg.mlir "build/gpu_linalg.${target}.mlir" "$target"
  n_lin=$(grep -c 'gpu\.binary ' "build/gpu_linalg.${target}.mlir")
  if [ "$n_lin" -lt 50 ]; then
    echo "FAIL: expected >=50 gpu.binary kernels in gpu_linalg.${target}.mlir, got $n_lin" >&2
    exit 1
  fi
  echo "gpu ($target): kernels=${n_kern}, matmul256=${n_mm}, linalg=${n_lin} gpu.binary modules verified"
done

echo "ok: upstream MLIR GPU lowering (NVVM PTX + ROCDL ${ROCDL_CHIP} ISA)"
