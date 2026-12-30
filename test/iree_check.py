#!/usr/bin/env python3
"""Validate IREE-compiled agda-mlir kernels against the Agda float oracle.

Uses only the Python standard library + the `iree-run-module` CLI so that
no extra Python packages (not even numpy) are required.
"""

import math
import re
import subprocess
import sys


def _val(a, b, k):
    return float(((k * a + b) % 11) - 5)


def _mk2(m, n, a, b):
    return [_val(a, b, i * n + j) for i in range(m) for j in range(n)]


def _mk1(n, a, b):
    return [_val(a, b, i) for i in range(n)]


def load_expected(path):
    """Parse `name v0 v1 ...` lines from `agda-mlir-gen kernel-expected`."""
    expected = {}
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            parts = line.strip().split()
            if parts:
                expected[parts[0]] = [float(x) for x in parts[1:]]
    return expected


def fmt_input(shape, dtype, flat):
    """Format a tensor as an iree-run-module --input argument."""
    dims = "x".join(str(d) for d in shape)
    if dtype == "i32":
        vals = " ".join(str(int(v)) for v in flat)
    else:
        vals = " ".join(repr(float(v)) for v in flat)
    return f"{dims}x{dtype}=[{vals}]"


def parse_iree_outputs(stdout):
    """Parse result tensors from `iree-run-module` stdout, one list per result."""
    results = []
    for line in stdout.splitlines():
        if "=" in line and not line.startswith("EXEC") and not line.startswith("result["):
            rhs = line.split("=", 1)[1]
            nums = re.findall(r"[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?", rhs)
            results.append([float(n) for n in nums])
    return results


def check_close(name, got, want, dtype, demoted=False):
    if len(got) != len(want):
        raise AssertionError(f"{name}: length mismatch got {len(got)} vs expected {len(want)}")
    if dtype == "f32":
        tol = 1e-4 if demoted else 1e-5
    else:
        tol = 1e-12
    max_err = 0.0
    for i, (g, w) in enumerate(zip(got, want)):
        if not math.isfinite(g) or not math.isfinite(w):
            raise AssertionError(f"{name}[{i}]: non-finite got={g}, want={w}")
        err = abs(g - w)
        if err > tol * abs(w) + (1e-5 if demoted else 1e-30):
            raise AssertionError(
                f"{name}[{i}] ({dtype}): got={g!r}, want={w!r} (err={err:.3e})"
            )
        if err > max_err:
            max_err = err
    return max_err


def run_kernel(vmfb, device, fn, inputs):
    cmd = ["iree-run-module", f"--device={device}", f"--module={vmfb}", f"--function={fn}"]
    for shape, dtype, flat in inputs:
        cmd.append(f"--input={fmt_input(shape, dtype, flat)}")
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    return parse_iree_outputs(proc.stdout)


def main():
    args = sys.argv[1:]
    demote_f64 = "--demote-f64" in args
    args = [a for a in args if a != "--demote-f64"]
    if len(args) != 3:
        print(f"usage: {sys.argv[0]} <module.vmfb> <expected.txt> <device> [--demote-f64]", file=sys.stderr)
        return 2
    vmfb, exp_path, device = args[0], args[1], args[2]
    expected = load_expected(exp_path)

    idx = [(i * 3 + 1) % 4 for i in range(5)]

    # (fn_name, inputs, [(out_index, expected_key, dtype), ...])
    cases = [
        ("matmul_f32",
         [((4, 3), "f32", _mk2(4, 3, 3, 1)), ((3, 5), "f32", _mk2(3, 5, 5, 2))],
         [(0, "matmul_f32", "f32")]),
        ("softmax_f64",
         [((3, 4), "f64", _mk2(3, 4, 2, 3))],
         [(0, "softmax_f64", "f64")]),
        ("dense_relu_f32",
         [((4, 3), "f32", _mk2(4, 3, 3, 1)), ((3, 5), "f32", _mk2(3, 5, 5, 2)), ((5,), "f32", _mk1(5, 7, 1))],
         [(0, "dense_relu_f32", "f32")]),
        ("grad_matmul_f64",
         [((3, 4), "f64", _mk2(3, 4, 3, 1)), ((4, 2), "f64", _mk2(4, 2, 5, 2))],
         [(0, "grad_matmul_f64_0", "f64"), (1, "grad_matmul_f64_1", "f64")]),
        ("math_ops_f64",
         [((4,), "f64", _mk1(4, 3, 1)), ((4,), "f64", _mk1(4, 5, 2))],
         [(0, "math_ops_f64", "f64")]),
        ("grad_math_f64",
         [((4,), "f64", _mk1(4, 3, 1)), ((4,), "f64", _mk1(4, 5, 2))],
         [(0, "grad_math_f64_0", "f64"), (1, "grad_math_f64_1", "f64")]),
        ("grad_gather_f64",
         [((4, 2), "f64", _mk2(4, 2, 3, 1)), ((5,), "i32", idx)],
         [(0, "grad_gather_f64_0", "f64")]),
        ("grad_struct_f64",
         [((2, 3), "f64", _mk2(2, 3, 3, 1)), ((2, 3), "f64", _mk2(2, 3, 5, 2))],
         [(0, "grad_struct_f64_0", "f64"), (1, "grad_struct_f64_1", "f64")]),
    ]

    total = 0
    for fn, inputs, checks in cases:
        eff_inputs = [
            (shape, "f32" if (demote_f64 and dt == "f64") else dt, flat)
            for shape, dt, flat in inputs
        ]
        outs = run_kernel(vmfb, device, fn, eff_inputs)
        max_err = 0.0
        n_elems = 0
        for idx_out, key, dtype in checks:
            eff_dt = "f32" if (demote_f64 and dtype == "f64") else dtype
            err = check_close(key, outs[idx_out], expected[key], eff_dt, demoted=(demote_f64 and dtype == "f64"))
            if err > max_err:
                max_err = err
            n_elems += len(expected[key])
        total += n_elems
        print(f"  iree[{device}] {fn}: ok ({n_elems} elems, max_err={max_err:.2e})")

    print(f"ok: all {len(cases)} IREE kernels ({total} elements) agree with oracle on {device}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
