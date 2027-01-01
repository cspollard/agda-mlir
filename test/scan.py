#!/usr/bin/env python3
"""Verify emitted stratified Scan C-ABI kernels (loss ∘ scan) against the
Agda Float oracle and central finite differences.

Usage:
  python3 test/scan.py LIB EXPECTED
"""

import ctypes
import sys

from kernel import call_kernel


def load_expected(path):
    out = {}
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            parts = line.split()
            out[parts[0]] = [float(x) for x in parts[1:]]
    return out


def check_close(label, got, want, tol=1e-12):
    assert len(got) == len(want), f"{label}: len {len(got)} != {len(want)}"
    max_err = max(abs(a - b) for a, b in zip(got, want))
    if max_err > tol:
        print(f"FAIL: {label} max_err={max_err:.3e} > tol={tol:.1e}")
        print(f"  got : {got}")
        print(f"  want: {want}")
        sys.exit(1)
    print(f"ok: {label} (max_err={max_err:.3e})")


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: scan.py LIB EXPECTED")
    lib_path, exp_path = sys.argv[1], sys.argv[2]
    lib = ctypes.CDLL(lib_path)
    expected = load_expected(exp_path)

    steps = 4
    z = 3
    # Deterministic inputs matching src/Testing/Scan.agda
    p_in = [(i + 1.0) * 0.4 for i in range(z)]
    xs_in = [
        (k * 0.15 - 0.2) * (i + 1.0)
        for k in range(steps)
        for i in range(z)
    ]
    h0_in = [i * 0.3 + 0.2 for i in range(z)]
    c0_in = [i * 0.2 - 0.1 for i in range(z)]

    def call_val(p, xs, h0, c0):
        (val,) = call_kernel(
            lib,
            "scan_prog",
            [
                (p, (z,), "f64"),
                (xs, (steps, z), "f64"),
                (h0, (z,), "f64"),
                (c0, (z,), "f64"),
            ],
            [((), "f64")],
        )
        return val

    # 1. Forward composed loss ∘ scan
    val = call_val(p_in, xs_in, h0_in, c0_in)
    check_close("scan_prog vs oracle", val, expected["scan_prog"], tol=1e-12)

    # 2. Reverse-mode gradient via AD.Scan.Lin.Emit.gradᵉ
    dp, dxs, dh0, dc0 = call_kernel(
        lib,
        "scan_prog_grad",
        [
            (p_in, (z,), "f64"),
            (xs_in, (steps, z), "f64"),
            (h0_in, (z,), "f64"),
            (c0_in, (z,), "f64"),
        ],
        [
            ((z,), "f64"),
            ((steps, z), "f64"),
            ((z,), "f64"),
            ((z,), "f64"),
        ],
    )
    check_close("scan_prog_grad_p vs oracle", dp, expected["scan_prog_grad_p"], tol=1e-12)
    check_close("scan_prog_grad_x vs oracle", dxs, expected["scan_prog_grad_x"], tol=1e-12)
    check_close("scan_prog_grad_h vs oracle", dh0, expected["scan_prog_grad_h"], tol=1e-12)
    check_close("scan_prog_grad_c vs oracle", dc0, expected["scan_prog_grad_c"], tol=1e-12)

    # 3. Independent check: central finite differences of scan_prog
    eps = 1e-6

    def fd_arg(idx, base):
        out = []
        for j in range(len(base)):
            args_p = [list(p_in), list(xs_in), list(h0_in), list(c0_in)]
            args_m = [list(p_in), list(xs_in), list(h0_in), list(c0_in)]
            args_p[idx][j] += eps
            args_m[idx][j] -= eps
            out.append((call_val(*args_p)[0] - call_val(*args_m)[0]) / (2.0 * eps))
        return out

    check_close("scan_prog_grad_p vs finite diff", dp, fd_arg(0, p_in), tol=1e-6)
    check_close("scan_prog_grad_x vs finite diff", dxs, fd_arg(1, xs_in), tol=1e-6)
    check_close("scan_prog_grad_h vs finite diff", dh0, fd_arg(2, h0_in), tol=1e-6)
    check_close("scan_prog_grad_c vs finite diff", dc0, fd_arg(3, c0_in), tol=1e-6)


if __name__ == "__main__":
    main()
