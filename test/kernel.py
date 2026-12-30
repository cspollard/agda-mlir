#!/usr/bin/env python3
"""Minimal Python ctypes harness for agda-mlir C-ABI kernels (llvm.emit_c_interface).

Works with pure Python stdlib (ctypes); NumPy is not required.

Usage:
  python3 test/kernel.py --test LIB EXPECTED
  python3 test/kernel.py --bench-matmul LIB N REPS
"""

import ctypes
import math
import sys
import time

_LIBC = ctypes.CDLL(None)
_LIBC.free.argtypes = [ctypes.c_void_p]
_LIBC.free.restype = None

_CTYPE = {
    "f32": ctypes.c_float,
    "f64": ctypes.c_double,
    "i32": ctypes.c_int32,
    "i64": ctypes.c_int64,
}

_MEMREF_CACHE = {}


def memref_type(rank):
    """Return a ctypes.Structure matching MLIR's ranked MemRefDescriptor."""
    if rank not in _MEMREF_CACHE:
        if rank == 0:
            fields = [
                ("allocated", ctypes.c_void_p),
                ("aligned", ctypes.c_void_p),
                ("offset", ctypes.c_int64),
            ]
        else:
            fields = [
                ("allocated", ctypes.c_void_p),
                ("aligned", ctypes.c_void_p),
                ("offset", ctypes.c_int64),
                ("sizes", ctypes.c_int64 * rank),
                ("strides", ctypes.c_int64 * rank),
            ]
        cls = type(f"MemRef{rank}D", (ctypes.Structure,), {"_fields_": fields})
        _MEMREF_CACHE[rank] = cls
    return _MEMREF_CACHE[rank]


def make_input(values, shape, dtype):
    """Create a (backing_array, MemRefDescriptor) pair for row-major input data."""
    n = 1
    for d in shape:
        n *= d
    assert len(values) == n, f"expected {n} values for shape {shape}, got {len(values)}"
    ctype = _CTYPE[dtype]
    buf = (ctype * n)(*values)
    ptr = ctypes.cast(buf, ctypes.c_void_p).value
    rank = len(shape)
    mty = memref_type(rank)
    if rank == 0:
        return buf, mty(ptr, ptr, 0)
    strides = [1] * rank
    for i in range(rank - 2, -1, -1):
        strides[i] = strides[i + 1] * shape[i + 1]
    return buf, mty(
        ptr,
        ptr,
        0,
        (ctypes.c_int64 * rank)(*shape),
        (ctypes.c_int64 * rank)(*strides),
    )


def _read_memref(mr, shape, dtype):
    """Copy a returned MemRef into a Python list and return (values, allocated_ptr)."""
    n = 1
    for d in shape:
        n *= d
    ctype = _CTYPE[dtype]
    ptr = ctypes.cast(mr.aligned, ctypes.POINTER(ctype))
    offset = mr.offset
    out = [ptr[offset + i] for i in range(n)]
    return out, mr.allocated


def call_kernel(lib, name, inputs, out_specs):
    """Invoke @_mlir_ciface_<name> with typed inputs and return list(s) of outputs.

    inputs: list of (values, shape, dtype)
    out_specs: list of (shape, dtype)
    """
    fn = getattr(lib, f"_mlir_ciface_{name}")
    keepalive = []
    in_mrs = []
    in_ptrs = set()
    for vals, shape, dtype in inputs:
        buf, mr = make_input(vals, shape, dtype)
        keepalive.append(buf)
        in_mrs.append(mr)
        if mr.allocated:
            in_ptrs.add(mr.allocated)

    if len(out_specs) == 1:
        shape, dtype = out_specs[0]
        out_struct = memref_type(len(shape))()
        fn(ctypes.byref(out_struct), *[ctypes.byref(m) for m in in_mrs])
        vals, alloc = _read_memref(out_struct, shape, dtype)
        if alloc and alloc not in in_ptrs:
            _LIBC.free(alloc)
        return [vals]

    fields = [(f"r{i}", memref_type(len(shape))) for i, (shape, _) in enumerate(out_specs)]
    ret_cls = type(f"RetStruct_{len(out_specs)}", (ctypes.Structure,), {"_fields_": fields})
    out_struct = ret_cls()
    fn(ctypes.byref(out_struct), *[ctypes.byref(m) for m in in_mrs])
    results = []
    to_free = set()
    for i, (shape, dtype) in enumerate(out_specs):
        vals, alloc = _read_memref(getattr(out_struct, f"r{i}"), shape, dtype)
        results.append(vals)
        if alloc and alloc not in in_ptrs:
            to_free.add(alloc)
    for ptr in to_free:
        _LIBC.free(ptr)
    return results


def _val(a, b, k):
    return float(((k * a + b) % 11) - 5)


def _mk2(m, n, a, b):
    return [_val(a, b, i * n + j) for i in range(m) for j in range(n)]


def _mk1(n, a, b):
    return [_val(a, b, i) for i in range(n)]


def _check_close(name, got, want, dtype):
    assert len(got) == len(want), f"{name}: length {len(got)} != {len(want)}"
    tol = 1e-5 if dtype == "f32" else 1e-12
    for i, (g, w) in enumerate(zip(got, want)):
        if not math.isfinite(g) or not math.isfinite(w):
            raise AssertionError(f"{name}[{i}]: non-finite got={g}, want={w}")
        if abs(g - w) > tol * abs(w) + 1e-30:
            raise AssertionError(f"{name}[{i}] ({dtype}): got={g}, want={w}")


def run_test(lib_path, expected_path):
    lib = ctypes.CDLL(lib_path)
    expected = {}
    with open(expected_path) as f:
        for line in f:
            parts = line.strip().split()
            if parts:
                expected[parts[0]] = [float(x) for x in parts[1:]]

    # 1. matmul_f32
    [out_mm] = call_kernel(
        lib,
        "matmul_f32",
        [(_mk2(4, 3, 3, 1), (4, 3), "f32"), (_mk2(3, 5, 5, 2), (3, 5), "f32")],
        [((4, 5), "f32")],
    )
    _check_close("matmul_f32", out_mm, expected["matmul_f32"], "f32")

    # 2. softmax_f64
    [out_sm] = call_kernel(
        lib,
        "softmax_f64",
        [(_mk2(3, 4, 2, 3), (3, 4), "f64")],
        [((3, 4), "f64")],
    )
    _check_close("softmax_f64", out_sm, expected["softmax_f64"], "f64")

    # 3. dense_relu_f32
    [out_dr] = call_kernel(
        lib,
        "dense_relu_f32",
        [
            (_mk2(4, 3, 3, 1), (4, 3), "f32"),
            (_mk2(3, 5, 5, 2), (3, 5), "f32"),
            (_mk1(5, 7, 1), (5,), "f32"),
        ],
        [((4, 5), "f32")],
    )
    _check_close("dense_relu_f32", out_dr, expected["dense_relu_f32"], "f32")

    # 4. grad_matmul_f64 (multi-output reverse-mode gradient)
    g0, g1 = call_kernel(
        lib,
        "grad_matmul_f64",
        [(_mk2(3, 4, 3, 1), (3, 4), "f64"), (_mk2(4, 2, 5, 2), (4, 2), "f64")],
        [((3, 4), "f64"), ((4, 2), "f64")],
    )
    _check_close("grad_matmul_f64_0", g0, expected["grad_matmul_f64_0"], "f64")
    _check_close("grad_matmul_f64_1", g1, expected["grad_matmul_f64_1"], "f64")

    # 5. math_ops_f64 (tanh, log1p, expm1, absf, erf, floor, ceil, powf, atan2, gelu)
    [out_math] = call_kernel(
        lib,
        "math_ops_f64",
        [(_mk1(4, 3, 1), (4,), "f64"), (_mk1(4, 5, 2), (4,), "f64")],
        [((4,), "f64")],
    )
    _check_close("math_ops_f64", out_math, expected["math_ops_f64"], "f64")

    # 6. grad_math_f64 (reverse-mode AD of smooth math.* composite)
    gm0, gm1 = call_kernel(
        lib,
        "grad_math_f64",
        [(_mk1(4, 3, 1), (4,), "f64"), (_mk1(4, 5, 2), (4,), "f64")],
        [((4,), "f64"), ((4,), "f64")],
    )
    _check_close("grad_math_f64_0", gm0, expected["grad_math_f64_0"], "f64")
    _check_close("grad_math_f64_1", gm1, expected["grad_math_f64_1"], "f64")

    # 7. grad_gather_f64 (reverse-mode AD through gather -> scatterAdd)
    idx = [(i * 3 + 1) % 4 for i in range(5)]
    gg0, _gg1 = call_kernel(
        lib,
        "grad_gather_f64",
        [(_mk2(4, 2, 3, 1), (4, 2), "f64"), (idx, (5,), "i32")],
        [((4, 2), "f64"), ((5,), "i32")],
    )
    _check_close("grad_gather_f64_0", gg0, expected["grad_gather_f64_0"], "f64")

    # 8. grad_struct_f64 (reverse-mode AD through concat, pad, slice, reshape)
    gs0, gs1 = call_kernel(
        lib,
        "grad_struct_f64",
        [(_mk2(2, 3, 3, 1), (2, 3), "f64"), (_mk2(2, 3, 5, 2), (2, 3), "f64")],
        [((2, 3), "f64"), ((2, 3), "f64")],
    )
    _check_close("grad_struct_f64_0", gs0, expected["grad_struct_f64_0"], "f64")
    _check_close("grad_struct_f64_1", gs1, expected["grad_struct_f64_1"], "f64")

    total = (
        len(out_mm) + len(out_sm) + len(out_dr) + len(g0) + len(g1)
        + len(out_math) + len(gm0) + len(gm1) + len(gg0) + len(gs0) + len(gs1)
    )
    print(f"ok: 8 C-ABI kernels ({total} output elements) agree with the oracle")


def run_bench_matmul(lib_path, n, reps):
    lib = ctypes.CDLL(lib_path)
    a_vals = [float((7 * i + 3 * j + 1) % 11) for i in range(n) for j in range(n)]
    b_vals = [float((5 * i + 2 * j + 1) % 13) for i in range(n) for j in range(n)]
    a_buf, ma = make_input(a_vals, (n, n), "f32")
    b_buf, mb = make_input(b_vals, (n, n), "f32")
    fn = lib._mlir_ciface_matmul
    m2 = memref_type(2)

    # Warmup + exactness check on 3 entries (same as Testing.Bench)
    out = m2()
    fn(ctypes.byref(out), ctypes.byref(ma), ctypes.byref(mb))
    res, alloc = _read_memref(out, (n, n), "f32")
    if alloc:
        _LIBC.free(alloc)
    for (r, c) in [(0, 0), (n - 1, n - 1), (n // 2, n // 3)]:
        want = sum(
            float((7 * r + 3 * k + 1) % 11) * float((5 * k + 2 * c + 1) % 13)
            for k in range(n)
        )
        got = res[r * n + c]
        assert got == want, f"matmul[{r},{c}]: got {got}, want {want}"

    t0 = time.perf_counter()
    for _ in range(reps):
        out = m2()
        fn(ctypes.byref(out), ctypes.byref(ma), ctypes.byref(mb))
        if out.allocated:
            _LIBC.free(out.allocated)
    dt = (time.perf_counter() - t0) / reps
    gflops = (2.0 * n * n * n) / dt / 1e9
    print(f"n={n} reps={reps} time={dt*1e3:.3f} ms  {gflops:.1f} GF/s (exact check ok)")
    _ = (a_buf, b_buf)


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--test":
        run_test(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 5 and sys.argv[1] == "--bench-matmul":
        run_bench_matmul(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
    else:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
