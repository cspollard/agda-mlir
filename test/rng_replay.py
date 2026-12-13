# NumPy replay of NN.Random: the hash, the uniforms, Box-Muller normals
# and He initialisation, as the emitted programs compute them.  The hash
# and uniforms are exact (bit for bit); normals use NumPy's log, sqrt,
# cos and sin, which agree with the platform libm only to an ulp or so
# (sqrt exactly), so normals agree within a tolerance.
import numpy as np

def lowbias32(x):
    x = x.astype(np.uint32)
    with np.errstate(over="ignore"):
        x ^= x >> np.uint32(16); x *= np.uint32(0x7feb352d)
        x ^= x >> np.uint32(15); x *= np.uint32(0x846ca68b)
        x ^= x >> np.uint32(16)
    return x

def h(k, c):
    """hash(k, c) = L(k xor L(c + 0x9e3779b9)), on uint32."""
    with np.errstate(over="ignore"):
        return lowbias32(np.uint32(k) ^ lowbias32(np.asarray(c, dtype=np.uint32) + np.uint32(0x9e3779b9)))

def split(k):
    return int(h(k, 0)), int(h(k, 1))

def uni32(k, c):
    """uniform32At: (bits >> 8) * 2^-24 at counters c."""
    return (h(k, c) >> np.uint32(8)).astype(np.float32) / np.float32(2 ** 24)

def uni64(k, c):
    """uniform64At: ((a >> 5) * 2^26 + (b >> 6)) * 2^-53, a, b at 2c, 2c + 1."""
    c = np.asarray(c, dtype=np.uint64)
    a = h(k, (2 * c).astype(np.uint32)) >> np.uint32(5)
    b = h(k, (2 * c + 1).astype(np.uint32)) >> np.uint32(6)
    return (a.astype(np.float64) * 67108864.0 + b.astype(np.float64)) / 9007199254740992.0

def box_muller(ty, k, n):
    """normal and normal' at float type ty (np.float32 / np.float64), n samples."""
    if ty == np.float32:
        uni, one, two_pi = uni32, np.float32(1), np.float32(13176795) / np.float32(2097152)
    else:
        uni, one, two_pi = uni64, 1.0, 7074237752028440.0 / 1125899906842624.0
    c = np.arange(n, dtype=np.uint64)
    u1, u2 = uni(k, (2 * c).astype(np.uint32)), uni(k, (2 * c + 1).astype(np.uint32))
    t = np.log(one - u1)
    r = np.sqrt(ty(0) - (t + t))
    th = two_pi * u2
    return (r * np.cos(th)).astype(ty), (r * np.sin(th)).astype(ty)

def he(ty, k, shape, fan_in):
    """NN.Random.he: normal * sqrt(2 / fan_in), row-major on shape."""
    z = box_muller(ty, k, int(np.prod(shape)))[0]
    return (z * np.sqrt(ty(2) / ty(fan_in))).astype(ty).reshape(shape)
