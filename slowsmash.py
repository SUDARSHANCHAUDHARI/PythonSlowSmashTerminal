#!/usr/bin/env python3
"""A drinking glass slides off a wooden table and breaks on a tiled kitchen floor, in slow motion (truecolor half blocks).

Run:       python3 slowsmash.py [--speed 0.04|0.1|0.25] [--force F] [--bounce B] [--seed N]
Snapshot:  python3 slowsmash.py --at 0.7 [same options]   (one plain-text frame of the clip at T seconds)
Checks:    python3 slowsmash.py --selftest | --dump-pieces | --dump-sim | --dump-play

Keys:  Left/Right step 1/120 s (Shift x10) · N new drop · S slow motion · F/f force · B/b bounce · Space pause · Q/Esc quit
Mouse: move or click left and right over the picture to scrub; playback resumes 2.5 s after the last scrub.

The PAGE section below is a line-for-line port of the pure code in the three.js page (ThreeJSSlowSmash/index.html):
wallPiece, makePieces, contact, stepBody, simulate, buildCameraPath, placeCamera, showFrame, setTime and frame(), and
the three.js r170 Vector3/Quaternion methods they call. checks/js-twin.mjs runs the page's own functions and compares.
"""
import argparse
import base64
import json
import math
import os
import random
import re
import select
import shutil
import signal
import struct
import sys
import time
import zlib
from array import array
from decimal import ROUND_HALF_UP, Decimal

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None

CONTROL = False      # --selftest-control: gravity halved inside simulate(), so the timing and floor checks must fail


def lehmer(seed):
    """The seeded rand of the page's checks/sim-check.mjs: s = s * 16807 % 2147483647, returned as s / 2147483647."""
    s = seed

    def rand():
        nonlocal s
        s = (s * 16807) % 2147483647
        return s / 2147483647
    return rand


# ================================ JS MATH ================================
# The floor contacts are chaotic: two bounces that differ in the last bit of one sin() end centimetres apart a second
# later. CPython's libm and V8 round differently in the last bit, so the PAGE code below calls these instead of math.*:
# Math.hypot exactly as V8 computes it (normalise by the largest, then a Kahan sum), and fdlibm's sin, cos, exp and atan2.
# checks/js-twin.mjs installs the same fdlibm functions into the page's Math, so both sides run the same arithmetic.
def _words(x):
    b = struct.unpack("<Q", struct.pack("<d", x))[0]
    hi = b >> 32
    return (hi - (1 << 32) if hi & 0x80000000 else hi), b & 0xFFFFFFFF


def _from_words(hi, lo):
    return struct.unpack("<d", struct.pack("<Q", ((hi & 0xFFFFFFFF) << 32) | (lo & 0xFFFFFFFF)))[0]


def js_hypot(*args):
    """V8's Math.hypot: normalise by the largest argument, Kahan-sum the squares, sqrt, scale back."""
    vals = [abs(v) for v in args]
    mx, nan = 0.0, False
    for v in vals:
        if v != v:
            nan = True
        elif v > mx:
            mx = v
    if mx == math.inf:
        return math.inf
    if nan:
        return math.nan
    if mx == 0:
        return 0.0
    s = comp = 0.0
    for v in vals:
        n = v / mx
        summand = n * n - comp
        pre = s + summand
        comp = (pre - s) - summand
        s = pre
    return math.sqrt(s) * mx


def js_round(x):
    """Math.round: the nearest integer, halves toward +infinity."""
    f = math.floor(x)
    return f + 1 if x - f >= 0.5 else f


def js_to_fixed(x, digits):
    """Number.prototype.toFixed: the exact binary value rounded half away from zero; -0 prints as 0."""
    if x == 0:
        x = 0.0
    return str(Decimal(x).quantize(Decimal(1).scaleb(-digits), rounding=ROUND_HALF_UP))


_S1, _S2, _S3, _S4, _S5, _S6 = (-1.66666666666666324348e-01, 8.33333333332248946124e-03, -1.98412698298579493134e-04,
                                2.75573137070700676789e-06, -2.50507602534068634195e-08, 1.58969099521155010221e-10)
_C1, _C2, _C3, _C4, _C5, _C6 = (4.16666666666666019037e-02, -1.38888888888741095749e-03, 2.48015872894767294178e-05,
                                -2.75573143513906633035e-07, 2.08757232129817482790e-09, -1.13596475577881948265e-11)


def _k_sin(x, y, iy):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix < 0x3E400000 and int(x) == 0:
        return x
    z = x * x
    v = z * x
    r = _S2 + z * (_S3 + z * (_S4 + z * (_S5 + z * _S6)))
    if iy == 0:
        return x + v * (_S1 + z * r)
    return x - ((z * (0.5 * y - v * r) - y) - v * _S1)


def _k_cos(x, y):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix < 0x3E400000 and int(x) == 0:
        return 1.0
    z = x * x
    r = z * (_C1 + z * (_C2 + z * (_C3 + z * (_C4 + z * (_C5 + z * _C6)))))
    if ix < 0x3FD33333:
        return 1.0 - (0.5 * z - (z * r - x * y))
    qx = 0.28125 if ix > 0x3FE90000 else _from_words(ix - 0x00200000, 0)
    iz = 0.5 * z - qx
    a = 1.0 - qx
    return a - (iz - (z * r - x * y))


_NPIO2_HW = [0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C, 0x4025FDBB, 0x402921FB,
             0x402C463A, 0x402F6A7A, 0x4031475C, 0x4032D97C, 0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB,
             0x403AB41B, 0x403C463A, 0x403DD85A, 0x403F6A7A, 0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C,
             0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB, 0x404858EB, 0x404921FB]
_INVPIO2 = 6.36619772367581382433e-01
_PIO2_1, _PIO2_1T = 1.57079632673412561417e+00, 6.07710050650619224932e-11
_PIO2_2, _PIO2_2T = 6.07710050630396597660e-11, 2.02226624879595063154e-21
_PIO2_3, _PIO2_3T = 2.02226624871116645580e-21, 8.47842766036889956997e-32


def _rem_pio2(x):
    """x = n pi/2 + y0 + y1 for |x| up to 2^19 pi/2 (fdlibm's medium-size reduction)."""
    hx = _words(x)[0]
    ix = hx & 0x7FFFFFFF
    if ix < 0x4002D97C:
        if hx > 0:
            z = x - _PIO2_1
            if ix != 0x3FF921FB:
                y0 = z - _PIO2_1T
                return 1, y0, (z - y0) - _PIO2_1T
            z -= _PIO2_2
            y0 = z - _PIO2_2T
            return 1, y0, (z - y0) - _PIO2_2T
        z = x + _PIO2_1
        if ix != 0x3FF921FB:
            y0 = z + _PIO2_1T
            return -1, y0, (z - y0) + _PIO2_1T
        z += _PIO2_2
        y0 = z + _PIO2_2T
        return -1, y0, (z - y0) + _PIO2_2T
    if ix > 0x413921FB:
        return None                     # past 2^19 pi/2: never reached by this page's angles
    t = abs(x)
    n = int(t * _INVPIO2 + 0.5)
    fn = float(n)
    r = t - fn * _PIO2_1
    w = fn * _PIO2_1T
    if n < 32 and ix != _NPIO2_HW[n - 1]:
        y0 = r - w
    else:
        j = ix >> 20
        y0 = r - w
        i = j - ((_words(y0)[0] >> 20) & 0x7FF)
        if i > 16:
            t = r
            w = fn * _PIO2_2
            r = t - w
            w = fn * _PIO2_2T - ((t - r) - w)
            y0 = r - w
            i = j - ((_words(y0)[0] >> 20) & 0x7FF)
            if i > 49:
                t = r
                w = fn * _PIO2_3
                r = t - w
                w = fn * _PIO2_3T - ((t - r) - w)
                y0 = r - w
    y1 = (r - y0) - w
    if hx < 0:
        return -n, -y0, -y1
    return n, y0, y1


def js_sin(x):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return _k_sin(x, 0.0, 0)
    if ix >= 0x7FF00000:
        return x - x
    red = _rem_pio2(x)
    if red is None:
        return math.sin(x)
    n, y0, y1 = red
    n &= 3
    if n == 0:
        return _k_sin(y0, y1, 1)
    if n == 1:
        return _k_cos(y0, y1)
    if n == 2:
        return -_k_sin(y0, y1, 1)
    return -_k_cos(y0, y1)


def js_cos(x):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return _k_cos(x, 0.0)
    if ix >= 0x7FF00000:
        return x - x
    red = _rem_pio2(x)
    if red is None:
        return math.cos(x)
    n, y0, y1 = red
    n &= 3
    if n == 0:
        return _k_cos(y0, y1)
    if n == 1:
        return -_k_sin(y0, y1, 1)
    if n == 2:
        return -_k_cos(y0, y1)
    return _k_sin(y0, y1, 1)


_LN2HI, _LN2LO = (6.93147180369123816490e-01, -6.93147180369123816490e-01), (1.90821492927058770002e-10, -1.90821492927058770002e-10)
_INVLN2 = 1.44269504088896338700e+00
_P1, _P2, _P3, _P4, _P5 = (1.66666666666666019037e-01, -2.77777777770155933842e-03, 6.61375632143793436117e-05,
                           -1.65339022054652515390e-06, 4.13813679705723846039e-08)


def js_exp(x):
    hx = _words(x)[0]
    xsb = (hx >> 31) & 1
    hx &= 0x7FFFFFFF
    if hx >= 0x40862E42:
        return math.exp(x)            # |x| >= 709.78: overflow, underflow or not finite (never reached here)
    k, hi, lo = 0, 0.0, 0.0
    if hx > 0x3FD62E42:
        if hx < 0x3FF0A2B2:
            if x == 1.0:
                return 2.718281828459045
            hi = x - _LN2HI[xsb]
            lo = _LN2LO[xsb]
            k = 1 - xsb - xsb
        else:
            k = int(_INVLN2 * x + (0.5, -0.5)[xsb])
            t = float(k)
            hi = x - t * _LN2HI[0]
            lo = t * _LN2LO[0]
        x = hi - lo
    elif hx < 0x3E300000:
        return 1.0 + x
    t = x * x
    twopk = _from_words(0x3FF00000 + (k << 20), 0) if k >= -1021 else _from_words(0x3FF00000 + ((k + 1000) << 20), 0)
    c = x - t * (_P1 + t * (_P2 + t * (_P3 + t * (_P4 + t * _P5))))
    if k == 0:
        return 1.0 - ((x * c) / (c - 2.0) - x)
    y = 1.0 - ((lo - (x * c) / (2.0 - c)) - hi)
    if k >= -1021:
        if k == 1024:
            return y * 2.0 * 8.988465674311579539e307
        return y * twopk
    return y * twopk * 9.33263618503218878990e-302


_ATANHI = (4.63647609000806093515e-01, 7.85398163397448278999e-01, 9.82793723247329054082e-01, 1.57079632679489655800e+00)
_ATANLO = (2.26987774529616870924e-17, 3.06161699786838301793e-17, 1.39033110312309984516e-17, 6.12323399573676603587e-17)
_AT = (3.33333333333329318027e-01, -1.99999999998764832476e-01, 1.42857142725034663711e-01, -1.11111104054623557880e-01,
       9.09088713343650656196e-02, -7.69187620504482999495e-02, 6.66107313738753120669e-02, -5.83357013379057348645e-02,
       4.97687799461593236017e-02, -3.65315727442169155270e-02, 1.62858201153657823623e-02)


def _atan(x):
    hx = _words(x)[0]
    ix = hx & 0x7FFFFFFF
    if ix >= 0x44100000:
        if x != x:
            return x
        return _ATANHI[3] + _ATANLO[3] if hx > 0 else -_ATANHI[3] - _ATANLO[3]
    if ix < 0x3FDC0000:
        if ix < 0x3E400000:
            return x
        idx = -1
    else:
        x = abs(x)
        if ix < 0x3FF30000:
            if ix < 0x3FE60000:
                idx, x = 0, (2.0 * x - 1.0) / (2.0 + x)
            else:
                idx, x = 1, (x - 1.0) / (x + 1.0)
        elif ix < 0x40038000:
            idx, x = 2, (x - 1.5) / (1.0 + 1.5 * x)
        else:
            idx, x = 3, -1.0 / x
    z = x * x
    w = z * z
    s1 = z * (_AT[0] + w * (_AT[2] + w * (_AT[4] + w * (_AT[6] + w * (_AT[8] + w * _AT[10])))))
    s2 = w * (_AT[1] + w * (_AT[3] + w * (_AT[5] + w * (_AT[7] + w * _AT[9]))))
    if idx < 0:
        return x - x * (s1 + s2)
    z = _ATANHI[idx] - ((x * (s1 + s2) - _ATANLO[idx]) - x)
    return -z if hx < 0 else z


_PI, _PI_O_2, _PI_LO = 3.1415926535897931160E+00, 1.5707963267948965580E+00, 1.2246467991473531772E-16


def js_atan2(y, x):
    if x != x or y != y:
        return x + y
    hx, lx = _words(x)
    ix = hx & 0x7FFFFFFF
    hy, ly = _words(y)
    iy = hy & 0x7FFFFFFF
    if x == 1.0:
        return _atan(y)
    m = ((hy >> 31) & 1) | ((hx >> 30) & 2)
    if (iy | ly) == 0:
        return y if m < 2 else (_PI if m == 2 else -_PI)
    if (ix | lx) == 0:
        return -_PI_O_2 if hy < 0 else _PI_O_2
    if ix == 0x7FF00000 or iy == 0x7FF00000:
        return math.atan2(y, x)       # infinities (never reached here)
    k = (iy - ix) >> 20
    if k > 60:
        z = _PI_O_2 + 0.5 * _PI_LO
        m &= 1
    elif hx < 0 and k < -60:
        z = 0.0
    else:
        z = _atan(abs(y / x))
    if m == 0:
        return z
    if m == 1:
        return -z
    if m == 2:
        return _PI - (z - _PI_LO)
    return (z - _PI_LO) - _PI


# ================================ PAGE (port of index.html's pure code) ================================
PI = math.pi
EPSILON = 2.220446049250313e-16    # Number.EPSILON

# ---------- three.js r170 math, the methods the page's code calls (same operation order) ----------
def apply_quat(v, q):
    """Vector3.applyQuaternion, returned as a new tuple."""
    vx, vy, vz = v
    qx, qy, qz, qw = q
    tx = 2 * (qy * vz - qz * vy)
    ty = 2 * (qz * vx - qx * vz)
    tz = 2 * (qx * vy - qy * vx)
    return (vx + qw * tx + qy * tz - qz * ty, vy + qw * ty + qz * tx - qx * tz, vz + qw * tz + qx * ty - qy * tx)


def quat_mul(a, b):
    """Quaternion.multiplyQuaternions(a, b), [x, y, z, w]."""
    qax, qay, qaz, qaw = a
    qbx, qby, qbz, qbw = b
    return [qax * qbw + qaw * qbx + qay * qbz - qaz * qby,
            qay * qbw + qaw * qby + qaz * qbx - qax * qbz,
            qaz * qbw + qaw * qbz + qax * qby - qay * qbx,
            qaw * qbw - qax * qbx - qay * qby - qaz * qbz]


def quat_normalize(q):
    x, y, z, w = q
    ln = math.sqrt(x * x + y * y + z * z + w * w)
    if ln == 0:
        return [0, 0, 0, 1]
    ln = 1 / ln
    return [x * ln, y * ln, z * ln, w * ln]


def quat_from_euler(x, y, z):
    """Quaternion.setFromEuler for a new Euler(x, y, z) (order 'XYZ')."""
    c1, c2, c3 = js_cos(x / 2), js_cos(y / 2), js_cos(z / 2)
    s1, s2, s3 = js_sin(x / 2), js_sin(y / 2), js_sin(z / 2)
    return [s1 * c2 * c3 + c1 * s2 * s3, c1 * s2 * c3 - s1 * c2 * s3, c1 * c2 * s3 + s1 * s2 * c3, c1 * c2 * c3 - s1 * s2 * s3]


def quat_slerp(a, b, t):
    """qa.copy(a).slerp(b, t), returned as a new list."""
    if t == 0:
        return list(a)
    if t == 1:
        return list(b)
    x, y, z, w = a
    cos_half = w * b[3] + x * b[0] + y * b[1] + z * b[2]
    if cos_half < 0:
        ow, ox, oy, oz = -b[3], -b[0], -b[1], -b[2]
        cos_half = -cos_half
    else:
        ox, oy, oz, ow = b
    if cos_half >= 1.0:
        return [x, y, z, w]
    sqr_sin = 1.0 - cos_half * cos_half
    if sqr_sin <= EPSILON:
        s = 1 - t
        return quat_normalize([s * x + t * ox, s * y + t * oy, s * z + t * oz, s * w + t * ow])
    sin_half = math.sqrt(sqr_sin)
    half = js_atan2(sin_half, cos_half)
    ra = js_sin((1 - t) * half) / sin_half
    rb = js_sin(t * half) / sin_half
    return [x * ra + ox * rb, y * ra + oy * rb, z * ra + oz * rb, w * ra + ow * rb]


def cross(a, b):
    """Vector3.crossVectors(a, b)."""
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


# ---------- the glass (index.html lines 187-304) ----------
GH, R0, R1, WALL, BASE = 0.105, 0.031, 0.037, 0.0022, 0.007    # line 190: height, base and rim radius, wall, base (m)
COM_Y = 0.036                                                    # line 193: centre of mass above the bottom


def ro(h):                                                       # line 191
    return R0 + ((R1 - R0) * h) / GH


def ri(h):                                                       # line 192
    return ro(h) - WALL


class Piece:
    __slots__ = ("kind", "pos", "idx", "centroid", "local", "size", "contact_pts", "shape")

    def __init__(self, kind, pos, idx, shape=None):
        self.kind, self.pos, self.idx = kind, pos, idx
        self.shape = shape                      # wall pieces: (thA, thB, hA, hB), kept for the renderer


# One wall piece: the patch of the shell between two jagged angle boundaries (thA, thB, sampled along v) and two jagged
# height boundaries (hA, hB, sampled along u), with outer, inner and four cut faces (lines 195-234).
def wall_piece(th_a, th_b, h_a, h_b):
    nu, nv = len(h_a) - 1, len(th_a) - 1

    def at(iu, iv):
        u, v = iu / nu, iv / nv
        th = th_a[iv] + (th_b[iv] - th_a[iv]) * u
        h = h_a[iu] + (h_b[iu] - h_a[iu]) * v
        return th, h
    pos, idx = [], []

    def vert(th, h, inner):
        r = ri(h) if inner else ro(h)
        pos.extend((r * js_cos(th), h, r * js_sin(th)))
        return len(pos) // 3 - 1
    # Outer and inner surfaces (shared vertices, so they shade smooth).
    for inner in (False, True):
        base = len(pos) // 3
        for iv in range(nv + 1):
            for iu in range(nu + 1):
                vert(*at(iu, iv), inner)
        for iv in range(nv):
            for iu in range(nu):
                a = base + iv * (nu + 1) + iu
                b = a + 1
                c = a + nu + 1
                d = c + 1
                if inner:
                    idx.extend((a, b, c, b, d, c))
                else:
                    idx.extend((a, c, b, b, c, d))
    # Cut faces around the outline (own vertices, so the edges stay crisp).
    loop = []
    for iu in range(nu):
        loop.append(at(iu, 0))
    for iv in range(nv):
        loop.append(at(nu, iv))
    for iu in range(nu, 0, -1):
        loop.append(at(iu, nv))
    for iv in range(nv, 0, -1):
        loop.append(at(0, iv))
    for s in range(len(loop)):
        p, q = loop[s], loop[(s + 1) % len(loop)]
        a = vert(p[0], p[1], False)
        b = vert(q[0], q[1], False)
        c = vert(p[0], p[1], True)
        d = vert(q[0], q[1], True)
        idx.extend((a, b, c, b, d, c))
    return pos, idx


# Cut the tumbler into pieces: the thick base snaps off whole, and the wall breaks into sectors with jagged sides, each
# split at zero to two jagged heights, so some pieces are long splinters (lines 236-304).
CHIP_IDX = [0, 1, 2, 5, 4, 3, 0, 3, 1, 1, 3, 4, 1, 4, 2, 2, 4, 5, 2, 5, 0, 0, 5, 3]     # line 278


def make_pieces(rand):
    def jag(n, amp):
        return [(rand() - 0.5) * 2 * amp for _ in range(n + 1)]
    NU, NV = 6, 8
    sectors = 7 + math.floor(rand() * 3)
    cuts = []
    start = rand() * PI * 2
    for i in range(sectors):
        cuts.append(start + ((i + (rand() - 0.5) * 0.5) / sectors) * PI * 2)
    sides = [jag(NV, 0.09) for _ in cuts]       # jagged angle boundary, shared by the two sectors it splits
    pieces = []
    for i in range(sectors):
        a, b = cuts[i], (cuts[i + 1] if i + 1 < sectors else cuts[0] + PI * 2)
        th_a = [a + d * (0.3 if k == 0 or k == NV else 1) for k, d in enumerate(sides[i])]
        th_b = [b + d * (0.3 if k == 0 or k == NV else 1) for k, d in enumerate(sides[(i + 1) % sectors])]
        levels = [[BASE] * (NU + 1)]
        splits = math.floor(rand() * 3)
        heights = sorted([BASE + 0.015 + rand() * (GH - BASE - 0.03) for _ in range(splits)])
        for h in heights:
            levels.append([h + d for d in jag(NU, 0.006)])
        levels.append([GH] * (NU + 1))
        for k in range(len(levels) - 1):
            h_a, h_b = levels[k], levels[k + 1]
            if any(v - h_a[j] < 0.004 for j, v in enumerate(h_b)):
                continue                        # too thin to keep; its neighbours cover it
            pos, idx = wall_piece(th_a, th_b, h_a, h_b)
            pieces.append(Piece("wall", pos, idx, (th_a, th_b, h_a, h_b)))
    # The base: a solid disc, built in the page with LatheGeometry; here only its outline matters.
    base_pos = []
    for s in range(16):
        t = (s / 16) * PI * 2
        base_pos.extend((R0 * js_cos(t), 0, R0 * js_sin(t), ro(BASE) * js_cos(t), BASE, ro(BASE) * js_sin(t)))
    pieces.append(Piece("base", base_pos, None))
    # Small chips from the point of impact: thin triangles a few millimetres across.
    for _c in range(36):
        size = 0.003 + rand() * 0.008
        tri = []
        for k in range(3):
            t = (k / 3) * PI * 2 + (rand() - 0.5) * 1.2
            x = js_cos(t) * size * (0.6 + rand() * 0.6)
            y = js_sin(t) * size * (0.6 + rand() * 0.6)
            tri.append((x, y))
        pos = []
        for z in (-WALL / 2, WALL / 2):
            for x, y in tri:
                pos.extend((x, y, z))
        pieces.append(Piece("chip", pos, CHIP_IDX))
    # Centre each piece on its own centroid, and keep a few outline points for floor contact.
    for p in pieces:
        n = len(p.pos) // 3
        cx = cy = cz = 0
        for k in range(n):
            cx += p.pos[k * 3]
            cy += p.pos[k * 3 + 1]
            cz += p.pos[k * 3 + 2]
        p.centroid = [cx / n, cy / n, cz / n]
        p.local = []
        size = 0
        for k in range(n):
            v = (p.pos[k * 3] - p.centroid[0], p.pos[k * 3 + 1] - p.centroid[1], p.pos[k * 3 + 2] - p.centroid[2])
            p.local.append(v)
            size = max(size, js_hypot(*v))
        p.size = size
        # Every distinct corner touches the floor (cut faces repeat the surface vertices, so drop the repeats).
        seen = set()
        p.contact_pts = []
        for v in p.local:
            key = tuple(js_round(c * 1e5) for c in v)
            if key in seen:
                continue
            seen.add(key)
            p.contact_pts.append(v)
    return pieces


# ---------- the simulation (index.html lines 306-497) ----------
G, TABLE_Y, TABLE_EDGE = 9.8, 0.76, 0.0                # line 310
STEP, REC_EVERY = 1 / 240, 2                           # line 311
MAX_SPIN = (0.6 * PI) / (STEP * REC_EVERY)             # line 323: 0.6 of half a turn per recorded frame
UP = (0, 1, 0)                                         # line 324


class Body:
    __slots__ = ("piece", "pos", "quat", "vel", "ang", "pts", "invI")

    def __init__(self, piece, pos, vel, pts, invI):
        self.piece, self.pos, self.quat = piece, pos, [0, 0, 0, 1]
        self.vel, self.ang, self.pts, self.invI = vel, [0, 0, 0], pts, invI


# Impulse at a floor contact r (from the centre of mass), with restitution e and Coulomb friction mu (lines 326-344).
def contact(body, r, e, mu):
    rx, ry, rz = r
    ang, vel = body.ang, body.vel
    ax, ay, az = ang
    vcy = az * rx - ax * rz + vel[1]
    if vcy >= 0:
        return
    nx, ny, nz = ry * 0 - rz * 1, rz * 0 - rx * 0, rx * 1 - ry * 0        # rxn = r x UP
    j = (-(1 + e) * vcy) / (1 + body.invI * (nx * nx + ny * ny + nz * nz))
    vel[1] += j
    k = body.invI * j
    ax += nx * k
    ay += ny * k
    az += nz * k
    ang[0], ang[1], ang[2] = ax, ay, az
    vcx = ay * rz - az * ry + vel[0]
    vcy = 0
    vcz = ax * ry - ay * rx + vel[2]
    slide = math.sqrt(vcx * vcx + vcy * vcy + vcz * vcz)
    if slide < 1e-6:
        return
    inv = 1 / slide
    vcx, vcy, vcz = vcx * inv, vcy * inv, vcz * inv
    nx, ny, nz = ry * vcz - rz * vcy, rz * vcx - rx * vcz, rx * vcy - ry * vcx
    jt = min(mu * j, slide / (1 + body.invI * (nx * nx + ny * ny + nz * nz)))
    dx, dy, dz = vcx * -jt, vcy * -jt, vcz * -jt
    vel[0] += dx
    vel[1] += dy
    vel[2] += dz
    invI = body.invI
    ang[0] += (ry * dz - rz * dy) * invI
    ang[1] += (rz * dx - rx * dz) * invI
    ang[2] += (rx * dy - ry * dx) * invI


# Advance one rigid body by dt: gravity, rotation, and the floor at y = 0 (lines 346-373).
def step_body(b, dt, e, g):
    vel, pos, ang = b.vel, b.pos, b.ang
    vel[1] -= g * dt
    pos[0] += vel[0] * dt
    pos[1] += vel[1] * dt
    pos[2] += vel[2] * dt
    w = math.sqrt(ang[0] * ang[0] + ang[1] * ang[1] + ang[2] * ang[2])
    if w > MAX_SPIN:                                   # keep it recordable; see MAX_SPIN
        k = MAX_SPIN / w
        ang[0] *= k
        ang[1] *= k
        ang[2] *= k
        w = MAX_SPIN
    if w > 1e-9:
        inv = 1 / w
        half = w * dt / 2
        s = js_sin(half)
        b.quat = quat_normalize(quat_mul([ang[0] * inv * s, ang[1] * inv * s, ang[2] * inv * s, js_cos(half)], b.quat))
    qx, qy, qz, qw = b.quat
    # The y of applyQuaternion for every point, written out (this loop is most of the simulation time).
    ys = [vy + qw * (2 * (qz * vx - qx * vz)) + qz * (2 * (qy * vz - qz * vy)) - qx * (2 * (qx * vy - qy * vx))
          for vx, vy, vz in b.pts]
    min_y = math.inf
    for y in ys:
        if y < min_y:
            min_y = y
    if min_y + pos[1] >= 0:
        return False
    # Push at the middle of every point touching the floor: one corner tips a piece, a flat face bounces it.
    lx = ly = lz = 0
    count = 0
    lim = min_y + 0.0005
    for p, y in zip(b.pts, ys):
        if y < lim:
            lx += p[0]
            ly += p[1]
            lz += p[2]
            count += 1
    inv = 1 / count
    low = apply_quat((lx * inv, ly * inv, lz * inv), b.quat)
    pos[1] -= min_y + pos[1]
    contact(b, low, e, 0.4)
    # Rolling and air losses while on the floor, so pieces come to rest.
    k = js_exp(-dt * 3)
    ang[0] *= k
    ang[1] *= k
    ang[2] *= k
    vel[0] *= js_exp(-dt * 1.2)
    vel[2] *= js_exp(-dt * 1.2)
    return True


class Rec:
    __slots__ = ("frames", "stride", "slide_end", "impact", "impact_point", "duration", "break_frame", "pieces")


DUST, DUST_LIFT = 260, 1e-5                            # lines 378 and 396
SLIDE_SPEED = 0.55                                     # line 377


def simulate(pieces, rand, opts):
    """Run once per drop at 240 steps a second, recorded at 120 frames a second (lines 375-497)."""
    g = opts.get("gravity", G)
    if CONTROL:
        g = g / 2
    force, bounce, tip = opts.get("force", 1), opts.get("bounce", 0.3), opts.get("tip", 7)
    slide_speed = SLIDE_SPEED
    # The whole tumbler as one body until it breaks; its points are the rim and the bottom edge.
    glass_pts = []
    for s in range(16):
        t = (s / 16) * PI * 2
        glass_pts.append((R0 * js_cos(t), -COM_Y, R0 * js_sin(t)))
        glass_pts.append((R1 * js_cos(t), GH - COM_Y, R1 * js_sin(t)))
    glass = Body(None, [TABLE_EDGE - 0.12, TABLE_Y + COM_Y, 0], [slide_speed, 0, 0], glass_pts, 6 / (GH * GH * 0.5))
    bodies = [Body(p, [0, 0, 0], [0, 0, 0], list(p.contact_pts), 6 / max(p.size * p.size, 1e-6)) for p in pieces]
    dpx, dpy, dpz = [0] * DUST, [0] * DUST, [0] * DUST
    dvx, dvy, dvz = [0] * DUST, [0] * DUST, [0] * DUST
    stride = 7 * (1 + len(bodies)) + 3 * DUST
    frames = []
    t, slide_end, impact, broken, impact_point = 0, None, None, False, None

    def place_on_glass(b):
        # A piece rides with the intact glass: its centroid in glass space, minus the centre of mass.
        c = b.piece.centroid
        tx, ty, tz = apply_quat((c[0], c[1] - COM_Y, c[2]), glass.quat)
        gp = glass.pos
        b.pos = [gp[0] + tx, gp[1] + ty, gp[2] + tz]
        b.quat = list(glass.quat)

    def record():
        f = array("f")
        for b in [glass] + bodies:
            f.extend(b.pos)
            f.extend(b.quat)
        for k in range(DUST):
            f.extend((dpx[k], dpy[k], dpz[k]))
        frames.append(f)
    t_end = opts.get("duration", 3.2)
    step = 0
    while t < t_end:
        if step % REC_EVERY == 0:
            record()
        if not broken:
            if slide_end is None:
                # Sliding on the table until the bottom centre passes the edge; then it tips over and falls.
                gp, gv = glass.pos, glass.vel
                gp[0] += gv[0] * STEP
                gp[1] += gv[1] * STEP
                gp[2] += gv[2] * STEP
                if gp[0] >= TABLE_EDGE:
                    slide_end = t + STEP
                    glass.ang = [0, 0, -tip]
            else:
                vy = glass.vel[1]
                if step_body(glass, STEP, 0, g) and vy < -0.5:
                    broken = True
                    impact = t + STEP
                    # The lowest point of the glass is where it hits.
                    best, min_y = None, math.inf
                    for p in glass_pts:
                        w = apply_quat(p, glass.quat)
                        w = (w[0] + glass.pos[0], w[1] + glass.pos[1], w[2] + glass.pos[2])
                        if w[1] < min_y:
                            min_y, best = w[1], w
                    impact_point = best
                    fall_vel = (glass.ang[0], glass.ang[1], glass.ang[2])
                    in_vel = (glass.vel[0], vy, glass.vel[2])
                    for b in bodies:
                        place_on_glass(b)
                        k = b.piece.kind
                        gp = glass.pos
                        r = (b.pos[0] - gp[0], b.pos[1] - gp[1], b.pos[2] - gp[2])
                        spin_vel = cross(fall_vel, r)
                        if k == "chip":
                            ox = (rand() - 0.5) * 0.03
                            oy = 0.004 + rand() * 0.01
                            oz = (rand() - 0.5) * 0.03
                            b.pos = [impact_point[0] + ox, impact_point[1] + oy, impact_point[2] + oz]
                            ex = rand() * 6.28
                            ey = rand() * 6.28
                            ez = rand() * 6.28
                            b.quat = quat_from_euler(ex, ey, ez)
                            vx = (rand() - 0.5) * 2.4
                            vy_ = 0.6 + rand() * 1.8
                            vz = (rand() - 0.5) * 2.4
                            b.vel = [vx * force, vy_ * force, vz * force]
                            ax = rand() - 0.5
                            ay = rand() - 0.5
                            az = rand() - 0.5
                            b.ang = [ax * 80, ay * 80, az * 80]
                        else:
                            # Outward from the glass axis, plus a kick up from the floor, plus what the glass already had.
                            axis = apply_quat((0, 1, 0), glass.quat)
                            d = r[0] * axis[0] + r[1] * axis[1] + r[2] * axis[2]
                            out = [r[0] + axis[0] * -d, r[1] + axis[1] * -d, r[2] + axis[2] * -d]
                            if out[0] * out[0] + out[1] * out[1] + out[2] * out[2] > 1e-10:
                                ln = math.sqrt(out[0] * out[0] + out[1] * out[1] + out[2] * out[2]) or 1
                                inv = 1 / ln
                                out = [out[0] * inv, out[1] * inv, out[2] * inv]
                            burst = 0.15 if k == "base" else 0.4 + rand() * 1.1
                            m = 0.12 if k == "base" else 0.18
                            v = [in_vel[0] * m, in_vel[1] * m, in_vel[2] * m]
                            v = [v[0] + spin_vel[0] * 0.5, v[1] + spin_vel[1] * 0.5, v[2] + spin_vel[2] * 0.5]
                            bf = burst * force
                            v = [v[0] + out[0] * bf, v[1] + out[1] * bf, v[2] + out[2] * bf]
                            kick = (0.2 if k == "base" else 0.3 + rand() * 0.9) * force
                            b.vel = [v[0] + 0, v[1] + kick, v[2] + 0]
                            ax = rand() - 0.5
                            ay = rand() - 0.5
                            az = rand() - 0.5
                            m = 6 if k == "base" else 14 + rand() * 18
                            b.ang = [ax * m, ay * m, az * m]
                    for k in range(DUST):
                        dpx[k], dpy[k], dpz[k] = impact_point
                        a = rand() * PI * 2
                        up = rand()
                        m = (0.4 + rand() * 2.6) * force
                        dvx[k], dvy[k], dvz[k] = js_cos(a) * (1 - up) * m, (0.2 + up) * m, js_sin(a) * (1 - up) * m
            if not broken:
                for b in bodies:
                    place_on_glass(b)
        else:
            for b in bodies:
                step_body(b, STEP, bounce, g)
            gs = g * STEP
            for k in range(DUST):
                dvy[k] -= gs
                dpx[k] += dvx[k] * STEP
                dpy[k] += dvy[k] * STEP
                dpz[k] += dvz[k] * STEP
                if dpy[k] < DUST_LIFT:
                    dpy[k] = DUST_LIFT
                    dvy[k] *= -0.15
                    dvx[k] *= 0.5
                    dvz[k] *= 0.5
        step += 1
        t += STEP
    rec = Rec()
    rec.frames, rec.stride, rec.slide_end, rec.impact, rec.impact_point = frames, stride, slide_end, impact, impact_point
    rec.duration = (len(frames) - 1) / (240 / REC_EVERY)
    rec.break_frame = math.ceil(impact / (STEP * REC_EVERY)) if impact is not None else 0
    rec.pieces = pieces
    return rec


# ---------- camera path (index.html lines 677-702) ----------
# A low slow-motion camera that follows the glass down and settles on the impact. The aim point is taken from the
# recording and smoothed both ways, so scrubbing backwards shows exactly the same shot.
def build_camera_path(rec):
    n = len(rec.frames)
    raw = []
    ip = rec.impact_point
    for f in range(n):
        fr = rec.frames[f]
        raw.append([fr[0], fr[1], fr[2]] if f < rec.break_frame else [ip[0], ip[1] + 0.03, ip[2]])
    k = 0.06
    fwd = [p[:] for p in raw]
    for f in range(1, n):
        for c in range(3):
            fwd[f][c] = fwd[f - 1][c] + (raw[f][c] - fwd[f - 1][c]) * k
    back = [p[:] for p in fwd]
    for f in range(n - 2, -1, -1):
        for c in range(3):
            back[f][c] = back[f + 1][c] + (fwd[f][c] - back[f + 1][c]) * k
    return back


def place_camera(cam_aim, fi, aspect):
    """Camera position and aim at fractional frame fi; aspect = innerWidth / innerHeight. lookAt(aim) follows."""
    i0 = math.floor(fi)
    a = fi - i0
    i1 = min(i0 + 1, len(cam_aim) - 1)
    p0, p1 = cam_aim[i0], cam_aim[i1]
    aim = (p0[0] + (p1[0] - p0[0]) * a, p0[1] + (p1[1] - p0[1]) * a, p0[2] + (p1[2] - p0[2]) * a)
    close = 1.45 if aspect < 1 else 1
    return (aim[0] + 0.26 * close, max(0.05, aim[1] * 0.7 + 0.04), aim[2] + 0.52 * close), aim


# ---------- playback (index.html lines 704-831) ----------
def show_frame(rec, fi):
    """Every body's interpolated position and slerped quaternion, the dust (Float32Array) and which set is shown."""
    i0 = math.floor(fi)
    a = fi - i0
    i1 = min(i0 + 1, len(rec.frames) - 1)
    A, B = rec.frames[i0], rec.frames[i1]
    broken = i0 >= rec.break_frame
    objs = []
    nb = len(rec.pieces) + 1
    for b in range(nb):
        o = b * 7
        pos = (A[o] + (B[o] - A[o]) * a, A[o + 1] + (B[o + 1] - A[o + 1]) * a, A[o + 2] + (B[o + 2] - A[o + 2]) * a)
        q = quat_slerp((A[o + 3], A[o + 4], A[o + 5], A[o + 6]), (B[o + 3], B[o + 4], B[o + 5], B[o + 6]), a)
        objs.append((pos, q))
    o = nb * 7
    dust = array("f", [A[o + k] + (B[o + k] - A[o + k]) * a for k in range(DUST * 3)])
    return broken, objs, dust


RAMP = 0.12          # line 734: real speed until this long before the impact, then slow motion
SPEEDS = (0.04, 0.1, 0.25)                             # the Slow motion buttons (lines 150-152)
FORCE_RANGE, BOUNCE_RANGE, SLIDER_STEP = (0.3, 2.0), (0.0, 0.6), 0.05   # the sliders (lines 155-156)


class Player:
    """The page's play state, setTime() and the timing part of frame(now)."""

    def __init__(self):
        self.t, self.running, self.hold, self.scrubbed_at = 0, True, 0, -1e9   # line 733
        self.last = None
        self.scrub_value = "0"

    def set_time(self, rec, t):                        # lines 736-739
        self.t = max(0, min(rec.duration, t))         # THREE.MathUtils.clamp(t, 0, rec.duration)
        self.scrub_value = str(js_round((self.t / rec.duration) * 1000))

    def scrubbed(self, now):                           # lines 740-743
        self.scrubbed_at = now

    def frame(self, rec, now, speed, reduce_motion=False):
        """frame(now) without the drawing (lines 813-828): returns the mode and time readouts."""
        dt = min((now - self.last) / 1000, 0.1)
        self.last = now
        idle = now - self.scrubbed_at > 2500
        # Real speed while the glass slides and falls, slow motion from just before the impact; 1x with reduced motion.
        slow = 1 if reduce_motion else speed
        rate = 1 if self.t < rec.impact - RAMP else slow
        if self.running and idle:
            if self.t >= rec.duration:
                self.hold += dt
                if self.hold > 1.5:
                    self.hold = 0
                    self.set_time(rec, 0)
            else:
                self.set_time(rec, self.t + dt * rate)
        mode = ("Slow motion %s\u00d7" % js_to_fixed(slow, 2)) if rate < 1 else "Real time 1.00\u00d7"
        return mode, "%s s" % js_to_fixed(self.t - rec.impact, 3)


# ============================================ END PAGE ============================================


# ================================ RENDERING (an approximation of the page's three.js scene) ================================
# ---------- colour: r170's ACESFilmicToneMapping at exposure 1.0 (lines 181-182), then sRGB ----------
EXPOSURE = 1.0


def srgb_to_linear(v):
    return v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4


def linear_to_srgb(v):
    """three.js's LinearTosRGB, clamped to 0..1."""
    v = 0.0 if v < 0 else 1.0 if v > 1 else v
    return v * 12.92 if v <= 0.0031308 else math.pow(v, 0.41666) * 1.055 - 0.055


def hex_linear(c):
    """new THREE.Color(0xRRGGBB): sRGB hex to the linear working space."""
    return tuple(srgb_to_linear(((c >> s) & 255) / 255) for s in (16, 8, 0))


def aces(r, g, b):
    """three.js r170 ACESFilmicToneMapping at EXPOSURE, then sRGB: display values 0..1."""
    k = EXPOSURE / 0.6
    r, g, b = r * k, g * k, b * k
    r, g, b = (0.59719 * r + 0.35458 * g + 0.04823 * b, 0.07600 * r + 0.90834 * g + 0.01566 * b,
               0.02840 * r + 0.13383 * g + 0.83777 * b)

    def fit(v):
        return (v * (v + 0.0245786) - 0.000090537) / (v * (0.983729 * v + 0.4329510) + 0.238081)
    r, g, b = fit(r), fit(g), fit(b)
    return (linear_to_srgb(1.60475 * r - 0.53108 * g - 0.07367 * b), linear_to_srgb(-0.10208 * r + 1.10813 * g - 0.00605 * b),
            linear_to_srgb(-0.00327 * r - 0.07276 * g + 1.07602 * b))


# Linear radiance to a display byte through the same ACES curve, per channel (exact along grey). The ACES matrices'
# rows each sum to 1, so a grey stays grey and the curve per channel is fit() alone.
LUT_SCALE, LUT_TOP = 2048, 24.0
LUT = [int(aces(v, v, v)[0] * 255 + 0.5) for v in ((i + 0.5) / LUT_SCALE for i in range(int(LUT_SCALE * LUT_TOP)))]
LUT_MAX = len(LUT) - 1
SRGB_LIN = [srgb_to_linear(i / 255) for i in range(256)]


# ---------- the room: the page's own HDR (Poly Haven "Blinds"), turned by PHOTO_TURN ----------
PHOTO_TURN = 2.9653                 # line 509: scene.environmentRotation.y and backgroundRotation.y
ENV_W, ENV_H = 128, 64              # the whole 1024 x 512 HDR, box-filtered 8 x 8
HDR_REL = "../../ThreeJS/ThreeJSSlowSmash/textures/blinds_1k.hdr.b64.txt"
ENV_INTENSITY_GLASS = 1.6           # glassMat.envMapIntensity (line 622)
SPEC_TABLE = 48                     # reflection lookup tables: SPEC_TABLE x SPEC_TABLE directions per hemisphere


def decode_hdr(raw):
    """Radiance .hdr with new-style RLE scanlines (what RGBELoader reads) to (W, H, RGBE bytes, rows top to bottom)."""
    end = raw.index(b"\n\n") + 2
    nl = raw.index(b"\n", end)
    dims = raw[end:nl].split()
    if len(dims) != 4 or dims[0] != b"-Y" or dims[2] != b"+X":
        raise ValueError("unsupported HDR orientation %r" % raw[end:nl])
    H, W = int(dims[1]), int(dims[3])
    pos, data = nl + 1, bytearray(W * H * 4)
    for y in range(H):
        if raw[pos] != 2 or raw[pos + 1] != 2 or ((raw[pos + 2] << 8) | raw[pos + 3]) != W:
            raise ValueError("scanline %d is not new-style RLE" % y)
        pos += 4
        for c in range(4):
            x, base = 0, y * W * 4 + c
            while x < W:
                n = raw[pos]
                pos += 1
                if n > 128:
                    n -= 128
                    data[base + x * 4:base + (x + n) * 4:4] = bytes([raw[pos]]) * n
                    pos += 1
                else:
                    data[base + x * 4:base + (x + n) * 4:4] = raw[pos:pos + n]
                    pos += n
                x += n
    return W, H, data


def rgbe_float(r, g, b, e):
    """RGBELoader's decode: byte * 2^(e - 128) / 255."""
    if e == 0:
        return 0.0, 0.0, 0.0
    s = math.pow(2.0, e - 128.0) / 255.0
    return r * s, g * s, b * s


def float_rgbe(r, g, b):
    m = max(r, g, b)
    if m < 1e-30:
        return (0, 0, 0, 0)
    e = math.frexp(m)[1]                       # m / 2^e in [0.5, 1), so every byte stays <= 255
    s = 255 / math.pow(2.0, e)
    return (min(255, int(r * s + 0.5)), min(255, int(g * s + 0.5)), min(255, int(b * s + 0.5)), e + 128)


def pack(data, filter_width, row_bytes):
    """PNG's Sub filter (each byte minus the one filter_width before it in the row), zlib, base64, 100-char lines."""
    out = bytearray(len(data))
    for i in range(len(data)):
        out[i] = (data[i] - data[i - filter_width]) & 255 if i % row_bytes >= filter_width else data[i]
    text = base64.b64encode(zlib.compress(bytes(out), 9)).decode()
    return "\n".join(text[i:i + 100] for i in range(0, len(text), 100))


def unpack(text, filter_width, row_bytes):
    data = bytearray(zlib.decompress(base64.b64decode("".join(text.split()))))
    for i in range(len(data)):
        if i % row_bytes >= filter_width:
            data[i] = (data[i] + data[i - filter_width]) & 255
    return data


def bake_room(path):
    """ENV_DATA: the page's HDR, box-filtered to ENV_W x ENV_H, as RGBE bytes (rows top to bottom)."""
    raw = base64.b64decode("".join(open(path, encoding="ascii").read().split()))
    W, H, data = decode_hdr(raw)
    env = bytearray()
    bx, by = W // ENV_W, H // ENV_H
    for ey in range(ENV_H):
        for ex in range(ENV_W):
            acc = [0.0, 0.0, 0.0]
            for y in range(ey * by, ey * by + by):
                for x in range(ex * bx, ex * bx + bx):
                    o = (y * W + x) * 4
                    p = rgbe_float(data[o], data[o + 1], data[o + 2], data[o + 3])
                    acc[0] += p[0]
                    acc[1] += p[1]
                    acc[2] += p[2]
            env += bytes(float_rgbe(*(v / (bx * by) for v in acc)))
    return 'ENV_DATA = """\n%s\n"""   # from a %dx%d HDR\n' % (pack(env, 4, ENV_W * 4), W, H)


def read_bmp(path):
    """A 24-bit BMP as written by macOS `sips -s format bmp`: (W, H, RGB bytes, rows top to bottom)."""
    raw = open(path, "rb").read()
    if raw[:2] != b"BM":
        raise ValueError("%s is not a BMP" % path)
    off = struct.unpack("<I", raw[10:14])[0]
    W, H = struct.unpack("<ii", raw[18:26])
    bpp = struct.unpack("<H", raw[28:30])[0]
    if bpp != 24:
        raise ValueError("%s: %d bits per pixel, want 24" % (path, bpp))
    top_down, H = H < 0, abs(H)
    row = (W * 3 + 3) & ~3
    out = bytearray()
    for y in range(H):
        src = off + (y if top_down else H - 1 - y) * row
        for x in range(W):
            b, g, r = raw[src + x * 3:src + x * 3 + 3]
            out += bytes((r, g, b))
    return W, H, out


# The page's JPG textures, shrunk once with `sips -s format bmp -z H W <jpg> --out <dir>/<name>.bmp` (Python's standard
# library cannot decode JPEG) and baked below by --bake-textures DIR: (name, file, width, height).
TEXTURES = [("FLOOR", "FloorsCheckerboard_S_Diffuse.jpg", 128, 128), ("STUCCO", "white_stucco_diff_2k.jpg", 64, 64),
            ("WOOD", "hardwood2_diffuse.jpg", 128, 64)]
ROUGH_MAPS = [("STUCCO_ROUGH", "white_stucco_rough_1k.jpg", 64, 64), ("WOOD_ROUGH", "hardwood2_roughness.jpg", 128, 64)]


def bake_textures(folder):
    out = []
    for name, jpg, w, h in TEXTURES:
        W, H, data = read_bmp(os.path.join(folder, jpg.rsplit(".", 1)[0] + ".bmp"))
        if (W, H) != (w, h):
            raise ValueError("%s is %dx%d, want %dx%d" % (jpg, W, H, w, h))
        out.append('%s_TEX = """\n%s\n"""   # %s, %dx%d sRGB\n' % (name, pack(data, 3, W * 3), jpg, W, H))
    for name, jpg, w, h in ROUGH_MAPS:
        W, H, data = read_bmp(os.path.join(folder, jpg.rsplit(".", 1)[0] + ".bmp"))
        g = 0
        for i in range(1, len(data), 3):
            g += data[i]
        out.append("%s = %.4f   # %s: the mean of its green channel (three.js reads roughness from G)\n" % (name, g / (W * H) / 255, jpg))
    return "".join(out)


def texture(text, w, h):
    """A baked sRGB texture as three linear lists, rows top to bottom."""
    data = unpack(text, 3, w * 3)
    return ([SRGB_LIN[data[i]] for i in range(0, len(data), 3)], [SRGB_LIN[data[i]] for i in range(1, len(data), 3)],
            [SRGB_LIN[data[i]] for i in range(2, len(data), 3)])


class Room:
    """The baked HDR, decoded once: radiance by world direction (turned by PHOTO_TURN), blurred copies, irradiance."""

    def __init__(self):
        env = unpack(ENV_DATA, 4, ENV_W * 4)
        self.env = [rgbe_float(*env[i:i + 4]) for i in range(0, len(env), 4)]
        self.soft = self.blur(self.env, 0.12)          # roughness ~0.3: the floor's reflection, the blurred background
        self.irr = {}

    @staticmethod
    def blur(src, sigma):
        """A separable Gaussian on the sphere, roughly: rows widened by 1 / cos(latitude), then columns."""
        W, H = ENV_W, ENV_H
        out = [None] * (W * H)
        tmp = [None] * (W * H)
        texel = 2 * math.pi / W
        for y in range(H):
            lat = math.pi / 2 - (y + 0.5) / H * math.pi
            s = sigma / texel / max(0.15, math.cos(lat))
            rad = min(W // 2, int(3 * s) + 1)
            ws = [math.exp(-0.5 * (k / s) ** 2) for k in range(-rad, rad + 1)]
            tot = 0.0
            for w in ws:
                tot += w
            for x in range(W):
                r = g = b = 0.0
                for k, w in zip(range(-rad, rad + 1), ws):
                    c = src[y * W + (x + k) % W]
                    r += c[0] * w
                    g += c[1] * w
                    b += c[2] * w
                tmp[y * W + x] = (r / tot, g / tot, b / tot)
        s = sigma / texel
        rad = int(3 * s) + 1
        ws = [math.exp(-0.5 * (k / s) ** 2) for k in range(-rad, rad + 1)]
        for y in range(H):
            for x in range(W):
                r = g = b = tot = 0.0
                for k, w in zip(range(-rad, rad + 1), ws):
                    yy = y + k
                    if 0 <= yy < H:
                        c = tmp[yy * W + x]
                        r += c[0] * w
                        g += c[1] * w
                        b += c[2] * w
                        tot += w
                out[y * W + x] = (r / tot, g / tot, b / tot)
        return out

    @staticmethod
    def texel(dx, dy, dz):
        """The equirect texel three.js samples for world direction d: u = atan2(z, x) / 2pi + 0.5 after the turn."""
        ln = math.sqrt(dx * dx + dy * dy + dz * dz) or 1.0
        u = (math.atan2(dz, dx) + PHOTO_TURN) / (2 * math.pi) + 0.5
        v = math.asin(max(-1.0, min(1.0, dy / ln))) / math.pi + 0.5
        ex = int(u * ENV_W) % ENV_W
        ey = min(ENV_H - 1, max(0, int((1 - v) * ENV_H)))
        return ey * ENV_W + ex

    def at(self, dx, dy, dz, soft=False):
        return (self.soft if soft else self.env)[self.texel(dx, dy, dz)]

    def irradiance(self, n):
        """(1/pi) x the cosine-weighted radiance around unit normal n: what three.js's getIBLIrradiance gives back / PI."""
        key = tuple(round(v, 6) for v in n)
        if key in self.irr:
            return self.irr[key]
        acc = [0.0, 0.0, 0.0]
        for ey in range(ENV_H):
            lat = math.pi / 2 - (ey + 0.5) / ENV_H * math.pi
            dw = math.cos(lat) * (2 * math.pi / ENV_W) * (math.pi / ENV_H)
            for ex in range(ENV_W):
                phi = (ex + 0.5) / ENV_W * 2 * math.pi - math.pi - PHOTO_TURN      # the texel's world azimuth
                d = (math.cos(lat) * math.cos(phi), math.sin(lat), math.cos(lat) * math.sin(phi))
                c = (d[0] * n[0] + d[1] * n[1] + d[2] * n[2]) * dw / math.pi
                if c > 0:
                    L = self.env[ey * ENV_W + ex]
                    acc[0] += L[0] * c
                    acc[1] += L[1] * c
                    acc[2] += L[2] * c
        self.irr[key] = tuple(acc)
        return self.irr[key]

    def hemisphere(self, up, soft=True):
        """Radiance for every unit direction with horizontal parts (x, z) on a SPEC_TABLE grid, y up or down."""
        N = SPEC_TABLE
        tab = []
        for iz in range(N):
            z = (iz + 0.5) / N * 2 - 1
            for ix in range(N):
                x = (ix + 0.5) / N * 2 - 1
                y = math.sqrt(max(0.0, 1 - x * x - z * z)) * (1 if up else -1)
                tab.append(self.at(x, y, z, soft))
        return tab


# ---------- the scene's numbers (index.html lines 532-641) ----------
FOV, NEAR = 32, 0.01                                 # PerspectiveCamera(32, aspect, 0.01, 30) (line 532)
SUN_POS, SUN_COLOR, SUN_INTENSITY = (-2.5, 2.2, 1.8), 0xFFEBC3, 1.6     # the shadow light (lines 536-537)
_sl = math.sqrt(SUN_POS[0] ** 2 + SUN_POS[1] ** 2 + SUN_POS[2] ** 2)
SUN = (SUN_POS[0] / _sl, SUN_POS[1] / _sl, SUN_POS[2] / _sl)          # towards the light (its target is the origin)
SUN_LIN = tuple(SUN_INTENSITY * c for c in hex_linear(SUN_COLOR))
SHADOW_HALF = 1.5                                    # sun.shadow.camera left/right/top/bottom (lines 540-541)
FLOOR_SIZE, FLOOR_REPEAT, FLOOR_ROUGH = 8, 1.5, 0.35  # FLOOR = 8, 1.5 m per texture repeat, roughness 0.35 (lines 574-581)
WALL_Z, WALL_H, WALL_COL = -1.1, 3, 0xEEE4D6         # the wall: 8 x 3 m at (0, 1.5, -1.1), tinted (lines 588-597)
WOOD_COL, WOOD_ROUGHNESS, WOOD_REPEAT = 0x9A7B62, 0.75, 0.6   # woodMat (lines 602-606)
GLASS_COL, GLASS_ATT, GLASS_ATT_DIST, GLASS_THICK = 0xF6FBF8, 0xD8EFE6, 0.25, 0.004   # glassMat (lines 619-623)
GLASS_ROUGH, COAT_ROUGH = 0.03, 0.03
DUST_SIZE, DUST_OPACITY = 0.0025, 0.9                # dustMat (line 638)
# The table (lines 607-615): (size x, y, z, centre x, y, z) for the top and the four legs.
TABLE_BOXES = [(1.2, 0.035, 0.8, TABLE_EDGE - 0.6, TABLE_Y - 0.0175, -0.1)] + [
    (0.045, TABLE_Y - 0.035, 0.045, TABLE_EDGE + x + 0.0, (TABLE_Y - 0.035) / 2, z)
    for x, z in ((-1.15, 0.25), (-0.05, 0.25), (-1.15, -0.45), (-0.05, -0.45))]


def dfg(ndv, roughness):
    """three.js's DFGApprox: the split-sum environment BRDF scale (fab.x) and bias (fab.y)."""
    rx, ry, rz, rw = roughness * -1 + 1, roughness * -0.0275 + 0.0425, roughness * -0.572 + 1.04, roughness * 0.022 - 0.04
    a004 = min(rx * rx, 2 ** (-9.28 * ndv)) * rx + ry
    return -1.04 * a004 + rz, 1.04 * a004 + rw


def env_brdf(ndv, roughness, f0=0.04, f90=1.0):
    fa, fb = dfg(ndv, roughness)
    return f0 * fa + f90 * fb


def multiscatter(ndv, roughness, f0=0.04):
    """computeMultiscattering for a dielectric: (single, multi) scattering factors."""
    fa, fb = dfg(ndv, roughness)
    fss = f0 * fa + fb
    ess = fa + fb
    ems = 1 - ess
    favg = f0 + (1 - f0) * 0.047619
    fms = fss * favg / (1 - ems * favg)
    return fss, fms * ems


def project_shadow(boxes, plane):
    """Each box's shadow on a plane, as a convex polygon in that plane's 2D coordinates: the corners pushed along -SUN."""
    polys = []
    for sx, sy, sz, cx, cy, cz in boxes:
        pts = []
        for x in (cx - sx / 2, cx + sx / 2):
            for y in (cy - sy / 2, cy + sy / 2):
                for z in (cz - sz / 2, cz + sz / 2):
                    if plane == "floor":
                        k = y / SUN[1]
                        pts.append((x - SUN[0] * k, z - SUN[2] * k))
                    else:
                        k = (z - WALL_Z) / SUN[2]
                        pts.append((x - SUN[0] * k, y - SUN[1] * k))
        polys.append(hull(pts))
    return polys


def hull(points):
    pts = sorted(set(points))
    if len(pts) < 3:
        return pts

    def cr(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for p in pts:
        while len(lower) >= 2 and cr(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cr(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


class ShadowGrid:
    """Where the table's shadow falls on a plane, on a CELL grid: 1 = in shadow. Built once by scanline fill."""
    CELL = 0.002

    def __init__(self, polys):
        xs = [p[0] for poly in polys for p in poly]
        ys = [p[1] for poly in polys for p in poly]
        self.x0, self.y0 = min(xs) - 0.01, min(ys) - 0.01
        self.nx = int((max(xs) + 0.01 - self.x0) / self.CELL) + 1
        self.ny = int((max(ys) + 0.01 - self.y0) / self.CELL) + 1
        g = bytearray(self.nx * self.ny)
        for poly in polys:
            n = len(poly)
            for j in range(self.ny):
                yc = self.y0 + (j + 0.5) * self.CELL
                cuts = []
                for k in range(n):
                    (xa, ya), (xb, yb) = poly[k], poly[(k + 1) % n]
                    if (ya <= yc < yb) or (yb <= yc < ya):
                        cuts.append(xa + (yc - ya) * (xb - xa) / (yb - ya))
                cuts.sort()
                for k in range(0, len(cuts) - 1, 2):
                    a = max(0, int(math.ceil((cuts[k] - self.x0) / self.CELL - 0.5)))
                    b = min(self.nx - 1, int(math.floor((cuts[k + 1] - self.x0) / self.CELL - 0.5)))
                    if a <= b:
                        g[j * self.nx + a:j * self.nx + b + 1] = b"\x01" * (b - a + 1)
        self.g = g
        self.inv = 1 / self.CELL


class Stage:
    """Everything that never moves, shaded once: the floor, the wall and the table's lit and shadowed texels."""

    def __init__(self, room):
        self.room = room
        fl = texture(FLOOR_TEX, 128, 128)
        st = texture(STUCCO_TEX, 64, 64)
        wd = texture(WOOD_TEX, 128, 64)
        self.floor_lit, self.floor_dark = self.shade(fl, (0, 1, 0), (1, 1, 1), FLOOR_ROUGH)
        self.wall_lit, self.wall_dark = self.shade(st, (0, 0, 1), hex_linear(WALL_COL), STUCCO_ROUGH)
        rough = WOOD_ROUGHNESS * WOOD_ROUGH
        self.wood = {}
        for n in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            self.wood[n] = self.shade(wd, n, hex_linear(WOOD_COL), rough)
        self.floor_spec = room.hemisphere(True)
        self.floor_k = []
        self.floor_kd = []
        for i in range(256):
            single, multi = multiscatter((i + 0.5) / 256, FLOOR_ROUGH)
            self.floor_k.append(single)
            self.floor_kd.append(multi)
        e = room.irradiance((0, 1, 0))
        self.floor_multi = e                            # the multi-scattering term rides on the irradiance
        self.shadow_floor = ShadowGrid(project_shadow(TABLE_BOXES, "floor"))
        self.shadow_wall = ShadowGrid([p for p in project_shadow(TABLE_BOXES, "wall") if len(p) >= 3])

    def shade(self, tex, n, tint, roughness):
        """Per texel: albedo x (environment irradiance x (1 - specular energy) + sun), lit and in shadow, linear."""
        e = self.room.irradiance(n)
        single, multi = multiscatter(0.5, roughness)
        kd = 1 - (single + multi)
        spec = [(single + multi) * c for c in e]          # a rough surface reflects its irradiance, roughly
        sun = max(0.0, n[0] * SUN[0] + n[1] * SUN[1] + n[2] * SUN[2]) / math.pi
        lit, dark = ([], [], []), ([], [], [])
        for c in range(3):
            a = tex[c]
            amb = e[c] * kd * tint[c]
            s = SUN_LIN[c] * sun * tint[c]
            lit[c].extend([v * (amb + s) + spec[c] for v in a])
            dark[c].extend([v * amb + spec[c] for v in a])
        return lit, dark


def box_hit(ox, oy, oz, dx, dy, dz, box, tmax):
    """Ray against an axis-aligned box: (t, face normal) of the entry, or None."""
    sx, sy, sz, cx, cy, cz = box
    t0, t1, n = 0.0, tmax, None
    for o, d, c, s, axis in ((ox, dx, cx, sx, 0), (oy, dy, cy, sy, 1), (oz, dz, cz, sz, 2)):
        lo, hi = c - s / 2, c + s / 2
        if d == 0:
            if o < lo or o > hi:
                return None
            continue
        ta, tb = (lo - o) / d, (hi - o) / d
        sign = -1
        if ta > tb:
            ta, tb, sign = tb, ta, 1
        if ta > t0:
            t0, n = ta, (axis, sign)
        if tb < t1:
            t1 = tb
        if t0 > t1:
            return None
    if n is None:
        return None
    return t0, n


class Cam:
    """The page's camera after placeCamera(): position, aim, and lookAt's basis (x right, y up, z backwards)."""

    def __init__(self, view, pos, aim):
        self.p = pos
        zx, zy, zz = pos[0] - aim[0], pos[1] - aim[1], pos[2] - aim[2]
        ln = math.sqrt(zx * zx + zy * zy + zz * zz) or 1
        zx, zy, zz = zx / ln, zy / ln, zz / ln
        xx, xz = zz, -zx                                 # up x z, up = (0, 1, 0)
        ln = math.sqrt(xx * xx + xz * xz) or 1
        xx, xz = xx / ln, xz / ln
        self.x = (xx, 0.0, xz)
        self.y = (zy * xz, zz * xx - zx * xz, -zy * xx)  # z x x
        self.z = (zx, zy, zz)
        self.key = (view.cols, view.rows, view.stride, pos, aim)

    def depth_of(self, p):
        return -((p[0] - self.p[0]) * self.z[0] + (p[1] - self.p[1]) * self.z[1] + (p[2] - self.p[2]) * self.z[2])

    def project(self, view, p):
        """World point to (pixel x, pixel y, depth), or None behind the near plane."""
        dx, dy, dz = p[0] - self.p[0], p[1] - self.p[1], p[2] - self.p[2]
        vz = -(dx * self.z[0] + dy * self.z[1] + dz * self.z[2])
        if vz < NEAR:
            return None
        vx = dx * self.x[0] + dz * self.x[2]
        vy = dx * self.y[0] + dy * self.y[1] + dz * self.y[2]
        return ((vx / (vz * view.tv * view.aspect) + 1) * 0.5 * view.PW, (1 - vy / (vz * view.tv)) * 0.5 * view.PH, vz)


class View:
    """Per terminal size: the pixel ray tables. The ray through pixel (px, py) is -z + AX[px] x + AY[py] y, so its
    parameter t is the view depth."""

    def __init__(self, cols, rows, stride=1):
        self.cols, self.rows, self.stride = cols, rows, stride
        self.PW, self.PH = cols, rows * 2
        self.aspect = self.PW / self.PH
        self.tv = math.tan(math.radians(FOV) / 2)
        self.AX = [((px + 0.5) / self.PW * 2 - 1) * self.tv * self.aspect for px in range(self.PW)]
        self.AY = [(1 - (py + 0.5) / self.PH * 2) * self.tv for py in range(self.PH)]
        self.focal = self.PH / 2 / self.tv               # pixels per unit of x / depth


class Backdrop:
    """The opaque scene for one camera: display bytes, the linear light the glass sees through, and depth."""

    def __init__(self, stage, view, cam):
        PW, PH, n = view.PW, view.PH, view.PW * view.PH
        self.R, self.G, self.B = [0] * n, [0] * n, [0] * n
        self.LR, self.LG, self.LB = [0.0] * n, [0.0] * n, [0.0] * n
        self.Z = [math.inf] * n
        self.trace(stage, view, cam)

    def trace(self, stage, view, cam):
        R, G, B, LR, LG, LB, Z = self.R, self.G, self.B, self.LR, self.LG, self.LB, self.Z
        PW, PH, AX, AY, stride = view.PW, view.PH, view.AX, view.AY, view.stride
        ox, oy, oz = cam.p
        xx, _, xz = cam.x
        yx, yy, yz = cam.y
        zx, zy, zz = cam.z
        lut, lmax, ls = LUT, LUT_MAX, LUT_SCALE
        sqrt, inf = math.sqrt, math.inf
        half = FLOOR_SIZE / 2
        frep = 1 / FLOOR_REPEAT
        fl_l, fl_d = stage.floor_lit, stage.floor_dark
        wl_l, wl_d = stage.wall_lit, stage.wall_dark
        fspec, fk, fkd, fmul = stage.floor_spec, stage.floor_k, stage.floor_kd, stage.floor_multi
        sgf, sgw = stage.shadow_floor, stage.shadow_wall
        gf, fx0, fz0, fnx, fny, finv = sgf.g, sgf.x0, sgf.y0, sgf.nx, sgf.ny, sgf.inv
        gw, wx0, wy0, wnx, wny, winv = sgw.g, sgw.x0, sgw.y0, sgw.nx, sgw.ny, sgw.inv
        N = SPEC_TABLE
        hn = N / 2
        room = stage.room
        # Which pixels can see each table box: the screen box of its corners (all of it if a corner is behind the camera).
        spans = []
        for bi, box in enumerate(TABLE_BOXES):
            sx, sy, sz, cx, cy, cz = box
            corners = [cam.project(view, (x, y, z)) for x in (cx - sx / 2, cx + sx / 2)
                       for y in (cy - sy / 2, cy + sy / 2) for z in (cz - sz / 2, cz + sz / 2)]
            if None in corners:
                spans.append((0, 0, PW, PH, bi, box))
            else:
                spans.append((int(min(c[0] for c in corners)) - 1, int(min(c[1] for c in corners)) - 1,
                              int(max(c[0] for c in corners)) + 2, int(max(c[1] for c in corners)) + 2, bi, box))
        for py in range(PH):
            ay = AY[py]
            bx, by, bz = -zx + yx * ay, -zy + yy * ay, -zz + yz * ay
            row = py * PW
            row_boxes = [(x0, x1, bi, box) for x0, y0, x1, y1, bi, box in spans if y0 <= py < y1]
            for px in range(0, PW, stride):
                ax = AX[px]
                dx, dy, dz = bx + xx * ax, by, bz + xz * ax
                t, kind = inf, 0
                if dy < 0:
                    t = -oy / dy
                    hx, hz = ox + dx * t, oz + dz * t
                    if -half <= hx <= half and -half <= hz <= half:
                        kind = 1
                    else:
                        t = inf
                if dz < 0:
                    tw = (WALL_Z - oz) / dz
                    if tw < t:
                        wy, wx = oy + dy * tw, ox + dx * tw
                        if 0 <= wy <= WALL_H and -half <= wx <= half:
                            t, kind = tw, 2
                for x0, x1, bi, box in row_boxes:
                    if x0 <= px < x1:
                        h = box_hit(ox, oy, oz, dx, dy, dz, box, t)
                        if h:
                            t, kind, face, which = h[0], 3, h[1], bi
                i = row + px
                if kind == 1:                       # the tiled floor
                    hx, hz = ox + dx * t, oz + dz * t
                    u = (hx + half) * frep
                    v = (half - hz) * frep
                    k = int((1 - (v - int(v))) * 128) * 128 + int((u - int(u)) * 128)
                    ix, iz = int((hx - fx0) * finv), int((hz - fz0) * finv)
                    lit = fl_d if 0 <= ix < fnx and 0 <= iz < fny and gf[iz * fnx + ix] else fl_l
                    ln = sqrt(dx * dx + dy * dy + dz * dz)
                    ndv = -dy / ln
                    j = int((dz / ln + 1) * hn) * N + int((dx / ln + 1) * hn)
                    if j >= N * N or j < 0:
                        j = N * N - 1
                    s = fspec[j]
                    q = int(ndv * 256)
                    q = 255 if q > 255 else q
                    ks, km = fk[q], fkd[q]
                    r = lit[0][k] + s[0] * ks + fmul[0] * km
                    g = lit[1][k] + s[1] * ks + fmul[1] * km
                    b = lit[2][k] + s[2] * ks + fmul[2] * km
                elif kind == 2:                     # the stucco wall
                    wy, wx = oy + dy * t, ox + dx * t
                    k = int((1 - (wy - int(wy))) * 64) * 64 + int(((wx + half) - int(wx + half)) * 64)
                    ix, iy = int((wx - wx0) * winv), int((wy - wy0) * winv)
                    lit = wl_d if 0 <= ix < wnx and 0 <= iy < wny and gw[iy * wnx + ix] else wl_l
                    r, g, b = lit[0][k], lit[1][k], lit[2][k]
                elif kind == 3:                     # the wooden table
                    r, g, b = self.wood(stage, ox + dx * t, oy + dy * t, oz + dz * t, face, which)
                else:                               # the photo, softly blurred (backgroundBlurriness 0.25)
                    r, g, b = room.at(dx, dy, dz, True)
                LR[i], LG[i], LB[i], Z[i] = r, g, b, t
                ir, ig, ib = int(r * ls), int(g * ls), int(b * ls)
                R[i] = lut[ir if ir < lmax else lmax]
                G[i] = lut[ig if ig < lmax else lmax]
                B[i] = lut[ib if ib < lmax else lmax]
            if stride > 1:                          # half width: copy each traced pixel into the one beside it
                for px in range(1, PW, stride):
                    i = row + px
                    R[i], G[i], B[i] = R[i - 1], G[i - 1], B[i - 1]
                    LR[i], LG[i], LB[i], Z[i] = LR[i - 1], LG[i - 1], LB[i - 1], Z[i - 1]

    @staticmethod
    def wood(stage, x, y, z, face, which):
        """A point on a table box: its face's texel, lit or in the top's shadow (BoxGeometry's per-face UVs, 0.6 repeat)."""
        sx, sy, sz, cx, cy, cz = TABLE_BOXES[which]
        axis, sign = face
        lx, ly, lz = (x - cx) / sx + 0.5, (y - cy) / sy + 0.5, (z - cz) / sz + 0.5
        if axis == 1:
            u, v = lx, 1 - lz
        elif axis == 0:
            u, v = (1 - lz if sign > 0 else lz), ly
        else:
            u, v = (lx if sign > 0 else 1 - lx), ly
        u, v = u * WOOD_REPEAT, v * WOOD_REPEAT
        k = min(63, int((1 - (v - math.floor(v))) * 64)) * 128 + min(127, int((u - math.floor(u)) * 128))
        n = (sign if axis == 0 else 0, sign if axis == 1 else 0, sign if axis == 2 else 0)
        lit, dark = stage.wood[n]
        shade = lit
        if which > 0 and n[0] * SUN[0] + n[1] * SUN[1] + n[2] * SUN[2] > 0:
            # a leg: lit unless the table top is between it and the sun
            if box_hit(x + SUN[0] * 1e-4, y + SUN[1] * 1e-4, z + SUN[2] * 1e-4, SUN[0], SUN[1], SUN[2], TABLE_BOXES[0], 10):
                shade = dark
        return shade[0][k], shade[1][k], shade[2][k]


# ---------- the glass: the intact tumbler and its pieces, ray traced in each body's own frame ----------
BS = (R1 - R0) / GH                                  # the wall's outward slope, metres of radius per metre of height
CONE_N = 1 / math.sqrt(1 + BS * BS)
GLASS_T = tuple(c * a ** (GLASS_THICK / GLASS_ATT_DIST) for c, a in zip(hex_linear(GLASS_COL), hex_linear(GLASS_ATT)))
TWO_PI = 2 * math.pi


def interp(arr, s):
    """arr sampled at 0, 1/(n-1) .. 1, read at s (clamped)."""
    n = len(arr) - 1
    f = s * n
    if f <= 0:
        return arr[0]
    if f >= n:
        return arr[n]
    i = int(f)
    return arr[i] + (arr[i + 1] - arr[i]) * (f - i)


def in_patch(shape, th, h):
    """Is the point at angle th, height h inside a wall piece's jagged patch? Inverts at(u, v) of wallPiece twice."""
    th_a, th_b, h_a, h_b = shape
    v = (h - h_a[0]) / ((h_b[0] - h_a[0]) or 1e-9)
    mid = (th_a[4] + th_b[4]) / 2
    th += TWO_PI * round((mid - th) / TWO_PI)
    u = 0.0
    for _ in range(2):
        ta, tb = interp(th_a, v), interp(th_b, v)
        u = (th - ta) / ((tb - ta) or 1e-9)
        ha, hb = interp(h_a, u), interp(h_b, u)
        v = (h - ha) / ((hb - ha) or 1e-9)
    return 0 <= u <= 1 and 0 <= v <= 1


def cone_hits(ox, oy, oz, dx, dy, dz, a, h0, h1, sign, shape, out):
    """Hits of the ray with the cone r = a + BS h for h0 <= h <= h1: (t, nx, ny, nz) with the normal outward x sign."""
    s0 = a + BS * oy
    s1 = BS * dy
    A = dx * dx + dz * dz - s1 * s1
    Bh = ox * dx + oz * dz - s0 * s1
    C = ox * ox + oz * oz - s0 * s0
    if abs(A) < 1e-14:
        return
    disc = Bh * Bh - A * C
    if disc < 0:
        return
    sq = math.sqrt(disc)
    for t in ((-Bh - sq) / A, (-Bh + sq) / A):
        if t <= 0:
            continue
        h = oy + dy * t
        if h < h0 or h > h1 or s0 + s1 * t <= 0:
            continue
        x, z = ox + dx * t, oz + dz * t
        if shape is not None and not in_patch(shape, math.atan2(z, x), h):
            continue
        r = math.sqrt(x * x + z * z) or 1e-9
        k = sign * CONE_N
        out.append((t, x / r * k, -BS * k, z / r * k))


def disc_hits(ox, oy, oz, dx, dy, dz, h, r0, r1, ny, out):
    if dy == 0:
        return
    t = (h - oy) / dy
    if t <= 0:
        return
    x, z = ox + dx * t, oz + dz * t
    rr = x * x + z * z
    if r0 * r0 <= rr <= r1 * r1:
        out.append((t, 0.0, ny, 0.0))


class Glass:
    """One drawn body: its kind, the lathe-space offset of its mesh origin, its bounding radius and its pose."""
    __slots__ = ("kind", "shape", "off", "radius", "pos", "q", "centre")

    def __init__(self, kind, shape, off, radius, pos, q):
        self.kind, self.shape, self.off, self.radius, self.pos, self.q = kind, shape, off, radius, pos, q
        c = apply_quat((-off[0], -off[1], -off[2]), q)
        if kind == "intact":
            c = apply_quat((0.0, GH / 2 - COM_Y, 0.0), q)
        self.centre = (pos[0] + c[0], pos[1] + c[1], pos[2] + c[2])

    def hits(self, ox, oy, oz, dx, dy, dz):
        out = []
        if self.kind == "intact":
            cone_hits(ox, oy, oz, dx, dy, dz, R0, 0.0, GH, 1, None, out)
            cone_hits(ox, oy, oz, dx, dy, dz, R0 - WALL, BASE, GH, -1, None, out)
            disc_hits(ox, oy, oz, dx, dy, dz, 0.0, 0.0, R0, -1.0, out)
            disc_hits(ox, oy, oz, dx, dy, dz, BASE, 0.0, ri(BASE), 1.0, out)
            disc_hits(ox, oy, oz, dx, dy, dz, GH, R1 - WALL, R1, 1.0, out)
        elif self.kind == "wall":
            h0 = min(min(self.shape[2]), min(self.shape[3]))
            h1 = max(max(self.shape[2]), max(self.shape[3]))
            cone_hits(ox, oy, oz, dx, dy, dz, R0, h0, h1, 1, self.shape, out)
            cone_hits(ox, oy, oz, dx, dy, dz, R0 - WALL, h0, h1, -1, self.shape, out)
        else:                                       # the base: a solid disc, R0 at the bottom, ro(BASE) on top
            cone_hits(ox, oy, oz, dx, dy, dz, R0, 0.0, BASE, 1, None, out)
            disc_hits(ox, oy, oz, dx, dy, dz, 0.0, 0.0, R0, -1.0, out)
            disc_hits(ox, oy, oz, dx, dy, dz, BASE, 0.0, ro(BASE), 1.0, out)
        return out


def glass_bodies(rec, broken, objs):
    """The bodies showFrame makes visible: the intact tumbler, or the base and the wall pieces (chips are drawn apart)."""
    if not broken:
        pos, q = objs[0]
        return [Glass("intact", None, (0.0, COM_Y, 0.0), math.sqrt(R1 * R1 + (GH / 2) ** 2) * 1.02, pos, q)]
    out = []
    for b, p in enumerate(rec.pieces):
        if p.kind == "chip":
            continue
        pos, q = objs[b + 1]
        out.append(Glass(p.kind, p.shape, tuple(p.centroid), p.size * 1.02, pos, q))
    return out


class Frame:
    def __init__(self, bd):
        self.R, self.G, self.B, self.Z = bd.R[:], bd.G[:], bd.B[:], bd.Z[:]


def shade_glass(room, layer, d, bg):
    """One glass surface over what is behind it: transmission x (1 - Fresnel) plus the room reflected (lines 619-623).
    layer = (t, normal) with the normal already turned towards the camera; d = the view ray; bg = linear light behind."""
    _, n = layer
    ln = math.sqrt(d[0] * d[0] + d[1] * d[1] + d[2] * d[2])
    vx, vy, vz = -d[0] / ln, -d[1] / ln, -d[2] / ln
    ndv = n[0] * vx + n[1] * vy + n[2] * vz
    ndv = 0.0 if ndv < 0 else 1.0 if ndv > 1 else ndv
    rx, ry, rz = 2 * ndv * n[0] - vx, 2 * ndv * n[1] - vy, 2 * ndv * n[2] - vz
    env = room.at(rx, ry, rz)
    f = env_brdf(ndv, GLASS_ROUGH)
    m = 1 - ndv
    fcc = 0.04 + 0.96 * m * m * m * m * m
    fc = env_brdf(ndv, COAT_ROUGH)
    kt = (1 - f) * (1 - fcc)
    kr = ENV_INTENSITY_GLASS * (f * (1 - fcc) + fc)
    return (bg[0] * GLASS_T[0] * kt + env[0] * kr, bg[1] * GLASS_T[1] * kt + env[1] * kr,
            bg[2] * GLASS_T[2] * kt + env[2] * kr)


def draw_glass(fr, bd, room, view, cam, bodies):
    """Ray trace every body inside its screen circle. three.js draws a DoubleSide transmissive mesh in two passes
    (back faces into the transmission target, then front faces), so each pixel keeps its nearest front-facing and its
    nearest back-facing glass surface and composites them over the opaque scene."""
    PW, PH, AX, AY = view.PW, view.PH, view.AX, view.AY
    front, back = {}, {}
    cx, cy, cz = cam.p
    for gb in bodies:
        c = cam.project(view, gb.centre)
        if c is None:
            continue
        rpx = gb.radius * view.focal / c[2] + 1.5
        x0, x1 = max(0, int(c[0] - rpx)), min(PW - 1, int(c[0] + rpx))
        y0, y1 = max(0, int(c[1] - rpx)), min(PH - 1, int(c[1] + rpx))
        if x0 > x1 or y0 > y1:
            continue
        qi = (-gb.q[0], -gb.q[1], -gb.q[2], gb.q[3])      # the inverse turn
        o = apply_quat((cx - gb.pos[0], cy - gb.pos[1], cz - gb.pos[2]), qi)
        ox, oy, oz = o[0] + gb.off[0], o[1] + gb.off[1], o[2] + gb.off[2]
        mz = apply_quat((-cam.z[0], -cam.z[1], -cam.z[2]), qi)
        mx = apply_quat(cam.x, qi)
        my = apply_quat(cam.y, qi)
        q = gb.q
        for py in range(y0, y1 + 1):
            ay = AY[py]
            bx, by, bz = mz[0] + my[0] * ay, mz[1] + my[1] * ay, mz[2] + my[2] * ay
            row = py * PW
            for px in range(x0, x1 + 1, view.stride):
                ax = AX[px]
                dx, dy, dz = bx + mx[0] * ax, by + mx[1] * ax, bz + mx[2] * ax
                i = row + px
                zlim = bd.Z[i]
                for t, nx, ny, nz in gb.hits(ox, oy, oz, dx, dy, dz):
                    if t >= zlim:
                        continue
                    facing = nx * dx + ny * dy + nz * dz < 0
                    if not facing:
                        nx, ny, nz = -nx, -ny, -nz
                    store = front if facing else back
                    if i not in store or t < store[i][0]:
                        store[i] = (t, apply_quat((nx, ny, nz), q))
    LR, LG, LB = bd.LR, bd.LG, bd.LB
    lut, lmax, ls = LUT, LUT_MAX, LUT_SCALE
    for i in set(front) | set(back):
        px, py = i % PW, i // PW
        ax, ay = AX[px], AY[py]
        d = (-cam.z[0] + cam.x[0] * ax + cam.y[0] * ay, -cam.z[1] + cam.y[1] * ay, -cam.z[2] + cam.x[2] * ax + cam.y[2] * ay)
        c = (LR[i], LG[i], LB[i])
        if i in back:
            c = shade_glass(room, back[i], d, c)
        if i in front:
            c = shade_glass(room, front[i], d, c)
        t = min(back[i][0] if i in back else math.inf, front[i][0] if i in front else math.inf)
        fr.Z[i] = t
        for j in range(view.stride):
            if px + j < PW:
                k = i + j
                ir, ig, ib = int(c[0] * ls), int(c[1] * ls), int(c[2] * ls)
                fr.R[k], fr.G[k], fr.B[k] = lut[min(ir, lmax)], lut[min(ig, lmax)], lut[min(ib, lmax)]


def draw_chips(fr, bd, room, view, cam, rec, objs):
    """The 36 chips: thin triangles a few millimetres across, each a pixel or two here. Drawn with the same glass shading,
    blended by how much of the pixel the triangle covers."""
    PW, PH = view.PW, view.PH
    lut, lmax, ls = LUT, LUT_MAX, LUT_SCALE
    for b, p in enumerate(rec.pieces):
        if p.kind != "chip":
            continue
        pos, q = objs[b + 1]
        pts = []
        for v in p.local[:3]:
            w = apply_quat((v[0], v[1], 0.0), q)
            s = cam.project(view, (pos[0] + w[0], pos[1] + w[1], pos[2] + w[2]))
            if s is None:
                break
            pts.append(s)
        if len(pts) < 3:
            continue
        sx, sy = (pts[0][0] + pts[1][0] + pts[2][0]) / 3, (pts[0][1] + pts[1][1] + pts[2][1]) / 3
        px, py = int(sx), int(sy)
        if not (0 <= px < PW and 0 <= py < PH):
            continue
        i = py * PW + px
        depth = (pts[0][2] + pts[1][2] + pts[2][2]) / 3
        if depth >= fr.Z[i]:
            continue
        area = abs((pts[1][0] - pts[0][0]) * (pts[2][1] - pts[0][1]) - (pts[2][0] - pts[0][0]) * (pts[1][1] - pts[0][1])) / 2
        n = apply_quat((0.0, 0.0, 1.0), q)
        d = (pos[0] - cam.p[0], pos[1] - cam.p[1], pos[2] - cam.p[2])
        if n[0] * d[0] + n[1] * d[1] + n[2] * d[2] > 0:
            n = (-n[0], -n[1], -n[2])
        c = shade_glass(room, (depth, n), d, (bd.LR[i], bd.LG[i], bd.LB[i]))
        a = min(1.0, area)
        ir, ig, ib = int(c[0] * ls), int(c[1] * ls), int(c[2] * ls)
        fr.R[i] += (lut[min(ir, lmax)] - fr.R[i]) * a
        fr.G[i] += (lut[min(ig, lmax)] - fr.G[i]) * a
        fr.B[i] += (lut[min(ib, lmax)] - fr.B[i]) * a


DUST_DISPLAY = int(aces(1.0, 1.0, 1.0)[0] * 255 + 0.5)    # the white PointsMaterial after tone mapping


def draw_dust(fr, view, cam, dust):
    """The 260 specks: PointsMaterial sprites of size 0.0025 with size attenuation (gl_PointSize = size x (height / 2) /
    depth), opacity 0.9, blended over whatever is nearer than them. Each covers (size in pixels)^2 of its pixel."""
    PW, PH = view.PW, view.PH
    k = DUST_SIZE * PH / 2
    w = DUST_DISPLAY
    for j in range(0, len(dust), 3):
        s = cam.project(view, (dust[j], dust[j + 1], dust[j + 2]))
        if s is None:
            continue
        px, py = int(s[0]), int(s[1])
        if not (0 <= px < PW and 0 <= py < PH):
            continue
        i = py * PW + px
        if s[2] >= fr.Z[i]:
            continue
        size = k / s[2]
        a = DUST_OPACITY * min(1.0, size * size)
        fr.R[i] += (w - fr.R[i]) * a
        fr.G[i] += (w - fr.G[i]) * a
        fr.B[i] += (w - fr.B[i]) * a


class Renderer:
    """Draws the page's frame: the opaque scene (kept while the camera holds still), then glass, chips and dust."""

    def __init__(self, room):
        self.room, self.stage = room, Stage(room)
        self.bd, self.key = None, None

    def render(self, rec, cam_aim, view, t):
        fi = t * (240 / REC_EVERY)
        broken, objs, dust = show_frame(rec, fi)
        pos, aim = place_camera(cam_aim, fi, view.aspect)
        cam = Cam(view, pos, aim)
        if cam.key != self.key:
            self.bd, self.key = Backdrop(self.stage, view, cam), cam.key
        fr = Frame(self.bd)
        draw_glass(fr, self.bd, self.room, view, cam, glass_bodies(rec, broken, objs))
        if broken:
            draw_chips(fr, self.bd, self.room, view, cam, rec, objs)
            draw_dust(fr, view, cam, dust)
        return fr


def new_drop(rand, force, bounce):
    """The page's newDrop() without the meshes: cut a glass, simulate it, build the camera path."""
    pieces = make_pieces(rand)
    rec = simulate(pieces, rand, {"force": force, "bounce": bounce})
    return rec, build_camera_path(rec)


# ---------- dumps for the twin check ----------
DUMP_SEEDS = [1, 7, 4242]
SIM_RUNS = [{"seed": 7, "force": 1, "bounce": 0.3}, {"seed": 4242, "force": 2, "bounce": 0.6},
            {"seed": 31337, "force": 0.3, "bounce": 0}]


def dump_pieces():
    out = []
    for seed in DUMP_SEEDS:
        pieces = make_pieces(lehmer(seed))
        out.append(json.dumps({"seed": seed, "pieces": [{"kind": p.kind, "pos": p.pos, "idx": p.idx, "centroid": p.centroid,
                                                          "size": p.size, "contactPts": [list(v) for v in p.contact_pts]}
                                                         for p in pieces]}))
    return out


def dump_sim():
    out = []
    for run in SIM_RUNS:
        rand = lehmer(run["seed"])
        rec = simulate(make_pieces(rand), rand, {"force": run["force"], "bounce": run["bounce"]})
        out.append(json.dumps({"run": run, "stride": rec.stride, "slideEnd": rec.slide_end, "impact": rec.impact,
                               "impactPoint": list(rec.impact_point), "duration": rec.duration,
                               "breakFrame": rec.break_frame, "frames": len(rec.frames)}))
        for f in rec.frames:
            out.append(json.dumps(f.tolist()))
        out.append(json.dumps({"camAim": build_camera_path(rec)}))
    return out


def play_schedule(n, pattern):
    """Frame times in ms for the playback dump: uneven, and with long frames that hit the page's 0.1 s cap."""
    now, out = 0.0, []
    for f in range(n):
        now += pattern[f % len(pattern)]
        out.append(now)
    return out


PLAY_RUNS = [
    {"seed": 9, "speed": 0.1, "force": 1, "bounce": 0.3, "view": [120, 76], "reduce": False,
     "now": play_schedule(600, [16.7, 33.4, 16.6, 8.3, 120.0]),
     "events": [[200, "point", 0.62], [210, "step", 1], [215, "step", -10], [230, "space", 0], [300, "space", 0]]},
    {"seed": 21, "speed": 0.25, "force": 1.5, "bounce": 0.45, "view": [60, 100], "reduce": False,
     "now": play_schedule(420, [33.3, 33.4, 16.7]),
     "events": [[20, "point", 0.25], [40, "point", 0.97], [45, "step", 10]]},
    {"seed": 5, "speed": 0.04, "force": 0.6, "bounce": 0.1, "view": [120, 76], "reduce": True,
     "now": play_schedule(200, [16.7]), "events": []},
]


def dump_play():
    out = []
    for run in PLAY_RUNS:
        rand = lehmer(run["seed"])
        rec, cam_aim = new_drop(rand, run["force"], run["bounce"])
        pl = Player()
        pl.last = 0
        pl.hold = 0
        pl.set_time(rec, 0)
        aspect = run["view"][0] / run["view"][1]
        out.append(json.dumps({"run": run, "duration": rec.duration, "impact": rec.impact, "pieces": len(rec.pieces)}))
        events = {f: (kind, v) for f, kind, v in run["events"]}
        for f, now in enumerate(run["now"]):
            if f in events:
                kind, v = events[f]
                if kind == "point":
                    pl.set_time(rec, v * rec.duration)
                elif kind == "step":
                    pl.set_time(rec, pl.t + (1 / 120) * v)
                elif kind == "space":
                    pl.running = not pl.running
                pl.scrubbed(now)
            mode, tt = pl.frame(rec, now, run["speed"], run["reduce"])
            fi = pl.t * (240 / REC_EVERY)
            broken, objs, dust = show_frame(rec, fi)
            cam, aim = place_camera(cam_aim, fi, aspect)
            rows = []
            for b, (pos, q) in enumerate(objs):
                rows.append([pos[0], pos[1], pos[2], q[0], q[1], q[2], q[3], (1 if broken else 0) if b else (0 if broken else 1)])
            out.append(json.dumps({"f": f, "t": pl.t, "hold": pl.hold, "running": 1 if pl.running else 0,
                                   "scrub": pl.scrub_value, "mode": mode, "time": tt, "objs": rows, "dust": dust.tolist(),
                                   "dustVisible": 1 if broken else 0, "cam": list(cam), "aim": list(aim)}))
    return out


# ---------- terminal output ----------
TEXT_RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (16, 14, 12), (246, 242, 234)    # the page's --card and --ink
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 16
FPS_CAP = 30
MOUSE_ON = "\x1b[?1003h\x1b[?1006h"                 # any-motion SGR reports: the page scrubs on every mouse move
MOUSE_OFF = "\x1b[?1003l\x1b[?1006l"
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)")      # a sequence cut off mid-way
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")          # any complete CSI or SS3 key sequence
ARROWS = {"C": "right", "D": "left"}
SHIFT_ARROWS = {"[1;2C": "sright", "[1;2D": "sleft"}
ESC_WAIT = 0.25                    # how long a cut-off sequence may wait for its end before it is dropped


def to_bytes(fr):
    return ([int(v) for v in fr.R], [int(v) for v in fr.G], [int(v) for v in fr.B])


def to_ansi(fr, view, lines):
    r8, g8, b8 = to_bytes(fr)
    PW = view.PW
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        last = None
        for x in range(PW):
            cell = (r8[a + x], g8[a + x], b8[a + x], r8[b + x], g8[b + x], b8[b + x])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(fr, view):
    r8, g8, b8 = to_bytes(fr)
    PW, n = view.PW, len(TEXT_RAMP) - 1
    rows = []
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        s = []
        for x in range(PW):
            m = (max(r8[a + x], g8[a + x], b8[a + x]) + max(r8[b + x], g8[b + x], b8[b + x])) / 510
            s.append(TEXT_RAMP[min(n, int(m * n + 0.5))])
        rows.append("".join(s).rstrip())
    return rows


class Show:
    """One drop and the page's play state between frames: what newDrop() and frame(now) keep."""

    def __init__(self, rand, speed, force, bounce, reduce_motion):
        self.rand, self.speed, self.force, self.bounce, self.reduce = rand, speed, force, bounce, reduce_motion
        self.play = Player()
        self.mode, self.time = "", ""
        self.new_drop()

    def new_drop(self):
        """New drop: Force and Bounce as set now; the play position goes back to 0 (newDrop's setTime(0))."""
        self.rec, self.cam_aim = new_drop(self.rand, self.force, self.bounce)
        self.play.hold = 0
        self.play.set_time(self.rec, 0)
        self.readout()

    def readout(self):
        slow = 1 if self.reduce else self.speed
        rate = 1 if self.play.t < self.rec.impact - RAMP else slow
        self.mode = ("Slow motion %s\u00d7" % js_to_fixed(slow, 2)) if rate < 1 else "Real time 1.00\u00d7"
        self.time = "%s s" % js_to_fixed(self.play.t - self.rec.impact, 3)

    def tick(self, now):
        if self.play.last is None:
            self.play.last = now
        self.mode, self.time = self.play.frame(self.rec, now, self.speed, self.reduce)

    def scrub_to(self, frac, now):
        """pointermove / pointerdown: the time under the pointer, as a fraction of the canvas width."""
        self.play.set_time(self.rec, frac * self.rec.duration)
        self.play.scrubbed(now)

    def step(self, frames, now):
        """ArrowRight / ArrowLeft: 1/120 s, x10 with Shift."""
        self.play.set_time(self.rec, self.play.t + (1 / 120) * frames)
        self.play.scrubbed(now)

    def toggle(self, now):
        """Space: togglePlay(), and like every key the page handles, it counts as a scrub."""
        self.play.running = not self.play.running
        self.play.scrubbed(now)


def status_lines(sh, W, fps, stride):
    rec, pl = sh.rec, sh.play
    pieces = sum(1 for p in rec.pieces if p.kind != "chip")
    parts = ["slow smash", sh.mode, sh.time, "%d pieces, %d chips" % (pieces, len(rec.pieces) - pieces),
             "force %s" % js_to_fixed(sh.force, 2), "bounce %s" % js_to_fixed(sh.bounce, 2)]
    extra = "clip %.3f of %.3f s%s%s%s · \u2190\u2192 step (Shift x10) · mouse scrubs · N new drop · S speed · F/f force · B/b bounce · Space · Q" % (
        pl.t, rec.duration, " · %.0f fps" % fps if fps else "", " · half width" if stride == 2 else "",
        " · paused" if not pl.running else "")
    full = " · ".join(parts)
    if len(full) <= W:
        lines = [full, extra]
    else:
        lines = [" · ".join(parts[:3]), " · ".join(parts[3:]) + " · " + extra]
    return [(" " + x)[:W].ljust(W) for x in lines]


_pending, _pending_at = "", 0.0   # unfinished escape sequence carried over to later reads, and when it began


def read_keys(fd):
    """Keys pressed since the last frame (case kept; arrows as names), plus ("mouse", b, x, y, down) for SGR reports."""
    global _pending, _pending_at
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 64)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    now = time.monotonic()
    carried = _pending
    data, _pending = carried + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ("A", "B", "C", "D"):
                if data[i + 2] in ARROWS:
                    keys.append(ARROWS[data[i + 2]])      # up and down do nothing here
                i += 3
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if ESC_PREFIX_RE.fullmatch(data, i):   # cut off mid-sequence: wait for the rest over the next reads,
                since = _pending_at if carried and i == 0 else now
                if now - since < ESC_WAIT:          # and drop it if it never comes: never read it as Esc
                    _pending, _pending_at = data[i:], since
                break
            if data.startswith("\x1b[<", i):   # malformed mouse report: skip it, never treat it as Esc
                i += 3
                continue
            m = CSI_RE.match(data, i)          # Home, End, PageUp, F-keys, Shift+Up...: ignore, don't quit
            if m:
                if m[1] in SHIFT_ARROWS:
                    keys.append(SHIFT_ARROWS[m[1]])
                i = m.end()
                continue
            keys.append("esc")
        else:
            keys.append(data[i])
        i += 1
    return keys


def nudge(value, lo, hi, step):
    """A panel slider moved one step, kept on the slider's own 0.05 grid and in its range."""
    k = round(value / SLIDER_STEP) + step
    return min(hi, max(lo, k / round(1 / SLIDER_STEP)))


def handle_key(sh, k, now):
    """Apply one key; True if it quits."""
    if k in ("q", "Q", "esc"):
        return True
    if k == " ":
        sh.toggle(now)
    elif k in ("right", "left", "sright", "sleft"):
        sh.step((10 if k[0] == "s" else 1) * (1 if k.endswith("right") else -1), now)
    elif k in ("n", "N"):
        sh.new_drop()
    elif k in ("s", "S"):
        i = SPEEDS.index(sh.speed) if sh.speed in SPEEDS else 0
        sh.speed = SPEEDS[(i + (1 if k == "s" else -1)) % len(SPEEDS)]
    elif k in ("f", "F"):
        sh.force = nudge(sh.force, *FORCE_RANGE, 1 if k == "F" else -1)
    elif k in ("b", "B"):
        sh.bounce = nudge(sh.bounce, *BOUNCE_RANGE, 1 if k == "B" else -1)
    return False


# ---------- checks ----------
def turn_between(qa, qb):
    """The true turn from qa to qb, 0..2pi (sim-check.mjs check 3: 2 acos(w) of qa^-1 qb)."""
    w = qa[3] * qb[3] + qa[0] * qb[0] + qa[1] * qb[1] + qa[2] * qb[2]
    return 2 * math.acos(max(-1.0, min(1.0, w)))


def selftest():
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    # 1. The seeded rand is the minimal standard generator: 16807, 282475249, 1622650073 from seed 1.
    r = lehmer(1)
    got = [round(r() * 2147483647) for _ in range(3)]
    report("lehmer(1) = minstd", got == [16807, 282475249, 1622650073], "%s" % got)

    # 2. The pinned math: known answers, and within an ulp or two of CPython's libm over a sweep.
    known = [(js_hypot(3, 4), 5.0), (js_hypot(2, 3, 6), 7.0), (js_sin(0.5), 0.479425538604203), (js_cos(0.5), 0.8775825618903728),
             (js_exp(-0.1), 0.9048374180359595), (js_atan2(1.0, 1.0), math.pi / 4), (js_round(-2.5), -2), (js_round(2.5), 3),
             (js_to_fixed(0.0625, 3), "0.063"), (js_to_fixed(-0.0004, 3), "-0.000")]
    bad = [(a, b) for a, b in known if a != b]
    worst = 0.0
    rr = lehmer(5)
    for _ in range(20000):
        x, y, z = (rr() - 0.5) * 20, (rr() - 0.5) * 20, (rr() - 0.5) * 20
        for a, b in ((js_sin(x), math.sin(x)), (js_cos(x), math.cos(x)), (js_exp(x), math.exp(x)),
                     (js_atan2(y, x), math.atan2(y, x)), (js_hypot(x, y, z), math.hypot(x, y, z))):
            worst = max(worst, abs(a - b) / max(abs(b), 1e-300))
    report("pinned math", not bad and worst < 4.5e-16, "%d known answers off, worst relative gap to libm %.2e over 100000 calls"
           % (len(bad), worst))

    # 3. The pieces (makePieces, wallPiece): every wall vertex on the tumbler's outer or inner surface at its height,
    #    7 to 9 sectors, one base, 36 chips, contact points distinct, and the size is the farthest vertex. 40 seeds.
    off, problems, counts = 0.0, [], []
    for seed in range(1, 41):
        pieces = make_pieces(lehmer(seed * 7919))
        walls = [p for p in pieces if p.kind == "wall"]
        kinds = [p.kind for p in pieces]
        if kinds.count("base") != 1 or kinds.count("chip") != 36:
            problems.append("seed %d: %d bases, %d chips" % (seed, kinds.count("base"), kinds.count("chip")))
        sectors = len({round(p.shape[0][0], 12) for p in walls})
        if not 7 <= sectors <= 9:
            problems.append("seed %d: %d sectors" % (seed, sectors))
        for p in walls:
            for k in range(0, len(p.pos), 3):
                x, h, z = p.pos[k:k + 3]
                r_ = math.hypot(x, z)
                off = max(off, min(abs(r_ - ro(h)), abs(r_ - ri(h))))
                if not BASE - 1e-12 <= h <= GH + 1e-12:
                    problems.append("seed %d: a vertex at height %.4f" % (seed, h))
        for p in pieces:
            keys = {tuple(js_round(c * 1e5) for c in v) for v in p.contact_pts}
            far = max(math.hypot(*v) for v in p.local)
            if len(keys) != len(p.contact_pts) or abs(far - p.size) > 1e-15:
                problems.append("seed %d: contact points or size" % seed)
        counts.append(len(walls))
    report("pieces", off < 1e-15 and not problems, "40 cuts, %d..%d wall pieces each, every wall vertex within %.1e m of the "
           "shell, %d problems%s" % (min(counts), max(counts), off, len(problems), " (first: %s)" % problems[0] if problems else ""))

    # 4. Timing with no tip (sim-check.mjs 1): it leaves the table edge after 0.12 m / 0.55 m/s, then falls the 0.76 m
    #    table height in sqrt(2 x 0.76 / 9.8) s before it breaks.
    rand = lehmer(7)
    rec = simulate(make_pieces(rand), rand, {"tip": 0})
    slide, fall = 0.12 / 0.55, math.sqrt(2 * 0.76 / 9.8)
    report("timing", abs(rec.slide_end - slide) <= STEP * 1.5 and abs(rec.impact - rec.slide_end - fall) <= STEP * 2,
           "slide %.4f s (expected %.4f), fall %.4f s (expected %.4f)" % (rec.slide_end, slide, rec.impact - rec.slide_end, fall))

    # 5. and 6. A normal drop, five seeds (sim-check.mjs 2 and 3): every piece and speck ends on the floor, not under
    #    it, and still; and no body turns more than half a turn between two recorded frames it is drawn in.
    worst_low, worst_moved, details = math.inf, 0.0, []
    worst_turn, over, pairs = 0.0, 0, 0
    for seed in (1, 2, 3, 4, 5):
        rand = lehmer(seed * 101)
        pieces = make_pieces(rand)
        rec = simulate(pieces, rand, {})
        n = len(rec.frames)
        last, prev = rec.frames[n - 1], rec.frames[n - 13]
        lowest, moved = math.inf, 0.0
        for i, p in enumerate(pieces):
            o = (i + 1) * 7
            q = (last[o + 3], last[o + 4], last[o + 5], last[o + 6])
            for v in p.local:
                lowest = min(lowest, apply_quat(v, q)[1] + last[o + 1])
            moved = max(moved, math.hypot(last[o] - prev[o], last[o + 1] - prev[o + 1], last[o + 2] - prev[o + 2]))
        for k in range((len(pieces) + 1) * 7, rec.stride, 3):
            lowest = min(lowest, last[k + 1])
            moved = max(moved, math.hypot(last[k] - prev[k], last[k + 1] - prev[k + 1], last[k + 2] - prev[k + 2]))
        worst_low, worst_moved = min(worst_low, lowest), max(worst_moved, moved)
        details.append("%d pieces" % len(pieces))
        for b in range(len(pieces) + 1):
            o = b * 7
            for i in range(n - 1):
                if (i >= rec.break_frame) if b == 0 else (i < rec.break_frame):
                    continue
                A, B = rec.frames[i], rec.frames[i + 1]
                qa, qb = (A[o + 3], A[o + 4], A[o + 5], A[o + 6]), (B[o + 3], B[o + 4], B[o + 5], B[o + 6])
                full = turn_between(qa, qb)
                pairs += 1
                worst_turn = max(worst_turn, full)
                over += full > math.pi
    report("on the floor and still", worst_low > -0.001 and worst_moved < 0.002,
           "5 drops (%s): lowest point %.2f mm, the most anything moved in the last 0.1 s %.2f mm (limits -1 and 2 mm)"
           % (", ".join(details), worst_low * 1000, worst_moved * 1000))
    report("spin cap", over == 0 and pairs > 50000 and worst_turn < 0.75 * math.pi,
           "%d frame pairs, worst recorded turn %.1f deg (limit 180), MAX_SPIN %.0f rad/s"
           % (pairs, math.degrees(worst_turn), MAX_SPIN))

    # 7. The camera path: smoothed forwards and backwards, it settles 3 cm over the impact point and never goes under
    #    the floor-hugging minimum of 5 cm.
    rand = lehmer(9)
    rec, aim = new_drop(rand, 1, 0.3)
    ip = rec.impact_point
    end = aim[-1]
    lowest = min(place_camera(aim, f, 120 / 76)[0][1] for f in range(len(aim)))
    gap = math.hypot(end[0] - ip[0], end[1] - ip[1] - 0.03, end[2] - ip[2])
    report("camera path", gap < 1e-6 and lowest >= 0.05,
           "last aim %.2e m from 3 cm over the impact, lowest camera height %.3f m" % (gap, lowest))

    # 8. Playback (frame()): real speed until 0.12 s before the impact, then 0.10x; at the end it holds 1.5 s and
    #    starts again. At 60 fps that is (impact - 0.12) + (duration - impact + 0.12) / 0.1 + 1.5 s of wall time, less
    #    up to 1/6 s because the frame that crosses impact - 0.12 still moves at 1x, and give or take two 1/60 s frames.
    pl = Player()
    pl.last, pl.hold = 0, 0
    pl.set_time(rec, 0)
    now, loop, rates = 0.0, None, set()
    for f in range(1, 60 * 40):
        before = pl.t
        now = f * 1000 / 60
        pl.frame(rec, now, 0.1)
        if pl.t > before:
            rates.add(round((pl.t - before) * 60, 6))
        if before > 0 and pl.t == 0:
            loop = now / 1000
            break
    expect = (rec.impact - RAMP) + (rec.duration - rec.impact + RAMP) / 0.1 + 1.5
    rates = sorted(rates)
    report("playback", loop is not None and expect - 1 / 6 - 2 / 60 <= loop <= expect + 2 / 60 and rates[-1] == 1.0
           and rates.count(0.1) == 1 and all(0.1 <= r <= 1.0 for r in rates),
           "loops back to 0 after %.3f s at 60 fps (expected %.3f - 1/6 .. + 1/30), clip rates seen %s"
           % (loop or -1, expect, ", ".join("%gx" % r for r in rates)))

    # 9. The picture: at 120x40 the intact glass is drawn on the table at 0.1 s, and the pieces and dust on the floor
    #    at 0.65 s, each changing a fair number of pixels against the scene without them.
    room = Room()
    ren = Renderer(room)
    view = View(120, 38)
    shown = []
    for t in (0.1, rec.impact + 0.05):
        fr = ren.render(rec, aim, view, t)
        bd = ren.bd
        changed = sum(1 for i in range(len(fr.R)) if (fr.R[i], fr.G[i], fr.B[i]) != (bd.R[i], bd.G[i], bd.B[i]))
        shown.append(changed)
    report("glass drawn", shown[0] > 60 and shown[1] > 60, "pixels changed by the glass: %d intact at 0.1 s, %d broken at %.2f s"
           % (shown[0], shown[1], rec.impact + 0.05))

    # 10. The table's shadow falls inside the sun's 3 x 3 m shadow camera, so no part of it is cut off.
    lx = (SUN[2], 0.0, -SUN[0])
    ln = math.hypot(*lx)
    lx = (lx[0] / ln, 0.0, lx[2] / ln)
    ly = cross(SUN, lx)
    worst = 0.0
    for sx, sy, sz, cx, cy, cz in TABLE_BOXES:
        for x in (cx - sx / 2, cx + sx / 2):
            for y in (cy - sy / 2, cy + sy / 2):
                for z in (cz - sz / 2, cz + sz / 2):
                    k = y / SUN[1]
                    for p in ((x, y, z), (x - SUN[0] * k, 0.0, z - SUN[2] * k)):
                        worst = max(worst, abs(p[0] * lx[0] + p[2] * lx[2]), abs(p[0] * ly[0] + p[1] * ly[1] + p[2] * ly[2]))
    report("shadow camera", worst <= SHADOW_HALF, "the table and its floor shadow reach %.3f m from the light's axis (limit %.1f)"
           % (worst, SHADOW_HALF))

    # 11. The embedded room is the page's own HDR: re-bake it from ThreeJSSlowSmash when that repo is next door.
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), HDR_REL)
    if os.path.exists(path):
        env = {}
        exec(bake_room(path), env)
        same = unpack(env["ENV_DATA"], 4, ENV_W * 4) == unpack(ENV_DATA, 4, ENV_W * 4)
        report("room is the page's HDR", same, "re-baked %s: %s" % (os.path.normpath(path),
               "byte-identical to ENV_DATA" if same else "differs from the embedded data"))
    else:
        print("SKIP  room is the page's HDR: %s not found" % os.path.normpath(path))
    return 0 if ok else 1


# ---------- main ----------
def parse_args(argv):
    ap = argparse.ArgumentParser(description="A drinking glass slides off a table and breaks on a tiled floor, in slow motion, in the terminal.")
    ap.add_argument("--speed", type=float, choices=SPEEDS, default=0.1, help="slow motion: 0.04, 0.1 or 0.25 (default 0.1)")
    ap.add_argument("--force", type=float, default=1.0, help="how hard it breaks, %.1f..%.1f (default 1)" % FORCE_RANGE)
    ap.add_argument("--bounce", type=float, default=0.3, help="restitution on the floor, %.1f..%.1f (default 0.3)" % BOUNCE_RANGE)
    ap.add_argument("--reduced-motion", action="store_true", help="as prefers-reduced-motion: play at real speed")
    ap.add_argument("--seed", type=int, help="seed the cut and the break (default: new every drop; --at uses 1)")
    ap.add_argument("--at", type=float, metavar="T", help="print one plain-text frame at T seconds into the clip and exit")
    ap.add_argument("--dump-pieces", action="store_true", help="print makePieces() results as JSON lines")
    ap.add_argument("--dump-sim", action="store_true", help="print simulate() recordings and camera paths as JSON lines")
    ap.add_argument("--dump-play", action="store_true", help="print newDrop() + frame() playback as JSON lines")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with gravity halved: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    ap.add_argument("--bake-room", metavar="HDR_B64", help=argparse.SUPPRESS)
    ap.add_argument("--bake-textures", metavar="DIR", help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if not FORCE_RANGE[0] <= args.force <= FORCE_RANGE[1]:
        ap.error("--force must be between %.1f and %.1f" % FORCE_RANGE)
    if not BOUNCE_RANGE[0] <= args.bounce <= BOUNCE_RANGE[1]:
        ap.error("--bounce must be between %.1f and %.1f" % BOUNCE_RANGE)
    if args.at is not None and not 0 <= args.at <= 600:
        ap.error("--at must be between 0 and 600 seconds")
    return args


def scene_size():
    W, H = shutil.get_terminal_size((100, 40))
    return W, H - STATUS_ROWS


def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())


def bench(frames, args):
    W, rows = scene_size()
    view = View(W, rows)
    t0 = time.perf_counter()
    ren = Renderer(Room())
    t1 = time.perf_counter()
    sh = Show(lehmer(7), args.speed, args.force, args.bounce, False)
    t2 = time.perf_counter()
    print("%dx%d start-up: room and stage %.0f ms, one drop (cut, simulate, camera path) %.0f ms"
          % (W, rows + STATUS_ROWS, (t1 - t0) * 1000, (t2 - t1) * 1000))
    rec = sh.rec

    def run(label, times):
        tim = {"render": 0.0, "encode": 0.0}
        start = time.perf_counter()
        for t in times:
            a = time.perf_counter()
            sh.play.t = t
            fr = ren.render(rec, sh.cam_aim, view, t)
            b = time.perf_counter()
            to_ansi(fr, view, status_lines(sh, W, 0, 1))
            c = time.perf_counter()
            tim["render"] += b - a
            tim["encode"] += c - b
        total = time.perf_counter() - start
        print("%dx%d %-44s %5.1f fps (%s ms per frame)" % (W, rows + STATUS_ROWS, label, len(times) / total,
              ", ".join("%s %.1f" % (k, v / len(times) * 1000) for k, v in tim.items())))
    fall = rec.impact - RAMP
    n = max(2, int(fall * 30))
    run("real time 0..%.2f s: slide and fall" % fall, [fall * k / n for k in range(n)])
    run("slow motion %.2fx from %.2f s: the break" % (args.speed, fall),
        [min(rec.duration, fall + args.speed / 30 * k) for k in range(frames)])
    run("held at %.1f s: pieces at rest" % rec.duration, [rec.duration] * frames)


def main():
    global CONTROL
    args = parse_args(sys.argv[1:])
    if args.selftest or args.selftest_control:
        if args.selftest_control:
            CONTROL = True
            print("control run: gravity halved inside simulate(), the checks must fail")
        sys.exit(selftest())
    if args.dump_pieces:
        write_safely("\n".join(dump_pieces()) + "\n")
        return
    if args.dump_sim:
        write_safely("\n".join(dump_sim()) + "\n")
        return
    if args.dump_play:
        write_safely("\n".join(dump_play()) + "\n")
        return
    if args.bake_room or args.bake_textures:
        write_safely((bake_room(args.bake_room) if args.bake_room else "") +
                     (bake_textures(args.bake_textures) if args.bake_textures else ""))
        return
    if args.bench:
        bench(args.bench, args)
        return

    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return
        sh = Show(lehmer(1 if args.seed is None else args.seed), args.speed, args.force, args.bounce, args.reduced_motion)
        sh.play.set_time(sh.rec, args.at)
        sh.readout()
        view = View(W, rows)
        fr = Renderer(Room()).render(sh.rec, sh.cam_aim, view, sh.play.t)
        text = [s.rstrip() for s in status_lines(sh, W, 0, 1)] + to_text(fr, view)
        write_safely("\n".join(text) + "\n")
        return

    # Everything that can fail is built before the terminal changes, so nothing here can strand it.
    rand = random.random if args.seed is None else lehmer(args.seed)
    room = Room()
    ren = Renderer(room)
    sh = Show(rand, args.speed, args.force, args.bounce, args.reduced_motion)
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame):            # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, size, stride = None, None, 1
    fps, slow, quick, frames, acc = 0.0, 0, 0, 0, 0.0
    try:
        while True:
            if suspend[0]:
                do_suspend()
            start = time.monotonic()
            W, rows = scene_size()
            if (W, rows) != size or redraw[0]:
                size, redraw[0] = (W, rows), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows, stride) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
            now = time.monotonic() * 1000
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, down = k
                    # any press or move of the mouse, not the wheel, scrubs: the page's pointermove and pointerdown
                    if view and not b & 64 and (down or b & 32):
                        sh.scrub_to(min(1.0, max(0.0, (x - 0.5) / W)), now)
                    continue
                if handle_key(sh, k, now):
                    return
            if not view:
                out.write("\x1b[H\x1b[38;2;255;255;255mMake the terminal at least %dx%d." % (MIN_W, MIN_H))
                out.flush()
                time.sleep(0.3)
                sh.play.last = time.monotonic() * 1000
                continue
            sh.tick(now)
            fr = ren.render(sh.rec, sh.cam_aim, view, sh.play.t)
            out.write(to_ansi(fr, view, status_lines(sh, W, fps, stride)))
            out.flush()
            spent = time.monotonic() - start
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
                # Below 12 fps the scene is traced at half width; above 22 it goes back.
                slow = slow + 1 if fps < 12 else 0
                quick = quick + 1 if fps > 22 else 0
                if stride == 1 and slow >= 2:
                    stride, slow, size = 2, 0, None
                elif stride == 2 and quick >= 4:
                    stride, quick, size = 1, 0, None
            time.sleep(max(0.0, 1 / FPS_CAP - spent))
    except KeyboardInterrupt:
        pass
    finally:
        if old and hasattr(signal, "SIGTSTP"):
            signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        leave()


# ---------- baked data (generated: python3 slowsmash.py --bake-room ../../ThreeJS/ThreeJSSlowSmash/textures/blinds_1k.hdr.b64.txt
# --bake-textures DIR, where DIR holds the page's JPGs shrunk to BMP by sips as TEXTURES says) ----------
ENV_DATA = """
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
"""   # from a 1024x512 HDR
FLOOR_TEX = """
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
3iQyaBBNMtdsh8h8ampqbGzpeatXEShqqU0qA6IHHyMYMJHwg7/hM3fv3HXD9T9bsuwQLFtH1jumE8rcn0WiqfGVOTBDtbGOhO54
38fImrXnMrdF6TM5d5P4MD3jJvJARcc6mP/vH/7p7V+9jldrEFUrhXzRPP24J11g0kwTsec9VIUcJVoH64pxqTfnh4dGT/gS8Gfi
KpeCigxSSZq13aGpIjhhM6tqdQXY7HNxnWt+8iOQWSPwrkle0L2im2PysOaaLYazsBEQYWTkkI0XrJfPS3+ZXR2qsnZLCCJtPFkM
1hQB0nQaNtu3Z+/Prr2mOlThxGbgbV1hrNBR0BdMjHp/XRPIAgIBIOT1VXg7Tt9MmWbqjSO/WGFLpUosR7lmOI7HAfr/w9//41ta
PyYNsJaWaMrVsJE6HQWyfW9wlQNr0U2JXavTrFWHv3jiiWbiOt0lzi5mtMTUkLMcY3CBaTS4xdW//rpr6E0P5r30zb0JHPJj2s+L
xbwp3uBvQZxFC5dBA3P8CICnNt7Zpl/b+FNm+Db1oYlI7N2955ZbbxobGwHoYmkxSW2q+Oj4sLmYN2uAFZutOb1qp1+rjq08a6Up
R/8wxtjr874SChqXZCKBBgtBb//1//z77TveL5UqvNaQRhMoVDsB854jSMDOJufntetB4tjMkoM4Q7UR0N9sdqBpXXMcNPeDzJo9
gJGW6bO7+65fmP2acCXlfXDDbJuzgOAlZQa0z7t0hQOHauOXX3mF9lz2pKzNSgeFypGhiVkbwxcmHoj/7t+779qfXbNo0QIAgEG1
htSemYITUI5tEcA2sSZ/y6Uq0I7MhXasSnnkS6d+ifkdvsgU/xhv0ZSFmL5CInzRb37wV3/5t7t2b2PPKUVSBmBKgUFCQ4OfZ9hp
MJiOu5AwYA8OYOHEk0829yYz7Gb2KzcZSf1mpHf6ZfNz+mL3bWJ4/OSX99xOV3cw4jJrT+DK6W+SjfWSO49KmLoddBgbXXzplVf0
ux3ibRprSrepuKYF4YGa8DVN+dSByR//5N8POeQQ4HFh/l5WLtXu1MF+Mu5V++wGM8Q0gNzTSwZdG1KQC8vrNqy3lXGN5vlPideD
oygse+PHxGGM4r/8i785MLm/VKwAN/RUr/K67WarxaGIgPHwYSnw9CzMHLae6rGTvvSlrKtRkziDwJcKjprrXE5bawcRJEmxwQsb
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
"""   # FloorsCheckerboard_S_Diffuse.jpg, 128x128 sRGB
STUCCO_TEX = """
eNrtWutawyAMhb3/szl1+6xPs6yWFrlDIASqyw/tWi6nh9xIWW7vQggAkFKKTfT1+ne9VnfUI91GNVxvmB1NWW8+Hg89iN1mvX+x
5pIgYP+n7sSGVUjMR8uGv0p+8Aen8F/T6wky0Dc8YFq+Pq/BN62WGHXVhKSlgf8pJI0/QqYyBzkIslqmfbHI9Wcq/ucT10Yc/L7C
NNgjG/6E4QO/nqMYW+5XcUSn+dgOv56w4tfVdCYz4w9iy9rv5CuSxB9Ufh6LKJ0F7z+tkeOr4wIgWseM/+QnEDuaw0MdfpXi9jMN
Z2T7p5W9dOCfNTuixX/4ZpgWf6POILvneWDO386OH+8ptr3mAP/ZyRu7ziGbP08XFOwVqdh/Ge+IxkPHzz51uf5wJXImJ9X2W05s
YUvQy0+rb832a2YmIrc+sLWWhDZC539K5g3V4grqdQlps98At6GnKUjlGTiS/+ymntxGakJ53P/DuAobCf/9PKcPrD7lJrHfIyJK
Hvyaz/XCxg9eFah9M9J3O2PiR9LYY9eGnp06/2S1ek9/RmfJu94iVA5fv5rLo7Lhp3DCgZpYb/1pgV3Sd0T8mrf+wy/f9w/9ef1U
gt4/zhkLnO8vpxOFf9v6SU7eOuX/Q8NujWb+7fMPowNuPglfbm/6NBEhsPQxJOb4O452VP0kWlwamj8kneGv/wkqGDAeKsCVPcn1
p/kdsUFn15aX/3zh/5/4Vdr/wj+f/ow93smq/8O39h3yHyEvzkdzgoAVI0rh1+XoxAjqSLyTVZqlbD2OefDeb3mMJurKBnpwdf0E
ohL4hg==
"""   # white_stucco_diff_2k.jpg, 64x64 sRGB
WOOD_TEX = """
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
4N1yxN5FBf3+/1kbaio=
"""   # hardwood2_diffuse.jpg, 128x64 sRGB
STUCCO_ROUGH = 0.8806   # white_stucco_rough_1k.jpg: the mean of its green channel (three.js reads roughness from G)
WOOD_ROUGH = 0.3650   # hardwood2_roughness.jpg: the mean of its green channel (three.js reads roughness from G)


if __name__ == "__main__":
    main()
