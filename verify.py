"""Finite sanity checks for the paper. These tests are separate from the Lean proof."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, isqrt

HALF = Fraction(1, 2)
KNOWN = (7, 14, 16, 17, 26, 35, 47, 68, 350, 3788)


@cache
def choose(r, j):
    if j == 0:
        return Fraction(1)
    return choose(r, j - 1) * (r + 1 - j) / j


def pade(m, n):
    p = [choose(n + HALF, j) * comb(m + n - j, m - j) for j in range(m + 1)]
    q = [choose(m - HALF, j) * comb(m + n - j, n - j) for j in range(n + 1)]
    return p, q


def multiply(a, b):
    c = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def check_pade():
    for m, n in product(range(13), repeat=2):
        p, q = pade(m, n)
        assert all((4 ** (m + n)) % a.denominator == 0 for a in p + q)
        expansion = multiply(q, [choose(HALF, j) for j in range(m + n + 2)])
        assert expansion[: m + n + 1] == p + [0] * n
        assert expansion[m + n + 1] != 0
        p1, q1 = pade(m + 1, n)
        d1, d2 = multiply(p, q1), multiply(p1, q)
        assert d1 == d2[:-1] and d2[-1] != 0
    print("169 exact Pade expansions and adjacent determinants passed.")


def weight(x, p):
    s = 0
    while x:
        x, r = divmod(x, p)
        s += r != 0
    return s


def check_families():
    checked = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61):
        for a in range(1, isqrt(p - 1) + 1):
            good = []
            for b in range(1, p):
                expected = (b * b > p) != (2 * a * b > p)
                for t in (2, 3, 5, 11):
                    y = a + b * p**t
                    assert (weight(y**2, p) == 4) == expected
                    checked += 1
                if expected:
                    good.append(b)
            assert len(good) == abs(isqrt(p - 1) - (p - 1) // (2 * a))
            if p == 3 or (p == 5 and a == 1):
                assert not good
            if (p, a) == (5, 2):
                assert good == [2]
    print(f"{checked} expansions of the prime-base families passed.")


def check_bounded_range(max_position=40):
    # Enumerate square candidates rather than iterating over all the roots.
    powers = [3**i for i in range(1, max_position + 1)]
    found = []
    total = 0
    for x, u, v in combinations(powers, 3):
        for a, b, c in product((1, 2), repeat=3):
            z = 1 + a * x + b * u + c * v
            y = isqrt(z)
            if y**2 == z:
                assert y % 3 and weight(z, 3) == 4
                found.append(y)
            total += 1
    assert tuple(sorted(found)) == KNOWN
    print(f"{total} distinct candidates with highest position at most {max_position}.")
    print("Roots in that finite range:", *sorted(found))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all exact checks are enabled.")
    check_pade()
    check_families()
    check_bounded_range()
