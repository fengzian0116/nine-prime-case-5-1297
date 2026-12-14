"""Integer-only replay of the finite search. Python 3.9+, no external packages."""
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
import re

FIXED = (5, 1297)
BANNED = (7, 37)

count = Counter()
by_depth = Counter()


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def prime(p):
    if p < 2 or p % 2 == 0:
        return p == 2
    return all(p % k for k in range(3, isqrt(p) + 1, 2))


def tables():
    """Verify the Lucas witnesses, then index the supplied factorizations."""
    text = Path(__file__).with_name("Proof.lean").read_text(encoding="utf-8")
    if "def table (" not in text:
        return {}
    known = {"c2": 2}
    pattern = r"def\s+(\w+)\s*:=\s*(?:c|certify)\s+(\d+)\s+(\d+)\s+\[([\w, ]+)\]"
    for name, p, g, factors in re.findall(pattern, text):
        p, g = int(p), int(g)
        fs = [known[s.strip()] for s in factors.split(",")]
        require(p > 2 and prod(fs) == p - 1, name)
        require(pow(g, p-1, p) == 1, name)
        require(all(pow(g, (p-1)//r, p) != 1 for r in fs), name)
        known[name] = p
    tab = text.split("def table (", 1)[1].split("def factored", 1)[0]
    result = {}
    for row in re.findall(r"\[([\w, ]+)\]", tab):
        fs = [known[s.strip()] for s in row.split(",")]
        result[prod(fs)] = fs
    return result


factors = tables()


def pair(a, b, last):
    """Rule out a*(y-1)*(z-1) = b*y*z + 1 with last < y < z odd primes."""
    d = a-b
    require(d > 0 and gcd(a, b) == 1 and b % 2 == 1, (a, b))
    count["pair states"] += 1
    w = a*b+d
    if w in factors:
        count["factor certificates"] += 1
        divs = {1}
        for r in factors[w]:
            divs |= {r*t for t in divs}
        count["divisors"] += len(divs)
        require(all((t+a) % d for t in divs), (a, b, "divisor"))
        return
    v = a//d + 1
    low = max(last+1, v)
    cut = max(low, v + isqrt(4*v*v//d))
    # A solution below the cut requires (d*y-a) | (a*(y-1)+1).
    for y in range(low, cut):
        if y % 6 not in (1, 5):
            continue
        count["trial y"] += 1
        den = d*y-a
        z, rem = divmod(a*(y-1)+1, den)
        if not rem and y < z and prime(y):
            require(not prime(z), (a, b, y, z))
    # For y >= cut, bound the product and reconstruct the sum.
    upper = cut*(a*(cut-1)+1)//(d*cut-a)
    first = (-pow(b, -1, 4*a)) % (4*a)
    for m in range(first, upper+1, 4*a):
        count["trial products"] += 1
        s, rem = divmod(d*m+a-1, a)
        require(rem == 0, (a, b, m))
        delta = s*s - 4*m
        if delta <= 0 or isqrt(delta)**2 != delta:
            continue
        r = isqrt(delta)
        y, z = (s-r)//2, (s+r)//2
        if y*z == m and cut <= y < z and prime(y):
            require(not prime(z), (a, b, y, z))


def search(a, b, last, k):
    by_depth[k] += 1
    if k == 2:
        pair(a, b, last)
        return
    d = a-b
    lo = max(last, a//d)+1
    hi = (k*a+1)//d
    for p in range(lo, hi+1):
        if p % 6 not in (1, 5) or p in FIXED or p in BANNED:
            continue
        c, e = a*(p-1), b*p
        if gcd(c, e) != 1 or not prime(p):
            continue
        if a*(p-1)**k > b*p**k+1:
            break
        search(c, e, p, k-1)


search(3*prod(q-1 for q in FIXED)//2, prod(FIXED), 7, 9-len(FIXED))

print("No solution.")
print("States by number of unknown primes:", dict(sorted(by_depth.items())))
print("Certificate counts:", dict(sorted(count.items())))
