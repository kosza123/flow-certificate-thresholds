#!/usr/bin/env python3
"""Exact arithmetic for the accompanying 77/250 Sidon note. Python 3.10+.

The mathematical input is the energy inequality of Marlon Moenius,
DOI 10.5281/zenodo.25231692, Prop. 4.1 and Appendix A.
The linked public implementation was read and replayed. This implementation
uses a different cutoff calculation, renewal enclosures and rational grid.
All calculations are local and use only integers and rational numbers.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

ALPHA = Q(1)
DECAY = Q(21, 50)
START = 8193


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def exp_bounds(x, limit, order):
    """Horner evaluation and a geometric majorant, all arguments exact."""
    check(0 <= x <= limit < order + 2, "exponential range")
    val = Q(1)
    for i in range(order, 0, -1):
        val = 1 + x * val / i
    error = Q(limit ** (order + 1), factorial(order + 1))
    error *= Q(order + 2, order + 2 - limit)
    return val, val + error


def factors(x, e):
    """The three coefficients multiplying exp(x) in f(j+x)+1."""
    return 1, e-1-x, e*(e-2) - (e-1)*x + x*x/2


def check_renewal():
    # On a cell the factors decrease in x and increase in e.
    cells = 1024
    nodes = [Q(i, cells) for i in range(cells + 1)]
    exponentials = [exp_bounds(x, 1, 15) for x in nodes]
    elo, ehi = exponentials[-1]
    check(Q(27, 10) < elo < ehi < Q(11, 4), "e bounds")
    totals = [Q(0)] * 3
    for i in range(cells):
        bottom = factors(nodes[i+1], elo)
        top = factors(nodes[i], ehi)
        for j in range(3):
            check(0 < bottom[j] <= top[j], ("coefficient", i, j))
            low = bottom[j] * exponentials[i][0]
            high = top[j] * exponentials[i+1][1]
            err = max(2-low, high-2)
            totals[j] += err
            check(err <= (1, Q(3,10), Q(1,20))[j], ("supremum", i, j))
    caps = Q(1, 2), Q(81, 1000), Q(14, 1000)
    for total, cap in zip(totals, caps):
        check(total < cells * cap, "area estimate")
    variation = ehi - 1 + (3 - elo + caps[0])/2 + caps[1] + caps[2]
    variation += DECAY / (20*(1 - DECAY))
    check(variation < Q(9,4), "positive variation")
    check(Q(29,70) < DECAY, "contraction")
    print("Renewal estimates passed on 3 x 1024 cells.")


def eps(x):
    check(x >= 0, "negative renewal argument")
    return Q(3,10) if x < 1 else DECAY**(int(x)-1)/20


def bound_P(length):
    if length >= 12:
        return eps(length-1)/3
    x = length + 1
    s = Q(0)
    for j in range(int(x)+1):
        base = x - j
        lo, hi = exp_bounds(base, 13, 72)
        weight = (-base)**j / factorial(j)
        s += weight * (hi if weight >= 0 else lo)
    return s - 2*x - Q(2,3)


def last_violation(k):
    # Critical real length ((p - sqrt(q))/2250)^2, from C = 77/250.
    p = 2250*k+307
    q = 2000*(2250*k-193)
    n = (p*p + q - isqrt(4*p*p*q) - 1) // (2250**2)
    # Check both sides of the cutoff against the original inequality.
    v = 250*k - 77
    for x, expected in ((n, True), (n+1, False)):
        t = 250**2*x
        fails = t < v*v and 81*(v*v+t)**2 > (18*v+2000)**2*t
        check(x >= 0 and fails == expected, ("cutoff", k, x))
    return n


def energy_margin(k, B):
    tau = Q(isqrt(2*(k-1) * 2**40), 2**20)
    alpha = max(Q(1,4), 1-9/(2*tau))
    check(0 < alpha <= 1, "alpha")
    s = k - Q(2,3)*tau
    t = s*tau
    check(s > 0 and k <= t <= B and k < B, ("scales", k))
    length = B/t
    b = 2*s/t
    theta = max(Q(0), 1-eps(length-k/(2*t))-(1+alpha)*b/2)
    c = 1 + 13*k/(4*t)
    check(b*b*k >= 2 and 2*theta**2 <= k*b*b, ("energy hypotheses", k))
    check(2*theta**2 <= t*b*b and 2*theta**2 < B*b*b, ("end intervals", k))
    # Regroup Omega so the near cancellation is visible. No assumption
    # that the rational tau squared equals 2(k-1) enters this evaluation.
    omega = (s-k)**2 + (B-k*k) + (4*(k-1)*s*s/t + 2*t)/3
    omega += (s/t)**2 + 2*t*bound_P(length)
    gamma = k*(alpha*b*b*k*(Q(2,1) - k/(2*t) - alpha)/12 - 9*alpha*b/16)
    base = theta**4/(6*b*b)
    left = max(Q(0), base - Q(1,4))
    right = Q(2,3)*max(Q(0), base/(c*c)-Q(1,4))
    return gamma + left + right - omega, length


def check_finite():
    margins = []
    elementary, short = [], []
    for k in range(1, START):
        B = last_violation(k) - 1
        if B < k*(k-1)//2:
            elementary.append(k)
            continue
        value, length = energy_margin(k, B)
        check(value > 0, ("energy contradiction failed", k, B))
        if length < 12:
            short.append(k)
        margins.append((value, k, B))
    mn, k, B = min(margins)
    check(mn > Q(1, 100), "minimum at least .01")
    print(f"Finite range 1..{START-1} passed. Pair count cases {elementary}.")
    print(f"Energy cases {len(margins)}. Taylor evaluations of P for {len(short)} cases.")
    print(f"Minimum margin at k={k}, B={B}. Floor of 10^6 times margin = {int(mn*10**6)}.")


def check_large():
    t0, small = 128, Q(1,10000)
    b, ratio = Q(1,64), Q(1,125)
    check(2*(START-1) == t0*t0 and Q(2,t0) == b, "tau lower bound")
    check(1/(t0-Q(4,3)) < ratio, "k/T")
    check(Q(t0,2)-Q(2,3)-ratio/2 > 31, "renewal argument")
    check(eps(31) < small and DECAY*Q(34,33) < 1, "tail decrease")
    tail = Q(4,3)*33*eps(30)
    check(tail < small, "tail bound")
    omega = Q(5,18) + Q(1,START*t0**2) + small
    p = 2*ALPHA*(Q(1,12) - ratio/48) - ALPHA**2/12
    check(p > 0, "sign in Gamma")
    gamma = 2*p - Q(9,16)*ALPHA*b
    theta = 1-small-(1+ALPHA)*b/2
    c = 1+Q(13,4)*ratio
    check(0 < theta < 1 and c > 1, "end constants")
    z = theta**4 * Q(START-1,12*START)
    left = z - Q(1,4*START)
    right = Q(2,3)*(z/(c*c) - Q(1,4*START))
    check(omega < Q(278,1000), "Omega/k")
    for x, num in zip([gamma, left, right], [157,78,49]):
        check(x > Q(num,1000), ("lower bound",num))
    check(gamma+left+right > omega, "large contradiction")
    check(Q(4,9) - Q(5,36) == Q(11,36) < Q(77,250), "additive term")
    print("Large range passed. Floors in millionths for Gamma, Lambda1, Lambda2 and Omega")
    print("after division by k, using the rational comparison bounds, are",
          *(int(x*10**6) for x in (gamma,left,right,omega)))


if __name__ == "__main__":
    check_renewal()
    check_large()
    check_finite()
