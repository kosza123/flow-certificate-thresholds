"""Exact arithmetic for the 77/250 Sidon size estimate.

Run with python3 -IB verify_independent.py. Only the standard library is needed.
The analytic input is the energy proposition and renewal estimates in
Marlon Moenius, Explicit lower-order terms in the diameter and size bounds
for Sidon sets, commit eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c.
This independent program checks the new parameters and finite inequalities.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

OFFSET = Q(77, 250)
K = 8193
MESH = 10**10


def fails(k, n):
    """Check sqrt(n) + sqrt(8/9) n^(1/4) + OFFSET < k by squaring twice."""
    v = k - OFFSET
    assert n >= 0 and v > 0
    return n < v*v and (v*v + n)**2 > n * (2*v + Q(8, 9))**2


def last_failing_n(k):
    # At equality sqrt(n) = v + 4/9 - sqrt((8/9)(v+2/9)), v = k - c/d.
    # This gives n = (p^2 + q - 2p sqrt(q))/(9d)^2. We need ceil(n)-1.
    c, d = OFFSET.numerator, OFFSET.denominator
    p = 9*(k*d-c) + 4*d
    q = 8*d*(p-2*d)
    n0 = (p*p + q - isqrt(4*p*p*q) - 1) // (9*d)**2
    assert fails(k, n0) and not fails(k, n0+1)
    return n0


def eps(s):
    assert s >= 0
    return Q(3, 10) if s < 1 else Q(1, 20)*Q(21, 50)**(int(s)-1)


def tail_upper(L):
    """Bound P_L by the geometric estimate or the uniform renewal series."""
    assert L >= 1
    if L >= 12:
        return eps(L-1)/3
    total = -2*L - Q(8, 3)
    for j in range(int(L+1)+1):
        x = L+1-j
        assert isinstance(x, Q) and 0 <= x < 13
        # Horner evaluation of the degree-72 polynomial gives a lower
        # bound. For even j use the upper bound. After the first omitted
        # term, successive term ratios do not exceed 13/74.
        exp_bound = Q(1)
        for t in range(72, 0, -1):
            exp_bound = 1 + x*exp_bound/t
        if j % 2 == 0:
            exp_bound += x**73 / factorial(73) / (1 - Q(13, 74))
        total += (-x)**j * exp_bound / factorial(j)
    return total


def margin(k, B):
    tau = Q(isqrt(2*(k-1)*MESH**2), MESH)
    assert 0 < tau and tau**2 <= 2*(k-1) < (tau+Q(1, MESH))**2
    alpha = max(Q(1, 4), 1-9/(2*tau))
    S = k - 2*tau/3
    T = tau*S
    assert alpha > 0 and S > 0 and B > k and k <= T <= B
    L = B/T
    beta = 2/tau
    C = 1 + Q(13, 4)*k/T
    theta = max(Q(0), 1 - eps((B-Q(k, 2))/T) - (1+alpha)*beta/2)
    X = theta**2/beta**2
    assert beta**2*k >= 2 and 2*X <= k and 2*X < B and 2*X <= T

    gamma = beta**2*k**2 * (2*alpha*(Q(1, 12)-k/(48*T)) - alpha**2/12)
    gamma -= Q(9, 16)*alpha*beta*k
    lambda1 = max(Q(0), theta**2*X/6-Q(1, 4))
    lambda2 = Q(2, 3)*max(Q(0), theta**2*X/(6*C**2)-Q(1, 4))

    # Keep the error caused by the downward rounding of tau.
    base = B-S**2+1/tau**2 + (2*S/3)*(2*(k-1)/tau-tau)
    assert base == S**2*(1+4*(k-1)/(3*T)+1/T**2)-2*S*k+B+2*T/3
    omega_upper = base + 2*T*tail_upper(L)
    return gamma + lambda1 + lambda2 - omega_upper, L


def small():
    pairs = []
    margins = []
    series_cases = 0
    for k in range(1, K):
        B = last_failing_n(k)-1
        if 2*B < k*(k-1):
            pairs.append(k)
            continue
        gap, L = margin(k, B)
        assert gap > 0, (k, B)
        margins.append((gap, k, B))
        series_cases += int(L < 12)
    low, k, B = min(margins)
    assert pairs == list(range(1, 8)) and len(margins) == 8185
    assert (k, B) == (135, 15421)
    scaled = low*10**15
    assert 10724821568410 < scaled < 10724821568411
    print("Pair-count cases", len(pairs))
    print("Energy cases", len(margins))
    print("Taylor cases", series_cases)
    print("Geometric cases", len(margins)-series_cases)
    print("0.010724821568410 < minimum margin < 0.010724821568411")
    print("Minimum at k =", k, "B =", B)


def large():
    # For every k >= K take tau = sqrt(2(k-1)), S = k - 2 tau/3,
    # T = tau S, B = S^2 + 5k/18 and alpha = 1. Then T/k >= tau - 4/3
    # and L = B/T > tau/2 - 2/3. Also beta^2 = 2/(k-1).
    t = Q(128)
    assert 2*(K-1) == t**2
    r = Q(8, 1000)
    b = 2/t
    assert 1/(t-Q(4, 3)) < r < 1
    assert t/2-Q(2, 3)-r/2 > 63
    err = Q(1, 10000)
    assert eps(63) < err

    # For m = floor(L-1) >= 62, tau < 2(m+3).
    # Thus 2 T P_L/k <= 4 (m+3) eps(m)/3. The bound decreases with m.
    m = 62
    assert Q(m+4, m+3)*Q(21, 50) < 1
    assert Q(4, 3)*(m+3)*eps(m) < err

    theta_min = 1-err-b
    C_max = 1+Q(13, 4)*r
    bracket = 2*(Q(1, 12)-r/48) - Q(1, 12)
    assert theta_min > 0 and bracket > 0
    gamma = 2*bracket - Q(9, 16)*b
    u = theta_min**4*Q(K-1, 12*K)
    lambda1 = u - Q(1, 4*K)
    lambda2 = Q(2, 3)*(u/C_max**2 - Q(1, 4*K))
    omega = Q(5, 18)+Q(1, 2*K*(K-1))+err
    assert gamma == Q(20123, 128000)
    assert lambda1 > Q(7817395, 10**8)
    assert lambda2 > Q(4950706, 10**8)
    assert omega < Q(27787779, 10**8) < Q(28489195, 10**8) < gamma+lambda1+lambda2
    # Since S <= k, B+1 > (S+5/36)^2. Completing the square gives
    # (sqrt(k-1) - a/2)^2 < sqrt(N) - (7/9 + 5/36), a = sqrt(8/9).
    assert Q(7, 9)+Q(5, 36) == Q(11, 12)
    assert Q(4, 9)-Q(5, 36) == Q(11, 36) < OFFSET
    print("All k >= 8193 give Omega/k < 0.27787779 and lower sum/k > 0.28489195")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are enabled.")
    large()
    small()
    print("PASS")
