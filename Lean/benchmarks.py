"""Reproduce the literature comparisons in Section 7 using only integers.
The cited inequalities are inputs. This is separate from the Lean proofs.
"""
from math import isqrt
from compare import threshold, sharpen

def moenius_size(k):
    # k <= sqrt(N) + a N^(1/4) + 1/3 iff
    # 81N >= (9k + 1 - sqrt(72k - 8))^2.
    r, q = 9*k+1, 72*k-8
    return (r*r + q - isqrt(4*r*r*q) + 80)//81

def moenius_diam(k):
    # Strictly greater, so if the square root is integral add one.
    assert k >= 483
    q=72*(k-1)
    c=9*k*k+8*(k-1)+2*k+9
    return (c-isqrt(4*k*k*q-1)+8)//9

def max_k(N, bound):
    # For 1 <= N <= 127 both real upper bounds are less than 16.
    return max(k for k in range(1,17) if bound(k)<=N)

if __name__=="__main__":
    assert 127*1024 < 19**4 < 128*1024
    diff = [N for N in range(1,128)
            if max_k(N,lambda k:threshold(k,True))<max_k(N,moenius_size)]
    print("Theorem 1 strictly tighter after rounding than Moenius size", diff)
    assert diff==[1,15,22,30,40,64]
    print("k, Vos formula, Theorem 1, Theorem 2, Moenius size, Moenius diameter")
    for k in (30,100,1000,10000):
        print(k,threshold(k,False),threshold(k,True),sharpen(k),
              moenius_size(k),moenius_diam(k) if k>=483 else "-")
    assert all(moenius_size(k) >= sharpen(k) for k in range(15,483))
    print("Size comparison for 15 <= k < 483 passed")
