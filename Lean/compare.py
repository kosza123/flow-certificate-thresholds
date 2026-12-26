"""Exact thresholds for the integer parts of two real upper bounds.

No numerical square roots. The original upper bound is the one displayed
in the Vos26 row of Tao's optimization problem 5a. No claim about the
actual maximum size of a Sidon set at either threshold.
"""
from math import isqrt
def threshold(k, new):
    # Old: (k - sqrt(72*k-16)/9)^2. New: (k - sqrt(72*k-72)/9)^2
    # Inversion of the new formula needs k>=2. At k=1 both lengths are 1.
    assert k>=1
    if k==1:return 1
    q=72*k-(72 if new else 16)
    return (81*k*k+q-isqrt(324*k*k*q)+80)//81
def permits(k,N,new):
    if k==1:return N>=1
    q=72*k-(72 if new else 16)
    v=81*k*k+q-81*N
    return v<=0 or v*v<=324*k*k*q
if __name__=="__main__":
    for k in (3,10,20,30,50,100,200,500,1000,10000,1000000):
        a,b=(threshold(k,z) for z in [False,True])
        print(f'k={k:<7} old min N {a:>13}  new min N {b:>13}  change {b-a}')
    changes=0
    for N in [100,1000,10000,100000,1000000,10000000]:
        # For k in this range, [old threshold, new threshold) are disjoint.
        recent=0; last=0
        for k in range(1,2*isqrt(N)+10):
            a,b=(threshold(k,z) for z in [False,True])
            assert last<=a<=b
            last=b
            for z,t in enumerate((a,b)):
                assert permits(k,t,z) and not permits(k,t-1,z)
            recent += max(0,min(N+1,b)-a)
            if a>N: break
        assert a>N
        print(f'1 <= N <= {N:<9} integer improvements {recent}')

def sharpen(k):
    if k<=97: return threshold(k,True)
    # ceil(1 + (k-sqrt(72k-72)/9)^2 - 96/(k-1))
    n=k-1
    q=72*n
    v=81*n*(k*k+1)+n*q-81*96
    u=324*k*k*q*n*n
    t=(v-isqrt(u)+81*n-1)//(81*n)
    def allows(N):
        w=v-81*n*N
        return w<=0 or w*w<=u
    assert allows(t) and not allows(t-1)
    return t

if __name__=="__main__":
    print('With diameter remainder min(1,96/(k-1)):')
    for k in (30,100,200,500,1000,10000,1000000):
        print(k,threshold(k,False),threshold(k,True),sharpen(k))
    for N in [1000000,10000000]:
        changes=gap2=0;last=0
        for k in range(1,2*isqrt(N)+10):
            a=threshold(k,False);b=sharpen(k)
            assert last<=a<=threshold(k,True)<=b
            last=b
            changes += max(0,min(N+1,b)-a)
            if a>N: break
        assert a>N
        print(f'1 <= N <= {N:<9} integer improvements {changes}')
