"""First allowable interval lengths, using the displayed formulas only."""
from math import isqrt

def size(k, u, v):
    # Inversion of k <= sqrt(N) + a N^(1/4) + u/v.
    p, q = 9*v*k + 4*v - 9*u, 8*v*(9*v*k + 2*v - 9*u)
    return 1+(p*p+q-1-isqrt(4*p*p*q))//(81*v*v)

def diam(k, d):
    # First N with N-1 > (k-a sqrt(k-1))^2 + d*k/18.
    p=18*k*k+16*(k-1)+d*k
    return 2+(p-1-isqrt(1152*k*k*(k-1)-1))//18

def bounds(k):
    u,v=size(k,1,3),size(k,77,250)
    return u,max(u,diam(k,4) if k>=483 else u),v,max(v,diam(k,5) if k>=8193 else v)

if __name__=='__main__':
    print("k, Moenius size, Moenius combined, new size, new combined")
    for k in (64,135,1000,2049,8193,10000):print(k,*bounds(k))
    limit=10**6
    last=0
    past=[0,0]
    count=[0,0]
    for k in range(1,2000):
        u,w,v,z=bounds(k)
        assert last<=u<=v
        last=u
        if u>limit:break
        for i,b in enumerate((u,w)):
            if min(z,limit+1)>b:
                assert past[i]<=b
                past[i]=min(z,limit+1)
                count[i]+=past[i]-b
    assert u>limit
    print("Strictly tighter integer bounds to",limit,"versus size and combined",*count)
