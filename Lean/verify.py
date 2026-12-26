"""Recompute the finite rational inequalities and compare to their Lean inputs.
Python >= 3.10, standard library. Run without -O.
"""
from pathlib import Path
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext
from tempfile import TemporaryDirectory
import sys, subprocess
from math import isqrt
root=Path(__file__).resolve().parent
getcontext().prec=60
def decimal(q):
    return D(q.numerator)/D(q.denominator)
def load(path,name):
    return [[Q(x) for x in line.split(',')] for line in (path/(name+'.txt')).read_text().splitlines()]
def check(name,ns,c,r,extra):
    path=root/'data'/name
    G,H,P,V=[load(path,a) for a in ('G','H','p','upsilon')]
    assert V==[[1]]
    p,=P
    K,N=len(p),len(G[0])
    assert len(G)==len(H)==K and K==5 and N==256
    assert sum(p)==1 and min(p)>0
    assert all(len(u)==N and sum(u)==N and min(u)>=0 for u in G)
    assert all(len(u)==3*N and u[N:2*N]==[1]*N and min(u)>=0 for u in H)
    A=sum(w*sum(y*y for y in row) for w,row in zip(p,H))/N-2
    B=sum(w*sum(x*x for x in row) for w,row in zip(p,G))/N
    assert A>0 and B>0
    # Compute correlations with Python integer dots, not packed digits.
    den=10**16
    def tick(q):
        v=q*den
        assert v.denominator==1
        return v.numerator
    wp=[[tick(w)*tick(x/N) for x in row] for row,w in zip(G,p)]
    yy=[[tick(y) for y in row] for row in H]
    margins=[sum(a*b for row,h in zip(wp,yy) for a,b in zip(row,h[j:j+N]))-den**3 for j in range(2*N+1)]
    assert min(margins)==margins[N]==0
    print(name,'A =',A,'B =',B)
    print('513 inequalities passed. Least noncentral slack:',min((Q(m,den**3),j) for j,m in enumerate(margins) if j!=N))
    print('b =',2*decimal(A*B).sqrt(),'  original threshold =',4*(1+decimal(B/A).sqrt())**2)
    assert A*Q(r)<=Q(c) and B<=Q(c)*Q(r) and Q(c)+2*Q(r)<=Q(557,100)
    if name=='m256':
        assert 4*A*B<Q('1.889479980')**2
        assert B<A*Q('1.738612')**2 and 4*(1+Q('1.738612'))**2<30
    with TemporaryDirectory() as td:
        dest=Path(td)/(ns+'.lean')
        subprocess.run([sys.executable,str(root/'generate.py'),str(path),'--namespace',ns,
                        '--c',c,'--r',r,'--chunk','24','-o',str(dest),*extra],check=True)
        assert dest.read_bytes()==(root/'lean'/dest.name).read_bytes()
        print('Reproduced',dest.name,'byte for byte')
def nodes():
    z=(Q(10869040,10**7),Q(10869041,10**7))
    assert z[0]**2 < Q(11813604,10**7) < Q(11813605,10**7) < z[1]**2
    bounds=[]
    for j in range(13):
        t=Q(j,12)
        lo,hi=[z[a]**(24+j)-(1+t)*z[1-a]**(12+j)+t*t/2*z[a]**j-2*(2+t)-Q(2,3) for a in range(2)]
        bounds.append(max(-lo,hi))
    assert max(bounds)<Q(21,5000) and Q(21,5000)+Q(1,864)<Q(27,5000)
    print('13-node check passed; largest absolute endpoint of the enclosures:',decimal(max(bounds)))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    nodes()
    check('m256','M256','0.944739990','1.738611808',['--coeff','1.889479980','--ratio','1.738612'])
    check('final','FinalCert','0.943668097704','2.3129882189199',['--trial-only'])
    print('PASS')
