import mpmath as mp, itertools, random, sys
sys.path.insert(0,'.')
from chain import *
mp.mp.dps=60
def kern(cs):
    n=len(cs); a=[1/mp.conj(x) for x in cs]; t=[-x/mp.conj(x) for x in cs]; m=n//2
    dP,dQ=(m,m-1) if n%2==0 else (m,m)
    rows=[[t[k]**j for j in range(dP+1)]+[-a[k]*t[k]**j for j in range(dQ+1)] for k in range(n)]
    N=n+1; v=[]
    for j in range(N):
        sub=mp.matrix([[rows[k][l] for l in range(N) if l!=j] for k in range(n)])
        v.append((-1)**j*mp.det(sub))
    return v[:dP+1], v[dP+1:]
random.seed(int(sys.argv[1]))
c=[mp.mpc(random.uniform(-2,2),random.uniform(-2,2)) for _ in range(6)]
# Newton on c[5] to make P3/|v| = 0
def f(x):
    cc=c[:5]+[x]; P,Q=kern(cc); return P[3]/ (abs(Q[0])+abs(P[0]))
x=c[5]
for it in range(80):
    fx=f(x); h=mp.mpf(10)**-25
    # treat f as function of real x,y (not holomorphic)
    fr=(f(x+h)-fx)/h; fi=(f(x+1j*h)-fx)/h
    J=mp.matrix([[mp.re(fr),mp.re(fi)],[mp.im(fr),mp.im(fi)]])
    d=mp.lu_solve(J,mp.matrix([-mp.re(fx),-mp.im(fx)]))
    x=x+d[0]+1j*d[1]
    if abs(fx)<mp.mpf(10)**-50: break
c[5]=x
print('c=',[mp.nstr(z,20) for z in c]); print('|P3|',mp.nstr(abs(f(x)),5))
# GenPosN check
def tri(a,b,cc): return mp.det(mp.matrix([[1,a,mp.conj(a)],[1,b,mp.conj(b)],[1,cc,mp.conj(cc)]]))
def cyc(a,b,cc): return mp.det(mp.matrix([[z,z*mp.conj(z),mp.conj(z)] for z in (a,b,cc)]))
mn=min([abs(mp.conj(c[i])*c[j]-c[i]*mp.conj(c[j])) for i in range(6) for j in range(i+1,6)]+[abs(tri(*[c[i] for i in S])) for S in itertools.combinations(range(6),3)]+[abs(cyc(*[c[i] for i in S])) for S in itertools.combinations(range(6),3)])
print('GenPosN min quantity',mp.nstr(mn,5))
# level-5 objects of subfamilies: 5 level-4 points each
for i in range(6):
    sub=[c[k] for k in range(6) if k!=i]
    obj=classical(sub)
    pts=[obj[S] for S in itertools.combinations(range(5),4)]
    # collinearity residual and line
    p0,p1=pts[0],pts[1]; v=p1-p0
    res=max(abs(mp.im((p-p0)/v)) for p in pts)
    print(i,'line resid',mp.nstr(res,5),'dir',mp.nstr(v/abs(v),8),'pts',[mp.nstr(p,6) for p in pts[:2]])
