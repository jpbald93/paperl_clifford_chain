import mpmath as mp, random, sys
sys.path.insert(0,'.')
from d6 import kern, nrm
mp.mp.dps=30
n=6;m=3
def F(th):
    c=[mp.expj(t) for t in th]; P,Q=kern(c); return P[m]/nrm(P,Q)
for seed in range(5):
    random.seed(seed); th=[mp.mpf(random.uniform(0.1,3.0)) for _ in range(n)]
    vals=[abs(F(th))]
    for it in range(40):
        fx=F(th); h=mp.mpf(10)**-12
        J=[(F(th[:k]+[th[k]+h]+th[k+1:])-fx)/h for k in range(n)]
        A=mp.matrix([[sum(mp.re(a)**2 for a in J), sum(mp.re(a)*mp.im(a) for a in J)],[sum(mp.re(a)*mp.im(a) for a in J), sum(mp.im(a)**2 for a in J)]])
        try: y=mp.lu_solve(A,mp.matrix([-mp.re(fx),-mp.im(fx)]))
        except ZeroDivisionError: break
        st=[mp.re(a)*y[0]+mp.im(a)*y[1] for a in J]; s=mp.sqrt(sum(x*x for x in st))
        if s>0.1: st=[x*0.1/s for x in st]
        th=[a+b for a,b in zip(th,st)]
    print(seed, mp.nstr(abs(F(th)),3), [mp.nstr(t,6) for t in th])
