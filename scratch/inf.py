import mpmath as mp, itertools, random, sys
sys.path.insert(0,'.')
from d6 import kern, genpos_min
from chain import classical
mp.mp.dps=50
# 1) near-counterexample: perturb cx; classical level-6 point goes to infinity
cx=[mp.mpc(3,-6),mp.mpc(6,-3),mp.mpc(1,2),mp.mpc(-2,-1),mp.mpc(0,-4),mp.mpc(4,0)]
for eps in ['1e-2','1e-4','1e-8']:
    c=list(cx); c[5]=c[5]+mp.mpf(eps)*(1+0.5j)
    o=classical(c); print('eps',eps,'|level-6 point|',mp.nstr(abs(o[tuple(range(6))]),5))
# 2) random families n=7,8: all even-subfamily denominators nonzero, chain exists (classical() prints fails)
random.seed(11); mins=[]
for trial in range(20):
    n=random.choice([7,8]); c=[mp.mpc(random.uniform(-3,3),random.uniform(-3,3)) for _ in range(n)]
    o=classical(c)
    d=min(abs(kern([c[k] for k in S])[0][len(S)//2])/max(abs(x) for x in sum(kern([c[k] for k in S]),[])) for r in (4,6,8) if r<=n for S in itertools.combinations(range(n),r))
    mins.append(d)
print('random n=7,8 families: chains all consistent; min normalized even-level denominator',mp.nstr(min(mins),4))
