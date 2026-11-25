import mpmath as mp, sys
sys.path.insert(0,'.')
from d6 import kern
mp.mp.dps=60
c=[mp.mpc(1,0.3),mp.mpc(-0.4,1.1),mp.mpc(-1.2,-0.5),mp.mpc(0.6,-1.3)]
# refine e real part s.t. P0 =0? print P0 normalized as function of e.re
for er in ['-0.3','-0.33','-0.333','-0.33348449997131941523','-0.334','-0.34']:
    e=mp.mpc(mp.mpf(er),0.9)
    P,Q=kern(c+[e]); s=mp.sqrt(sum(abs(u)**2 for u in P+Q))
    print(er, mp.nstr(P[0]/s,8), mp.nstr(Q[2]/s,8), mp.nstr(Q[0]/s,8))
