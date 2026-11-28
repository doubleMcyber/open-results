import sys, os, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ratio import *
ks=[2**j for j in range(3,11)]
t=time.time(); g=grid_ii(ks, emax=12, Lmax=12); print('smart', time.time()-t)
for k in ks:
    bb=brute_ii(k, Lmax=12, emax=12)
    N,cand=g[k]
    m,L,e,f=cand
    ex=exact_N('ii',k,m,f,L,e)
    print(k, float(bb[0]/k), bb[1:], float(ex/k), cand, bb[0]==ex)
