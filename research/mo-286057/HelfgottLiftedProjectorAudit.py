#!/usr/bin/env python3
"""Independent audit of Helfgott206GiantCross (lifted residual-projector kernels).

  python3 HelfgottLiftedProjectorAudit.py          (~1 min)
Checks, none of which use Jack/zonal code for the reference side:
 1. Brute force on all perfect matchings of 2m labels, m = 3,4,5: isotypic projectors from a
    random element of the Bose-Mesner algebra, labelled by S_2m characters (own Murnaghan-
    Nakayama); K_{s,nu} built literally from residual projectors; its eigenvalue on every lambda
    equals D_(m-s) c_{lam,nu}/s! from the audited code; K is PSD; E_{p x p} K <= dim(2nu) sum_Q Pr(Q)^2
    for random and near-extreme laws; Hamiltonian eigenvalue = prod(2j-i) with sign.
 2. Fast (a,b,1^k) recursion == generic Pieri on every pair, m <= 16.
 3. Exact sum rules: sum_lam dim(2lam) c = s! binom(m,s) dim(2nu) D_m/D_(m-s) (m<=8),
    sum_nu c_{lam,nu} = m!/(m-s)! for all lam (m<=9) and for binding shapes at m = 103, 105.
"""
import itertools, sys, numpy as np, math
from fractions import Fraction as F
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import Helfgott206GiantCross as G   # only used for the COMPARISON target values

def matchings(labels):
    if not labels: yield (); return
    a=labels[0]
    for i in range(1,len(labels)):
        rest=labels[1:i]+labels[i+1:]
        for r in matchings(rest): yield ((a,labels[i]),)+r

def partitions(n,mx=None):
    mx=n if mx is None else mx
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in partitions(n-k,k): yield (k,)+r

# Murnaghan-Nakayama character, independent implementation via beta sets
def mn_char(lam, mu):
    lam=tuple(lam); 
    if not mu: return 1 if sum(lam)==0 else 0
    r=mu[0]; rest=mu[1:]
    L=len(lam); beta=[lam[i]+L-1-i for i in range(L)]
    tot=0; bs=set(beta)
    for b in beta:
        if b-r>=0 and (b-r) not in bs:
            sign=(-1)**sum(1 for c in beta if b-r<c<b)
            nb=sorted([c for c in beta if c!=b]+[b-r],reverse=True)
            new=[nb[i]-(L-1-i) for i in range(L)]
            tot+=sign*mn_char(tuple(v for v in new if v>0),rest)
    return tot

def scheme(m):
    labels=list(range(2*m)); Ms=list(matchings(labels)); idx={frozenset(x):i for i,x in enumerate(Ms)}
    n=len(Ms); 
    def ctype(x,y):
        adj={}
        for a,b in x: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
        for a,b in y: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
        seen=set(); parts=[]
        for v in adj:
            if v in seen: continue
            st=[v]; c=0
            while st:
                u=st.pop()
                if u in seen: continue
                seen.add(u); c+=1; st+=adj[u]
            parts.append(c//2)
        return tuple(sorted(parts,reverse=True))
    T={}
    for i,x in enumerate(Ms):
        for j,y in enumerate(Ms):
            T[i,j]=ctype(x,y)
    types=sorted(set(T.values()))
    A={t:np.zeros((n,n)) for t in types}
    for (i,j),t in T.items(): A[t][i,j]=1
    rng=np.random.default_rng(1)
    Mx=sum(rng.normal()*A[t] for t in types); Mx=(Mx+Mx.T)/2
    w,V=np.linalg.eigh(Mx)
    # cluster
    groups=[]; i=0
    while i<n:
        j=i
        while j+1<n and abs(w[j+1]-w[i])<1e-6: j+=1
        groups.append(V[:,i:j+1]); i=j+1
    # identify by S_{2m} character on a few classes: use permutation g of each cycle type
    def perm_matrix(g):
        P=np.zeros((n,n))
        for i,x in enumerate(Ms):
            y=frozenset(tuple(sorted((g[a],g[b]))) for a,b in x)
            P[idx[frozenset(tuple(sorted(e)) for e in y)],i]=1
        return P
    # normalize stored matchings as sorted tuples
    classes=list(partitions(2*m))
    def g_of(ct):
        g=list(range(2*m)); p=0
        for c in ct:
            cyc=list(range(p,p+c))
            for k in range(c): g[cyc[k]]=cyc[(k+1)%c]
            p+=c
        return g
    PM={ct:perm_matrix(g_of(ct)) for ct in classes}
    proj={}
    for Vg in groups:
        Pi=Vg@Vg.T
        chi={ct:round(np.trace(Pi@PM[ct])) for ct in classes}
        hits=[lam for lam in partitions(m) if all(mn_char(tuple(2*v for v in lam),ct)==chi[ct] for ct in classes)]
        assert len(hits)==1,(hits)
        proj[hits[0]]=Pi
    assert len(proj)==len(list(partitions(m)))
    return Ms,idx,proj,T

D=lambda k: math.prod(range(1,2*k,2))
out=[]
def brute(ms):
  for m in ms:
      Ms,idx,proj,T=scheme(m); n=len(Ms)
      res={mm:scheme(mm) for mm in range(1,m)}
      res[0]=([()],{frozenset():0},{():np.ones((1,1))},None)
      # Hamiltonian eigenvalue check
      H=np.array([[1.0 if T[i,j]==(m,) else 0 for j in range(n)] for i in range(n)])
      for lam,Pi in proj.items():
          e=np.trace(Pi@H)/np.trace(Pi)
          pred=math.prod(2*j-i for i,row in enumerate(lam) for j in range(row) if i or j)
          assert abs(e-pred)<1e-6,(lam,e,pred)
      ncase=0; maxerr=0
      for s in range(0,m+1):
          mm=m-s; RMs,Ridx,Rproj,_=res[mm] if mm<m else (Ms,idx,proj,T)
          for nu,RPi in Rproj.items():
              Pnu=D(mm)*RPi          # raw eigenvalue D_{m-s} on nu
              K=np.zeros((n,n))
              blocks={}
              for i,x in enumerate(Ms):
                  for Q in itertools.combinations(sorted(x),s):
                      lab=sorted(set(range(2*m))-{a for e in Q for a in e})
                      rl={a:k for k,a in enumerate(lab)}
                      xr=frozenset(tuple(sorted((rl[a],rl[b]))) for a,b in x if (a,b) not in Q)
                      blocks.setdefault(Q,([],[]));blocks[Q][0].append(i);blocks[Q][1].append(Ridx[xr])
              for Q,(I,R) in blocks.items():
                  K[np.ix_(I,I)]+=Pnu[np.ix_(R,R)]
              assert np.linalg.eigvalsh((K+K.T)/2).min()>-1e-8
              for lam,Pi in proj.items():
                  e=np.trace(Pi@K)/np.trace(Pi)
                  assert np.abs(K@Pi-e*Pi).max()<1e-7
                  pred=float(D(mm)*G.generic_coef(lam,nu)/math.factorial(s))
                  maxerr=max(maxerr,abs(e-pred)/max(1,abs(pred)))
                  assert abs(e-pred)<1e-6*max(1,abs(pred)),(m,s,nu,lam,e,pred)
                  ncase+=1
              # energy bound for random/extreme probability laws
              rng=np.random.default_rng(s)
              for trial in range(20):
                  p=rng.dirichlet(np.ones(n)*(0.05 if trial%2 else 1.0))
                  E=p@K@p
                  prQ={}
                  for i,x in enumerate(Ms):
                      for Q in itertools.combinations(sorted(x),s): prQ[Q]=prQ.get(Q,0)+p[i]
                  bnd=sum(v*v for v in prQ.values())*np.trace(RPi)
                  assert E<=bnd*(1+1e-9)+1e-12,(E,bnd)
      print(f'm={m}: {ncase} (s,nu,lam) brute-force kernel eigenvalues = D_(m-s) c/s! (max rel err {maxerr:.1e}); PSD; energy<=dim*sum Pr(Q)^2 on 20 laws per kernel; Hamiltonian eigenvalues match prod(2j-i)')

import time
from math import factorial
def sums():
    t=time.time()
    # (1) fast (x,y,1^z) recursion == generic Pieri on every pair, m<=11
    n=0
    for m in range(2,12):
        states=[(a,b,m-a-b) for a in range(1,m+1) for b in range(0,min(a,m-a)+1) if not(b==0 and m-a>0)]
        for lam in states:
            W=G.chain_weights(lam,lambda st:True,exact=True)
            for nu in W:
                assert G.exact_coef(lam,nu)==G.generic_coef(G.shape(*lam),G.shape(*nu)),(lam,nu); n+=1
    print('fast==generic on',n,'pairs, m<=11',f'{time.time()-t:.0f}s')
    # (2) column sum rule at small m over ALL lambda |- m (generic): sum_lam dim(2lam) c = m!/(m-s)! dim(2nu) D_m/D_{m-s}
    for m in range(2,9):
        for s in range(0,m+1):
            for nu in G.partitions(m-s):
                tot=sum(G.hook_dim(tuple(2*v for v in lam))*G.generic_coef(lam,nu) for lam in G.partitions(m))
                assert tot==F(factorial(m),factorial(m-s))*G.hook_dim(tuple(2*v for v in nu))*G.D(m)/G.D(m-s),(m,s,nu)
    print('trace (column) sum rule exact for all m<=8',f'{time.time()-t:.0f}s')
    # (3) row sum rule sum_nu c_{lam,nu} = m!/(m-s)!, generic, all lam, m<=9
    for m in range(2,10):
        for lam in G.partitions(m):
            for s in range(m+1):
                assert sum(G.generic_coef(lam,nu) for nu in G.partitions(m-s))==F(factorial(m),factorial(m-s))
    print('row sum rule exact, all lam, m<=9',f'{time.time()-t:.0f}s')
    
    t=time.time(); n=0
    for m in range(12,17):
        states=[(a,b,m-a-b) for a in range(1,m+1) for b in range(0,min(a,m-a)+1) if not(b==0 and m-a>0)]
        for lam in states:
            W=G.chain_weights(lam,lambda st:True,exact=True)
            for nu in W:
                assert G.exact_coef(lam,nu)==G.generic_coef(G.shape(*lam),G.shape(*nu)),(lam,nu); n+=1
    print('fast==generic on',n,'more pairs, 12<=m<=16',f'{time.time()-t:.0f}s',flush=True)
    def rowsum(lam,m):
        W=G.chain_weights(lam,lambda st:True,exact=True)
        L=G.shape(*lam); cl,nl=G.c_and_norm(L); by={}
        for nu,w in W.items():
            N=G.shape(*nu); cn,nn=G.c_and_norm(N); s=m-sum(N)
            c=F(cl,cn)*w*nl/nn/2**s
            assert c>=0
            by[s]=by.get(s,0)+c
        for s,v in by.items(): assert v==F(factorial(m),factorial(m-s)),(lam,s,float(v/F(factorial(m),factorial(m-s))))
        return len(W)
    for m,lams in [(103,[(39,1,63),(1,1,101),(52,51,0),(40,1,62),(53,1,49),(60,20,23),(30,30,43),(45,10,48)]),(105,[(40,1,64),(53,52,0),(1,1,103)])]:
        for lam in lams:
            k=rowsum(lam,m); print(m,lam,'row sum rule exact over',k,'subshapes, all s',f'{time.time()-t:.0f}s',flush=True)
    

if __name__=="__main__":
    import warnings; warnings.filterwarnings("ignore")
    brute([3,4,5]); sums()
