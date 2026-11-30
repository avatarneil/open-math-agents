"""Checks for HelfgottMismatchedTwoPathKernel.html  (MO 286057(b), |S\T| = 2).
Sections (run all: python3 HelfgottMismatchedTwoPathKernel.py ; add 'quick' to skip the M=7 check):
 1. exact reduction: real union = (a''∪b'') minus the two marked edges, plus pendants (|V0|=4,6)
 2. exact uniform marked-configuration weights (M=2,3,4)
 3. span: every Stab(a,e_a)-averaged inclusion statistic with <=t blue edges (designated e_b
    allowed) lies in the span of the marked basis, with equal rank (M=5, t=2,3)
 4. far-move: moving e_b from a far position on e_a's cycle to arc t+1 preserves every
    inclusion statistic with <=t edges (exact rationals, M=6 t=1, M=7 t=1,2)
 5. LP: max strength of NONNEGATIVE exact giant-supported marked designs; aggregated
    rigorous cap; explicit-design strength; SIGNED designs at full one-domain strength g
    with minimal max pointwise density.
"""
import sys
QUICK = 'quick' in sys.argv
print('== 1,2: reduction and marked weights')
# brute-force check of (1) the marked reduction and (2) uniform marked-config weights
import itertools, math
from fractions import Fraction as F
from collections import Counter
def pms(L):
    L=list(L)
    if not L: yield []; return
    a=L[0]
    for i in range(1,len(L)):
        rest=L[1:i]+L[i+1:]
        for m in pms(rest): yield [(a,L[i])]+m
def comps(n, edges):
    par=list(range(n))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for u,v in edges: par[f(u)]=f(v)
    return sorted(Counter(f(x) for x in range(n)).values(),reverse=True)
# (1) reduction: V0={0..m-1}, y1=m,y2=m+1,x1=m+2,x2=m+3
for m in (4,6):
    y1,y2,x1,x2=m,m+1,m+2,m+3; n=m+4; bad=0; tot=0
    A=list(pms(list(range(m))+[y1,y2])); B=list(pms(list(range(m))+[x1,x2]))
    def red(a,ys):
        d={}
        for u,v in a: d[u]=v; d[v]=u
        if d[ys[0]]==ys[1]: return None
        u1,u2=d[ys[0]],d[ys[1]]
        rest=[e for e in a if ys[0] not in e and ys[1] not in e]
        return rest+[(u1,u2)], (u1,u2)
    for a in A:
        ra=red(a,(y1,y2))
        if ra is None: continue
        for b in B:
            rb=red(b,(x1,x2))
            if rb is None: continue
            tot+=1
            real=comps(n,a+b)
            # marked model: a''∪b'' minus marked edges, pendant +1 at each marked endpoint
            aa,ea=ra; bb,eb=rb
            E=[e for e in aa if e!=ea]+[e for e in bb if e!=eb]
            # attach pendants: new vertices
            E2=E+[(ea[0],m),(ea[1],m+1),(eb[0],m+2),(eb[1],m+3)]
            if comps(n,E2)!=real: bad+=1
    print("reduction m=%d: %d pairs, mismatches %d"%(m,tot,bad))
# (2) marked weights
def h(n): return F(math.comb(2*n,n),4**n)
for M in (2,3,4):
    a=[(2*i,2*i+1) for i in range(M)]; ea=(0,1)
    cnt=Counter(); total=0
    for b in pms(range(2*M)):
        bd={}
        for u,v in b: bd[u]=v; bd[v]=u
        ad={}
        for u,v in a: ad[u]=v; ad[v]=u
        # cycle of e_a from u'=1: list blue edges in order
        def cyc_from(start):
            seq=[]; x=start
            while True:
                y=bd[x]; seq.append(frozenset((x,y))); x=ad[y]
                if x==start: return seq
        ca=cyc_from(1)
        for eb in b:
            total+=1; e=frozenset(eb)
            if e in ca:
                cnt[('J',len(ca),ca.index(e)+1)]+=1
            else:
                cb=cyc_from(eb[0]); cnt[('S',len(ca),len(cb))]+=1
    ok=True
    for k,v in cnt.items():
        if k[0]=='J': pred=h(M-k[1])/(2*M*M*h(M))
        else: pred=h(M-k[1]-k[2])/(4*M*M*h(M))
        # separate: count both orders? e_b cycle length k[2]
        if F(v,total)!=pred: ok=False; print(M,k,F(v,total),pred)
    print("marked weights M=%d exact: %s (classes %d)"%(M,ok,len(cnt)))
print('== 3: span of inclusion statistics')
def _span2():
    # check: every Stab(a,e_a)-averaged marked inclusion statistic with <=t blue edges
    # lies in span of basis {binom(c,a) * X}, deg<=t, as functions on marked profiles.
    import itertools, math, numpy as np
    from collections import defaultdict
    def pms(L):
        L=list(L)
        if not L: yield []; return
        a=L[0]
        for i in range(1,len(L)):
            for m in pms(L[1:i]+L[i+1:]): yield [(a,L[i])]+m
    M=5; t=2; n=2*M
    ad={}; 
    for i in range(M): ad[2*i]=2*i+1; ad[2*i+1]=2*i
    def profile(b,eb):
        bd={}
        for u,v in b: bd[u]=v; bd[v]=u
        seen=set(); cyc=[]
        def cyc_from(s):
            seq=[]; x=s
            while True:
                y=bd[x]; seq.append(frozenset((x,y))); seen.update((x,y)); x=ad[y]
                if x==s: return seq
        ca=cyc_from(1); e=frozenset(eb)
        if e in ca: p=ca.index(e)+1; mk=('J',len(ca),min(p,len(ca)+1-p))
        else:
            cb=cyc_from(eb[0]); mk=('S',len(ca),len(cb))
        unm=[]
        for x in range(n):
            if x not in seen: unm.append(len(cyc_from(x)))
        c=tuple(sum(1 for L in unm if L==j) for j in range(1,M+1))
        return (c,mk)
    outs=[]
    for b in pms(range(n)):
        for eb in b: outs.append((b,eb,profile(b,eb)))
    classes=sorted(set(o[2] for o in outs)); ci={c:i for i,c in enumerate(classes)}
    cnt=np.zeros(len(classes))
    for o in outs: cnt[ci[o[2]]]+=1
    print("outcomes",len(outs),"marked profile classes",len(classes))
    # basis
    def parts(maxw,maxp):
        res=[()]
        def rec(cur,w,mx):
            for j in range(min(mx,maxw-w),0,-1):
                res.append(tuple(sorted(cur+[j]))); rec(cur+[j],w+j,j)
        rec([],0,maxp); return list(set(res))
    def Xvals(cl):
        c,mk=cl; d={}
        d[('1',)]=(1,0)
        if mk[0]=='J':
            L=mk[1]; la=lb=L; p=mk[2]; pp=L+1-p
        else: la,lb=mk[1],mk[2]
        for l in range(1,t+1):
            d[('A',l)]=(1 if la==l else 0,l); d[('B',l)]=(1 if lb==l else 0,l)
            for l2 in range(1,t+1-l): d[('AB',l,l2)]=(1 if (la==l and lb==l2) else 0,l+l2)
            if mk[0]=='J':
                for q in range(1,l+1): d[('J',l,min(q,l+1-q))]=d.get(('J',l,min(q,l+1-q)),(0,l)) if not (L==l and min(p,pp)==min(q,l+1-q)) else (1,l)
            else:
                for q in range(1,l+1): d.setdefault(('J',l,min(q,l+1-q)),(0,l))
        for dd in range(1,t+1):
            v=0
            if mk[0]=='J': v=int((p-dd)%L==0)+int((pp-dd)%L==0)
            d[('S',dd)]=(v,dd)
        return d
    cols={}
    for cl in classes:
        c,mk=cl
        for X,(v,deg) in Xvals(cl).items():
            for a in parts(t-deg,t):
                key=(X,a)
                val=v*math.prod(math.comb(c[j-1],a.count(j)) for j in set(a))
                cols.setdefault(key,np.zeros(len(classes)))[ci[cl]]=val
    Bmat=np.array(list(cols.values())).T
    print("basis cols",Bmat.shape, "rank",np.linalg.matrix_rank(Bmat))
    # statistics: E partial matchings (<=t edges) with designated f in E or none; class-average indicator
    allpairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    import random; random.seed(0)
    Es=[]
    for k in range(1,t+1):
        for E in itertools.combinations(allpairs,k):
            if len(set(itertools.chain(*E)))==2*k: Es.append(E)
    random.shuffle(Es); Es=Es[:(10**9 if t==2 else 150)]
    worst=0; tested=0; VV=[]
    for E in Es:
        for f in [None]+list(E):
            vec=np.zeros(len(classes))
            for b,eb,cl in outs:
                bs=set(map(frozenset,b))
                if all(frozenset(e) in bs for e in E) and (f is None or frozenset(f)==frozenset(eb)):
                    vec[ci[cl]]+=1
            vec/=cnt; VV.append(vec.copy())
            x,res,rk,sv=np.linalg.lstsq(Bmat,vec,rcond=None)
            r=np.abs(Bmat@x-vec).max(); worst=max(worst,r); tested+=1
    print("t=",t,"tested",tested,"max residual",worst); V=np.array(VV).T; print("  rank incl stats",np.linalg.matrix_rank(V,tol=1e-9),"rank basis",np.linalg.matrix_rank(Bmat))
_span2()
def _span3():
    # check: every Stab(a,e_a)-averaged marked inclusion statistic with <=t blue edges
    # lies in span of basis {binom(c,a) * X}, deg<=t, as functions on marked profiles.
    import itertools, math, numpy as np
    from collections import defaultdict
    def pms(L):
        L=list(L)
        if not L: yield []; return
        a=L[0]
        for i in range(1,len(L)):
            for m in pms(L[1:i]+L[i+1:]): yield [(a,L[i])]+m
    M=5; t=3; n=2*M
    ad={}; 
    for i in range(M): ad[2*i]=2*i+1; ad[2*i+1]=2*i
    def profile(b,eb):
        bd={}
        for u,v in b: bd[u]=v; bd[v]=u
        seen=set(); cyc=[]
        def cyc_from(s):
            seq=[]; x=s
            while True:
                y=bd[x]; seq.append(frozenset((x,y))); seen.update((x,y)); x=ad[y]
                if x==s: return seq
        ca=cyc_from(1); e=frozenset(eb)
        if e in ca: p=ca.index(e)+1; mk=('J',len(ca),min(p,len(ca)+1-p))
        else:
            cb=cyc_from(eb[0]); mk=('S',len(ca),len(cb))
        unm=[]
        for x in range(n):
            if x not in seen: unm.append(len(cyc_from(x)))
        c=tuple(sum(1 for L in unm if L==j) for j in range(1,M+1))
        return (c,mk)
    outs=[]
    for b in pms(range(n)):
        for eb in b: outs.append((b,eb,profile(b,eb)))
    classes=sorted(set(o[2] for o in outs)); ci={c:i for i,c in enumerate(classes)}
    cnt=np.zeros(len(classes))
    for o in outs: cnt[ci[o[2]]]+=1
    print("outcomes",len(outs),"marked profile classes",len(classes))
    # basis
    def parts(maxw,maxp):
        res=[()]
        def rec(cur,w,mx):
            for j in range(min(mx,maxw-w),0,-1):
                res.append(tuple(sorted(cur+[j]))); rec(cur+[j],w+j,j)
        rec([],0,maxp); return list(set(res))
    def Xvals(cl):
        c,mk=cl; d={}
        d[('1',)]=(1,0)
        if mk[0]=='J':
            L=mk[1]; la=lb=L; p=mk[2]; pp=L+1-p
        else: la,lb=mk[1],mk[2]
        for l in range(1,t+1):
            d[('A',l)]=(1 if la==l else 0,l); d[('B',l)]=(1 if lb==l else 0,l)
            for l2 in range(1,t+1-l): d[('AB',l,l2)]=(1 if (la==l and lb==l2) else 0,l+l2)
            if mk[0]=='J':
                for q in range(1,l+1): d[('J',l,min(q,l+1-q))]=d.get(('J',l,min(q,l+1-q)),(0,l)) if not (L==l and min(p,pp)==min(q,l+1-q)) else (1,l)
            else:
                for q in range(1,l+1): d.setdefault(('J',l,min(q,l+1-q)),(0,l))
        for dd in range(1,t+1):
            v=0
            if mk[0]=='J': v=int((p-dd)%L==0)+int((pp-dd)%L==0)
            d[('S',dd)]=(v,dd)
        return d
    cols={}
    for cl in classes:
        c,mk=cl
        for X,(v,deg) in Xvals(cl).items():
            for a in parts(t-deg,t):
                key=(X,a)
                val=v*math.prod(math.comb(c[j-1],a.count(j)) for j in set(a))
                cols.setdefault(key,np.zeros(len(classes)))[ci[cl]]=val
    Bmat=np.array(list(cols.values())).T
    print("basis cols",Bmat.shape, "rank",np.linalg.matrix_rank(Bmat))
    # statistics: E partial matchings (<=t edges) with designated f in E or none; class-average indicator
    allpairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    import random; random.seed(0)
    Es=[]
    for k in range(1,t+1):
        for E in itertools.combinations(allpairs,k):
            if len(set(itertools.chain(*E)))==2*k: Es.append(E)
    random.shuffle(Es); Es=Es[:(10**9 if t==2 else 150)]
    worst=0; tested=0; VV=[]
    for E in Es:
        for f in [None]+list(E):
            vec=np.zeros(len(classes))
            for b,eb,cl in outs:
                bs=set(map(frozenset,b))
                if all(frozenset(e) in bs for e in E) and (f is None or frozenset(f)==frozenset(eb)):
                    vec[ci[cl]]+=1
            vec/=cnt; VV.append(vec.copy())
            x,res,rk,sv=np.linalg.lstsq(Bmat,vec,rcond=None)
            r=np.abs(Bmat@x-vec).max(); worst=max(worst,r); tested+=1
    print("t=",t,"tested",tested,"max residual",worst); V=np.array(VV).T; print("  rank incl stats",np.linalg.matrix_rank(V,tol=1e-9),"rank basis",np.linalg.matrix_rank(Bmat))
_span3()
print('== 4: far-move invariance')
import itertools, time
from collections import defaultdict
from fractions import Fraction as Fr
def pms(L):
    L=list(L)
    if not L: yield []; return
    a=L[0]
    for i in range(1,len(L)):
        for m in pms(L[1:i]+L[i+1:]): yield [(a,L[i])]+m
def run(M,t):
    n=2*M; ad={}
    for i in range(M): ad[2*i]=2*i+1; ad[2*i+1]=2*i
    U=defaultdict(Fr); Q=defaultdict(Fr); moved=0; tot=0
    for b in pms(range(n)):
        bd={}
        for u,v in b: bd[u]=v; bd[v]=u
        seq=[]; x=1
        while True:
            y=bd[x]; seq.append((min(x,y),max(x,y))); x=ad[y]
            if x==1: break
        L=len(seq); bs=[tuple(sorted(e)) for e in b]
        subs=[()] + [(e,) for e in bs] + [c for c in itertools.combinations(bs,2)] if t>=2 else [()] + [(e,) for e in bs]
        for eb in bs:
            tot+=1
            # law of e_b after move: list of (edge, weight)
            outs=[(eb,Fr(1))]
            if eb in seq:
                p=seq.index(eb)+1
                if L>=2*t+3 and min(p,L+1-p)>t+1:
                    outs=[(seq[t],Fr(1,2)),(seq[L-t-1],Fr(1,2))]; moved+=1
            for E in subs:
                U[(E,None)]+=1
                if eb in E: U[(E,eb)]+=1
                for e2,w in outs:
                    Q[(E,None)]+=w
                    if e2 in E: Q[(E,e2)]+=w
    bad=sum(1 for k in set(U)|set(Q) if U[k]!=Q[k])
    print(f"far-move check M={M} t={t}: outcomes {tot}, moved {moved}, stats {len(U)}, mismatches {bad}")
run(6,1)
if not QUICK: run(7,1); run(7,2)
print('== 5: LP / caps')
import math, numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
def hseq(n):
    h=[1.0]
    for k in range(1,n+1): h.append(h[-1]*(2*k-1)/(2*k))
    return h
def parts_upto(maxw,maxp):
    out=[]
    def rec(cur,w,mx):
        out.append(tuple(cur))
        for j in range(min(mx,maxw-w),0,-1): rec(cur+[j],w+j,j)
    rec([],0,maxp); return out
def W(a):
    from collections import Counter
    r=1.0
    for j,k in Counter(a).items(): r*= (1/(2*j))**k/math.factorial(k)
    return r
def binomp(b,a):
    from collections import Counter
    cb=Counter(b); r=1
    for j,k in Counter(a).items(): r*=math.comb(cb[j],k)
    return r
def setup(M,t,cut=0.9,extra=0):
    N=2*M+4+extra; h=hseq(M)
    def giant(piece): return piece>cut*N
    # marked configs for uniform expectations
    Z=2*M*M*h[M]
    # X statistics as functions of marked config m=('J',l,p) or ('S',la,lb)
    Xs=[('1',)]+[('A',l) for l in range(1,t+1)]+[('B',l) for l in range(1,t+1)]
    Xs+=[('AB',l,l2) for l in range(1,t+1) for l2 in range(1,t+1-l)]
    Xs+=[('S',d) for d in range(1,t+1)]
    Xs+=[('J',l,q) for l in range(1,t+1) for q in range(1,(l+1)//2+1)]
    def deg(X):
        return {'1':0,'A':X[1] if len(X)>1 else 0,'B':X[1] if len(X)>1 else 0}.get(X[0], None) if X[0] in('1','A','B') else (X[1]+X[2] if X[0]=='AB' else X[1])
    def Xval(X,mk):
        if mk[0]=='J': _,L,p=mk; la=lb=L; pp=L+1-p
        else: _,la,lb=mk
        k=X[0]
        if k=='1': return 1
        if k=='A': return int(la==X[1])
        if k=='B': return int(lb==X[1])
        if k=='AB': return int(la==X[1] and lb==X[2])
        if k=='S':
            if mk[0]!='J': return 0
            d=X[1]; return int((p-d)%L==0)+int((pp-d)%L==0)
        if k=='J':
            if mk[0]!='J': return 0
            return int(L==X[1] and min(p,pp)==X[2])
    # uniform: rho_X(L) aggregated
    FX={}
    confs=[]
    for L in range(1,M+1):
        for p in range(1,L+1): confs.append((('J',L,p),L,h[M-L]/Z))
    for la in range(1,M+1):
        for lb in range(1,M+1-la): confs.append((('S',la,lb),la+lb,h[M-la-lb]/(2*Z)))
    tot=sum(w for _,_,w in confs); assert abs(tot-1)<1e-9, tot
    # restrict confs: X nonzero only when relevant lengths <= t, except '1'
    for X in Xs:
        rho={}
        for mk,L,w in confs:
            v=Xval(X,mk)
            if v: rho[L]=rho.get(L,0)+w*v
        FX[X]=[sum(r*(h[M-L-k]/h[M-L] if M-L-k>=0 else 0) for L,r in rho.items()) for k in range(t+1)]
    # visible classes (unmarked visible profile b, mark class), with min-waste realisation -> giant?
    mclasses=[]
    for L in range(1,t+1):
        for p in range(1,(L+1)//2+1): mclasses.append(('J',L,p))
    for d1 in range(1,t+1):
        mclasses.append(('Jv',d1,None))
        for d2 in range(d1,t+1):
            if d1+d2-1>t: mclasses.append(('Jv',d1,d2))
    for la in list(range(1,t+1))+[None]:
        for lb in list(range(1,t+1))+[None]:
            if la is None and lb is None: continue
            mclasses.append(('S',la,lb))
    mclasses.append(('INV',))
    def realise(mc,bw):
        # returns (largest piece, representative marked config for X-evaluation) or None
        R=M-bw
        if mc[0]=='J':
            _,L,p=mc; rest=R-L
            if rest<0 or (0<rest<=t): return None
            big=max(2*rest,2*(L+1-p)+1); return big,('J',L,p)
        if mc[0]=='Jv':
            _,d1,d2=mc
            if d2 is None:
                L=R; pp=L+1-d1
                if pp<=t: return None
                return 2*pp+1,('J',L,d1)
            L=d1+d2-1; rest=R-L
            if rest<0 or (0<rest<=t): return None
            return max(2*rest,2*d2+1),('J',L,d1)
        if mc[0]=='S':
            _,la,lb=mc
            if la is not None and lb is not None:
                rest=R-la-lb
                if rest<0 or (0<rest<=t): return None
                return max(2*rest,2*la+2,2*lb+2),('S',la,lb)
            if la is None:
                la2=R-lb
                if la2<=t: return None
                return 2*la2+2,('S',la2,lb)
            lb2=R-la
            if lb2<=t: return None
            return 2*lb2+2,('S',la,lb2)
        if mc[0]=='INV':
            L=R; p=t+1
            if L+1-p<=t: return None
            return 2*(L+1-p)+1,('J',L,p)
    bs=parts_upto(min(M,single_max(M,cut,extra)+2),t)
    cols=[]
    for b in bs:
        bw=sum(b)
        for mc in mclasses:
            r=realise(mc,bw)
            if r is None or not giant(r[0]): continue
            cols.append((b,mc,r[1]))
    # constraints rows: (X, a) with deg(X)+|a|<=t
    rows=[]
    for X in Xs:
        dX=deg(X)
        for a in parts_upto(t-dX,t): rows.append((X,a))
    A=lil_matrix((len(rows),len(cols)))
    rhs=np.zeros(len(rows))
    Xvc=[{X:Xval(X,c[2]) for X in Xs} for c in cols]
    for i,(X,a) in enumerate(rows):
        rhs[i]=W(a)*FX[X][sum(a)]
        for j,c in enumerate(cols):
            v=Xvc[j][X]
            if v:
                bp=binomp(c[0],a)
                if bp: A[i,j]=v*bp
    return A.tocsr(),rhs,cols,rows
def feasible(M,t,**kw):
    A,rhs,cols,rows=setup(M,t,**kw)
    if not cols: return False,None
    res=linprog(np.zeros(len(cols)),A_eq=A,b_eq=rhs,bounds=(0,None),method='highs')
    return res.status==0,(len(cols),len(rows))
def single_max(M,cut=0.9,extra=0):
    N=2*M+4+extra; t=0
    while 2*(M-(t+1))>cut*N and t+1<M/2: t+=1
    return t
def capinfo(M,cut=0.9,extra=0):
    N=2*M+4+extra; O=N-math.floor(cut*N)-1
    h=hseq(M); Z=2*M*M*h[M]
    res={}
    tD=max(t for t in range(0,M//2) if 2*(M-2*t)+1>cut*N)
    tc=None
    for t in range(1,M//2):
        D0=(O-1-2*t)//2
        if D0>t: continue
        cmax=max(1,(O-3)//(2*t))
        # mu_t and E_U[S_d+A_d+B_d]
        confs=[]
        for L in range(1,M+1):
            for p in range(1,L+1): confs.append((('J',L,p),L,h[M-L]/Z))
        for la in range(1,M+1):
            for lb in range(1,M+1-la): confs.append((('S',la,lb),la+lb,h[M-la-lb]/(2*Z)))
        mu=sum(w*(h[M-L-t]/h[M-L] if M-L-t>=0 else 0) for _,L,w in confs)/(2*t)
        def V(mk,d):
            if mk[0]=='J': _,L,p=mk; v=int((p-d)%L==0)+int((L+1-p-d)%L==0); la=lb=L
            else: _,la,lb=mk; v=0
            return v+int(la==d)+int(lb==d)
        sup=sum(w*V(mk,d) for d in range(1,max(D0,0)+1) for mk,L,w in confs)
        if mu>cmax*sup: tc=t; break
    return N,tD,tc
def cap2(M,cut=0.9,extra=0):
    N=2*M+4+extra; O=N-math.floor(cut*N)-1; B=(O-1)/2
    h=hseq(M); Z=2*M*M*h[M]
    confs=[]
    for L in range(1,M+1):
        for p in range(1,L+1): confs.append((('J',L,p),L,h[M-L]/Z))
    for la in range(1,M+1):
        for lb in range(1,M+1-la): confs.append((('S',la,lb),la+lb,h[M-la-lb]/(2*Z)))
    def EC(k): return sum(w*(h[M-L-k]/h[M-L] if M-L-k>=0 else 0) for _,L,w in confs)/(2*k)
    EV={}
    for d in range(1,M//2):
        s=0
        for mk,L,w in confs:
            if mk[0]=='J': _,LL,p=mk; v=int((p-d)%LL==0)+int((LL+1-p-d)%LL==0); la=lb=LL
            else: _,la,lb=mk; v=0
            s+=w*(v+int(la==d)+int(lb==d))
        EV[d]=s
    for t in range(1,M//2):
        K0=math.floor(B-t-1)
        lhs=sum(k*EC(k) for k in range(max(K0+1,1),t+1))
        rhs=sum(max(B-d,0)*EV[d] for d in range(1,t+1))
        if lhs>rhs: return t,B
    return None,B
def realset_prob(M,t,col,cut=0.9,extra=0):
    # uniform prob of realisation set: given marked config r, rest one cycle of length R
    b,mc,r=col; h=hseq(M); Z=2*M*M*h[M]
    bw=sum(b); 
    if r[0]=='J': L=r[1]; w=1/Z
    else: L=r[1]+r[2]; w=1/(2*Z)
    R=M-bw-L
    mult=1.0
    if mc[0] in('J','Jv') and not (mc[0]=='Jv' and mc[2] is None) and mc[0]!='INV': mult=2.0 if (r[0]=='J' and 2*r[2]!=r[1]+1) else 1.0
    if mc[0]=='Jv' and mc[2] is None: mult=2.0
    if mc[0]=='INV': mult=2.0
    return W(b)*(1/(2*R) if R>0 else 1.0)*w*mult
from scipy.sparse import diags
def mind2(M,t,signed):
    A,rhs,cols,rows=setup(M,t)
    P=np.array([realset_prob(M,t,c) for c in cols]); n=len(cols)
    As=(A@diags(P)).tocsr()
    rn=np.maximum(np.abs(As).max(axis=1).toarray().ravel(),1e-300)
    As=diags(1/rn)@As; b=rhs/rn
    c=np.zeros(n+1); c[-1]=1
    Aeq=hstack([As,csr_matrix((As.shape[0],1))]).tocsr()
    one=csr_matrix(-np.ones((n,1)))
    Aub=vstack([hstack([eye(n),one]),hstack([-eye(n),one])]).tocsr() if signed else hstack([eye(n),one]).tocsr()
    bounds=[(None,None) if signed else (0,None)]*n+[(0,None)]
    res=linprog(c,A_ub=Aub,b_ub=np.zeros(Aub.shape[0]),A_eq=Aeq,b_eq=b,bounds=bounds,method='highs')
    if res.status!=0: return None,res.status,None
    y=res.x[:n]; q=y*P
    # check residual in original
    resid=np.abs(A@q-rhs).max()
    return res.x[-1],resid,(q<0).sum()
from scipy.sparse import hstack, vstack, eye, csr_matrix
for M in (100,120):
    g=single_max(M); tstar=None
    for t in range(1,g+1):
        if feasible(M,t)[0]: tstar=t
        else: break
    N,tD,_=capinfo(M); tc,B=cap2(M)
    ds=mind2(M,g,True); dn=mind2(M,tstar,False)
    print(f"M={M} N={N} B={B}: one-domain g={g}; explicit design t_D={tD}; LP nonneg max t*={tstar} (min density {dn[0]:.1f});"
          f" rigorous cap: nonneg impossible from t={tc}; SIGNED at t=g: min max density {ds[0]:.1f}, residual {ds[1]:.1e}, negative classes {ds[2]}",flush=True)
