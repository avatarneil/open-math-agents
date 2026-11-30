"""Checks for HelfgottFewTripleEntropy.html.
1. Exhaustive: uniform random refinement (odd block -> one singleton + pairs,
   even block -> uniform perfect matching) maps the uniform image law of G to the
   uniform partial matching with k singletons (k = #odd components).
2. Exhaustive small check of Theorem 1: for every pair of supports A,B we test
   (random sampling of supports) alpha*beta <= max_{SL,SR} alpha_SL*beta_SR.
3. Random two-domain unions: common deletion must contain every path label;
   report the fraction of labels on the j paths."""
import itertools, random, math
from collections import Counter

def set_partitions_shape(labels, sizes):
    if not sizes: yield []; return
    s = sizes[0]; first = labels[0]
    for rest in itertools.combinations(labels[1:], s-1):
        blk = (first,)+rest
        rem = [x for x in labels if x not in blk]
        for p in set_partitions_shape(rem, sizes[1:]):
            yield [frozenset(blk)]+p
def orbit(N, sizes):
    # all partitions of range(N) with multiset of block sizes `sizes`
    out=set()
    for perm in itertools.permutations(range(N)):
        i=0; blocks=[]
        for s in sizes: blocks.append(frozenset(perm[i:i+s])); i+=s
        out.add(frozenset(blocks))
    return sorted(out, key=lambda p: sorted(map(sorted,p)))
def pm(labels):
    labels=list(labels)
    if not labels: yield frozenset(); return
    a=labels[0]
    for b in labels[1:]:
        rem=[x for x in labels if x not in (a,b)]
        for m in pm(rem): yield m|{frozenset((a,b))}
def refinements(P):
    """all (refined partial matching) with equal-probability weights"""
    choices=[]
    for B in P:
        opts=[]
        if len(B)%2:
            for s in B:
                rest=[x for x in B if x!=s]
                for m in pm(rest): opts.append((m|{frozenset((s,))}))
        else:
            for m in pm(B): opts.append(m)
        choices.append(opts)
    res=Counter()
    tot=math.prod(len(o) for o in choices)
    for combo in itertools.product(*choices):
        res[frozenset().union(*combo)]+=1/tot
    return res
def check_uniform(N,sizes):
    Om=orbit(N,sizes); law=Counter()
    for P in Om:
        for R,p in refinements(P).items(): law[R]+=p/len(Om)
    vals=list(law.values())
    return len(law), max(vals)-min(vals)
for N,sizes in [(7,(3,2,2)),(8,(3,3,2)),(8,(5,3)),(9,(3,2,2,2)),(9,(5,2,2))]:
    n,spread=check_uniform(N,sizes)
    print(f"refinement law N={N} shape={sizes}: {n} partial matchings, max-min prob = {spread:.2e}")

def components(N, blocks_list):
    par=list(range(N))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for blocks in blocks_list:
        for B in blocks:
            B=list(B)
            for y in B[1:]: par[f(y)]=f(B[0])
    return Counter(f(x) for x in range(N))
def giant_free(N,P,Q,c):
    return max(components(N,[P,Q]).values())<=c*N
# Theorem 1 random test on N=8, shape (3,3,2), threshold c chosen small
random.seed(1)
N,sizes=8,(3,3,2); Om=orbit(N,sizes); c=0.5
refl={P:refinements(P) for P in Om}
PMk={}
for P in Om:
    for R in refl[P]:
        S=frozenset(x for b in R if len(b)==1 for x in b); PMk.setdefault(S,set()).add(R)
viol=0; tests=0; tight=0
for trial in range(3000):
    # greedy random giant-free pair of supports
    A=[random.choice(Om)]; B=[]
    order=Om[:]; random.shuffle(order)
    for Q in order:
        if all(giant_free(N,P,Q,c) for P in A): B.append(Q)
        if len(B)>=random.randint(1,6): break
    if not B: continue
    for P in order:
        if P not in A and all(giant_free(N,P,Q,c) for Q in B) and random.random()<0.5: A.append(P)
    al=len(A)/len(Om); be=len(B)/len(Om)
    RA=set().union(*[set(refl[P]) for P in A]); RB=set().union(*[set(refl[Q]) for Q in B])
    best=0
    for SL,ML in PMk.items():
        a=len(RA&ML)/len(ML)
        for SR,MR in PMk.items():
            b=len(RB&MR)/len(MR); best=max(best,a*b)
    # cross giant-freeness of refined families
    assert all(giant_free(N,list(r),list(s),c) for r in RA for s in RB)
    tests+=1
    if al*be>best+1e-12: viol+=1
    if abs(al*be-best)<1e-12: tight+=1
print(f"Theorem 1 check: {tests} random giant-free support pairs (N=8, shape 3+3+2, c=0.5): violations={viol}, equality cases={tight}")

def two_domain_union(n0,j,rng):
    V0=list(range(n0)); X=list(range(n0,n0+j)); Y=list(range(n0+j,n0+2*j))
    def rpm(L):
        L=L[:]; rng.shuffle(L); return {L[i]:L[i+1] for i in range(0,len(L),2)} | {L[i+1]:L[i] for i in range(0,len(L),2)}
    left=rpm(V0+Y); right=rpm(V0+X)
    seen=set(); onpath=0
    for x in X+Y:
        if x in seen: continue
        cur=x; side='R' if x in X else 'L'; L=0
        while True:
            seen.add(cur); L+=1
            m=(right if side=='R' else left)
            if cur not in m: break
            cur=m[cur]; side='L' if side=='R' else 'R'
        onpath+=L
    return onpath/(n0+2*j)
rng=random.Random(7)
for j in [1,2,4,16,64]:
    fr=[two_domain_union(4000+(j%2),j,rng) for _ in range(200)]
    fr.sort()
    print(f"two-domain uniform pair, j={j:3d}: path-label fraction mean {sum(fr)/len(fr):.3f}, 10th pct {fr[20]:.3f}, P(>0.1) {sum(f>0.1 for f in fr)/len(fr):.2f}")
