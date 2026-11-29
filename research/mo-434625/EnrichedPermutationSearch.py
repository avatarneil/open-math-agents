"""Exhaustive enriched permutation graph comparison for MathOverflow 434625.

Run with Python 3 and a maximum size argument (e.g. 10). Edge colors are 1
for a visible ascent, 2 for a visible descent, and 0 for an erased edge.
Refine vertex colors and individualize any unresolved cell to obtain a
canonical, fully labeled adjacency string. Compare every new representative
with the first permutation for its string. A reported zero means each
coincidence was connected by a chain of the explicitly implemented moves.
The only local moves tested are reflections on one side of a whole-permutation
direct or skew cut, parallel to its own diagonal. Positions are zero-based.
"""
import itertools,sys,time
from collections import Counter

def graph(p,full=False):
 n=len(p); a=[[3 if i==j else -1 for j in range(n)] for i in range(n)]
 for i in range(n):
  for j in range(i+1,n):
   lo,hi=sorted((p[i],p[j]))
   between=not full and any(lo<t<hi for t in p[i+1:j])
   a[i][j]=a[j][i]=0 if between else 1+int(p[i]>p[j])
 return a

def canon(a):
 n=len(a)
 def go(c):
  while True:
   sig=[(c[i],tuple(sorted(zip(a[i],c)))) for i in range(n)]
   ranks={s:j for j,s in enumerate(sorted(set(sig)))}
   cc=tuple(ranks[s] for s in sig)
   if len(set(cc))==len(set(c)):break
   c=cc
  cc0=Counter(cc); rep=[(sz,u) for u,sz in cc0.items() if sz>1]
  if not rep:
   order=tuple(sorted(range(n),key=lambda j:cc[j]))
   return bytes(a[i][j] for t,i in enumerate(order) for j in order[t+1:]),order
  _,u=min(rep);new=max(cc)+1
  return min(go(tuple(new if j==i else cc[j] for j in range(n))) for i in range(n) if cc[i]==u)
 return go((0,)*n)

def orbit(p):
 n=len(p);rev=lambda z:tuple(n-1-i for i in z[::-1])
 inv=tuple(p.index(i) for i in range(n))
 return [p,rev(p),inv,rev(inv)]

def inside(p,lo,hi,anti):
 a=p[lo:hi];v=min(a);s=len(a);inv=[a.index(v+i) for i in range(s)]
 return p[:lo]+tuple(v+(s-1-inv[s-1-j] if anti else inv[j]) for j in range(s))+p[hi:]
def moves(p):
 yield from orbit(p)
 n=len(p)
 for r in range(1,n):
  a=p[:r]
  direct=max(a)==r-1;skew=min(a)==n-r
  if direct or skew:
   yield inside(p,0,r,skew)
   yield inside(p,r,n,skew)
def trivial(p,q):
 work=[p];seen={p}
 while work:
  a=work.pop()
  for b in moves(a):
   if b==q:return True
   if b not in seen:seen.add(b);work.append(b)
 return False
def check(n):
 seen={};amb=0;unexplained=0;started=time.monotonic()
 for p in itertools.permutations(range(n)):
  if p!=min(orbit(p)):continue
  key,order=canon(graph(p))
  if key not in seen:
   seen[key]=p,order;continue
  q,o=seen[key];amb+=1
  if not trivial(p,q):
   unexplained+=1
   if unexplained<=4: print('unexplained pair',n,q,p,'canonical orders',o,order,flush=True)
 print(n,'labeled permutations',__import__('math').factorial(n),'graphs',len(seen),'collisions after global symmetries',amb,'remaining',unexplained,'seconds',round(time.monotonic()-started,1),flush=True)
for n in range(3,int(sys.argv[1])+1):check(n)
