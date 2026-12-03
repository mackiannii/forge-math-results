from itertools import combinations
from fractions import Fraction
from collections import Counter

def verify(q):
 n=q*q; d=q+1; field=range(q)
 def add(a,b):return a^b if q==4 else (a+b)%q
 def mul(a,b):
  if q!=4:return a*b%q
  acc=0
  while b:
   if b&1:acc^=a
   b//=2;a*=2
   if a>=4:a^=7
  return acc
 def mask(p):return sum(1<<j for j in p)
 dirs={}
 for m in field:
  for t in field:
   dirs[mask(q*x+add(mul(m,x),t) for x in field)]=1<<m
 for c in field:dirs[mask(q*c+y for y in field)]=1<<q
 assert len(dirs)==q*(q+1)
 for kind in ['arc','no_full_line']:
  size=1<<n; forbidden=bytearray(size); needs=bytearray(size)
  for e,tag in dirs.items():needs[e]=tag
  for x in combinations(range(n),d):
   S=mask(x)
   if all((e&S).bit_count() < (3 if kind=='arc' else q) for e in dirs):forbidden[S]=1
  nold=sum(forbidden)
  # Boolean zeta transforms tabulate all pure-list hits and required direction unions for omitted sets.
  for j in range(n):
   bit=1<<j
   for S in range(size):
    if bit&S:forbidden[S]|=forbidden[S^bit]; needs[S]|=needs[S^bit]
  old=Counter();new=Counter();tracked=Counter(); newsets=0
  for Z in range(size):
   if forbidden[Z]: continue
   S=needs[Z]; E=(size-1)^Z
   ext=[];bits=E
   while bits:
    v=bits&-bits; bits^=v
    if not forbidden[Z|v]:ext.append(needs[Z|v])
   if not any(t==S for t in ext):
    k=n-Z.bit_count()+S.bit_count();old[k]+=1;tracked[(Z.bit_count(),S.bit_count())]+=1
   for sel in ([S] if S else [1<<j for j in range(d)]):
    if not any(t&~sel==0 for t in ext):
     k=n-Z.bit_count()+sel.bit_count();new[k]+=1;newsets+=int(not S)
  W=sum(Fraction(c,d**k) for k,c in old.items());V=sum(Fraction(c,d**k) for k,c in new.items());print(q,kind,'pure',nold,'old',old,'new',new,'new_only',newsets,'ratio',V/W,'tracked',tracked,flush=True)
for q in (3,4):verify(q)
