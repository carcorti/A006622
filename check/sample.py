"""Read-only differential check. Python 3.12. Inputs are catalog text and final native state."""
import sys,struct,hashlib,random
from pathlib import Path
from functools import lru_cache,cache
from itertools import combinations
def check(ok):
    if not ok: raise ValueError('inconsistent evidence')
sha=lambda x:hashlib.sha256(x).digest()
raw=Path(sys.argv[2]).read_bytes()
check(sha(raw).hex()=='8faf1231aa47637037741357236b5450e0ee2c9a946eab22b3e83c7bee2a2200')
check(sha(raw[:-32])==raw[-32:] and struct.unpack_from('<6i',raw,64)==(0,151,1,0,2,0))
check(struct.unpack_from('<Q',raw,152)==(46,))
state=list(struct.iter_unpack('<16H3QI4x',raw[160:-32]))
lines=Path(sys.argv[1]).read_text().splitlines()
check(len(lines)==len(state)==43247)
groups={}
for i,(l,c) in enumerate(zip(lines,state)):
    j,root,w,t,*r=map(int,l.split(':')[0].split())
    check(j==i and w==(152 if i<14511 else 151) and t in (6,7))
    s,k,n,done=c[16:]
    check(done==1 and not any(c[:16]) and k<=s<=n)
    if k and 10*n>11*s:
        for lo,hi in [(10000,20000),(30000,120000),(200000,500000)]:
            if lo<=n<=hi:groups.setdefault((w,t,lo),[]).append(i)
for part,expected in [(state[:14511],(247129926,870753,272846732)),
                      (state[14511:],(1070897500,34771856,5479856983))]:
    sums=tuple(sum(c[i] for c in part) for i in (16,17,18))
    check(sums==expected)
    print('state',len(part),sums)
rng=random.Random(6622)
jobs=[j for key in sorted(groups) for j in rng.sample(groups[key],2 if key[2]==30000 else 1)]
check(len(jobs)==16)
if '--extra' in sys.argv:jobs=[34312,42249]
print('catalog SHA256',sha(Path(sys.argv[1]).read_bytes()).hex(),'sample',jobs,flush=True)
# Integer bit vectors indexed by the numerical value of each possible row.
N=1<<17
ALL=(1<<N)-1
C=[ALL//((1<<(1<<j))+1)<<(1<<j) for j in range(17)]
dom=[0]*18
for x in range(N):dom[x.bit_count()] |= 1<<x
@lru_cache(12000)
def over(p,h):
    if h<0:return ALL
    if p.bit_count()<=h:return 0
    j=p.bit_length()-1
    q=p^(1<<j)
    return over(q,h)|(C[j]&over(q,h-1))
@cache
def tied(mask):
    a=ALL
    for j in range(16):
        if mask>>j&1:a &= C[j]|~C[j+1]
    return a
def compatible(x,old,cap):
    a=~over(x,cap)
    for y in old:a &= ~over(x&y,3)
    return a
def maximal(r,t):
    # Compare precomputed subset scores under a relabelling of subset indices.
    scores=[131071]
    for x in r:scores += [x&y for y in scores]
    f=list(map(int.bit_count,scores))
    def better(ids,unused):
        b=len(ids)
        if b==128:return False
        for i in unused:
            z=1<<i
            if f[z]!=f[b] or (b==2 and f[z+ids[1]]!=t):continue
            for j,u in enumerate(ids):
                if f[z+u]!=f[b+j]:
                    if f[z+u]>f[b+j]:return True
                    break
            else:
                if better(ids+[z+u for u in ids],unused-{i}):return True
        return False
    return not better([0],set(range(7)))
def replay(line):
    head,*parts=line.split(':')
    j,root,w,t,*r=map(int,head.split())
    profiles=[list(map(int,p.split())) for p in parts]
    h=profiles[0]
    depth=[0]*17
    kept=0
    def tail(R,available,p):
        d=len(R)
        if d==16:raise ValueError(('witness',R))
        choices=available&dom[p[d]]
        if d>7 and p[d]==p[d-1]:choices &= (1<<R[-1])-1
        while choices:
            x=choices.bit_length()-1
            choices ^= 1<<x
            depth[d+1]+=1
            tail(R+[x],available&compatible(x,R,7),p)
    def visit(R,A,e):
        nonlocal kept
        d=len(R)
        if d==7:
            if maximal(R,t):
                kept+=1
                base=ALL
                for i,x in enumerate(R):base &= compatible(x,R[:i],7)
                for p in profiles:tail(R,base,p)
            return
        choices=A&dom[h[d]]&tied(e)
        while choices:
            x=choices.bit_length()-1
            choices ^= 1<<x
            depth[d+1]+=1
            visit(R+[x],A&compatible(x,R,t) if d<6 else 0,e&~(x^(x>>1)))
    A,e=ALL,65535
    for i,x in enumerate(r):
        A &= compatible(x,r[:i],t)
        e &= ~(x^(x>>1))
    visit(r,A,e)
    counts=(depth[7],kept,sum(depth))
    check(counts==state[j][16:19])
    print('PASS',j,w,t,len(parts),min(p[-1] for p in profiles),counts,depth[5:],flush=True)
for j in jobs:replay(lines[j])
print('total',tuple(sum(state[j][i] for j in jobs) for i in (16,17,18)))
