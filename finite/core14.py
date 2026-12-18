"""Finite exclusion at weight 122, 14 by 15. Run with Python 3.10+."""
from functools import lru_cache
from itertools import combinations as C
from pathlib import Path
from collections import Counter
b=int.bit_count
@lru_cache(None)
def parts(k):return sorted(sum(1<<j for j in c) for c in C(range(15),k))
@lru_cache(None)
def allmask(k):return (1<<len(parts(k)))-1
@lru_cache(None)
def forbidden(k):
    return [sum(1<<i for i,x in enumerate(parts(k)) if (x>>j)&3==1) for j in range(14)]
@lru_cache(None)
def ordered(k,split):
    v=allmask(k)
    for i,f in enumerate(forbidden(k)):
        if not (split>>i)&1:v&=~f
    return v
@lru_cache(None)
def bad(k,p,m):
    if b(p)<=m:return 0
    if m<0:return allmask(k)
    j=p&-p
    return bad(k,p-j,m) | (col(k,j)&bad(k,p-j,m-1))
@lru_cache(None)
def col(k,j):
    return sum(1<<i for i,x in enumerate(parts(k)) if x&j)
def add(L,k,R,x,t):
    L &= ~bad(k,x,t)
    for y in R:
        if not L:break
        L &= ~bad(k,x&y,3)
    return L

# For any permutation of equal-weight rows compare the maximum
# column-sorted tuple with the given one. Split only tied column classes.
def canonical(R):
    def follow(i,rem,groups):
        if i==len(R):return True
        goal=R[i]
        for x in rem:
            if b(x)!=b(goal):continue
            val=0
            for g in groups:
                val=(val<<b(g))+(1<<b(g))-(1<<(b(g)-b(x&g)))
            if val>goal:return False
            if val==goal:
                sub=[h for g in groups for h in (g&x,g&~x) if h]
                if not follow(i+1,rem-{x},sub):return False
        return True
    return follow(0,set(R),[32767])

def mask(k,R,t=7):
    v=allmask(k)
    for i,x in enumerate(R):
        v=add(v,k,R[:i],x,t)
        if not v:break
    return v

def go(w):
    counts=Counter()
    def visit(R,L,s):
        d=len(R)
        counts[d]+=1
        if d==len(w):
            print('FOUND',R)
            raise SystemExit(1)
        k=w[d]
        need=w[d:].count(k)
        M=L&ordered(k,s)
        while M:
            i=M.bit_length()-1
            if i+1<need:break
            M^=1<<i
            x=parts(k)[i]
            T=R+(x,)
            if 3<=d+1<=4 and not canonical(T):continue
            if need>1:
                t=7 if k>=10 else 6
                if k==9 and w[0]==9 and d:t=b(T[0]&T[1])
                U=add(L&((1<<i)-1),k,R,x,t)
                if b(U)<need-1:continue
            elif d+1<len(w):
                h=w[d+1]
                U=mask(h,T)
                if b(U)<w.count(h):continue
            else: U=0
            visit(T,U,s|((x^(x>>1))&16383))
    visit((),allmask(w[0]),0)
    return counts

def profiles():
    from itertools import combinations_with_replacement
    for v in combinations_with_replacement(range(7,13),14):
        w=v[::-1]
        if sum(w)==122 and sum(w[:8])<=74 and sum(w[:2])<=22:
            yield w
if __name__=='__main__':
    A=Path(__file__).with_name('w121.txt').read_text().splitlines()
    if len(A)!=14 or any(len(r)!=15 or set(r)-set('01') for r in A):
        raise ValueError('bad matrix')
    R=[int(r,2) for r in A]
    h=Counter(b(x&y&z) for x,y,z in C(R,3))
    if sum(map(b,R))!=121 or max(h)>3:
        raise ValueError('invalid witness')
    print('lower',sorted(h.items()))
    W=list(profiles())
    if len(W)!=28:raise ValueError('profile count')
    for w in W:
        counts=go(w)
        print(''.join(format(n,'x') for n in w),*(counts[i] for i in range(15)),flush=True)
    print('PASS 28')
