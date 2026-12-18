"""Independent finite audit of the 14 by 15 cell, using column quadruples."""
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from functools import cache
from operator import and_, or_
from functools import reduce

def check(ok):
    if not ok:
        raise ValueError('failed finite check')

J=range(15)
A=Path(__file__).with_name('w121.txt').read_text().splitlines()
check(len(A)==14 and all(len(r)==15 and set(r)<=set('01') for r in A))
check(sum(r.count('1') for r in A)==121)
hist=Counter(sum(all(r[i]=='1' for i in q) for r in A) for q in combinations(J,4))
check(hist=={0:236,1:774,2:355})
print('lower',hist,flush=True)

# Multiplicities of row sizes, recursively, largest first.
def profiles(r=12,left=14,total=122):
    if left==0:
        if total==0:yield ()
        return
    if r<7 or not 7*left<=total<=r*left:return
    for m in range(left+1):
        for rest in profiles(r-1,left-m,total-r*m):
            v=(r,)*m+rest
            if len(v)<14 or (sum(v[:8])<=74 and sum(v[:2])<=22):yield v

@cache
def table(k):
    # Smaller list indices put ones further to the left.
    rows=[sum(1<<j for j in c) for c in combinations(J,k)]
    cols=[sum(1<<i for i,x in enumerate(rows) if x>>j&1) for j in J]
    return rows,cols,(1<<len(rows))-1

@cache
def clash(k,p):
    # Union of candidates containing one of the quadruples of p.
    cols=table(k)[1]
    return reduce(or_,(reduce(and_,q) for q in combinations(
        [cols[j] for j in J if p>>j&1],4)),0)

@cache
def lexmask(k,ties):
    _,cols,v=table(k)
    for j in range(14):
        if ties>>j&1:v &= cols[j]|~cols[j+1]
    return v

@cache
def first4(R):
    words=tuple(format(x,'015b')[::-1] for x in R)
    for P in permutations(words):
        if any(s.count('1')!=t.count('1') for s,t in zip(P,words)):continue
        if tuple(map(''.join,zip(*sorted(zip(*P),reverse=True))))>words:return False
    return True

def exhaust(group,start=(),tie=16383,pool=None):
    w=group[0]
    runs=[w[i:].count(k) for i,k in enumerate(w)]
    nodes=0
    def dfs(R,ties,remain):
        nonlocal nodes
        nodes+=1
        d=len(R)
        if d==14:raise ValueError(('counterexample',R))
        # Up to ten initial nines are common to these three cases.
        # At their boundary, restart each suffix with the exact prefix.
        if len(group)>1 and d==10:
            for v in group:
                nodes+=exhaust([v],R,ties,remain if v[10]==9 else None)
            return
        k=w[d]
        rows,_,allrows=table(k)
        left=runs[d]
        if remain is None:
            remain=allrows
            for x,y in combinations(R,2):
                remain &= ~clash(k,x&y)
        if remain.bit_count()<left:return
        options=remain & lexmask(k,ties)
        while options:
            bit=options&-options
            options-=bit
            remain &= -2*bit
            if remain.bit_count()<left-1:break
            x=rows[bit.bit_length()-1]
            T=R+(x,)
            if d==3 and not first4(T):continue
            if left>1 or (len(group)>1 and d==9):
                nxt=remain
                for y in R:
                    nxt &= ~clash(k,x&y)
                if nxt.bit_count()<left-1:continue
            else:nxt=None
            dfs(T,ties&~(x^(x>>1)),nxt)
    dfs(start,tie,pool)
    return nodes

if __name__=='__main__':
    W=list(profiles())
    check(len(W)==len(set(W))==28)
    N=[w for w in W if w[0]==9]
    check(len(N)==3 and all(w[:10]==(9,)*10 for w in N))
    N.sort() # shortest run first
    check(N[0][10]==8)
    for G in [[w] for w in W if w not in N]+[N]:
        print(*(''.join(map(lambda n:format(n,'x'),w)) for w in G),'nodes',exhaust(G),flush=True)
    print('PASS 28')
