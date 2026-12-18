"""Independent exclusion of weight 129 on 15 by 15, using column quadruples."""
from itertools import combinations, permutations
from functools import cache
from operator import and_, or_
from functools import reduce

def check(ok):
    if not ok:
        raise ValueError('failed finite check')

J=range(15)
# Multiplicities of row sizes, recursively, largest first.
def profiles(total,r=12,left=15):
    if left==0:
        if total==0:yield ()
        return
    if r<8 or not 8*left<=total<=r*left:return
    for m in range(left+1):
        for rest in profiles(total-r*m,r-1,left-m):
            v=(r,)*m+rest
            if len(v)<15 or (sum(v[:8])<=74 and sum(v[:2])<=22):yield v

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

def audit(group):
    # A prefix tree of row sizes. Only the shortest required run can
    # be used for a shared pruning bound.
    root={}
    for w in group:
        node=root
        for d,k in enumerate(w):
            if k not in node:node[k]=[15,{}]
            node[k][0]=min(node[k][0],w[d:].count(k))
            node=node[k][1]
    nodes=0
    def dfs(R,ties,prev,available,node):
        nonlocal nodes
        nodes+=1
        if not node:
            raise ValueError(('counterexample',R))
        for k,(need,child) in node.items():
            rows,_,allrows=table(k)
            if prev!=k:
                remain=allrows
                for x,y in combinations(R,2):
                    remain &= ~clash(k,x&y)
            else:remain=available
            if remain.bit_count()<need:continue
            options=remain & lexmask(k,ties)
            while options:
                bit=options&-options
                options-=bit
                remain &= -2*bit
                if remain.bit_count()<need-1:break
                x=rows[bit.bit_length()-1]
                T=R+(x,)
                if len(T)==4 and not first4(T):continue
                nxt=remain
                if k in child:
                    for y in R:
                        nxt &= ~clash(k,x&y)
                    if nxt.bit_count()<need-1:continue
                dfs(T,ties&~(x^(x>>1)),k,nxt,child)
    dfs((),16383,0,0,root)
    return nodes

if __name__=='__main__':
    A=list(profiles(129))
    check(len(set(A))==len(A)==15)
    for k in (12,11,10,9):
        G=[w for w in A if w[0]==k]
        print(k,len(G),audit(G),flush=True)
    print('PASS 15')
