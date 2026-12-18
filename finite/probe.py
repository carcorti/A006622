"""Direct triple enumeration independent of the four-set completion checker."""
from seeds import families, lines, pool, seeds
from functools import lru_cache
from pathlib import Path
from time import monotonic
def probe(R,name):
    A=pool(R)
    left=13-len(R)-int(name in 'BDF')
    adj=[0]*len(A)
    for i,x in enumerate(A):
        for j,y in enumerate(A[:i]):
            p=x&y
            if p.bit_count()<=6 and all((p&r).bit_count()<=3 for r in R):
                adj[i]|=1<<j
    # Forward masks in increasing order. For each new pair exclude third rows.
    @lru_cache(None)
    def allow(p):
        return sum(1<<j for j,z in enumerate(A) if (p&z).bit_count()<=3)
    counts=[0]*(left+1)
    def rec(T,L,k):
        counts[k]+=1
        if not k:
            if name in 'BDF':
                B=pool(R+T,7)
                if not B:return
                T=T+(B[0],)
            raise ValueError(('witness found',R+T))
        while L.bit_count()>=k:
            i=L.bit_length()-1
            L^=1<<i
            M=L&adj[i]
            if M.bit_count()<k-1: continue
            x=A[i]
            for y in T:
                M&=allow(x&y)
                if M.bit_count()<k-1:break
            else:
                rec(T+(x,),M,k-1)
    rec((),(1<<len(A))-1,left)
    return counts

if __name__=='__main__':
    if list(lines())!=Path(__file__).with_name('heavy.txt').read_text().splitlines():
        raise ValueError('heavy representatives differ')
    for name in families:
        t=monotonic()
        cases=[probe(R,name) for R in seeds(name)]
        leaves=sum(v[0] for v in cases)
        if leaves!=(4 if name=='F' else 0):
            raise ValueError('unexpected completion count')
        print(name,len(cases),leaves,'PASS',round(monotonic()-t,3),'s')
