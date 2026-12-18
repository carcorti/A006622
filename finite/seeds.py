"""Generate heavy row representatives, first sorting columns, then identifying row orbits."""
from itertools import combinations as C, permutations
from functools import lru_cache

@lru_cache(None)
def bits(k):
    return [sum(1<<j for j in c) for c in C(range(14),k)]

def shapes(weights,rows=()):
    if not weights:
        yield rows
        return
    k=weights[0]
    # Adjacent columns equal so far may be kept sorted.
    distinct=0
    for x in rows:
        distinct |= x^(x>>1)
    pairs=[x&y for x,y in C(rows,2)]
    for x in bits(k):
        if (x>>1)&~x&~distinct: continue
        if any((x&y).bit_count()>6 for y in rows): continue
        if len(rows)==1 and (x&rows[0]).bit_count()!=6: continue
        if any((p&x).bit_count()>3 for p in pairs): continue
        yield from shapes(weights[1:],rows+(x,))
families={'A':(11,9,9),'B':(11,9,9,9),'C':(10,9,9,9),'D':(10,9,9,9,9),'E':(9,)*5,'F':(9,)*6}
def key(rows):
    return tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(rows)) for j in range(14)))

def seeds(name):
    w=families[name]
    seen=set()
    orders=[w,(9,9,10)+w[3:]] if name in 'CD' else [w]
    for v in orders:
        for R in shapes(v):
            if key(R) in seen: continue
            yield R
            for S in permutations(R):
                if (S[0]&S[1]).bit_count()==6 and tuple(x.bit_count() for x in S) in orders:
                    seen.add(key(S))

def pool(R,k=8):
    pairs=[x&y for x,y in C(R,2)]
    return [x for x in bits(k) if all((x&p).bit_count()<=3 for p in pairs)
            and all((x&r).bit_count()<=6 for r in R)]

def lines():
    for name in families:
        for R in seeds(name):
            yield ' '.join([name]+[f'{x:014b}' for x in sorted(R,key=int.bit_count,reverse=True)])

if __name__=='__main__':
    print(*lines(),sep='\n')
