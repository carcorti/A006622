"""Finite audit of the full C root family and depth-four frontier. Python 3.11+."""
from itertools import combinations as choose, combinations_with_replacement,groupby,product
from collections import defaultdict, Counter
from functools import cache
import subprocess,sys

def require(cond):
    if not cond: raise ValueError('catalog mismatch')

def weights():
    for v in combinations_with_replacement(range(7,14),16):
        W=sum(v)
        if W in (151,152) and v[0]>=W-144:
            r=v[::-1]
            if all(sum(r[:d])<=m for d,m in ((2,24),(5,55),(6,65),(7,73),(8,83))):
                yield W,r
def domain():
    D=defaultdict(set)
    for W,r in weights():
        for i,j in choose(range(7),2):
            a,b=r[i],r[j]
            h=(a,b)+tuple(r[q] for q in range(7) if q not in (i,j))
            for t in (6,7):
                if a+b<=17+t and (t==6 or a+b>=W-131):
                    D[W,t,h].add(r[7:])
    return D

def children(r,k,t):
    types=list(zip(*r))
    classes=[len(list(group)) for _,group in groupby(types)]
    for counts in product(*(range(d+1) for d in classes)):
        if sum(counts)!=k:continue
        row=''.join('1'*a+'0'*(b-a) for a,b in zip(counts,classes))
        cols=[col for col,c in zip(types,row) if c=='1']
        if any(col.count('1')>t for col in zip(*cols)):continue
        if any(sum(c[i]==c[j]=='1' for c in cols)>3 for i,j in choose(range(len(r)),2)):continue
        yield row

@cache
def four(a,b,c,d,t):
    X='1'*a+'0'*(17-a)
    Y='1'*t+'0'*(a-t)+'1'*(b-t)+'0'*(17-a-b+t)
    return {tuple(int(r[::-1],2) for r in (X,Y,Z,T)) for Z in children((X,Y),c,t)
            for T in children((X,Y,Z),d,t)}

from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import re

@cache
def masks(k):
    return [sum(1<<j for j in c) for c in choose(range(17),k)]

def canonical(rows,t):
    weights=tuple(r.bit_count() for r in rows)
    def key(P):
        cols=[sum(((r>>j)&1)<<i for i,r in enumerate(P)) for j in range(17)]
        return tuple(sum((c&s)==s for c in cols) for s in range(1,128))
    v=key(rows)
    for p in permutations(rows):
        if tuple(r.bit_count() for r in p)!=weights:continue
        if (p[0]&p[1]).bit_count()==t and key(p)>v:return False
    return True

def subtree(j,rows,profiles,t,W):
    stats=Counter()
    def tail(R,h):
        d=len(R)
        require(d<16)
        pairs={a&b for a,b in choose(R,2)}
        for x in masks(h[d]):
            if d>7 and h[d-1]==h[d] and x>=R[-1]:continue
            if any((x&y).bit_count()>7 for y in R):continue
            if any((x&p).bit_count()>3 for p in pairs):continue
            stats['nodes']+=1
            tail(R+(x,),h)
    def visit(R):
        if len(R)<7:
            for x in children(R,profiles[0][len(R)],t):
                stats['nodes']+=1
                visit(R+(x,))
        else:
            stats['seven']+=1
            r=tuple(int(x[::-1],2) for x in R)
            if canonical(r,t):
                stats['kept']+=1
                for h in profiles:tail(r,h)
    visit(tuple(f'{x:017b}'[::-1] for x in rows))
    with TemporaryDirectory() as d:
        result=subprocess.check_output([str(Path(sys.argv[1]).resolve()),'trial','1','30',
            str(W),'43247',str(j)],cwd=d,text=True,timeout=40).splitlines()[-1]
    require('status=SAMPLE_DONE' in result)
    for k in ('nodes','seven','kept'):
        require(int(re.search(r' '+k+r'=(\d+)',result)[1])==stats[k])
    print('PASS subtree',j,W,t,dict(stats))

def main():
    D=domain()
    jobs=set(); groups=defaultdict(set); mapping={}; hist=Counter()
    for line in subprocess.check_output([sys.argv[1],'catalog'],text=True,timeout=60).splitlines():
        p,*rest=line.split(' :')
        j,i,W,t,*rows=map(int,p.split())
        require(j==len(jobs) and len(rows)==4)
        jobs.add(j)
        profiles=[tuple(map(int,x.split())) for x in rest]
        key=(W,t,profiles[0][:7])
        require(all(len(x)==16 and x[:7]==key[2] for x in profiles))
        require(key in D and len(profiles)==len(D[key]) and {x[7:] for x in profiles}==D[key])
        require(mapping.setdefault(i,key)==key and tuple(rows) not in groups[key])
        groups[key].add(tuple(rows))
        hist[W]+=1
        if j in (1919,4528,27928,15973):subtree(j,rows,profiles,t,W)
    require(len(mapping)==len(set(mapping.values())))
    for key in D:
        W,t,h=key
        require(groups[key]==four(*h[:4],t))
    require(len(jobs)==43247 and len(D)==773)
    print('PASS roots',len(D),'nonempty',len(mapping),'jobs',len(jobs),dict(hist))
if __name__=='__main__':main()
