"""Verify heavy.txt independently using column multiplicities and four-sets."""
from itertools import combinations, permutations, product
from pathlib import Path
from collections import Counter
import hashlib

def require(test):
    if not test:
        raise ValueError("certificate rejected")

def types(weights, columns=("",)*14):
    # Enumerate unordered multisets of labelled column types by splitting
    # each old class into its zero and one subclasses.
    if not weights:
        yield columns
        return
    old=Counter(columns)
    for split in product(*(range(v+1) for v in old.values())):
        if sum(split)!=weights[0]: continue
        ones=dict(zip(old,split))
        h=len(columns[0])
        if any(sum(v for s,v in ones.items() if s[i]=='1')>6 for i in range(h)): continue
        if any(sum(v for s,v in ones.items() if s[i]==s[j]=='1')>3
               for i,j in combinations(range(h),2)): continue
        new=tuple(t for s in old for t in [s+'0']*(old[s]-ones[s])+[s+'1']*ones[s])
        yield from types(weights[1:],new)

U=range(14)
labels={q:1<<i for i,q in enumerate(combinations(U,4))}
def mark(S):
    return sum(labels[q] for q in combinations(sorted(S),4))
def choices(k):
    return [(set(x),mark(x)) for x in combinations(U,k)]
eight,seven=choices(8),choices(7)

# Rosero v4, W=102. Decode the copy printed in the appendix.
tex=Path(__file__).resolve().parents[1]/"paper/A006622_v3.tex"
words=tex.read_text().split("  W  m  N  rows\n")[1].split()
require(words[85:88]==["102","12","14"])
lines=[format(int(h,16),"014b") for h in words[88:100]]
require(hashlib.sha256(("\n".join(lines)+"\n").encode()).hexdigest()=="ab80716ae4e47d0b68d123c8db4fe5322a20db328d7eff606b7361d160e2e520")
require(len(lines)==12 and all(len(s)==14 and set(s)<=set("01") for s in lines))
ref=[{i for i in U if s[i]=="1"} for s in lines]
require(sum(map(len,ref))==102)
require(all(len(a&b&c)<=3 for a,b,c in combinations(ref,3)))
# Every zero creates a forbidden triple when flipped.
for i,s in enumerate(ref):
    for j in set(U)-s:
        others=[r for k,r in enumerate(ref) if k!=i]
        require(any(len((s|{j})&a&b)>=4 for a,b in combinations(others,2)))

def columns(rows):
    return Counter(tuple(j in s for s in rows) for j in U)
def iso(rows,order=()):
    if len(order)==len(rows):
        return order
    h=len(order)+1
    target=columns(rows[:h])
    for i,r in enumerate(ref):
        if i not in order and len(r)==len(rows[h-1]):
            p=order+(i,)
            if columns([ref[j] for j in p])==target:
                match=iso(rows,p)
                if match is not None: return match
    return None

def complete(rows,need,last):
    used=full=0
    for r in rows:
        mask=mark(r)
        require(not mask&full)
        full |= used&mask
        used |= mask
    V=[(s,m) for s,m in eight if not m&full and all(len(s&r)<=6 for r in rows)]
    # Fixed compatibility only. Later triples are checked by saturation.
    graph=[set() for _ in V]
    for i,(s,m) in enumerate(V):
        for j in range(i+1,len(V)):
            t,n=V[j]
            if not used&m&n and len(s&t)<=6: graph[i].add(j)
    leaves=0
    def visit(indices,once,twice,k,tail):
        nonlocal leaves
        if k==0:
            leaves+=1
            require(last and all(twice&m for _,m in seven))
            order=iso(rows+tail)
            require(order is not None)
            print("Rosero row order",*(i+1 for i in order))
            return
        for i in indices:
            m=V[i][1]
            if m&twice: continue
            nxt=indices & graph[i]
            if len(nxt)>=k-1:
                visit(nxt,once|m,twice|(once&m),k-1,tail+[V[i][0]])
    visit(set(range(len(V))),used,full,need,[])
    return leaves

cert=Path(__file__).with_name('heavy.txt').read_text().splitlines()
families=[(11,9,9),(11,9,9,9),(10,9,9,9),(10,9,9,9,9),(9,)*5,(9,)*6]
for tag,w in zip('ABCDEF',families):
    expected=set(types(w))
    size=len(expected)
    count=leaves=0
    light=104+sum(k-8 for k in w)-109
    require(light in (0,1))
    for line in cert:
        name,*strings=line.split()
        if name!=tag: continue
        require(all(len(s)==14 and set(s)<=set('01') for s in strings))
        require(tuple(s.count('1') for s in strings)==w)
        orbit={tuple(sorted(map(''.join,zip(*p)))) for p in permutations(strings)
               if tuple(s.count('1') for s in p)==w}
        require(orbit<=expected)
        expected-=orbit
        rows=[{j for j in U if s[j]=='1'} for s in strings]
        leaves+=complete(rows,13-len(w)-light,light)
        count+=1
    require(not expected and leaves==(4 if tag=="F" else 0))
    print(tag,size,count,leaves,'PASS',flush=True)
require(all(line.split()[0] in list('ABCDEF') for line in cert))
