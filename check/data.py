"""From the project root, check the two canonical data files or emit one to stdout."""
from pathlib import Path as P
import re, ast, hashlib, sys
from itertools import combinations as choose
from collections import Counter
def check(ok):
    if not ok: raise ValueError('inconsistent A006622 evidence')
def sha(x):return hashlib.sha256(x).hexdigest()
# OEIS A006622, historical prefix through n=11, checked 2026-12-18.
old=list(enumerate([12,18,26,33,41,51,61,73,85],3))
prefix=''.join(f'{i} {v}\n' for i,v in old)
tex=P('paper/A006622_v3.tex').read_text()
check(sha(tex.encode())=='6a95eed93d1c7b3626858f6a6f47a3bea38f964128de7dd61c43539f932d8762')
def table(label):
    l=next(x for x in tex.splitlines() if x.startswith(label+'&'))
    return [int(x) for x in l.split('\\')[0].split('&')[1:]]
indices,z,a=map(table,['n','Z(n,n+1)','a(n)'])
check(indices==list(range(12,17)) and a==[97,109,122,137,151] and z==[v-1 for v in a])
b=prefix+''.join(f'{i} {v}\n' for i,v in zip(indices,a))+'\n'
doc="""# A006622. Extremal binary matrices for n = 12 through 16.
# Carlo Corti. Each header gives n, a(n), and W = a(n)-1.
# The next n lines are binary rows of width n+1, in printed column order.
# Any three distinct rows share at most three ones. Equivalently, any
# four distinct columns have at most two common rows. Indices need not
# be consecutive. Each witness proves a(n) >= W+1. For the upper bounds
# see Five rectangular Zarankiewicz thresholds for three rows and four columns.
# For n = 12, 13 and 16 the source matrices are due to E. Rosero, v4,
# https://doi.org/10.5281/zenodo.22018548 (deletions indexed from one).
# n = 12: delete column 2 of the 12 x 14 matrix of weight 102.
# n = 13: delete column 9 of the 13 x 15 matrix of weight 114.
# n = 14 and 15: constructions in the paper.
# n = 16: delete row 3 of the 17 x 17 matrix of weight 158.

"""
words=tex.split('  W  m  N  rows\n')[1].split('\\end{verbatim}')[0].split()
sources=[None,None,P('finite/w121.txt').read_text().splitlines(),
         P('finite/w136.txt').read_text().splitlines(),None]
lines=[]
for m,v,w,orig in zip(indices,a,z,sources):
    check(list(map(int,words[:3]))==[w,m,m+1])
    rows=[format(int(h,16),f'0{m+1}b') for h in words[3:3+m]]
    words=words[3+m:]
    check(len(rows)==m and (orig is None or rows==orig) and all(len(r)==m+1 for r in rows) and sum(r.count('1') for r in rows)==w)
    lean=ast.literal_eval(re.search('def rows%d : Rows := (.*?)theorem'%m,P('formal/Lower.lean').read_text(),re.S)[1].strip())
    check(lean==[[j for j,x in enumerate(r[::-1] if m==16 else r) if x=='1'] for r in rows])
    t=Counter(sum(all(b=='1' for b in col) for col in zip(*tr)) for tr in choose(rows,3))
    q=Counter(sum(all(r[i]=='1' for i in cols) for r in rows) for cols in choose(range(m+1),4))
    check(max(t)<=3 and max(q)<=2)
    hist=next(l for l in tex.splitlines() if l.startswith(str(w)+'&') and l.count('&')==8)
    check(list(map(int,hist.split('\\\\')[0].split('&')[2:]))==[t[i] for i in range(4)]+[q[i] for i in range(3)])
    lines.append(f'{m} {v} {w} triples={sum(t.values())} max={max(t)} quadruples={sum(q.values())} max={max(q)} PASS')
    doc+=f'{m} {v} {w}\n'+'\n'.join(rows)+'\n\n'
if len(sys.argv)>1:
    sys.stdout.write({'a':doc,'b':b}[sys.argv[1]])
else:
    for key,text in [('a',doc),('b',b)]:
        path=P('data',key+'006622.txt')
        check(path.read_bytes()==text.encode('ascii') and text.endswith('\n\n') and not text.endswith('\n\n\n'))
        print(sha(path.read_bytes()),path)
    print('Historical 3..11 PASS. Contiguous 3..16 PASS. 17 excluded (open).')
    print(*lines,sep='\n')
# Deletion bounds and threshold shifts in the consequences section.
check([n*z[n-13]//(n-1)+1 for n in (13,14,17)] == [105,117,160])
check(15*z[1]//14+1 == 116 and 16*128//15 == z[3])
check(17*(18*z[4]//17)//16+1 == 168)
