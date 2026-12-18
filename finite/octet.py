"""Optional construction. Recover a completion of the eight selected square rows."""
from core14 import parts,ordered,b,bad,mask
from pathlib import Path

def run():
    Q=parts(8)
    def tail(R,F,L,s):
        d=len(R)
        if d==15:
            return [format(x,'015b')+str(int(i>=8 or x==F[0])) for i,x in enumerate(R)]
        M=L&ordered(8,s)
        while M:
            i=M.bit_length()-1
            if i<14-d:break
            M^=1<<i
            x=Q[i]
            U=L&((1<<i)-1)&~bad(8,x,5)
            for y in R[8:]:
                U &= ~bad(8,x&y,2)
            if b(U)<14-d:continue
            for y in R[:8]:
                U &= ~bad(8,x&y,3)
            if b(U)<14-d:continue
            G=[y for y in F if b(y&x)<=5 and all(b(y&x&z)<=2 for z in R[8:])]
            if G:
                result=tail(R+(x,),G,U,s|((x^(x>>1))&16383))
                if result:return result

    seed=(32704,32312,29110,26989,25819,7067,5869,3958)
    split=0
    for x in seed:split|=(x^(x>>1))&16383
    return tail(seed,seed,mask(8,seed,6),split)

if __name__=='__main__':
    rows=run()
    if rows!=Path(__file__).with_name('w136.txt').read_text().splitlines():
        raise ValueError('different completion')
    print(*rows,sep='\n')
