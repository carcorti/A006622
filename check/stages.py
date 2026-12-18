"""Destructive synthetic states confined to TemporaryDirectory. Linux x86-64 ABI.
No official work. Backpressure expires the clock before the scheduler runs.
"""
from pathlib import Path
import hashlib,subprocess,tempfile,sys,struct,os,fcntl,time

def check(ok):
    if not ok: raise ValueError('stage regression')

binary=Path(sys.argv[1]).resolve()
def invoke(args,ok=True,delay=False):
    old=file.read_bytes() if file.exists() else None
    cmd=[binary,*args.split()]
    if delay:
        rd,wr=os.pipe()
        try:
            n=fcntl.fcntl(wr,fcntl.F_GETPIPE_SZ)
            check(os.write(wr,b'X'*n)==n)
            with subprocess.Popen(cmd,cwd=tmp,stdout=wr,stderr=subprocess.PIPE) as p:
                time.sleep(5.2)
                check(os.read(rd,n)==b'X'*n)
                _,err=p.communicate(timeout=10)
                os.close(wr);wr=-1
                out=os.read(rd,n)
        finally:
            os.close(rd)
            if wr>=0:os.close(wr)
    else:
        p=subprocess.run(cmd,cwd=tmp,capture_output=True,timeout=12)
        out,err=p.stdout,p.stderr
    check(p.returncode==(0 if ok else 1))
    if not ok:check(file.read_bytes()==old)
    print('SYNTHETIC',args,p.returncode,err.decode().strip() or 'ok')
    return out.decode(),err.decode()

def put(b):
    file.write_bytes(b+hashlib.sha256(b).digest())

def get():
    s=file.read_bytes()
    check(len(s)==2768000 and hashlib.sha256(s[:-32]).digest()==s[-32:])
    return bytearray(s[:-32])

with tempfile.TemporaryDirectory() as tmp:
    file=Path(tmp)/'state'
    invoke('trial 1 5 152 43247 0')
    template=get()
    check(struct.unpack_from('=4i',template,64)==(1,152,43247,0))
    check('trial already complete' in invoke('resume 1 5',False)[1])
    template[160:]=bytes(64*43247)
    def mark(b,j,v):struct.pack_into('=I',b,160+j*64+56,v)
    for i in [1,2,3]:
        b=template.copy();b[160+i*2]=1;put(b);invoke('status',False)
    b=template.copy();mark(b,1,1);put(b);invoke('status',False)
    b=template.copy();struct.pack_into('=4i',b,64,1,151,1,0);put(b)
    check('prior152' not in invoke('status')[0])
    struct.pack_into('=5i',b,64,0,152,1,0,47)
    mark(b,14511,1);put(b);invoke('status',False);mark(b,14511,0)
    for j in range(14511):mark(b,j,1)
    put(b)
    out,_=invoke('resume 1 5',delay=True)
    lines=out.splitlines()
    check(len(lines)==2 and 'jobs=14511/14511' in lines[0] and 'status=EXHAUSTED' in lines[0])
    check('prior152=EXHAUSTED SEARCH W=151 session=48' in lines[1] and 'jobs=0/28736' in lines[1])
    moved=get()
    check(moved[160:]==b[160:] and 'prior152=EXHAUSTED' in invoke('status')[0])
    check('budget exhausted' in invoke('resume 1 5',False)[1])
    for j in (0,7255,14510):
        bad=moved.copy();mark(bad,j,0);put(bad)
        check('incomplete 152' in invoke('status',False)[1])
    for j in range(14511,43247):mark(moved,j,1)
    put(moved)
    check('search already complete' in invoke('resume 1 5',False)[1])
    struct.pack_into('=i',b,80,48);put(b)
    check('budget exhausted' in invoke('resume 1 5',False)[1])
    print('PASS synthetic transitions only, no exclusion evidence')
