import math
from fam import inf_run
def build(n, l, mode):
    op=[1]
    for _ in range(l):
        r=op[::-1]
        if mode=='alt': cs=[op if i%2==0 else r for i in range(n-1)]
        elif mode=='lastrev': cs=[op]*(n-2)+[r]
        elif mode=='pal': cs=[op]*((n-1)//2)+[r]*((n-1)-(n-1)//2)
        else: cs=[op]*(n-1)
        new=[]
        for c in cs: new+=c
        op=new+[0]*len(op)
        if mode=='sym': op=[0]*(len(op)//2)+op  # centered gaps
    return op
for n in [5,6]:
    for mode in ['plain','alt','lastrev','pal','sym']:
        Ts=[];rs=[]
        for l in range(1,6):
            T,r=inf_run(build(n,l,mode));Ts.append(T);rs.append(r)
        g=Ts[-1]/Ts[-2]
        print(n,mode,Ts,f'{math.log(g)/math.log(n-1):.3f}',rs,flush=True)
