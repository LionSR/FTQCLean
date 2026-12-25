import sys
from survey_tail import s_F, s_L3
T1,T2,step,allN=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]=="all"
worst=None; fails=[]
for t in range(T1,T2+1,step):
    lo=72*t//17+1; hi=(84+373*t-1)//84
    ns=range(lo,hi+1) if allN else sorted({lo,lo+1,(lo+hi)//2,hi})
    for n in ns:
        g=s_L3(t,n)-s_F(t,n)
        if g<0: fails.append((t,n,g))
        if worst is None or g/t<worst[0]: worst=(g/t,t,n,g)
print("t in [%d,%d] step %d %s: fails %d %s; worst gap %.4f t at t=%d n=%d (%d)"%(T1,T2,step,"all n" if allN else "4 n",len(fails),fails[:8],*worst),flush=True)
