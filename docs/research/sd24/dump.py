import pickle
rows,u,e1N,e2N,B,T=pickle.load(open('rows.pkl','rb'))
with open('in.txt','w') as f:
    for c,lam,G,A in rows:
        f.write(f"{c} "+" ".join(f"{x} {z}" for x,z in G+A)+"\n")
