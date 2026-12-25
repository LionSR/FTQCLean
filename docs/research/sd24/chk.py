exec(open('lean_tab.py').read().split("# E2 image check")[0])
rows=[tuple(map(int,l.split()[:4])) for l in open('wit.txt')]
assert [r[0] for r in rows]==list(range(2048))
ok=0
for c,p,wx,wz in rows:
    lam=combN(c); Px=cmulN(p,u); Pz=cmulN(p,lam); vx=wx^Px; vz=wz^Pz
    assert cmulN(e2N,vx)==vx and cmulN(e2N,vz)==vz
    for j in range(P): assert form((vx,vz),(rotN(j,u),rotN(j,lam)))==0
    assert pc(wx|wz)<=8 and (wx|wz)&((1<<24)-1)
    ok+=1
print("ok",ok)
# other concrete facts
c8=[v for v in I if pc(v)==8][0]; print("c8 in I weight8",c8)
d=[cmulN(e2N,1<<i) for i in range(11)]
# image of E2 = span of cmulN e2N 2^k; find weight-8 element with E2 v = v
J=[0]
for v in d: J+= [a^v for a in J]
d8=[v for v in J if pc(v)==8][0]; assert cmulN(e2N,d8)==d8; print("d8",d8)
# r with cmulN r u = c8: r = revN(c8)
assert cmulN(revN(c8),u)==c8; print("revN c8",revN(c8))
print("e1N",e1N,"e2N",e2N,"u",u)
