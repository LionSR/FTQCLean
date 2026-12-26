"""Usage: python3 causes_next_round.py ../dklp_measurement_free_check.py SEED TRIALS
Second referee check of dklp_measurement_free.md Section 3 (revised): multi-round Pauli-frame simulation
with random faults; definitions N_(t+1) = y_(t+1)+y_t+toom(r_t), M_t = r_t + d y_t per sector, sector 2 read
at step 11.  Checks Lemma 2's cause sets (implemented here from the text) and identity (1).  Circuit layout
taken from the author's check script (part (a) only: the layers)."""
import sys, random
src = open(sys.argv[1]).read().split('def round_')[0]
ns = {}; exec(src.replace('L, D = 3, 4', 'L, D = 3, 4'), ns)
Q, STEPS, E1, E3, F, inc1, inc2, ctrl1, ctrl2 = [ns[k] for k in
    ('Q', 'STEPS', 'E1', 'E3', 'F', 'inc1', 'inc2', 'ctrl1', 'ctrl2')]
# my own incidence: faces of edge / 3-cell, and controls
fw1 = {l: set() for l in E1}; fw2 = {c: set() for c in E3}
for f in F:
    for k in (0, 1): fw1[ctrl1(f, k)].add(f); fw2[ctrl2(f, k)].add(f)
ed1 = {f: {l for l in E1 if f in inc1[l]} for f in F}
ed2 = {f: {c for c in E3 if f in inc2[c]} for f in F}
assert all(len(v) == 4 for v in ed1.values()) and all(len(v) == 4 for v in ed2.values())
# geometric sanity: faces of an edge contain the edge; faces of a 3-cell lie in it
def verts(cell):
    v, S = cell; import itertools
    return {tuple((v[k] + (e[S.index(k)] if k in S else 0)) % 3 for k in range(4))
            for e in itertools.product((0, 1), repeat=len(S))}
for l in E1:
    for f in inc1[l]: assert verts(l) <= verts(f)
for c in E3:
    for f in inc2[c]: assert verts(f) <= verts(c), (f, c)
def toom(r, fw):  # faces both of whose controls are 1
    return {f for l in r for f in fw[l] if all(x in r for x in [g for g in fw if f in fw[g]])}
ctl1 = {f: [ctrl1(f, 0), ctrl1(f, 1)] for f in F}; ctl2 = {f: [ctrl2(f, 0), ctrl2(f, 1)] for f in F}
def toomset(r, ctl): return {f for f in F if all(c in r for c in ctl[f])}
def bd(y, ed): return {e for f in y for e in ed[f] if sum(1 for g in y if e in ed[g]) % 2}
def bdry(y, inc): return {e for e, fs in inc.items() if len(y & set(fs)) % 2}
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
viol = 0; checked = 0; nonzero = 0
for trial in range(int(sys.argv[3]) if len(sys.argv) > 3 else 40):
    R = 4; p = rnd.choice([0.0005, 0.002, 0.01])
    faults = {}
    for t in range(R):
        for s, gs in enumerate(STEPS):
            for g, (kind, qs) in enumerate(gs):
                if rnd.random() < p:
                    faults[t, s, g] = [(rnd.randrange(2), rnd.randrange(2)) for _ in qs]
    X = {q: 0 for q in Q}; Z = {q: 0 for q in Q}
    for f in F: X['d', f] = rnd.random() < .05; Z['d', f] = rnd.random() < .05
    y1 = []; y2 = []; r1 = []; r2 = []
    for t in range(R + 1):
        for s, gs in enumerate(STEPS):
            if s == 0: y1.append({f for f in F if Z['d', f]})
            if s == 11: y2.append({f for f in F if X['d', f]})
            if t == R and s >= 11: break
            for g, (kind, qs) in enumerate(gs):
                if kind == 'prep': X[qs[0]] = Z[qs[0]] = 0
                elif kind == 'cx': c, d = qs; X[d] ^= X[c]; Z[c] ^= Z[d]
                elif kind == 'h': q = qs[0]; X[q], Z[q] = Z[q], X[q]
                elif kind == 'ccz': Z[qs[2]] ^= X[qs[0]] & X[qs[1]]
                elif kind == 'ccx': X[qs[2]] ^= X[qs[0]] & X[qs[1]]
                for q, (px, pz) in zip(qs, faults.get((t, s, g), ())): X[q] ^= px; Z[q] ^= pz
            if s == 7: r1.append({l for l in E1 if X['a', l]})
            if s == 17: r2.append({c for c in E3 if X['b', c]})
    # fault locations as (round, step, qubit) for cause lookups
    floc = set()
    for (t, s, g), _ in faults.items():
        for q in STEPS[s][g][1]: floc.add((t, s, q))
    def has(t, steps, q): return any((t, s, q) in floc for s in steps)
    for t in range(R):
        # sector 1
        N = y1[t + 1] ^ y1[t] ^ toomset(r1[t], ctl1)
        M = r1[t] ^ bdry(y1[t], inc1)
        for f in N:
            nonzero += 1
            ok = has(t, range(21), ('d', f)) or any(has(t, range(11, 18), ('b', c)) for c in ed2[f]) \
                or any(has(t, range(8, 11), ('a', l)) for l in ctl1[f])
            viol += not ok
        for l in M:
            nonzero += 1
            ok = has(t, range(8), ('a', l)) or any(has(t, range(7), ('d', f)) for f in inc1[l])
            viol += not ok
        # sector 2, window [step 11 of t, step 11 of t+1)
        if t + 1 < R + 1 and t < R:
            N2 = y2[t + 1] ^ y2[t] ^ toomset(r2[t], ctl2)
            M2 = r2[t] ^ bdry(y2[t], inc2)
            for f in N2:
                nonzero += 1
                ok = has(t, range(11, 21), ('d', f)) or has(t + 1, range(11), ('d', f)) \
                    or any(has(t + 1, range(7), ('a', l)) for l in ed1[f]) \
                    or any(has(t, range(18, 21), ('b', c)) for c in ctl2[f])
                viol += not ok
            for c in M2:
                nonzero += 1
                ok = has(t, range(11, 18), ('b', c)) or any(has(t, range(11, 18), ('d', f)) for f in inc2[c])
                viol += not ok
        checked += 1
    # identity (1), sector 1: E recursion with these N, M reproduces y
    E = set(); 
    for t in range(R):
        Nt = y1[0] if t == 0 else (y1[t] ^ y1[t-1] ^ toomset(r1[t-1], ctl1))
        Mt = r1[t] ^ bdry(y1[t], inc1)
        assert E ^ Nt == y1[t]
        EN = E ^ Nt; E = EN ^ toomset(bdry(EN, inc1) ^ Mt, ctl1)
print('rounds checked', checked, 'nonzero N/M', nonzero, 'without a cause', viol)
