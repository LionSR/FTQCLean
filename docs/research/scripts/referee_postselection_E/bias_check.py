"""Referee's state-vector check of the amplitude bookkeeping of coherent_postselection.md (E)(2).
Toy: w data qubits (repetition-type logical X on all of them, ideal checks reject any partial flip),
w bath record bits (all copied to the detector's bath, as after the relay), one detector ancilla
measured M times; before each measurement a rotation by theta' of the ancilla, controlled on
'record != all ones'. Postselect every measurement on 0 and the final check on 'no partial flip'.
Compare P(fail | acc) with sin^(2w)th / (sin^(2w)th + cos^(2w)th cos^(2M)th')."""
import numpy as np, itertools, sys
def run(w, th, thp, M):
    # basis: data bits d (w), record bits r (w); ancilla handled by measurement. Start d=r=0.
    amp = {}
    for T in itertools.product((0,1), repeat=w):        # exp(i th X_f (x) Y_r) on |0>|0>: cos|00> + i sin * (X|0>)(Y|0>)= cos|00> - sin|11>
        a = 1.0
        for t in T: a *= (-np.sin(th)) if t else np.cos(th)
        amp[T] = amp.get(T, 0) + a                       # data = record = T
    p_acc = 0.0; p_fail_acc = 0.0
    for T, a in amp.items():
        pr = abs(a)**2
        full = all(T); none = not any(T)
        if not (full or none):
            continue                                     # ideal checks reject partial flips
        if not full:
            pr *= np.cos(thp)**(2*M)                     # each biased measurement: outcome 0 w.p. cos^2
        p_acc += pr
        if full: p_fail_acc += pr
    return p_fail_acc / p_acc
for (w, th, thp, M) in [(2,.1,.1,100),(2,.1,.1,2000),(4,.1,.1,5000),(4,.05,.05,40000),(8,.1,.1,20000)]:
    got = run(w, th, thp, M)
    s, c = np.sin(th)**(2*w), np.cos(th)**(2*w)*np.cos(thp)**(2*M)
    print(w, th, thp, M, 'P(fail|acc) =', round(got, 6), ' formula:', round(s/(s+c), 6),
          ' stated lower bound:', round(s/(s+np.cos(thp)**(2*M)), 6))
