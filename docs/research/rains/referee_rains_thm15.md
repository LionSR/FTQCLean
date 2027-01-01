# Referee report: `rains_thm15_proof.md`

Refereed: the version on `claude/eager-pasteur-1slsni` of 25 December 2026, with `rains_w_family.md` and `qhb_crude_route.md` §12 (6)–(8). I had no part in this work. I re-derived every step by hand and wrote my own script, `qhb/rains_thm15_referee_check.py`, from the definitions, without reading the authors' scripts.

## Verdict

**The proof is correct.** I found no error and no gap in it: for every `t ≥ 1` there is no `((n, K, 2t+1))` qubit code with `K ≥ 2` and `n ≤ 6t − 2`, impure and nonadditive codes included.

**The claim about the literature is too wide.** This is the odd-distance part of Rains's Theorem 15, not the whole theorem (point 1). This has to be corrected in the note and wherever it is cited as "Theorem 15".

## 1. Must be changed: the statement is not Theorem 15

`docs/research/rains/rains_thm15.md` quotes Theorem 15 as: "If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 for l < 5, and d ≤ 2m + 2 for l = 5. Moreover, …". I did not read the paper itself.

* It excludes `d = 2m + 3` for `n ≤ 6m + 4`. With `t = m + 1` this is the theorem of the note.
* **It also excludes `d = 2m + 2` for `n ≤ 6m + 3`.** The note proves only `n ≥ 6m − 1` for this distance, from `d ≥ 2m + 1`. So for `6m − 1 ≤ n ≤ 6m + 3` the case `d = 2m + 2` is open in the note.
* The "Moreover" part, on codes that meet the bound, is not treated either.

So the sentence "The statement is Theorem 15 of E. M. Rains" is wrong, and so is "Equivalently, `n ≥ 6t − 1` for `d = 2t + 1`" in `docs/paper-gaps/rains99_thm15_impure.tex`.

*The even part is probably true too, with another certificate.* The same linear program with `K = 2` and `d = 2t + 2`, in floating point (HiGHS), for `t = 1, 2, 3`: infeasible for every `6t − 2 ≤ n ≤ 6t + 3`, feasible at `n = 6t + 4`. This is evidence for small `t`, not a proof.

The application to the quantum Hamming bound for `d = 2t + 1` needs only the odd part, if it uses nothing but `n ≥ 6t − 1`.

## 2. The steps

| Step | Result | How checked |
|---|---|---|
| (L1)–(L4) against `QCode.not_distGE_of_shadowLP_le` | exact match, see below | read the Lean statement and `StabCode.shadowLPWeight` |
| Lemma A (support, values of `E`) | correct | by hand; exact, `t ≤ 30` |
| Lemma B, all five steps | correct | by hand; identities symbolic in `t`; closed form exact, `t ≤ 30`, every `i` |
| Lemma C (`wS`), in both write-ups | correct | same |
| Padding lift | correct for every `m` | by hand; exact, `t ≤ 6`, every `1 ≤ m ≤ n − 1` |
| `K > 2` to `K = 2` | correct | Lean: `exists_hasParams_of_le`, `DistGE.anti` |

### 2.1 The linear program

The hypotheses of the Lean theorem are: `r ≤ n`; `2^(n−r) ≤ K`; `wB j ≤ 0` for `d ≤ j ≤ n`; `wS j ≥ 0` for `j ≤ n`; `w_0 > 0`; `w_i ≥ 0` for `0 < i ≤ n`. Here `w` is `shadowLPWeight n r wB wS`, which is the formula of the note, with `krawtchouk 3 n j i = K_j(i)`. With `r = n − 1` the second one is `K ≥ 2`. The enumerator facts used (`A_0 = 1`, `A ≥ 0`, `B ≥ A`, `S ≥ 0`, `B_j = A_j` for `j < d`) are Lean theorems for every code, with no purity assumption.

*One difference, harmless.* Lean takes `wB, wS : ℕ → ℤ`, the note takes `ℚ`. All conditions are homogeneous, so one may multiply by `2^r`: `v` and `u` are integers. My script puts these integers into the literal Lean formula and gets `2^r w`. The note should say this.

### 2.2 Lemma A

`K_j` has the leading coefficient `(−1)^j (1 + 3)^j / j!`, so `K_0, …, K_{2t}` are a basis of the polynomials of degree `≤ 2t`. With the inversion formula and `2t ≤ n` this gives (a). Both products have `2t − 1` factors, so the sign in (b), (c) is `−1`, and it turns `4m − 5t` into `5t − 4m`.

### 2.3 Lemma B

* *Series.* The truncation is allowed, since `b_r` with `r > 2t` does not enter `[z^{2t}]`.
* *Substitution.* `z^{−2t−1}` gives the sign `−1` and `dz` gives another, so the total is `+`. The exponent of `4 + 3s` is `(2t+1) − 2 − (n−i) − (i−2t−1) + (2t+1) = 3`, and that of `2` is `6t − 5`. Both do not depend on `i`. The exponent `i − 2t − 1` may be negative; `(1+s)^{i−2t−1}` is still a power series in `s`.
* *Step 3.* `C(i/2 − t − 1, 2t − 1)` has a half-integer argument for odd `i`. This is fine: `(1+y)^α = (1+s)^{2α}` is an identity of power series in `s`.
* *Step 4.* I checked the integration by parts as a statement about integrands: `(2i − 5t) F η − F u^{−2t−1} Q_m` is the derivative of `2(1+s) F η`, and `(2i − 15t + 8)(1+s) F η − F u^{−2t−1} Q_p` that of `2(1+s)² F η`, symbolically in `i` and `t`. These are Laurent series, so the residues of the derivatives vanish.
* *Step 5.* The constant `4` is `2^{6t−3}/2^{6t−5}`. The cubic identity holds.

### 2.4 Lemma C

The coefficients are right: `l = t − k` in the even case and `l = t − 1 − k` in the odd case, where `3(t−1−l) = 3k ≥ 0`. For `l ≥ t` the series has negative coefficients, but they belong to `r > 2t`. The second write-up (`rains_w_family.md`) uses `P_S = P_u / z` and the constant `−2^{2t−3} (2t−1)!`; this agrees, because `z (4 + 3s) = −s`.

### 2.5 The padding lift

There is a shorter argument, and it needs no transport of certificates: `C ⊗ |0⟩^{⊗m}` is itself a code of length `6t − 2` with the same `K` and distance `≥ 2t + 1`, and such a code was just excluded. For the distance: an operator `E₁ ⊗ E₂` on a set `S` acts on the code as `⟨0|E₂|0⟩ E₁`, and `E₁` is supported on fewer than `d` of the first qubits.

The transported certificate is also correct. For one qubit in `|0⟩` the enumerators are `x + y`, `x + y` and `2y`. The two sides of the pairing are linear in `A`, so the formula for `w'` holds as an identity. `Quantum/Code/Rains/General.lean` checks only `m ≤ 5` and `t ≤ 9`, as the note says. It gets shorter lengths from the case `t − 1`; for `t = 8, 9` it uses other certificates than the closed form.

## 3. Small points

1. Say in §1 that the certificate is scaled to integers for Lean (2.1).
2. Theorem, last sentence: "corrects at most `⌊(n+1)/6⌋` errors" is right, by `n ≥ 6t − 1`.
3. §2: the two constants were "read off". The proof does not depend on this, since Lemmas B and C verify them.
4. For Lean, the integrand form of step 4 in 2.3 above is convenient: it needs only that the residue of a derivative vanishes, and `ring`.

## 4. Not checked

* Rains's paper, [6] and Nebe–Rains–Sloane; so nothing on novelty.
* The authors' scripts and the runs for `t ≤ 80`.
* The proofs of the Lean theorems beyond their statements; I did not rebuild these files for this report.
