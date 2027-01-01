# Scans for transversal diagonal gates on weight-6 bivariate bicycle codes

Search space: `CSSCode.bivariateBicycle ℓ m A B` with `A = {0, a1, a2}`, `B = {0, b1, b2}` (every
weight-6 code is a translate of one of these), `ℓ ≤ m`, given `(ℓ, m)`. For each code with `k > 0`:

* `scan.c` tests whether `C_Z^⊥ ⊆ span{u ∧ s}` (always true when `|A|`, `|B|` are odd; see
  `TwoBlockDiagonalGates.lean`);
* `docs/research/qldpc/bbt/scan3.c` tests whether `R = span{u ∧ v ∧ s : u, v ∈ C_Z^⊥, s ∈ C_X}` is all of `F_2^n`; if so, every
  transversal `⊗ diag(1, ω^{e_q})` preserving the code has all `e_q` even.

Result (computer only): `R = F_2^n` for every code with `k > 0` and
`(ℓ, m) ∈ {(3,3), (2,6), (3,4), (3,5), (3,6), (4,6)}` (304, 256, 256, 721, 4864, 4096 codes).
`nec.py` checks the known codes `[[72,12,6]]`, `[[90,8,10]]`, `[[108,8,10]]`, `[[144,12,12]]` and, as
a control, the even-weight `[[30,2,3]]` code of `Codes/Quantum/Transversal/TwoBlockT.lean` (which passes).

`docs/research/qldpc/bbt/scan4.c` tests the stronger condition that the Schur square `span{u ∧ v : u, v ∈ C_Z^⊥}` is all of
`F_2^n` (then `DiagonalGatesSchur.four_mul_eq_zero` applies): true for every code with `k > 0` and
`(ℓ, m) ∈ {(3,3), (2,6), (3,4), (3,5), (3,6), (4,6), (3,7), (5,6)}` (304, 256, 256, 721, 4864, 4096,
3799, 11536 codes; `(4,8)` has no code with `k > 0`).

For the gross code `[[144, 12, 12]]` the conclusion is proved in Lean
(`FTQCLean/Codes/Quantum/Transversal/GrossCodeDiagonalGates.lean`, `BB144.four_mul_eq_zero`): two pairs of
`X`-check rows meet in a single qubit of each block, and translation gives the full Schur square.
The same argument applies to any weight-6 code with such pairs ("generic" codes); it does not cover
the codes found by `generic.py` where no such pair exists (all `k > 0` codes for `(3,3)`, about half
for the other sizes).

## Reduction for general weight-6 codes (not completed)

A vector `φ` is orthogonal to the Schur square of `C_Z^⊥` iff `φ ∈ C_Z` and `φ ⊙ u ∈ C_Z` for all
`u ∈ C_Z^⊥` (use `1 ∈ C_Z^⊥`, true since the `Z`-checks have even weight). Taking `u = r_g` (an
`X`-check row), `φ ⊙ r_g` is a vector of `C_Z` supported in the 6-set `supp r_g`. Hence the Schur
square is full as soon as `C_Z ∩ F_2^{supp r_0} = 0` (translation reduces to `g = 0`).
`suff.py` computes `dim(C_Z ∩ F_2^{supp r_0})` for every code with `k > 0`; counts `0 / 1`:
`(3,3)` 156 / 148, `(2,6)` 210 / 46, `(3,4)` 192 / 64, `(3,5)` 612 / 109, `(3,6)` 4248 / 616,
`(4,6)` 3870 / 226, `(3,7)` 3600 / 199. For the codes with dimension `1` the argument needs logical
operators as well; no general proof was found.
