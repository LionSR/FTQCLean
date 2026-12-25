# Scans for transversal diagonal gates on weight-6 bivariate bicycle codes

Search space: `CSSCode.bivariateBicycle ℓ m A B` with `A = {0, a1, a2}`, `B = {0, b1, b2}` (every
weight-6 code is a translate of one of these), `ℓ ≤ m`, given `(ℓ, m)`. For each code with `k > 0`:

* `scan.c` tests whether `C_Z^⊥ ⊆ span{u ∧ s}` (always true when `|A|`, `|B|` are odd; see
  `TwoBlockDiagonalGates.lean`);
* `scan3.c` tests whether `R = span{u ∧ v ∧ s : u, v ∈ C_Z^⊥, s ∈ C_X}` is all of `F_2^n`; if so, every
  transversal `⊗ diag(1, ω^{e_q})` preserving the code has all `e_q` even.

Result (computer only): `R = F_2^n` for every code with `k > 0` and
`(ℓ, m) ∈ {(3,3), (2,6), (3,4), (3,5), (3,6), (4,6)}` (304, 256, 256, 721, 4864, 4096 codes).
`nec.py` checks the known codes `[[72,12,6]]`, `[[90,8,10]]`, `[[108,8,10]]`, `[[144,12,12]]` and, as
a control, the even-weight `[[30,2,3]]` code of `TwoBlockTransversalT.lean` (which passes).

`scan4.c` tests the stronger condition that the Schur square `span{u ∧ v : u, v ∈ C_Z^⊥}` is all of
`F_2^n` (then `DiagonalGatesSchur.four_mul_eq_zero` applies): true for every code with `k > 0` and
`(ℓ, m) ∈ {(3,3), (2,6), (3,4), (3,5), (3,6), (4,6), (3,7), (5,6)}` (304, 256, 256, 721, 4864, 4096,
3799, 11536 codes; `(4,8)` has no code with `k > 0`).

For the gross code `[[144, 12, 12]]` the conclusion is proved in Lean
(`FTQCLean/Codes/Quantum/GrossCodeDiagonalGates.lean`, `BB144.four_mul_eq_zero`): two pairs of
`X`-check rows meet in a single qubit of each block, and translation gives the full Schur square.
The same argument applies to any weight-6 code with such pairs ("generic" codes); it does not cover
the codes found by `generic.py` where no such pair exists (all `k > 0` codes for `(3,3)`, about half
for the other sizes).
