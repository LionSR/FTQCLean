/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.TwoBlockDiagonalGates

/-!
# Diagonal transversal gates and the Schur square of `C_Z^⊥`

For a qubit CSS code whose `X`-checks cover every qubit and whose `C_Z^⊥` has full Schur square
(`span {u ∧ v : u, v ∈ C_Z^⊥} = F₂^n`), every transversal gate `⊗_q diag(1, ω^{e_q})` that maps the
code space into itself has all exponents `e_q` even (`four_mul_eq_zero`): it is a product of
single-qubit `S`, `Z`, `S†` and so lies in the Clifford group. This is the qubit, level-3 form of
the "Schur saturation" mechanism of arXiv:2611.31953 (stated there for qudits of prime dimension
`p ≥ 5`).

A computer scan (`docs/research/qldpc/bbt/scan4.c`) finds the Schur square of `C_Z^⊥` full for every
weight-6 bivariate bicycle code with `k > 0` and `(ℓ, m)` in
`{(3,3), (2,6), (3,4), (3,5), (3,6), (4,6), (3,7), (5,6)}`; this is not proved in Lean.
-/

open Matrix

namespace TwoBlockDiagonalGates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The products of two vectors of `C_Z^⊥`. -/
def schurSet (Q : CSSCode ι) : Set (ι → F2) := {w | ∃ u ∈ Q.C_Z.dual, ∃ v ∈ Q.C_Z.dual, w = u * v}

theorem four_mul_wt_mul_of_mem_span {Q : CSSCode ι} {e : ι → ZMod 8}
    (hD : ∀ u ∈ Q.C_Z.dual, diagGate e *ᵥ Q.cosetState u ∈ Q.toStabCode.codeSpace)
    {s : ι → F2} (hs : s ∈ Q.C_X) {x : ι → F2} (hx : x ∈ Submodule.span F2 (schurSet Q)) :
    4 * wt e (x * s) = 0 := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    exact four_mul_wt_mul_mul hD hu hv hs
  | zero => rw [zero_mul, wt_zero, mul_zero]
  | add x y _ _ hx hy =>
    rw [add_mul, wt_add, mul_sub, mul_add, hx, hy]
    rw [show (4 : ZMod 8) * (2 * wt e (x * s * (y * s))) = 8 * wt e (x * s * (y * s)) by ring,
      show (8 : ZMod 8) = 0 from rfl]
    ring
  | smul c x _ hx =>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul, zero_mul, wt_zero, mul_zero]
    · rwa [one_smul]

/-- **Full Schur square forces even exponents.** If every qubit lies in the support of some
`X`-check and `span {u ∧ v : u, v ∈ C_Z^⊥}` is everything, every transversal
`⊗_q diag(1, ω^{e_q})` preserving the code has `4 e_q = 0`, i.e. `e_q` even. -/
theorem four_mul_eq_zero {Q : CSSCode ι} {e : ι → ZMod 8}
    (hD : ∀ u ∈ Q.C_Z.dual, diagGate e *ᵥ Q.cosetState u ∈ Q.toStabCode.codeSpace)
    (hfull : ∀ x : ι → F2, x ∈ Submodule.span F2 (schurSet Q))
    (hcover : ∀ q, ∃ s ∈ Q.C_X, s q = 1) (q : ι) : 4 * e q = 0 := by
  obtain ⟨s, hs, hsq⟩ := hcover q
  have h := four_mul_wt_mul_of_mem_span hD hs (hfull (Pi.single q 1))
  have hprod : Pi.single q (1 : F2) * s = Pi.single q 1 := by
    funext r
    by_cases hr : r = q
    · subst hr
      simp [hsq]
    · simp [hr]
  rw [hprod] at h
  have hwt : wt e (Pi.single q 1) = e q := by
    simp only [wt]
    rw [Finset.sum_eq_single q]
    · simp [show (1 : F2).val = 1 from rfl]
    · intro r _ hr
      simp [hr, show (0 : F2).val = 0 from rfl]
    · intro h
      exact absurd (Finset.mem_univ q) h
  rwa [hwt] at h

end TwoBlockDiagonalGates
