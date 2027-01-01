/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewNoise
import FTQCLean.FT.Generic.Kit.Base
import FTQCLean.FT.Tower.CSS.Circuits.BornBridge

/-!
# The outcome distribution of a noisy circuit as a sum over paths

A realization of a noisy circuit (`CMCircuit.ViewLocalRealization`) without environment, started in
`|0…0⟩`, whose classical memory is a record with one bit for every location. Suppose that every
location acts, on a pure state `W` of the systems and for a record `r`, as a sum over one bit `b`
of pure states, and that the record and the state after the location are functions of the bits of
the locations so far. Then the outcome distribution of the realization is the sum over all bits of
the squared norms of the final states with the given outcome (`Kit.out_eq_sum_paths`). The later
locations may depend on the record.

## Main statements

* `Kit.step_sum`: an instrument acts on a mixture term by term.
* `Kit.out_eq_sum_paths`: **the outcome distribution as a sum over paths.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip

namespace Kit

/-- **An instrument acts on a mixture term by term**: if the state is, up to a factor, the sum of
the terms `V ω` with the memories `r ω`, so is the state after the instrument. -/
theorem step_sum {X M Ω : Type} [Fintype X] [Fintype M] [DecidableEq M] [Fintype Ω]
    (F : CKFam X M) (c : ℂ) (ρ : M → Matrix X X ℂ) (r : Ω → M) (V : Ω → Matrix X X ℂ)
    (h : ∀ m, c • ρ m = ∑ ω, if r ω = m then V ω else 0) (m' : M) :
    c • F.step ρ m' = ∑ ω, ∑ k, if F.nxt (r ω) k = m' then
      (F.fam (r ω)).op k * V ω * ((F.fam (r ω)).op k)ᴴ else 0 := by
  have h1 : ∀ m k, c • (if F.nxt m k = m' then (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ else 0) =
      ∑ ω, if r ω = m then (if F.nxt m k = m' then
        (F.fam m).op k * V ω * ((F.fam m).op k)ᴴ else 0) else 0 := by
    intro m k
    split_ifs with hk
    · rw [← Matrix.smul_mul, ← Matrix.mul_smul, h, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    · simp
  rw [CKFam.step, Finset.smul_sum]
  simp only [Finset.smul_sum, h1]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (r ω) (fun m _ hm => ?_) fun hm => absurd (mem_univ _) hm]
  · simp
  · simp [Ne.symm hm]

section Paths

variable {A : Alphabet F2} {n : ℕ} {V L Out : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L] {C : ACircuit A n V (L → Bool) Out} {Φ : Finset (Fin (n + 2))}
  (R : C.cm.ViewLocalRealization C.blk Unit Φ)

/-- The pure state `v` of the systems, next to the trivial environment. -/
noncomputable def pureSt (v : (V → F2) → ℂ) :
    Matrix ((V → F2) × (V → Unit)) ((V → F2) × (V → Unit)) ℂ :=
  vecMulVec v (star v) ⊗ₖ 1

/-- An operator on the systems acts on a pure state of them. -/
theorem conj_pureSt (K : Matrix (V → F2) (V → F2) ℂ) (v : (V → F2) → ℂ) :
    (K ⊗ₖ (1 : Matrix (V → Unit) (V → Unit) ℂ)) * pureSt v * (K ⊗ₖ 1)ᴴ = pureSt (K *ᵥ v) := by
  rw [pureSt, pureSt, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, mul_vecMulVec, vecMulVec_mul,
    star_mulVec]

theorem trace_pureSt (v : (V → F2) → ℂ) : (pureSt v).trace = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [pureSt, trace_kronecker, trace_one, trace_vecMulVec, dotProduct]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {lab : Fin (n + 2) → L} {r : ℕ → (L → Bool) → L → Bool}
  {W : ℕ → (L → Bool) → (V → F2) → ℂ}

/-- The state of a noisy circuit after `t` locations, for every record. -/
noncomputable def recSt (t : ℕ) :
    (L → Bool) → Matrix ((V → F2) × (V → Unit)) ((V → F2) × (V → Unit)) ℂ :=
  R.toRealization.state t

theorem recSt_zero (hin : C.input = Pi.single 0 1) (hm0 : C.m0 = 0) (henv : R.env = 1) :
    recSt R 0 = Function.update (fun _ : L → Bool => 0) (0 : L → Bool)
      (pureSt (Pi.single 0 1)) := by
  have h : recSt R 0 = Function.update (fun _ : L → Bool => 0) C.m0
      (vecMulVec C.input (star C.input) ⊗ₖ R.env) :=
    CKFam.step_one (M := L → Bool) (Function.update _ _ _)
  rw [h, hin, hm0, henv]
  rfl

theorem recSt_succ {t : ℕ} (ht : t < n + 2) :
    recSt R (t + 1) = (R.loc ⟨t, ht⟩).step (recSt R t) := by
  refine (R.toRealization.state_succ t).trans ?_
  have h4 : R.toRealization.locN t = R.loc ⟨t, ht⟩ := dite_eq_left ht
  rw [h4]
  rfl

/-- **The state of a noisy circuit as a sum over paths**: after `t` locations it is, up to the
number of the bits that have not been used, the sum over all bits `ω` of the states `W t ω` with
the records `r t ω`. -/
theorem smul_recSt (hin : C.input = Pi.single 0 1) (hm0 : C.m0 = 0)
    (henv : R.env = 1) (hcard : Fintype.card L = n + 2) (hr0 : ∀ ω, r 0 ω = 0)
    (hW0 : ∀ ω, W 0 ω = Pi.single 0 1)
    (hstep : ∀ (j : Fin (n + 2)) ω m, (∑ k, if C.prog.upd j (r j ω)
        (A.vis _ (R.outc j (C.cm.gate j (r j ω)) k)) = m then
          R.op j (C.cm.gate j (r j ω)) k * pureSt (W j ω) * (R.op j (C.cm.gate j (r j ω)) k)ᴴ
        else 0) =
      ∑ b, if r (j + 1) (Function.update ω (lab j) b) = m then
        pureSt (W (j + 1) (Function.update ω (lab j) b)) else 0) :
    ∀ t ≤ n + 2, ∀ m : L → Bool, (2 : ℂ) ^ (n + 2 - t) • recSt R t m =
      ∑ ω, if r t ω = m then pureSt (W t ω) else 0
  | 0, _, m => by
    have h0 := recSt_zero R hin hm0 henv
    simp only [hr0, hW0, h0, Function.update_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, hcard, Nat.sub_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm)]
  | t + 1, ht, m => by
    have ih := smul_recSt hin hm0 henv hcard hr0 hW0 hstep t
      (Nat.le_of_succ_le ht)
    refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
    have h3 : (2 : ℂ) * 2 ^ (n + 2 - (t + 1)) = 2 ^ (n + 2 - t) := by
      rw [← pow_succ']
      congr 1
      omega
    simp only
    rw [smul_smul, h3, recSt_succ R ht, step_sum _ _ _ _ _ ih m]
    have h5 := CSSTower.sum_flip (lab ⟨t, ht⟩) (fun ω b =>
      if r (t + 1) (Function.update ω (lab ⟨t, ht⟩) b) = m then
        pureSt (W (t + 1) (Function.update ω (lab ⟨t, ht⟩) b)) else 0)
      fun ω c b => by simp only [Function.update_idem]
    simp only [Function.update_eq_self] at h5
    rw [h5]
    exact Finset.sum_congr rfl fun ω _ => hstep ⟨t, ht⟩ ω m

/-- **The outcome distribution of a noisy circuit as a sum over paths**: the probability of the
outcome `o` is the sum of the squared norms of the final states `W (n + 2) ω` over the bits `ω`
whose record is read out as `o`. -/
theorem out_eq_sum_paths [DecidableEq Out] {rd : (L → Bool) → Out}
    (hread : C.read = fun m _ => rd m) (hin : C.input = Pi.single 0 1) (hm0 : C.m0 = 0)
    (henv : R.env = 1) (hcard : Fintype.card L = n + 2) (hr0 : ∀ ω, r 0 ω = 0)
    (hW0 : ∀ ω, W 0 ω = Pi.single 0 1)
    (hstep : ∀ (j : Fin (n + 2)) ω m, (∑ k, if C.prog.upd j (r j ω)
        (A.vis _ (R.outc j (C.cm.gate j (r j ω)) k)) = m then
          R.op j (C.cm.gate j (r j ω)) k * pureSt (W j ω) * (R.op j (C.cm.gate j (r j ω)) k)ᴴ
        else 0) =
      ∑ b, if r (j + 1) (Function.update ω (lab j) b) = m then
        pureSt (W (j + 1) (Function.update ω (lab j) b)) else 0) (o : Out) :
    R.toViewRealization.out o =
      ∑ ω, if rd (r (n + 2) ω) = o then ∑ x, ‖W (n + 2) ω x‖ ^ 2 else 0 := by
  have h1 : R.toViewRealization.out o = ∑ m : L → Bool, ∑ x with rd m = o,
      ∑ e, (recSt R (n + 2) m (x, e) (x, e)).re := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr (Finset.filter_congr fun x _ => ?_)
      fun _ _ => rfl
    change C.read m _ = o ↔ _
    rw [hread]
  have h3 : ∀ m, recSt R (n + 2) m =
      ∑ ω, if r (n + 2) ω = m then pureSt (W (n + 2) ω) else 0 := fun m => by
    have h4 := smul_recSt R hin hm0 henv hcard hr0 hW0 hstep _ le_rfl m
    rwa [Nat.sub_self, pow_zero, one_smul] at h4
  have h5 : ∀ m : L → Bool, (∑ x with rd m = o,
      ∑ e, (recSt R (n + 2) m (x, e) (x, e)).re) =
        ∑ ω, if r (n + 2) ω = m then
          (if rd m = o then ∑ x, ‖W (n + 2) ω x‖ ^ 2 else 0) else 0 := by
    intro m
    by_cases hm : rd m = o
    · have h6 : ∑ x, ∑ e, (recSt R (n + 2) m (x, e) (x, e)).re =
          (recSt R (n + 2) m).trace.re := by
        rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
        rfl
      simp only [hm, Finset.filter_true, ↓reduceIte]
      rw [h6, h3, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs
      · rw [trace_pureSt, Complex.ofReal_re]
      · simp
    · simp [hm]
  rw [h1, Finset.sum_congr rfl fun m _ => h5 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

end Paths

end Kit

end HilbertMB
