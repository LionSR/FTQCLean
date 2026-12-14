/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.KrausMap.KrausFamilyProd
import Mathlib.Basic.Complex.BigOperators

/-!
# Normalization with retained physical outcomes

Reuse QICLean's rectangular Kraus families for an adaptive instrument,
keeping both records. Completeness applies to all original unnormalized
branches, including rejected branches that use a fallback.
-/

open Finset Matrix
open scoped Matrix ComplexOrder

namespace FTQCLean.RecordedKraus

variable {A B C : Type}
variable (K : KrausFamily A B) [Fintype B]

/-- Flatten an adaptive family without forgetting the record on which the
next physical operation depends. Different records may have different
types of hidden Kraus index. -/
abbrev bind (L : K.Index → KrausFamily B C) : KrausFamily A C :=
  ⟨Σ r, (L r).Index, fun rs => (L rs.1).op rs.2 * K.op rs.1⟩

variable [Fintype A] [Fintype C]

/-- The subnormalized postmeasurement operator at a fixed raw outcome. -/
def branch (ρ : Matrix A A ℂ) (r : K.Index) : Matrix B B ℂ :=
  K.op r * ρ * (K.op r)ᴴ

omit [Fintype B] in
theorem branch_posSemidef [Finite B] {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (r : K.Index) :
    (branch K ρ r).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (K.op r)

omit [Fintype B] [Fintype C] in
theorem branch_matrixUnit [DecidableEq A] (i : K.Index) (a a' : A) (b b' : B) :
    branch K (Matrix.single a a' (1 : ℂ)) i b b' = K.op i b a * star (K.op i b' a') := by
  have h := KrausFamily.map_matrixUnit_apply (KrausFamily.single (K.op i)) a a' b b'
  rw [KrausFamily.map_single] at h
  change _ = ∑ _ : Unit, K.op i b a * star (K.op i b' a') at h
  exact h.trans (Fintype.sum_unique (ι := Unit) _)

theorem sum_trace_branch [DecidableEq A] (hK : K.IsTP) (ρ : Matrix A A ℂ) :
    ∑ r, (branch K ρ r).trace = ρ.trace := by
  have ht := KrausFamily.trace_map hK ρ
  rw [KrausFamily.map_apply, Matrix.trace_sum] at ht
  exact ht

theorem sum_re_diagonal_branch [DecidableEq A] (hK : K.IsTP) (ρ : Matrix A A ℂ) :
    ∑ r, ∑ b, (branch K ρ r b b).re = ρ.trace.re := by
  simp only [← Complex.re_sum]
  exact congrArg Complex.re (sum_trace_branch K hK ρ)

omit [Fintype A] in
/-- Adding an individually complete continuation for each true outcome
does not change the first schedule's effect, even if it is subnormalized. -/
theorem bind_effect [DecidableEq B] (L : K.Index → KrausFamily B C)
    (hL : ∀ r, (L r).IsTP) : (bind K L).effect = K.effect := by
  unfold KrausFamily.effect
  change (∑ rs : Σ r, (L r).Index,
    ((L rs.1).op rs.2 * K.op rs.1)ᴴ * ((L rs.1).op rs.2 * K.op rs.1)) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  change (∑ s, ((L r).op s * K.op r)ᴴ * ((L r).op s * K.op r)) = _
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = ∑ s, (K.op r)ᴴ * ((L r).op s)ᴴ * (L r).op s * K.op r := by
      simp only [Matrix.mul_assoc]
    _ = (K.op r)ᴴ * (L r).effect * K.op r := by
      rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp (hL r), Matrix.mul_one]

omit [Fintype A] in
theorem bind_isTP [DecidableEq A] [DecidableEq B] (L : K.Index → KrausFamily B C)
    (hK : K.IsTP) (hL : ∀ r, (L r).IsTP) : (bind K L).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, bind_effect K L hL]
  exact KrausFamily.isTP_iff_effect_eq_one.mp hK

omit [Fintype C] in
theorem bind_branch (L : K.Index → KrausFamily B C)
    (ρ : Matrix A A ℂ) (r : K.Index) (s : (L r).Index) :
    branch (bind K L) ρ ⟨r, s⟩ = branch (L r) (branch K ρ r) s := by
  simp [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Conditional completeness also holds separately for every first outcome.
The incoming branch can have any trace, including zero. -/
theorem bind_sum_trace_given [DecidableEq B] (L : K.Index → KrausFamily B C)
    (hL : ∀ r, (L r).IsTP) (ρ : Matrix A A ℂ) (r : K.Index) :
    ∑ s, (branch (bind K L) ρ ⟨r, s⟩).trace = (branch K ρ r).trace := by
  simp_rw [bind_branch]
  exact sum_trace_branch (L r) (hL r) (branch K ρ r)


section MeasuredSelect

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [DecidableEq X] [DecidableEq Y]

/-- Read the auxiliary basis, keep the outcome, and run the corresponding
physical family on the survivor. In a verifier the rejected outcomes
can select a completely different family, including a prepared spare. -/
def measuredSelect (next : Y → KrausFamily X Z) : KrausFamily (X × Y) Z :=
  bind (KrausFamily.traceRight X Y) next

theorem measuredSelect_isTP (next : Y → KrausFamily X Z) (hn : ∀ y, (next y).IsTP) :
    (measuredSelect next).IsTP :=
  bind_isTP _ _ KrausFamily.isTP_traceRight hn

/-- The survivor's unnormalized input for a particular raw record is
the corresponding matrix block of the joint state, even with coherences
and an entangled live reference in the survivor. -/
theorem traceRight_branch (ρ : Matrix (X × Y) (X × Y) ℂ) (y : Y) (i j : X) :
    branch (KrausFamily.traceRight X Y) ρ y i j = ρ (i, y) (j, y) := by
  simp only [branch, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

omit [Fintype Z] in
theorem measuredSelect_branch (next : Y → KrausFamily X Z)
    (ρ : Matrix (X × Y) (X × Y) ℂ) (y : Y) (s : (next y).Index) :
    branch (measuredSelect next) ρ ⟨y, s⟩ =
      branch (next y) (Matrix.of fun i j => ρ (i, y) (j, y)) s := by
  unfold measuredSelect
  rw [bind_branch]
  congr 1
  ext i j
  exact traceRight_branch ρ y i j

end MeasuredSelect
end FTQCLean.RecordedKraus

