/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Batch
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProgramLine

/-!
# Spread of a parallel group of private computations

A complete failed subcircuit is charged to one row. Unaffected
rows have their exact clean branch matrices, up to the scalars
associated with internal measurements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

namespace Program

variable {L : Layout Q X} {M : Layout Q Y} [Fintype I] [DecidableEq I]
    {P : I → Program G L M} {t n : ℕ} {A : I → Matrix Y X ℂ}
    {F : Matrix (I → Y) (I → X) ℂ}

omit [DecidableEq I] in
theorem count_failed (k : I → ℕ) : (univ.filter fun i => k i ≠ 0).card ≤ ∑ i, k i := by
  calc
    _ = ∑ _i ∈ univ.filter (fun i => k i ≠ 0), 1 := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => k i ≠ 0), k i :=
      Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq I] in
theorem tensor_scale (z : I → ℂ) (A : I → Matrix Y X ℂ) :
    Matrix.piKron (fun i => z i • A i) = (∏ i, z i) • Matrix.piKron A := by
  ext x y
  simp only [Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

namespace Batch

theorem quiet (u : Batch P t) (h : u.program.act 0 F) :
    ∃ B, (∀ i, (P i).act 0 (B i)) ∧ F = Matrix.piKron B := by
  obtain ⟨k, B, hk, hb, rfl⟩ := u.factors h
  have he : ∀ i, k i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      hk.le)
  exact ⟨B, fun i => he i ▸ hb i, rfl⟩

theorem exact_all (u : Batch P t) (h : ∀ i, (P i).Exact (A i)) :
    u.program.Exact (Matrix.piKron A) := by
  intro F hF
  obtain ⟨B, hb, rfl⟩ := u.quiet hF
  rw [show B = A from funext fun i => h i _ (hb i)]

theorem spread (u : Batch P t) (h : ∀ i, (P i).Line (A i)) (hf : u.program.act n F) :
    ∃ (s : Finset I) (B : I → Matrix Y X ℂ) (z : ℂ),
      s.card ≤ n ∧ (∀ i ∉ s, B i = A i) ∧ F = z • Matrix.piKron B := by
  obtain ⟨k, R, hk, hr, rfl⟩ := u.factors hf
  let s := univ.filter fun i => k i ≠ 0
  let B (i : I) := if i ∈ s then R i else A i
  have hv : ∀ i, ∃ z : ℂ, R i = z • B i := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, by rw [show B i = R i from ite_eq_left hi, one_smul]⟩
    have he : k i = 0 := by simpa [s] using hi
    rw [show B i = A i from ite_eq_right hi]
    exact h i _ (he ▸ hr i)
  choose z hz using hv
  refine ⟨s, B, ∏ i, z i, (count_failed k).trans hk.le, fun i hi => ite_eq_right hi, ?_⟩
  exact (congrArg Matrix.piKron (funext hz)).trans (tensor_scale z B)

theorem line_all (u : Batch P t) (h : ∀ i, (P i).Line (A i)) :
    u.program.Line (Matrix.piKron A) := by
  intro F hf
  obtain ⟨s, B, z, hs, he, rfl⟩ := u.spread h hf
  have hz := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  rw [show B = A from funext fun i => he i (by simp [hz])]
  exact ⟨_, rfl⟩

end Batch

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
