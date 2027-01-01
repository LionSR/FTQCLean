/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.BinaryPlane

/-!
# One or two parity checks with prescribed supports

Express all shortened ranks directly as support tests, retaining the
symmetric difference term from cancellation between the two checks.
-/

open Module Finset

variable {ι : Type*} [Fintype ι]

@[simp] theorem StabCode.stabilizerCount_univ (S : StabCode ι) :
    S.stabilizerCount univ = S.rank := by
  rw [StabCode.stabilizerCount, coe_univ, Symp.supported_univ, inf_top_eq]
  rfl

namespace CSSCode

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem mem_parity {A E : Finset ι} :
    F2.indicator A ∈ LinearCode.supported E ↔ A ⊆ E := by
  rw [LinearCode.mem_supported]
  constructor
  · intro h i hi
    by_contra h'
    simpa [F2.indicator, hi] using h i h'
  intro h i hi
  exact ite_eq_right (fun h' => hi (h h'))

/-- One Z parity constraint. -/
noncomputable def oneCheck (A : Finset ι) : StabCode ι :=
  (zType (LinearCode.dual (Submodule.span F2 {F2.indicator A}))).toStabCode

theorem stabilizerCount_oneCheck {A : Finset ι} (hA : A.Nonempty) (E : Finset ι) :
    (oneCheck A).stabilizerCount E = if A ⊆ E then 1 else 0 := by
  have hn : F2.indicator A ≠ 0 := by
    obtain ⟨i, hi⟩ := hA
    intro h
    simpa [F2.indicator, hi] using congrFun h i
  rw [oneCheck, stabilizerCount_zType, LinearCode.dual_dual]
  split
  next h =>
    rw [inf_eq_left.mpr (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (mem_parity.mpr h)))]
    exact finrank_span_singleton hn
  next h =>
    rw [inf_comm, (Submodule.disjoint_span_singleton' hn |>.mpr
      (mt mem_parity.mp h)).eq_bot, finrank_bot]

theorem rank_oneCheck {A : Finset ι} (hA : A.Nonempty) : (oneCheck A).rank = 1 := by
  rw [← StabCode.stabilizerCount_univ, stabilizerCount_oneCheck hA, ite_eq_left (subset_univ _)]

/-- The two generator rows of a binary parity-check matrix. -/
def checkPair (A B : Finset ι) : F2 × F2 →ₗ[F2] (ι → F2) where
  toFun x i := x.1 * F2.indicator A i + x.2 * F2.indicator B i
  map_add' x y := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' r x := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

omit [Fintype ι] in
theorem checkPair_injective {A B : Finset ι} (ha : (A \ B).Nonempty)
    (hb : (B \ A).Nonempty) : Function.Injective (checkPair A B) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
  intro x y h
  exact Prod.ext (by simpa [checkPair, F2.indicator, hi, hi'] using congrFun h i)
    (by simpa [checkPair, F2.indicator, hj, hj'] using congrFun h j)

/-- A Z-type code with two prescribed checks. -/
noncomputable def twoChecks (A B : Finset ι) : StabCode ι :=
  (zType (LinearCode.dual (checkPair A B).range)).toStabCode

theorem stabilizerCount_twoChecks {A B : Finset ι} (ha : (A \ B).Nonempty)
    (hb : (B \ A).Nonempty) (E : Finset ι) :
    (twoChecks A B).stabilizerCount E + (if A ∪ B ⊆ E then 1 else 0) =
      (if A ⊆ E then 1 else 0) + (if B ⊆ E then 1 else 0) +
        (if symmDiff A B ⊆ E then 1 else 0) := by
  have h₁ : checkPair A B (1, 0) = F2.indicator A := by ext; simp [checkPair]
  have h₂ : checkPair A B (0, 1) = F2.indicator B := by ext; simp [checkPair]
  have h₃ : checkPair A B (1, 1) = F2.indicator (symmDiff A B) := by
    ext i
    by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;>
      simp [checkPair, F2.indicator, mem_symmDiff, hi, hj, F2.add_self]
  simpa only [h₁, h₂, h₃, mem_parity, union_subset_iff, twoChecks] using
    stabilizerCount_plane (checkPair_injective ha hb) E

theorem rank_twoChecks {A B : Finset ι} (ha : (A \ B).Nonempty)
    (hb : (B \ A).Nonempty) : (twoChecks A B).rank = 2 := by
  simpa using stabilizerCount_twoChecks ha hb univ

end CSSCode
