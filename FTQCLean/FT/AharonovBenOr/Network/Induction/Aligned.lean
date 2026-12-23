/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Comparison

/-!
# A comparison decoder with a prescribed classical readout

Suppose each correctable column for logical letter a is supported
in the fiber of a. Retain the former decoder's output as a hidden
syndrome, swapping the predicted letter with a fixed reference
letter. This keeps trace preservation on arbitrary input words and
keeps the comparison on all correctable columns.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

section Align

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (K : KrausFamily U V) (f : U → V) (z : V)

def aligned : KrausFamily U V :=
  ⟨K.Index × V, fun i => Matrix.of fun y x =>
    if f x = y then K.op i.1 (Equiv.swap y z i.2) x else 0⟩

omit [Fintype U] [DecidableEq U] in
theorem aligned_support (i : (aligned K f z).Index) (x : U) (y : V)
    (h : (aligned K f z).op i y x ≠ 0) : f x = y := by
  by_contra he
  exact h (ite_eq_right he)

omit [Fintype U] in
theorem aligned_tp (ht : K.IsTP) : (aligned K f z).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext x y
  rw [KrausFamily.effect, Matrix.sum_apply]
  change ∑ i : K.Index × V, _ = _
  rw [Fintype.sum_prod_type]
  by_cases h : f x = f y
  · have hh := congrArg (fun T : Matrix U U ℂ => T x y)
      (KrausFamily.isTP_iff_effect_eq_one.mp ht)
    refine Eq.trans ?_ hh
    rw [KrausFamily.effect, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.swap (f y) z)]
    refine sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply, sum_eq_single (f y)]
    · simp [aligned, h]
    · intro a _ ha
      simp [aligned, ha.symm]
    simp
  rw [Matrix.one_apply_ne (show x ≠ y from fun he => h (congrArg f he))]
  refine sum_eq_zero fun i _ => sum_eq_zero fun t _ => ?_
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : f y = a
  · simp [aligned, ← ha, h]
  simp [aligned, ha]

omit [DecidableEq U] in
theorem aligned_read (i : (aligned K f z).Index) {E : Matrix U V ℂ}
    (he : ∀ x a, E x a ≠ 0 → f x = a)
    (h : ∃ c : ℂ, K.op i.1 * E = c • (1 : Matrix V V ℂ)) :
    ∃ c : ℂ, (aligned K f z).op i * E = c • (1 : Matrix V V ℂ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨if i.2 = z then c else 0, ?_⟩
  ext y a
  by_cases hy : y = a
  · subst y
    have hh : ((aligned K f z).op i * E) a a = (K.op i.1 * E) (Equiv.swap a z i.2) a := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : E x a = 0
      · simp [hx]
      simp [aligned, he x a hx]
    have hs : Equiv.swap a z i.2 = a ↔ i.2 = z := by
      constructor
      · intro h'
        exact (Equiv.swap a z).injective (h'.trans (Equiv.swap_apply_right a z).symm)
      intro h'
      rw [h', Equiv.swap_apply_right]
    rw [hh, hc, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.one_apply_eq]
    by_cases hi : i.2 = z
    · simp [hi]
    simp [hi, mt hs.mp hi]
  rw [Matrix.smul_apply, Matrix.one_apply_ne hy, smul_zero, Matrix.mul_apply]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : E x a = 0
  · simp [hx]
  simp [aligned, he x a hx, Ne.symm hy]

end Align

end

end FTQCLean.AharonovBenOr.LevelReduction
