/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.CharacterSum
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Visibility of binary linear images

A rank-`r` binary map retains `r` independent coordinates under the
uniform distribution. At visibility `0 ≤ a ≤ 1` those coordinates alone
bound the mean of `a ^ weight`. The bound is attained on a coordinate
subspace. The argument is the classical information-set method.
-/

open Finset Module

namespace LinearCode

variable {A : Type} [Fintype A]

open scoped Classical in
/-- Extract an information set by choosing independent coordinate
functionals. Only the upper bound on the size is needed below. -/
theorem information_set {K : Type} [Field K] (C : LinearCode K A) :
    ∃ s : Set A, Fintype.card s ≤ finrank K C ∧
      Function.Injective (fun c : C => (fun i : s => c.val i)) := by
  classical
  let v (i : A) : C →ₗ[K] K := (LinearMap.proj i).comp C.subtype
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K v)
    (Set.empty_subset Set.univ)
  have hc : Fintype.card s ≤ finrank K (C →ₗ[K] K) :=
    LinearIndependent.fintype_card_le_finrank hi
  rw [Module.finrank_linearMap_self] at hc
  refine ⟨s, hc, ?_⟩
  intro x y hxy
  let L : (C →ₗ[K] K) →ₗ[K] K := LinearMap.applyₗ x - LinearMap.applyₗ y
  have hL : Submodule.span K (v '' s) ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun hxy ⟨i, hi⟩))
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hL (hs ⟨i, Set.mem_univ _, rfl⟩)))

private theorem sum_all [DecidableEq A] (a : ℝ) :
    (∑ x : A → F2, a ^ hammingNorm x) = (1 + a) ^ Fintype.card A := by
  let f := fun (_ : A) (b : F2) => if b ≠ 0 then a else 1
  have h₁ (x : A → F2) : a ^ hammingNorm x = ∏ i, f i (x i) := by
    rw [hammingNorm, ← prod_const, prod_filter]
  have h₂ (i : A) : (∑ b, f i b) = 1 + a := by
    rw [show (∑ b, f i b) = f i 0 + f i 1 from Fin.sum_univ_two (f i)]
    simp [f]
  simp only [h₁, ← Fintype.prod_sum f, h₂, prod_const, card_univ]

/-- The weight enumerator at any visibility between zero and one is
largest for a coordinate subspace of the same dimension. -/
theorem sum_visibility (C : LinearCode F2 A) [Fintype C] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ x : C, a ^ hammingNorm x.val) ≤ (1 + a) ^ finrank F2 C := by
  classical
  obtain ⟨s, hc, hi⟩ := C.information_set
  refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right ha) hc)
  rw [← sum_all]
  refine sum_le_sum_of_injOn (fun c : C => (fun i : s => c.val i)) hi.injOn
    (subset_univ _) ?_ (fun _ _ _ => by positivity)
  exact fun c _ => pow_le_pow_of_le_one ha ha'
    (hammingNorm_comp_embedding_le (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ A) c.val)

end LinearCode

/-- A surjective homomorphism pushes the uniform law to the uniform law. -/
theorem AddMonoidHom.sum_pushforward {V W : Type} [AddGroup V] [Fintype V]
    [AddGroup W] [Fintype W] (f : V →+ W) (hf : Function.Surjective f) (g : W → ℝ) :
    Fintype.card W * (∑ x, g (f x)) = Fintype.card V * (∑ y, g y) := by
  have h (y : W) : (∑ x, g (f x)) = ∑ x, g (f x + y) := by
    obtain ⟨z, rfl⟩ := hf y
    simp only [← map_add]
    exact (Equiv.sum_comp (Equiv.addRight z) (fun x => g (f x))).symm
  have h' (x : V) : (∑ y, g (f x + y)) = ∑ y, g y := Equiv.sum_comp (Equiv.addLeft (f x)) g
  calc
    _ = ∑ _ : W, ∑ x, g (f x) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ y, ∑ x, g (f x + y) := sum_congr rfl fun y _ => h y
    _ = _ := by rw [sum_comm]; simp only [h', sum_const, card_univ, nsmul_eq_mul]

namespace LinearMap

variable {A V : Type} [Fintype A] [AddCommGroup V] [Module F2 V] [Fintype V]

/-- A binary linear observation with image dimension at least `k` loses
at least as much visibility as `k` independent bits. -/
theorem sum_visibility (f : V →ₗ[F2] (A → F2)) {k : ℕ} (hk : k ≤ finrank F2 (range f))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ v, a ^ hammingNorm (f v)) ≤ Fintype.card V * ((1 + a) / 2) ^ k := by
  classical
  let C := range f
  have hcard : (Fintype.card C : ℝ) = 2 ^ finrank F2 C := by
    rw [Module.card_eq_pow_finrank (K := F2), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have h := f.rangeRestrict.toAddMonoidHom.sum_pushforward (by
    rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
    (fun w : C => a ^ hammingNorm w.val)
  have ht := LinearCode.sum_visibility C ha ha'
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card C)
  refine h.le.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  rw [hcard, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (by linarith : (1 + a) / 2 ≤ 1) hk) (by positivity))
  rw [← mul_pow, show (2 : ℝ) * ((1 + a) / 2) = 1 + a by ring]

end LinearMap
