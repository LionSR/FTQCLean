/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.CharacterSum

/-!
# Nonnegative binary character sums span

If a subset of the binary cube contains the origin, the masks on which
its Fourier transform is nonnegative span the entire cube. More
precisely, outside any prescribed proper subspace at least one such
mask exists. The elementary argument uses the two character sums over
a linear subspace and over the cube. A use below is choosing generators
of bounded weight.
-/

open Finset

namespace F2

variable {ι : Type*} [Fintype ι]

/-- Unnormalized binary Fourier transform of a set. -/
def spectrum (T : Finset (ι → F2)) (a : ι → F2) : ℤ :=
  ∑ x ∈ T, (-1 : ℤ) ^ (a ⬝ᵥ x).val

/-- Outside any proper subspace, at least one character sum is
nonnegative. No assumption of linearity on `T`. -/
theorem exists_nonneg_spectrum {T : Finset (ι → F2)} (hT : 0 ∈ T)
    {D : Submodule F2 (ι → F2)} (hD : D ≠ ⊤) :
    ∃ a ∉ D, 0 ≤ spectrum T a := by
  classical
  have htotal : ∑ a, spectrum T a = 2 ^ Fintype.card ι := by
    unfold spectrum
    rw [sum_comm]
    simp_rw [sum_neg_one_pow_dotProduct]
    simp [hT]
  have hle : ∑ a with a ∈ D, spectrum T a ≤ (2 : ℤ) ^ Fintype.card ι := by
    unfold spectrum
    rw [sum_comm]
    calc ∑ x ∈ T, ∑ a with a ∈ D, (-1 : ℤ) ^ (a ⬝ᵥ x).val
        ≤ ∑ x : ι → F2, ∑ a with a ∈ D, (-1 : ℤ) ^ (a ⬝ᵥ x).val := by
          refine sum_le_univ_sum_of_nonneg fun x => ?_
          rw [LinearCode.sum_neg_one_pow_dotProduct]
          split <;> simp
      _ = (2 : ℤ) ^ Fintype.card ι := by
        rw [sum_comm, sum_eq_single 0]
        · simp [ZMod.card, F2]
        · intro a _ ha
          refine (sum_congr rfl (fun x _ => ?_)).trans
            ((sum_neg_one_pow_dotProduct (R := ℤ) a).trans (ite_eq_right ha))
          rw [dotProduct_comm]
        · simp
  by_contra! h
  have hne : (univ.filter (fun a => a ∉ D)).Nonempty := by
    by_contra he
    exact hD (eq_top_iff.mpr fun a _ =>
      by_contra fun ha => he ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩)
  have hneg : ∑ a with a ∉ D, spectrum T a < 0 :=
    (sum_lt_sum_of_nonempty hne (g := fun _ => (0 : ℤ))
      fun a ha => h a (mem_filter.mp ha).2).trans_eq (sum_const_zero)
  have hall := sum_filter_add_sum_filter_not univ (· ∈ D) (spectrum T)
  omega

/-- **The nonnegative spectrum spans the whole cube.** -/
theorem span_nonneg_spectrum {T : Finset (ι → F2)} (hT : 0 ∈ T) :
    Submodule.span F2 {a | 0 ≤ spectrum T a} = ⊤ := by
  by_contra h
  obtain ⟨a, ha, hs⟩ := exists_nonneg_spectrum hT h
  exact ha (Submodule.subset_span hs)

end F2
