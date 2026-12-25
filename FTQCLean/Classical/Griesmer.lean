/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Binary.F2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Griesmer bound

A binary linear code of dimension `k` whose nonzero codewords all have weight at least `d` has
length

`n ≥ ∑_{i < k} ⌈d / 2^i⌉`

(`Griesmer.sum_le_card`). This sharpens the Singleton-type bound `n ≥ d + k - 1`, and is met by
the simplex codes (`d = 2^{k-1}`, `n = 2^k - 1`).

**Proof.** Take a nonzero codeword `c` of minimum weight `w ≥ d` and support `D`, and let the
*residual code* be the image of `C` under zeroing the coordinates in `D` (`Griesmer.mask`).

* Only `0` and `c` are killed: a codeword supported in `D` has weight `≥ w = |D|`, so its support
  is `D` and it equals `c`. The residual code has dimension at least `k - 1`.
* For `x ∈ C` with nonzero residue `y`, both `x` and `x + c` are nonzero codewords. On `D` they
  split the `w` positions between them, outside `D` both agree with `y`, so
  `2 w ≤ wt x + wt (x + c) = w + 2 wt y` and `wt y ≥ ⌈w / 2⌉ ≥ ⌈d / 2⌉`.

The residual code lives on the `n - w` coordinates outside `D`, and induction on `k` with
`⌈⌈d / 2⌉ / 2^i⌉ = ⌈d / 2^{i+1}⌉` gives the bound.

## References

* J. H. Griesmer, *A bound for error-correcting codes*, IBM J. Res. Dev. 4, 532 (1960).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 17 §5.
-/

open Finset Module

namespace Griesmer

/-- The Griesmer function, `g 0 d = 0` and `g (k + 1) d = d + g k ⌈d / 2⌉`. -/
def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => d + g k ((d + 1) / 2)

theorem g_mono : ∀ k, Monotone (g k)
  | 0 => fun _ _ _ => le_rfl
  | k + 1 => fun a b h => by
    simp only [g]
    exact add_le_add h (g_mono k (Nat.div_le_div_right (by omega)))

/-- `⌈⌈d / 2⌉ / 2^i⌉ = ⌈d / 2^{i+1}⌉`. -/
theorem ceil_half (d i : ℕ) :
    ((d + 1) / 2 + 2 ^ i - 1) / 2 ^ i = (d + 2 ^ (i + 1) - 1) / 2 ^ (i + 1) := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h : (d + 1) / 2 + 2 ^ i - 1 = (d + 2 ^ (i + 1) - 1) / 2 := by
    rw [pow_succ]; omega
  rw [h, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- `g k d = ∑_{i < k} ⌈d / 2^i⌉`. -/
theorem g_eq_sum : ∀ k d, g k d = ∑ i ∈ range k, (d + 2 ^ i - 1) / 2 ^ i
  | 0, d => by simp [g]
  | k + 1, d => by
    rw [g, g_eq_sum k, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.div_one, Nat.add_sub_cancel]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ceil_half d i

variable {ι : Type*} [Fintype ι]

/-- Zero the coordinates in `D`. -/
def mask [DecidableEq ι] (D : Finset ι) : (ι → F2) →ₗ[F2] (ι → F2) where
  toFun x i := if i ∈ D then 0 else x i
  map_add' x y := by ext i; by_cases h : i ∈ D <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ D <;> simp [h]

omit [Fintype ι] in
theorem mask_apply [DecidableEq ι] (D : Finset ι) (x : ι → F2) (i : ι) :
    mask D x i = if i ∈ D then 0 else x i := rfl

omit [Fintype ι] in
theorem ne_zero_iff_eq_one (u : F2) : u ≠ 0 ↔ u = 1 := by revert u; decide

/-- Split the weight into the part inside `D` and the part outside. -/
theorem hammingNorm_split [DecidableEq ι] (D : Finset ι) (z : ι → F2) :
    hammingNorm z = #{i ∈ D | z i ≠ 0} + #{i | i ∉ D ∧ z i ≠ 0} := by
  rw [hammingNorm, ← Finset.card_filter_add_card_filter_not (s := {i | z i ≠ 0}) (· ∈ D)]
  congr 1
  · congr 1; ext i; simp [and_comm]
  · congr 1; ext i; simp [and_comm]

/-- Residues of codewords other than `0, c` have weight at least `⌈w / 2⌉`. -/
theorem le_two_mul_hammingNorm_mask [DecidableEq ι] {c x : ι → F2} {w : ℕ} (D : Finset ι)
    (hDc : ∀ i, i ∈ D ↔ c i ≠ 0) (hD : #D = w)
    (hx : w ≤ hammingNorm x) (hxc : w ≤ hammingNorm (x + c)) :
    w ≤ 2 * hammingNorm (mask D x) := by
  have hy := hammingNorm_split D (mask D x)
  have hyD : #{i ∈ D | mask D x i ≠ 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    simp [mask_apply, hi]
  have hout : ∀ z : ι → F2, (∀ i, i ∉ D → z i = x i) →
      #{i | i ∉ D ∧ z i ≠ 0} = hammingNorm (mask D x) := by
    intro z hz
    rw [hy, hyD, zero_add]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, by simpa [hi, hz i hi, mask_apply] using h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, by simpa [hi, hz i hi, mask_apply] using h⟩
  have hc0 : ∀ i, i ∉ D → c i = 0 := by
    intro i hi; by_contra h; exact hi ((hDc i).2 h)
  have h1 := hammingNorm_split D x
  have h2 := hammingNorm_split D (x + c)
  rw [hout x fun _ _ => rfl] at h1
  rw [hout (x + c) fun i hi => by simp [hc0 i hi]] at h2
  have hin : #{i ∈ D | x i ≠ 0} + #{i ∈ D | (x + c) i ≠ 0} = w := by
    rw [← hD, ← Finset.card_filter_add_card_filter_not (s := D) (fun i => x i ≠ 0)]
    congr 1
    congr 1; ext i
    simp only [Finset.mem_filter, Pi.add_apply, not_not]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have hi := (hDc i).1 hi
      rw [ne_zero_iff_eq_one] at hi
      rw [hi] at h
      revert h; generalize x i = u; revert u; decide
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have hi := (hDc i).1 hi
      rw [ne_zero_iff_eq_one] at hi
      rw [hi, h]; decide
  omega

/-- The Griesmer bound for codes supported on `S`. -/
theorem le_card_aux : ∀ (k : ℕ) (C : LinearCode F2 ι) (S : Finset ι) (d : ℕ),
    k ≤ finrank F2 C → (∀ x ∈ C, ∀ i ∉ S, x i = 0) → (∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) →
      g k d ≤ #S
  | 0, _, _, _, _, _, _ => by simp [g]
  | k + 1, C, S, d, hk, hS, hd => by
    classical
    have hne : C ≠ ⊥ := by
      rintro rfl
      simp at hk
    obtain ⟨x₀, hx₀C, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c, hcmem, hmin⟩ := Finset.exists_min_image
      ({x | x ∈ C ∧ x ≠ 0} : Finset (ι → F2)) hammingNorm ⟨x₀, by simp [hx₀C, hx₀]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcmem hmin
    obtain ⟨hcC, hc0⟩ := hcmem
    set w := hammingNorm c
    set D : Finset ι := {i | c i ≠ 0}
    have hDw : #D = w := rfl
    have hDS : D ⊆ S := by
      intro i hi
      by_contra h
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi (hS c hcC i h)
    set C' := C.map (mask D)
    -- the residual code lives on `S \ D`
    have hS' : ∀ y ∈ C', ∀ i ∉ S \ D, y i = 0 := by
      rintro y ⟨x, hx, rfl⟩ i hi
      simp only [mask_apply]
      split_ifs with hiD
      · rfl
      · exact hS x hx i (fun h => hi (Finset.mem_sdiff.2 ⟨h, hiD⟩))
    have hres : ∀ x ∈ C, x ≠ 0 → x ≠ c → w ≤ 2 * hammingNorm (mask D x) := fun x hx hx0 hxc =>
      le_two_mul_hammingNorm_mask D (fun i => by simp [D]) hDw (hmin x ⟨hx, hx0⟩)
        (hmin (x + c) ⟨C.add_mem hx hcC, fun h =>
          hxc (add_right_cancel (h.trans (F2.vec_add_self c).symm))⟩)
    have hdw : d ≤ w := hd c hcC hc0
    -- its distance is at least `⌈d / 2⌉`
    have hd' : ∀ y ∈ C', y ≠ 0 → (d + 1) / 2 ≤ hammingNorm y := by
      rintro y ⟨x, hx, rfl⟩ hy
      have := hres x hx (by rintro rfl; exact hy (map_zero _)) (by
        rintro rfl
        refine hy (funext fun i => ?_)
        simp +contextual [mask_apply, D])
      omega
    -- its dimension is at least `k`, since only `0` and `c` have residue `0`
    have hk' : k ≤ finrank F2 C' := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ((mask D).domRestrict C)
      rw [LinearMap.range_domRestrict] at hrn
      change finrank F2 C' + _ = _ at hrn
      have hker : LinearMap.ker ((mask D).domRestrict C) ≤ Submodule.span F2 {⟨c, hcC⟩} := by
        rintro ⟨x, hx⟩ hxk
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hxk
        rw [Submodule.mem_span_singleton]
        by_contra! h
        have := hres x hx (by rintro rfl; exact h 0 (by simp; rfl))
          (by rintro rfl; exact h 1 (one_smul _ _))
        rw [hxk, hammingNorm_zero] at this
        exact hc0 (hammingNorm_eq_zero.1 (by omega))
      have h1 := Submodule.finrank_mono hker
      have h2 := finrank_span_le_card (R := F2) ({⟨c, hcC⟩} : Set C)
      simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
      omega
    have ih := le_card_aux k C' (S \ D) ((d + 1) / 2) hk' hS' hd'
    rw [Finset.card_sdiff_of_subset hDS] at ih
    have := Finset.card_le_card hDS
    simp only [g]
    omega

/-- **Griesmer bound.** A binary linear code of dimension `k` whose nonzero codewords have weight
at least `d` has length at least `∑_{i < k} ⌈d / 2^i⌉`. -/
theorem sum_le_card (C : LinearCode F2 ι) {d : ℕ} (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    ∑ i ∈ range (finrank F2 C), (d + 2 ^ i - 1) / 2 ^ i ≤ Fintype.card ι := by
  rw [← g_eq_sum]
  exact le_card_aux _ C univ d le_rfl (fun _ _ i hi => absurd (Finset.mem_univ i) hi) hd

end Griesmer
