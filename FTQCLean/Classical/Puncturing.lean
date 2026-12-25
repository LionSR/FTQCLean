/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Robustness

/-!
# Punctured codes and local correction of tensor arrays

The code `C ≤ K^ι` **punctured** to `T ⊆ ι` is the image `C|_T` of `C` under restriction. This
file proves the local step of the Leverrier–Zémor distance argument: an array whose columns
(indexed by `T₂`) are close to `C₁` and whose rows (indexed by `T₁`) are close to `C₂` is close
to `C₁ ⊗ C₂`, provided the punctured dual tensor code `C₁|_{T₁} ⊞ C₂|_{T₂}` is robust.

## Main results

* `LinearCode.hammingNorm_eq_restrict_add`: weight splits along `T` and its complement.
* `LinearCode.le_hammingNorm_puncture`: puncturing `p` positions lowers the distance by at most
  `p`.
* `LinearCode.exists_section`: a linear lift from `C|_T` back into `C`.
* `LinearCode.exists_lift_productCode`: every word of `C₁|_{T₁} ⊗ C₂|_{T₂}` is the restriction of
  a word of `C₁ ⊗ C₂`.
* `LinearCode.exists_close_of_puncture`: the local correction step (end of the proof of
  Theorem 1 in Leverrier–Zémor).

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Definition 8
  and §4.2.
-/

open Finset

namespace LinearCode

variable {K ι ι₁ ι₂ : Type*} [Field K]

/-- Restriction of words to the subset `T`. -/
def restrictWord (T : Finset ι) : (ι → K) →ₗ[K] (T → K) where
  toFun y i := y i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictWord_apply (T : Finset ι) (y : ι → K) (i : T) : restrictWord T y i = y i := rfl

/-- The code `C` punctured to `T`. -/
def puncture (C : LinearCode K ι) (T : Finset ι) : LinearCode K T := C.map (restrictWord T)

theorem restrict_mem_puncture {C : LinearCode K ι} {y : ι → K} (hy : y ∈ C) (T : Finset ι) :
    restrictWord T y ∈ C.puncture T :=
  Submodule.mem_map_of_mem hy

/-! ### Weights under restriction -/

section Weight

variable [Fintype ι] [DecidableEq ι] [DecidableEq K]

/-- The weight of a word is the weight on `T` plus the weight on `Tᶜ`. -/
theorem hammingNorm_eq_restrict_add (T : Finset ι) (y : ι → K) :
    hammingNorm y = hammingNorm (restrictWord T y) + hammingNorm (restrictWord Tᶜ y) := by
  have key : ∀ T : Finset ι,
      hammingNorm (restrictWord T y) = ∑ i ∈ T, if y i ≠ 0 then 1 else 0 := by
    intro T
    unfold hammingNorm
    rw [Finset.card_filter]
    exact Finset.sum_coe_sort T (fun i => if y i ≠ 0 then 1 else 0)
  rw [key, key, Finset.sum_add_sum_compl]
  unfold hammingNorm
  rw [Finset.card_filter]

theorem hammingNorm_le_restrict_add (T : Finset ι) (y : ι → K) :
    hammingNorm y ≤ hammingNorm (restrictWord T y) + Tᶜ.card := by
  rw [hammingNorm_eq_restrict_add T y]
  have := hammingNorm_le_card_fintype (x := restrictWord Tᶜ y)
  rw [Fintype.card_coe] at this
  omega

omit [DecidableEq ι] in
theorem hammingNorm_restrict_le (T : Finset ι) (y : ι → K) :
    hammingNorm (restrictWord T y) ≤ hammingNorm y := by
  classical
  rw [hammingNorm_eq_restrict_add T y]
  omega

/-- **Distance of a punctured code**: removing `|Tᶜ|` positions lowers the distance by at most
`|Tᶜ|`. -/
theorem le_hammingNorm_puncture {C : LinearCode K ι} {d : ℕ}
    (hC : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (T : Finset ι) :
    ∀ y ∈ C.puncture T, y ≠ 0 → d - Tᶜ.card ≤ hammingNorm y := by
  intro y hy hy0
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hy0 (map_zero _)
  have := hC x hx hx0
  have := hammingNorm_le_restrict_add T x
  omega

end Weight

/-! ### Lifting from punctured codes -/

/-- A linear map from `K^T` to `K^ι` sending every word of `C|_T` to a word of `C` restricting to
it. -/
theorem exists_section (C : LinearCode K ι) (T : Finset ι) :
    ∃ σ : (T → K) →ₗ[K] (ι → K), ∀ y ∈ C.puncture T, σ y ∈ C ∧ restrictWord T (σ y) = y := by
  let f : C →ₗ[K] C.puncture T :=
    (restrictWord T).restrict (fun x hx => Submodule.mem_map_of_mem hx)
  have hf : LinearMap.range f = ⊤ := by
    refine eq_top_iff.2 fun ⟨y, hy⟩ _ => ?_
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f hf
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (C.puncture T)
  refine ⟨C.subtype ∘ₗ g ∘ₗ Submodule.projectionOnto _ Q hQ, fun y hy => ?_⟩
  have hp : Submodule.projectionOnto _ Q hQ y = ⟨y, hy⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨y, hy⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, hp, Submodule.coe_subtype]
  refine ⟨(g ⟨y, hy⟩).property, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)
  exact this

/-- A linear map out of `K^κ` evaluated through its values on basis vectors. -/
theorem linearMap_apply_eq_sum' {κ : Type*} [Fintype κ] [DecidableEq κ]
    (lam : (κ → K) →ₗ[K] (ι → K)) (y : κ → K) (i : ι) :
    lam y i = ∑ k, y k * lam (Pi.single k 1) i := by
  conv_lhs => rw [show y = ∑ k, y k • Pi.single k 1 from by
    funext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [Finset.sum_apply]

/-- **Lifting tensor codewords**: every word of `C₁|_{T₁} ⊗ C₂|_{T₂}` is the restriction of a
word of `C₁ ⊗ C₂`. -/
theorem exists_lift_productCode {C₁ : LinearCode K ι₁}
    {C₂ : LinearCode K ι₂} {T₁ : Finset ι₁} {T₂ : Finset ι₂} {c' : T₁ × T₂ → K}
    (hc' : c' ∈ productCode (C₁.puncture T₁) (C₂.puncture T₂)) :
    ∃ c ∈ productCode C₁ C₂, ∀ i : T₁, ∀ j : T₂, c (i, j) = c' (i, j) := by
  classical
  obtain ⟨σ₁, hσ₁⟩ := exists_section C₁ T₁
  obtain ⟨σ₂, hσ₂⟩ := exists_section C₂ T₂
  let q : T₁ × ι₂ → K := fun ij => σ₂ (row c' ij.1) ij.2
  let c : ι₁ × ι₂ → K := fun ij => σ₁ (col q ij.2) ij.1
  have hqcol : ∀ j, col q j ∈ C₁.puncture T₁ := by
    intro j
    have : col q j = ∑ j', σ₂ (Pi.single j' 1) j • col c' j' := by
      funext i
      simp only [col, q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [linearMap_apply_eq_sum']
      exact Finset.sum_congr rfl fun j' _ => by simp only [row]; ring
    rw [this]
    exact Submodule.sum_mem _ fun j' _ => Submodule.smul_mem _ _ (hc'.2 j')
  refine ⟨c, ⟨fun i => ?_, fun j => (hσ₁ _ (hqcol j)).1⟩, fun i j => ?_⟩
  · have : row c i = ∑ i', σ₁ (Pi.single i' 1) i • row q i' := by
      funext j
      simp only [row, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [linearMap_apply_eq_sum']
      exact Finset.sum_congr rfl fun i' _ => by simp only [col]; ring
    rw [this]
    exact C₂.sum_mem fun i' _ => C₂.smul_mem _ (hσ₂ _ (hc'.1 i')).1
  · have h1 := congrFun (hσ₁ _ (hqcol j)).2 i
    have h2 := congrFun (hσ₂ _ (hc'.1 i)).2 j
    simp only [restrictWord_apply] at h1 h2
    simp only [c, h1, col, q, h2, row]

/-! ### Local correction -/

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq K]

/-- Weight of an array outside `T₁ × T₂`. -/
theorem hammingNorm_le_restrict_prod (T₁ : Finset ι₁) (T₂ : Finset ι₂) (z : ι₁ × ι₂ → K) :
    hammingNorm z ≤ hammingNorm (fun p : T₁ × T₂ => z (p.1, p.2)) +
      (T₁ᶜ.card * Fintype.card ι₂ + Fintype.card ι₁ * T₂ᶜ.card) := by
  unfold hammingNorm
  have hsub : ({p | z p ≠ 0} : Finset (ι₁ × ι₂)) ⊆
      (({p | z (p.1, p.2) ≠ 0} : Finset (T₁ × T₂)).image fun p => ((p.1 : ι₁), (p.2 : ι₂))) ∪
        (T₁ᶜ ×ˢ univ ∪ univ ×ˢ T₂ᶜ) := by
    intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hi : i ∈ T₁
    · by_cases hj : j ∈ T₂
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, rfl⟩)
        simpa using hp
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [hj]))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hi]))
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
        have h1 := Finset.card_image_le (s := ({p | z (p.1, p.2) ≠ 0} : Finset (T₁ × T₂)))
          (f := fun p => ((p.1 : ι₁), (p.2 : ι₂)))
        have h2 := Finset.card_union_le (T₁ᶜ ×ˢ (univ : Finset ι₂)) (univ ×ˢ T₂ᶜ)
        simp only [Finset.card_product, Finset.card_univ] at h2
        beta_reduce at *
        omega

/-- **Local correction** (end of the proof of Leverrier–Zémor, Theorem 1). Let `z` be an array
whose columns `j ∈ T₂` are within `κ` of `C₁` and whose rows `i ∈ T₁` are within `κ` of `C₂`.
If the punctured dual tensor code `C₁|_{T₁} ⊞ C₂|_{T₂}` is `w'`-robust with distances `d'`,
`2 w' ≤ d'²`, and `(|T₁| + |T₂|) κ ≤ w'`, then `z` is close to a word `c` of `C₁ ⊗ C₂`:
`2 |z - c| ≤ 3 (|T₁| + |T₂|) κ + 2 (|T₁ᶜ| |ι₂| + |ι₁| |T₂ᶜ|)`. -/
theorem exists_close_of_puncture {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {T₁ : Finset ι₁} {T₂ : Finset ι₂} {d' w' κ : ℕ}
    (h₁ : ∀ a ∈ C₁.puncture T₁, a ≠ 0 → d' ≤ hammingNorm a)
    (h₂ : ∀ b ∈ C₂.puncture T₂, b ≠ 0 → d' ≤ hammingNorm b) (hd' : 0 < d')
    (hrob : IsRobust (C₁.puncture T₁) (C₂.puncture T₂) d' d' w') (hw : 2 * w' ≤ d' * d')
    {z : ι₁ × ι₂ → K} (hcol : ∀ j ∈ T₂, ∃ a ∈ C₁, hammingNorm (col z j - a) ≤ κ)
    (hrow : ∀ i ∈ T₁, ∃ b ∈ C₂, hammingNorm (row z i - b) ≤ κ)
    (hκ : (T₁.card + T₂.card) * κ ≤ w') :
    ∃ c ∈ productCode C₁ C₂, 2 * hammingNorm (z - c) ≤
      3 * ((T₁.card + T₂.card) * κ) + 2 * (T₁ᶜ.card * Fintype.card ι₂ +
        Fintype.card ι₁ * T₂ᶜ.card) := by
  choose! a ha hda using hcol
  choose! b hb hdb using hrow
  set z' : T₁ × T₂ → K := fun p => z (p.1, p.2) with hz'
  set c₁ : T₁ × T₂ → K := fun p => a p.2 p.1 with hc₁
  set r₁ : T₁ × T₂ → K := fun p => b p.1 p.2 with hr₁
  have hc₁m : c₁ ∈ productCode (C₁.puncture T₁) ⊤ :=
    ⟨fun _ => Submodule.mem_top, fun j => restrict_mem_puncture (ha j j.property) T₁⟩
  have hr₁m : r₁ ∈ productCode ⊤ (C₂.puncture T₂) :=
    ⟨fun i => restrict_mem_puncture (hb i i.property) T₂, fun _ => Submodule.mem_top⟩
  have hdc : hammingNorm (z' - c₁) ≤ T₂.card * κ := by
    rw [hammingNorm_eq_sum_cols]
    calc ∑ j, hammingNorm (col (z' - c₁) j) ≤ ∑ _j : T₂, κ := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine le_trans ?_ (hda j j.property)
          have : col (z' - c₁) j = restrictWord T₁ (col z j - a j) := by
            funext i; simp [col, z', c₁]
          rw [this]
          exact hammingNorm_restrict_le _ _
      _ = T₂.card * κ := by simp
  have hdr : hammingNorm (z' - r₁) ≤ T₁.card * κ := by
    rw [hammingNorm_eq_sum_rows]
    calc ∑ i, hammingNorm (row (z' - r₁) i) ≤ ∑ _i : T₁, κ := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine le_trans ?_ (hdb i i.property)
          have : row (z' - r₁) i = restrictWord T₂ (row z i - b i) := by
            funext j; simp [row, z', r₁]
          rw [this]
          exact hammingNorm_restrict_le _ _
      _ = T₁.card * κ := by simp
  obtain ⟨y', hy', hdy'⟩ := exists_close_productCode h₁ h₂ hd' hd' hrob hw hc₁m hr₁m
    (by nlinarith)
  obtain ⟨y, hy, hyy'⟩ := exists_lift_productCode hy'
  refine ⟨y, hy, ?_⟩
  have hres : (fun p : T₁ × T₂ => (z - y) (p.1, p.2)) = z' - y' := by
    funext p; simp [z', hyy']
  have := hammingNorm_le_restrict_prod T₁ T₂ (z - y)
  rw [hres] at this
  nlinarith

end LinearCode
