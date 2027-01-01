/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.LiftedExpander.LowerBound

/-!
# Panteleev–Kalachev Proposition 2, parts 2 and 3

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.3, L557–558) describe the Panteleev–Kalachev
codes `Q = LP(A, 1 + s)`. Panteleev and Kalachev (arXiv:2012.04068v2, §V, Proposition 2) prove,
for a `w`-limited `A ∈ M_{m×n}(𝔽₂[ℤ_ℓ])` with `A` and `Aᵀ` `(α, β)`-expanding:

1. `d(Q) ≥ γ ℓ` (`CSSCode.le_distance_groupLiftedProduct_onePlus`);
2. if `dim C(Aᵀ(1)) = 0` then `d_Z(Q) ≥ γ ℓ n`;
3. if `dim C(A(1)) = 0` then `d_X(Q) ≥ γ ℓ m`;

with `γ = min (min (α / 2) (α β / 4)) (α min (β, 1) / (4 w))`, `C(H) = ker H`, `A(1)` the
augmentation of `A` (`LiftedExpander.augMatrix`). This file proves parts 2 and 3.

The argument is theirs: by Lemma 4, a nontrivial `Z`-logical `[u, v]` either has `u(1) ≠ 0`
(case 1, where `|u| + |v| ≥ min(α/2, αβ/4) ℓ n` by `LiftedExpanderBound.caseOne`), or is
equivalent to `[0, j_ℓ v']` with `v' ∉ im A(1)` (case 2). If `ker A(1)ᵀ = 0` then `A(1)` is
surjective and case 2 does not occur: the vector `v + A h`, constant along `G`, is `A c` for some
`c` constant along `G` (`blockMatrix_mulVec_const`), so `[u, v] = [(1 + s)(h + c), A (h + c)]` is
a stabilizer. The `X` side is the same argument for `Aᵀ` and the generator `s⁻¹`.

Only case 1 is used, so the bounds hold with the larger constant `min (α / 2, α β / 4)`, need
only the one matrix (`B(A)` for `d_Z`, `B(A)ᵀ` for `d_X`) to be expanding with `β > 0`, and need
neither `α ≤ 1` nor the weight bound `w`. The printed forms with `γ` and all the hypotheses of
Proposition 2 are `CSSCode.pk_prop2_part2` and `CSSCode.pk_prop2_part3`.

## Main statements

* `LiftedExpanderBound.le_hammingNorm_add_of_const`: the combinatorial core when every vector
  constant along `G` is the image of a constant vector.
* `CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose`:
  `d_Z ≥ ⌈min(α/2, αβ/4) ℓ n⌉` if `B(A)` is expanding and `ker A(1)ᵀ = 0`.
* `CSSCode.le_xDistance_groupLiftedProduct_onePlus_of_ker`:
  `d_X ≥ ⌈min(α/2, αβ/4) ℓ m⌉` if `B(A)ᵀ` is expanding and `ker A(1) = 0`.
* `CSSCode.pk_prop2_part2`, `CSSCode.pk_prop2_part3`: Proposition 2, parts 2 and 3, as printed.
-/

open Finset Matrix

namespace LiftedExpanderBound

section Core

variable {G : Type*} [Group G] [Fintype G] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Panteleev–Kalachev, Proposition 2, case 1 only** (arXiv:2012.04068v2, §V, proof of
Proposition 2, parts 2–3; review §4.3, L557–558). Let `M` commute with the right translations of
`G = ⟨s⟩`, be `(α, β)`-expanding with `β > 0`, and map vectors constant along `G` onto vectors
constant along `G`. If `M u = (1 + s) v` and `(u, v)` is not `((1 + s) h, M h)`, then
`|u| + |v| ≥ min(α/2, αβ/4) N`, `N = |ι| |G|` the number of columns of `M`. -/
theorem le_hammingNorm_add_of_const {M : Matrix (κ × G) (ι × G) F2} (hM : IsRtInvariant M)
    {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} (hβ : 0 < β)
    (hexp : IsExpanding M α β)
    (hconst : ∀ y : κ × G → F2, (∀ t, rt t y = y) →
      ∃ c : ι × G → F2, (∀ t, rt t c = c) ∧ M *ᵥ c = y)
    {u : ι × G → F2} {v : κ × G → F2} (huv : M *ᵥ u = v + rt s v)
    (hnt : ¬ ∃ h, u = h + rt s h ∧ v = M *ᵥ h) :
    min (α / 2) (α * β / 4) * Fintype.card (ι × G) ≤ hammingNorm u + hammingNorm v := by
  have hu0 : (0 : ℝ) ≤ hammingNorm u := Nat.cast_nonneg _
  have hv0 : (0 : ℝ) ≤ hammingNorm v := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ Fintype.card (ι × G) := Nat.cast_nonneg _
  by_cases h0 : ∃ j, ∑ g, u (j, g) ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h0
    rcases caseOne hM hs hβ hexp huv hj₀ with h | h
    · have := mul_le_mul_of_nonneg_right (min_le_left (α / 2) (α * β / 4)) hN0
      linarith
    · have := mul_le_mul_of_nonneg_right (min_le_right (α / 2) (α * β / 4)) hN0
      linarith
  · push Not at h0
    exfalso
    obtain ⟨h, hh⟩ := exists_eq_add_rt hs u h0
    set y := v + M *ᵥ h with hy
    have hys : rt s y = y := by
      have h1 : rt s h = u + h := by
        rw [hh, add_comm h, add_assoc, F2.vec_add_self, add_zero]
      rw [hy, rt_add, ← mulVec_rt hM, h1, mulVec_add, huv]
      rw [add_comm v, add_assoc, ← add_assoc (rt s v) (rt s v), F2.vec_add_self, zero_add]
    obtain ⟨c, hc, hMc⟩ := hconst y (rt_eq_of_rt_gen_eq hs hys)
    refine hnt ⟨h + c, ?_, ?_⟩
    · rw [rt_add, hc s, hh]
      funext p
      simp only [Pi.add_apply]
      rw [add_add_add_comm, F2.add_self, add_zero]
    · rw [mulVec_add, hMc, hy, add_comm v, ← add_assoc, F2.vec_add_self, zero_add]

end Core

section LiftedProduct

open LiftedExpander

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {mA nA : Type*} [Fintype mA] [Fintype nA] [DecidableEq mA] [DecidableEq nA]

omit [DecidableEq G] [Fintype mA] [DecidableEq mA] [DecidableEq nA] in
/-- `B(A)` applied to a vector constant along `G` is `A(1)` applied to the constant
(Panteleev–Kalachev, arXiv:2012.04068v2, §V, proof of Proposition 2: "if `c ∈ C(B)` then
`j_ℓ c ∈ C(A)`"; review §4.3, L557–558). -/
theorem blockMatrix_mulVec_const (A : mA → nA → (G → F2)) (c : nA → F2) (i : mA) (g : G) :
    (blockMatrix A *ᵥ fun p => c p.1) (i, g) = (augMatrix A *ᵥ c) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockMatrix, augMatrix, F2.parity,
    Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ fun h => rfl

omit [DecidableEq G] [Fintype nA] [DecidableEq mA] [DecidableEq nA] in
/-- `B(A)ᵀ` applied to a vector constant along `G` is `A(1)ᵀ` applied to the constant
(Panteleev–Kalachev, arXiv:2012.04068v2, §V; review §4.3, L557–558). -/
theorem blockMatrix_transpose_mulVec_const (A : mA → nA → (G → F2)) (c : mA → F2) (j : nA)
    (g : G) : ((blockMatrix A)ᵀ *ᵥ fun p => c p.1) (j, g) = ((augMatrix A)ᵀ *ᵥ c) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockMatrix, augMatrix, F2.parity,
    transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => by
    simp only [Equiv.coe_mulRight]

omit [Fintype G] [DecidableEq G] in
/-- A vector constant along `G` is the extension of its values at `1`. -/
theorem eq_const_of_rt {ι : Type*} {y : ι × G → F2} (hy : ∀ t, rt t y = y) :
    y = fun p => y (p.1, 1) := funext fun ⟨i, g⟩ => by
  have := congrFun (hy g) (i, 1)
  simp only [rt_apply, one_mul] at this
  exact this

omit [DecidableEq G] [DecidableEq mA] [DecidableEq nA] in
/-- If `ker A(1)ᵀ = 0`, `B(A)` maps vectors constant along `G` onto vectors constant along `G`
(Panteleev–Kalachev, arXiv:2012.04068v2, §V: "if `dim C(Aᵀ(1)) = 0` then `im A(1) = 𝔽₂^m`"). -/
theorem const_surj_of_ker_transpose (A : mA → nA → (G → F2))
    (hker : ∀ y : mA → F2, (augMatrix A)ᵀ *ᵥ y = 0 → y = 0) (y : mA × G → F2)
    (hy : ∀ t, rt t y = y) :
    ∃ c : nA × G → F2, (∀ t, rt t c = c) ∧ blockMatrix A *ᵥ c = y := by
  have hinj : Function.Injective (augMatrix A)ᵀ.mulVec := fun a b hab => by
    have := hker (a - b) (by rw [mulVec_sub, sub_eq_zero]; exact hab)
    exact sub_eq_zero.1 this
  obtain ⟨c, hc⟩ := mulVec_surjective_of_injective_transpose (augMatrix A) hinj
    (fun i => y (i, 1))
  refine ⟨fun p => c p.1, fun t => rfl, ?_⟩
  rw [eq_const_of_rt hy]
  funext ⟨i, g⟩
  rw [blockMatrix_mulVec_const, hc]

omit [DecidableEq G] [DecidableEq mA] [DecidableEq nA] in
/-- If `ker A(1) = 0`, `B(A)ᵀ` maps vectors constant along `G` onto vectors constant along `G`
(Panteleev–Kalachev, arXiv:2012.04068v2, §V: the case `dim C(A(1)) = 0`). -/
theorem const_surj_of_ker (A : mA → nA → (G → F2))
    (hker : ∀ x : nA → F2, augMatrix A *ᵥ x = 0 → x = 0) (y : nA × G → F2)
    (hy : ∀ t, rt t y = y) :
    ∃ c : mA × G → F2, (∀ t, rt t c = c) ∧ (blockMatrix A)ᵀ *ᵥ c = y := by
  have hinj : Function.Injective ((augMatrix A)ᵀ)ᵀ.mulVec := fun a b hab => by
    rw [transpose_transpose] at hab
    have := hker (a - b) (by rw [mulVec_sub, sub_eq_zero]; exact hab)
    exact sub_eq_zero.1 this
  obtain ⟨c, hc⟩ := mulVec_surjective_of_injective_transpose (augMatrix A)ᵀ hinj
    (fun j => y (j, 1))
  refine ⟨fun p => c p.1, fun t => rfl, ?_⟩
  rw [eq_const_of_rt hy]
  funext ⟨j, g⟩
  rw [blockMatrix_transpose_mulVec_const, hc]

end LiftedProduct

end LiftedExpanderBound

section DistanceLowerBound

open LiftedExpander LiftedExpanderBound

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {mA nA : Type*} [Fintype mA] [Fintype nA] [DecidableEq mA] [DecidableEq nA]

/-- **`d_Z ≥ min(α/2, αβ/4) ℓ n` when `ker A(1)ᵀ = 0`** (Panteleev–Kalachev, arXiv:2012.04068v2,
§V, Proposition 2, part 2, with the case-1 constant; Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.3, L557–558). If `s` generates `G`, `B(A)` is `(α, β)`-expanding with `β > 0` and the
transpose of the augmentation `A(1)` has trivial kernel, every nontrivial `Z`-logical of
`LP(A, 1 + s)` has weight at least `min(α/2, αβ/4) |G| |nA|`. -/
theorem CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose
    (A : mA → nA → (G → F2)) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ}
    (hβ : 0 < β) (hexp : IsExpanding (blockMatrix A) α β)
    (hker : ∀ y : mA → F2, (augMatrix A)ᵀ *ᵥ y = 0 → y = 0) :
    (⌈min (α / 2) (α * β / 4) * Fintype.card G * Fintype.card nA⌉₊ : ℕ∞) ≤
      (CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)).zDistance := by
  rw [CSSCode.le_zDistance_iff]
  intro z hz hlt
  by_contra hz'
  have h := le_hammingNorm_add_of_const (isRtInvariant_blockMatrix A) hs hβ hexp
    (const_surj_of_ker_transpose A hker) (blockMatrix_mulVec_of_mem_dual A s hz)
    fun ⟨h, hu, hv⟩ => hz' (mem_C_Z_of_eq A s h hu hv)
  rw [← Nat.cast_add, ← hammingNorm_sum_blocks, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card nA : ℝ), ← mul_assoc] at h
  exact absurd (Nat.ceil_le.2 h) (not_le.2 hlt)

/-- **`d_X ≥ min(α/2, αβ/4) ℓ m` when `ker A(1) = 0`** (Panteleev–Kalachev, arXiv:2012.04068v2,
§V, Proposition 2, part 3, with the case-1 constant; Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.3, L557–558). If `s` generates `G`, `B(A)ᵀ` is `(α, β)`-expanding with `β > 0` and the
augmentation `A(1)` has trivial kernel, every nontrivial `X`-logical of `LP(A, 1 + s)` has
weight at least `min(α/2, αβ/4) |G| |mA|`. -/
theorem CSSCode.le_xDistance_groupLiftedProduct_onePlus_of_ker
    (A : mA → nA → (G → F2)) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ}
    (hβ : 0 < β) (hexp : IsExpanding (blockMatrix A)ᵀ α β)
    (hker : ∀ x : nA → F2, augMatrix A *ᵥ x = 0 → x = 0) :
    (⌈min (α / 2) (α * β / 4) * Fintype.card G * Fintype.card mA⌉₊ : ℕ∞) ≤
      (CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)).xDistance := by
  have hs' : ∀ g, g ∈ Subgroup.zpowers s⁻¹ := fun g => by
    rw [Subgroup.zpowers_inv]; exact hs g
  rw [CSSCode.le_xDistance_iff]
  intro x hx hlt
  by_contra hx'
  have h := le_hammingNorm_add_of_const (isRtInvariant_blockMatrix A).transpose hs' hβ hexp
    (const_surj_of_ker A hker) (blockMatrix_transpose_mulVec_of_mem_dual A s hx)
    fun ⟨h, hu, hv⟩ => hx' (mem_C_X_of_eq A s h hu hv)
  rw [← Nat.cast_add, add_comm, ← hammingNorm_sum_blocks, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card mA : ℝ), ← mul_assoc] at h
  exact absurd (Nat.ceil_le.2 h) (not_le.2 hlt)

/-- The constant `γ` of Panteleev–Kalachev is at most `min(α/2, αβ/4)`. -/
theorem pk_gamma_le (α β : ℝ) (w : ℕ) :
    min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) ≤ min (α / 2) (α * β / 4) :=
  min_le_left _ _

/-- **Panteleev–Kalachev, Proposition 2, part 2** (arXiv:2012.04068v2, §V; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.3, L557–558), as printed: if `s` generates `G` (`|G| = ℓ`), `B(A)` is
`w`-limited, `B(A)` and `B(A)ᵀ` are `(α, β)`-expanding with `α, β > 0`, and
`dim C(Aᵀ(1)) = dim ker A(1)ᵀ = 0`, then `d_Z (LP(A, 1 + s)) ≥ γ ℓ n`, `n = |nA|`,
`γ = min (min (α / 2) (α β / 4)) (α min (β, 1) / (4 w))`. The proof uses only `β > 0`, the
expansion of `B(A)` and the kernel condition
(`CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose`). -/
theorem CSSCode.pk_prop2_part2
    (A : mA → nA → (G → F2)) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ}
    (_hα : 0 < α) (hβ : 0 < β)
    (_hrow : (blockMatrix A).RowWeightLe w) (_hcol : (blockMatrix A).ColWeightLe w)
    (hexp : IsExpanding (blockMatrix A) α β) (_hexpT : IsExpanding (blockMatrix A)ᵀ α β)
    (hker : ∀ y : mA → F2, (augMatrix A)ᵀ *ᵥ y = 0 → y = 0) :
    (⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card G *
        Fintype.card nA⌉₊ : ℕ∞) ≤
      (CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)).zDistance := by
  refine le_trans ?_ (CSSCode.le_zDistance_groupLiftedProduct_onePlus_of_ker_transpose A hs hβ
    hexp hker)
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pk_gamma_le α β w) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

/-- **Panteleev–Kalachev, Proposition 2, part 3** (arXiv:2012.04068v2, §V; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.3, L557–558), as printed: under the hypotheses of Proposition 2 and
`dim C(A(1)) = dim ker A(1) = 0`, `d_X (LP(A, 1 + s)) ≥ γ ℓ m`, `m = |mA|`. The proof uses only
`β > 0`, the expansion of `B(A)ᵀ` and the kernel condition
(`CSSCode.le_xDistance_groupLiftedProduct_onePlus_of_ker`). -/
theorem CSSCode.pk_prop2_part3
    (A : mA → nA → (G → F2)) {s : G} (hs : ∀ g, g ∈ Subgroup.zpowers s) {α β : ℝ} {w : ℕ}
    (_hα : 0 < α) (hβ : 0 < β)
    (_hrow : (blockMatrix A).RowWeightLe w) (_hcol : (blockMatrix A).ColWeightLe w)
    (_hexp : IsExpanding (blockMatrix A) α β) (hexpT : IsExpanding (blockMatrix A)ᵀ α β)
    (hker : ∀ x : nA → F2, augMatrix A *ᵥ x = 0 → x = 0) :
    (⌈min (min (α / 2) (α * β / 4)) (α * min β 1 / (4 * w)) * Fintype.card G *
        Fintype.card mA⌉₊ : ℕ∞) ≤
      (CSSCode.groupLiftedProduct A (fun (_ : Unit) (_ : Unit) => onePlus s)).xDistance := by
  refine le_trans ?_ (CSSCode.le_xDistance_groupLiftedProduct_onePlus_of_ker A hs hβ hexpT hker)
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pk_gamma_le α β w) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end DistanceLowerBound
