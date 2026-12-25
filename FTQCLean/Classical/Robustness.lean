/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.DualTensorCodes

/-!
# Robust dual tensor codes

Let `C₁ ≤ K^ι₁`, `C₂ ≤ K^ι₂` have distances `d₁`, `d₂`. The dual tensor code
`C₁ ⊞ C₂ = C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂` is **`w`-robust** (Leverrier–Zémor, Definition 5) if every
word `x` of weight at most `w` vanishes outside `(R × ι₂) ∪ (ι₁ × S)` for some row set `R` and
column set `S` with `|R| d₂ ≤ |x|` and `|S| d₁ ≤ |x|`. Robustness is the local property that makes
quantum Tanner codes good.

## Main results

* `LinearCode.exists_lift`: if no nonzero codeword of `C` vanishes on `T`, a linear map recovers
  every codeword from its values on `T`, landing in `C` on every input.
* `LinearCode.exists_split_of_vanish`: a word of `C₁ ⊞ C₂` vanishing on `Rᶜ × Sᶜ`, with
  `|R| < d₁` and `|S| < d₂`, splits as `c + r` with `c` a `C₁`-column word supported on the
  columns `S` and `r` a `C₂`-row word supported on the rows `R` (Proposition 6).
* `LinearCode.exists_close_productCode`: under `w`-robustness with `2 w ≤ d₁ d₂`, a word at
  distances `e₁` from `C₁ ⊗ K^ι₂` and `e₂` from `K^ι₁ ⊗ C₂` with `e₁ + e₂ ≤ w` is within
  `(3 / 2)(e₁ + e₂)` of `C₁ ⊗ C₂` (Proposition 7).

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §2 and §3.5.
* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Locally testable codes with constant
  rate, distance, and locality*, STOC 2022 (agreement testing for tensor codes).
-/

open Finset Matrix

namespace LinearCode

variable {K ι ι₁ ι₂ : Type*} [Field K]

/-! ### Recovering codewords from their values on a set -/

section Lift

variable [Fintype ι] [DecidableEq ι]

/-- Mask a word to the set `T`. -/
def mask (T : Finset ι) : (ι → K) →ₗ[K] (ι → K) where
  toFun y i := if i ∈ T then y i else 0
  map_add' y y' := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a y := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- If no nonzero codeword of `C` vanishes on `T`, some linear map `λ` sends every word into `C`
and recovers every codeword `v` from any word agreeing with `v` on `T`. -/
theorem exists_lift {C : LinearCode K ι} {T : Finset ι}
    (hT : C ⊓ supp ((Tᶜ : Finset ι) : Set ι) = ⊥) :
    ∃ lam : (ι → K) →ₗ[K] (ι → K), (∀ y, lam y ∈ C) ∧
      ∀ v ∈ C, ∀ y, (∀ i ∈ T, y i = v i) → lam y = v := by
  let π : C →ₗ[K] (ι → K) := mask T ∘ₗ C.subtype
  have hinj : LinearMap.ker π = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    have hv' : (v : ι → K) ∈ C ⊓ supp ((Tᶜ : Finset ι) : Set ι) := by
      refine ⟨v.property, fun i hi => ?_⟩
      have := congrFun (LinearMap.mem_ker.1 hv) i
      simp only [π, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, mask,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      have hiT : i ∈ T := by simpa using hi
      simpa [hiT] using this
    rw [hT] at hv'
    exact (Submodule.mem_bot K).2 (Subtype.ext ((Submodule.mem_bot K).1 hv'))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective π hinj
  refine ⟨C.subtype ∘ₗ g ∘ₗ mask T, fun y => (g (mask T y)).property, fun v hv y hy => ?_⟩
  have hm : mask T y = π ⟨v, hv⟩ := by
    funext i
    simp only [π, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, mask,
      LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · exact hy i hi
    · rfl
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, hm]
  rw [show g (π ⟨v, hv⟩) = ⟨v, hv⟩ from congrArg (· ⟨v, hv⟩) hg]

end Lift

/-! ### Splitting a dual tensor word -/

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- A linear map applied to the column `j`, written through its values on basis vectors. -/
theorem linearMap_apply_eq_sum (lam : (ι₁ → K) →ₗ[K] (ι₁ → K)) (y : ι₁ → K) (i : ι₁) :
    lam y i = ∑ i', y i' * lam (Pi.single i' 1) i := by
  conv_lhs => rw [show y = ∑ i', y i' • Pi.single i' 1 from by
    funext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [Finset.sum_apply]

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Splitting** (Leverrier–Zémor, Proposition 6). Let `x ∈ C₁ ⊞ C₂` vanish on `Rᶜ × Sᶜ`, where
no nonzero word of `C₁` lives on `R` and none of `C₂` lives on `S`. Then `x = c + r`, with the
columns of `c` in `C₁` and `c` zero outside the columns `S`, and the rows of `r` in `C₂` and `r`
zero outside the rows `R`. -/
theorem exists_split_of_vanish [Finite ι₁] [Finite ι₂] {C₁ : LinearCode K ι₁}
    {C₂ : LinearCode K ι₂} {R : Finset ι₁} {S : Finset ι₂} (hR : C₁ ⊓ supp (R : Set ι₁) = ⊥)
    (hS : C₂ ⊓ supp (S : Set ι₂) = ⊥)
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) (hvan : ∀ i j, i ∉ R → j ∉ S → x (i, j) = 0) :
    ∃ c ∈ productCode C₁ ⊤, ∃ r ∈ productCode ⊤ C₂, x = c + r ∧
      (∀ i j, j ∉ S → c (i, j) = 0) ∧ (∀ i j, i ∉ R → r (i, j) = 0) := by
  classical
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  obtain ⟨c₀, hc₀, r₀, hr₀, rfl⟩ := Submodule.mem_sup.1 hx
  -- recover codewords from their values off `R` (resp. off `S`)
  obtain ⟨lam₁, hlam₁, hrec₁⟩ := exists_lift (C := C₁) (T := Rᶜ) (by rwa [compl_compl])
  obtain ⟨lam₂, hlam₂, hrec₂⟩ := exists_lift (C := C₂) (T := Sᶜ) (by rwa [compl_compl])
  -- lift `c₀` on `Rᶜ × Sᶜ` to a word `p` of `C₁ ⊗ C₂`: rows first, then columns
  let q : ι₁ × ι₂ → K := fun ij => lam₂ (row c₀ ij.1) ij.2
  let p : ι₁ × ι₂ → K := fun ij => lam₁ (col q ij.2) ij.1
  have hpcol : ∀ j, col p j ∈ C₁ := fun j => hlam₁ (col q j)
  have hprow : ∀ i, row p i ∈ C₂ := by
    intro i
    have : row p i = ∑ i', lam₁ (Pi.single i' 1) i • row q i' := by
      funext j
      simp only [row, p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [linearMap_apply_eq_sum]
      exact Finset.sum_congr rfl fun i' _ => mul_comm _ _
    rw [this]
    exact C₂.sum_mem fun i' _ => C₂.smul_mem _ (hlam₂ (row c₀ i'))
  -- on the rows off `R`, `q = c₀` off `S`
  have hq : ∀ i, i ∉ R → ∀ j, j ∉ S → q (i, j) = c₀ (i, j) := by
    intro i hi j hj
    have hrow : row c₀ i = row c₀ i := rfl
    -- the row `i` of `c₀` agrees off `S` with the `C₂`-word `-(row r₀ i)`
    have hagree : ∀ j' ∈ Sᶜ, row c₀ i j' = (-(row r₀ i)) j' := by
      intro j' hj'
      have := hvan i j' hi (by simpa using hj')
      simp only [row, Pi.neg_apply]
      simp only [Pi.add_apply] at this
      linear_combination this
    have := hrec₂ _ (C₂.neg_mem (hr₀.1 i)) _ hagree
    simp only [q]
    rw [this]
    have h2 := hagree j (by simpa using hj)
    exact h2.symm
  -- hence `p = c₀` on `Rᶜ × Sᶜ`
  have hp : ∀ i, i ∉ R → ∀ j, j ∉ S → p (i, j) = c₀ (i, j) := by
    intro i hi j hj
    have := hrec₁ (col c₀ j) (hc₀.2 j) (col q j) fun i' hi' =>
      hq i' (by simpa using hi') j hj
    simp only [p]
    rw [this]
    rfl
  refine ⟨c₀ - p, ⟨fun _ => Submodule.mem_top, fun j => C₁.sub_mem (hc₀.2 j) (hpcol j)⟩,
    r₀ + p, ⟨fun i => C₂.add_mem (hr₀.1 i) (hprow i), fun _ => Submodule.mem_top⟩,
    by abel, ?_, ?_⟩
  · -- a column off `S` is a `C₁`-word vanishing off `R`
    intro i j hj
    have hmem : col (c₀ - p) j ∈ C₁ ⊓ supp (R : Set ι₁) :=
      ⟨C₁.sub_mem (hc₀.2 j) (hpcol j), fun i' hi' => by
        simp only [col, Pi.sub_apply]
        rw [hp i' (by simpa using hi') j hj, sub_self]⟩
    rw [hR] at hmem
    exact congrFun ((Submodule.mem_bot K).1 hmem) i
  · -- a row off `R` is a `C₂`-word vanishing off `S`
    intro i j hi
    have hmem : row (r₀ + p) i ∈ C₂ ⊓ supp (S : Set ι₂) :=
      ⟨C₂.add_mem (hr₀.1 i) (hprow i), fun j' hj' => by
        simp only [row, Pi.add_apply]
        have h1 := hvan i j' hi (by simpa using hj')
        simp only [Pi.add_apply] at h1
        rw [hp i hi j' (by simpa using hj')]
        linear_combination h1⟩
    rw [hS] at hmem
    exact congrFun ((Submodule.mem_bot K).1 hmem) j

/-! ### Robustness and closeness to the tensor code -/

/-- The dual tensor code `C₁ ⊞ C₂` is `w`-robust (Leverrier–Zémor, Definition 5): every word `x`
of weight at most `w` vanishes outside `(R × ι₂) ∪ (ι₁ × S)` with `|R| d₂ ≤ |x|` and
`|S| d₁ ≤ |x|`. -/
def IsRobust [DecidableEq K] (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) (d₁ d₂ w : ℕ) :
    Prop :=
  ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ w → ∃ R : Finset ι₁, ∃ S : Finset ι₂,
    R.card * d₂ ≤ hammingNorm x ∧ S.card * d₁ ≤ hammingNorm x ∧
      ∀ i j, i ∉ R → j ∉ S → x (i, j) = 0

variable [DecidableEq K]

omit [DecidableEq ι₁] [DecidableEq ι₂] in
/-- **Closeness to the tensor code** (Leverrier–Zémor, Proposition 7). If `C₁ ⊞ C₂` is
`w`-robust with `2 w ≤ d₁ d₂`, a word at distance `e₁` from a `C₁`-column word `c` and `e₂` from
a `C₂`-row word `r`, with `e₁ + e₂ ≤ w`, is within `(3 / 2)(e₁ + e₂)` of `C₁ ⊗ C₂`. -/
theorem exists_close_productCode {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {d₁ d₂ w : ℕ}
    (h₁ : ∀ a ∈ C₁, a ≠ 0 → d₁ ≤ hammingNorm a) (h₂ : ∀ b ∈ C₂, b ≠ 0 → d₂ ≤ hammingNorm b)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hrob : IsRobust C₁ C₂ d₁ d₂ w) (hw : 2 * w ≤ d₁ * d₂)
    {x c r : ι₁ × ι₂ → K} (hc : c ∈ productCode C₁ ⊤) (hr : r ∈ productCode ⊤ C₂)
    (hcr : hammingNorm (x - c) + hammingNorm (x - r) ≤ w) :
    ∃ y ∈ productCode C₁ C₂,
      2 * hammingNorm (x - y) ≤ 3 * (hammingNorm (x - c) + hammingNorm (x - r)) := by
  classical
  set e₁ := x - c with he₁
  set e₂ := x - r with he₂
  set s := hammingNorm e₁ + hammingNorm e₂ with hs
  have hz : c - r ∈ dualTensor C₁ C₂ :=
    Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hr)
  have hzs : hammingNorm (c - r) ≤ s := by
    have : c - r = e₂ - e₁ := by simp only [he₁, he₂]; abel
    rw [this]
    have := hammingNorm_sub_le e₂ e₁
    omega
  obtain ⟨R, S, hRc, hSc, hvan⟩ := hrob _ hz (hzs.trans hcr)
  -- `|R| < d₁` and `|S| < d₂`
  have hR : R.card < d₁ := by
    have h : 2 * R.card * d₂ ≤ d₁ * d₂ := by nlinarith
    have : 2 * R.card ≤ d₁ := Nat.le_of_mul_le_mul_right (by linarith) hd₂
    omega
  have hS : S.card < d₂ := by
    have h : 2 * S.card * d₁ ≤ d₂ * d₁ := by nlinarith
    have : 2 * S.card ≤ d₂ := Nat.le_of_mul_le_mul_right (by linarith) hd₁
    omega
  obtain ⟨c', hc', r', hr', hsplit, hc'S, hr'R⟩ := exists_split_of_vanish
    (inf_supp_eq_bot h₁ hR) (inf_supp_eq_bot h₂ hS) hz hvan
  refine ⟨c - c', ⟨fun i => ?_, fun j => C₁.sub_mem (hc.2 j) (hc'.2 j)⟩, ?_⟩
  · have : c - c' = r + r' := by
      have h := hsplit
      rw [sub_eq_iff_eq_add] at h ⊢
      rw [h]; abel
    rw [this]
    exact C₂.add_mem (hr.1 i) (hr'.1 i)
  -- the error `x - y` lives on `supp e₂ ∪ supp e₁ ∪ R × S`
  have hsub : ({p | (x - (c - c')) p ≠ 0} : Finset (ι₁ × ι₂)) ⊆
      ({p | e₂ p ≠ 0} : Finset _) ∪ ({p | e₁ p ≠ 0} : Finset _) ∪ R ×ˢ S := by
    intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ S
      · exact Or.inr ⟨hi, hj⟩
      · left; right
        have := hc'S i j hj
        simp only [he₁, Pi.sub_apply] at hp ⊢
        rwa [this, sub_zero] at hp
    · left; left
      have h1 := hr'R i j hi
      have h2 := congrFun hsplit (i, j)
      simp only [Pi.add_apply, Pi.sub_apply] at h2
      simp only [he₂, Pi.sub_apply] at hp ⊢
      intro h0
      apply hp
      linear_combination h0 - h2 - h1
  have hcard : hammingNorm (x - (c - c')) ≤ hammingNorm e₂ + hammingNorm e₁ + R.card * S.card := by
    unfold hammingNorm
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := by
          have := Finset.card_union_le ({p | e₂ p ≠ 0} : Finset (ι₁ × ι₂)) {p | e₁ p ≠ 0}
          rw [Finset.card_product]
          omega
  -- `2 |R| |S| ≤ s`
  have hRS : 2 * (R.card * S.card) ≤ s := by
    have h1 : R.card * d₂ * (S.card * d₁) ≤ s * s :=
      Nat.mul_le_mul (hRc.trans hzs) (hSc.trans hzs)
    have h2 : 2 * s ≤ d₁ * d₂ := by omega
    have h3 : 2 * (R.card * S.card) * (d₁ * d₂) ≤ s * (d₁ * d₂) := by
      calc 2 * (R.card * S.card) * (d₁ * d₂) = 2 * (R.card * d₂ * (S.card * d₁)) := by ring
        _ ≤ 2 * (s * s) := Nat.mul_le_mul_left _ h1
        _ = s * (2 * s) := by ring
        _ ≤ s * (d₁ * d₂) := Nat.mul_le_mul_left _ h2
    exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos hd₁ hd₂)
  omega

end LinearCode
