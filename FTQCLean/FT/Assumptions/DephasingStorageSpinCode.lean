/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageGeneralExtra

/-!
# Spin-coherent code and partial-dephasing resilience (Proposition `prop:spin`)

This file formalizes **Proposition `prop:spin`** of `docs/new-results/bgh-log-general.tex`, which
refutes the stabilizer heuristic "coherence `κ` implies a harmful `Z`-subset of size `O(κ)`"
beyond stabilizer states.

For `0 < θ < π / 4` and `n ≥ 1`, let `|a±⟩ = cos θ |0⟩ ± sin θ |1⟩`, `|A±⟩ = |a±⟩^{⊗ n}`,
`γ = cos (2 θ) ∈ (0, 1)`, `v = γ ^ n`, and define the orthonormal even/odd cat codewords
`|0̄⟩ = (|A+⟩ + |A-⟩) / √(2 (1 + v))`, `|1̄⟩ = (|A+⟩ - |A-⟩) / √(2 (1 - v))`, with maximally
entangled code state `|ψ⟩ = (|0⟩ |0̄⟩ + |1⟩ |1̄⟩) / √2` on `R ⊗ C`.

## Main results

* `DephasingStorageGeneral.spinKet0_norm_sq`, `spinKet1_norm_sq`, `spinKet0_dot_spinKet1`:
  `|0̄⟩` and `|1̄⟩` are orthonormal and supported on even and odd Hamming weights.
* `DephasingStorageGeneral.spinState_exact_logical_Z`: `Z^{⊗ n}` acts on `spinState n θ` as an
  exact logical `Z` of weight `n`.
* `DephasingStorageGeneral.isKrausCPTP_spinDecoder`, `bellFidelity_spinDecoder_eq`: for any
  `S ⊆ Fin n` with `k = S.card < n`, an explicit Kraus CPTP decoder `spinDecoder n θ S` on
  `E_S (spinState n θ)` (complete dephasing of the qubits in `S`) achieves entanglement fidelity
  `F_S = 1 - (1 / 4) [W_e (a_e - b_e)² + W_o (a_o - b_o)²]`.
* `DephasingStorageGeneral.one_sub_spinFidelityFormula_le`:
  `1 - F_S ≤ 2 u² / ((1 - v²) (1 - u))` where `u = γ ^ (n - k)`.
* `DephasingStorageGeneral.spinState_coherence_le_tight`, `spinState_coherence_le`:
  `D(ψ ‖ E ψ) ≤ n * h(sin² θ) / (1 - v) ≤ n * h(sin² θ) / (1 - v) + v`.
* `DephasingStorageGeneral.proposition_spin`: combined statement of Proposition `prop:spin`.
-/

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace DephasingStorageGeneral

open DephasingStorage EntropyFresh

/-! ### Bit-subset helpers and product-measure parity sums -/

section SubsetSums

/-- Number of nonzero coordinates of `x : Fin n → Fin 2` in a subset `S`. -/
def bitWeightOn {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Fin 2) : ℕ :=
  (S.filter fun i => x i ≠ 0).card

/-- Hamming weight of `x : Fin n → Fin 2`. -/
def bitWeight {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  bitWeightOn Finset.univ x

/-- Number of nonzero coordinates of a partial assignment `y : S → Fin 2`. -/
def subWeight {n : ℕ} {S : Finset (Fin n)} (y : S → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : S => y i ≠ 0).card

/-- Product amplitude `∏_{i ∈ S} (cos θ if y_i = 0 else sin θ)` on a subset `S`. -/
noncomputable def subAlpha {n : ℕ} {S : Finset (Fin n)} (θ : ℝ) (y : S → Fin 2) : ℝ :=
  ∏ i : S, if y i = 0 then Real.cos θ else Real.sin θ

/-- Product amplitude `∏_{i : Fin n} (cos θ if x_i = 0 else sin θ)` on all `n` qubits. -/
noncomputable def spinAlpha (n : ℕ) (θ : ℝ) (x : Fin n → Fin 2) : ℝ :=
  ∏ i : Fin n, if x i = 0 then Real.cos θ else Real.sin θ

/-- Splitting a bit string `x : Fin n → Fin 2` into its restrictions to `S` and `univ \ S`. -/
def bitsSplitEquiv {n : ℕ} (S : Finset (Fin n)) :
    ((S → Fin 2) × ((Finset.univ \ S : Finset (Fin n)) → Fin 2)) ≃ (Fin n → Fin 2) where
  toFun p i :=
    if hi : i ∈ S then p.fst ⟨i, hi⟩
    else p.snd ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  invFun x := (fun i => x i.val, fun i => x i.val)
  left_inv p := by
    ext i
    · simp [i.property]
    · have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.property).2
      simp [hni]
  right_inv x := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]

lemma bitWeight_bitsSplitEquiv {n : ℕ} (S : Finset (Fin n)) (y : S → Fin 2)
    (z : (Finset.univ \ S : Finset (Fin n)) → Fin 2) :
    bitWeight (bitsSplitEquiv S (y, z)) = subWeight y + subWeight z := by
  unfold bitWeight bitWeightOn subWeight
  have hfilt : ∀ p : Fin n → Prop, [DecidablePred p] →
      (Finset.univ.filter p).card = (S.filter p).card + ((Finset.univ \ S).filter p).card := by
    intro p _
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
      ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  rw [hfilt]
  congr 1
  · refine Finset.card_bij (fun i _ => ⟨i, (Finset.mem_filter.mp ‹_›).1⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiS, hne⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [bitsSplitEquiv, hiS] using hne⟩
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · intro ⟨i, hiS⟩ hi
      have hne := (Finset.mem_filter.mp hi).2
      exact ⟨i, Finset.mem_filter.mpr ⟨hiS, by simpa [bitsSplitEquiv, hiS] using hne⟩, rfl⟩
  · refine Finset.card_bij (fun i _ => ⟨i, (Finset.mem_filter.mp ‹_›).1⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiR, hne⟩ := Finset.mem_filter.mp hi
      have hni : i ∉ S := (Finset.mem_sdiff.mp hiR).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [bitsSplitEquiv, hni] using hne⟩
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · intro ⟨i, hiR⟩ hi
      have hni : i ∉ S := (Finset.mem_sdiff.mp hiR).2
      have hne := (Finset.mem_filter.mp hi).2
      exact ⟨i, Finset.mem_filter.mpr ⟨hiR, by simpa [bitsSplitEquiv, hni] using hne⟩, rfl⟩

lemma spinAlpha_bitsSplitEquiv {n : ℕ} (S : Finset (Fin n)) (θ : ℝ) (y : S → Fin 2)
    (z : (Finset.univ \ S : Finset (Fin n)) → Fin 2) :
    spinAlpha n θ (bitsSplitEquiv S (y, z)) = subAlpha θ y * subAlpha θ z := by
  unfold spinAlpha subAlpha
  have hprod : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, f i) = (∏ i ∈ S, f i) * ∏ i ∈ Finset.univ \ S, f i := fun f => by
    rw [← Finset.prod_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  rw [hprod]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun i _ => by simp [bitsSplitEquiv, i.property]
  · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
    refine Finset.prod_congr rfl fun i _ => by
      have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.property).2
      simp [bitsSplitEquiv, hni]

lemma neg_one_pow_subWeight {n : ℕ} {S : Finset (Fin n)} (y : S → Fin 2) :
    (-1 : ℝ) ^ subWeight y = ∏ i : S, if y i = 0 then (1 : ℝ) else -1 := by
  unfold subWeight
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

lemma sum_subAlpha_sq {n : ℕ} (S : Finset (Fin n)) (θ : ℝ) :
    ∑ y : S → Fin 2, subAlpha θ y ^ 2 = 1 := by
  have hsq : ∀ y : S → Fin 2,
      subAlpha θ y ^ 2 = ∏ i : S, if y i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2 := fun y => by
    unfold subAlpha
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  simp_rw [hsq]
  rw [← Fintype.prod_sum (fun (_ : S) (b : Fin 2) =>
    if b = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

lemma sum_subAlpha_sq_parity {n : ℕ} (S : Finset (Fin n)) (θ : ℝ) :
    ∑ y : S → Fin 2, (-1 : ℝ) ^ subWeight y * subAlpha θ y ^ 2 =
      Real.cos (2 * θ) ^ S.card := by
  have hterm : ∀ y : S → Fin 2,
      (-1 : ℝ) ^ subWeight y * subAlpha θ y ^ 2 =
        ∏ i : S, if y i = 0 then Real.cos θ ^ 2 else -(Real.sin θ ^ 2) := fun y => by
    rw [neg_one_pow_subWeight]
    unfold subAlpha
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : S) (b : Fin 2) =>
    if b = 0 then Real.cos θ ^ 2 else -(Real.sin θ ^ 2))]
  have hcoord :
      (∑ b : Fin 2, if b = 0 then Real.cos θ ^ 2 else -(Real.sin θ ^ 2)) =
        Real.cos (2 * θ) := by
    rw [Fin.sum_univ_two, Real.cos_two_mul']
    simp [one_ne_zero]; ring
  rw [Finset.prod_const, hcoord, Finset.card_univ, Fintype.card_coe]

lemma sum_subAlpha_sq_even {n : ℕ} (S : Finset (Fin n)) (θ : ℝ) :
    ∑ y : S → Fin 2, (if Even (subWeight y) then subAlpha θ y ^ 2 else 0) =
      (1 + Real.cos (2 * θ) ^ S.card) / 2 := by
  have hterm : ∀ y : S → Fin 2,
      (if Even (subWeight y) then subAlpha θ y ^ 2 else 0) =
        (subAlpha θ y ^ 2 + (-1 : ℝ) ^ subWeight y * subAlpha θ y ^ 2) / 2 := fun y => by
    by_cases h : Even (subWeight y)
    · rw [ite_eq_left h, h.neg_one_pow]; ring
    · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    sum_subAlpha_sq, sum_subAlpha_sq_parity]

lemma sum_subAlpha_sq_odd {n : ℕ} (S : Finset (Fin n)) (θ : ℝ) :
    ∑ y : S → Fin 2, (if Odd (subWeight y) then subAlpha θ y ^ 2 else 0) =
      (1 - Real.cos (2 * θ) ^ S.card) / 2 := by
  have hterm : ∀ y : S → Fin 2,
      (if Odd (subWeight y) then subAlpha θ y ^ 2 else 0) =
        (subAlpha θ y ^ 2 - (-1 : ℝ) ^ subWeight y * subAlpha θ y ^ 2) / 2 := fun y => by
    by_cases h : Odd (subWeight y)
    · rw [ite_eq_left h, h.neg_one_pow]; ring
    · rw [ite_eq_right h, (Nat.not_odd_iff_even.mp h).neg_one_pow]; ring
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
    sum_subAlpha_sq, sum_subAlpha_sq_parity]

lemma sum_spinAlpha_sq_even (n : ℕ) (θ : ℝ) :
    ∑ x : Fin n → Fin 2, (if Even (bitWeight x) then spinAlpha n θ x ^ 2 else 0) =
      (1 + Real.cos (2 * θ) ^ n) / 2 := by
  let U : Finset (Fin n) := Finset.univ
  let e : (U → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun y i => y ⟨i, Finset.mem_univ i⟩
      invFun := fun x i => x i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e
    (fun y => if Even (subWeight y) then subAlpha θ y ^ 2 else 0)
    (fun x => if Even (bitWeight x) then spinAlpha n θ x ^ 2 else 0)]
  · simpa [U] using sum_subAlpha_sq_even U θ
  · intro y
    have hw : subWeight y = bitWeight (e y) := by
      unfold subWeight bitWeight bitWeightOn
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, Finset.mem_univ i⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    have ha : subAlpha θ y = spinAlpha n θ (e y) := by
      unfold subAlpha spinAlpha
      exact (Finset.prod_coe_sort U
        (fun i : Fin n => if e y i = 0 then Real.cos θ else Real.sin θ))
    rw [hw, ha]

lemma sum_spinAlpha_sq_odd (n : ℕ) (θ : ℝ) :
    ∑ x : Fin n → Fin 2, (if Odd (bitWeight x) then spinAlpha n θ x ^ 2 else 0) =
      (1 - Real.cos (2 * θ) ^ n) / 2 := by
  let U : Finset (Fin n) := Finset.univ
  let e : (U → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun y i => y ⟨i, Finset.mem_univ i⟩
      invFun := fun x i => x i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e
    (fun y => if Odd (subWeight y) then subAlpha θ y ^ 2 else 0)
    (fun x => if Odd (bitWeight x) then spinAlpha n θ x ^ 2 else 0)]
  · simpa [U] using sum_subAlpha_sq_odd U θ
  · intro y
    have hw : subWeight y = bitWeight (e y) := by
      unfold subWeight bitWeight bitWeightOn
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, Finset.mem_univ i⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    have ha : subAlpha θ y = spinAlpha n θ (e y) := by
      unfold subAlpha spinAlpha
      exact (Finset.prod_coe_sort U
        (fun i : Fin n => if e y i = 0 then Real.cos θ else Real.sin θ))
    rw [hw, ha]

lemma cos_two_mul_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) :
    0 < Real.cos (2 * θ) ∧ Real.cos (2 * θ) < 1 := by
  constructor
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq θ]

end SubsetSums

/-! ### Spin-coherent code definition, orthonormality, and exact logical `Z` -/

section SpinCodeDef

/-- Product spin state `|A+⟩ = (cos θ |0⟩ + sin θ |1⟩)^{⊗ n}` in the computational basis. -/
noncomputable def spinAPlus (n : ℕ) (θ : ℝ) (u : Fin (2 ^ n)) : ℂ :=
  (spinAlpha n θ ((bitsEquiv n).symm u) : ℂ)

/-- Product spin state `|A-⟩ = (cos θ |0⟩ - sin θ |1⟩)^{⊗ n}` in the computational basis. -/
noncomputable def spinAMinus (n : ℕ) (θ : ℝ) (u : Fin (2 ^ n)) : ℂ :=
  (((-1 : ℝ) ^ bitWeight ((bitsEquiv n).symm u) * spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ)

/-- Even spin-coherent logical codeword `|0̄⟩ = (|A+⟩ + |A-⟩) / √(2 (1 + γ^n))`. -/
noncomputable def spinKet0 (n : ℕ) (θ : ℝ) (u : Fin (2 ^ n)) : ℂ :=
  ((Real.sqrt (2 * (1 + Real.cos (2 * θ) ^ n)) : ℝ) : ℂ)⁻¹ *
    (spinAPlus n θ u + spinAMinus n θ u)

/-- Odd spin-coherent logical codeword `|1̄⟩ = (|A+⟩ - |A-⟩) / √(2 (1 - γ^n))`. -/
noncomputable def spinKet1 (n : ℕ) (θ : ℝ) (u : Fin (2 ^ n)) : ℂ :=
  ((Real.sqrt (2 * (1 - Real.cos (2 * θ) ^ n)) : ℝ) : ℂ)⁻¹ *
    (spinAPlus n θ u - spinAMinus n θ u)

lemma spinKet0_apply {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) (u : Fin (2 ^ n)) :
    spinKet0 n θ u =
      if Even (bitWeight ((bitsEquiv n).symm u)) then
        ((Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) *
            spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ)
      else 0 := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hv0 : 0 < 1 + Real.cos (2 * θ) ^ n := by have := pow_pos hγ.1 n; linarith
  unfold spinKet0 spinAPlus spinAMinus
  by_cases he : Even (bitWeight ((bitsEquiv n).symm u))
  · rw [ite_eq_left he, he.neg_one_pow, one_mul, ← Complex.ofReal_add, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1
    have hcoeff : (Real.sqrt (2 * (1 + Real.cos (2 * θ) ^ n)))⁻¹ * 2 =
        Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsv : Real.sqrt (1 + Real.cos (2 * θ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
      field_simp [hs2, hsv]
      linarith
    calc (Real.sqrt (2 * (1 + Real.cos (2 * θ) ^ n)))⁻¹ *
          (spinAlpha n θ ((bitsEquiv n).symm u) + spinAlpha n θ ((bitsEquiv n).symm u))
        = ((Real.sqrt (2 * (1 + Real.cos (2 * θ) ^ n)))⁻¹ * 2) *
            spinAlpha n θ ((bitsEquiv n).symm u) := by ring
      _ = Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) *
            spinAlpha n θ ((bitsEquiv n).symm u) := by rw [hcoeff]
  · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow]
    simp

lemma spinKet1_apply {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4)
    (u : Fin (2 ^ n)) :
    spinKet1 n θ u =
      if Odd (bitWeight ((bitsEquiv n).symm u)) then
        ((Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) *
            spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ)
      else 0 := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hvlt : Real.cos (2 * θ) ^ n < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hv0 : 0 < 1 - Real.cos (2 * θ) ^ n := by linarith
  unfold spinKet1 spinAPlus spinAMinus
  by_cases ho : Odd (bitWeight ((bitsEquiv n).symm u))
  · rw [ite_eq_left ho, ho.neg_one_pow, neg_one_mul, Complex.ofReal_neg, sub_neg_eq_add,
      ← Complex.ofReal_add, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have hcoeff : (Real.sqrt (2 * (1 - Real.cos (2 * θ) ^ n)))⁻¹ * 2 =
        Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsv : Real.sqrt (1 - Real.cos (2 * θ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr hv0).ne'
      field_simp [hs2, hsv]
      linarith
    calc (Real.sqrt (2 * (1 - Real.cos (2 * θ) ^ n)))⁻¹ *
          (spinAlpha n θ ((bitsEquiv n).symm u) + spinAlpha n θ ((bitsEquiv n).symm u))
        = ((Real.sqrt (2 * (1 - Real.cos (2 * θ) ^ n)))⁻¹ * 2) *
            spinAlpha n θ ((bitsEquiv n).symm u) := by ring
      _ = Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) *
            spinAlpha n θ ((bitsEquiv n).symm u) := by rw [hcoeff]
  · rw [ite_eq_right ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow, one_mul, sub_self, mul_zero]

theorem spinKet0_norm_sq {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) :
    star (spinKet0 n θ) ⬝ᵥ spinKet0 n θ = 1 := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hv0 : 0 < 1 + Real.cos (2 * θ) ^ n := by have := pow_pos hγ.1 n; linarith
  simp only [dotProduct, Pi.star_apply, spinKet0_apply hθ0 hθ1]
  rw [← Fintype.sum_equiv (bitsEquiv n)
    (fun x => star (if Even (bitWeight x) then
      ((Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0) *
      (if Even (bitWeight x) then
      ((Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0))]
  · have hterm : ∀ x : Fin n → Fin 2,
        star (if Even (bitWeight x) then
          ((Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0) *
          (if Even (bitWeight x) then
          ((Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0) =
        (((2 / (1 + Real.cos (2 * θ) ^ n)) *
          (if Even (bitWeight x) then spinAlpha n θ x ^ 2 else 0) : ℝ) : ℂ) := fun x => by
      by_cases h : Even (bitWeight x)
      · rw [ite_eq_left h, ite_eq_left h, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1
        have hsq : Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ n)) ^ 2 =
            2 / (1 + Real.cos (2 * θ) ^ n) := Real.sq_sqrt (by positivity)
        nlinarith
      · simp [h]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_spinAlpha_sq_even]
    have hval : 2 / (1 + Real.cos (2 * θ) ^ n) * ((1 + Real.cos (2 * θ) ^ n) / 2) = 1 := by
      field_simp [hv0.ne']
    rw [hval, Complex.ofReal_one]
  · intro x; simp

theorem spinKet1_norm_sq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) :
    star (spinKet1 n θ) ⬝ᵥ spinKet1 n θ = 1 := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hvlt : Real.cos (2 * θ) ^ n < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hv0 : 0 < 1 - Real.cos (2 * θ) ^ n := by linarith
  simp only [dotProduct, Pi.star_apply, spinKet1_apply hn hθ0 hθ1]
  rw [← Fintype.sum_equiv (bitsEquiv n)
    (fun x => star (if Odd (bitWeight x) then
      ((Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0) *
      (if Odd (bitWeight x) then
      ((Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0))]
  · have hterm : ∀ x : Fin n → Fin 2,
        star (if Odd (bitWeight x) then
          ((Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0) *
          (if Odd (bitWeight x) then
          ((Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) * spinAlpha n θ x : ℝ) : ℂ) else 0) =
        (((2 / (1 - Real.cos (2 * θ) ^ n)) *
          (if Odd (bitWeight x) then spinAlpha n θ x ^ 2 else 0) : ℝ) : ℂ) := fun x => by
      by_cases h : Odd (bitWeight x)
      · rw [ite_eq_left h, ite_eq_left h, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1
        have hsq : Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ n)) ^ 2 =
            2 / (1 - Real.cos (2 * θ) ^ n) := Real.sq_sqrt (by positivity)
        nlinarith
      · simp [h]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_spinAlpha_sq_odd]
    have hval : 2 / (1 - Real.cos (2 * θ) ^ n) * ((1 - Real.cos (2 * θ) ^ n) / 2) = 1 := by
      field_simp [hv0.ne']
    rw [hval, Complex.ofReal_one]
  · intro x; simp

theorem spinKet0_dot_spinKet1 {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) :
    star (spinKet0 n θ) ⬝ᵥ spinKet1 n θ = 0 := by
  simp only [dotProduct, Pi.star_apply, spinKet0_apply hθ0 hθ1, spinKet1_apply hn hθ0 hθ1]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases he : Even (bitWeight ((bitsEquiv n).symm u))
  · have hno : ¬ Odd (bitWeight ((bitsEquiv n).symm u)) := Nat.not_odd_iff_even.mpr he
    simp [he, hno]
  · simp [he]

/-- Maximally entangled code state vector `|ψ⟩ = (|0⟩ |0̄⟩ + |1⟩ |1̄⟩) / √2`. -/
noncomputable def spinPsiVec (n : ℕ) (θ : ℝ) : Fin 2 × Fin (2 ^ n) → ℂ :=
  fun ⟨i, u⟩ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * if i = 0 then spinKet0 n θ u else spinKet1 n θ u

/-- Maximally entangled spin-coherent density matrix `|ψ⟩⟨ψ|` on `R ⊗ C`. -/
noncomputable def spinState (n : ℕ) (θ : ℝ) :
    Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  vecMulVec (spinPsiVec n θ) (star (spinPsiVec n θ))

theorem spinState_posSemidef (n : ℕ) (θ : ℝ) : (spinState n θ).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem spinState_trace {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4) :
    (spinState n θ).trace = 1 := by
  unfold spinState
  rw [trace_vecMulVec, dotProduct_comm]
  have hnorm : star (spinPsiVec n θ) ⬝ᵥ spinPsiVec n θ = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, spinPsiVec,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hs2 : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h0 : ∑ u : Fin (2 ^ n),
        star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * spinKet0 n θ u) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * spinKet0 n θ u) =
        (1 / 2 : ℂ) * (star (spinKet0 n θ) ⬝ᵥ spinKet0 n θ) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul', Pi.star_apply]
      calc star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (spinKet0 n θ u) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * spinKet0 n θ u)
          = (star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (star (spinKet0 n θ u) * spinKet0 n θ u) := by ring
        _ = (1 / 2 : ℂ) * (star (spinKet0 n θ u) * spinKet0 n θ u) := by rw [hs2]
    have h1 : ∑ u : Fin (2 ^ n),
        star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * spinKet1 n θ u) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * spinKet1 n θ u) =
        (1 / 2 : ℂ) * (star (spinKet1 n θ) ⬝ᵥ spinKet1 n θ) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul', Pi.star_apply]
      calc star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (spinKet1 n θ u) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * spinKet1 n θ u)
          = (star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (star (spinKet1 n θ u) * spinKet1 n θ u) := by ring
        _ = (1 / 2 : ℂ) * (star (spinKet1 n θ u) * spinKet1 n θ u) := by rw [hs2]
    rw [h0, h1, spinKet0_norm_sq hθ0 hθ1, spinKet1_norm_sq hn hθ0 hθ1]
    ring
  exact hnorm

/-- `Z^{⊗ n}` (`zOp (fun _ => 1)`) acts as an exact logical `Z` of weight `n` on `spinState n θ`. -/
theorem spinState_exact_logical_Z {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (fun _ => 1)) * spinState n θ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (fun _ => 1))ᴴ =
      onRef FinTwo.pauliZ * spinState n θ * (onRef FinTwo.pauliZ)ᴴ := by
  have hvec : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (fun _ => 1)) *ᵥ spinPsiVec n θ =
      onRef FinTwo.pauliZ *ᵥ spinPsiVec n θ := by
    ext ⟨i, u⟩
    have hz : zOp (fun _ : Fin n => (1 : ZMod 2)) u u =
        ((-1 : ℂ) ^ bitWeight ((bitsEquiv n).symm u)) := by
      unfold zOp bitWeight bitWeightOn
      simp only [Matrix.diagonal_apply_eq]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h10, false_or]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hL : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zOp (fun _ => 1)) *ᵥ spinPsiVec n θ) (i, u) =
        ((-1 : ℂ) ^ bitWeight ((bitsEquiv n).symm u)) * spinPsiVec n θ (i, u) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, zOp, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
      rw [← hz]
      simp [zOp]
    have hR : (onRef FinTwo.pauliZ *ᵥ spinPsiVec n θ) (i, u) =
        (if i = 0 then (1 : ℂ) else -1) * spinPsiVec n θ (i, u) := by
      simp only [onRef, pZ_eq_diagonal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
      fin_cases i <;> simp
    rw [hL, hR]
    by_cases hi : i = 0
    · subst hi
      simp only [spinPsiVec, ↓reduceIte, spinKet0_apply hθ0 hθ1]
      by_cases he : Even (bitWeight ((bitsEquiv n).symm u))
      · rw [ite_eq_left he, he.neg_one_pow]
      · simp [he]
    · have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      simp only [spinPsiVec, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        spinKet1_apply hn hθ0 hθ1]
      by_cases ho : Odd (bitWeight ((bitsEquiv n).symm u))
      · rw [ite_eq_left ho, ho.neg_one_pow]
      · simp [ho]
  have hconj : ∀ (A : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (v : Fin 2 × Fin (2 ^ n) → ℂ),
      A * vecMulVec v (star v) * Aᴴ = vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := fun A v => by
    ext p q
    simp only [vecMulVec, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      conjTranspose_apply, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  unfold spinState
  rw [hconj, hconj, hvec]

end SpinCodeDef

/-! ### Partial dephasing `E_S` and explicit Kraus CPTP decoder -/

section PartialDephasingDecoder

/-- Coordinate-subset projector `Π_y` onto basis states whose restriction to `S` equals `y`. -/
noncomputable def coordProj {n : ℕ} (S : Finset (Fin n)) (y : S → Fin 2) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun u => if (fun i : S => (bitsEquiv n).symm u i.val) = y then 1 else 0

/-- Complete dephasing on the subset `S`, `pinchSubgroup (coordSubgroup S)`, acts as the
projective measurement `X ↦ ∑ y, Π_y X Π_yᴴ` in the computational basis of `S`. -/
theorem pinchSubgroup_coordSubgroup_eq_sum_proj {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    pinchSubgroup (coordSubgroup S) X =
      ∑ y : S → Fin 2, coordProj S y * X * (coordProj S y)ᴴ := by
  let eG : (S → ZMod 2) ≃ coordSubgroup S :=
    { toFun := fun f =>
        ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      invFun := fun g i => g.val i.val
      left_inv := fun f => by funext i; simp [i.property]
      right_inv := fun g => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, g.property i hi] }
  have hcard : Fintype.card (coordSubgroup S) = 2 ^ S.card := by
    rw [← Fintype.card_congr eG, Fintype.card_fun, ZMod.card 2, Fintype.card_coe]
  ext u v
  simp only [pinchSubgroup, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, hcard]
  have hRHS : (∑ y : S → Fin 2, (coordProj S y * X * (coordProj S y)ᴴ) u v) =
      if (fun i : S => (bitsEquiv n).symm u i.val) = (fun i : S => (bitsEquiv n).symm v i.val)
      then X u v else 0 := by
    have hterm : ∀ y : S → Fin 2,
        (coordProj S y * X * (coordProj S y)ᴴ) u v =
          if (fun i : S => (bitsEquiv n).symm u i.val) = y ∧
              (fun i : S => (bitsEquiv n).symm v i.val) = y then X u v else 0 := fun y => by
      unfold coordProj
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      split_ifs with h1 h2 <;> simp_all
    simp_rw [hterm]
    by_cases heq : (fun i : S => (bitsEquiv n).symm u i.val) =
        (fun i : S => (bitsEquiv n).symm v i.val)
    · rw [ite_eq_left heq]
      rw [Finset.sum_eq_single (fun i : S => (bitsEquiv n).symm u i.val)]
      · simp [heq]
      · intro y _ hy
        rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hy h1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact heq (h1.trans h2.symm)
  rw [hRHS]
  have hLHS_sum :
      (∑ g : coordSubgroup S, (zOp g.val * X * (zOp g.val)ᴴ) u v) =
        (∏ i : S,
          ∑ a : ZMod 2,
            (if a = 0 ∨ (bitsEquiv n).symm u i.val = 0 then (1 : ℂ) else -1) *
              (if a = 0 ∨ (bitsEquiv n).symm v i.val = 0 then (1 : ℂ) else -1)) * X u v := by
    rw [← Fintype.sum_equiv eG (fun f : S → ZMod 2 => (zOp (eG f).val * X * (zOp (eG f).val)ᴴ) u v)
      (fun g : coordSubgroup S => (zOp g.val * X * (zOp g.val)ᴴ) u v) (fun _ => rfl)]
    have hterm : ∀ f : S → ZMod 2,
        (zOp (eG f).val * X * (zOp (eG f).val)ᴴ) u v =
          (∏ i : S,
            (if f i = 0 ∨ (bitsEquiv n).symm u i.val = 0 then (1 : ℂ) else -1) *
              (if f i = 0 ∨ (bitsEquiv n).symm v i.val = 0 then (1 : ℂ) else -1)) * X u v := by
      intro f
      rw [zOp_herm, zOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hsplit : ∀ w : Fin (2 ^ n),
          (∏ i : Fin n, if (eG f).val i = 0 ∨ (bitsEquiv n).symm w i = 0 then (1 : ℂ) else -1) =
            ∏ i : S, if f i = 0 ∨ (bitsEquiv n).symm w i.val = 0 then (1 : ℂ) else -1 := fun w => by
        rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S),
          Finset.prod_union disjoint_sdiff_self_right]
        have hR1 : ∏ i ∈ Finset.univ \ S,
            (if (eG f).val i = 0 ∨ (bitsEquiv n).symm w i = 0 then (1 : ℂ) else -1) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
            simp [eG, hni]
        rw [hR1, mul_one, ← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun i _ => by simp [eG, i.property]
      rw [hsplit u, hsplit v, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    congr 1
    exact (Fintype.prod_sum (fun (i : S) (a : ZMod 2) =>
      (if a = 0 ∨ (bitsEquiv n).symm u i.val = 0 then (1 : ℂ) else -1) *
        (if a = 0 ∨ (bitsEquiv n).symm v i.val = 0 then (1 : ℂ) else -1))).symm
  rw [hLHS_sum]
  have hfactor : ∀ i : S,
      (∑ a : ZMod 2,
        (if a = 0 ∨ (bitsEquiv n).symm u i.val = 0 then (1 : ℂ) else -1) *
          (if a = 0 ∨ (bitsEquiv n).symm v i.val = 0 then (1 : ℂ) else -1)) =
      if (bitsEquiv n).symm u i.val = (bitsEquiv n).symm v i.val then (2 : ℂ) else 0 := fun i => by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hbit : ∀ x y : Fin 2,
        (if (0 : ZMod 2) = 0 ∨ x = 0 then (1 : ℂ) else -1) *
          (if (0 : ZMod 2) = 0 ∨ y = 0 then (1 : ℂ) else -1) +
        (if (1 : ZMod 2) = 0 ∨ x = 0 then (1 : ℂ) else -1) *
          (if (1 : ZMod 2) = 0 ∨ y = 0 then (1 : ℂ) else -1) =
        if x = y then 2 else 0 := by
      intro x y; fin_cases x <;> fin_cases y <;> norm_num
    exact hbit ((bitsEquiv n).symm u i.val) ((bitsEquiv n).symm v i.val)
  simp_rw [hfactor]
  by_cases heq : (fun i : S => (bitsEquiv n).symm u i.val) =
      (fun i : S => (bitsEquiv n).symm v i.val)
  · rw [ite_eq_left heq]
    have hall : ∀ i : S, (bitsEquiv n).symm u i.val = (bitsEquiv n).symm v i.val := congrFun heq
    have hprod : (∏ i : S,
        if (bitsEquiv n).symm u i.val = (bitsEquiv n).symm v i.val then (2 : ℂ) else 0) =
        ((2 ^ S.card : ℕ) : ℂ) := by
      simp [hall]
    rw [hprod]
    have hne : ((2 ^ S.card : ℕ) : ℂ) ≠ 0 := by positivity
    rw [← mul_assoc]
    have hinv : (((2 ^ S.card : ℕ) : ℝ) : ℂ)⁻¹ * ((2 ^ S.card : ℕ) : ℂ) = 1 := by
      rw [Complex.ofReal_natCast]
      exact inv_mul_cancel₀ hne
    rw [hinv, one_mul]
  · rw [ite_eq_right heq]
    have hex : ∃ i : S, (bitsEquiv n).symm u i.val ≠ (bitsEquiv n).symm v i.val := by
      by_contra h
      push Not at h
      exact heq (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hprod : (∏ i : S,
        if (bitsEquiv n).symm u i.val = (bitsEquiv n).symm v i.val then (2 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)
    rw [hprod, zero_mul, mul_zero]

/-- Conditional even basis vector `|0̃_y⟩` supported on `{u | b_S(u) = y ∧ Even |b_{Sᶜ}(u)|}`. -/
noncomputable def condKet0 {n : ℕ} (θ : ℝ) (S : Finset (Fin n)) (y : S → Fin 2)
    (u : Fin (2 ^ n)) : ℂ :=
  let x := (bitsEquiv n).symm u
  let z : (Finset.univ \ S : Finset (Fin n)) → Fin 2 := fun i => x i.val
  if (fun i : S => x i.val) = y ∧ Even (subWeight z) then
    ((Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ (n - S.card))) * subAlpha θ z : ℝ) : ℂ)
  else 0

/-- Conditional odd basis vector `|1̃_y⟩` supported on `{u | b_S(u) = y ∧ Odd |b_{Sᶜ}(u)|}`. -/
noncomputable def condKet1 {n : ℕ} (θ : ℝ) (S : Finset (Fin n)) (y : S → Fin 2)
    (u : Fin (2 ^ n)) : ℂ :=
  let x := (bitsEquiv n).symm u
  let z : (Finset.univ \ S : Finset (Fin n)) → Fin 2 := fun i => x i.val
  if (fun i : S => x i.val) = y ∧ Odd (subWeight z) then
    ((Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ (n - S.card))) * subAlpha θ z : ℝ) : ℂ)
  else 0

/-- Combined orthonormal conditional basis `|ẽ_{y, j}⟩` (`j = 0` even, `j = 1` odd on `Sᶜ`). -/
noncomputable def condKet {n : ℕ} (θ : ℝ) (S : Finset (Fin n)) (y : S → Fin 2) (j : Fin 2) :
    Fin (2 ^ n) → ℂ :=
  if j = 0 then condKet0 θ S y else condKet1 θ S y

lemma card_sdiff_univ {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ \ S).card = n - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

lemma condKet_orthonormal {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4)
    {S : Finset (Fin n)} (hS : S.card < n)
    (y₁ y₂ : S → Fin 2) (j₁ j₂ : Fin 2) :
    star (condKet θ S y₁ j₁) ⬝ᵥ condKet θ S y₂ j₂ =
      if y₁ = y₂ ∧ j₁ = j₂ then 1 else 0 := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hnk : 1 ≤ n - S.card := by omega
  have hult : Real.cos (2 * θ) ^ (n - S.card) < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hu_pos : 0 < 1 + Real.cos (2 * θ) ^ (n - S.card) := by
    have := pow_pos hγ.1 (n - S.card); linarith
  have hu_sub : 0 < 1 - Real.cos (2 * θ) ^ (n - S.card) := by linarith
  by_cases hy : y₁ = y₂
  · subst hy
    by_cases hj : j₁ = j₂
    · subst hj
      rw [ite_eq_left ⟨rfl, rfl⟩]
      let eAll := (bitsSplitEquiv S).trans (bitsEquiv n)
      rw [dotProduct]
      simp only [Pi.star_apply]
      rw [← Fintype.sum_equiv eAll
        (fun p => star (condKet θ S y₁ j₁ (eAll p)) * condKet θ S y₁ j₁ (eAll p))
        (fun u => star (condKet θ S y₁ j₁ u) * condKet θ S y₁ j₁ u) (fun _ => rfl),
        Fintype.sum_prod_type]
      by_cases hj0 : j₁ = 0
      · subst hj0
        -- `j₁ = 0`: sum over `(y, z)` selects `y = y₁` and `Even (subWeight z)`.
        rw [Finset.sum_eq_single y₁]
        · have hterm : ∀ z : (Finset.univ \ S : Finset (Fin n)) → Fin 2,
              star (condKet θ S y₁ 0 (eAll (y₁, z))) * condKet θ S y₁ 0 (eAll (y₁, z)) =
                (((2 / (1 + Real.cos (2 * θ) ^ (n - S.card))) *
                  (if Even (subWeight z) then subAlpha θ z ^ 2 else 0) : ℝ) : ℂ) := fun z => by
            have h1 : (bitsEquiv n).symm (eAll (y₁, z)) = bitsSplitEquiv S (y₁, z) := by
              simp [eAll]
            have h2 : (fun i : S => bitsSplitEquiv S (y₁, z) i.val) = y₁ := by
              funext i; simp [bitsSplitEquiv, i.property]
            have h3 : (fun i : (Finset.univ \ S : Finset (Fin n)) =>
                bitsSplitEquiv S (y₁, z) i.val) = z := by
              funext i; have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.property).2
              simp [bitsSplitEquiv, hni]
            simp only [condKet, ↓reduceIte, condKet0, h1, h2, h3, true_and]
            by_cases he : Even (subWeight z)
            · rw [ite_eq_left he, ite_eq_left he, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul]
              congr 1
              have hsq : Real.sqrt (2 / (1 + Real.cos (2 * θ) ^ (n - S.card))) ^ 2 =
                  2 / (1 + Real.cos (2 * θ) ^ (n - S.card)) := Real.sq_sqrt (by positivity)
              nlinarith
            · simp [he]
          simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_subAlpha_sq_even,
            card_sdiff_univ]
          have hval : 2 / (1 + Real.cos (2 * θ) ^ (n - S.card)) *
              ((1 + Real.cos (2 * θ) ^ (n - S.card)) / 2) = 1 := by field_simp [hu_pos.ne']
          rw [hval, Complex.ofReal_one]
        · intro y _ hyne
          refine Finset.sum_eq_zero fun z _ => ?_
          have h1 : (bitsEquiv n).symm (eAll (y, z)) = bitsSplitEquiv S (y, z) := by simp [eAll]
          have h2 : (fun i : S => bitsSplitEquiv S (y, z) i.val) = y := by
            funext i; simp [bitsSplitEquiv, i.property]
          simp [condKet, condKet0, h1, h2, hyne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hj1 : j₁ = 1 := by fin_cases j₁ <;> simp_all
        subst hj1
        -- `j₁ = 1`: sum over `(y, z)` selects `y = y₁` and `Odd (subWeight z)`.
        rw [Finset.sum_eq_single y₁]
        · have hterm : ∀ z : (Finset.univ \ S : Finset (Fin n)) → Fin 2,
              star (condKet θ S y₁ 1 (eAll (y₁, z))) * condKet θ S y₁ 1 (eAll (y₁, z)) =
                (((2 / (1 - Real.cos (2 * θ) ^ (n - S.card))) *
                  (if Odd (subWeight z) then subAlpha θ z ^ 2 else 0) : ℝ) : ℂ) := fun z => by
            have h1 : (bitsEquiv n).symm (eAll (y₁, z)) = bitsSplitEquiv S (y₁, z) := by
              simp [eAll]
            have h2 : (fun i : S => bitsSplitEquiv S (y₁, z) i.val) = y₁ := by
              funext i; simp [bitsSplitEquiv, i.property]
            have h3 : (fun i : (Finset.univ \ S : Finset (Fin n)) =>
                bitsSplitEquiv S (y₁, z) i.val) = z := by
              funext i; have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.property).2
              simp [bitsSplitEquiv, hni]
            simp only [condKet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, condKet1,
              h1, h2, h3, true_and]
            by_cases ho : Odd (subWeight z)
            · rw [ite_eq_left ho, ite_eq_left ho, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul]
              congr 1
              have hsq : Real.sqrt (2 / (1 - Real.cos (2 * θ) ^ (n - S.card))) ^ 2 =
                  2 / (1 - Real.cos (2 * θ) ^ (n - S.card)) := Real.sq_sqrt (by positivity)
              nlinarith
            · simp [ho]
          simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_subAlpha_sq_odd,
            card_sdiff_univ]
          have hval : 2 / (1 - Real.cos (2 * θ) ^ (n - S.card)) *
              ((1 - Real.cos (2 * θ) ^ (n - S.card)) / 2) = 1 := by field_simp [hu_sub.ne']
          rw [hval, Complex.ofReal_one]
        · intro y _ hyne
          refine Finset.sum_eq_zero fun z _ => ?_
          have h1 : (bitsEquiv n).symm (eAll (y, z)) = bitsSplitEquiv S (y, z) := by simp [eAll]
          have h2 : (fun i : S => bitsSplitEquiv S (y, z) i.val) = y := by
            funext i; simp [bitsSplitEquiv, i.property]
          simp [condKet, condKet1, h1, h2, hyne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right (by tauto)]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hj1 : j₁ = 0
      · subst hj1
        have hj2 : j₂ = 1 := by fin_cases j₂ <;> simp_all
        subst hj2
        simp only [Pi.star_apply, condKet, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        unfold condKet0 condKet1
        dsimp only
        by_cases h : (fun i : S => (bitsEquiv n).symm u i.val) = y₁ ∧
            Even (subWeight (fun i : (Finset.univ \ S : Finset (Fin n)) =>
              (bitsEquiv n).symm u i.val))
        · have hno : ¬ Odd (subWeight (fun i : (Finset.univ \ S : Finset (Fin n)) =>
              (bitsEquiv n).symm u i.val)) := Nat.not_odd_iff_even.mpr h.2
          simp [h, hno]
        · simp [h]
      · have hj1' : j₁ = 1 := by fin_cases j₁ <;> simp_all
        subst hj1'
        have hj2 : j₂ = 0 := by fin_cases j₂ <;> simp_all
        subst hj2
        simp only [Pi.star_apply, condKet, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        unfold condKet0 condKet1
        dsimp only
        by_cases h : (fun i : S => (bitsEquiv n).symm u i.val) = y₁ ∧
            Odd (subWeight (fun i : (Finset.univ \ S : Finset (Fin n)) =>
              (bitsEquiv n).symm u i.val))
        · have hne : ¬ Even (subWeight (fun i : (Finset.univ \ S : Finset (Fin n)) =>
              (bitsEquiv n).symm u i.val)) := Nat.not_even_iff_odd.mpr h.2
          simp [h, hne]
        · simp [h]
  · rw [ite_eq_right (by tauto)]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hzero : ∀ (y : S → Fin 2) (j : Fin 2),
        (fun i : S => (bitsEquiv n).symm u i.val) ≠ y → condKet θ S y j u = 0 := by
      intro y j hne
      unfold condKet
      split_ifs
      · simp [condKet0, hne]
      · simp [condKet1, hne]
    by_cases h1 : (fun i : S => (bitsEquiv n).symm u i.val) = y₁
    · have h2 : (fun i : S => (bitsEquiv n).symm u i.val) ≠ y₂ := fun h => hy (h1.symm.trans h)
      rw [hzero y₂ j₂ h2, mul_zero]
    · rw [Pi.star_apply, hzero y₁ j₁ h1, star_zero, zero_mul]

/-- Main decoding Kraus operator `K_y` for outcome `y : S → Fin 2`: decodes `Sᶜ` and applies
logical `X` if `subWeight y` is odd. -/
noncomputable def spinKrausMain (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) (y : S → Fin 2) :
    Matrix (Fin 2) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i u =>
    if Even (subWeight y) then star (condKet θ S y i u)
    else star (condKet θ S y (if i = 0 then 1 else 0) u)

/-- Orthogonal projector `P_dec = ∑ y, K_yᴴ K_y` onto the decoded subspace. -/
noncomputable def spinDecProj (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ y : S → Fin 2, (spinKrausMain n θ S y)ᴴ * spinKrausMain n θ S y

/-- Completion Kraus operator `L_x = |0⟩⟨row_x(1 - P_dec)|` making the decoder CPTP. -/
noncomputable def spinKrausComp (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) (x : Fin (2 ^ n)) :
    Matrix (Fin 2) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i u => if i = 0 then (1 - spinDecProj n θ S) x u else 0

lemma spinKrausMain_conjTranspose_mul (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) (y : S → Fin 2) :
    (spinKrausMain n θ S y)ᴴ * spinKrausMain n θ S y =
      vecMulVec (condKet θ S y 0) (star (condKet θ S y 0)) +
        vecMulVec (condKet θ S y 1) (star (condKet θ S y 1)) := by
  ext u v
  simp only [Matrix.mul_apply, conjTranspose_apply, spinKrausMain, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.add_apply, vecMulVec, Pi.star_apply, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  by_cases he : Even (subWeight y)
  · simp [he]
  · simp [he, add_comm]

lemma spinDecProj_isHermitian (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    (spinDecProj n θ S).IsHermitian := by
  unfold spinDecProj Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun y _ => by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]

lemma spinDecProj_mul_self {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4)
    {S : Finset (Fin n)} (hS : S.card < n) :
    spinDecProj n θ S * spinDecProj n θ S = spinDecProj n θ S := by
  have hP_eq : spinDecProj n θ S =
      ∑ p : (S → Fin 2) × Fin 2,
        vecMulVec (condKet θ S p.fst p.snd) (star (condKet θ S p.fst p.snd)) := by
    unfold spinDecProj
    simp_rw [spinKrausMain_conjTranspose_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => by rw [Fin.sum_univ_two]
  have hproj_mul : ∀ p q : (S → Fin 2) × Fin 2,
      vecMulVec (condKet θ S p.fst p.snd) (star (condKet θ S p.fst p.snd)) *
        vecMulVec (condKet θ S q.fst q.snd) (star (condKet θ S q.fst q.snd)) =
      if p = q then
        vecMulVec (condKet θ S p.fst p.snd) (star (condKet θ S p.fst p.snd))
      else 0 := by
    intro p q
    ext u v
    rw [Matrix.mul_apply]
    have hdot : ∑ w, vecMulVec (condKet θ S p.fst p.snd) (star (condKet θ S p.fst p.snd)) u w *
          vecMulVec (condKet θ S q.fst q.snd) (star (condKet θ S q.fst q.snd)) w v =
        (star (condKet θ S p.fst p.snd) ⬝ᵥ condKet θ S q.fst q.snd) *
          (condKet θ S p.fst p.snd u * star (condKet θ S q.fst q.snd v)) := by
      simp only [vecMulVec, Matrix.of_apply, dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hdot, condKet_orthonormal hθ0 hθ1 hS]
    by_cases hpq : p = q
    · subst hpq; simp [vecMulVec]
    · have hne : ¬ (p.fst = q.fst ∧ p.snd = q.snd) := fun ⟨h1, h2⟩ => hpq (Prod.ext h1 h2)
      simp [hpq, hne]
  rw [hP_eq, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_sum]
  simp [hproj_mul]

/-- Explicit CPTP decoder `D_S` for partial dephasing of `S` on the spin-coherent code. -/
noncomputable def spinDecoder (n : ℕ) (θ : ℝ) (S : Finset (Fin n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X :=
    (∑ y : S → Fin 2, spinKrausMain n θ S y * X * (spinKrausMain n θ S y)ᴴ) +
      (∑ x : Fin (2 ^ n), spinKrausComp n θ S x * X * (spinKrausComp n θ S x)ᴴ)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply, smul_add]

theorem isKrausCPTP_spinDecoder {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4)
    {S : Finset (Fin n)} (hS : S.card < n) :
    IsKrausCPTP (spinDecoder n θ S) := by
  let eK := Fintype.equivFin ((S → Fin 2) ⊕ Fin (2 ^ n))
  let A : Fin (Fintype.card ((S → Fin 2) ⊕ Fin (2 ^ n))) → Matrix (Fin 2) (Fin (2 ^ n)) ℂ :=
    fun k => Sum.elim (spinKrausMain n θ S) (spinKrausComp n θ S) (eK.symm k)
  refine ⟨Fintype.card ((S → Fin 2) ⊕ Fin (2 ^ n)), A, fun X => ?_, ?_⟩
  · simp only [A]
    rw [eK.symm.sum_comp (fun z =>
      Sum.elim (spinKrausMain n θ S) (spinKrausComp n θ S) z * X *
        (Sum.elim (spinKrausMain n θ S) (spinKrausComp n θ S) z)ᴴ),
      Fintype.sum_sum_type]
    rfl
  · simp only [A]
    rw [eK.symm.sum_comp (fun z =>
      (Sum.elim (spinKrausMain n θ S) (spinKrausComp n θ S) z)ᴴ *
        Sum.elim (spinKrausMain n θ S) (spinKrausComp n θ S) z),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    set Q := (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - spinDecProj n θ S
    have hQh : Qᴴ = Q := by
      simp [Q, conjTranspose_sub, conjTranspose_one, (spinDecProj_isHermitian n θ S).eq]
    have hQQ : Q * Q = Q := by
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        spinDecProj_mul_self hθ0 hθ1 hS]
      abel
    have hcomp : ∑ x : Fin (2 ^ n), (spinKrausComp n θ S x)ᴴ * spinKrausComp n θ S x = Q := by
      have hQhQ : Qᴴ * Q = Q := by rw [hQh, hQQ]
      rw [← hQhQ]
      ext u v
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, spinKrausComp,
        Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        star_zero, mul_zero, add_zero]
      rfl
    rw [hcomp]
    change spinDecProj n θ S + (1 - spinDecProj n θ S) = 1
    abel

/-- Exact fidelity formula `F_S = 1 - (1 / 4) [W_e (a_e - b_e)² + W_o (a_o - b_o)²]` of
Proposition `prop:spin` (`docs/new-results/bgh-log-general.tex`). -/
noncomputable def spinFidelityFormula (n k : ℕ) (θ : ℝ) : ℝ :=
  let γ := Real.cos (2 * θ)
  let v := γ ^ n
  let u := γ ^ (n - k)
  let We := (1 + γ ^ k) / 2
  let Wo := (1 - γ ^ k) / 2
  let ae := Real.sqrt ((1 + u) / (1 + v))
  let be := Real.sqrt ((1 - u) / (1 - v))
  let ao := Real.sqrt ((1 - u) / (1 + v))
  let bo := Real.sqrt ((1 + u) / (1 - v))
  1 - (1 / 4) * (We * (ae - be) ^ 2 + Wo * (ao - bo) ^ 2)

lemma bellFidelity_vecMulVec_real {a b : ℝ} :
    bellFidelity (vecMulVec
      (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (a : ℂ) else if p = (1, 1) then (b : ℂ) else 0)
      (star fun p : Fin 2 × Fin 2 =>
        if p = (0, 0) then (a : ℂ) else if p = (1, 1) then (b : ℂ) else 0)) =
      (a + b) ^ 2 / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold bellFidelity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, omegaProj_apply, omegaVec_apply, vecMulVec, Matrix.of_apply,
    Pi.star_apply, Complex.star_def]
  norm_num [h2]
  ring

lemma spinKrausMain_mulVec_proj_ket {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) {S : Finset (Fin n)} (hS : S.card < n)
    (y' y : S → Fin 2) :
    let γ := Real.cos (2 * θ)
    let v := γ ^ n
    let u := γ ^ (n - S.card)
    let ae := Real.sqrt ((1 + u) / (1 + v))
    let be := Real.sqrt ((1 - u) / (1 - v))
    let ao := Real.sqrt ((1 - u) / (1 + v))
    let bo := Real.sqrt ((1 + u) / (1 - v))
    (spinKrausMain n θ S y' * coordProj S y) *ᵥ spinKet0 n θ =
      (if y' = y then
        if Even (subWeight y) then
          fun i : Fin 2 => if i = 0 then ((subAlpha θ y * ae : ℝ) : ℂ) else 0
        else
          fun i : Fin 2 => if i = 0 then ((subAlpha θ y * ao : ℝ) : ℂ) else 0
      else 0) ∧
    (spinKrausMain n θ S y' * coordProj S y) *ᵥ spinKet1 n θ =
      (if y' = y then
        if Even (subWeight y) then
          fun i : Fin 2 => if i = 1 then ((subAlpha θ y * be : ℝ) : ℂ) else 0
        else
          fun i : Fin 2 => if i = 1 then ((subAlpha θ y * bo : ℝ) : ℂ) else 0
      else 0) := by
  intro γ v u ae be ao bo
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hnk : 1 ≤ n - S.card := by omega
  have hvlt : v < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hult : u < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hv_pos : 0 < 1 + v := by have := pow_pos hγ.1 n; linarith
  have hv_sub : 0 < 1 - v := by linarith
  have hu_pos : 0 < 1 + u := by have := pow_pos hγ.1 (n - S.card); linarith
  have hu_sub : 0 < 1 - u := by linarith
  -- Express `coordProj S y *ᵥ spinKet0` and `coordProj S y *ᵥ spinKet1` in terms of `condKet`.
  have hproj0 : coordProj S y *ᵥ spinKet0 n θ =
      if Even (subWeight y) then ((subAlpha θ y * ae : ℝ) : ℂ) • condKet θ S y 0
      else ((subAlpha θ y * ao : ℝ) : ℂ) • condKet θ S y 1 := by
    ext w
    obtain ⟨⟨yw, zw⟩, rfl⟩ := ((bitsSplitEquiv S).trans (bitsEquiv n)).surjective w
    simp only [Equiv.trans_apply]
    have hbits : (bitsEquiv n).symm (bitsEquiv n (bitsSplitEquiv S (yw, zw))) =
        bitsSplitEquiv S (yw, zw) := Equiv.symm_apply_apply _ _
    have hyw : (fun i : S => bitsSplitEquiv S (yw, zw) i.val) = yw := by
      funext i; simp [bitsSplitEquiv, i.property]
    have hzw : (fun i : (Finset.univ \ S : Finset (Fin n)) => bitsSplitEquiv S (yw, zw) i.val) =
        zw := by
      funext i; have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.property).2
      simp [bitsSplitEquiv, hni]
    have hL : (coordProj S y *ᵥ spinKet0 n θ) (bitsEquiv n (bitsSplitEquiv S (yw, zw))) =
        (if yw = y then 1 else 0) * spinKet0 n θ (bitsEquiv n (bitsSplitEquiv S (yw, zw))) := by
      simp [coordProj, Matrix.mulVec_diagonal, hbits, hyw]
    rw [hL, spinKet0_apply hθ0 hθ1, hbits, bitWeight_bitsSplitEquiv, spinAlpha_bitsSplitEquiv]
    by_cases hy : yw = y
    · subst hy
      rw [ite_eq_left rfl, one_mul]
      by_cases he : Even (subWeight yw)
      · rw [ite_eq_left he, Pi.smul_apply, smul_eq_mul]
        simp only [condKet, ↓reduceIte, condKet0, hbits, hyw, hzw, true_and]
        have heiff : Even (subWeight yw + subWeight zw) ↔ Even (subWeight zw) := by
          rw [Nat.even_add]; exact ⟨fun h => h.mp he, fun h => ⟨fun _ => h, fun _ => he⟩⟩
        by_cases hz : Even (subWeight zw)
        · rw [ite_eq_left (heiff.mpr hz), ite_eq_left hz, ← Complex.ofReal_mul]
          congr 1
          have hsqrt : Real.sqrt (2 / (1 + v)) =
              ae * Real.sqrt (2 / (1 + u)) := by
            rw [show ae = Real.sqrt ((1 + u) / (1 + v)) from rfl,
              ← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [hv_pos.ne', hu_pos.ne']
          rw [hsqrt]; ring
        · rw [ite_eq_right (mt heiff.mp hz), ite_eq_right hz, mul_zero]
      · rw [ite_eq_right he, Pi.smul_apply, smul_eq_mul]
        simp only [condKet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, condKet1,
          hbits, hyw, hzw, true_and]
        have hoy : Odd (subWeight yw) := Nat.not_even_iff_odd.mp he
        have heiff : Even (subWeight yw + subWeight zw) ↔ Odd (subWeight zw) := by
          rw [Nat.even_iff, Nat.odd_iff]
          rw [Nat.odd_iff] at hoy
          omega
        by_cases hz : Odd (subWeight zw)
        · rw [ite_eq_left (heiff.mpr hz), ite_eq_left hz, ← Complex.ofReal_mul]
          congr 1
          have hsqrt : Real.sqrt (2 / (1 + v)) =
              ao * Real.sqrt (2 / (1 - u)) := by
            rw [show ao = Real.sqrt ((1 - u) / (1 + v)) from rfl,
              ← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [hv_pos.ne', hu_sub.ne']
          rw [hsqrt]; ring
        · rw [ite_eq_right (mt heiff.mp hz), ite_eq_right hz, mul_zero]
    · rw [ite_eq_right hy, zero_mul]
      by_cases he : Even (subWeight y) <;>
        simp [he, condKet, condKet0, condKet1, hbits, hyw, hy]
  have hproj1 : coordProj S y *ᵥ spinKet1 n θ =
      if Even (subWeight y) then ((subAlpha θ y * be : ℝ) : ℂ) • condKet θ S y 1
      else ((subAlpha θ y * bo : ℝ) : ℂ) • condKet θ S y 0 := by
    ext w
    obtain ⟨⟨yw, zw⟩, rfl⟩ := ((bitsSplitEquiv S).trans (bitsEquiv n)).surjective w
    simp only [Equiv.trans_apply]
    have hbits : (bitsEquiv n).symm (bitsEquiv n (bitsSplitEquiv S (yw, zw))) =
        bitsSplitEquiv S (yw, zw) := Equiv.symm_apply_apply _ _
    have hyw : (fun i : S => bitsSplitEquiv S (yw, zw) i.val) = yw := by
      funext i; simp [bitsSplitEquiv, i.property]
    have hzw : (fun i : (Finset.univ \ S : Finset (Fin n)) => bitsSplitEquiv S (yw, zw) i.val) =
        zw := by
      funext i; have hni : i.val ∉ S := (Finset.mem_sdiff.mp i.property).2
      simp [bitsSplitEquiv, hni]
    have hL : (coordProj S y *ᵥ spinKet1 n θ) (bitsEquiv n (bitsSplitEquiv S (yw, zw))) =
        (if yw = y then 1 else 0) * spinKet1 n θ (bitsEquiv n (bitsSplitEquiv S (yw, zw))) := by
      simp [coordProj, Matrix.mulVec_diagonal, hbits, hyw]
    rw [hL, spinKet1_apply hn hθ0 hθ1, hbits, bitWeight_bitsSplitEquiv, spinAlpha_bitsSplitEquiv]
    by_cases hy : yw = y
    · subst hy
      rw [ite_eq_left rfl, one_mul]
      by_cases he : Even (subWeight yw)
      · rw [ite_eq_left he, Pi.smul_apply, smul_eq_mul]
        simp only [condKet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, condKet1,
          hbits, hyw, hzw, true_and]
        have hoiff : Odd (subWeight yw + subWeight zw) ↔ Odd (subWeight zw) := by
          rw [Nat.odd_iff, Nat.odd_iff]
          rw [Nat.even_iff] at he
          omega
        by_cases hz : Odd (subWeight zw)
        · rw [ite_eq_left (hoiff.mpr hz), ite_eq_left hz, ← Complex.ofReal_mul]
          congr 1
          have hsqrt : Real.sqrt (2 / (1 - v)) =
              be * Real.sqrt (2 / (1 - u)) := by
            rw [show be = Real.sqrt ((1 - u) / (1 - v)) from rfl,
              ← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [hv_sub.ne', hu_sub.ne']
          rw [hsqrt]; ring
        · rw [ite_eq_right (mt hoiff.mp hz), ite_eq_right hz, mul_zero]
      · rw [ite_eq_right he, Pi.smul_apply, smul_eq_mul]
        simp only [condKet, ↓reduceIte, condKet0, hbits, hyw, hzw, true_and]
        have hoy : Odd (subWeight yw) := Nat.not_even_iff_odd.mp he
        have hoiff : Odd (subWeight yw + subWeight zw) ↔ Even (subWeight zw) := by
          rw [Nat.odd_iff, Nat.even_iff]
          rw [Nat.odd_iff] at hoy
          omega
        by_cases hz : Even (subWeight zw)
        · rw [ite_eq_left (hoiff.mpr hz), ite_eq_left hz, ← Complex.ofReal_mul]
          congr 1
          have hsqrt : Real.sqrt (2 / (1 - v)) =
              bo * Real.sqrt (2 / (1 + u)) := by
            rw [show bo = Real.sqrt ((1 + u) / (1 - v)) from rfl,
              ← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [hv_sub.ne', hu_pos.ne']
          rw [hsqrt]; ring
        · rw [ite_eq_right (mt hoiff.mp hz), ite_eq_right hz, mul_zero]
    · rw [ite_eq_right hy, zero_mul]
      by_cases he : Even (subWeight y) <;>
        simp [he, condKet, condKet0, condKet1, hbits, hyw, hy]
  -- Apply `spinKrausMain n θ S y'` to `condKet θ S y j` via orthonormality.
  have hK_cond : ∀ (j : Fin 2) (i : Fin 2),
      (spinKrausMain n θ S y' *ᵥ condKet θ S y j) i =
        if y' = y ∧ (if Even (subWeight y') then i else if i = 0 then 1 else 0) = j
        then 1 else 0 := fun j i => by
    change ∑ w, spinKrausMain n θ S y' i w * condKet θ S y j w = _
    unfold spinKrausMain
    simp only [Matrix.of_apply]
    by_cases he' : Even (subWeight y')
    · simp only [he', ↓reduceIte]
      exact condKet_orthonormal hθ0 hθ1 hS y' y i j
    · simp only [he', ↓reduceIte]
      exact condKet_orthonormal hθ0 hθ1 hS y' y (if i = 0 then 1 else 0) j
  constructor
  · rw [← Matrix.mulVec_mulVec, hproj0]
    ext i
    by_cases he : Even (subWeight y)
    · rw [ite_eq_left he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hK_cond 0 i]
      by_cases hy : y' = y
      · subst hy; fin_cases i <;> simp [he]
      · simp [hy]
    · rw [ite_eq_right he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hK_cond 1 i]
      by_cases hy : y' = y
      · subst hy; fin_cases i <;> simp [he]
      · simp [hy]
  · rw [← Matrix.mulVec_mulVec, hproj1]
    ext i
    by_cases he : Even (subWeight y)
    · rw [ite_eq_left he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hK_cond 1 i]
      by_cases hy : y' = y
      · subst hy; fin_cases i <;> simp [he]
      · simp [hy]
    · rw [ite_eq_right he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hK_cond 0 i]
      by_cases hy : y' = y
      · subst hy; fin_cases i <;> simp [he]
      · simp [hy]

private lemma idTensorMap_singleKrausMap_eq_kron
    {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix β α ℂ) (X : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) :
    idTensorMap (singleKrausMap A) X =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * X *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)ᴴ := by
  have hL : ∀ (i k : Fin 2) (x : β) (w : α),
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * X) (i, x) (k, w) =
        ∑ a, A x a * X (i, a) (k, w) := by
    intro i k x w
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  ext ⟨i, x⟩ ⟨j, y⟩
  have hR : ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * X) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A)ᴴ) (i, x) (j, y) =
      ∑ b, (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * X) (i, x) (j, b) * star (A y b) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      conjTranspose_apply, apply_ite (starRingEnd ℂ)]
  rw [hR]
  simp_rw [hL]
  simp only [idTensorMap_apply, singleKrausMap_apply, bipartiteBlock_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]

private lemma bellFidelity_spinDecoder_branch {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) {S : Finset (Fin n)} (hS : S.card < n) (y' : S → Fin 2) :
    let γ := Real.cos (2 * θ)
    let v := γ ^ n
    let u := γ ^ (n - S.card)
    let ae := Real.sqrt ((1 + u) / (1 + v))
    let be := Real.sqrt ((1 - u) / (1 - v))
    let ao := Real.sqrt ((1 - u) / (1 + v))
    let bo := Real.sqrt ((1 + u) / (1 - v))
    bellFidelity
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') *
        idTensorMap (pinchSubgroup (coordSubgroup S)) (spinState n θ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ) =
      if Even (subWeight y') then (subAlpha θ y') ^ 2 * (ae + be) ^ 2 / 4
      else (subAlpha θ y') ^ 2 * (ao + bo) ^ 2 / 4 := by
  intro γ v u ae be ao bo
  have hES : idTensorMap (pinchSubgroup (coordSubgroup S)) (spinState n θ) =
      ∑ y : S → Fin 2,
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y) * spinState n θ *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y)ᴴ := by
    have hfun : pinchSubgroup (coordSubgroup S) =
        ∑ y : S → Fin 2, singleKrausMap (coordProj S y) := by
      ext X u v
      rw [pinchSubgroup_coordSubgroup_eq_sum_proj]
      simp [singleKrausMap_apply]
    rw [hfun]
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [idTensorMap_apply, LinearMap.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrFun (congrFun
      (idTensorMap_singleKrausMap_eq_kron (coordProj S s) (spinState n θ)) (i, x)) (j, y)
  have hlin : ∀ f : (S → Fin 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      bellFidelity (∑ i : S → Fin 2, f i) = ∑ i : S → Fin 2, bellFidelity (f i) := fun f => by
    unfold bellFidelity
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  have hact : ∀ (B : Matrix (Fin 2) (Fin (2 ^ n)) ℂ) (i j : Fin 2),
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) *ᵥ spinPsiVec n θ) (i, j) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (B *ᵥ (if i = 0 then spinKet0 n θ else spinKet1 n θ)) j := by
    intro B i j
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, zero_mul, one_mul, spinPsiVec]
    have hsum2 : ∀ f : Fin 2 → Fin (2 ^ n) → ℂ,
        (∑ a : Fin 2, ∑ w : Fin (2 ^ n), if i = a then f a w else 0) =
          ∑ w : Fin (2 ^ n), f i w := fun f => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [Ne.symm hai]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hterm_mat :
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') *
        idTensorMap (pinchSubgroup (coordSubgroup S)) (spinState n θ) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ =
      ∑ y : S → Fin 2,
        vecMulVec
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              (spinKrausMain n θ S y' * coordProj S y)) *ᵥ spinPsiVec n θ)
          (star (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              (spinKrausMain n θ S y' * coordProj S y)) *ᵥ spinPsiVec n θ)) := by
    rw [hES, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hM : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinKrausMain n θ S y' * coordProj S y) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have hMh : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y)ᴴ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinKrausMain n θ S y' * coordProj S y))ᴴ := by
      rw [← conjTranspose_mul, hM]
    have hconj : ∀ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin (2 ^ n)) ℂ)
        (w : Fin 2 × Fin (2 ^ n) → ℂ),
        A * vecMulVec w (star w) * Aᴴ = vecMulVec (A *ᵥ w) (star (A *ᵥ w)) := fun A w => by
      ext p q
      simp only [vecMulVec, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        conjTranspose_apply, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    calc ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') *
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y) * spinState n θ *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y)ᴴ) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ
        = (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y)) * spinState n θ *
            (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ coordProj S y)ᴴ *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinKrausMain n θ S y' * coordProj S y)) *
            spinState n θ *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinKrausMain n θ S y' * coordProj S y))ᴴ := by
            rw [hM, hMh]
      _ = _ := hconj _ _
  rw [hterm_mat, hlin, Finset.sum_eq_single y']
  · obtain ⟨h0, h1⟩ := spinKrausMain_mulVec_proj_ket hn hθ0 hθ1 hS y' y'
    simp only [↓reduceIte] at h0 h1
    have hvec : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (spinKrausMain n θ S y' * coordProj S y')) *ᵥ spinPsiVec n θ) =
        if Even (subWeight y') then
          fun p : Fin 2 × Fin 2 =>
            if p = (0, 0) then ((subAlpha θ y' * ae / Real.sqrt 2 : ℝ) : ℂ)
            else if p = (1, 1) then ((subAlpha θ y' * be / Real.sqrt 2 : ℝ) : ℂ) else 0
        else
          fun p : Fin 2 × Fin 2 =>
            if p = (0, 0) then ((subAlpha θ y' * ao / Real.sqrt 2 : ℝ) : ℂ)
            else if p = (1, 1) then ((subAlpha θ y' * bo / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
      ext ⟨i, j⟩
      rw [hact]
      by_cases he : Even (subWeight y')
      · rw [ite_eq_left he]
        rw [ite_eq_left he] at h0 h1
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi; subst hj
          simp only [↓reduceIte, h0, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          change (Real.sqrt 2)⁻¹ * (subAlpha θ y' * ae) = subAlpha θ y' * ae / Real.sqrt 2
          ring
        · subst hi; have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1; simp [h0]
        · subst hj; have hi1 : i = 1 := by fin_cases i <;> simp_all
          subst hi1; simp [h1]
        · have hi1 : i = 1 := by fin_cases i <;> simp_all
          have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hi1; subst hj1
          simp only [Prod.mk.injEq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_self,
            ↓reduceIte, h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          change (Real.sqrt 2)⁻¹ * (subAlpha θ y' * be) = subAlpha θ y' * be / Real.sqrt 2
          ring
      · rw [ite_eq_right he]
        rw [ite_eq_right he] at h0 h1
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi; subst hj
          simp only [↓reduceIte, h0, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          change (Real.sqrt 2)⁻¹ * (subAlpha θ y' * ao) = subAlpha θ y' * ao / Real.sqrt 2
          ring
        · subst hi; have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hj1; simp [h0]
        · subst hj; have hi1 : i = 1 := by fin_cases i <;> simp_all
          subst hi1; simp [h1]
        · have hi1 : i = 1 := by fin_cases i <;> simp_all
          have hj1 : j = 1 := by fin_cases j <;> simp_all
          subst hi1; subst hj1
          simp only [Prod.mk.injEq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_self,
            ↓reduceIte, h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          change (Real.sqrt 2)⁻¹ * (subAlpha θ y' * bo) = subAlpha θ y' * bo / Real.sqrt 2
          ring
    rw [hvec]
    by_cases he : Even (subWeight y')
    · rw [ite_eq_left he, ite_eq_left he, bellFidelity_vecMulVec_real]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hs2]; ring
    · rw [ite_eq_right he, ite_eq_right he, bellFidelity_vecMulVec_real]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hs2]; ring
  · intro y _ hyne
    obtain ⟨h0, h1⟩ := spinKrausMain_mulVec_proj_ket hn hθ0 hθ1 hS y' y
    rw [ite_eq_right (Ne.symm hyne)] at h0 h1
    have hvec0 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          (spinKrausMain n θ S y' * coordProj S y)) *ᵥ spinPsiVec n θ) = 0 := by
      ext ⟨i, j⟩
      rw [hact]
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1; simp [h1]
    rw [hvec0]
    have h0m :
        vecMulVec (0 : Fin 2 × Fin 2 → ℂ) (star (0 : Fin 2 × Fin 2 → ℂ)) = 0 := by
      ext p q; simp [vecMulVec]
    rw [h0m]; simp [bellFidelity]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition `prop:spin` (entanglement fidelity lower bound)**:
for `0 < θ < π / 4` and `S ⊆ Fin n` with `S.card < n`, applying `spinDecoder n θ S` after
completely dephasing `S` (`pinchSubgroup (coordSubgroup S)`) gives entanglement fidelity at least
`spinFidelityFormula n S.card θ`. -/
theorem bellFidelity_spinDecoder_ge {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4)
    {S : Finset (Fin n)} (hS : S.card < n) :
    spinFidelityFormula n S.card θ ≤
      bellFidelity (idTensorMap (spinDecoder n θ S)
        (idTensorMap (pinchSubgroup (coordSubgroup S)) (spinState n θ))) := by
  have hn : 1 ≤ n := by omega
  have hγ := cos_two_mul_bounds hθ0 hθ1
  set γ := Real.cos (2 * θ)
  set v := γ ^ n
  set u := γ ^ (n - S.card)
  set ae := Real.sqrt ((1 + u) / (1 + v))
  set be := Real.sqrt ((1 - u) / (1 - v))
  set ao := Real.sqrt ((1 - u) / (1 + v))
  set bo := Real.sqrt ((1 + u) / (1 - v))
  have hvlt : v < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hult : u < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hv_pos : 0 < 1 + v := by have := pow_pos hγ.1 n; linarith
  have hv_sub : 0 < 1 - v := by linarith
  have hu_pos : 0 < 1 + u := by have := pow_pos hγ.1 (n - S.card); linarith
  have hu_sub : 0 < 1 - u := by linarith
  set ρS := idTensorMap (pinchSubgroup (coordSubgroup S)) (spinState n θ)
  have hρS_psd : ρS.PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) (isKrausCPTP_pinchSubgroup _)).map_posSemidef
      (spinState_posSemidef n θ)
  have hDS : idTensorMap (spinDecoder n θ S) ρS =
      (∑ y' : S → Fin 2,
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') * ρS *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ) +
      (∑ x : Fin (2 ^ n),
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x) * ρS *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x)ᴴ) := by
    have hfun : spinDecoder n θ S =
        (∑ y' : S → Fin 2, singleKrausMap (spinKrausMain n θ S y')) +
          (∑ x : Fin (2 ^ n), singleKrausMap (spinKrausComp n θ S x)) := by
      ext X i j
      simp [spinDecoder, singleKrausMap_apply]
    rw [hfun]
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [idTensorMap_apply, LinearMap.add_apply, LinearMap.sum_apply, Matrix.add_apply,
      Matrix.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      exact congrFun (congrFun
        (idTensorMap_singleKrausMap_eq_kron (spinKrausMain n θ S s) ρS) (i, x)) (j, y)
    · refine Finset.sum_congr rfl fun s _ => ?_
      exact congrFun (congrFun
        (idTensorMap_singleKrausMap_eq_kron (spinKrausComp n θ S s) ρS) (i, x)) (j, y)
  have hcomp_nn : 0 ≤ bellFidelity (∑ x : Fin (2 ^ n),
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x) * ρS *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x)ᴴ) := by
    have hpsd : (∑ x : Fin (2 ^ n),
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x) * ρS *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x)ᴴ).PosSemidef := by
      refine Finset.sum_induction _
        (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
        fun x _ => hρS_psd.mul_mul_conjTranspose_same _
    have hΩ : (omegaProj 2).PosSemidef := by
      have : omegaProj 2 = vecMulVec (omegaVec 2) (star (omegaVec 2)) := by
        ext ⟨a, b⟩ ⟨c, e⟩; simp [omegaProj_apply, vecMulVec]
      rw [this]; exact posSemidef_vecMulVec_self_star _
    unfold bellFidelity
    have htr := hΩ.trace_mul_nonneg hpsd
    exact (Complex.nonneg_iff.mp htr).1
  have hmain_eq : bellFidelity (∑ y' : S → Fin 2,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') * ρS *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ) =
      ∑ y : S → Fin 2,
        (if Even (subWeight y) then (subAlpha θ y) ^ 2 * (ae + be) ^ 2 / 4
         else (subAlpha θ y) ^ 2 * (ao + bo) ^ 2 / 4) := by
    have hlin : ∀ f : (S → Fin 2) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        bellFidelity (∑ i : S → Fin 2, f i) = ∑ i : S → Fin 2, bellFidelity (f i) := fun f => by
      unfold bellFidelity
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    rw [hlin]
    exact Finset.sum_congr rfl fun y' _ => bellFidelity_spinDecoder_branch hn hθ0 hθ1 hS y'
  -- Rewrite the sum into `spinFidelityFormula n S.card θ`.
  have hsum_eq : (∑ y : S → Fin 2,
        (if Even (subWeight y) then (subAlpha θ y) ^ 2 * (ae + be) ^ 2 / 4
         else (subAlpha θ y) ^ 2 * (ao + bo) ^ 2 / 4)) =
      spinFidelityFormula n S.card θ := by
    have hsplit : ∀ y : S → Fin 2,
        (if Even (subWeight y) then (subAlpha θ y) ^ 2 * (ae + be) ^ 2 / 4
         else (subAlpha θ y) ^ 2 * (ao + bo) ^ 2 / 4) =
        (if Even (subWeight y) then subAlpha θ y ^ 2 else 0) * ((ae + be) ^ 2 / 4) +
          (if Odd (subWeight y) then subAlpha θ y ^ 2 else 0) * ((ao + bo) ^ 2 / 4) := fun y => by
      by_cases he : Even (subWeight y)
      · have hno : ¬ Odd (subWeight y) := Nat.not_odd_iff_even.mpr he
        simp [he, hno]; ring
      · have ho : Odd (subWeight y) := Nat.not_even_iff_odd.mp he
        simp [he, ho]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_subAlpha_sq_even,
      sum_subAlpha_sq_odd]
    unfold spinFidelityFormula
    dsimp only
    have hae2 : ae ^ 2 = (1 + u) / (1 + v) := Real.sq_sqrt (by positivity)
    have hbe2 : be ^ 2 = (1 - u) / (1 - v) := Real.sq_sqrt (by positivity)
    have hao2 : ao ^ 2 = (1 - u) / (1 + v) := Real.sq_sqrt (by positivity)
    have hbo2 : bo ^ 2 = (1 + u) / (1 - v) := Real.sq_sqrt (by positivity)
    have hpow : γ ^ S.card * u = v := by
      rw [show u = γ ^ (n - S.card) from rfl, ← pow_add, Nat.add_sub_of_le hS.le]
    have hnorm : ((1 + γ ^ S.card) / 2) * (ae ^ 2 + be ^ 2) +
        ((1 - γ ^ S.card) / 2) * (ao ^ 2 + bo ^ 2) = 2 := by
      rw [hae2, hbe2, hao2, hbo2]
      have hne1 : 1 + v ≠ 0 := hv_pos.ne'
      have hne2 : 1 - v ≠ 0 := hv_sub.ne'
      field_simp [hne1, hne2]
      rw [← hpow]; ring
    change ((1 + γ ^ S.card) / 2) * ((ae + be) ^ 2 / 4) +
        ((1 - γ ^ S.card) / 2) * ((ao + bo) ^ 2 / 4) =
      1 - (1 / 4) * (((1 + γ ^ S.card) / 2) * (ae - be) ^ 2 +
        ((1 - γ ^ S.card) / 2) * (ao - bo) ^ 2)
    have hid : ((1 + γ ^ S.card) / 2) * ((ae + be) ^ 2 / 4) +
        ((1 - γ ^ S.card) / 2) * ((ao + bo) ^ 2 / 4) -
        (1 - (1 / 4) * (((1 + γ ^ S.card) / 2) * (ae - be) ^ 2 +
          ((1 - γ ^ S.card) / 2) * (ao - bo) ^ 2)) =
        (1 / 2) * (((1 + γ ^ S.card) / 2) * (ae ^ 2 + be ^ 2) +
          ((1 - γ ^ S.card) / 2) * (ao ^ 2 + bo ^ 2) - 2) := by ring
    rw [hnorm, sub_self, mul_zero] at hid
    exact sub_eq_zero.mp hid
  rw [hDS]
  have hadd : bellFidelity ((∑ y' : S → Fin 2,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') * ρS *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ) +
      (∑ x : Fin (2 ^ n),
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x) * ρS *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x)ᴴ)) =
      bellFidelity (∑ y' : S → Fin 2,
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y') * ρS *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausMain n θ S y')ᴴ) +
      bellFidelity (∑ x : Fin (2 ^ n),
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x) * ρS *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ spinKrausComp n θ S x)ᴴ) := by
    unfold bellFidelity
    rw [Matrix.mul_add, trace_add, Complex.add_re]
  rw [hadd, hmain_eq, hsum_eq]
  linarith

end PartialDephasingDecoder

/-! ### Algebraic infidelity bound and coherence bound -/

section Bounds

private lemma sub_sq_le_sq_sub_div_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ^ 2 + b ^ 2) :
    (a - b) ^ 2 ≤ (a ^ 2 - b ^ 2) ^ 2 / (a ^ 2 + b ^ 2) := by
  rw [le_div_iff₀ hab]
  have h1 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have h2 : (a - b) ^ 2 * (a + b) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (a - b)]

/-- **Proposition `prop:spin` (algebraic infidelity bound)**:
for `0 < θ < π / 4` and `k < n`, with `γ = cos (2 θ)`, `v = γ ^ n`, `u = γ ^ (n - k)`,
`1 - F_S ≤ 2 u² / ((1 - v²) (1 - u))`. -/
theorem one_sub_spinFidelityFormula_le {n k : ℕ} (hk : k < n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) :
    1 - spinFidelityFormula n k θ ≤
      2 * (Real.cos (2 * θ) ^ (n - k)) ^ 2 /
        ((1 - (Real.cos (2 * θ) ^ n) ^ 2) * (1 - Real.cos (2 * θ) ^ (n - k))) := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  set γ := Real.cos (2 * θ)
  set v := γ ^ n
  set u := γ ^ (n - k)
  set We := (1 + γ ^ k) / 2
  set Wo := (1 - γ ^ k) / 2
  set ae := Real.sqrt ((1 + u) / (1 + v))
  set be := Real.sqrt ((1 - u) / (1 - v))
  set ao := Real.sqrt ((1 - u) / (1 + v))
  set bo := Real.sqrt ((1 + u) / (1 - v))
  have hv0 : 0 < v := pow_pos hγ.1 n
  have hu0 : 0 < u := pow_pos hγ.1 (n - k)
  have hv1 : v < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hu1 : u < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have hgk1 : γ ^ k ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
  have hvu : v ≤ u := by
    have hpow : v = γ ^ k * u := by
      rw [show u = γ ^ (n - k) from rfl, ← pow_add, Nat.add_sub_of_le hk.le]
    nlinarith
  have h1v2 : 0 < 1 - v ^ 2 := by nlinarith
  have h1u : 0 < 1 - u := by linarith
  have hae2 : ae ^ 2 = (1 + u) / (1 + v) := Real.sq_sqrt (by positivity)
  have hbe2 : be ^ 2 = (1 - u) / (1 - v) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hao2 : ao ^ 2 = (1 - u) / (1 + v) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hbo2 : bo ^ 2 = (1 + u) / (1 - v) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hsum_e : ae ^ 2 + be ^ 2 = 2 * (1 - u * v) / (1 - v ^ 2) := by
    rw [hae2, hbe2]
    have hne1 : 1 + v ≠ 0 := by linarith
    have hne2 : 1 - v ≠ 0 := by linarith
    have hne3 : 1 - v ^ 2 ≠ 0 := h1v2.ne'
    field_simp [hne1, hne2, hne3]; ring
  have hdiff_e : ae ^ 2 - be ^ 2 = 2 * (u - v) / (1 - v ^ 2) := by
    rw [hae2, hbe2]
    have hne1 : 1 + v ≠ 0 := by linarith
    have hne2 : 1 - v ≠ 0 := by linarith
    have hne3 : 1 - v ^ 2 ≠ 0 := h1v2.ne'
    field_simp [hne1, hne2, hne3]; ring
  have hsum_o : ao ^ 2 + bo ^ 2 = 2 * (1 + u * v) / (1 - v ^ 2) := by
    rw [hao2, hbo2]
    have hne1 : 1 + v ≠ 0 := by linarith
    have hne2 : 1 - v ≠ 0 := by linarith
    have hne3 : 1 - v ^ 2 ≠ 0 := h1v2.ne'
    field_simp [hne1, hne2, hne3]; ring
  have hdiff_o : ao ^ 2 - bo ^ 2 = -(2 * (u + v)) / (1 - v ^ 2) := by
    rw [hao2, hbo2]
    have hne1 : 1 + v ≠ 0 := by linarith
    have hne2 : 1 - v ≠ 0 := by linarith
    have hne3 : 1 - v ^ 2 ≠ 0 := h1v2.ne'
    field_simp [hne1, hne2, hne3]; ring
  have h1uv : 0 < 1 - u * v := by nlinarith
  have h1uv_ge : 1 - u ≤ 1 - u * v := by nlinarith
  have he_bd : (ae - be) ^ 2 ≤ 8 * u ^ 2 / ((1 - v ^ 2) * (1 - u)) := by
    have h1 := sub_sq_le_sq_sub_div_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [hsum_e]; positivity)
    rw [hdiff_e, hsum_e] at h1
    have hsimp : (2 * (u - v) / (1 - v ^ 2)) ^ 2 / (2 * (1 - u * v) / (1 - v ^ 2)) =
        2 * (u - v) ^ 2 / ((1 - v ^ 2) * (1 - u * v)) := by
      field_simp [h1v2.ne', h1uv.ne']
    rw [hsimp] at h1
    refine h1.trans ?_
    have hnum : 2 * (u - v) ^ 2 ≤ 8 * u ^ 2 := by nlinarith
    have hden : (1 - v ^ 2) * (1 - u) ≤ (1 - v ^ 2) * (1 - u * v) := by nlinarith
    calc 2 * (u - v) ^ 2 / ((1 - v ^ 2) * (1 - u * v))
        ≤ 8 * u ^ 2 / ((1 - v ^ 2) * (1 - u * v)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 8 * u ^ 2 / ((1 - v ^ 2) * (1 - u)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have ho_bd : (ao - bo) ^ 2 ≤ 8 * u ^ 2 / ((1 - v ^ 2) * (1 - u)) := by
    have h1 := sub_sq_le_sq_sub_div_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [hsum_o]; positivity)
    rw [hdiff_o, hsum_o] at h1
    have h1puv : 0 < 1 + u * v := by positivity
    have hsimp : (-(2 * (u + v)) / (1 - v ^ 2)) ^ 2 / (2 * (1 + u * v) / (1 - v ^ 2)) =
        2 * (u + v) ^ 2 / ((1 - v ^ 2) * (1 + u * v)) := by
      field_simp [h1v2.ne', h1puv.ne']
    rw [hsimp] at h1
    refine h1.trans ?_
    have hnum : 2 * (u + v) ^ 2 ≤ 8 * u ^ 2 := by nlinarith
    have hden : (1 - v ^ 2) * (1 - u) ≤ (1 - v ^ 2) * (1 + u * v) := by nlinarith
    calc 2 * (u + v) ^ 2 / ((1 - v ^ 2) * (1 + u * v))
        ≤ 8 * u ^ 2 / ((1 - v ^ 2) * (1 + u * v)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 8 * u ^ 2 / ((1 - v ^ 2) * (1 - u)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hgk0 : 0 ≤ γ ^ k := pow_nonneg hγ.1.le k
  have hWe0 : 0 ≤ We := by change 0 ≤ (1 + γ ^ k) / 2; linarith
  have hWo0 : 0 ≤ Wo := by change 0 ≤ (1 - γ ^ k) / 2; linarith
  have hWsum : We + Wo = 1 := by ring
  unfold spinFidelityFormula
  dsimp only
  change 1 - (1 - 1 / 4 * (We * (ae - be) ^ 2 + Wo * (ao - bo) ^ 2)) ≤
    2 * u ^ 2 / ((1 - v ^ 2) * (1 - u))
  have hcomb : We * (ae - be) ^ 2 + Wo * (ao - bo) ^ 2 ≤
      (We + Wo) * (8 * u ^ 2 / ((1 - v ^ 2) * (1 - u))) := by
    nlinarith [mul_le_mul_of_nonneg_left he_bd hWe0, mul_le_mul_of_nonneg_left ho_bd hWo0]
  rw [hWsum, one_mul] at hcomb
  have h84 : (1 / 4 : ℝ) * (8 * u ^ 2 / ((1 - v ^ 2) * (1 - u))) =
      2 * u ^ 2 / ((1 - v ^ 2) * (1 - u)) := by ring
  linarith

private lemma stateEntropy_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → ℝ) :
    stateEntropy (Matrix.diagonal fun k => (p k : ℂ)) = ∑ k, Real.negMulLog (p k) := by
  have hH : (Matrix.diagonal fun k => (p k : ℂ)).IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal, h, Ne.symm h]
  rw [stateEntropy_eq hH, vonNeumannEntropy_eq_neg_trace_mul_log hH, CFC.log,
    Matrix.cfc_diagonal p Real.log ((Set.finite_range p).continuousOn _),
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog]
  ring

private lemma sum_negMulLog_spinAlpha_sq (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) :
    ∑ x : Fin n → Fin 2, Real.negMulLog (spinAlpha n θ x ^ 2) =
      (n : ℝ) * DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have h1s : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hlog : ∀ x : Fin n → Fin 2,
      Real.log (spinAlpha n θ x ^ 2) =
        ∑ i : Fin n, Real.log (if x i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2) :=
    fun x => by
      unfold spinAlpha
      rw [← Finset.prod_pow, Real.log_prod]
      · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
      · intro i _; split_ifs <;> positivity
  have hterm : ∀ x : Fin n → Fin 2,
      Real.negMulLog (spinAlpha n θ x ^ 2) =
        ∑ i : Fin n, -(spinAlpha n θ x ^ 2 *
          Real.log (if x i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2)) := fun x => by
    rw [Real.negMulLog, hlog, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ x : Fin n → Fin 2, -(spinAlpha n θ x ^ 2 *
        Real.log (if x i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2))) =
      DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) := fun i => by
    -- Split `Fin n` into `{i}` and `univ \ {i}`.
    let Si : Finset (Fin n) := {i}
    rw [← Fintype.sum_equiv (bitsSplitEquiv Si)
      (fun p => -(spinAlpha n θ (bitsSplitEquiv Si p) ^ 2 *
        Real.log (if bitsSplitEquiv Si p i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2)))
      (fun x => -(spinAlpha n θ x ^ 2 *
        Real.log (if x i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2))) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hsplit : ∀ (y : Si → Fin 2) (z : (Finset.univ \ Si : Finset (Fin n)) → Fin 2),
        -(spinAlpha n θ (bitsSplitEquiv Si (y, z)) ^ 2 *
          Real.log (if bitsSplitEquiv Si (y, z) i = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2)) =
        (-(subAlpha θ y ^ 2 *
          Real.log (if y ⟨i, Finset.mem_singleton_self i⟩ = 0
            then Real.cos θ ^ 2 else Real.sin θ ^ 2))) * subAlpha θ z ^ 2 := fun y z => by
      rw [spinAlpha_bitsSplitEquiv]
      have hbi : bitsSplitEquiv Si (y, z) i = y ⟨i, Finset.mem_singleton_self i⟩ := by
        have hi : i ∈ Si := Finset.mem_singleton_self i
        simp [bitsSplitEquiv, hi]
      rw [hbi]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, sum_subAlpha_sq, mul_one]
    let e1 : Fin 2 ≃ (Si → Fin 2) :=
      { toFun := fun b _ => b
        invFun := fun y => y ⟨i, Finset.mem_singleton_self i⟩
        left_inv := fun _ => rfl
        right_inv := fun y => by
          funext ⟨j, hj⟩
          have hji : j = i := Finset.mem_singleton.mp hj
          subst hji; rfl }
    rw [← Fintype.sum_equiv e1
      (fun b => -(subAlpha θ (e1 b) ^ 2 *
        Real.log (if b = 0 then Real.cos θ ^ 2 else Real.sin θ ^ 2)))
      (fun y => -(subAlpha θ y ^ 2 *
        Real.log (if y ⟨i, Finset.mem_singleton_self i⟩ = 0
          then Real.cos θ ^ 2 else Real.sin θ ^ 2))) (fun _ => rfl)]
    rw [Fin.sum_univ_two]
    have hsub0 : subAlpha θ (e1 0) = Real.cos θ := by
      unfold subAlpha
      have hcard : (Finset.univ : Finset Si) = {⟨i, Finset.mem_singleton_self i⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hj
      rw [hcard, Finset.prod_singleton]
      simp [e1]
    have hsub1 : subAlpha θ (e1 1) = Real.sin θ := by
      unfold subAlpha
      have hcard : (Finset.univ : Finset Si) = {⟨i, Finset.mem_singleton_self i⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hj
      rw [hcard, Finset.prod_singleton]
      simp [e1]
    rw [hsub0, hsub1]
    unfold DephasingStorageClifford.binEntropy Real.negMulLog
    rw [h1s]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Proposition `prop:spin` (tight coherence bound)**:
`D(ψ ‖ E ψ) ≤ n * h(sin² θ) / (1 - v)`, where `E = idTensorMap (dephN 0 n)` and `v = cos(2θ)^n`.
(The exact log-normalization sum contributes `(1/2) log(1 - v²) ≤ 0`.) -/
theorem spinState_coherence_le_tight {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) :
    quantumRelativeEntropy (spinState n θ) (idTensorMap (dephN 0 n) (spinState n θ)) ≤
      (n : ℝ) * DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) /
        (1 - Real.cos (2 * θ) ^ n) := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  set v := Real.cos (2 * θ) ^ n
  have hv0 : 0 < v := pow_pos hγ.1 n
  have hv1 : v < 1 := pow_lt_one₀ hγ.1.le hγ.2 (by omega)
  have h1pv : 0 < 1 + v := by linarith
  have h1mv : 0 < 1 - v := by linarith
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  -- `D(ψ ‖ E ψ) = S(E ψ) - S(ψ) ≤ S(E ψ)`.
  rw [quantumRelativeEntropy_dephN_zero_eq (spinState_posSemidef n θ)]
  have hS0 : 0 ≤ stateEntropy (spinState n θ) :=
    stateEntropy_nonneg (spinState_posSemidef n θ) (spinState_trace hn hθ0 hθ1)
  -- `E ψ` is strictly diagonal in `Fin 2 × Fin (2 ^ n)`.
  let d : Fin 2 × Fin (2 ^ n) → ℝ := fun ⟨i, u⟩ =>
    let x := (bitsEquiv n).symm u
    if i = 0 then
      if Even (bitWeight x) then spinAlpha n θ x ^ 2 / (1 + v) else 0
    else
      if Odd (bitWeight x) then spinAlpha n θ x ^ 2 / (1 - v) else 0
  have hE_diag : idTensorMap (dephN 0 n) (spinState n θ) =
      Matrix.diagonal fun p => (d p : ℂ) := by
    ext ⟨i, u⟩ ⟨j, w⟩
    simp only [idTensorMap_apply, dephN, schur_apply, wt_zero, bipartiteBlock_apply,
      Matrix.diagonal_apply]
    by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte, one_mul]
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          (1 / 2 : ℂ) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num)]
        norm_num
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj
        simp only [↓reduceIte, spinState, vecMulVec, Matrix.of_apply, Pi.star_apply, spinPsiVec,
          spinKet0_apply hθ0 hθ1, d]
        by_cases he : Even (bitWeight ((bitsEquiv n).symm u))
        · rw [ite_eq_left he, ite_eq_left he, star_mul', Complex.star_def, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (2 / (1 + v)) : ℝ) : ℂ) *
              ((Real.sqrt (2 / (1 + v)) : ℝ) : ℂ) = ((2 / (1 + v) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (2 / (1 + v)) * spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ) *
                ((starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt (2 / (1 + v)) * spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ))
              = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ((((Real.sqrt (2 / (1 + v)) : ℝ) : ℂ) *
                    ((Real.sqrt (2 / (1 + v)) : ℝ) : ℂ)) *
                  ((spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ) ^ 2) := by
                  simp only [Complex.ofReal_mul, Complex.star_def]; ring
            _ = (1 / 2 : ℂ) * (((2 / (1 + v) : ℝ) : ℂ) *
                  ((spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ) ^ 2) := by rw [hs2, hsq]
            _ = _ := by push_cast; ring
        · simp [he]
      · subst hi
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        subst hj1
        have hne : ((0 : Fin 2), u) ≠ ((1 : Fin 2), u) := by simp
        rw [ite_eq_right hne]
        simp only [spinState, vecMulVec, Matrix.of_apply, Pi.star_apply, spinPsiVec, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, spinKet0_apply hθ0 hθ1,
          spinKet1_apply hn hθ0 hθ1]
        by_cases he : Even (bitWeight ((bitsEquiv n).symm u))
        · have hno : ¬ Odd (bitWeight ((bitsEquiv n).symm u)) := Nat.not_odd_iff_even.mpr he
          simp [he, hno]
        · simp [he]
      · subst hj
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        have hne : ((1 : Fin 2), u) ≠ ((0 : Fin 2), u) := by simp
        rw [ite_eq_right hne]
        simp only [spinState, vecMulVec, Matrix.of_apply, Pi.star_apply, spinPsiVec, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, spinKet0_apply hθ0 hθ1,
          spinKet1_apply hn hθ0 hθ1]
        by_cases he : Even (bitWeight ((bitsEquiv n).symm u))
        · have hno : ¬ Odd (bitWeight ((bitsEquiv n).symm u)) := Nat.not_odd_iff_even.mpr he
          simp [he, hno]
        · simp [he]
      · have hi1 : i = 1 := by fin_cases i <;> simp_all
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        subst hi1; subst hj1
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, spinState, vecMulVec,
          Matrix.of_apply, Pi.star_apply, spinPsiVec, spinKet1_apply hn hθ0 hθ1, d]
        by_cases ho : Odd (bitWeight ((bitsEquiv n).symm u))
        · rw [ite_eq_left ho, ite_eq_left ho, star_mul', Complex.star_def, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (2 / (1 - v)) : ℝ) : ℂ) *
              ((Real.sqrt (2 / (1 - v)) : ℝ) : ℂ) = ((2 / (1 - v) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (2 / (1 - v)) * spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ) *
                ((starRingEnd ℂ) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt (2 / (1 - v)) * spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ))
              = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ((((Real.sqrt (2 / (1 - v)) : ℝ) : ℂ) *
                    ((Real.sqrt (2 / (1 - v)) : ℝ) : ℂ)) *
                  ((spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ) ^ 2) := by
                  simp only [Complex.ofReal_mul, Complex.star_def]; ring
            _ = (1 / 2 : ℂ) * (((2 / (1 - v) : ℝ) : ℂ) *
                  ((spinAlpha n θ ((bitsEquiv n).symm u) : ℝ) : ℂ) ^ 2) := by rw [hs2, hsq]
            _ = _ := by push_cast; ring
        · simp [ho]
    · have hne : (i, u) ≠ (j, w) := fun h => huw (congrArg Prod.snd h)
      simp [huw, hne]
  have hSE : stateEntropy (idTensorMap (dephN 0 n) (spinState n θ)) =
      ∑ x : Fin n → Fin 2,
        Real.negMulLog (spinAlpha n θ x ^ 2 / (if Even (bitWeight x) then 1 + v else 1 - v)) := by
    rw [hE_diag, stateEntropy_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.sum_add_distrib]
    rw [← Fintype.sum_equiv (bitsEquiv n)
      (fun x => Real.negMulLog (d (0, bitsEquiv n x)) + Real.negMulLog (d (1, bitsEquiv n x)))
      (fun u => Real.negMulLog (d (0, u)) + Real.negMulLog (d (1, u))) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [d, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Equiv.symm_apply_apply]
    by_cases he : Even (bitWeight x)
    · have hno : ¬ Odd (bitWeight x) := Nat.not_odd_iff_even.mpr he
      simp [he, hno, Real.negMulLog_zero]
    · have ho : Odd (bitWeight x) := Nat.not_even_iff_odd.mp he
      simp [he, ho, Real.negMulLog_zero]
  have hSE_le : stateEntropy (idTensorMap (dephN 0 n) (spinState n θ)) ≤
      (n : ℝ) * DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) / (1 - v) := by
    rw [hSE]
    have hpos_a : ∀ x : Fin n → Fin 2, 0 < spinAlpha n θ x ^ 2 := fun x => by
      have ha : 0 < spinAlpha n θ x :=
        Finset.prod_pos fun i _ => by split_ifs <;> assumption
      positivity
    have hle1_a : ∀ x : Fin n → Fin 2, spinAlpha n θ x ^ 2 ≤ 1 := fun x => by
      unfold spinAlpha
      rw [← Finset.prod_pow]
      exact Finset.prod_le_one₀ (fun i _ => by split_ifs <;> positivity)
        (fun i _ => by split_ifs <;> nlinarith [Real.sin_sq_add_cos_sq θ])
    -- Split `negMulLog (p_x / c_x) = negMulLog(p_x) / c_x + (p_x / c_x) * log(c_x)`.
    have hsplit : ∀ x : Fin n → Fin 2,
        Real.negMulLog (spinAlpha n θ x ^ 2 / (if Even (bitWeight x) then 1 + v else 1 - v)) =
          Real.negMulLog (spinAlpha n θ x ^ 2) / (if Even (bitWeight x) then 1 + v else 1 - v) +
          (spinAlpha n θ x ^ 2 / (if Even (bitWeight x) then 1 + v else 1 - v)) *
            Real.log (if Even (bitWeight x) then 1 + v else 1 - v) := fun x => by
      have hcpos : 0 < (if Even (bitWeight x) then 1 + v else 1 - v) := by
        split_ifs <;> linarith
      unfold Real.negMulLog
      rw [Real.log_div (hpos_a x).ne' hcpos.ne']
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpart1 : (∑ x : Fin n → Fin 2,
        Real.negMulLog (spinAlpha n θ x ^ 2) / (if Even (bitWeight x) then 1 + v else 1 - v)) ≤
        (n : ℝ) * DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) / (1 - v) := by
      rw [← sum_negMulLog_spinAlpha_sq n hθ0 hθ1, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← div_eq_mul_inv]
      have hnn : 0 ≤ Real.negMulLog (spinAlpha n θ x ^ 2) :=
        Real.negMulLog_nonneg (hpos_a x).le (hle1_a x)
      by_cases he : Even (bitWeight x)
      · rw [ite_eq_left he]
        exact div_le_div_of_nonneg_left hnn h1mv (by linarith)
      · rw [ite_eq_right he]
    have hpart2 : (∑ x : Fin n → Fin 2,
        (spinAlpha n θ x ^ 2 / (if Even (bitWeight x) then 1 + v else 1 - v)) *
          Real.log (if Even (bitWeight x) then 1 + v else 1 - v)) ≤ 0 := by
      have hterm2 : ∀ x : Fin n → Fin 2,
          (spinAlpha n θ x ^ 2 / (if Even (bitWeight x) then 1 + v else 1 - v)) *
            Real.log (if Even (bitWeight x) then 1 + v else 1 - v) =
          (if Even (bitWeight x) then spinAlpha n θ x ^ 2 else 0) * (Real.log (1 + v) / (1 + v)) +
            (if Odd (bitWeight x) then spinAlpha n θ x ^ 2 else 0) *
              (Real.log (1 - v) / (1 - v)) := fun x => by
        by_cases he : Even (bitWeight x)
        · have hno : ¬ Odd (bitWeight x) := Nat.not_odd_iff_even.mpr he
          simp [he, hno]; ring
        · have ho : Odd (bitWeight x) := Nat.not_even_iff_odd.mp he
          simp [he, ho]; ring
      simp_rw [hterm2, Finset.sum_add_distrib, ← Finset.sum_mul, sum_spinAlpha_sq_even,
        sum_spinAlpha_sq_odd]
      have hval : (1 + v) / 2 * (Real.log (1 + v) / (1 + v)) +
          (1 - v) / 2 * (Real.log (1 - v) / (1 - v)) =
          Real.log (1 - v ^ 2) / 2 := by
        have hmul : (1 + v) * (1 - v) = 1 - v ^ 2 := by ring
        rw [← hmul, Real.log_mul h1pv.ne' h1mv.ne']
        field_simp [h1pv.ne', h1mv.ne']
      rw [hval]
      have hlog_neg : Real.log (1 - v ^ 2) ≤ 0 :=
        Real.log_nonpos (by nlinarith) (by nlinarith)
      linarith
    linarith
  linarith

/-- **Proposition `prop:spin` (coherence bound as stated in `bgh-log-general.tex`)**:
`D(ψ ‖ E ψ) ≤ n * h(sin² θ) / (1 - v) + v`. -/
theorem spinState_coherence_le {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 4) :
    quantumRelativeEntropy (spinState n θ) (idTensorMap (dephN 0 n) (spinState n θ)) ≤
      (n : ℝ) * DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) /
        (1 - Real.cos (2 * θ) ^ n) + Real.cos (2 * θ) ^ n := by
  have hγ := cos_two_mul_bounds hθ0 hθ1
  have hv0 : 0 ≤ Real.cos (2 * θ) ^ n := pow_nonneg hγ.1.le n
  linarith [spinState_coherence_le_tight hn hθ0 hθ1]

/-- **Proposition `prop:spin`** (`docs/new-results/bgh-log-general.tex`): for `0 < θ < π / 4` and
any subset `S ⊆ Fin n` with `k = S.card < n`, letting `γ = cos (2 θ)`, `v = γ ^ n`,
`u = γ ^ (n - k)`:
1. there is a Kraus CPTP decoder `D_S` such that `bellFidelity ((id ⊗ D_S) (E_S ψ)) ≥ F_S`,
2. `1 - F_S ≤ 2 u² / ((1 - v²) (1 - u))`, and
3. `D(ψ ‖ E ψ) ≤ n * h(sin² θ) / (1 - v) + v`. -/
theorem proposition_spin {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 4)
    (S : Finset (Fin n)) (hS : S.card < n) :
    (∃ D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsKrausCPTP D ∧
      spinFidelityFormula n S.card θ ≤
        bellFidelity (idTensorMap D
          (idTensorMap (pinchSubgroup (coordSubgroup S)) (spinState n θ)))) ∧
    1 - spinFidelityFormula n S.card θ ≤
      2 * (Real.cos (2 * θ) ^ (n - S.card)) ^ 2 /
        ((1 - (Real.cos (2 * θ) ^ n) ^ 2) * (1 - Real.cos (2 * θ) ^ (n - S.card))) ∧
    quantumRelativeEntropy (spinState n θ) (idTensorMap (dephN 0 n) (spinState n θ)) ≤
      (n : ℝ) * DephasingStorageClifford.binEntropy (Real.sin θ ^ 2) /
        (1 - Real.cos (2 * θ) ^ n) + Real.cos (2 * θ) ^ n :=
  ⟨⟨spinDecoder n θ S, isKrausCPTP_spinDecoder hθ0 hθ1 hS,
      bellFidelity_spinDecoder_ge hθ0 hθ1 hS⟩,
    one_sub_spinFidelityFormula_le hS hθ0 hθ1,
    spinState_coherence_le (by omega) hθ0 hθ1⟩

end Bounds

end DephasingStorageGeneral
