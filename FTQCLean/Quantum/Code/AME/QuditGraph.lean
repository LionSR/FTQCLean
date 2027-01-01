/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.AME.QuditExistence

/-!
# Qudit Graph-State `AME(n, d)` Constructions and Complete Classification for `n ≤ 7`

This module proves a unified **ring graph-state purity theorem**
(`QCode.exists_isQuditPure_of_ringGraphState`): given any finite commutative ring `R` of order `d`
equipped with a nondegenerate additive phase character `χ : R → ℂ` and a symmetric adjacency matrix
`A : Fin n → Fin n → R` whose `k × (n - k)` off-diagonal blocks all have trivial left kernel, the
qudit graph state
`|G_A⟩ = d^{-n/2} ∑_{x : Fin n → R} χ(∑_{i < j} A_{ij} x_i x_j) |x⟩`
spans a pure `((n, 1, k + 1))_d` quantum code.

## Main results

* `QCode.exists_isQuditPure_of_ringGraphState`: general ring graph-state purity theorem over any
  finite commutative ring `R` with a nondegenerate additive character `χ : R → ℂ`.
* `QCode.exists_ame_one`, `QCode.exists_ame_two`, `QCode.exists_ame_three`,
  `QCode.exists_ame_five`, `QCode.exists_ame_six`: universal existence of `AME(n, d)` for every
  local dimension `d ≥ 1` at `n = 1, 2, 3, 5, 6` (via the unimodular integer graphs `K₂`, `K₃`,
  the 5-cycle `C₅`, and the triangular prism `K₃ □ K₂`).
* `QCode.exists_ame_le_six_iff`: complete classification of `AME(n, d)` for all `1 ≤ n ≤ 6` and
  all local dimensions `d ≥ 2` (`n ≠ 4 ∨ 3 ≤ d`).
* `QCode.exists_ame_seven_of_odd`, `QCode.exists_ame_seven_four`, `QCode.exists_ame_seven_eight`,
  `QCode.exists_ame_seven_of_mod_four_ne_two`: existence of `AME(7, d)` (`((7, 1, 4))_d`) for all
  odd `d ≥ 1` (via the `ℤ₇` circulant `{±1, ±2}` graph state), for `d = 4` and `d = 8` (via
  `GF(4)` and `GF(8)` circulant graph states), and hence for every `d ≥ 3` with `d % 4 ≠ 2` by
  tensor-product closure (`QCode.exists_isQuditPure_mul`).
* `QCode.exists_ame_seven_two_mul_of_odd`: existence of **`AME(7, 2q)` for every odd `q ≥ 3`**
  (in particular **`AME(7, 6)`**; Shi–Zhang–Zhao–Li) by pairing the two logical basis states
  `|0_L⟩, |1_L⟩` of the `[[7, 1, 3]]₂` Steane code with two locally `Z`-shifted copies of the
  `ℤ₇` circulant `{±1, ±2}` graph state whose cross-marginal vanishes on all seven Fano lines.
* `QCode.exists_ame_seven`, `QCode.exists_ame_seven_iff`, and `QCode.exists_ame_le_seven_iff`:
  **complete all-dimensions classification of `AME(7, d)` (`↔ 3 ≤ d`) and `AME(n, d)` for every
  `1 ≤ n ≤ 7` and every local dimension `d ≥ 2`** (`(n ≠ 4 ∧ n ≠ 7) ∨ 3 ≤ d`).

## References

* W. Helwig, *Absolutely maximally entangled qudit graph states*, arXiv:1306.2879 (2013), §III.
* F. Huber and M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  Quantum 4, 284 (2020), arXiv:1907.07733.
* F. Huber, O. Gühne, and J. Siewert, *Absolutely maximally entangled states of seven qubits do
  not exist*, Phys. Rev. Lett. 118, 200502 (2017), arXiv:1608.06228.
* F. Shi, L. Zhang, X. Zhao, and M.-S. Li, resolution of `AME(7, 2q)` for odd `q ≥ 3` via Steane
  logical states paired with odd-dimensional graph states.
-/

open Finset Matrix Module
open scoped BigOperators

namespace QCode

/-! ### General ring graph-state purity theorem -/

section RingGraphState

/-- A nondegenerate additive phase character on a finite commutative ring `R`. -/
structure RingPhaseChar (R : Type*) [CommRing R] [Fintype R] where
  toFun : R → ℂ
  map_zero : toFun 0 = 1
  map_add : ∀ x y : R, toFun (x + y) = toFun x * toFun y
  star_eq : ∀ x : R, star (toFun x) = toFun (-x)
  sum_mul_eq_zero : ∀ a : R, a ≠ 0 → ∑ y : R, toFun (a * y) = 0

private theorem RingPhaseChar.sum_dotProduct_eq_zero {R : Type*} [CommRing R] [Fintype R]
    (χ : RingPhaseChar R) {α : Type*} [Fintype α] [DecidableEq α]
    {z : α → R} (hz : z ≠ 0) :
    ∑ c : α → R, χ.toFun (∑ j : α, z j * c j) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, z i₀ ≠ 0 := Function.ne_iff.1 hz
  let e : (α → R) ≃ R × ({j : α // j ≠ i₀} → R) :=
    { toFun := fun r => (r i₀, fun j => r j.val)
      invFun := fun p j => if h : j = i₀ then p.fst else p.snd ⟨j, h⟩
      left_inv := fun r => by funext j; by_cases h : j = i₀ <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i j; simp [j.property] }
  rw [Fintype.sum_equiv e _ (fun p => χ.toFun (∑ j : α, z j * e.symm p j))
    (fun r => by rw [e.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ (a : R) (g : {j : α // j ≠ i₀} → R),
      χ.toFun (∑ j : α, z j * e.symm (a, g) j) =
      χ.toFun (z i₀ * a) * χ.toFun (∑ j : {j : α // j ≠ i₀}, z j.val * g j) := fun a g => by
    rw [← χ.map_add]
    congr 1
    rw [← add_sum_erase _ _ (mem_univ i₀)]
    congr 1
    · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    · refine sum_bij (fun j hj => ⟨j, (mem_erase.1 hj).1⟩) (fun _ _ => mem_univ _)
        (fun j₁ _ j₂ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.val, mem_erase.2 ⟨j.property, mem_univ _⟩, rfl⟩) fun j hj => ?_
      have hjne : j ≠ i₀ := (mem_erase.1 hj).1
      dsimp only [e]
      simp [hjne]
  simp_rw [hsplit, ← mul_sum, ← sum_mul, χ.sum_mul_eq_zero (z i₀) hi₀, zero_mul]

/-- Quadratic phase form `∑_{i < j} A i j * y i * y j` of a symmetric adjacency matrix `A`. -/
def graphQuadForm {n : ℕ} {R : Type*} [CommRing R] (A : Fin n → Fin n → R) (y : Fin n → R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * y i * y j else 0

/-- Difference of `graphQuadForm` for two configurations `y, y'` agreeing outside `S`:
splits into an `S`-internal part plus a linear cross term in the external variables `c : Sᶜ → R`. -/
private theorem graphQuadForm_sub_eq {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R) (hA : ∀ i j, A i j = A j i)
    (S : Finset (Fin n)) (y y' : Fin n → R)
    (hagree : ∀ j, j ∉ S → y j = y' j) :
    graphQuadForm A y - graphQuadForm A y' =
      (∑ i : Fin n, ∑ j : Fin n,
        if i ∈ S ∧ j ∈ S ∧ i < j then A i j * (y i * y j - y' i * y' j) else 0) +
      ∑ j : {j // j ∉ S}, (∑ i : {i // i ∈ S}, A i.val j.val * (y i.val - y' i.val)) * y j.val := by
  classical
  -- Rewrite the cross term as a double sum over `Fin n × Fin n` with indicator `i ∈ S ∧ j ∉ S`.
  have hcross :
      ∑ j : {j // j ∉ S}, (∑ i : {i // i ∈ S}, A i.val j.val * (y i.val - y' i.val)) * y j.val =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ∈ S ∧ j ∉ S then A i j * (y i - y' i) * y j else 0 := by
    have hinner : ∀ j : Fin n,
        (∑ i : Fin n, if i ∈ S then A i j * (y i - y' i) * y j else 0) =
        (∑ i : {i // i ∈ S}, A i.val j * (y i.val - y' i.val)) * y j := by
      intro j
      rw [sum_mul, sum_coe_sort S (fun i => A i j * (y i - y' i) * y j)]
      rw [show S = univ.filter (· ∈ S) by ext; simp, sum_filter]
      simp
    calc
      ∑ j : {j // j ∉ S}, (∑ i : {i // i ∈ S}, A i.val j.val * (y i.val - y' i.val)) * y j.val
          = ∑ j : {j // j ∈ Sᶜ},
              (∑ i : {i // i ∈ S}, A i.val j.val * (y i.val - y' i.val)) * y j.val :=
            Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ (fun _ => rfl)
      _ = ∑ j : Fin n, if j ∉ S then
              (∑ i : {i // i ∈ S}, A i.val j * (y i.val - y' i.val)) * y j else 0 := by
            rw [sum_coe_sort Sᶜ (fun j =>
                (∑ i : {i // i ∈ S}, A i.val j * (y i.val - y' i.val)) * y j),
              show Sᶜ = univ.filter (· ∉ S) by ext; simp, sum_filter]
      _ = ∑ j : Fin n, ∑ i : Fin n,
            if i ∈ S ∧ j ∉ S then A i j * (y i - y' i) * y j else 0 := by
            refine sum_congr rfl fun j _ => ?_
            by_cases hj : j ∉ S
            · simp only [hj, not_false_eq_true, and_true, ↓reduceIte]
              exact (hinner j).symm
            · simp [hj]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            if i ∈ S ∧ j ∉ S then A i j * (y i - y' i) * y j else 0 := sum_comm
  rw [hcross]
  have hcross_split :
      (∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ j ∉ S then A i j * (y i - y' i) * y j else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i ∈ S ∧ j ∉ S ∧ i < j then A i j * (y i - y' i) * y j else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i ∉ S ∧ j ∈ S ∧ i < j then A i j * y i * (y j - y' j) else 0) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n,
          if i ∉ S ∧ j ∈ S ∧ i < j then A i j * y i * (y j - y' j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ∈ S ∧ j ∉ S ∧ j < i then A i j * (y i - y' i) * y j else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : j ∉ S ∧ i ∈ S ∧ j < i
      · simp only [h.1, h.2.1, h.2.2, not_false_eq_true, and_self, ↓reduceIte]
        rw [hA j i]; ring
      · have h' : ¬(i ∈ S ∧ j ∉ S ∧ j < i) := fun h1 => h ⟨h1.2.1, h1.1, h1.2.2⟩
        simp [h, h']
    rw [hswap, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : i ∈ S ∧ j ∉ S
      · have hne : i ≠ j := fun h => hij.2 (h ▸ hij.1)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hij.1, hij.2, hlt, not_lt.2 hlt.le]
        · simp [hij.1, hij.2, hgt, not_lt.2 hgt.le]
      · have h1 : ¬(i ∈ S ∧ j ∉ S ∧ i < j) := fun h => hij ⟨h.1, h.2.1⟩
        have h2 : ¬(i ∈ S ∧ j ∉ S ∧ j < i) := fun h => hij ⟨h.1, h.2.1⟩
        simp [hij, h1, h2]
  rw [hcross_split, graphQuadForm, graphQuadForm, ← sum_sub_distrib, ← add_assoc,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hlt, hi, hj, not_true_eq_false, and_self, and_false, false_and, ↓reduceIte,
        add_zero]
      ring
    · simp only [hlt, hi, hj, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
        zero_add, add_zero]
      rw [hagree j hj]; ring
    · simp only [hlt, hi, hj, not_false_eq_true, and_self, false_and, ↓reduceIte, zero_add]
      rw [hagree i hi]; ring
    · simp [hlt, hi, hj, hagree i hi, hagree j hj]
  · simp [hlt]

/-- **General ring graph-state purity theorem:**
if `R` is a finite commutative ring of cardinality `d` with a nondegenerate additive character
`χ : R → ℂ`, and `A : Fin n → Fin n → R` is symmetric such that for every `k`-subset `S` of
`Fin n` the `S × Sᶜ` cross block has trivial left kernel over `R`, then the graph state `|G_A⟩`
spans a pure `((n, 1, k + 1))_d` quantum code. -/
theorem exists_isQuditPure_of_ringGraphState {n d k : ℕ} [NeZero d]
    (R : Type*) [CommRing R] [Fintype R]
    (hcard : Fintype.card R = d) (χ : RingPhaseChar R)
    (A : Fin n → Fin n → R) (hA : ∀ i j, A i j = A j i) (hk : k ≤ n)
    (hker : ∀ (S : Finset (Fin n)), S.card = k →
      ∀ v : {i // i ∈ S} → R,
        (∀ j : {j // j ∉ S}, ∑ i : {i // i ∈ S}, A i.val j.val * v i = 0) → v = 0) :
    ∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (k + 1) := by
  classical
  let e : ZMod d ≃ R := Fintype.equivOfCardEq (by rw [ZMod.card, hcard])
  let norm : ℂ := (((Real.sqrt (d : ℝ)) ^ n : ℝ) : ℂ)⁻¹
  have hnorm_sq : norm * star norm = ((d : ℂ) ^ n)⁻¹ := by
    dsimp only [norm]
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_pow,
      Complex.ofReal_natCast]
  let ψ : (Fin n → ZMod d) → ℂ := fun x => norm * χ.toFun (graphQuadForm A (fun i => e (x i)))
  have hMargK : ∀ (S : Finset (Fin n)), S.card = k → IsUniformMarginal ψ S := by
    intro S hScard r r'
    -- Reindex external configurations `c : Sᶜ → ZMod d` via `e` to `cR : Sᶜ → R`.
    let eExt : ({i // i ∉ S} → ZMod d) ≃ ({i // i ∉ S} → R) :=
      Equiv.arrowCongr (Equiv.refl _) e
    let rR : {i // i ∈ S} → R := fun i => e (r i)
    let rR' : {i // i ∈ S} → R := fun i => e (r' i)
    let internal : R := ∑ i : Fin n, ∑ j : Fin n,
      if i ∈ S ∧ j ∈ S ∧ i < j then
        A i j * (e (mergeCfg S r (fun _ => 0) i) * e (mergeCfg S r (fun _ => 0) j) -
                 e (mergeCfg S r' (fun _ => 0) i) * e (mergeCfg S r' (fun _ => 0) j))
      else 0
    let v : {i // i ∈ S} → R := fun i => rR i - rR' i
    let z : {j // j ∉ S} → R := fun j => ∑ i : {i // i ∈ S}, A i.val j.val * v i
    have hterm : ∀ c : {i // i ∉ S} → ZMod d,
        ψ (mergeCfg S r c) * star (ψ (mergeCfg S r' c)) =
        ((d : ℂ) ^ n)⁻¹ * χ.toFun internal * χ.toFun (∑ j : {j // j ∉ S}, z j * eExt c j) := by
      intro c
      dsimp only [ψ]
      rw [star_mul', ← mul_assoc, mul_right_comm norm, hnorm_sq, mul_assoc, χ.star_eq,
        ← χ.map_add, ← sub_eq_add_neg]
      rw [graphQuadForm_sub_eq A hA S (fun i => e (mergeCfg S r c i))
        (fun i => e (mergeCfg S r' c i)) (fun j hj => by simp [mergeCfg, hj])]
      rw [χ.map_add, mul_assoc]
      congr 2
      · congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i ∈ S ∧ j ∈ S ∧ i < j
        · simp [h, mergeCfg]
        · simp [h]
      · congr 1
        refine sum_congr rfl fun j _ => ?_
        have hj : j.val ∉ S := j.property
        simp only [mergeCfg, hj, ↓reduceDIte, eExt, Equiv.arrowCongr_apply, Equiv.refl_symm,
          z, v, rR, rR']
        congr 1
        refine sum_congr rfl fun i _ => ?_
        simp [i.property]
    simp_rw [hterm, ← mul_sum]
    rw [Fintype.sum_equiv eExt _ (fun cR => χ.toFun (∑ j : {j // j ∉ S}, z j * cR j))
      (fun _ => rfl)]
    by_cases hrr : r = r'
    · subst hrr
      have hz0 : z = 0 := by
        funext j; simp [z, v, rR, rR']
      have hint0 : internal = 0 := by
        dsimp only [internal]
        refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
        split_ifs <;> simp
      simp only [hz0, Pi.zero_apply, zero_mul, sum_const_zero, hint0, χ.map_zero, mul_one,
        sum_const, card_univ, Fintype.card_fun, hcard, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      have hle : S.card ≤ n := by rw [hScard]; exact hk
      have hsub : n - S.card + S.card = n := Nat.sub_add_cancel hle
      push_cast
      calc ((d : ℂ) ^ n)⁻¹ * (d : ℂ) ^ (n - S.card)
          = ((d : ℂ) ^ (n - S.card + S.card))⁻¹ * (d : ℂ) ^ (n - S.card) := by rw [hsub]
        _ = ((d : ℂ) ^ S.card)⁻¹ * (((d : ℂ) ^ (n - S.card))⁻¹ * (d : ℂ) ^ (n - S.card)) := by
            rw [pow_add, mul_inv, mul_comm (((d : ℂ) ^ (n - S.card))⁻¹), mul_assoc]
        _ = ((d : ℂ) ^ S.card)⁻¹ := by
            rw [inv_mul_cancel₀ (pow_ne_zero _ hd0), mul_one]
    · have hvne : v ≠ 0 := by
        intro hv0
        apply hrr
        funext i
        have hi : rR i - rR' i = 0 := congrFun hv0 i
        exact e.injective (sub_eq_zero.1 hi)
      have hzne : z ≠ 0 := by
        intro hz0
        exact hvne (hker S hScard v (fun j => congrFun hz0 j))
      rw [χ.sum_dotProduct_eq_zero hzne, mul_zero]
      simp [hrr]
  -- Every subset `S'` with `S'.card < k + 1` extends to a `k`-subset `T`, so inherits uniformity.
  have hMargAll : ∀ S' : Finset (Fin n), S'.card < k + 1 → IsUniformMarginal ψ S' := by
    intro S' hS'
    have hle : S'.card ≤ k := Nat.lt_succ_iff.1 hS'
    have hkn : k ≤ Fintype.card (Fin n) := by simpa using hk
    obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hle hkn
    exact isUniformMarginal_of_subset hST (hMargK T hTcard)
  have hnorm1 : star ψ ⬝ᵥ ψ = 1 :=
    norm_eq_one_of_isUniformMarginal (hMargAll ∅ (by simp))
  refine ⟨Submodule.span ℂ {ψ}, ?_, ?_⟩
  · have hne : ψ ≠ 0 := fun h0 => by simp [h0] at hnorm1
    exact finrank_span_singleton hne
  · exact (isQuditPure_span_singleton_iff_isUniformMarginal hnorm1).2 hMargAll

/-- The standard additive phase character `QuditPauli.phaseChar d` on `ZMod d`. -/
noncomputable def zmodPhaseChar (d : ℕ) [NeZero d] : RingPhaseChar (ZMod d) where
  toFun := QuditPauli.phaseChar d
  map_zero := AddChar.map_zero_eq_one _
  map_add x y := AddChar.map_add_eq_mul _ x y
  star_eq x := by
    have hmul : star (QuditPauli.phaseChar d x) * QuditPauli.phaseChar d x = 1 := by
      rw [QuditPauli.phaseChar_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑x.val / ↑d) +
          2 * ↑Real.pi * Complex.I * ↑x.val / ↑d = 0 := by
        have hxconj : (starRingEnd ℂ) ((x.val : ℕ) : ℂ) = ((x.val : ℕ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.conj_ofReal]
        simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
          map_ofNat, hxconj]
        ring
      rw [harg, Complex.exp_zero]
    have hinv : QuditPauli.phaseChar d x * QuditPauli.phaseChar d (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    calc star (QuditPauli.phaseChar d x)
        = star (QuditPauli.phaseChar d x) *
            (QuditPauli.phaseChar d x * QuditPauli.phaseChar d (-x)) := by
          rw [hinv, mul_one]
      _ = (star (QuditPauli.phaseChar d x) * QuditPauli.phaseChar d x) *
            QuditPauli.phaseChar d (-x) := by
          rw [mul_assoc]
      _ = QuditPauli.phaseChar d (-x) := by rw [hmul, one_mul]
  sum_mul_eq_zero a ha := sum_phaseChar_mul_eq_zero ha

end RingGraphState

/-! ### Determinant-based left-kernel criteria for `k = 1, 2, 3` -/

section KernelCriteria

/-- The `2 × 2` determinant, written out, over any commutative ring. -/
def det2 {R : Type*} [CommRing R] (a00 a01 a10 a11 : R) : R :=
  a00 * a11 - a01 * a10

/-- The `3 × 3` determinant, written out, over any commutative ring. -/
def det3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private theorem ker_trivial_card_one {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R)
    (hdet : ∀ i₀ : Fin n, ∃ j₀ : Fin n, j₀ ≠ i₀ ∧ IsUnit (A i₀ j₀)) :
    ∀ (S : Finset (Fin n)), S.card = 1 →
      ∀ v : {i // i ∈ S} → R,
        (∀ j : {j // j ∉ S}, ∑ i : {i // i ∈ S}, A i.val j.val * v i = 0) → v = 0 := by
  intro S hcard v hv
  obtain ⟨i₀, rfl⟩ := card_eq_one.1 hcard
  obtain ⟨j₀, hj₀, hunit⟩ := hdet i₀
  have hjnot : j₀ ∉ ({i₀} : Finset (Fin n)) := by simpa using hj₀
  have h0 := hv ⟨j₀, hjnot⟩
  have hsum : ∑ i : {i // i ∈ ({i₀} : Finset (Fin n))}, A i.val j₀ * v i =
      A i₀ j₀ * v ⟨i₀, mem_singleton_self i₀⟩ := by
    refine sum_eq_single (⟨i₀, mem_singleton_self i₀⟩ : {i // i ∈ ({i₀} : Finset (Fin n))}) ?_
      (fun h => absurd (mem_univ _) h)
    intro ⟨i, hi⟩ _ hne
    exact absurd (Subtype.ext (mem_singleton.1 hi)) hne
  rw [hsum] at h0
  obtain ⟨u, hu⟩ := hunit
  have hv0 : v ⟨i₀, mem_singleton_self i₀⟩ = 0 := by
    have : (u.inv : R) * (A i₀ j₀ * v ⟨i₀, mem_singleton_self i₀⟩) = 0 := by rw [h0, mul_zero]
    rw [← mul_assoc, ← hu, u.inv_val, one_mul] at this
    exact this
  funext ⟨i, hi⟩
  have heq : i = i₀ := mem_singleton.1 hi
  subst heq
  exact hv0

private theorem ker_trivial_card_two {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R)
    (hdet : ∀ i₀ i₁ : Fin n, i₀ < i₁ →
      ∃ j₀ j₁ : Fin n, j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧
        IsUnit (det2 (A i₀ j₀) (A i₀ j₁) (A i₁ j₀) (A i₁ j₁))) :
    ∀ (S : Finset (Fin n)), S.card = 2 →
      ∀ v : {i // i ∈ S} → R,
        (∀ j : {j // j ∉ S}, ∑ i : {i // i ∈ S}, A i.val j.val * v i = 0) → v = 0 := by
  intro S hcard v hv
  have hord : ∃ i₀ i₁ : Fin n, i₀ < i₁ ∧ S = {i₀, i₁} := by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hcard
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, rfl⟩
    · exact ⟨b, a, hgt, pair_comm a b⟩
  obtain ⟨i₀, i₁, hlt, rfl⟩ := hord
  obtain ⟨j₀, j₁, hj00, hj01, hj10, hj11, hunit⟩ := hdet i₀ i₁ hlt
  have hj0not : j₀ ∉ ({i₀, i₁} : Finset (Fin n)) := by simp [hj00, hj01]
  have hj1not : j₁ ∉ ({i₀, i₁} : Finset (Fin n)) := by simp [hj10, hj11]
  have hi0 : i₀ ∈ ({i₀, i₁} : Finset (Fin n)) := mem_insert_self _ _
  have hi1 : i₁ ∈ ({i₀, i₁} : Finset (Fin n)) := mem_insert_of_mem (mem_singleton_self _)
  have hne01 : (⟨i₀, hi0⟩ : {i // i ∈ ({i₀, i₁} : Finset (Fin n))}) ≠ ⟨i₁, hi1⟩ := fun h =>
    hlt.ne (congrArg Subtype.val h)
  have hsum : ∀ j : Fin n,
      (∑ i : {i // i ∈ ({i₀, i₁} : Finset (Fin n))}, A i.val j * v i) =
      A i₀ j * v ⟨i₀, hi0⟩ + A i₁ j * v ⟨i₁, hi1⟩ := by
    intro j
    have huniv : (univ : Finset {i // i ∈ ({i₀, i₁} : Finset (Fin n))}) =
        {⟨i₀, hi0⟩, ⟨i₁, hi1⟩} := by
      ext ⟨i, hi⟩
      simp only [mem_univ, mem_insert, mem_singleton, Subtype.mk.injEq, true_iff]
      exact mem_insert.1 hi |> Or.imp id mem_singleton.1
    rw [huniv, sum_pair hne01]
  have e0 := hv ⟨j₀, hj0not⟩
  have e1 := hv ⟨j₁, hj1not⟩
  rw [hsum j₀] at e0
  rw [hsum j₁] at e1
  set D := det2 (A i₀ j₀) (A i₀ j₁) (A i₁ j₀) (A i₁ j₁)
  have hDv0 : D * v ⟨i₀, hi0⟩ = 0 := by
    dsimp only [D, det2]; linear_combination A i₁ j₁ * e0 - A i₁ j₀ * e1
  have hDv1 : D * v ⟨i₁, hi1⟩ = 0 := by
    dsimp only [D, det2]; linear_combination -A i₀ j₁ * e0 + A i₀ j₀ * e1
  obtain ⟨u, hu⟩ := hunit
  have hv0 : v ⟨i₀, hi0⟩ = 0 := by
    have : (u.inv : R) * (D * v ⟨i₀, hi0⟩) = 0 := by rw [hDv0, mul_zero]
    rwa [← mul_assoc, ← hu, u.inv_val, one_mul] at this
  have hv1 : v ⟨i₁, hi1⟩ = 0 := by
    have : (u.inv : R) * (D * v ⟨i₁, hi1⟩) = 0 := by rw [hDv1, mul_zero]
    rwa [← mul_assoc, ← hu, u.inv_val, one_mul] at this
  funext ⟨i, hi⟩
  rcases mem_insert.1 hi with rfl | hi'
  · exact hv0
  · obtain rfl := mem_singleton.1 hi'
    exact hv1

private theorem ker_trivial_card_three {n : ℕ} {R : Type*} [CommRing R]
    (A : Fin n → Fin n → R)
    (hdet : ∀ i₀ i₁ i₂ : Fin n, i₀ < i₁ → i₁ < i₂ →
      ∃ j₀ j₁ j₂ : Fin n,
        j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧
        j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧
        j₂ ≠ i₀ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
        IsUnit (det3 (A i₀ j₀) (A i₀ j₁) (A i₀ j₂)
                     (A i₁ j₀) (A i₁ j₁) (A i₁ j₂)
                     (A i₂ j₀) (A i₂ j₁) (A i₂ j₂))) :
    ∀ (S : Finset (Fin n)), S.card = 3 →
      ∀ v : {i // i ∈ S} → R,
        (∀ j : {j // j ∉ S}, ∑ i : {i // i ∈ S}, A i.val j.val * v i = 0) → v = 0 := by
  intro S hcard v hv
  -- Sort the 3 elements of `S` into `i₀ < i₁ < i₂`.
  have hsorted : ∃ i₀ i₁ i₂ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ S = {i₀, i₁, i₂} := by
    let e := S.orderIsoOfFin hcard
    refine ⟨(e 0).val, (e 1).val, (e 2).val,
      e.strictMono (by decide : (0 : Fin 3) < 1),
      e.strictMono (by decide : (1 : Fin 3) < 2), ?_⟩
    ext x
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      obtain ⟨idx, hidx⟩ := e.surjective ⟨x, hx⟩
      fin_cases idx
      · left; exact (congrArg Subtype.val hidx).symm
      · right; left; exact (congrArg Subtype.val hidx).symm
      · right; right; exact (congrArg Subtype.val hidx).symm
    · rintro (rfl | rfl | rfl)
      · exact (e 0).property
      · exact (e 1).property
      · exact (e 2).property
  obtain ⟨i₀, i₁, i₂, h01, h12, rfl⟩ := hsorted
  obtain ⟨j₀, j₁, j₂, h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c, hunit⟩ := hdet i₀ i₁ i₂ h01 h12
  have hj0not : j₀ ∉ ({i₀, i₁, i₂} : Finset (Fin n)) := by simp [h0a, h0b, h0c]
  have hj1not : j₁ ∉ ({i₀, i₁, i₂} : Finset (Fin n)) := by simp [h1a, h1b, h1c]
  have hj2not : j₂ ∉ ({i₀, i₁, i₂} : Finset (Fin n)) := by simp [h2a, h2b, h2c]
  have hi0 : i₀ ∈ ({i₀, i₁, i₂} : Finset (Fin n)) := by simp
  have hi1 : i₁ ∈ ({i₀, i₁, i₂} : Finset (Fin n)) := by simp
  have hi2 : i₂ ∈ ({i₀, i₁, i₂} : Finset (Fin n)) := by simp
  let x₀ : {i // i ∈ ({i₀, i₁, i₂} : Finset (Fin n))} := ⟨i₀, hi0⟩
  let x₁ : {i // i ∈ ({i₀, i₁, i₂} : Finset (Fin n))} := ⟨i₁, hi1⟩
  let x₂ : {i // i ∈ ({i₀, i₁, i₂} : Finset (Fin n))} := ⟨i₂, hi2⟩
  have h01' : x₀ ≠ x₁ := fun h => h01.ne (congrArg Subtype.val h)
  have h02' : x₀ ≠ x₂ := fun h => (h01.trans h12).ne (congrArg Subtype.val h)
  have h12' : x₁ ≠ x₂ := fun h => h12.ne (congrArg Subtype.val h)
  have hsum : ∀ j : Fin n,
      (∑ i : {i // i ∈ ({i₀, i₁, i₂} : Finset (Fin n))}, A i.val j * v i) =
      A i₀ j * v x₀ + A i₁ j * v x₁ + A i₂ j * v x₂ := by
    intro j
    have huniv : (univ : Finset {i // i ∈ ({i₀, i₁, i₂} : Finset (Fin n))}) = {x₀, x₁, x₂} := by
      ext ⟨i, hi⟩
      simp only [mem_univ, mem_insert, mem_singleton, Subtype.mk.injEq, true_iff, x₀, x₁, x₂]
      simpa using hi
    rw [huniv, sum_insert (by simp [h01', h02']), sum_pair h12', add_assoc]
  have e0 := hv ⟨j₀, hj0not⟩
  have e1 := hv ⟨j₁, hj1not⟩
  have e2 := hv ⟨j₂, hj2not⟩
  rw [hsum j₀] at e0
  rw [hsum j₁] at e1
  rw [hsum j₂] at e2
  set D := det3 (A i₀ j₀) (A i₀ j₁) (A i₀ j₂)
                (A i₁ j₀) (A i₁ j₁) (A i₁ j₂)
                (A i₂ j₀) (A i₂ j₁) (A i₂ j₂)
  have hDv0 : D * v x₀ = 0 := by
    dsimp only [D, det3]
    linear_combination
      (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) * e0 -
      (A i₁ j₀ * A i₂ j₂ - A i₁ j₂ * A i₂ j₀) * e1 +
      (A i₁ j₀ * A i₂ j₁ - A i₁ j₁ * A i₂ j₀) * e2
  have hDv1 : D * v x₁ = 0 := by
    dsimp only [D, det3]
    linear_combination
      -(A i₀ j₁ * A i₂ j₂ - A i₀ j₂ * A i₂ j₁) * e0 +
      (A i₀ j₀ * A i₂ j₂ - A i₀ j₂ * A i₂ j₀) * e1 -
      (A i₀ j₀ * A i₂ j₁ - A i₀ j₁ * A i₂ j₀) * e2
  have hDv2 : D * v x₂ = 0 := by
    dsimp only [D, det3]
    linear_combination
      (A i₀ j₁ * A i₁ j₂ - A i₀ j₂ * A i₁ j₁) * e0 -
      (A i₀ j₀ * A i₁ j₂ - A i₀ j₂ * A i₁ j₀) * e1 +
      (A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀) * e2
  obtain ⟨u, hu⟩ := hunit
  have cancelD : ∀ w : R, D * w = 0 → w = 0 := fun w hw => by
    have : (u.inv : R) * (D * w) = 0 := by rw [hw, mul_zero]
    rwa [← mul_assoc, ← hu, u.inv_val, one_mul] at this
  have hv0 : v x₀ = 0 := cancelD _ hDv0
  have hv1 : v x₁ = 0 := cancelD _ hDv1
  have hv2 : v x₂ = 0 := cancelD _ hDv2
  funext ⟨i, hi⟩
  rcases mem_insert.1 hi with rfl | hi'
  · exact hv0
  · rcases mem_insert.1 hi' with rfl | hi''
    · exact hv1
    · obtain rfl := mem_singleton.1 hi''
      exact hv2

private theorem isUnit_intCast_of_eq_one_or_neg_one {R : Type*} [CommRing R] {z : ℤ}
    (h : z = 1 ∨ z = -1) : IsUnit (z : R) := by
  rcases h with rfl | rfl
  · simp
  · simp

private theorem isUnit_intCast_zmod_of_odd {d : ℕ} [NeZero d] (hodd : Odd d) {z : ℤ}
    (h : z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2) : IsUnit (z : ZMod d) := by
  have h2u : IsUnit (2 : ZMod d) := by
    have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.2 hodd
    exact (ZMod.isUnit_iff_coprime 2 d).2 hcop
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simpa using h2u
  · simpa using h2u.neg

end KernelCriteria

/-! ### Universal `AME(n, d)` for `n ∈ {1, 2, 3, 5, 6}` and complete `n ≤ 6` classification -/

section UniversalAMESmall

/-- **`AME(1, d)` (`((1, 1, 1))_d`) exists for every local dimension `d ≥ 1`.** -/
theorem exists_ame_one {d : ℕ} [NeZero d] :
    ∃ Q : QCode (Fin 1 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 1 := by
  refine exists_isQuditPure_of_ringGraphState (ZMod d) (ZMod.card d) (zmodPhaseChar d)
    (fun _ _ => (0 : ZMod d)) (fun _ _ => rfl) (by decide) ?_
  intro S hScard v _
  have hS : S = ∅ := card_eq_zero.1 hScard
  funext ⟨i, hi⟩
  exact absurd (hS ▸ hi) (notMem_empty i)

private def adjK2 (i j : Fin 2) : ℤ := if i ≠ j then 1 else 0

/-- **`AME(2, d)` (`((2, 1, 2))_d`, maximally entangled qudit Bell state) exists for every
local dimension `d ≥ 1`** (graph state on `K₂`). -/
theorem exists_ame_two {d : ℕ} [NeZero d] :
    ∃ Q : QCode (Fin 2 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 2 := by
  have hsym : ∀ i j : Fin 2, adjK2 i j = adjK2 j i := by decide
  have hdet : ∀ i₀ : Fin 2, ∃ j₀ : Fin 2, j₀ ≠ i₀ ∧ (adjK2 i₀ j₀ = 1 ∨ adjK2 i₀ j₀ = -1) := by
    decide
  refine exists_isQuditPure_of_ringGraphState (ZMod d) (ZMod.card d) (zmodPhaseChar d)
    (fun i j => (adjK2 i j : ZMod d)) (fun i j => by rw [hsym i j]) (by decide) ?_
  refine ker_trivial_card_one (fun i j => (adjK2 i j : ZMod d)) fun i₀ => ?_
  obtain ⟨j₀, hne, hu⟩ := hdet i₀
  exact ⟨j₀, hne, isUnit_intCast_of_eq_one_or_neg_one hu⟩

private def adjK3 (i j : Fin 3) : ℤ := if i ≠ j then 1 else 0

/-- **`AME(3, d)` (`((3, 1, 2))_d`, 3-qudit GHZ / triangle graph state) exists for every
local dimension `d ≥ 1`** (graph state on `K₃`). -/
theorem exists_ame_three {d : ℕ} [NeZero d] :
    ∃ Q : QCode (Fin 3 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 2 := by
  have hsym : ∀ i j : Fin 3, adjK3 i j = adjK3 j i := by decide
  have hdet : ∀ i₀ : Fin 3, ∃ j₀ : Fin 3, j₀ ≠ i₀ ∧ (adjK3 i₀ j₀ = 1 ∨ adjK3 i₀ j₀ = -1) := by
    decide
  refine exists_isQuditPure_of_ringGraphState (ZMod d) (ZMod.card d) (zmodPhaseChar d)
    (fun i j => (adjK3 i j : ZMod d)) (fun i j => by rw [hsym i j]) (by decide) ?_
  refine ker_trivial_card_one (fun i j => (adjK3 i j : ZMod d)) fun i₀ => ?_
  obtain ⟨j₀, hne, hu⟩ := hdet i₀
  exact ⟨j₀, hne, isUnit_intCast_of_eq_one_or_neg_one hu⟩

private def adjC5 (i j : Fin 5) : ℤ :=
  if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 1 else 0

/-- **`AME(5, d)` (`((5, 1, 3))_d`) exists for every local dimension `d ≥ 1`** (5-cycle graph
state `|C₅⟩` over `ℤ_d`, Helwig arXiv:1306.2879 §III.A). -/
theorem exists_ame_five {d : ℕ} [NeZero d] :
    ∃ Q : QCode (Fin 5 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 3 := by
  have hsym : ∀ i j : Fin 5, adjC5 i j = adjC5 j i := by decide
  have hdet : ∀ i₀ i₁ : Fin 5, i₀ < i₁ →
      ∃ j₀ j₁ : Fin 5, j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧
        (det2 (adjC5 i₀ j₀) (adjC5 i₀ j₁) (adjC5 i₁ j₀) (adjC5 i₁ j₁) = 1 ∨
         det2 (adjC5 i₀ j₀) (adjC5 i₀ j₁) (adjC5 i₁ j₀) (adjC5 i₁ j₁) = -1) := by
    decide
  refine exists_isQuditPure_of_ringGraphState (ZMod d) (ZMod.card d) (zmodPhaseChar d)
    (fun i j => (adjC5 i j : ZMod d)) (fun i j => by rw [hsym i j]) (by decide) ?_
  refine ker_trivial_card_two (fun i j => (adjC5 i j : ZMod d)) fun i₀ i₁ hlt => ?_
  obtain ⟨j₀, j₁, h1, h2, h3, h4, hu⟩ := hdet i₀ i₁ hlt
  refine ⟨j₀, j₁, h1, h2, h3, h4, ?_⟩
  have hcast : det2 (adjC5 i₀ j₀ : ZMod d) (adjC5 i₀ j₁) (adjC5 i₁ j₀) (adjC5 i₁ j₁) =
      ((det2 (adjC5 i₀ j₀) (adjC5 i₀ j₁) (adjC5 i₁ j₀) (adjC5 i₁ j₁) : ℤ) : ZMod d) := by
    simp [det2]
  rw [hcast]
  exact isUnit_intCast_of_eq_one_or_neg_one hu

/-- Adjacency matrix of the triangular prism `K₃ □ K₂` on `Fin 6`: two triangles `{0,1,2}` and
`{3,4,5}` joined by the matching `0–3, 1–4, 2–5`. Every balanced `3 × 3` off-diagonal block has
determinant `±1` over `ℤ`. -/
private def adjPrism6 (i j : Fin 6) : ℤ :=
  let a := i.val
  let b := j.val
  if (a < 3 ∧ b < 3 ∧ a ≠ b) ∨ (3 ≤ a ∧ 3 ≤ b ∧ a ≠ b) ∨ (a + 3 = b) ∨ (b + 3 = a)
  then 1 else 0

/-- **`AME(6, d)` (`((6, 1, 4))_d`) exists for every local dimension `d ≥ 1`** (triangular prism
graph state `|K₃ □ K₂⟩` over `ℤ_d`, Helwig arXiv:1306.2879 §III.B). -/
theorem exists_ame_six {d : ℕ} [NeZero d] :
    ∃ Q : QCode (Fin 6 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  have hsym : ∀ i j : Fin 6, adjPrism6 i j = adjPrism6 j i := by decide
  have hdet : ∀ i₀ i₁ i₂ : Fin 6, i₀ < i₁ → i₁ < i₂ →
      ∃ j₀ j₁ j₂ : Fin 6,
        j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧
        j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧
        j₂ ≠ i₀ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
        (det3 (adjPrism6 i₀ j₀) (adjPrism6 i₀ j₁) (adjPrism6 i₀ j₂)
              (adjPrism6 i₁ j₀) (adjPrism6 i₁ j₁) (adjPrism6 i₁ j₂)
              (adjPrism6 i₂ j₀) (adjPrism6 i₂ j₁) (adjPrism6 i₂ j₂) = 1 ∨
         det3 (adjPrism6 i₀ j₀) (adjPrism6 i₀ j₁) (adjPrism6 i₀ j₂)
              (adjPrism6 i₁ j₀) (adjPrism6 i₁ j₁) (adjPrism6 i₁ j₂)
              (adjPrism6 i₂ j₀) (adjPrism6 i₂ j₁) (adjPrism6 i₂ j₂) = -1) := by
    decide
  refine exists_isQuditPure_of_ringGraphState (ZMod d) (ZMod.card d) (zmodPhaseChar d)
    (fun i j => (adjPrism6 i j : ZMod d)) (fun i j => by rw [hsym i j]) (by decide) ?_
  refine ker_trivial_card_three (fun i j => (adjPrism6 i j : ZMod d)) fun i₀ i₁ i₂ h01 h12 => ?_
  obtain ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, hu⟩ := hdet i₀ i₁ i₂ h01 h12
  refine ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  have hcast :
      det3 (adjPrism6 i₀ j₀ : ZMod d) (adjPrism6 i₀ j₁) (adjPrism6 i₀ j₂)
           (adjPrism6 i₁ j₀) (adjPrism6 i₁ j₁) (adjPrism6 i₁ j₂)
           (adjPrism6 i₂ j₀) (adjPrism6 i₂ j₁) (adjPrism6 i₂ j₂) =
      ((det3 (adjPrism6 i₀ j₀) (adjPrism6 i₀ j₁) (adjPrism6 i₀ j₂)
             (adjPrism6 i₁ j₀) (adjPrism6 i₁ j₁) (adjPrism6 i₁ j₂)
             (adjPrism6 i₂ j₀) (adjPrism6 i₂ j₁) (adjPrism6 i₂ j₂) : ℤ) : ZMod d) := by
    simp [det3]
  rw [hcast]
  exact isUnit_intCast_of_eq_one_or_neg_one hu

/-- **Complete classification of `AME(n, d)` for ALL `1 ≤ n ≤ 6` and ALL local dimensions `d ≥ 2`**:
an `AME(n, d)` state (`((n, 1, n / 2 + 1))_d`) exists if and only if `(n, d) ≠ (4, 2)`
(equivalently `n ≠ 4 ∨ 3 ≤ d`). -/
theorem exists_ame_le_six_iff {n d : ℕ} [NeZero d] (hn1 : 1 ≤ n) (hn6 : n ≤ 6) (hd : 2 ≤ d) :
    (∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) ↔
      (n ≠ 4 ∨ 3 ≤ d) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => Or.inl (by decide), fun _ => exists_ame_one⟩
  · exact ⟨fun _ => Or.inl (by decide), fun _ => exists_ame_two⟩
  · exact ⟨fun _ => Or.inl (by decide), fun _ => exists_ame_three⟩
  · simp [exists_ame_four_iff hd]
  · exact ⟨fun _ => Or.inl (by decide), fun _ => exists_ame_five⟩
  · exact ⟨fun _ => Or.inl (by decide), fun _ => exists_ame_six⟩

end UniversalAMESmall

/-! ### `AME(7, d)` for all odd `d`, `d = 4`, `d = 8`, and all `d ≥ 3` with `d % 4 ≠ 2` -/

section AMESeven

/-- Circulant `{±1, ±2}` graph on `ℤ₇`: every `3 × 4` off-diagonal block has a `3 × 3` minor in
`{±1, ±2}`. -/
private def adjCirc7 (i j : Fin 7) : ℤ :=
  let diff := (j.val + 7 - i.val) % 7
  if diff = 1 ∨ diff = 2 ∨ diff = 5 ∨ diff = 6 then 1 else 0

/-- **`AME(7, d)` (`((7, 1, 4))_d`) exists for every odd local dimension `d ≥ 1`** (circulant
`{±1, ±2}` graph state on `ℤ₇`). -/
theorem exists_ame_seven_of_odd {d : ℕ} [NeZero d] (hodd : Odd d) :
    ∃ Q : QCode (Fin 7 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  have hsym : ∀ i j : Fin 7, adjCirc7 i j = adjCirc7 j i := by decide
  have hdet : ∀ i₀ i₁ i₂ : Fin 7, i₀ < i₁ → i₁ < i₂ →
      ∃ j₀ j₁ j₂ : Fin 7,
        j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧
        j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧
        j₂ ≠ i₀ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
        (det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = 1 ∨
         det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = -1 ∨
         det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = 2 ∨
         det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = -2) := by
    decide
  refine exists_isQuditPure_of_ringGraphState (ZMod d) (ZMod.card d) (zmodPhaseChar d)
    (fun i j => (adjCirc7 i j : ZMod d)) (fun i j => by rw [hsym i j]) (by decide) ?_
  refine ker_trivial_card_three (fun i j => (adjCirc7 i j : ZMod d)) fun i₀ i₁ i₂ h01 h12 => ?_
  obtain ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, hu⟩ := hdet i₀ i₁ i₂ h01 h12
  refine ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  have hcast :
      det3 (adjCirc7 i₀ j₀ : ZMod d) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
           (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
           (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) =
      ((det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
             (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
             (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) : ℤ) : ZMod d) := by
    simp [det3]
  rw [hcast]
  exact isUnit_intCast_zmod_of_odd hodd hu

/-! #### Explicit `GF(4)` and `GF(8)` circulant graph states for `AME(7, 4)` and `AME(7, 8)` -/

/-- Explicit finite field `GF(4) = 𝔽₂[ω]/(ω² + ω + 1)` represented on `Fin 4`. -/
private structure GF4 where
  val : Fin 4
  deriving DecidableEq

private instance : Fintype GF4 :=
  Fintype.ofEquiv (Fin 4) ⟨GF4.mk, GF4.val, fun _ => rfl, fun _ => rfl⟩

private def gf4Add (a b : GF4) : GF4 :=
  ⟨⟨a.val.val ^^^ b.val.val, by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide⟩⟩

private def gf4MulVal : Fin 4 → Fin 4 → Fin 4
  | 0, _ => 0
  | _, 0 => 0
  | 1, b => b
  | a, 1 => a
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

private instance : Zero GF4 := ⟨⟨0⟩⟩
private instance : One GF4 := ⟨⟨1⟩⟩
private instance : Add GF4 := ⟨gf4Add⟩
private instance : Neg GF4 := ⟨id⟩
private instance : Mul GF4 := ⟨fun a b => ⟨gf4MulVal a.val b.val⟩⟩

private instance : CommRing GF4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by decide
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

private theorem gf4_isUnit_of_ne_zero {a : GF4} (ha : a ≠ 0) : IsUnit a := by
  have h : ∀ x : GF4, x ≠ 0 → ∃ y : GF4, x * y = 1 := by decide
  obtain ⟨y, hy⟩ := h a ha
  exact ⟨⟨a, y, hy, (mul_comm y a).trans hy⟩, rfl⟩

private def gf4PhaseChar : RingPhaseChar GF4 where
  toFun a := if a.val.val % 2 = 0 then (1 : ℂ) else -1
  map_zero := by
    change (if (0 : Fin 4).val % 2 = 0 then (1 : ℂ) else -1) = 1
    norm_num
  map_add x y := by
    have hbit : ∀ a b : Fin 4, (a.val ^^^ b.val) % 2 = (a.val % 2 + b.val % 2) % 2 := by decide
    have h := hbit x.val y.val
    change (if (x.val.val ^^^ y.val.val) % 2 = 0 then (1 : ℂ) else -1) =
      (if x.val.val % 2 = 0 then 1 else -1) * (if y.val.val % 2 = 0 then 1 else -1)
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one x.val.val with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.val.val with hy | hy <;>
      simp [hx, hy]
  star_eq x := by
    change star (if x.val.val % 2 = 0 then (1 : ℂ) else -1) =
      if x.val.val % 2 = 0 then 1 else -1
    split_ifs <;> simp
  sum_mul_eq_zero a ha := by
    have hcnt : ∀ x : GF4, x ≠ 0 →
        (univ.filter fun y : GF4 => (x * y).val.val % 2 = 0).card = 2 := by decide
    have hc := hcnt a ha
    have hcard : Fintype.card GF4 = 4 :=
      (Fintype.card_congr ⟨GF4.val, GF4.mk, fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 4)
    have hsplit : ∑ y : GF4, (if (a * y).val.val % 2 = 0 then (1 : ℂ) else -1) =
        ((univ.filter fun y : GF4 => (a * y).val.val % 2 = 0).card : ℂ) -
        ((univ.filter fun y : GF4 => ¬ (a * y).val.val % 2 = 0).card : ℂ) := by
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_neg_one,
        sub_eq_add_neg]
    have hcomp : (univ.filter fun y : GF4 => ¬ (a * y).val.val % 2 = 0).card = 2 := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset GF4))
        (p := fun y : GF4 => (a * y).val.val % 2 = 0)
      rw [card_univ, hcard, hc] at htot
      omega
    rw [hsplit, hc, hcomp, sub_self]

/-- `GF(4)` circulant `(1, 1, ω)` adjacency matrix on `Fin 7` for `AME(7, 4)`. -/
private def adjCirc7GF4 (i j : Fin 7) : GF4 :=
  let diff := (j.val + 7 - i.val) % 7
  if diff = 1 ∨ diff = 6 then ⟨1⟩
  else if diff = 2 ∨ diff = 5 then ⟨1⟩
  else if diff = 3 ∨ diff = 4 then ⟨2⟩
  else ⟨0⟩

/-- **`AME(7, 4)` (`((7, 1, 4))_4`) exists** (circulant `GF(4)` graph state `(1, 1, ω)`). -/
theorem exists_ame_seven_four :
    ∃ Q : QCode (Fin 7 → ZMod 4), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  have hcard : Fintype.card GF4 = 4 :=
    (Fintype.card_congr ⟨GF4.val, GF4.mk, fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 4)
  have hsym : ∀ i j : Fin 7, adjCirc7GF4 i j = adjCirc7GF4 j i := by decide
  have hdet : ∀ i₀ i₁ i₂ : Fin 7, i₀ < i₁ → i₁ < i₂ →
      ∃ j₀ j₁ j₂ : Fin 7,
        j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧
        j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧
        j₂ ≠ i₀ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
        det3 (adjCirc7GF4 i₀ j₀) (adjCirc7GF4 i₀ j₁) (adjCirc7GF4 i₀ j₂)
             (adjCirc7GF4 i₁ j₀) (adjCirc7GF4 i₁ j₁) (adjCirc7GF4 i₁ j₂)
             (adjCirc7GF4 i₂ j₀) (adjCirc7GF4 i₂ j₁) (adjCirc7GF4 i₂ j₂) ≠ 0 := by
    decide
  refine exists_isQuditPure_of_ringGraphState GF4 hcard gf4PhaseChar adjCirc7GF4 hsym (by decide) ?_
  refine ker_trivial_card_three _ fun i₀ i₁ i₂ h01 h12 => ?_
  obtain ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, hne⟩ := hdet i₀ i₁ i₂ h01 h12
  exact ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, gf4_isUnit_of_ne_zero hne⟩

/-- Explicit finite field `GF(8) = 𝔽₂[x]/(x³ + x + 1)` represented on `Fin 8`. -/
private structure GF8 where
  val : Fin 8
  deriving DecidableEq

private instance : Fintype GF8 :=
  Fintype.ofEquiv (Fin 8) ⟨GF8.mk, GF8.val, fun _ => rfl, fun _ => rfl⟩

private def gf8XTime (a : ℕ) : ℕ :=
  let s := a <<< 1
  if 8 ≤ s then s ^^^ 11 else s

private def gf8MulNat (a b : ℕ) : ℕ :=
  (if b &&& 1 ≠ 0 then a else 0) ^^^
  (if b &&& 2 ≠ 0 then gf8XTime a else 0) ^^^
  (if b &&& 4 ≠ 0 then gf8XTime (gf8XTime a) else 0)

private def gf8Add (a b : GF8) : GF8 :=
  ⟨⟨a.val.val ^^^ b.val.val, by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide⟩⟩

private def gf8Mul (a b : GF8) : GF8 :=
  ⟨⟨gf8MulNat a.val.val b.val.val, by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b <;> decide⟩⟩

private instance : Zero GF8 := ⟨⟨0⟩⟩
private instance : One GF8 := ⟨⟨1⟩⟩
private instance : Add GF8 := ⟨gf8Add⟩
private instance : Neg GF8 := ⟨id⟩
private instance : Mul GF8 := ⟨gf8Mul⟩

private instance : CommRing GF8 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by decide
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

private theorem gf8_isUnit_of_ne_zero {a : GF8} (ha : a ≠ 0) : IsUnit a := by
  have h : ∀ x : GF8, x ≠ 0 → ∃ y : GF8, x * y = 1 := by decide
  obtain ⟨y, hy⟩ := h a ha
  exact ⟨⟨a, y, hy, (mul_comm y a).trans hy⟩, rfl⟩

private def gf8PhaseChar : RingPhaseChar GF8 where
  toFun a := if a.val.val % 2 = 0 then (1 : ℂ) else -1
  map_zero := by
    change (if (0 : Fin 8).val % 2 = 0 then (1 : ℂ) else -1) = 1
    norm_num
  map_add x y := by
    have hbit : ∀ a b : Fin 8, (a.val ^^^ b.val) % 2 = (a.val % 2 + b.val % 2) % 2 := by decide
    have h := hbit x.val y.val
    change (if (x.val.val ^^^ y.val.val) % 2 = 0 then (1 : ℂ) else -1) =
      (if x.val.val % 2 = 0 then 1 else -1) * (if y.val.val % 2 = 0 then 1 else -1)
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one x.val.val with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y.val.val with hy | hy <;>
      simp [hx, hy]
  star_eq x := by
    change star (if x.val.val % 2 = 0 then (1 : ℂ) else -1) =
      if x.val.val % 2 = 0 then 1 else -1
    split_ifs <;> simp
  sum_mul_eq_zero a ha := by
    have hcnt : ∀ x : GF8, x ≠ 0 →
        (univ.filter fun y : GF8 => (x * y).val.val % 2 = 0).card = 4 := by decide
    have hc := hcnt a ha
    have hcard : Fintype.card GF8 = 8 :=
      (Fintype.card_congr ⟨GF8.val, GF8.mk, fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 8)
    have hsplit : ∑ y : GF8, (if (a * y).val.val % 2 = 0 then (1 : ℂ) else -1) =
        ((univ.filter fun y : GF8 => (a * y).val.val % 2 = 0).card : ℂ) -
        ((univ.filter fun y : GF8 => ¬ (a * y).val.val % 2 = 0).card : ℂ) := by
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_neg_one,
        sub_eq_add_neg]
    have hcomp : (univ.filter fun y : GF8 => ¬ (a * y).val.val % 2 = 0).card = 4 := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset GF8))
        (p := fun y : GF8 => (a * y).val.val % 2 = 0)
      rw [card_univ, hcard, hc] at htot
      omega
    rw [hsplit, hc, hcomp, sub_self]

/-- `GF(8)` circulant `(1, 0, x)` adjacency matrix on `Fin 7` for `AME(7, 8)`. -/
private def adjCirc7GF8 (i j : Fin 7) : GF8 :=
  let diff := (j.val + 7 - i.val) % 7
  if diff = 1 ∨ diff = 6 then ⟨1⟩
  else if diff = 3 ∨ diff = 4 then ⟨2⟩
  else ⟨0⟩

/-- **`AME(7, 8)` (`((7, 1, 4))_8`) exists** (circulant `GF(8)` graph state `(1, 0, x)`). -/
theorem exists_ame_seven_eight :
    ∃ Q : QCode (Fin 7 → ZMod 8), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  have hcard : Fintype.card GF8 = 8 :=
    (Fintype.card_congr ⟨GF8.val, GF8.mk, fun _ => rfl, fun _ => rfl⟩).trans (Fintype.card_fin 8)
  have hsym : ∀ i j : Fin 7, adjCirc7GF8 i j = adjCirc7GF8 j i := by decide
  have hdet : ∀ i₀ i₁ i₂ : Fin 7, i₀ < i₁ → i₁ < i₂ →
      ∃ j₀ j₁ j₂ : Fin 7,
        j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧
        j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧
        j₂ ≠ i₀ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
        det3 (adjCirc7GF8 i₀ j₀) (adjCirc7GF8 i₀ j₁) (adjCirc7GF8 i₀ j₂)
             (adjCirc7GF8 i₁ j₀) (adjCirc7GF8 i₁ j₁) (adjCirc7GF8 i₁ j₂)
             (adjCirc7GF8 i₂ j₀) (adjCirc7GF8 i₂ j₁) (adjCirc7GF8 i₂ j₂) ≠ 0 := by
    decide
  refine exists_isQuditPure_of_ringGraphState GF8 hcard gf8PhaseChar adjCirc7GF8 hsym (by decide) ?_
  refine ker_trivial_card_three _ fun i₀ i₁ i₂ h01 h12 => ?_
  obtain ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, hne⟩ := hdet i₀ i₁ i₂ h01 h12
  exact ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, gf8_isUnit_of_ne_zero hne⟩

private theorem exists_ame_seven_cast {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂)
    (hQ : ∃ Q : QCode (Fin 7 → ZMod d₁), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4) :
    ∃ Q : QCode (Fin 7 → ZMod d₂), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  subst h; exact hQ

/-- **`AME(7, 2^k)` exists for every `k ≥ 2`** (from `AME(7, 4)`, `AME(7, 8)`, and tensor-product
closure `QCode.exists_isQuditPure_mul`). -/
theorem exists_ame_seven_two_pow : ∀ k : ℕ, 2 ≤ k →
    ∃ Q : QCode (Fin 7 → ZMod (2 ^ k)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h2 : k = 2
    · subst h2; exact exists_ame_seven_four
    · by_cases h3 : k = 3
      · subst h3; exact exists_ame_seven_eight
      · have hk2 : 2 ≤ k - 2 := by omega
        have hlt : k - 2 < k := by omega
        have hmul := exists_isQuditPure_mul exists_ame_seven_four (ih (k - 2) hlt hk2)
        have heq : 4 * 2 ^ (k - 2) = 2 ^ k := by
          have : 4 = 2 ^ 2 := rfl
          rw [this, ← pow_add, show 2 + (k - 2) = k by omega]
        exact exists_ame_seven_cast heq hmul

/-- **`AME(7, d)` exists for every `d ≥ 3` with `d % 4 ≠ 2`** (all odd `d ≥ 3` and all multiples
of `4`), combining `exists_ame_seven_of_odd`, `exists_ame_seven_two_pow`, and tensor-product
closure `exists_isQuditPure_mul`. -/
theorem exists_ame_seven_of_mod_four_ne_two {d : ℕ} [NeZero d] (h3 : 3 ≤ d) (hmod : d % 4 ≠ 2) :
    ∃ Q : QCode (Fin 7 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  by_cases hodd : Odd d
  · exact exists_ame_seven_of_odd hodd
  · set k := d.factorization 2
    set m := d / 2 ^ k
    have hd_pos : 0 < d := by omega
    have hdvd : 2 ^ k ∣ d := Nat.ordProj_dvd d 2
    have hm_eq : 2 ^ k * m = d := Nat.mul_div_cancel' hdvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) (by positivity)
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h2m
      have h2dvd : 2 ∣ m := by omega
      have hpow_dvd : 2 ^ (k + 1) ∣ d := by
        rcases h2dvd with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [← hm_eq, hr, pow_succ]
        ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd_pos.ne').1 hpow_dvd
      omega
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · have hdm : m = d := by simpa [hk0] using hm_eq
        exact hodd (hdm ▸ hm_odd)
      · have hdm : 2 * m = d := by simpa [hk1] using hm_eq
        rcases hm_odd with ⟨r, hr⟩
        exact hmod (by omega)
    exact exists_ame_seven_cast hm_eq
      (exists_isQuditPure_mul (exists_ame_seven_two_pow k hk2) (exists_ame_seven_of_odd hm_odd))

/-! #### Steane-paired `AME(7, 2q)` for every odd `q ≥ 3` and complete `AME(7, d)` classification -/

private def hammingCol (i : Fin 7) (k : Fin 3) : ZMod 2 :=
  if ((i.val + 1) >>> k.val) &&& 1 == 1 then 1 else 0

private def hammingSyn (b : Fin 7 → Bool) : Fin 3 → ZMod 2 :=
  fun k => ∑ i : Fin 7, if b i then hammingCol i k else 0

private def boolParity (b : Fin 7 → Bool) : ZMod 2 :=
  ∑ i : Fin 7, if b i then (1 : ZMod 2) else 0

private def isSteaneEven (b : Fin 7 → Bool) : Prop :=
  hammingSyn b = 0 ∧ boolParity b = 0

private def isSteaneOdd (b : Fin 7 → Bool) : Prop :=
  hammingSyn b = 0 ∧ boolParity b = 1

private instance (b : Fin 7 → Bool) : Decidable (isSteaneEven b) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (b : Fin 7 → Bool) : Decidable (isSteaneOdd b) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def isFanoLine (S : Finset (Fin 7)) : Prop :=
  S.card = 3 ∧ ∀ k : Fin 3, ∑ i ∈ S, hammingCol i k = 0

private def mergeBool (S : Finset (Fin 7)) (r : {i // i ∈ S} → Bool) (c : {i // i ∉ S} → Bool) :
    Fin 7 → Bool :=
  fun i => if h : i ∈ S then r ⟨i, h⟩ else c ⟨i, h⟩

private theorem hammingSyn_xor (a b : Fin 7 → Bool) :
    hammingSyn (fun i => xor (a i) (b i)) = hammingSyn a + hammingSyn b := by
  funext k
  simp only [hammingSyn, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a i = true <;> by_cases hb : b i = true <;>
    simp [ha, hb, CharTwo.add_self_eq_zero]

private theorem boolParity_xor (a b : Fin 7 → Bool) :
    boolParity (fun i => xor (a i) (b i)) = boolParity a + boolParity b := by
  simp only [boolParity, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a i = true <;> by_cases hb : b i = true <;>
    simp [ha, hb, CharTwo.add_self_eq_zero]

private theorem boolParity_eq_card_cast (w : Fin 7 → Bool) :
    boolParity w = ((univ.filter fun i : Fin 7 => w i = true).card : ZMod 2) := by
  simp [boolParity, sum_boole]

private theorem hammingCol_ne_zero : ∀ i : Fin 7, hammingCol i ≠ 0 := by decide

private theorem hammingCol_injective : Function.Injective hammingCol := by
  intro i j hij
  have h : ∀ a b : Fin 7, hammingCol a = hammingCol b → a = b := by decide
  exact h i j hij

private theorem steaneEven_eq_of_agree_compl {S : Finset (Fin 7)} (hS : S.card = 3)
    {a b : Fin 7 → Bool} (ha : isSteaneEven a) (hb : isSteaneEven b)
    (hagree : ∀ j, j ∉ S → a j = b j) : a = b := by
  let w : Fin 7 → Bool := fun i => xor (a i) (b i)
  have hsyn : hammingSyn w = 0 := by
    rw [hammingSyn_xor, ha.1, hb.1, add_zero]
  have hpar : boolParity w = 0 := by
    rw [boolParity_xor, ha.2, hb.2, add_zero]
  set supp := univ.filter fun i : Fin 7 => w i = true
  have hsub : supp ⊆ S := by
    intro i hi
    by_contra hiS
    have hwi : w i = true := (mem_filter.1 hi).2
    have heq : a i = b i := hagree i hiS
    simp [w, heq] at hwi
  have hle3 : supp.card ≤ 3 := (card_le_card hsub).trans hS.le
  have heven : supp.card % 2 = 0 := by
    rw [boolParity_eq_card_cast] at hpar
    exact Nat.even_iff.1 (ZMod.natCast_eq_zero_iff_even.1 hpar)
  have hcard02 : supp.card = 0 ∨ supp.card = 2 := by omega
  rcases hcard02 with h0 | h2
  · have hemp : supp = ∅ := card_eq_zero.1 h0
    funext i
    have hwi : w i = false := by
      by_contra htrue
      have hmem : i ∈ supp := mem_filter.2 ⟨mem_univ i, Bool.eq_true_of_not_eq_false htrue⟩
      exact notMem_empty i (hemp ▸ hmem)
    cases ha' : a i <;> cases hb' : b i <;> simp_all [w]
  · exfalso
    obtain ⟨i, j, hij, hsupp_eq⟩ := card_eq_two.1 h2
    have hcol : hammingCol i = hammingCol j := by
      funext k
      have hk := congrFun hsyn k
      simp only [hammingSyn, Pi.zero_apply] at hk
      rw [← sum_filter, show (univ.filter fun x : Fin 7 => w x = true) = {i, j} from hsupp_eq,
        sum_pair hij] at hk
      exact CharTwo.add_eq_zero.1 hk
    exact hij (hammingCol_injective hcol)

private theorem steaneOdd_eq_of_agree_compl {S : Finset (Fin 7)} (hS : S.card = 3)
    {a b : Fin 7 → Bool} (ha : isSteaneOdd a) (hb : isSteaneOdd b)
    (hagree : ∀ j, j ∉ S → a j = b j) : a = b := by
  let w : Fin 7 → Bool := fun i => xor (a i) (b i)
  have hsyn : hammingSyn w = 0 := by
    rw [hammingSyn_xor, ha.1, hb.1, add_zero]
  have hpar : boolParity w = 0 := by
    rw [boolParity_xor, ha.2, hb.2]
    decide
  have hw0 : w = fun _ => false :=
    steaneEven_eq_of_agree_compl hS ⟨hsyn, hpar⟩
      ⟨by funext k; simp [hammingSyn], by simp [boolParity]⟩
      fun j hj => by simp [w, hagree j hj]
  funext i
  have hwi := congrFun hw0 i
  dsimp only [w] at hwi
  cases ha' : a i <;> cases hb' : b i <;> simp [ha', hb'] at hwi ⊢

private theorem isFanoLine_of_steaneEven_steaneOdd {S : Finset (Fin 7)} (hS : S.card = 3)
    {a b : Fin 7 → Bool} (ha : isSteaneEven a) (hb : isSteaneOdd b)
    (hagree : ∀ j, j ∉ S → a j = b j) : isFanoLine S := by
  let w : Fin 7 → Bool := fun i => xor (a i) (b i)
  have hsyn : hammingSyn w = 0 := by
    rw [hammingSyn_xor, ha.1, hb.1, add_zero]
  have hpar : boolParity w = 1 := by
    rw [boolParity_xor, ha.2, hb.2, zero_add]
  set supp := univ.filter fun i : Fin 7 => w i = true
  have hsub : supp ⊆ S := by
    intro i hi
    by_contra hiS
    have hwi : w i = true := (mem_filter.1 hi).2
    simp [w, hagree i hiS] at hwi
  have hle3 : supp.card ≤ 3 := (card_le_card hsub).trans hS.le
  have hodd : supp.card % 2 = 1 := by
    rw [boolParity_eq_card_cast] at hpar
    have hne : (supp.card : ZMod 2) ≠ 0 := by rw [hpar]; decide
    have hnot : ¬ Even supp.card := fun he => hne (ZMod.natCast_eq_zero_iff_even.2 he)
    rw [Nat.not_even_iff_odd] at hnot
    exact Nat.odd_iff.1 hnot
  have hne1 : supp.card ≠ 1 := by
    intro h1
    obtain ⟨i, hsupp_eq⟩ := card_eq_one.1 h1
    apply hammingCol_ne_zero i
    funext k
    have hk := congrFun hsyn k
    simp only [hammingSyn, Pi.zero_apply] at hk
    rw [← sum_filter, show (univ.filter fun x : Fin 7 => w x = true) = {i} from hsupp_eq,
      sum_singleton] at hk
    exact hk
  have hcard3 : supp.card = 3 := by omega
  have hsupp_eq_S : supp = S := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hS, fun k => ?_⟩
  have hk := congrFun hsyn k
  simp only [hammingSyn, Pi.zero_apply] at hk
  rw [← sum_filter] at hk
  simpa [supp, hsupp_eq_S] using hk

private def hamming4SynBit (j₀ j₁ j₂ j₃ : Fin 7) (m : Fin 16) : ℕ :=
  (if m.val.testBit 0 then j₀.val + 1 else 0) ^^^
  (if m.val.testBit 1 then j₁.val + 1 else 0) ^^^
  (if m.val.testBit 2 then j₂.val + 1 else 0) ^^^
  (if m.val.testBit 3 then j₃.val + 1 else 0)

private theorem hamming4SynBit_fiber_card :
    ∀ (j₀ j₁ j₂ j₃ : Fin 7), j₀ < j₁ → j₁ < j₂ → j₂ < j₃ →
    ∀ (t : Fin 8),
      ((univ : Finset (Fin 16)).filter fun m => hamming4SynBit j₀ j₁ j₂ j₃ m = t.val).card = 2 := by
  decide

private theorem hammingCol_eq_testBit (i : Fin 7) (k : Fin 3) :
    hammingCol i k = if (i.val + 1).testBit k.val then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> decide

private theorem testBit_pack3 (z0 z1 z2 : ZMod 2) (k : Fin 3) :
    (match k with | 0 => z0 | 1 => z1 | 2 => z2) =
    if ((if z0 = 1 then 1 else 0) + (if z1 = 1 then 2 else 0) +
        (if z2 = 1 then 4 else 0)).testBit k.val then 1 else 0 := by
  fin_cases z0 <;> fin_cases z1 <;> fin_cases z2 <;> fin_cases k <;> decide

private theorem testBit_pack4 (b0 b1 b2 b3 : Bool) (r : Fin 4) :
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
     (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit r.val =
    match r with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 := by
  fin_cases r <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem zmod2_ite_add_ite (p q : Bool) :
    (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) =
      if xor p q then 1 else 0 := by
  cases p <;> cases q <;> decide

private theorem zmod2_bool_and_ite (b c : Bool) :
    (if b then (if c then (1 : ZMod 2) else 0) else 0) = if b && c then 1 else 0 := by
  cases b <;> cases c <;> decide

private theorem steane_fiber_card_eq_two {S : Finset (Fin 7)} (hS : S.card = 3)
    (bS : {i // i ∈ S} → Bool) :
    (univ.filter fun c : {i // i ∉ S} → Bool => hammingSyn (mergeBool S bS c) = 0).card = 2 := by
  classical
  have hSc : Sᶜ.card = 4 := by
    have hsum := card_add_card_compl S
    simp only [Fintype.card_fin, hS] at hsum
    omega
  let e := Sᶜ.orderIsoOfFin hSc
  let j₀ : Fin 7 := (e 0).val
  let j₁ : Fin 7 := (e 1).val
  let j₂ : Fin 7 := (e 2).val
  let j₃ : Fin 7 := (e 3).val
  have h01 : j₀ < j₁ := e.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : j₁ < j₂ := e.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : j₂ < j₃ := e.strictMono (by decide : (2 : Fin 4) < 3)
  let tVec : Fin 3 → ZMod 2 := fun k => ∑ i : {i // i ∈ S}, if bS i then hammingCol i.val k else 0
  let tNat : ℕ :=
    (if tVec 0 = 1 then 1 else 0) + (if tVec 1 = 1 then 2 else 0) + (if tVec 2 = 1 then 4 else 0)
  have htLt : tNat < 8 := by dsimp only [tNat]; split_ifs <;> omega
  let t : Fin 8 := ⟨tNat, htLt⟩
  have htBit : ∀ k : Fin 3, tVec k = if t.val.testBit k.val then 1 else 0 := by
    intro k
    have h := testBit_pack3 (tVec 0) (tVec 1) (tVec 2) k
    fin_cases k <;> exact h
  -- Bijection between `{i // i ∉ S} → Bool` and `Fin 16` via `e`.
  let toFin16 : ({i // i ∉ S} → Bool) → Fin 16 := fun c =>
    ⟨(if c ⟨j₀, mem_compl.1 (e 0).property⟩ then 1 else 0) +
     (if c ⟨j₁, mem_compl.1 (e 1).property⟩ then 2 else 0) +
     (if c ⟨j₂, mem_compl.1 (e 2).property⟩ then 4 else 0) +
     (if c ⟨j₃, mem_compl.1 (e 3).property⟩ then 8 else 0), by split_ifs <;> omega⟩
  have hbit_toFin16 : ∀ (c : {i // i ∉ S} → Bool) (r : Fin 4),
      (toFin16 c).val.testBit r.val = c ⟨(e r).val, mem_compl.1 (e r).property⟩ := by
    intro c r
    have h := testBit_pack4
      (c ⟨j₀, mem_compl.1 (e 0).property⟩)
      (c ⟨j₁, mem_compl.1 (e 1).property⟩)
      (c ⟨j₂, mem_compl.1 (e 2).property⟩)
      (c ⟨j₃, mem_compl.1 (e 3).property⟩) r
    fin_cases r <;> simpa [toFin16, j₀, j₁, j₂, j₃] using h
  have htoFin16_inj : Function.Injective toFin16 := by
    intro c₁ c₂ heq
    funext ⟨x, hx⟩
    obtain ⟨r, hr⟩ := e.surjective ⟨x, mem_compl.2 hx⟩
    have h1 := hbit_toFin16 c₁ r
    have h2 := hbit_toFin16 c₂ r
    rw [heq] at h1
    have hxr : (⟨(e r).val, mem_compl.1 (e r).property⟩ : {i // i ∉ S}) = ⟨x, hx⟩ :=
      Subtype.ext (congrArg (fun p : ↥Sᶜ => p.val) hr)
    rw [hxr] at h1 h2
    exact h1.symm.trans h2
  have htoFin16_surj : Function.Surjective toFin16 := by
    intro m
    refine ⟨fun x => m.val.testBit (e.symm ⟨x.val, mem_compl.2 x.property⟩).val, ?_⟩
    apply Fin.ext
    have h0 : (e.symm ⟨j₀, (e 0).property⟩) = 0 := e.symm_apply_apply 0
    have h1 : (e.symm ⟨j₁, (e 1).property⟩) = 1 := e.symm_apply_apply 1
    have h2 : (e.symm ⟨j₂, (e 2).property⟩) = 2 := e.symm_apply_apply 2
    have h3 : (e.symm ⟨j₃, (e 3).property⟩) = 3 := e.symm_apply_apply 3
    dsimp only [toFin16]
    simp only [h0, h1, h2, h3]
    fin_cases m <;> decide
  have hiff : ∀ c : {i // i ∉ S} → Bool,
      hammingSyn (mergeBool S bS c) = 0 ↔ hamming4SynBit j₀ j₁ j₂ j₃ (toFin16 c) = t.val := by
    intro c
    have hsplit : ∀ k : Fin 3,
        hammingSyn (mergeBool S bS c) k =
          tVec k + ((if (toFin16 c).val.testBit 0 then hammingCol j₀ k else 0) +
                    (if (toFin16 c).val.testBit 1 then hammingCol j₁ k else 0) +
                    (if (toFin16 c).val.testBit 2 then hammingCol j₂ k else 0) +
                    (if (toFin16 c).val.testBit 3 then hammingCol j₃ k else 0)) := by
      intro k
      dsimp only [hammingSyn, tVec]
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
      congr 1
      · refine sum_congr (by ext; simp) fun i _ => ?_
        simp [mergeBool, i.property]
      · have hcompl_eq :
            (∑ x : {x // ¬ x ∈ S}, if mergeBool S bS c x.val then hammingCol x.val k else 0) =
            ∑ r : Fin 4, if c ⟨(e r).val, mem_compl.1 (e r).property⟩ then
              hammingCol (e r).val k else 0 := by
          let e' : Fin 4 ≃ {x // ¬ x ∈ S} :=
            { toFun := fun r => ⟨(e r).val, mem_compl.1 (e r).property⟩
              invFun := fun x => e.symm ⟨x.val, mem_compl.2 x.property⟩
              left_inv := fun r => e.symm_apply_apply r
              right_inv := fun x =>
                Subtype.ext (congrArg (fun p : ↥Sᶜ => p.val) (e.apply_symm_apply _)) }
          exact (Fintype.sum_equiv e' _ _ fun r => by
            simp only [e', Equiv.coe_fn_mk, mergeBool,
              mem_compl.1 (e r).property, ↓reduceDIte]).symm
        rw [hcompl_eq, Fin.sum_univ_four]
        simp only [← hbit_toFin16]
        rfl
    have hbit_eq : ∀ k : Fin 3,
        ((if (toFin16 c).val.testBit 0 then hammingCol j₀ k else 0) +
         (if (toFin16 c).val.testBit 1 then hammingCol j₁ k else 0) +
         (if (toFin16 c).val.testBit 2 then hammingCol j₂ k else 0) +
         (if (toFin16 c).val.testBit 3 then hammingCol j₃ k else 0)) =
        if (hamming4SynBit j₀ j₁ j₂ j₃ (toFin16 c)).testBit k.val then 1 else 0 := by
      intro k
      have htb : ∀ (b : Bool) (n : ℕ),
          (if b then n else 0).testBit k.val = (b && n.testBit k.val) := by
        intro b n; cases b <;> simp
      simp only [hamming4SynBit, Nat.testBit_xor, htb, hammingCol_eq_testBit,
        zmod2_bool_and_ite, zmod2_ite_add_ite]
    have hlt8 : hamming4SynBit j₀ j₁ j₂ j₃ (toFin16 c) < 8 := by
      dsimp only [hamming4SynBit]
      have hxor_lt : ∀ a b : ℕ, a < 8 → b < 8 → a ^^^ b < 8 := by
        intro a b ha hb
        exact Nat.xor_lt_two_pow (n := 3) ha hb
      refine hxor_lt _ _ (hxor_lt _ _ (hxor_lt _ _ ?_ ?_) ?_) ?_ <;>
        (split_ifs <;> omega)
    constructor
    · intro h0
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 3
      · have hk0 := congrFun h0 ⟨k, hk⟩
        simp only [Pi.zero_apply] at hk0
        rw [hsplit ⟨k, hk⟩, hbit_eq ⟨k, hk⟩, htBit ⟨k, hk⟩] at hk0
        cases hA : (t.val).testBit k <;>
        cases hB : (hamming4SynBit j₀ j₁ j₂ j₃ (toFin16 c)).testBit k
        · rfl
        · simp [hA, hB] at hk0
        · simp [hA, hB] at hk0
        · rfl
      · have h3le : 3 ≤ k := by omega
        have h8le : 8 ≤ 2 ^ k := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h3le
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt8 h8le),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le t.isLt h8le)]
    · intro heq
      funext k
      simp only [Pi.zero_apply]
      rw [hsplit k, hbit_eq k, htBit k, heq]
      exact CharTwo.add_self_eq_zero _
  refine (Finset.card_bij (fun c _ => toFin16 c) ?_ ?_ ?_).trans
    (hamming4SynBit_fiber_card j₀ j₁ j₂ j₃ h01 h12 h23 t)
  · intro c hc
    exact mem_filter.2 ⟨mem_univ _, (hiff c).1 (mem_filter.1 hc).2⟩
  · intro c₁ _ c₂ _ h
    exact htoFin16_inj h
  · intro m hm
    obtain ⟨c, rfl⟩ := htoFin16_surj m
    exact ⟨c, mem_filter.2 ⟨mem_univ _, (hiff c).2 (mem_filter.1 hm).2⟩, rfl⟩

/-- Local `Z`-shift vector `v7` making the cross-marginal of the shifted `ℤ₇` circulant `{±1, ±2}`
graph state vanish on every Fano line for every odd `q ≥ 3`. -/
private def v7Shift : Fin 7 → ℤ := ![-1, -1, -1, 0, 1, 0, 0]

/-- Explicit integer cofactor vector supported on `Sᶜ` for each of the seven Fano lines `S`. -/
private def fanoCofactor (i₀ i₁ i₂ : Fin 7) : Fin 7 → ℤ :=
  if i₀ = 0 ∧ i₁ = 1 ∧ i₂ = 2 then ![0, 0, 0, -1, 1, -1, 1]
  else if i₀ = 0 ∧ i₁ = 3 ∧ i₂ = 4 then ![0, 0, 1, 0, 0, -1, 0]
  else if i₀ = 0 ∧ i₁ = 5 ∧ i₂ = 6 then ![0, -1, 1, -1, 1, 0, 0]
  else if i₀ = 1 ∧ i₁ = 3 ∧ i₂ = 5 then ![-1, 0, 0, 0, 0, 0, 1]
  else if i₀ = 1 ∧ i₁ = 4 ∧ i₂ = 6 then ![0, 0, 1, -1, 0, 0, 0]
  else if i₀ = 2 ∧ i₁ = 3 ∧ i₂ = 6 then ![0, 1, 0, 0, -1, 0, 0]
  else ![0, 1, 0, -1, 0, 0, 1]

private theorem fanoCofactor_spec :
    ∀ (i₀ i₁ i₂ : Fin 7), i₀ < i₁ → i₁ < i₂ →
      (∀ k : Fin 3, hammingCol i₀ k + hammingCol i₁ k + hammingCol i₂ k = 0) →
      let c := fanoCofactor i₀ i₁ i₂
      c i₀ = 0 ∧ c i₁ = 0 ∧ c i₂ = 0 ∧
      (∑ j : Fin 7, c j * adjCirc7 i₀ j = 0) ∧
      (∑ j : Fin 7, c j * adjCirc7 i₁ j = 0) ∧
      (∑ j : Fin 7, c j * adjCirc7 i₂ j = 0) ∧
      (∑ j : Fin 7, c j * v7Shift j = 1 ∨
       ∑ j : Fin 7, c j * v7Shift j = -1 ∨
       ∑ j : Fin 7, c j * v7Shift j = 2 ∨
       ∑ j : Fin 7, c j * v7Shift j = -2) := by
  decide

private theorem adjCirc7_symm : ∀ i j : Fin 7, adjCirc7 i j = adjCirc7 j i := by decide

private theorem adjCirc7_ker_trivial {q : ℕ} [NeZero q] (hodd : Odd q) :
    ∀ (S : Finset (Fin 7)), S.card = 3 →
      ∀ v : {i // i ∈ S} → ZMod q,
        (∀ j : {j // j ∉ S}, ∑ i : {i // i ∈ S}, (adjCirc7 i.val j.val : ZMod q) * v i = 0) →
        v = 0 := by
  have hdet : ∀ i₀ i₁ i₂ : Fin 7, i₀ < i₁ → i₁ < i₂ →
      ∃ j₀ j₁ j₂ : Fin 7,
        j₀ ≠ i₀ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧
        j₁ ≠ i₀ ∧ j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧
        j₂ ≠ i₀ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
        (det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = 1 ∨
         det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = -1 ∨
         det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = 2 ∨
         det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
              (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
              (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) = -2) := by
    decide
  refine ker_trivial_card_three (fun i j => (adjCirc7 i j : ZMod q)) fun i₀ i₁ i₂ h01 h12 => ?_
  obtain ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, hu⟩ := hdet i₀ i₁ i₂ h01 h12
  refine ⟨j₀, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  have hcast :
      det3 (adjCirc7 i₀ j₀ : ZMod q) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
           (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
           (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) =
      ((det3 (adjCirc7 i₀ j₀) (adjCirc7 i₀ j₁) (adjCirc7 i₀ j₂)
             (adjCirc7 i₁ j₀) (adjCirc7 i₁ j₁) (adjCirc7 i₁ j₂)
             (adjCirc7 i₂ j₀) (adjCirc7 i₂ j₁) (adjCirc7 i₂ j₂) : ℤ) : ZMod q) := by
    simp [det3]
  rw [hcast]
  exact isUnit_intCast_zmod_of_odd hodd hu

private theorem fanoLine_shift_not_mem_rowspace {q : ℕ} [NeZero q] (h3 : 3 ≤ q) (hodd : Odd q)
    {S : Finset (Fin 7)} (hF : isFanoLine S) (u : {i // i ∈ S} → ZMod q) :
    (fun j : {j // j ∉ S} =>
      ∑ i : {i // i ∈ S}, (adjCirc7 i.val j.val : ZMod q) * u i -
        (v7Shift j.val : ZMod q)) ≠ 0 := by
  intro hz
  let e := S.orderIsoOfFin hF.1
  let i₀ : Fin 7 := (e 0).val
  let i₁ : Fin 7 := (e 1).val
  let i₂ : Fin 7 := (e 2).val
  have h01 : i₀ < i₁ := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : i₁ < i₂ := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hSeq : S = {i₀, i₁, i₂} := by
    ext x
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      obtain ⟨r, hr⟩ := e.surjective ⟨x, hx⟩
      fin_cases r
      · left; exact (congrArg Subtype.val hr).symm
      · right; left; exact (congrArg Subtype.val hr).symm
      · right; right; exact (congrArg Subtype.val hr).symm
    · rintro (rfl | rfl | rfl)
      · exact (e 0).property
      · exact (e 1).property
      · exact (e 2).property
  have hfanoCol : ∀ k : Fin 3, hammingCol i₀ k + hammingCol i₁ k + hammingCol i₂ k = 0 := by
    intro k
    have hk := hF.2 k
    rw [hSeq, sum_insert (by simp [h01.ne, (h01.trans h12).ne]), sum_pair h12.ne,
      ← add_assoc] at hk
    exact hk
  obtain ⟨hc0, hc1, hc2, ha0, ha1, ha2, hvu⟩ := fanoCofactor_spec i₀ i₁ i₂ h01 h12 hfanoCol
  set c := fanoCofactor i₀ i₁ i₂
  have hcS : ∀ j ∈ S, c j = 0 := by
    intro j hj
    rw [hSeq] at hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
  have hzero : ∑ j : {j // j ∉ S}, (c j.val : ZMod q) *
      (∑ i : {i // i ∈ S}, (adjCirc7 i.val j.val : ZMod q) * u i - (v7Shift j.val : ZMod q)) = 0 :=
    sum_eq_zero fun j _ => by rw [congrFun hz j, Pi.zero_apply, mul_zero]
  have hsplit :
      (∑ j : {j // j ∉ S}, (c j.val : ZMod q) *
        (∑ i : {i // i ∈ S}, (adjCirc7 i.val j.val : ZMod q) * u i - (v7Shift j.val : ZMod q))) =
      (∑ i : {i // i ∈ S}, (∑ j : {j // j ∉ S}, (c j.val : ZMod q) *
        (adjCirc7 i.val j.val : ZMod q)) * u i) -
      ∑ j : {j // j ∉ S}, (c j.val : ZMod q) * (v7Shift j.val : ZMod q) := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => by ring
  have hfull_A : ∀ i : {i // i ∈ S},
      ∑ j : {j // j ∉ S}, (c j.val : ZMod q) * (adjCirc7 i.val j.val : ZMod q) = 0 := by
    intro i
    have hsum : (∑ j : {j // j ∉ S}, (c j.val : ZMod q) * (adjCirc7 i.val j.val : ZMod q)) =
        ((∑ j : Fin 7, c j * adjCirc7 i.val j : ℤ) : ZMod q) := by
      push_cast
      have hS0 : ∑ x ∈ S, (c x : ZMod q) * (adjCirc7 i.val x : ZMod q) = 0 :=
        sum_eq_zero fun x hx => by rw [hcS x hx, Int.cast_zero, zero_mul]
      have htot : ∑ x ∈ Sᶜ, (c x : ZMod q) * (adjCirc7 i.val x : ZMod q) =
          ∑ x : Fin 7, (c x : ZMod q) * (adjCirc7 i.val x : ZMod q) := by
        rw [← zero_add (∑ x ∈ Sᶜ, _), ← hS0, sum_add_sum_compl]
      rw [← htot, ← sum_coe_sort Sᶜ]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
    rw [hsum]
    have hiS : i.val ∈ ({i₀, i₁, i₂} : Finset (Fin 7)) := hSeq ▸ i.property
    simp only [mem_insert, mem_singleton] at hiS
    rcases hiS with hi | hi | hi <;> simp [hi, ha0, ha1, ha2]
  have hfull_v : (∑ j : {j // j ∉ S}, (c j.val : ZMod q) * (v7Shift j.val : ZMod q)) =
      ((∑ j : Fin 7, c j * v7Shift j : ℤ) : ZMod q) := by
    push_cast
    have hS0 : ∑ x ∈ S, (c x : ZMod q) * (v7Shift x : ZMod q) = 0 :=
      sum_eq_zero fun x hx => by rw [hcS x hx, Int.cast_zero, zero_mul]
    have htot : ∑ x ∈ Sᶜ, (c x : ZMod q) * (v7Shift x : ZMod q) =
        ∑ x : Fin 7, (c x : ZMod q) * (v7Shift x : ZMod q) := by
      rw [← zero_add (∑ x ∈ Sᶜ, _), ← hS0, sum_add_sum_compl]
    rw [← htot, ← sum_coe_sort Sᶜ]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
  rw [hsplit, sum_eq_zero fun i _ => by rw [hfull_A i, zero_mul], zero_sub, neg_eq_zero,
    hfull_v] at hzero
  have hunit : IsUnit ((∑ j : Fin 7, c j * v7Shift j : ℤ) : ZMod q) :=
    isUnit_intCast_zmod_of_odd hodd hvu
  rw [hzero] at hunit
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  exact not_isUnit_zero hunit

private noncomputable def circ7Vec (q : ℕ) [NeZero q] (x : Fin 7 → ZMod q) : ℂ :=
  (((Real.sqrt (q : ℝ)) ^ 7 : ℝ) : ℂ)⁻¹ *
    (zmodPhaseChar q).toFun (graphQuadForm (fun i j => (adjCirc7 i j : ZMod q)) x)

private noncomputable def circ7ShiftVec (q : ℕ) [NeZero q] (x : Fin 7 → ZMod q) : ℂ :=
  (zmodPhaseChar q).toFun (∑ i : Fin 7, (v7Shift i : ZMod q) * x i) * circ7Vec q x

private theorem circ7Vec_norm_sq (q : ℕ) [NeZero q] :
    (((Real.sqrt (q : ℝ)) ^ 7 : ℝ) : ℂ)⁻¹ * star ((((Real.sqrt (q : ℝ)) ^ 7 : ℝ) : ℂ)⁻¹) =
      ((q : ℂ) ^ 7)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    ← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_pow,
    Complex.ofReal_natCast]

private theorem circ7Vec_marginal {q : ℕ} [NeZero q] (hodd : Odd q)
    {S : Finset (Fin 7)} (hScard : S.card = 3) (r r' : {i // i ∈ S} → ZMod q) :
    ∑ c : {i // i ∉ S} → ZMod q, circ7Vec q (mergeCfg S r c) * star (circ7Vec q (mergeCfg S r' c)) =
      if r = r' then ((q : ℂ) ^ 3)⁻¹ else 0 := by
  let χ := zmodPhaseChar q
  let A : Fin 7 → Fin 7 → ZMod q := fun i j => (adjCirc7 i j : ZMod q)
  have hA : ∀ i j, A i j = A j i := fun i j => by simp [A, adjCirc7_symm i j]
  let internal : ZMod q := ∑ i : Fin 7, ∑ j : Fin 7,
    if i ∈ S ∧ j ∈ S ∧ i < j then
      A i j * (mergeCfg S r (fun _ => 0) i * mergeCfg S r (fun _ => 0) j -
               mergeCfg S r' (fun _ => 0) i * mergeCfg S r' (fun _ => 0) j)
    else 0
  let z : {j // j ∉ S} → ZMod q := fun j => ∑ i : {i // i ∈ S}, A i.val j.val * (r i - r' i)
  have hterm : ∀ c : {i // i ∉ S} → ZMod q,
      circ7Vec q (mergeCfg S r c) * star (circ7Vec q (mergeCfg S r' c)) =
      ((q : ℂ) ^ 7)⁻¹ * χ.toFun internal * χ.toFun (∑ j : {j // j ∉ S}, z j * c j) := by
    intro c
    have hrearr : ∀ (a b d e : ℂ), (a * b) * (d * e) = (a * d) * (b * e) := fun _ _ _ _ => by ring
    dsimp only [circ7Vec]
    rw [star_mul', hrearr, circ7Vec_norm_sq q]
    change ((q : ℂ) ^ 7)⁻¹ * (χ.toFun (graphQuadForm A (mergeCfg S r c)) *
        star (χ.toFun (graphQuadForm A (mergeCfg S r' c)))) = _
    rw [χ.star_eq, ← χ.map_add, ← sub_eq_add_neg,
      graphQuadForm_sub_eq A hA S (mergeCfg S r c) (mergeCfg S r' c)
        (fun j hj => by simp [mergeCfg, hj]),
      χ.map_add, ← mul_assoc]
    refine congrArg₂ (· * ·)
      (congrArg (((q : ℂ) ^ 7)⁻¹ * ·) (congrArg χ.toFun ?_)) (congrArg χ.toFun ?_)
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases h : i ∈ S ∧ j ∈ S ∧ i < j <;> simp [h, mergeCfg]
    · refine sum_congr rfl fun j _ => ?_
      simp only [mergeCfg, j.property, ↓reduceDIte, z]
      congr 1
      refine sum_congr rfl fun i _ => by simp [i.property]
  simp_rw [hterm, ← mul_sum]
  by_cases hrr : r = r'
  · subst hrr
    have hz0 : z = 0 := by funext j; simp [z]
    have hint0 : internal = 0 := by
      dsimp only [internal]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => by split_ifs <;> simp
    simp only [hz0, Pi.zero_apply, zero_mul, sum_const_zero, hint0, χ.map_zero, mul_one,
      sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin, hScard, nsmul_eq_mul, ↓reduceIte]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    push_cast
    field_simp [hq0]
  · have hvne : (fun i : {i // i ∈ S} => r i - r' i) ≠ 0 := by
      intro hv0; apply hrr; funext i; exact sub_eq_zero.1 (congrFun hv0 i)
    have hzne : z ≠ 0 := fun hz0 =>
      hvne (adjCirc7_ker_trivial hodd S hScard _ fun j => congrFun hz0 j)
    rw [χ.sum_dotProduct_eq_zero hzne, mul_zero]
    simp [hrr]

private theorem circ7ShiftVec_marginal {q : ℕ} [NeZero q] (hodd : Odd q)
    {S : Finset (Fin 7)} (hScard : S.card = 3) (r r' : {i // i ∈ S} → ZMod q) :
    ∑ c : {i // i ∉ S} → ZMod q,
        circ7ShiftVec q (mergeCfg S r c) * star (circ7ShiftVec q (mergeCfg S r' c)) =
      if r = r' then ((q : ℂ) ^ 3)⁻¹ else 0 := by
  let χ := zmodPhaseChar q
  have hterm : ∀ c : {i // i ∉ S} → ZMod q,
      circ7ShiftVec q (mergeCfg S r c) * star (circ7ShiftVec q (mergeCfg S r' c)) =
      χ.toFun (∑ i : {i // i ∈ S}, (v7Shift i.val : ZMod q) * (r i - r' i)) *
        (circ7Vec q (mergeCfg S r c) * star (circ7Vec q (mergeCfg S r' c))) := by
    intro c
    dsimp only [circ7ShiftVec]
    rw [star_mul', ← mul_assoc, mul_right_comm (χ.toFun _), χ.star_eq, ← χ.map_add,
      ← sub_eq_add_neg, mul_assoc]
    congr 2
    rw [← sum_sub_distrib, ← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
    have hcompl0 : ∑ j : {j // ¬ j ∈ S},
        ((v7Shift j.val : ZMod q) * mergeCfg S r c j.val -
         (v7Shift j.val : ZMod q) * mergeCfg S r' c j.val) = 0 :=
      sum_eq_zero fun j _ => by simp [mergeCfg, j.property]
    rw [hcompl0, add_zero]
    refine sum_congr (by ext; simp) fun i _ => by simp [mergeCfg, i.property, mul_sub]
  simp_rw [hterm, ← mul_sum, circ7Vec_marginal hodd hScard r r']
  split_ifs with hrr
  · subst hrr; simp [χ.map_zero]
  · simp

private theorem circ7_cross_marginal_eq_zero {q : ℕ} [NeZero q] (h3 : 3 ≤ q) (hodd : Odd q)
    {S : Finset (Fin 7)} (hF : isFanoLine S) (r r' : {i // i ∈ S} → ZMod q) :
    ∑ c : {i // i ∉ S} → ZMod q,
      circ7Vec q (mergeCfg S r c) * star (circ7ShiftVec q (mergeCfg S r' c)) = 0 := by
  let χ := zmodPhaseChar q
  let A : Fin 7 → Fin 7 → ZMod q := fun i j => (adjCirc7 i j : ZMod q)
  have hA : ∀ i j, A i j = A j i := fun i j => by simp [A, adjCirc7_symm i j]
  let internal : ZMod q :=
    (∑ i : Fin 7, ∑ j : Fin 7,
      if i ∈ S ∧ j ∈ S ∧ i < j then
        A i j * (mergeCfg S r (fun _ => 0) i * mergeCfg S r (fun _ => 0) j -
                 mergeCfg S r' (fun _ => 0) i * mergeCfg S r' (fun _ => 0) j)
      else 0) -
    ∑ i : {i // i ∈ S}, (v7Shift i.val : ZMod q) * r' i
  let z : {j // j ∉ S} → ZMod q := fun j =>
    ∑ i : {i // i ∈ S}, A i.val j.val * (r i - r' i) - (v7Shift j.val : ZMod q)
  have hterm : ∀ c : {i // i ∉ S} → ZMod q,
      circ7Vec q (mergeCfg S r c) * star (circ7ShiftVec q (mergeCfg S r' c)) =
      ((q : ℂ) ^ 7)⁻¹ * χ.toFun internal * χ.toFun (∑ j : {j // j ∉ S}, z j * c j) := by
    intro c
    have hrearr : ∀ (a b c1 d e : ℂ), (a * b) * (c1 * (d * e)) = (a * d) * (b * (c1 * e)) :=
      fun _ _ _ _ _ => by ring
    dsimp only [circ7ShiftVec, circ7Vec]
    rw [star_mul', star_mul', hrearr, circ7Vec_norm_sq q]
    change ((q : ℂ) ^ 7)⁻¹ * (χ.toFun (graphQuadForm A (mergeCfg S r c)) *
        (star (χ.toFun (∑ i : Fin 7, (v7Shift i : ZMod q) * mergeCfg S r' c i)) *
         star (χ.toFun (graphQuadForm A (mergeCfg S r' c))))) = _
    rw [χ.star_eq, χ.star_eq, ← χ.map_add, ← χ.map_add]
    have hexp :
        graphQuadForm A (mergeCfg S r c) +
          (-(∑ i : Fin 7, (v7Shift i : ZMod q) * mergeCfg S r' c i) +
            -graphQuadForm A (mergeCfg S r' c)) =
        internal + ∑ j : {j // j ∉ S}, z j * c j := by
      have hqsub := graphQuadForm_sub_eq A hA S (mergeCfg S r c) (mergeCfg S r' c)
        (fun j hj => by simp [mergeCfg, hj])
      have hlin : ∑ i : Fin 7, (v7Shift i : ZMod q) * mergeCfg S r' c i =
          (∑ i : {i // i ∈ S}, (v7Shift i.val : ZMod q) * r' i) +
          ∑ j : {j // j ∉ S}, (v7Shift j.val : ZMod q) * c j := by
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ S)]
        congr 1
        · refine sum_congr (by ext; simp) fun i _ => by simp [mergeCfg, i.property]
        · refine sum_congr (by ext; simp) fun j _ => by simp [mergeCfg, j.property]
      have h1 : graphQuadForm A (mergeCfg S r c) +
          (-(∑ i : Fin 7, (v7Shift i : ZMod q) * mergeCfg S r' c i) +
            -graphQuadForm A (mergeCfg S r' c)) =
          (graphQuadForm A (mergeCfg S r c) - graphQuadForm A (mergeCfg S r' c)) -
            ∑ i : Fin 7, (v7Shift i : ZMod q) * mergeCfg S r' c i := by ring
      rw [h1, hqsub, hlin]
      have hint_eq :
          (∑ i : Fin 7, ∑ j : Fin 7,
            if i ∈ S ∧ j ∈ S ∧ i < j then
              A i j * (mergeCfg S r c i * mergeCfg S r c j -
                       mergeCfg S r' c i * mergeCfg S r' c j)
            else 0) =
          (∑ i : Fin 7, ∑ j : Fin 7,
            if i ∈ S ∧ j ∈ S ∧ i < j then
              A i j * (mergeCfg S r (fun _ => 0) i * mergeCfg S r (fun _ => 0) j -
                       mergeCfg S r' (fun _ => 0) i * mergeCfg S r' (fun _ => 0) j)
            else 0) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i ∈ S ∧ j ∈ S ∧ i < j <;> simp [h, mergeCfg]
      have hcross_eq :
          (∑ j : {j // j ∉ S},
            (∑ i : {i // i ∈ S}, A i.val j.val *
              (mergeCfg S r c i.val - mergeCfg S r' c i.val)) * mergeCfg S r c j.val) -
          (∑ j : {j // j ∉ S}, (v7Shift j.val : ZMod q) * c j) =
          ∑ j : {j // j ∉ S}, z j * c j := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [mergeCfg, j.property, ↓reduceDIte, z, sub_mul]
        congr 2
        refine sum_congr rfl fun i _ => by simp [i.property]
      rw [hint_eq]
      dsimp only [internal]
      rw [← hcross_eq]
      ring
    rw [hexp, χ.map_add, ← mul_assoc]
  simp_rw [hterm, ← mul_sum]
  rw [χ.sum_dotProduct_eq_zero (fanoLine_shift_not_mem_rowspace h3 hodd hF fun i => r i - r' i),
    mul_zero]

/-- **`AME(7, 2q)` (`((7, 1, 4))_{2q}`) exists for every odd `q ≥ 3`** (in particular
**`AME(7, 6)`**; Shi–Zhang–Zhao–Li): pairs the two logical states `|0_L⟩, |1_L⟩` of the
`[[7, 1, 3]]₂` Steane code with the `ℤ₇` circulant `{±1, ±2}` graph state `|φ₀⟩` and its local
`Z`-shifted partner `|φ₁⟩ = Z^{v7} |φ₀⟩`, whose cross-marginal vanishes on all seven Fano lines. -/
theorem exists_ame_seven_two_mul_of_odd {q : ℕ} [NeZero q] (h3 : 3 ≤ q) (hodd : Odd q) :
    ∃ Q : QCode (Fin 7 → ZMod (2 * q)), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  classical
  have : NeZero (2 * q) := ⟨by omega⟩
  let e : ZMod (2 * q) ≃ Bool × ZMod q :=
    Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_prod])
  let ψ : (Fin 7 → ZMod (2 * q)) → ℂ := fun cfg =>
    (4 : ℂ)⁻¹ *
      ((if isSteaneEven (fun i => (e (cfg i)).1) then circ7Vec q (fun i => (e (cfg i)).2) else 0) +
       (if isSteaneOdd (fun i => (e (cfg i)).1) then
          circ7ShiftVec q (fun i => (e (cfg i)).2) else 0))
  have hMarg3 : ∀ (S : Finset (Fin 7)), S.card = 3 → IsUniformMarginal ψ S := by
    intro S hScard cfg cfg'
    let bS : {i // i ∈ S} → Bool := fun i => (e (cfg i)).1
    let rS : {i // i ∈ S} → ZMod q := fun i => (e (cfg i)).2
    let bS' : {i // i ∈ S} → Bool := fun i => (e (cfg' i)).1
    let rS' : {i // i ∈ S} → ZMod q := fun i => (e (cfg' i)).2
    let eExt : ({i // i ∉ S} → ZMod (2 * q)) ≃
        (({i // i ∉ S} → Bool) × ({i // i ∉ S} → ZMod q)) :=
      (Equiv.arrowCongr (Equiv.refl _) e).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    have hmergeB : ∀ (x : {i // i ∈ S} → ZMod (2 * q)) (c : {i // i ∉ S} → ZMod (2 * q)),
        (fun i => (e (mergeCfg S x c i)).1) =
          mergeBool S (fun i => (e (x i)).1) (eExt c).1 := by
      intro x c; funext i; by_cases hi : i ∈ S <;> simp [mergeCfg, mergeBool, hi, eExt]
    have hmergeQ : ∀ (x : {i // i ∈ S} → ZMod (2 * q)) (c : {i // i ∉ S} → ZMod (2 * q)),
        (fun i => (e (mergeCfg S x c i)).2) =
          mergeCfg S (fun i => (e (x i)).2) (eExt c).2 := by
      intro x c; funext i; by_cases hi : i ∈ S <;> simp [mergeCfg, hi, eExt]
    rw [Fintype.sum_equiv eExt _ (fun p : ({i // i ∉ S} → Bool) × ({i // i ∉ S} → ZMod q) =>
        (16 : ℂ)⁻¹ *
          (((if isSteaneEven (mergeBool S bS p.1) then circ7Vec q (mergeCfg S rS p.2) else 0) +
            (if isSteaneOdd (mergeBool S bS p.1) then
              circ7ShiftVec q (mergeCfg S rS p.2) else 0)) *
           star ((if isSteaneEven (mergeBool S bS' p.1) then
              circ7Vec q (mergeCfg S rS' p.2) else 0) +
                 (if isSteaneOdd (mergeBool S bS' p.1) then
              circ7ShiftVec q (mergeCfg S rS' p.2) else 0))))
      fun c => by
        dsimp only [ψ]
        rw [hmergeB, hmergeB, hmergeQ, hmergeQ]
        have h16 : (4 : ℂ)⁻¹ * star (4 : ℂ)⁻¹ = (16 : ℂ)⁻¹ := by norm_num
        rw [star_mul', ← mul_assoc, mul_right_comm (4 : ℂ)⁻¹, h16, mul_assoc]]
    rw [← mul_sum, Fintype.sum_prod_type]
    have hexpand : ∀ cB : {i // i ∉ S} → Bool,
        (∑ cQ : {i // i ∉ S} → ZMod q,
          ((if isSteaneEven (mergeBool S bS cB) then circ7Vec q (mergeCfg S rS cQ) else 0) +
           (if isSteaneOdd (mergeBool S bS cB) then
              circ7ShiftVec q (mergeCfg S rS cQ) else 0)) *
          star ((if isSteaneEven (mergeBool S bS' cB) then
              circ7Vec q (mergeCfg S rS' cQ) else 0) +
                (if isSteaneOdd (mergeBool S bS' cB) then
              circ7ShiftVec q (mergeCfg S rS' cQ) else 0))) =
        (if isSteaneEven (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB) then
          (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0) +
        (if isSteaneOdd (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB) then
          (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0) := by
      intro cB
      have hterm4 : ∀ cQ : {i // i ∉ S} → ZMod q,
          ((if isSteaneEven (mergeBool S bS cB) then circ7Vec q (mergeCfg S rS cQ) else 0) +
           (if isSteaneOdd (mergeBool S bS cB) then
              circ7ShiftVec q (mergeCfg S rS cQ) else 0)) *
          star ((if isSteaneEven (mergeBool S bS' cB) then
              circ7Vec q (mergeCfg S rS' cQ) else 0) +
                (if isSteaneOdd (mergeBool S bS' cB) then
              circ7ShiftVec q (mergeCfg S rS' cQ) else 0)) =
          (if isSteaneEven (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB) then
            circ7Vec q (mergeCfg S rS cQ) * star (circ7Vec q (mergeCfg S rS' cQ)) else 0) +
          (if isSteaneOdd (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB) then
            circ7ShiftVec q (mergeCfg S rS cQ) *
              star (circ7ShiftVec q (mergeCfg S rS' cQ)) else 0) +
          (if isSteaneEven (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB) then
            circ7Vec q (mergeCfg S rS cQ) * star (circ7ShiftVec q (mergeCfg S rS' cQ)) else 0) +
          (if isSteaneOdd (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB) then
            circ7ShiftVec q (mergeCfg S rS cQ) * star (circ7Vec q (mergeCfg S rS' cQ)) else 0) := by
        intro cQ
        by_cases hE : isSteaneEven (mergeBool S bS cB) <;>
        by_cases hO : isSteaneOdd (mergeBool S bS cB) <;>
        by_cases hE' : isSteaneEven (mergeBool S bS' cB) <;>
        by_cases hO' : isSteaneOdd (mergeBool S bS' cB) <;>
        simp only [hE, hO, hE', hO', and_self, and_false, false_and, ↓reduceIte,
          add_zero, zero_add, star_add, star_zero, mul_zero, zero_mul, add_mul, mul_add]
        all_goals ring
      simp_rw [hterm4, sum_add_distrib]
      have h01 : (∑ cQ : {i // i ∉ S} → ZMod q,
          if isSteaneEven (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB) then
            circ7Vec q (mergeCfg S rS cQ) * star (circ7ShiftVec q (mergeCfg S rS' cQ))
          else 0) = 0 := by
        by_cases h : isSteaneEven (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB)
        · simp only [ite_eq_left h]
          have hF : isFanoLine S := isFanoLine_of_steaneEven_steaneOdd hScard h.1 h.2
            fun j hj => by simp [mergeBool, hj]
          exact circ7_cross_marginal_eq_zero h3 hodd hF rS rS'
        · simp [h]
      have h10 : (∑ cQ : {i // i ∉ S} → ZMod q,
          if isSteaneOdd (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB) then
            circ7ShiftVec q (mergeCfg S rS cQ) * star (circ7Vec q (mergeCfg S rS' cQ))
          else 0) = 0 := by
        by_cases h : isSteaneOdd (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB)
        · simp only [ite_eq_left h]
          have hF : isFanoLine S := isFanoLine_of_steaneEven_steaneOdd hScard h.2 h.1
            fun j hj => by simp [mergeBool, hj]
          have hswap : ∀ cQ : {i // i ∉ S} → ZMod q,
              circ7ShiftVec q (mergeCfg S rS cQ) * star (circ7Vec q (mergeCfg S rS' cQ)) =
              star (circ7Vec q (mergeCfg S rS' cQ) * star (circ7ShiftVec q (mergeCfg S rS cQ))) :=
            fun cQ => by rw [star_mul', star_star, mul_comm]
          simp_rw [hswap, ← star_sum]
          rw [circ7_cross_marginal_eq_zero h3 hodd hF rS' rS, star_zero]
        · simp [h]
      rw [h01, h10, add_zero, add_zero]
      congr 1
      · by_cases h : isSteaneEven (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB)
        · simp only [ite_eq_left h]
          exact circ7Vec_marginal hodd hScard rS rS'
        · simp [h]
      · by_cases h : isSteaneOdd (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB)
        · simp only [ite_eq_left h]
          exact circ7ShiftVec_marginal hodd hScard rS rS'
        · simp [h]
    simp_rw [hexpand, sum_add_distrib]
    by_cases hbb : bS = bS'
    · rw [← hbb]
      have hsum_cnt :
          (∑ cB : {i // i ∉ S} → Bool,
            if isSteaneEven (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS cB) then
              (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0) +
          (∑ cB : {i // i ∉ S} → Bool,
            if isSteaneOdd (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS cB) then
              (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0) =
          (2 : ℂ) * (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) := by
        rw [← sum_add_distrib]
        have hpart : ∀ cB : {i // i ∉ S} → Bool,
            (if isSteaneEven (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS cB) then
              (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0) +
            (if isSteaneOdd (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS cB) then
              (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0) =
            if hammingSyn (mergeBool S bS cB) = 0 then
              (if rS = rS' then ((q : ℂ) ^ 3)⁻¹ else 0) else 0 := by
          intro cB
          by_cases hsyn : hammingSyn (mergeBool S bS cB) = 0
          · have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            rcases hZ2 (boolParity (mergeBool S bS cB)) with hp0 | hp1
            · have hE : isSteaneEven (mergeBool S bS cB) := ⟨hsyn, hp0⟩
              have hO : ¬ isSteaneOdd (mergeBool S bS cB) := fun h =>
                absurd (hp0.symm.trans h.2) (by decide)
              simp [hsyn, hE, hO]
            · have hO : isSteaneOdd (mergeBool S bS cB) := ⟨hsyn, hp1⟩
              have hE : ¬ isSteaneEven (mergeBool S bS cB) := fun h =>
                absurd (h.2.symm.trans hp1) (by decide)
              simp [hsyn, hE, hO]
          · have hE : ¬ isSteaneEven (mergeBool S bS cB) := fun h => hsyn h.1
            have hO : ¬ isSteaneOdd (mergeBool S bS cB) := fun h => hsyn h.1
            simp [hsyn, hE, hO]
        simp_rw [hpart]
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
          steane_fiber_card_eq_two hScard bS]
        norm_num
      rw [hsum_cnt]
      by_cases hrr : rS = rS'
      · have hcfg : cfg = cfg' := by
          funext i
          apply e.injective
          exact Prod.ext (congrFun ‹bS = bS'› i) (congrFun hrr i)
        simp only [hrr, hcfg, ↓reduceIte, hScard]
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
        push_cast
        field_simp [hq0]
        ring
      · have hcfg : cfg ≠ cfg' := fun h => hrr (by funext i; simp [rS, rS', h])
        simp [hrr, hcfg]
    · have hcfg : cfg ≠ cfg' := fun h => hbb (by funext i; simp [bS, bS', h])
      have hE0 : ∀ cB : {i // i ∉ S} → Bool,
          ¬ (isSteaneEven (mergeBool S bS cB) ∧ isSteaneEven (mergeBool S bS' cB)) := by
        rintro cB ⟨h1, h2⟩
        have heq := steaneEven_eq_of_agree_compl hScard h1 h2 fun j hj => by simp [mergeBool, hj]
        apply hbb
        funext i
        have := congrFun heq i.val
        simpa [mergeBool, i.property] using this
      have hO0 : ∀ cB : {i // i ∉ S} → Bool,
          ¬ (isSteaneOdd (mergeBool S bS cB) ∧ isSteaneOdd (mergeBool S bS' cB)) := by
        rintro cB ⟨h1, h2⟩
        have heq := steaneOdd_eq_of_agree_compl hScard h1 h2 fun j hj => by simp [mergeBool, hj]
        apply hbb
        funext i
        have := congrFun heq i.val
        simpa [mergeBool, i.property] using this
      simp [hE0, hO0, hcfg]
  have hMargAll : ∀ S' : Finset (Fin 7), S'.card < 4 → IsUniformMarginal ψ S' := by
    intro S' hS'
    have hle : S'.card ≤ 3 := Nat.lt_succ_iff.1 hS'
    obtain ⟨T, hST, hTcard⟩ := exists_superset_card_eq hle (by simp : 3 ≤ Fintype.card (Fin 7))
    exact isUniformMarginal_of_subset hST (hMarg3 T hTcard)
  have hnorm1 : star ψ ⬝ᵥ ψ = 1 :=
    norm_eq_one_of_isUniformMarginal (hMargAll ∅ (by simp))
  refine ⟨Submodule.span ℂ {ψ}, ?_, ?_⟩
  · exact finrank_span_singleton fun h0 => by simp [h0] at hnorm1
  · exact (isQuditPure_span_singleton_iff_isUniformMarginal hnorm1).2 hMargAll

/-- **`AME(7, d)` (`((7, 1, 4))_d`) exists for EVERY local dimension `d ≥ 3`**:
combines `exists_ame_seven_of_mod_four_ne_two` (`d % 4 ≠ 2`) with the Steane-paired graph-state
construction `exists_ame_seven_two_mul_of_odd` (`d % 4 = 2`, `d ≥ 6`). -/
theorem exists_ame_seven {d : ℕ} [NeZero d] (h3 : 3 ≤ d) :
    ∃ Q : QCode (Fin 7 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4 := by
  by_cases hmod : d % 4 = 2
  · set q := d / 2
    have hq3 : 3 ≤ q := by omega
    have hqodd : Odd q := by rw [Nat.odd_iff]; omega
    have heq : 2 * q = d := by omega
    have : NeZero q := ⟨by omega⟩
    exact exists_ame_seven_cast heq (exists_ame_seven_two_mul_of_odd hq3 hqodd)
  · exact exists_ame_seven_of_mod_four_ne_two h3 hmod

/-- **Complete classification of 7-qudit `AME(7, d)` states across ALL local dimensions `d ≥ 2`**:
an `AME(7, d)` state (`((7, 1, 4))_d`) exists if and only if `3 ≤ d` (combining
Huber–Gühne–Siewert's `not_ame_seven_qubit` at `d = 2` with `exists_ame_seven` for all `d ≥ 3`). -/
theorem exists_ame_seven_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (∃ Q : QCode (Fin 7 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨Q, hK, hP⟩
    by_contra hlt
    have hd2 : d = 2 := by omega
    subst hd2
    exact not_ame_seven_qubit Q hK hP (by simp)
  · exact exists_ame_seven

/-- **Classification of `AME(7, d)` for `d = 2 ∨ d % 4 ≠ 2`** (special case of
`exists_ame_seven_iff`). -/
theorem exists_ame_seven_iff_of_eq_two_or_mod_four_ne_two {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (_h : d = 2 ∨ d % 4 ≠ 2) :
    (∃ Q : QCode (Fin 7 → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure 4) ↔ 3 ≤ d :=
  exists_ame_seven_iff hd

/-- **Complete all-dimensions classification of `AME(n, d)` for ALL `1 ≤ n ≤ 7` and ALL local
dimensions `d ≥ 2`**: an `AME(n, d)` state (`((n, 1, n / 2 + 1))_d`) exists if and only if
`(n ≠ 4 ∧ n ≠ 7) ∨ 3 ≤ d` (the ONLY nonexistent pairs for `1 ≤ n ≤ 7, d ≥ 2` are the two qubit
obstructions `AME(4, 2)` and `AME(7, 2)`). -/
theorem exists_ame_le_seven_iff {n d : ℕ} [NeZero d] (hn1 : 1 ≤ n) (hn7 : n ≤ 7) (hd : 2 ≤ d) :
    (∃ Q : QCode (Fin n → ZMod d), finrank ℂ Q = 1 ∧ Q.IsQuditPure (n / 2 + 1)) ↔
      ((n ≠ 4 ∧ n ≠ 7) ∨ 3 ≤ d) := by
  by_cases h7 : n = 7
  · subst h7
    simpa using exists_ame_seven_iff hd
  · have h6 : n ≤ 6 := by omega
    simpa [h7] using exists_ame_le_six_iff hn1 h6 hd

end AMESeven

end QCode
