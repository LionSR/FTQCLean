/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier–Motzkin elimination and Farkas' lemma

Over any ordered field `K`, a finite system of linear inequalities `A x ≤ b` either has a
solution or has an *infeasibility certificate*: a vector `y ≥ 0` with `yᵀ A = 0` and
`yᵀ b < 0`, and not both.

* `FourierMotzkin.not_feasible_of_certificate`: a certificate rules out solutions.
* `FourierMotzkin.certificate_of_not_feasible`: the converse, by Fourier–Motzkin elimination.
  Eliminating the last variable replaces the system by nonnegative combinations of pairs of
  rows (`FourierMotzkin.M`); the reduced system is solvable iff the original one is, and a
  certificate of the reduced system pulls back along the combination matrix.
* `FourierMotzkin.feasible_iff`: the theorem of the alternative.
* `FourierMotzkin.farkas` (Farkas 1902): `A x = b, x ≥ 0` is solvable iff every `y` with
  `yᵀ A ≥ 0` has `yᵀ b ≥ 0`.

## References

* J. Fourier (1827), T. S. Motzkin (1936); A. Schrijver, *Theory of linear and integer
  programming*, Wiley (1986), §12.2.
-/

namespace FourierMotzkin

open Matrix Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The system `A x ≤ b` has a solution. -/
def Feasible {ι n : Type*} [Fintype n] (A : Matrix ι n K) (b : ι → K) : Prop :=
  ∃ x : n → K, ∀ i, (A *ᵥ x) i ≤ b i

/-- An infeasibility certificate. -/
def Certificate {ι n : Type*} [Fintype ι] (A : Matrix ι n K) (b : ι → K) (y : ι → K) : Prop :=
  0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0

/-- **Weak alternative.** A certificate rules out solutions. -/
theorem not_feasible_of_certificate {ι n : Type*} [Fintype ι] [Fintype n] {A : Matrix ι n K}
    {b : ι → K} {y : ι → K} (hy : Certificate A b y) : ¬ Feasible A b := by
  rintro ⟨x, hx⟩
  obtain ⟨hy0, hyA, hyb⟩ := hy
  have h1 : y ⬝ᵥ (A *ᵥ x) ≤ y ⬝ᵥ b :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy0 i)
  rw [dotProduct_mulVec, hyA, zero_dotProduct] at h1
  exact absurd hyb (not_lt.2 h1)

omit [IsStrictOrderedRing K] in
/-- Choosing a value between finitely many lower and upper bounds. -/
theorem exists_between_finset (L U : Finset K) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : K, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  by_cases hL : L.Nonempty
  · exact ⟨L.max' hL, fun l hl => le_max' L l hl, fun u hu => max'_le L hL u fun l hl =>
      h l hl u hu⟩
  · rw [not_nonempty_iff_eq_empty] at hL
    by_cases hU : U.Nonempty
    · exact ⟨U.min' hU, by simp [hL], fun u hu => min'_le U u hu⟩
    · rw [not_nonempty_iff_eq_empty] at hU
      exact ⟨0, by simp [hL], by simp [hU]⟩

section Step

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K)

/-- The combination matrix eliminating a variable with column `a`: a row with `a i = 0` is
kept, and each pair `p, q` with `a p > 0 > a q` gives the row `(-a q) row_p + (a p) row_q`. -/
def M : Matrix (ι ⊕ (ι × ι)) ι K
  | Sum.inl i₀, i => if a i₀ = 0 ∧ i = i₀ then 1 else 0
  | Sum.inr (p, q), i =>
      if 0 < a p ∧ a q < 0 then (if i = p then -a q else 0) + (if i = q then a p else 0) else 0

omit [Fintype ι] in
theorem M_nonneg (k : ι ⊕ (ι × ι)) (i : ι) : 0 ≤ M a k i := by
  rcases k with i₀ | ⟨p, q⟩
  · simp only [M]; split_ifs <;> norm_num
  · simp only [M]
    by_cases h : 0 < a p ∧ a q < 0
    · simp only [h, and_self, ↓reduceIte]
      have := h.1; have := h.2
      split_ifs <;> linarith
    · simp only [h, ↓reduceIte, le_refl]

omit [IsStrictOrderedRing K] in
theorem M_mulVec_inl (r : ι → K) (i₀ : ι) :
    (M a *ᵥ r) (Sum.inl i₀) = if a i₀ = 0 then r i₀ else 0 := by
  simp only [mulVec, dotProduct, M]
  split_ifs with h
  · simp [h]
  · simp [h]

omit [IsStrictOrderedRing K] in
theorem M_mulVec_inr (r : ι → K) (p q : ι) :
    (M a *ᵥ r) (Sum.inr (p, q)) = if 0 < a p ∧ a q < 0 then -a q * r p + a p * r q else 0 := by
  simp only [mulVec, dotProduct, M]
  split_ifs with h
  · simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  · simp

omit [IsStrictOrderedRing K] in
/-- The eliminated column vanishes. -/
theorem M_mulVec_self : M a *ᵥ a = 0 := by
  funext k
  rcases k with i₀ | ⟨p, q⟩
  · rw [M_mulVec_inl]; split_ifs with h <;> simp [h]
  · rw [M_mulVec_inr]; split_ifs <;> simp; ring

/-- If the combined inequalities hold for the slacks `r`, the eliminated variable can be
chosen. -/
theorem exists_t (r : ι → K) (hr : ∀ k, 0 ≤ (M a *ᵥ r) k) : ∃ t, ∀ i, a i * t ≤ r i := by
  classical
  obtain ⟨t, hL, hU⟩ := exists_between_finset ((univ.filter fun q => a q < 0).image
    fun q => r q / a q) ((univ.filter fun p => 0 < a p).image fun p => r p / a p) (by
      simp only [mem_image, mem_filter, mem_univ, true_and]
      rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
      have h := hr (Sum.inr (p, q))
      rw [M_mulVec_inr] at h
      simp only [hp, hq, and_self, ↓reduceIte] at h
      obtain ⟨l, hl⟩ : ∃ l, r q = l * a q := ⟨r q / a q, (div_mul_cancel₀ _ hq.ne).symm⟩
      obtain ⟨u, hu⟩ : ∃ u, r p = u * a p := ⟨r p / a p, (div_mul_cancel₀ _ hp.ne').symm⟩
      rw [hl, hu, mul_div_cancel_right₀ _ hq.ne, mul_div_cancel_right₀ _ hp.ne']
      rw [hl, hu] at h
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (mul_pos hp (neg_pos.2 hq)) (sub_pos.2 hc)])
  refine ⟨t, fun i => ?_⟩
  rcases lt_trichotomy (a i) 0 with h | h | h
  · have := hL _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    rwa [div_le_iff_of_neg h, mul_comm] at this
  · have := hr (Sum.inl i)
    rw [M_mulVec_inl] at this
    simp only [h, ↓reduceIte] at this
    rw [h, zero_mul]; exact this
  · have := hU _ (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    rwa [le_div_iff₀ h, mul_comm] at this

end Step

/-- `A` with its last column removed. -/
def init {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) K) : Matrix ι (Fin n) K :=
  fun i j => A i (Fin.castSucc j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mulVec_snoc {ι : Type*} {n : ℕ} (A : Matrix ι (Fin (n + 1)) K) (x : Fin n → K) (t : K)
    (i : ι) : (A *ᵥ Fin.snoc x t) i = (init A *ᵥ x) i + A i (Fin.last n) * t := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, init]

/-- **Fourier–Motzkin.** An infeasible system has a certificate. -/
theorem certificate_of_not_feasible :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (A : Matrix ι (Fin n) K) (b : ι → K),
      ¬ Feasible A b → ∃ y, Certificate A b y := by
  intro n
  induction n with
  | zero =>
    intro ι _ A b h
    classical
    have : ∃ i, b i < 0 := by
      by_contra hc
      push Not at hc
      exact h ⟨0, fun i => by simp [mulVec, dotProduct, hc i]⟩
    obtain ⟨i, hi⟩ := this
    refine ⟨Pi.single i 1, fun j => ?_, funext fun j => j.elim0, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · rw [single_dotProduct, one_mul]; exact hi
  | succ n ih =>
    intro ι _ A b h
    classical
    set a : ι → K := fun i => A i (Fin.last n)
    set A' : Matrix (ι ⊕ (ι × ι)) (Fin n) K := M a * init A
    set b' := M a *ᵥ b
    have hinf : ¬ Feasible A' b' := by
      rintro ⟨x, hx⟩
      have hr : ∀ k, 0 ≤ (M a *ᵥ (b - init A *ᵥ x)) k := by
        intro k
        rw [mulVec_sub, Pi.sub_apply, sub_nonneg, mulVec_mulVec]
        exact hx k
      obtain ⟨t, ht⟩ := exists_t a _ hr
      refine h ⟨Fin.snoc x t, fun i => ?_⟩
      rw [mulVec_snoc]
      have := ht i
      simp only [Pi.sub_apply, a] at this
      linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := ih A' b' hinf
    refine ⟨y ᵥ* M a, fun i => ?_, ?_, ?_⟩
    · exact sum_nonneg fun k _ => mul_nonneg (hy0 k) (M_nonneg a k i)
    · rw [vecMul_vecMul]
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · change (y ᵥ* (M a * A)) (Fin.last n) = 0
        simp only [vecMul, dotProduct]
        refine sum_eq_zero fun k _ => ?_
        have hk := congrFun (M_mulVec_self a) k
        simp only [mulVec, dotProduct, Pi.zero_apply, a] at hk
        rw [Matrix.mul_apply, hk, mul_zero]
      · have := congrFun hyA j
        simpa [vecMul, dotProduct, A', Matrix.mul_apply, init] using this
    · rw [← dotProduct_mulVec]; exact hyb

/-- **The theorem of the alternative.** -/
theorem feasible_iff {n : ℕ} {ι : Type*} [Fintype ι] (A : Matrix ι (Fin n) K) (b : ι → K) :
    Feasible A b ↔ ∀ y, ¬ Certificate A b y :=
  ⟨fun h y hy => not_feasible_of_certificate hy h, fun h => by
    by_contra h'
    obtain ⟨y, hy⟩ := certificate_of_not_feasible n A b h'
    exact h y hy⟩

/-- **Farkas' lemma.** `A x = b` has a solution `x ≥ 0` iff `yᵀ b ≥ 0` whenever `yᵀ A ≥ 0`. -/
theorem farkas {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x = b) ↔ ∀ y, 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ b := by
  constructor
  · rintro ⟨x, hx0, rfl⟩ y hy
    rw [dotProduct_mulVec]
    exact sum_nonneg fun j _ => mul_nonneg (hy j) (hx0 j)
  · intro h
    -- the system `A x ≤ b, -A x ≤ -b, -x ≤ 0`
    let B : Matrix (Fin m ⊕ Fin m ⊕ Fin n) (Fin n) K
      | Sum.inl i => A i
      | Sum.inr (Sum.inl i) => -A i
      | Sum.inr (Sum.inr j) => -Pi.single j 1
    let c : Fin m ⊕ Fin m ⊕ Fin n → K
      | Sum.inl i => b i
      | Sum.inr (Sum.inl i) => -b i
      | Sum.inr (Sum.inr _) => 0
    have hf : Feasible B c := by
      rw [feasible_iff]
      rintro w ⟨hw0, hwB, hwc⟩
      let u : Fin m → K := fun i => w (Sum.inl i)
      let v : Fin m → K := fun i => w (Sum.inr (Sum.inl i))
      let z : Fin n → K := fun j => w (Sum.inr (Sum.inr j))
      have hB : ∀ j, ((u - v) ᵥ* A) j = z j := by
        intro j
        have := congrFun hwB j
        simp only [vecMul, dotProduct, Fintype.sum_sum_type, B, Pi.neg_apply, mul_neg,
          sum_neg_distrib, Pi.zero_apply] at this
        simp only [vecMul, dotProduct, Pi.sub_apply, sub_mul, sum_sub_distrib, u, v, z]
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
          ↓reduceIte] at this
        linarith
      have hc : (u - v) ⬝ᵥ b < 0 := by
        simp only [dotProduct, Fintype.sum_sum_type, c, mul_neg, sum_neg_distrib, mul_zero,
          sum_const_zero, add_zero] at hwc
        simp only [dotProduct, Pi.sub_apply, sub_mul, sum_sub_distrib, u, v]
        linarith
      have := h (u - v) (fun j => by rw [hB j]; exact hw0 _)
      exact absurd hc (not_lt.2 this)
    obtain ⟨x, hx⟩ := hf
    refine ⟨x, fun j => ?_, funext fun i => le_antisymm (hx (Sum.inl i)) ?_⟩
    · have := hx (Sum.inr (Sum.inr j))
      simpa [B, c, mulVec, dotProduct, Pi.single_apply] using this
    · have := hx (Sum.inr (Sum.inl i))
      simp only [B, c] at this
      have e : ((fun i => -A i : Matrix (Fin m) (Fin n) K) *ᵥ x) i = -(A *ᵥ x) i := by
        simp [mulVec, dotProduct]
      linarith [e ▸ this]

end FourierMotzkin
