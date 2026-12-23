/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine

/-!
# The Ledoux–Talagrand contraction lemma

Let `A` be a finite nonempty index set, `t : A → ℝⁿ` a finite family of vectors and
`φ₀, …, φ_{n-1} : ℝ → ℝ` contractions (`|φᵢ u - φᵢ v| ≤ |u - v|`). For independent uniform
signs `εᵢ = ±1` (encoded by `x : Fin n → Bool`):

**Theorem** (`Contraction.contraction`).
`𝔼 max_{a ∈ A} ∑ᵢ εᵢ φᵢ(tₐ i) ≤ 𝔼 max_{a ∈ A} ∑ᵢ εᵢ tₐ i`,
and more generally with an arbitrary offset `u a` added inside both maxima. So composing a
function class with a `1`-Lipschitz loss does not increase its Rademacher complexity.

**Proof.** One coordinate at a time (`Contraction.one_coord`): with `a₁, a₂` the maximizers,
`max_a (v a + φ(s a)) + max_a (v a - φ(s a)) = v a₁ + v a₂ + φ(s a₁) - φ(s a₂)
  ≤ v a₁ + v a₂ + |s a₁ - s a₂| ≤ max_a (v a + s a) + max_a (v a - s a)`,
by pairing `a₁, a₂` in the order given by the sign of `s a₁ - s a₂`. Induction on `n`,
absorbing the already-processed coordinates into the offset.

## References

* M. Ledoux, M. Talagrand, *Probability in Banach Spaces*, Springer (1991), Theorem 4.12.
* M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, Lemma 5.7.
-/

open Finset Khintchine

namespace Contraction

variable {ι : Type*} {A : Finset ι} (hA : A.Nonempty)

/-- **One coordinate.** -/
theorem one_coord (v s : ι → ℝ) {φ : ℝ → ℝ} (hφ : ∀ p q, |φ p - φ q| ≤ |p - q|) :
    ∑ b : Bool, A.sup' hA (fun a => v a + sgn b * φ (s a)) ≤
      ∑ b : Bool, A.sup' hA (fun a => v a + sgn b * s a) := by
  simp only [Fintype.sum_bool, sgn, ↓reduceIte, one_mul, Bool.false_eq_true, neg_one_mul]
  obtain ⟨a₁, ha₁, e₁⟩ := exists_mem_eq_sup' hA (fun a => v a + φ (s a))
  obtain ⟨a₂, ha₂, e₂⟩ := exists_mem_eq_sup' hA (fun a => v a + -φ (s a))
  rw [e₁, e₂]
  have hl := hφ (s a₁) (s a₂)
  rcases le_total (s a₂) (s a₁) with h | h
  · have h1 := le_sup' (fun a => v a + s a) ha₁
    have h2 := le_sup' (fun a => v a + -s a) ha₂
    rw [abs_of_nonneg (sub_nonneg.2 h)] at hl
    linarith [le_abs_self (φ (s a₁) - φ (s a₂))]
  · have h1 := le_sup' (fun a => v a + s a) ha₂
    have h2 := le_sup' (fun a => v a + -s a) ha₁
    rw [abs_of_nonpos (sub_nonpos.2 h)] at hl
    linarith [le_abs_self (φ (s a₁) - φ (s a₂))]

theorem sum_cons' {k : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (k + 1) → Bool) → M) :
    ∑ x, F x = ∑ b, ∑ y : Fin k → Bool, F (Fin.cons b y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun p => rfl).symm

/-- **The contraction lemma**, with an offset. -/
theorem contraction : ∀ (n : ℕ) (φ : Fin n → ℝ → ℝ), (∀ i p q, |φ i p - φ i q| ≤ |p - q|) →
    ∀ (u : ι → ℝ) (t : ι → Fin n → ℝ),
    ∑ x : Fin n → Bool, A.sup' hA (fun a => u a + ∑ i, sgn (x i) * φ i (t a i)) ≤
      ∑ x : Fin n → Bool, A.sup' hA (fun a => u a + ∑ i, sgn (x i) * t a i)
  | 0, _, _, _, _ => le_rfl
  | n + 1, φ, hφ, u, t => by
    rw [sum_cons', sum_cons']
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have step1 : ∀ b : Bool, ∑ y : Fin n → Bool, A.sup' hA (fun a => u a +
        (sgn b * φ 0 (t a 0) + ∑ i : Fin n, sgn (y i) * φ i.succ (t a i.succ))) ≤
        ∑ y : Fin n → Bool, A.sup' hA (fun a => (u a + ∑ i : Fin n, sgn (y i) * t a i.succ) +
          sgn b * φ 0 (t a 0)) := by
      intro b
      have ih := contraction n (fun i => φ i.succ) (fun i => hφ i.succ)
        (fun a => u a + sgn b * φ 0 (t a 0)) (fun a i => t a i.succ)
      convert ih using 3 with y _ a <;> ring
    calc _ ≤ ∑ b : Bool, ∑ y : Fin n → Bool, A.sup' hA (fun a =>
          (u a + ∑ i : Fin n, sgn (y i) * t a i.succ) + sgn b * φ 0 (t a 0)) :=
          sum_le_sum fun b _ => step1 b
      _ = ∑ y : Fin n → Bool, ∑ b : Bool, A.sup' hA (fun a =>
          (u a + ∑ i : Fin n, sgn (y i) * t a i.succ) + sgn b * φ 0 (t a 0)) := sum_comm
      _ ≤ ∑ y : Fin n → Bool, ∑ b : Bool, A.sup' hA (fun a =>
          (u a + ∑ i : Fin n, sgn (y i) * t a i.succ) + sgn b * t a 0) :=
          sum_le_sum fun y _ => one_coord hA _ (fun a => t a 0) (hφ 0)
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
          congr 1
          funext a
          ring

/-- **The contraction lemma** for Rademacher averages. -/
theorem rademacher_contraction {n : ℕ} (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ i p q, |φ i p - φ i q| ≤ |p - q|) (t : ι → Fin n → ℝ) :
    ∑ x : Fin n → Bool, A.sup' hA (fun a => ∑ i, sgn (x i) * φ i (t a i)) ≤
      ∑ x : Fin n → Bool, A.sup' hA (fun a => ∑ i, sgn (x i) * t a i) := by
  have := contraction hA n φ hφ (fun _ => 0) t
  simpa only [zero_add] using this

/-- A single `L`-Lipschitz loss: the complexity scales by at most `L`. -/
theorem lipschitz_contraction {n : ℕ} {L : ℝ} (hL : 0 < L) (φ : ℝ → ℝ)
    (hφ : ∀ p q, |φ p - φ q| ≤ L * |p - q|) (t : ι → Fin n → ℝ) :
    ∑ x : Fin n → Bool, A.sup' hA (fun a => ∑ i, sgn (x i) * φ (t a i)) ≤
      L * ∑ x : Fin n → Bool, A.sup' hA (fun a => ∑ i, sgn (x i) * t a i) := by
  have h := rademacher_contraction hA (fun _ p => φ p / L)
    (fun _ p q => by
      rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm]
      exact hφ p q) t
  have e : ∀ x : Fin n → Bool, A.sup' hA (fun a => ∑ i, sgn (x i) * φ (t a i)) =
      L * A.sup' hA (fun a => ∑ i, sgn (x i) * (φ (t a i) / L)) := by
    intro x
    rw [apply_sup'_eq_sup'_comp hA (fun y => L * y) (fun y z => mul_max_of_nonneg y z hL.le)]
    congr 1
    funext a
    simp only [Function.comp, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  simp only [e, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h hL.le

end Contraction
