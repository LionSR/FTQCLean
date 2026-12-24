/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Bogolyubov's lemma in `𝔽₂ⁿ`

For a nonempty set `A ⊆ 𝔽₂ⁿ` of density `α = |A|/2ⁿ`, the four-fold sumset `A + A + A + A`
(equal to `2A − 2A` in characteristic two) contains a subgroup of codimension at most `α⁻²`.

The proof is the standard Fourier-analytic one, with characters `χ_v(x) = (-1)^{v·x}`:

* `parseval`: `∑_v S_A(v)² = 2ⁿ|A|`, where `S_A(v) = ∑_{a∈A} χ_v(a)`;
* `fourier_N`: `2ⁿ N(x) = ∑_v χ_v(x) S_A(v)⁴`, where `N(x)` counts representations
  `x = a + b + c + d`;
* the large spectrum `Spec = {v | S_A(v)² ≥ |A|³/2ⁿ}` has size `≤ 4ⁿ/|A|²` by Parseval;
* on its annihilator `V`, the spectrum contributes `≥ |A|⁴` and the rest `≥ -(|A|⁴ - |A|⁵/2ⁿ)`,
  so `N(x) > 0`;
* `V` has index at most `2^|Spec|` (fibres of `x ↦ (v·x)_{v ∈ Spec}`).

## Main result

* `Bogolyubov.mem_of_forall_spec`: the annihilator of the large spectrum lies in `4A`.
* `Bogolyubov.two_pow_le_card_annihilator`: the annihilator of `Λ` has index at most `2^|Λ|`.
* `Bogolyubov.bogolyubov`.
-/

open Finset

open scoped Pointwise

namespace Bogolyubov

variable {n : ℕ}

/-- The character `χ_v(x) = (-1)^{v · x}` of `𝔽₂ⁿ`. -/
def χ (v x : Fin n → ZMod 2) : ℝ := (-1) ^ (dotProduct v x).val

lemma neg_eq (x : Fin n → ZMod 2) : -x = x := funext fun i => ZMod.neg_eq_self_mod_two (x i)

lemma add_eq_zero_iff {x y : Fin n → ZMod 2} : x + y = 0 ↔ y = x := by
  constructor
  · intro h; have := eq_neg_of_add_eq_zero_right h; rwa [neg_eq] at this
  · intro h; rw [h]; nth_rewrite 1 [← neg_eq x]; exact neg_add_cancel x

lemma χ_add_right (v x y : Fin n → ZMod 2) : χ v (x + y) = χ v x * χ v y := by
  simp only [χ]
  rw [dotProduct_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma χ_comm (v x : Fin n → ZMod 2) : χ v x = χ x v := by rw [χ, χ, dotProduct_comm]

lemma χ_add_left (v w x : Fin n → ZMod 2) : χ (v + w) x = χ v x * χ w x := by
  rw [χ_comm, χ_add_right, χ_comm x, χ_comm x]

lemma χ_zero_right (v : Fin n → ZMod 2) : χ v 0 = 1 := by simp [χ]

lemma χ_zero_left (x : Fin n → ZMod 2) : χ 0 x = 1 := by simp [χ]

lemma χ_sq (v x : Fin n → ZMod 2) : χ v x ^ 2 = 1 := by
  rw [sq, ← χ_add_right, ← two_nsmul]
  have : (2 : ℕ) • x = 0 := by
    rw [two_nsmul, add_eq_zero_iff]
  rw [this, χ_zero_right]

lemma card_univ : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

/-- Orthogonality: `∑_v χ_v(x) = 2ⁿ [x = 0]`. -/
lemma sum_χ (x : Fin n → ZMod 2) : ∑ v, χ v x = if x = 0 then 2 ^ n else 0 := by
  split_ifs with hx
  · subst hx
    simp only [χ_zero_right, sum_const, nsmul_eq_mul, mul_one]
    rw [← card_univ]; rfl
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    have hxi : x i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    set e : Fin n → ZMod 2 := Pi.single i 1
    have he : χ e x = -1 := by
      simp only [χ, e, single_dotProduct, one_mul, hxi]
      rw [ZMod.val_one]; norm_num
    have h := Fintype.sum_equiv (Equiv.addRight e) (fun v => χ (v + e) x) (fun v => χ v x)
      (fun v => rfl)
    simp only [χ_add_left, he, mul_neg, mul_one, sum_neg_distrib] at h
    linarith

/-- The (unnormalized) Fourier coefficient `S_A(v) = ∑_{a ∈ A} χ_v(a)`. -/
def S (A : Finset (Fin n → ZMod 2)) (v : Fin n → ZMod 2) : ℝ := ∑ a ∈ A, χ v a

lemma S_zero (A : Finset (Fin n → ZMod 2)) : S A 0 = #A := by simp [S, χ_zero_left]

/-- **Parseval**: `∑_v S_A(v)² = 2ⁿ |A|`. -/
lemma parseval (A : Finset (Fin n → ZMod 2)) : ∑ v, S A v ^ 2 = 2 ^ n * #A := by
  calc ∑ v, S A v ^ 2 = ∑ v, ∑ a ∈ A, ∑ b ∈ A, χ v (a + b) := by
        simp only [S, sq, sum_mul_sum, χ_add_right]
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ v, χ v (a + b) := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A, if b = a then (2 : ℝ) ^ n else 0 := by
        simp_rw [sum_χ, add_eq_zero_iff]
    _ = ∑ a ∈ A, (2 : ℝ) ^ n := sum_congr rfl fun a ha => by rw [sum_ite_eq']; simp [ha]
    _ = 2 ^ n * #A := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The number of representations `x = a + b + c + d` with `a, b, c, d ∈ A`. -/
def N (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, if a + b + c + d = x then 1 else 0

/-- Fourier inversion: `2ⁿ N(x) = ∑_v χ_v(x) S_A(v)⁴`. -/
lemma fourier_N (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    2 ^ n * N A x = ∑ v, χ v x * S A v ^ 4 := by
  have h : ∀ v, χ v x * S A v ^ 4 =
      ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, χ v (a + b + c + d + x) := by
    intro v
    simp only [χ_add_right, S]
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl fun v _ => h v]
  have swap : ∑ v, ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, χ v (a + b + c + d + x) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, ∑ v, χ v (a + b + c + d + x) := by
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
  rw [swap]
  simp only [N, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  rw [sum_χ]
  by_cases h1 : a + b + c + d = x
  · rw [ite_eq_left h1, ite_eq_left (add_eq_zero_iff.mpr h1.symm), mul_one]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (add_eq_zero_iff.mp h).symm, mul_zero]

/-- An `x` annihilated by the large spectrum `{v : S_A(v)² ≥ |A|³/2ⁿ}` lies in `A + A + A + A`. -/
lemma mem_of_forall_spec (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) (x : Fin n → ZMod 2)
    (hx : ∀ v, (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2 → dotProduct v x = 0) :
    x ∈ A + A + A + A := by
  classical
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hAle : (#A : ℝ) ≤ 2 ^ n := by
    rw [← card_univ]; exact_mod_cast card_le_univ A
  set Spec : Finset (Fin n → ZMod 2) := {v | (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2} with hSpec
  have h0 : (0 : Fin n → ZMod 2) ∈ Spec := by
    rw [hSpec, mem_filter]; refine ⟨mem_univ _, ?_⟩
    rw [S_zero, div_le_iff₀ h2n]
    have : (#A : ℝ) ^ 3 = (#A : ℝ) ^ 2 * #A := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hAle (by positivity)
  have hχ : ∀ v ∈ Spec, χ v x = 1 := by
    intro v hv; simp [χ, hx v (mem_filter.mp hv).2]
  have hF := fourier_N A x
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin n → ZMod 2))
    (fun v => (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2) (fun v => χ v x * S A v ^ 4)
  have hin : (#A : ℝ) ^ 4 ≤ ∑ v ∈ Spec, χ v x * S A v ^ 4 := by
    rw [sum_congr rfl fun v hv => by rw [hχ v hv, one_mul]]
    have := single_le_sum (f := fun v => S A v ^ 4) (fun v _ => by positivity) h0
    simp only [S_zero] at this
    exact this
  have hSnot : ∑ v ∈ univ with ¬ (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2, S A v ^ 2 ≤
      2 ^ n * #A - #A ^ 2 := by
    have hs2 := sum_filter_add_sum_filter_not (univ : Finset (Fin n → ZMod 2))
      (fun v => (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2) (fun v => S A v ^ 2)
    have := single_le_sum (f := fun v => S A v ^ 2) (fun v _ => sq_nonneg _) h0
    simp only [S_zero] at this
    rw [parseval] at hs2
    linarith
  have hout : -((#A : ℝ) ^ 3 / 2 ^ n * (2 ^ n * #A - #A ^ 2)) ≤
      ∑ v ∈ univ with ¬ (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2, χ v x * S A v ^ 4 := by
    rw [← neg_le_neg_iff, neg_neg, ← sum_neg_distrib]
    calc ∑ v ∈ univ with ¬ (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2, -(χ v x * S A v ^ 4)
        ≤ ∑ v ∈ univ with ¬ (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2,
            (#A : ℝ) ^ 3 / 2 ^ n * S A v ^ 2 := by
          refine sum_le_sum fun v hv => ?_
          have hlt := not_le.mp (mem_filter.mp hv).2
          have hχ1 : -1 ≤ χ v x := by nlinarith [χ_sq v x]
          have hS4 : S A v ^ 4 = S A v ^ 2 * S A v ^ 2 := by ring
          have h1 : S A v ^ 2 * S A v ^ 2 ≤ (#A : ℝ) ^ 3 / 2 ^ n * S A v ^ 2 :=
            mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
          have h2 : 0 ≤ S A v ^ 4 := by positivity
          nlinarith
      _ = (#A : ℝ) ^ 3 / 2 ^ n * ∑ v ∈ univ with ¬ (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2,
            S A v ^ 2 := by rw [mul_sum]
      _ ≤ (#A : ℝ) ^ 3 / 2 ^ n * (2 ^ n * #A - #A ^ 2) :=
          mul_le_mul_of_nonneg_left hSnot (by positivity)
  have hNpos : 0 < N A x := by
    have e : (#A : ℝ) ^ 3 / 2 ^ n * (2 ^ n * #A - #A ^ 2) = #A ^ 4 - #A ^ 5 / 2 ^ n := by
      field_simp
    have h5 : 0 < (#A : ℝ) ^ 5 / 2 ^ n := by positivity
    have : 0 < 2 ^ n * N A x := by
      rw [hF, ← hsplit]; linarith
    exact pos_of_mul_pos_right this h2n.le
  by_contra hx'
  have : N A x = 0 := by
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => sum_eq_zero fun c hc =>
      sum_eq_zero fun d hd => ?_
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hx'
    rw [← h]
    exact add_mem_add (add_mem_add (add_mem_add ha hb) hc) hd
  linarith

/-- The annihilator `{x : v · x = 0 for all v ∈ Λ}` of a finite set of characters. -/
def annihilator (Λ : Finset (Fin n → ZMod 2)) : AddSubgroup (Fin n → ZMod 2) where
  carrier := {x | ∀ v ∈ Λ, dotProduct v x = 0}
  add_mem' := fun {x y} hx hy v hv => by rw [dotProduct_add, hx v hv, hy v hv, add_zero]
  zero_mem' := fun v _ => dotProduct_zero v
  neg_mem' := fun {x} hx v hv => by rw [dotProduct_neg, hx v hv, neg_zero]

lemma mem_annihilator {Λ : Finset (Fin n → ZMod 2)} {x : Fin n → ZMod 2} :
    x ∈ annihilator Λ ↔ ∀ v ∈ Λ, dotProduct v x = 0 := Iff.rfl

/-- The annihilator of `Λ` has index at most `2^|Λ|`, via the fibres of `x ↦ (v · x)_{v ∈ Λ}`. -/
lemma two_pow_le_card_annihilator (Λ : Finset (Fin n → ZMod 2)) :
    2 ^ n ≤ 2 ^ #Λ * Nat.card (annihilator Λ) := by
  classical
  set ψ : (Fin n → ZMod 2) → (Λ → ZMod 2) := fun x v => dotProduct v.val x
  have hfib : ∀ w : Λ → ZMod 2, #{x | ψ x = w} ≤ Nat.card (annihilator Λ) := by
    intro w
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    rcases (filter (fun x => ψ x = w) univ).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · rw [h]; simp
    · have hx₀' : ψ x₀ = w := (mem_filter.mp hx₀).2
      refine Fintype.card_le_of_injective (fun x => ⟨x.val - x₀, ?_⟩) ?_
      · rw [mem_annihilator]
        intro v hv
        have h1 : ψ x.val = w := (mem_filter.mp x.property).2
        have e1 := congrFun h1 ⟨v, hv⟩
        have e2 := congrFun hx₀' ⟨v, hv⟩
        simp only [ψ] at e1 e2
        rw [sub_eq_add_neg, dotProduct_add, dotProduct_neg, e1, e2, add_neg_cancel]
      · intro x y h
        simp only [Subtype.mk.injEq, sub_left_inj] at h
        exact Subtype.ext h
  have htot : Fintype.card (Fin n → ZMod 2) = ∑ w : Λ → ZMod 2, #{x | ψ x = w} := by
    rw [← Finset.card_univ (α := Fin n → ZMod 2)]
    exact card_eq_sum_card_fiberwise (fun x _ => mem_univ _)
  have hle : Fintype.card (Fin n → ZMod 2) ≤ 2 ^ #Λ * Nat.card (annihilator Λ) := by
    rw [htot]
    calc ∑ w : Λ → ZMod 2, #{x | ψ x = w} ≤ ∑ w : Λ → ZMod 2, Nat.card (annihilator Λ) :=
          sum_le_sum fun w _ => hfib w
      _ = 2 ^ #Λ * Nat.card (annihilator Λ) := by
          rw [sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
            smul_eq_mul]
  have e : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  rwa [e] at hle

/-- **Bogolyubov's lemma in `𝔽₂ⁿ`.** For nonempty `A ⊆ 𝔽₂ⁿ`, `A + A + A + A` (which is
`2A - 2A` in characteristic two) contains a subgroup `V` of codimension `k ≤ 4ⁿ/|A|² = α⁻²`,
where `α = |A|/2ⁿ` is the density of `A`. -/
theorem bogolyubov (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ V : AddSubgroup (Fin n → ZMod 2), (∀ x ∈ V, x ∈ A + A + A + A) ∧
      ∃ k : ℕ, (k : ℝ) * #A ^ 2 ≤ 4 ^ n ∧ 2 ^ n ≤ 2 ^ k * Nat.card V := by
  classical
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hAle : (#A : ℝ) ≤ 2 ^ n := by
    rw [← card_univ]; exact_mod_cast card_le_univ A
  set Spec : Finset (Fin n → ZMod 2) := {v | (#A : ℝ) ^ 3 / 2 ^ n ≤ S A v ^ 2} with hSpec
  -- the large spectrum is small
  have hk : (#Spec : ℝ) * #A ^ 2 ≤ 4 ^ n := by
    have h1 : (#Spec : ℝ) * ((#A : ℝ) ^ 3 / 2 ^ n) ≤ 2 ^ n * #A := by
      calc (#Spec : ℝ) * ((#A : ℝ) ^ 3 / 2 ^ n) = ∑ v ∈ Spec, (#A : ℝ) ^ 3 / 2 ^ n := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Spec, S A v ^ 2 := sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ ≤ ∑ v, S A v ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun _ _ _ => sq_nonneg _)
        _ = 2 ^ n * #A := parseval A
    have e : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [e]
    have h2 : (#Spec : ℝ) * #A ^ 2 * (#A / 2 ^ n) ≤ 2 ^ n * 2 ^ n * (#A / 2 ^ n) := by
      have : (#Spec : ℝ) * #A ^ 2 * (#A / 2 ^ n) = (#Spec : ℝ) * ((#A : ℝ) ^ 3 / 2 ^ n) := by
        ring
      rw [this]
      have : (2 : ℝ) ^ n * 2 ^ n * (#A / 2 ^ n) = 2 ^ n * #A := by field_simp
      rw [this]; exact h1
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨annihilator Spec, fun x hx => mem_of_forall_spec A hA x fun v hv =>
    mem_annihilator.mp hx v (mem_filter.mpr ⟨mem_univ _, hv⟩), #Spec, hk,
    two_pow_le_card_annihilator Spec⟩

end Bogolyubov
