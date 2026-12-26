/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.TwoTypeFixedPoint

/-!
# The threshold of eq. (14.61) with several types of exRec and injections

Gottesman, Theorem 14.7 for the universal gate set: the ordinary locations of a level have
finitely many types of exRec, with counts `M i r` of minimal malignant sets, and the
magic-state injections keep their rate, plus `N` times the ordinary rate and the polynomial of
eq. (14.61). This is `MalignantEnumerator.twoStep` with the polynomial replaced by the largest of
the polynomials of the types: the type with the smallest solution governs.

* `polySup`, `multiStep`, `ratioSup`, `injLimitSup`: the coupled recurrence.
* `iterate_multiStep_false_le`, `iterate_multiStep_true_le`: the rates along the tower.
* `exists_advNoise_zero_multiStep` (**Theorem 14.7 with injections, several types**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.7 (eq. (14.61)), Sections 13.5 and 14.7.6.
-/

open Finset

namespace MalignantEnumerator

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The largest of the polynomials of eq. (14.61) of the types of exRec. -/
noncomputable def polySup (M : ι → ℕ → ℝ) (t A : ℕ) (q : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => poly (M i) t A q

/-- **The rates after one level, several types of exRec**: as `twoStep`, with the largest
polynomial of the types. -/
noncomputable def multiStep (M : ι → ℕ → ℝ) (t A : ℕ) (N : ℝ) (r : Bool → ℝ) : Bool → ℝ
  | false => polySup M t A (r false)
  | true => r true + N * r false + polySup M t A (r false)

/-- The contraction ratio of the largest polynomial at `p`. -/
noncomputable def ratioSup (M : ι → ℕ → ℝ) (t A : ℕ) (p : ℝ) : ℝ :=
  polySup M t A p / p

/-- The bound on the injection rate along the tower. -/
noncomputable def injLimitSup (M : ι → ℕ → ℝ) (t A : ℕ) (N p : ℝ) : ℝ :=
  p * (1 + (N + 1) / (1 - ratioSup M t A p))

variable {M : ι → ℕ → ℝ} {t A : ℕ} {N : ℝ}

/-- The polynomial of each type is at most the largest polynomial. -/
theorem poly_le_polySup (i : ι) (q : ℝ) : poly (M i) t A q ≤ polySup M t A q :=
  le_sup' (fun i => poly (M i) t A q) (mem_univ i)

/-- The largest polynomial of nonnegative counts at a nonnegative rate is nonnegative. -/
theorem polySup_nonneg (hM : ∀ i r, 0 ≤ M i r) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ polySup M t A q :=
  (poly_nonneg (hM (Classical.arbitrary ι)) hq).trans (poly_le_polySup _ q)

/-- The coupled recurrence preserves nonnegative rates. -/
theorem mapsTo_multiStep (hM : ∀ i r, 0 ≤ M i r) (hN : 0 ≤ N) :
    Set.MapsTo (multiStep M t A N) {x | 0 ≤ x} {x | 0 ≤ x} := by
  intro x hx b
  have h0 : 0 ≤ x false := hx false
  have h1 : 0 ≤ x true := hx true
  have hP := polySup_nonneg (t := t) (A := A) hM h0
  cases b
  · exact hP
  · exact add_nonneg (add_nonneg h1 (mul_nonneg hN h0)) hP

/-- **The quotient `polySup q / q ^ (t + 1)` is nondecreasing**, in a form without division:
the largest polynomial is attained by one type, whose quotient is nondecreasing. -/
theorem polySup_mul_pow_le (hM : ∀ i r, 0 ≤ M i r) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    polySup M t A q * p ^ (t + 1) ≤ polySup M t A p * q ^ (t + 1) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => poly (M i) t A q
  rw [polySup, hi]
  exact (poly_mul_pow_le (hM i) hq hqp).trans
    (mul_le_mul_of_nonneg_right (poly_le_polySup i p) (pow_nonneg hq _))

/-- The contraction ratio of nonnegative counts at a nonnegative rate is nonnegative. -/
theorem ratioSup_nonneg (hM : ∀ i r, 0 ≤ M i r) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ ratioSup M t A p :=
  div_nonneg (polySup_nonneg hM hp) hp

/-- Below the thresholds of eq. (14.61) of all the types the ratio is less than `1`. -/
theorem ratioSup_lt_one (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 < p)
    (hp : ∀ i, p < fixedThreshold (M i) t A) : ratioSup M t A p < 1 :=
  (div_lt_one hp0).mpr <|
    (sup'_lt_iff _).mpr fun i _ => poly_lt_of_lt_fixedThreshold (hM i) ht hp0 (hp i)

/-- The ordinary rate after `l` levels is the `l`-th iterate of the largest polynomial at the
initial ordinary rate: it does not depend on the injection rate. -/
theorem iterate_multiStep_false (x : Bool → ℝ) (l : ℕ) :
    (multiStep M t A N)^[l] x false = (polySup M t A)^[l] (x false) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- One more level adds to the injection rate `N` times the ordinary rate of the level below and
the ordinary rate of the new level. -/
theorem iterate_multiStep_succ_true (x : Bool → ℝ) (l : ℕ) :
    (multiStep M t A N)^[l + 1] x true = (multiStep M t A N)^[l] x true +
      N * (multiStep M t A N)^[l] x false + (multiStep M t A N)^[l + 1] x false := by
  rw [Function.iterate_succ_apply']
  rfl

/-- **The ordinary rate along the tower**: after `l` levels at most
`p θ ^ (∑_{j < l} (t + 1) ^ j)`, `θ` the ratio at `p`. -/
theorem iterate_multiStep_false_le (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 < p)
    (hp : ∀ i, p < fixedThreshold (M i) t A) {x : Bool → ℝ} (hx : 0 ≤ x) (hxp : x false ≤ p)
    (l : ℕ) :
    (multiStep M t A N)^[l] x false ≤ p * ratioSup M t A p ^ ∑ j ∈ range l, (t + 1) ^ j := by
  have hmaps : Set.MapsTo (polySup M t A) {x | 0 ≤ x} {x | 0 ≤ x} :=
    fun _ h => polySup_nonneg hM h
  rw [iterate_multiStep_false]
  set θ := ratioSup M t A p
  have hθ0 : 0 ≤ θ := ratioSup_nonneg hM hp0.le
  have hθ1 : θ < 1 := ratioSup_lt_one hM ht hp0 hp
  have hpoly : polySup M t A p = θ * p := (div_mul_cancel₀ _ hp0.ne').symm
  induction l with
  | zero => simpa using hxp
  | succ l ih =>
    set S := ∑ j ∈ range l, (t + 1) ^ j
    set q := (polySup M t A)^[l] (x false)
    have hq0 : 0 ≤ q := hmaps.iterate l (hx false)
    have hqp : q ≤ p := ih.trans (mul_le_of_le_one_right hp0.le (pow_le_one₀ hθ0 hθ1.le))
    have hS : ∑ j ∈ range (l + 1), (t + 1) ^ j = S * (t + 1) + 1 := by
      rw [sum_range_succ', sum_mul]
      simp [pow_succ]
    rw [Function.iterate_succ_apply', hS, pow_succ, pow_mul]
    refine le_of_mul_le_mul_right ?_ (pow_pos hp0 (t + 1))
    calc polySup M t A q * p ^ (t + 1) ≤ polySup M t A p * q ^ (t + 1) :=
          polySup_mul_pow_le hM hq0 hqp
      _ ≤ polySup M t A p * (p * θ ^ S) ^ (t + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 ih _) (polySup_nonneg hM hp0.le)
      _ = p * ((θ ^ S) ^ (t + 1) * θ) * p ^ (t + 1) := by rw [hpoly]; ring

/-- **The injection rate along the tower** stays below `injLimitSup`. -/
theorem iterate_multiStep_true_le (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) (hN : 0 ≤ N) {p : ℝ}
    (hp0 : 0 < p) (hp : ∀ i, p < fixedThreshold (M i) t A) {x : Bool → ℝ} (hx : 0 ≤ x)
    (hxf : x false ≤ p) (hxt : x true ≤ p) (l : ℕ) :
    (multiStep M t A N)^[l] x true ≤ injLimitSup M t A N p := by
  set θ := ratioSup M t A p
  have hθ0 : 0 ≤ θ := ratioSup_nonneg hM hp0.le
  have hθ1 : θ < 1 := ratioSup_lt_one hM ht hp0 hp
  have hle : ∀ i : ℕ, i ≤ ∑ j ∈ range i, (t + 1) ^ j := fun i =>
    calc i = ∑ _j ∈ range i, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Nat.one_le_pow _ _ (Nat.succ_pos t)
  have hq : ∀ i, (multiStep M t A N)^[i] x false ≤ p * θ ^ i := fun i =>
    (iterate_multiStep_false_le hM ht hp0 hp hx hxf i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le (hle i)) hp0.le)
  have key : ∀ l, (multiStep M t A N)^[l] x true ≤ p + (N + 1) * p * ∑ i ∈ range l, θ ^ i := by
    intro l
    induction l with
    | zero => simpa using hxt
    | succ l ih =>
      rw [iterate_multiStep_succ_true, sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_left (hq l) hN
      have h2 := (hq (l + 1)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le (Nat.le_succ l)) hp0.le)
      linarith
  have hgeom : ∑ i ∈ range l, θ ^ i ≤ 1 / (1 - θ) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := l) hθ0 hθ1
    rwa [← range_eq_Ico, pow_zero] at h
  calc (multiStep M t A N)^[l] x true ≤ p + (N + 1) * p * ∑ i ∈ range l, θ ^ i := key l
    _ ≤ p + (N + 1) * p * (1 / (1 - θ)) := by gcongr
    _ = injLimitSup M t A N p := by unfold injLimitSup; ring

/-- **Theorem 14.7 for a tower with injections and several types of exRec** (Gottesman,
Theorem 14.7 with Section 13.5). If every level of a tower maps the rates `r` of the two kinds
of location to `multiStep M t A N r`, noise of rate at most `p` below the thresholds of
eq. (14.61) of all the types on the level `l` is noise on the level `0` with the rate
`p θ ^ (∑_{j < l} (t + 1) ^ j)` at the ordinary locations and `injLimitSup M t A N p` at the
injections. -/
theorem exists_advNoise_zero_multiStep {Out : Type*} [Fintype Out] {Loc : ℕ → Type*}
    [∀ k, DecidableEq (Loc k)] {I : Type*} [Fintype I] {Nc : ∀ k, NoisyCircuit (Loc k) Out}
    {kind : ∀ k, Loc k → Bool} (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) (hN : 0 ≤ N)
    (hred : ∀ k r, 0 ≤ r →
      ProfileReduces I (Nc (k + 1)) (Nc k) (kind (k + 1)) (kind k) r (multiStep M t A N r))
    {p : ℝ} (hp0 : 0 < p) (hp : ∀ i, p < fixedThreshold (M i) t A) (l : ℕ)
    (ν : AdvNoise (Nc l) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (Nc 0) I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤
      if kind 0 L = true then injLimitSup M t A N p
      else p * ratioSup M t A p ^ ∑ j ∈ range l, (t + 1) ^ j := by
  have hx0 : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0.le
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces (mapsTo_multiStep hM hN)
    hred l (fun _ => p) hx0 ν hν
  refine ⟨ν₀, hout, fun L => (hrate L).trans ?_⟩
  rcases Bool.eq_false_or_eq_true (kind 0 L) with h | h
  · rw [h, ite_eq_left rfl]
    exact iterate_multiStep_true_le hM ht hN hp0 hp hx0 le_rfl le_rfl l
  · rw [h, ite_eq_right Bool.false_ne_true]
    exact iterate_multiStep_false_le hM ht hp0 hp hx0 le_rfl l

end MalignantEnumerator
