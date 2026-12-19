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

theorem poly_le_polySup (i : ι) (q : ℝ) : poly (M i) t A q ≤ polySup M t A q :=
  le_sup' (fun i => poly (M i) t A q) (mem_univ i)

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

-- SKEL unit=g14.tg_multitype size=S route=sup' of ratio_lt_one over the types
/-- Below the thresholds of eq. (14.61) of all the types the ratio is less than `1`. -/
theorem ratioSup_lt_one (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 < p)
    (hp : ∀ i, p < fixedThreshold (M i) t A) : ratioSup M t A p < 1 := by
  sorry

-- SKEL unit=g14.tg_multitype size=M route=as iterate_twoStep_false_le, poly_mul_pow_le per type
/-- **The ordinary rate along the tower**: after `l` levels at most
`p θ ^ (∑_{j < l} (t + 1) ^ j)`, `θ` the ratio at `p`. -/
theorem iterate_multiStep_false_le (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 < p)
    (hp : ∀ i, p < fixedThreshold (M i) t A) {x : Bool → ℝ} (hx : 0 ≤ x) (hxp : x false ≤ p)
    (l : ℕ) :
    (multiStep M t A N)^[l] x false ≤ p * ratioSup M t A p ^ ∑ j ∈ range l, (t + 1) ^ j := by
  sorry

-- SKEL unit=g14.tg_multitype size=M route=as iterate_twoStep_true_le, geometric sum of the levels
/-- **The injection rate along the tower** stays below `injLimitSup`. -/
theorem iterate_multiStep_true_le (hM : ∀ i r, 0 ≤ M i r) (ht : 1 ≤ t) (hN : 0 ≤ N) {p : ℝ}
    (hp0 : 0 < p) (hp : ∀ i, p < fixedThreshold (M i) t A) {x : Bool → ℝ} (hx : 0 ≤ x)
    (hxf : x false ≤ p) (hxt : x true ≤ p) (l : ℕ) :
    (multiStep M t A N)^[l] x true ≤ injLimitSup M t A N p := by
  sorry

-- SKEL unit=g14.tg_multitype size=S route=exists_advNoise_zero_of_profileReduces, the two bounds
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
  sorry

end MalignantEnumerator
