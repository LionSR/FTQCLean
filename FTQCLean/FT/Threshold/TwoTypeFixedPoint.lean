/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.EnumeratorFixedPoint
import FTQCLean.FT.Threshold.ThresholdSurface

/-!
# The threshold of eq. (14.61) for a tower with injections: a two-type fixed point

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.7 (p. 273) with
eq. (14.61), Section 13.5 (magic states injected by a gadget that is not fault tolerant, then
distilled) and Section 14.7.6 (coupled recurrences of the rates of several kinds of location).

Theorem 14.7 takes as threshold the supremum of the `p < 1` with `p > ∑_{r ≥ t + 1} M_r p ^ r`
for every type of exRec. In a tower whose gadgets include the injection of a raw magic state,
the exRec of an injection has malignant sets of one location (a fault of the encoder of the raw
state), so (14.61) has no solution for it: its rate does not tend to `0` along the tower. The
rates of the two kinds of location (`false`: ordinary, `true`: injection) follow the coupled
recurrence `twoStep`

* `q ↦ ∑_{r ≥ t + 1} M_r q ^ r` for an ordinary location, the polynomial of (14.61);
* `(x, q) ↦ x + N q + ∑_{r ≥ t + 1} M_r q ^ r` for an injection: the injection of the level
  below, at most `N` ordinary fragile locations of its encoder, and its malignant sets of at least
  `t + 1` ordinary locations.

Below the threshold of (14.61) for the counts `M` the ordinary rate decreases doubly
exponentially, `q_l ≤ p θ ^ (∑_{j < l} (t + 1) ^ j)` with `θ = poly p / p < 1`
(`iterate_twoStep_false_le`), and the injection rate stays below `p (1 + (N + 1) / (1 - θ))`
(`injLimit`, `iterate_twoStep_true_le`). The injected states are then distilled; distillation
converges when this limit lies below the threshold of (14.61) for the malignant sets of the
distillation circuit (counts `Md`). The **two-type threshold** `twoThreshold` is the supremum
of the rates satisfying both conditions; the set of these rates is an interval
(`lt_twoThreshold_iff`).

## Main definitions

* `MalignantEnumerator.twoStep`: the coupled recurrence of the two rates.
* `MalignantEnumerator.ratio`, `MalignantEnumerator.injLimit`: `θ = poly p / p` and the bound on
  the injection rate along the tower.
* `MalignantEnumerator.twoSolSet`, `MalignantEnumerator.twoThreshold`: the two-type threshold.

## Main statements

* `MalignantEnumerator.iterate_twoStep_false_le`, `MalignantEnumerator.iterate_twoStep_true_le`:
  the two rates after `l` levels.
* `MalignantEnumerator.exists_advNoise_zero_twoStep` (**Theorem 14.7 with injections**, the level
  reductions): a tower whose levels map the two rates by `twoStep` simulates noise of rate `p`
  below the threshold of (14.61) by noise on the level `0` with the rate
  `p θ ^ (∑_{j < l} (t + 1) ^ j)` at the ordinary locations and `injLimit p` at the injections.
* `MalignantEnumerator.twoThreshold_pos`, `MalignantEnumerator.lt_twoThreshold_iff`.

## Remarks on the book

Theorem 14.7 is stated for protocols whose every exRec has malignant sets of at least `t + 1`
locations; the injection exRecs of Section 13.5 are outside it. Here (14.61) is imposed on the
ordinary exRecs only, and the injection rate is carried by the second component of the flow.
`injLimit` is an upper bound of the limit of that component, not the limit itself, so
`twoThreshold` is a lower bound of the threshold of the coupled flow.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.7 and eq. (14.61) (pp. 272–273), Section 13.5, Section 14.7.6.
-/

open Finset Filter Topology

namespace MalignantEnumerator

/-! ### The coupled recurrence -/

/-- **The rates after one level** (Theorem 14.6 with two kinds of location): an ordinary
location gets the polynomial of eq. (14.61) of the ordinary rate; an injection keeps the rate of
the injection below, plus `N` times the ordinary rate (its fragile encoder locations) and the
polynomial of (14.61) (its malignant sets of ordinary locations). -/
noncomputable def twoStep (M : ℕ → ℝ) (t A : ℕ) (N : ℝ) (r : Bool → ℝ) : Bool → ℝ
  | false => poly M t A (r false)
  | true => r true + N * r false + poly M t A (r false)

/-- **The contraction ratio** `θ = poly p / p` of the polynomial of eq. (14.61) at `p`: below the
threshold of (14.61) it is less than `1`. -/
noncomputable def ratio (M : ℕ → ℝ) (t A : ℕ) (p : ℝ) : ℝ :=
  poly M t A p / p

/-- **The bound on the injection rate along the tower**: `p (1 + (N + 1) / (1 - θ))`, the
initial rate `p` plus `N + 1` times the sum `p / (1 - θ)` of the ordinary rates of all levels. -/
noncomputable def injLimit (M : ℕ → ℝ) (t A : ℕ) (N p : ℝ) : ℝ :=
  p * (1 + (N + 1) / (1 - ratio M t A p))

/-- **The rates below the two-type threshold**: the ordinary rate solves eq. (14.61) for the
counts `M`, and the bound on the injection rate lies below the threshold of (14.61) for the
counts `Md` of the distillation. -/
def twoSolSet (M : ℕ → ℝ) (t A : ℕ) (N : ℝ) (Md : ℕ → ℝ) (td Ad : ℕ) : Set ℝ :=
  {p | 0 < p ∧ p < fixedThreshold M t A ∧ injLimit M t A N p < fixedThreshold Md td Ad}

/-- **The two-type threshold** (Theorem 14.7 for a tower with injections and distillation): the
supremum of `twoSolSet`. -/
noncomputable def twoThreshold (M : ℕ → ℝ) (t A : ℕ) (N : ℝ) (Md : ℕ → ℝ) (td Ad : ℕ) : ℝ :=
  sSup (twoSolSet M t A N Md td Ad)

variable {M : ℕ → ℝ} {t A : ℕ} {N : ℝ}

/-- The coupled recurrence preserves nonnegative rates. -/
theorem mapsTo_twoStep (hM : ∀ r, 0 ≤ M r) (hN : 0 ≤ N) :
    Set.MapsTo (twoStep M t A N) {x | 0 ≤ x} {x | 0 ≤ x} := by
  intro x hx b
  have h0 : 0 ≤ x false := hx false
  have h1 : 0 ≤ x true := hx true
  have hP := poly_nonneg (t := t) (A := A) hM h0
  cases b
  · exact hP
  · exact add_nonneg (add_nonneg h1 (mul_nonneg hN h0)) hP

/-- **The quotient `poly q / q ^ (t + 1)` is nondecreasing**, in a form without division: every
term of the polynomial of (14.61) has degree at least `t + 1`. -/
theorem poly_mul_pow_le (hM : ∀ r, 0 ≤ M r) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    poly M t A q * p ^ (t + 1) ≤ poly M t A p * q ^ (t + 1) := by
  unfold poly
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.mp hr).1
  have h1 : q ^ k ≤ p ^ k := pow_le_pow_left₀ hq hqp k
  have h2 : 0 ≤ M (t + 1 + k) * (q ^ (t + 1) * p ^ (t + 1)) :=
    mul_nonneg (hM _) (mul_nonneg (pow_nonneg hq _) (pow_nonneg (hq.trans hqp) _))
  calc M (t + 1 + k) * q ^ (t + 1 + k) * p ^ (t + 1)
      = M (t + 1 + k) * (q ^ (t + 1) * p ^ (t + 1)) * q ^ k := by ring
    _ ≤ M (t + 1 + k) * (q ^ (t + 1) * p ^ (t + 1)) * p ^ k := mul_le_mul_of_nonneg_left h1 h2
    _ = M (t + 1 + k) * p ^ (t + 1 + k) * q ^ (t + 1) := by ring

/-- The contraction ratio of nonnegative counts at a nonnegative rate is nonnegative. -/
theorem ratio_nonneg (hM : ∀ r, 0 ≤ M r) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ ratio M t A p :=
  div_nonneg (poly_nonneg hM hp) hp

/-- Below the threshold of (14.61) the contraction ratio is less than `1`. -/
theorem ratio_lt_one (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < fixedThreshold M t A) : ratio M t A p < 1 := by
  rcases hp0.eq_or_lt with rfl | hp0
  · simp [ratio]
  exact (div_lt_one hp0).mpr (poly_lt_of_lt_fixedThreshold hM ht hp0 hp)

/-- The contraction ratio is nondecreasing. -/
theorem ratio_le_ratio (hM : ∀ r, 0 ≤ M r) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    ratio M t A q ≤ ratio M t A p := by
  unfold ratio
  rw [div_le_div_iff₀ hq (hq.trans_le hqp)]
  exact poly_mul_le_poly_mul hM hq.le hqp

/-! ### The two rates along the tower -/

/-- The ordinary rate after `l` levels is the `l`-th iterate of the polynomial of (14.61) at the
initial ordinary rate: it does not depend on the injection rate. -/
theorem iterate_twoStep_false (x : Bool → ℝ) (l : ℕ) :
    (twoStep M t A N)^[l] x false = (poly M t A)^[l] (x false) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- One more level adds to the injection rate `N` times the ordinary rate of the level below and
the ordinary rate of the new level. -/
theorem iterate_twoStep_succ_true (x : Bool → ℝ) (l : ℕ) :
    (twoStep M t A N)^[l + 1] x true = (twoStep M t A N)^[l] x true +
      N * (twoStep M t A N)^[l] x false + (twoStep M t A N)^[l + 1] x false := by
  rw [Function.iterate_succ_apply']
  rfl

/-- **The ordinary rate after `l` levels** (Theorem 14.7, eq. (14.57) with the enumerator of
(14.61)): below the threshold of (14.61), starting from an ordinary rate at most `p`, the ordinary
rate after `l` levels is at most `p θ ^ (∑_{j < l} (t + 1) ^ j)`, `θ = ratio M t A p`. -/
theorem iterate_twoStep_false_le (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < fixedThreshold M t A) {x : Bool → ℝ} (hx0 : 0 ≤ x) (hx : x false ≤ p) (l : ℕ) :
    (twoStep M t A N)^[l] x false ≤ p * ratio M t A p ^ ∑ j ∈ range l, (t + 1) ^ j := by
  have hmaps : Set.MapsTo (poly M t A) {x | 0 ≤ x} {x | 0 ≤ x} := fun _ h => poly_nonneg hM h
  rw [iterate_twoStep_false]
  rcases hp0.eq_or_lt with rfl | hpos
  · have h00 : poly M t A 0 = 0 :=
      le_antisymm ((poly_le_sum_mul_pow hM le_rfl zero_le_one).trans_eq (by simp))
        (poly_nonneg hM le_rfl)
    rw [le_antisymm hx (hx0 false), Function.iterate_fixed h00, zero_mul]
  set θ := ratio M t A p
  have hθ0 : 0 ≤ θ := ratio_nonneg hM hp0
  have hθ1 : θ < 1 := ratio_lt_one hM ht hp0 hp
  have hpoly : poly M t A p = θ * p := (div_mul_cancel₀ _ hpos.ne').symm
  induction l with
  | zero => simpa using hx
  | succ l ih =>
    set S := ∑ j ∈ range l, (t + 1) ^ j
    set q := (poly M t A)^[l] (x false)
    have hq0 : 0 ≤ q := hmaps.iterate l (hx0 false)
    have hqp : q ≤ p := ih.trans (mul_le_of_le_one_right hp0 (pow_le_one₀ hθ0 hθ1.le))
    have hS : ∑ j ∈ range (l + 1), (t + 1) ^ j = S * (t + 1) + 1 := by
      rw [sum_range_succ', sum_mul]
      simp [pow_succ]
    rw [Function.iterate_succ_apply', hS, pow_succ, pow_mul]
    refine le_of_mul_le_mul_right ?_ (pow_pos hpos (t + 1))
    calc poly M t A q * p ^ (t + 1) ≤ poly M t A p * q ^ (t + 1) := poly_mul_pow_le hM hq0 hqp
      _ ≤ poly M t A p * (p * θ ^ S) ^ (t + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 ih _) (poly_nonneg hM hp0)
      _ = p * ((θ ^ S) ^ (t + 1) * θ) * p ^ (t + 1) := by rw [hpoly]; ring

/-- **The injection rate stays bounded** (Section 13.5 with Theorem 14.6): below the threshold of
(14.61), starting from rates at most `p`, the injection rate after any number of levels is at
most `injLimit M t A N p = p (1 + (N + 1) / (1 - θ))`. -/
theorem iterate_twoStep_true_le (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) (hN : 0 ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < fixedThreshold M t A) {x : Bool → ℝ} (hx0 : 0 ≤ x)
    (hxf : x false ≤ p) (hxt : x true ≤ p) (l : ℕ) :
    (twoStep M t A N)^[l] x true ≤ injLimit M t A N p := by
  set θ := ratio M t A p
  have hθ0 : 0 ≤ θ := ratio_nonneg hM hp0
  have hθ1 : θ < 1 := ratio_lt_one hM ht hp0 hp
  have hle : ∀ i : ℕ, i ≤ ∑ j ∈ range i, (t + 1) ^ j := fun i =>
    calc i = ∑ _j ∈ range i, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Nat.one_le_pow _ _ (Nat.succ_pos t)
  have hq : ∀ i, (twoStep M t A N)^[i] x false ≤ p * θ ^ i := fun i =>
    (iterate_twoStep_false_le hM ht hp0 hp hx0 hxf i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le (hle i)) hp0)
  have key : ∀ l, (twoStep M t A N)^[l] x true ≤ p + (N + 1) * p * ∑ i ∈ range l, θ ^ i := by
    intro l
    induction l with
    | zero => simpa using hxt
    | succ l ih =>
      rw [iterate_twoStep_succ_true, sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_left (hq l) hN
      have h2 := (hq (l + 1)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le (Nat.le_succ l)) hp0)
      linarith
  have hgeom : ∑ i ∈ range l, θ ^ i ≤ 1 / (1 - θ) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := l) hθ0 hθ1
    rwa [← range_eq_Ico, pow_zero] at h
  calc (twoStep M t A N)^[l] x true ≤ p + (N + 1) * p * ∑ i ∈ range l, θ ^ i := key l
    _ ≤ p + (N + 1) * p * (1 / (1 - θ)) := by gcongr
    _ = injLimit M t A N p := by unfold injLimit; ring

/-- **Theorem 14.7 for a tower with injections, level reductions** (Gottesman, Theorem 14.7 with
Section 13.5). If every level of a tower maps the rates `r` of the two kinds of location to
`twoStep M t A N r`, noise of rate at most `p` below the threshold of (14.61) on the level `l` is
noise on the level `0` with the rate `p θ ^ (∑_{j < l} (t + 1) ^ j)` at the ordinary locations and
`injLimit M t A N p` at the injections. -/
theorem exists_advNoise_zero_twoStep {Out : Type*} [Fintype Out] {Loc : ℕ → Type*}
    [∀ k, DecidableEq (Loc k)] {I : Type*} [Fintype I] {Nc : ∀ k, NoisyCircuit (Loc k) Out}
    {kind : ∀ k, Loc k → Bool} (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) (hN : 0 ≤ N)
    (hred : ∀ k r, 0 ≤ r →
      ProfileReduces I (Nc (k + 1)) (Nc k) (kind (k + 1)) (kind k) r (twoStep M t A N r))
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < fixedThreshold M t A) (l : ℕ) (ν : AdvNoise (Nc l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (Nc 0) I, ν₀.out = ν.out ∧ ∀ L, ν₀.rate L ≤
      if kind 0 L = true then injLimit M t A N p
      else p * ratio M t A p ^ ∑ j ∈ range l, (t + 1) ^ j := by
  have hx0 : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces (mapsTo_twoStep hM hN) hred
    l (fun _ => p) hx0 ν hν
  refine ⟨ν₀, hout, fun L => (hrate L).trans ?_⟩
  rcases Bool.eq_false_or_eq_true (kind 0 L) with h | h
  · rw [h, ite_eq_left rfl]
    exact iterate_twoStep_true_le hM ht hN hp0 hp hx0 le_rfl le_rfl l
  · rw [h, ite_eq_right Bool.false_ne_true]
    exact iterate_twoStep_false_le hM ht hp0 hp hx0 le_rfl l

/-! ### The two-type threshold -/

variable {Md : ℕ → ℝ} {td Ad : ℕ}

/-- A rate of `twoSolSet` is at most the two-type threshold. -/
theorem le_twoThreshold_of_mem {p : ℝ} (hp : p ∈ twoSolSet M t A N Md td Ad) :
    p ≤ twoThreshold M t A N Md td Ad :=
  le_csSup ⟨fixedThreshold M t A, fun _ hq => hq.2.1.le⟩ hp

/-- **The two-type threshold is positive** for codes correcting at least one error. -/
theorem twoThreshold_pos (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) (hN : 0 ≤ N)
    (hMd : ∀ r, 0 ≤ Md r) (htd : 1 ≤ td) : 0 < twoThreshold M t A N Md td Ad := by
  set a := fixedThreshold M t A
  set b := fixedThreshold Md td Ad
  set S := ∑ r ∈ Icc (t + 1) A, M r
  have ha : 0 < a := fixedThreshold_pos hM ht
  have hb : 0 < b := fixedThreshold_pos hMd htd
  have hS : 0 ≤ S := sum_nonneg fun r _ => hM r
  set p := min (a / 2) (min (1 / (2 * (S + 1))) (b / (2 * (2 * N + 3))))
  have hp0 : 0 < p := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hpa : p < a := (min_le_left _ _).trans_lt (by linarith)
  have hp1 : p ≤ 1 := hpa.le.trans (fixedThreshold_le_one hM ht)
  have hpS : S * p ≤ 1 / 2 := by
    calc S * p ≤ S * (1 / (2 * (S + 1))) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hS
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hpb : p * (2 * (2 * N + 3)) ≤ b :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hθ : ratio M t A p ≤ 1 / 2 := by
    rw [ratio, div_le_iff₀ hp0]
    calc poly M t A p ≤ S * p ^ (t + 1) := poly_le_sum_mul_pow hM hp0.le hp1
      _ ≤ S * p ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 (by omega)) hS
      _ = (S * p) * p := by ring
      _ ≤ 1 / 2 * p := mul_le_mul_of_nonneg_right hpS hp0.le
  have hinj : injLimit M t A N p < b := by
    have hdiv : (N + 1) / (1 - ratio M t A p) ≤ 2 * (N + 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc injLimit M t A N p ≤ p * (1 + 2 * (N + 1)) := by unfold injLimit; gcongr
      _ < b := by nlinarith
  exact hp0.trans_le (le_twoThreshold_of_mem ⟨hp0, hpa, hinj⟩)

/-- The bound on the injection rate is nondecreasing below the threshold of (14.61). -/
theorem injLimit_le_injLimit (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) (hN : 0 ≤ N) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < fixedThreshold M t A) :
    injLimit M t A N p ≤ injLimit M t A N q := by
  have hθ := ratio_le_ratio (t := t) (A := A) hM hp hpq
  have hθq := ratio_lt_one hM ht (hp.le.trans hpq) hq
  unfold injLimit
  gcongr
  · exact add_nonneg zero_le_one (div_nonneg (by linarith) (by linarith))
  · linarith

/-- **The rates below the two-type threshold** are exactly the solutions of both conditions:
for `0 < p`, `p` lies below the two-type threshold if and only if it lies below the threshold of
(14.61) for `M` and the injection bound `injLimit p` lies below the threshold of (14.61) for the
distillation counts `Md`. -/
theorem lt_twoThreshold_iff (hM : ∀ r, 0 ≤ M r) (ht : 1 ≤ t) (hN : 0 ≤ N) {p : ℝ} (hp : 0 < p) :
    p < twoThreshold M t A N Md td Ad ↔ p ∈ twoSolSet M t A N Md td Ad := by
  constructor
  · intro hpT
    rcases (twoSolSet M t A N Md td Ad).eq_empty_or_nonempty with h | hne
    · rw [twoThreshold, h, Real.sSup_empty] at hpT
      exact absurd hpT hp.not_gt
    obtain ⟨q, ⟨-, hqa, hqb⟩, hpq⟩ := exists_lt_of_lt_csSup hne hpT
    exact ⟨hp, hpq.trans hqa, (injLimit_le_injLimit hM ht hN hp hpq.le hqa).trans_lt hqb⟩
  · rintro ⟨-, hpa, hpb⟩
    have hθ1 : 1 - ratio M t A p ≠ 0 := (sub_pos.2 (ratio_lt_one hM ht hp.le hpa)).ne'
    have hcont : ContinuousAt (injLimit M t A N) p := by
      unfold injLimit ratio
      exact continuousAt_id.mul (continuousAt_const.add (continuousAt_const.div₀
        (continuousAt_const.sub ((continuous_poly M t A).continuousAt.div₀ continuousAt_id
          hp.ne')) hθ1))
    have hev : ∀ᶠ q in 𝓝 p, q < fixedThreshold M t A ∧
        injLimit M t A N q < fixedThreshold Md td Ad :=
      (eventually_lt_nhds hpa).and (hcont.eventually_lt continuousAt_const hpb)
    obtain ⟨q, ⟨hqa, hqb⟩, hpq⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi p))).and self_mem_nhdsWithin).exists
    exact hpq.trans_le (le_twoThreshold_of_mem ⟨hp.trans hpq, hqa, hqb⟩)

end MalignantEnumerator
