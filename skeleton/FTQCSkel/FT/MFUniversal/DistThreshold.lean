/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistSim
import FTQCSkel.FT.MFUniversal.DistCT

/-!
# A threshold for measurement-free Clifford+`T` circuits (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): fault tolerance without measurement has a threshold
for a universal set of gates. The classical processing of the protocol, the decisions of
magic state distillation included, is done by reversible circuits on bits kept in repetition
codes, and the corrections are gates controlled by these bits.

Here the statement is proved for Clifford+`T` circuits without measurement
(`MFGad.CTSpec`). Such a circuit is compiled to magic state injections
(`MFGad.CTSpec.comp`); its magic states are made by `k` rounds of the factory without
measurement of `FTQCSkel.FT.MFUniversal.DistCode` (`MFGad.distN`); the result is concatenated
`l` times with the measurement-free gadgets of the 7-qubit code and the non-fault-tolerant
encoders of the bottom magic states (`MFGad.towerT`). Under adversarial noise of rate `p` on
all locations of the final circuit (block-local CP faults, the other locations ideal up to
operators diagonal in the data they read), with `C p ≤ 1 / 2` and `420 (2 M + 3) p ≤ 1`, the
outcome distribution is as close to that of the ideal Clifford+`T` circuit as wanted, for
suitable `k` and all large `l`.

**Restrictions.** Distance 3 (the 7-qubit code); a phase gate is controlled by at most one
bit; the final readout of all wires is ideal; the circuit is of the given kind (Clifford
locations with measurement-free gadgets and `T`), not an arbitrary unitary circuit.

## Main definitions

* `MFGad.mfN`, `MFGad.mfM`, `MFGad.thrC`: the sizes of the gadgets and the constant `C`.
* `MFGad.towerRate`: the two rates below `l` levels of the tower.

## Main statements

* `MFGad.statDist_distTower_le`: the accuracy of `k` rounds of distillation under `l` levels.
* `MFGad.exists_distTower_statDist_le`: the threshold for circuits with magic states.
* `MFGad.CTSpec.exists_statDist_le`: the threshold for Clifford+`T` circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5, Theorems 10.4, 14.6, 14.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-- The number of locations of an EC gadget of the measurement-free tower. -/
noncomputable def mfN : ℕ := (mfGadT Unit).N

/-- The number of locations of a gadget of the measurement-free tower, minus one. -/
noncomputable def mfM : ℕ := (mfGadT Unit).M

/-- The sizes of the gadgets do not depend on the wires. -/
theorem mfGadT_N (W : Type) : (mfGadT W).N = mfN :=
  rfl

/-- The sizes of the gadgets do not depend on the wires. -/
theorem mfGadT_M (W : Type) : (mfGadT W).M = mfM :=
  rfl

/-- **The constant of the level reduction** of the measurement-free tower for circuits whose
locations act on at most `m` wires: `C(2 max(m, 15) N + M + 1, 2)`. -/
noncomputable def thrC (m : ℕ) : ℕ :=
  (2 * max m 15 * mfN + (mfM + 1)).choose 2

/-- The constant depends on `m` through `max m 15`. -/
theorem thrC_max (m : ℕ) : thrC (max m 15) = thrC m := by
  rw [thrC, thrC, max_eq_left (le_max_right m 15)]

/-- **The two rates below `l` levels of the measurement-free tower** under noise of rate
`p`: `(2 M + 3) p` for the preparations of magic states (`true`) and `(C p) ^ (2 ^ l) / C`
for the other locations (`false`). -/
noncomputable def towerRate (m : ℕ) (p : ℝ) (l : ℕ) : Bool → ℝ
  | true => (2 * (mfM : ℝ) + 3) * p
  | false => 1 / (thrC m : ℝ) * ((thrC m : ℝ) * p) ^ 2 ^ l

/-- The two rates below `l` levels of the tower are nonnegative. -/
theorem towerRate_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (l : ℕ) : 0 ≤ towerRate m p l := by
  intro b
  cases b
  · exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by positivity) hp0) _)
  · exact mul_nonneg (by positivity) hp0

/-- Below the threshold `C p ≤ 1 / 2`, the rate of the locations other than preparations of
magic states below `l` levels of the tower is at most `(1 / 2) ^ l`. -/
theorem towerRate_false_le (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : (thrC m : ℝ) * p ≤ 1 / 2)
    (l : ℕ) : towerRate m p l false ≤ (1 / 2) ^ l := by
  calc towerRate m p l false = (thrC m : ℝ)⁻¹ * ((thrC m : ℝ) * p) ^ 2 ^ l := by
        simp only [towerRate, one_div]
    _ ≤ 1 * (1 / 2) ^ 2 ^ l :=
        mul_le_mul (Nat.cast_inv_le_one _)
          (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0) hp _)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) _) zero_le_one
    _ ≤ (1 / 2) ^ l := by
        rw [one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le

/-- The rate of the locations other than preparations of magic states after `k` rounds. -/
theorem dStep_iterate_false (k : ℕ) (r : Bool → ℝ) :
    (dStep^[k] r) false = 193 ^ k * r false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dStep, ih]
    ring

/-- The rates stay nonnegative under any number of rounds. -/
theorem dStep_iterate_nonneg (k : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r) : 0 ≤ dStep^[k] r := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact dStep_nonneg ih

/-- **The rate of the magic states after `k` rounds of distillation**: if `105 q ≤ 1 / 4`
and `105 · 193 ^ k e ≤ 1 / 16`, then `105 q_k ≤ (105 q) ^ (2 ^ k) + 420 · 193 ^ k e`, for
the rates `q` of the magic states and `e` of the other locations before the rounds. -/
theorem dStep_iterate_true_le (k : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r)
    (hq : 105 * r true ≤ 1 / 4) (he : 105 * 193 ^ k * r false ≤ 1 / 16) :
    105 * (dStep^[k] r) true ≤ (105 * r true) ^ 2 ^ k + 420 * 193 ^ k * r false := by
  have he0 : 0 ≤ r false := hr false
  have hq0 : 0 ≤ r true := hr true
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    linarith
  | succ k ih =>
    have hη0 : 0 ≤ 105 * 193 ^ k * r false := by positivity
    have hη : 105 * 193 ^ k * r false ≤ 1 / 16 := by
      refine le_trans ?_ he
      rw [pow_succ]
      nlinarith
    have hu0 : 0 ≤ 105 * (dStep^[k] r) true :=
      mul_nonneg (by norm_num) (dStep_iterate_nonneg k hr true)
    have hA0 : 0 ≤ (105 * r true) ^ 2 ^ k := by positivity
    have hA : (105 * r true) ^ 2 ^ k ≤ 1 / 4 :=
      (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans hq
    have hsq := mul_le_mul (ih hη) (ih hη) hu0 (by positivity)
    rw [Function.iterate_succ_apply', dStep, dStep_iterate_false, pow_succ 2 k, pow_mul,
      pow_succ 193 k]
    nlinarith

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The accuracy of `k` rounds of magic state distillation without measurement under `l`
levels of the measurement-free tower** (Gottesman, Section 15.3.1, pp. 286–291, with
Section 13.5 and Theorems 10.4, 14.6; restricted to distance 3, phase gates controlled by at
most one bit and an ideal final readout): for a circuit with classical wires and
preparations of magic states whose locations act on at most `m` wires, under adversarial
noise of rate `p` with `C p ≤ 1 / 2` on the level `l` of the tower of the circuit with `k`
rounds of factories, the outcome distribution is within `T q_k + (n + 2) e_k` of the ideal
one, where `T` is the number of preparations of magic states of the circuit and `(q_k, e_k)`
are the rates `((2 M + 3) p, (C p) ^ (2 ^ l) / C)` mapped `k` times by
`(q, e) ↦ (105 q² + 178 e, 193 e)`. -/
theorem statDist_distTower_le (X : LvlT Out) {m : ℕ} (hm : ∀ j, (X.Ws.supp j).card ≤ m)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (thrC m : ℝ) * p ≤ 1 / 2) (k l : ℕ)
    (ν : AdvNoise (towerT (distN X k) l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    statDist ν.out X.Ws.circuit.ideal ≤
      (#(univ.filter fun j => X.isT j = true) : ℝ) * (dStep^[k] (towerRate m p l)) true +
        (X.n + 2 : ℝ) * (dStep^[k] (towerRate m p l)) false := by
  have hC : (((2 * max (max m 15) 15 * (mfGadT (distN X k).W).N +
      ((mfGadT (distN X k).W).M + 1)).choose 2 : ℕ) : ℝ) = (thrC m : ℝ) := by
    rw [max_eq_left (le_max_right m 15)]
    rfl
  obtain ⟨ν₁, h1, hr1⟩ := exists_advNoise_zero_towerT (distN X k) (m := max m 15)
    (card_supp_distN_le X hm k) hp0 (by rw [hC]; exact hp) l ν hν
  have hr1' : ∀ j, ν₁.rate j ≤ towerRate m p l ((distN X k).isT j) := by
    intro j
    have h := hr1 j
    rw [hC] at h
    cases hj : (distN X k).isT j
    · simp only [hj, Bool.false_eq_true, ite_false] at h
      exact h
    · simp only [hj, ite_true] at h
      exact h
  have h0r : (0 : Bool → ℝ) ≤ towerRate m p l := by
    intro b
    cases b
    · exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by positivity) hp0) _)
    · exact mul_nonneg (by positivity) hp0
  obtain ⟨ν₀, h0, hr0⟩ := profileReduces_distN X I k h0r ν₁ hr1'
  rw [← h1, ← h0]
  have hf : 0 ≤ (dStep^[k] (towerRate m p l)) false := by
    rw [dStep_iterate_false]
    exact mul_nonneg (by positivity) (h0r false)
  calc statDist ν₀.out X.Ws.circuit.ideal ≤ ∑ j, ν₀.rate j :=
        ν₀.statDist_out_ideal_le_sum_rate
    _ ≤ ∑ j, (dStep^[k] (towerRate m p l)) (X.isT j) := Finset.sum_le_sum fun j _ => hr0 j
    _ ≤ ∑ j : Fin (X.n + 2), ((if X.isT j = true then (dStep^[k] (towerRate m p l)) true
          else 0) + (dStep^[k] (towerRate m p l)) false) := by
        refine Finset.sum_le_sum fun j _ => ?_
        cases hj : X.isT j
        · simp
        · simpa using hf
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

/-- **A threshold for measurement-free circuits with magic states made by distillation**
(Gottesman, Section 15.3.1, pp. 286–291, with Section 13.5; restricted to distance 3, phase
gates controlled by at most one bit and an ideal final readout): for a circuit with
classical wires and preparations of magic states whose locations act on at most `m` wires,
and a rate `p` with `C p ≤ 1 / 2` and `420 (2 M + 3) p ≤ 1`, every accuracy `ε > 0` is
reached by some number `k` of rounds of factories without measurement and all sufficiently
high levels `l` of the measurement-free tower, under any adversarial noise of rate `p`. -/
theorem exists_distTower_statDist_le (X : LvlT Out) {m : ℕ}
    (hm : ∀ j, (X.Ws.supp j).card ≤ m) (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (thrC m : ℝ) * p ≤ 1 / 2) (hpT : 420 * (2 * (mfM : ℝ) + 3) * p ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (towerT (distN X k) l).Ws.noisy I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out X.Ws.circuit.ideal ≤ ε := by
  set T : ℝ := (#(univ.filter fun j => X.isT j = true) : ℝ)
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hN0 : 0 ≤ (X.n + 2 : ℝ) := by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 4 : ℝ) ^ k < ε / (2 * (T + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hK0 : 0 < (4 * T + (X.n + 2 : ℝ) + 105) * 193 ^ k := by positivity
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℕ,
      (1 / 2 : ℝ) ^ l₀ < min (1 / 16) (ε / 2) / ((4 * T + (X.n + 2 : ℝ) + 105) * 193 ^ k) :=
    exists_pow_lt_of_lt_one (div_pos (lt_min (by norm_num) (by positivity)) hK0) (by norm_num)
  refine ⟨k, l₀, fun l hl ν hν => ?_⟩
  have h0r := towerRate_nonneg m hp0 l
  have hE : (4 * T + (X.n + 2 : ℝ) + 105) * 193 ^ k * towerRate m p l false ≤
      min (1 / 16) (ε / 2) := by
    have h := ((towerRate_false_le m hp0 hp l).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl)).trans hl₀.le
    rw [le_div_iff₀ hK0] at h
    linarith
  have hmin1 := min_le_left (1 / 16 : ℝ) (ε / 2)
  have hmin2 := min_le_right (1 / 16 : ℝ) (ε / 2)
  have hE0 : 0 ≤ 193 ^ k * towerRate m p l false := mul_nonneg (by positivity) (h0r false)
  have hq : 105 * towerRate m p l true ≤ 1 / 4 := by
    simp only [towerRate]
    linarith
  have h1 := dStep_iterate_true_le k h0r hq (by nlinarith)
  have h2 := statDist_distTower_le X hm hp0 hp k l ν hν
  rw [dStep_iterate_false] at h2
  have hx : (105 * towerRate m p l true) ^ 2 ^ k ≤ (1 / 4) ^ k :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h0r true)) hq _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)
  have hx0 : 0 ≤ (105 * towerRate m p l true) ^ 2 ^ k :=
    pow_nonneg (mul_nonneg (by norm_num) (h0r true)) _
  rw [lt_div_iff₀ (by positivity)] at hk
  nlinarith [mul_le_mul_of_nonneg_left h1 hT0, mul_le_mul_of_nonneg_left hx hT0,
    mul_nonneg hT0 hx0, mul_nonneg hT0 hE0]

/-- **A threshold for measurement-free Clifford+`T` circuits** (Gottesman, Section 15.3.1,
pp. 286–291; restricted to distance 3, phase gates controlled by at most one bit and an ideal
final readout): let a circuit of `CNOT`, Hadamard gates, powers of the phase gate, `T`,
preparations of `|0⟩`, resets, reversible gates on bits, copies, and Pauli and phase gates
controlled by bits act on at most `m` wires at a time. Compile it to magic state injections,
make every magic state by `k` rounds of the factory without measurement, and concatenate `l`
times with the measurement-free gadgets. For a rate `p` with `C p ≤ 1 / 2` and
`420 (2 M + 3) p ≤ 1`, every accuracy `ε > 0` is reached by some `k` and all sufficiently
large `l`: under any adversarial noise of rate `p` on the final circuit, in which nothing is
measured before the final readout, the outcome distribution is within `ε` of that of the
ideal Clifford+`T` circuit. -/
theorem CTSpec.exists_statDist_le {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (X : CTSpec W n Out) {m : ℕ} (hm : ∀ j, (X.supp j).card ≤ m) (I : Type*) [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : (thrC m : ℝ) * p ≤ 1 / 2)
    (hpT : 420 * (2 * (mfM : ℝ) + 3) * p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (towerT (distN X.comp k) l).Ws.noisy I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out X.circuit.ideal ≤ ε := by
  rw [← X.ideal_comp]
  exact exists_distTower_statDist_le X.comp (X.card_supp_comp_le hm) I hp0
    (by rwa [thrC_max]) hpT hε

end MFGad

end HilbertMB
