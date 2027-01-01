/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Tower
import FTQCLean.FT.MeasurementFree.Universal.Magic.CliffordT
import FTQCLean.FT.MeasurementFree.Universal.Magic.Sim
/-!
# A threshold for every kit of measurement-free gadgets (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): for a general fault-tolerant protocol whose
measurements and classical processing are replaced by quantum circuits there is still a
threshold.

Here this is proved for every kit of measurement-free gadgets (`MFKit t`, `t ≥ 1`): any code of the
qubits, any code of the bits that is read classically, gadgets correct with at most `t` faults. A
Clifford+`T` circuit whose outcome depends on its bits only (its measurements are locations of the
circuit), or on any wires if the code of a qubit can be read as well, is compiled to magic state
injections, its magic states are made by `k` rounds of the factory without measurement of
`FTQCLean.FT.MeasurementFree.Universal.Magic.Code`, and the result is concatenated `l` times with
the kit. The threshold rate `K.threshold m` depends on the kit and on the number `m` of wires of a
location only.

**Restriction.** The magic states are distilled by the 15-to-1 factory of
`FTQCLean.FT.MeasurementFree.Universal.Magic.Code`, so the kit has to contain a gadget preparing an
encoded magic state without faults (`MFKit`), as in Section 13.5.

## Main definitions

* `MFKit.rate`: the two rates below `l` levels of the tower of a kit.
* `MFKit.threshold`: the threshold rate of a kit.

## Main statements

* `MFKit.statDist_dist_le`: the accuracy of `k` rounds of distillation under `l` levels.
* `MFKit.exists_statDist_le`: the threshold for circuits with magic states.
* `MFKit.exists_statDist_ct_le`: the threshold for Clifford+`T` circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5, Theorems 10.4, 14.6, 14.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Distillation keeps the types of the wires that are read**: if the outcome of a circuit depends
only on the wires of the types `R`, for example on its bits, so does that of the circuit with every
magic state made by a factory. -/
theorem MFGad.LvlT.dist_readsOn {X : LvlT Out} {R : Bool → Prop} (hb : X.Ws.ReadsOn R) :
    X.dist.Ws.ReadsOn R := fun _ _ h =>
  hb _ _ fun w hw => h (w, FW.out) (by rwa [show X.dist.Ws.bit (w, FW.out) = X.Ws.bit w from
    distBit_out X.Ws.bit w])

/-- Any number of rounds of distillation keeps the types of the wires that are read. -/
theorem MFGad.distN_readsOn {X : LvlT Out} {R : Bool → Prop} (hb : X.Ws.ReadsOn R) :
    ∀ k, (distN X k).Ws.ReadsOn R
  | 0 => hb
  | k + 1 => LvlT.dist_readsOn (distN_readsOn hb k)

/-- **The compilation to magic state injections keeps the types of the wires that are read.** -/
theorem MFGad.CTSpec.comp_readsOn {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    {X : CTSpec W n Out} {R : Bool → Prop}
    (hb : ∀ σ σ' : W → F2, (∀ w, R (X.bit w) → σ w = σ' w) → X.read σ = X.read σ') :
    X.comp.Ws.ReadsOn R := fun _ _ h =>
  hb _ _ fun w hw => h (w, 0) (by rwa [show X.comp.Ws.bit (w, 0) = X.bit w from
    ctBit_zero X.bit w])

namespace MFKit

variable {t : ℕ} (K : MFKit t)

omit [Fintype Out] [DecidableEq Out] in
/-- If the code of a qubit can be read, the outcome of a circuit may depend on all its wires. -/
theorem read_eq_of_read (hK : K.code.Read false) {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (X : CTSpec W n Out) (σ σ' : W → F2) (h : ∀ w, K.code.Read (X.bit w) → σ w = σ' w) :
    X.read σ = X.read σ' :=
  congrArg X.read (funext fun w => h w (K.read_of_read hK _))

/-- **The two rates below `l` levels of the tower of a kit** under noise of rate `p`:
`(2 E + 3) p` for the preparations of magic states (`true`), `E = K.encN`, and
`(C p) ^ ((t + 1) ^ l) / C` for the other locations (`false`). -/
noncomputable def rate (m : ℕ) (p : ℝ) (l : ℕ) : Bool → ℝ
  | true => (2 * (K.encN : ℝ) + 3) * p
  | false => 1 / (K.thrC m : ℝ) * ((K.thrC m : ℝ) * p) ^ (t + 1) ^ l

/-- The two rates below `l` levels of the tower are nonnegative. -/
theorem rate_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (l : ℕ) : 0 ≤ K.rate m p l := by
  intro b
  cases b
  · exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by positivity) hp0) _)
  · exact mul_nonneg (by positivity) hp0

/-- Below the threshold `C p ≤ 1 / 2`, the rate of the locations other than preparations of
magic states below `l` levels of the tower is at most `(1 / 2) ^ l`. -/
theorem rate_false_le (ht : 1 ≤ t) (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (K.thrC m : ℝ) * p ≤ 1 / 2) (l : ℕ) : K.rate m p l false ≤ (1 / 2) ^ l := by
  calc K.rate m p l false = (K.thrC m : ℝ)⁻¹ * ((K.thrC m : ℝ) * p) ^ (t + 1) ^ l := by
        simp only [rate, one_div]
    _ ≤ 1 * (1 / 2) ^ (t + 1) ^ l :=
        mul_le_mul (Nat.cast_inv_le_one _)
          (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp0) hp _)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) _) zero_le_one
    _ ≤ (1 / 2) ^ l := by
        rw [one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.lt_pow_self (by omega)).le

/-- **The accuracy of `k` rounds of magic state distillation without measurement under `l` levels of
the tower of a kit** (Gottesman, Section 15.3.1, pp. 286–291, with Section 13.5 and Theorems 10.4,
14.6): for a circuit with classical wires and preparations of magic states whose outcome depends
only on the wires whose code can be read, for example on its bits, and whose locations act on at
most `max m 15` wires, under adversarial noise of rate `p` with `C p ≤ 1 / 2` on the level `l` of
the tower of the circuit with `k` rounds of factories, the outcome distribution is within
`T q_k + (n + 2) e_k` of the ideal one, where `T` is the number of preparations of magic states of
the circuit and `(q_k, e_k)` are the rates `K.rate m p l` mapped `k` times by
`(q, e) ↦ (105 q² + 178 e, 193 e)`. -/
theorem statDist_dist_le (ht : 1 ≤ t) (X : LvlT Out) (hb : X.Ws.ReadsOn K.code.Read) {m : ℕ}
    (hm : ∀ j, (X.Ws.supp j).card ≤ max m 15)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (K.thrC m : ℝ) * p ≤ 1 / 2) (k l : ℕ)
    (ν : AdvNoise (K.tower (distN X k) l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    statDist ν.out X.Ws.circuit.ideal ≤
      (#(univ.filter fun j => X.isT j = true) : ℝ) * (dStep^[k] (K.rate m p l)) true +
        (X.n + 2 : ℝ) * (dStep^[k] (K.rate m p l)) false := by
  have hm' : ∀ j, ((distN X k).Ws.supp j).card ≤ max m 15 := fun j => by
    have h := card_supp_distN_le X hm k j
    rwa [max_eq_left (le_max_right m 15)] at h
  obtain ⟨ν₁, h1, hr1⟩ := K.exists_advNoise_zero_tower ht (distN_readsOn hb k) hm' hp0 hp l
    ν hν
  have hr1' : ∀ j, ν₁.rate j ≤ K.rate m p l ((distN X k).isT j) := by
    intro j
    have h := hr1 j
    cases hj : (distN X k).isT j
    · simp only [hj, Bool.false_eq_true, ite_false] at h
      exact h
    · simp only [hj, ite_true] at h
      exact h
  have h0r := K.rate_nonneg m hp0 l
  obtain ⟨ν₀, h0, hr0⟩ := profileReduces_distN X I k h0r ν₁ hr1'
  rw [← h1, ← h0]
  have hf : 0 ≤ (dStep^[k] (K.rate m p l)) false := dStep_iterate_nonneg k h0r false
  calc statDist ν₀.out X.Ws.circuit.ideal ≤ ∑ j, ν₀.rate j :=
        ν₀.statDist_out_ideal_le_sum_rate
    _ ≤ ∑ j, (dStep^[k] (K.rate m p l)) (X.isT j) := Finset.sum_le_sum fun j _ => hr0 j
    _ ≤ ∑ j : Fin (X.n + 2), ((if X.isT j = true then (dStep^[k] (K.rate m p l)) true
          else 0) + (dStep^[k] (K.rate m p l)) false) := by
        refine Finset.sum_le_sum fun j _ => ?_
        cases hj : X.isT j
        · simp
        · simpa using hf
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

/-- **The threshold rate of a kit of measurement-free gadgets** for circuits whose locations act on
at most `m` wires: `min (1 / (2 C), 1 / (420 (2 E + 3)))`, `C` the constant `K.thrC m` of the level
reduction and `E = K.encN` the size of the encoder of a magic state. It depends on the kit and on
`m` only. -/
noncomputable def threshold (m : ℕ) : ℝ :=
  min (1 / (2 * (K.thrC m : ℝ))) (1 / (420 * (2 * (K.encN : ℝ) + 3)))

/-- The threshold rate of a kit is positive. -/
theorem threshold_pos (m : ℕ) : 0 < K.threshold m := by
  have h : (0 : ℝ) < K.thrC m := by exact_mod_cast K.thrC_pos m
  exact lt_min (by positivity) (by positivity)

/-- A rate is at most the threshold rate if and only if it satisfies the two conditions of the
tower. -/
theorem le_threshold_iff {m : ℕ} {p : ℝ} : p ≤ K.threshold m ↔
    (K.thrC m : ℝ) * p ≤ 1 / 2 ∧ 420 * (2 * (K.encN : ℝ) + 3) * p ≤ 1 := by
  have h : (0 : ℝ) < K.thrC m := by exact_mod_cast K.thrC_pos m
  rw [threshold, le_min_iff, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **A threshold for measurement-free circuits with magic states made by distillation, for every
kit** (Gottesman, Section 15.3.1, pp. 286–291, with Section 13.5): for a circuit with classical
wires and preparations of magic states whose outcome depends only on the wires whose code can be
read, for example on its bits, and whose locations act on at most `max m 15` wires, and a rate
`p ≤ K.threshold m`, every accuracy `ε > 0` is reached by some number `k` of rounds of factories
without measurement and all sufficiently high levels `l` of the tower of the kit, under any
adversarial noise of rate `p`. -/
theorem exists_statDist_le (ht : 1 ≤ t) (X : LvlT Out) (hb : X.Ws.ReadsOn K.code.Read) {m : ℕ}
    (hm : ∀ j, (X.Ws.supp j).card ≤ max m 15) (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ K.threshold m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (K.tower (distN X k) l).Ws.noisy I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out X.Ws.circuit.ideal ≤ ε := by
  obtain ⟨hpC, hpT⟩ := K.le_threshold_iff.1 hp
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
  have h0r := K.rate_nonneg m hp0 l
  have hE : (4 * T + (X.n + 2 : ℝ) + 105) * 193 ^ k * K.rate m p l false ≤
      min (1 / 16) (ε / 2) := by
    have h := ((K.rate_false_le ht m hp0 hpC l).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl)).trans hl₀.le
    rw [le_div_iff₀ hK0] at h
    linarith
  have hmin1 := min_le_left (1 / 16 : ℝ) (ε / 2)
  have hmin2 := min_le_right (1 / 16 : ℝ) (ε / 2)
  have hE0 : 0 ≤ 193 ^ k * K.rate m p l false := mul_nonneg (by positivity) (h0r false)
  have hq : 105 * K.rate m p l true ≤ 1 / 4 := by
    simp only [rate]
    linarith
  have h1 := dStep_iterate_true_le k h0r hq (by nlinarith)
  have h2 := K.statDist_dist_le ht X hb hm hp0 hpC k l ν hν
  rw [dStep_iterate_false] at h2
  have hx : (105 * K.rate m p l true) ^ 2 ^ k ≤ (1 / 4) ^ k :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h0r true)) hq _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)
  have hx0 : 0 ≤ (105 * K.rate m p l true) ^ 2 ^ k :=
    pow_nonneg (mul_nonneg (by norm_num) (h0r true)) _
  rw [lt_div_iff₀ (by positivity)] at hk
  nlinarith [mul_le_mul_of_nonneg_left h1 hT0, mul_le_mul_of_nonneg_left hx hT0,
    mul_nonneg hT0 hx0, mul_nonneg hT0 hE0]

/-- **A threshold for measurement-free Clifford+`T` circuits, for every kit** (Gottesman, Section
15.3.1, pp. 286–291): let a circuit of `CNOT`, Hadamard gates, powers of the phase gate, `T`,
preparations of `|0⟩`, resets, reversible gates on bits, copies, and Pauli and phase gates
controlled by bits act on at most `m` wires at a time, its outcome depending only on the wires whose
code can be read. If it depends on the bits only, the measurements at the end are copies of qubits
onto bits, as noisy as the other locations. Compile it to magic state injections, make every magic
state by `k` rounds of the factory without measurement, and concatenate `l` times with the kit. For
a rate `p ≤ K.threshold m`, every accuracy `ε > 0` is reached by some `k` and all sufficiently large
`l`, under any adversarial noise of rate `p` on the final circuit. -/
theorem exists_statDist_ct_le (ht : 1 ≤ t) {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (X : CTSpec W n Out)
    (hb : ∀ σ σ' : W → F2, (∀ w, K.code.Read (X.bit w) → σ w = σ' w) → X.read σ = X.read σ')
    {m : ℕ} (hm : ∀ j, (X.supp j).card ≤ m) (I : Type*) [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ K.threshold m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (K.tower (distN X.comp k) l).Ws.noisy I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out X.circuit.ideal ≤ ε := by
  rw [← X.ideal_comp]
  exact K.exists_statDist_le ht X.comp (CTSpec.comp_readsOn hb) (X.card_supp_comp_le hm) I
    hp0 hp hε

end MFKit

end HilbertMB
