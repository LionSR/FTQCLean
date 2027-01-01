/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Kit.Threshold
/-!
# The gadgets of the 7-qubit code are a kit (Section 15.3.1)

The measurement-free gadgets of the 7-qubit code with bits in 7-fold repetition codes
(`HilbertMB.MFGad.mfGadT`; Gottesman, Section 15.3.1, Figures 15.4, 15.5) are a kit of
measurement-free gadgets tolerating one fault, `steaneKit`. Both its codes can be read in the
computational basis (`steaneKit_read`), so its tower `MFGad.towerT` tolerates noise on circuits with
an ideal final readout of all wires as well as on circuits that end with copies onto bits.

This file states the theorems on the tower of a general kit
(`FTQCLean.FT.MeasurementFree.General.Kit.Tower`,
`FTQCLean.FT.MeasurementFree.General.Kit.Threshold`) for this kit, with its constants. The threshold
theorems for circuits over a gate set and for adaptive circuits are in
`FTQCLean.FT.MeasurementFree.Universal.Wires.FinalThreshold`.

**Restrictions.** Distance 3 (the 7-qubit code); a phase gate is controlled by at most one bit; the
final readout of all wires is ideal in the statements of this file. The theorems for general kits
have none of these restrictions.

## Main definitions

* `steaneTable`, `steaneKit`: the kit of the 7-qubit code.
* `MFGad.towerT`: the tower of compilations of a circuit with this kit.
* `MFGad.mfN`, `MFGad.mfM`, `MFGad.thrC`: the sizes of the gadgets and the constant of the level
  reduction; `MFGad.towerRate`: the two rates below `l` levels of the tower.

## Main statements

* `MFGad.exists_advNoise_zero_towerT`, `MFGad.statDist_towerT_le`: `l` levels of the tower.
* `MFGad.statDist_distTower_le`: the accuracy of `k` rounds of distillation under `l` levels.
* `MFGad.exists_distTower_statDist_le`, `MFGad.CTSpec.exists_statDist_le`: the threshold for
  circuits with magic states and for Clifford+`T` circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291, Figures 15.4, 15.5), Section 13.5, Theorems 10.4, 14.6,
14.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad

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

end MFGad

/-- **The table of the gadgets of the 7-qubit code** (Gottesman, Section 15.3.1, Figures 15.4,
15.5): the measurement-free gadgets of the 7-qubit code, the bits in 7-fold repetition codes, and
the encoder of a magic state. -/
noncomputable def steaneTable : MFTable where
  X := ECQ2
  Rb := MRb
  code := mfCode.restrict _
  N := mfN
  M := mfM
  xbit := (mfGadT Unit).xbit
  ec := (mfGadT Unit).ec
  gad := fun {W} _ _ => (mfGadT W).gad

/-- The gadgets of the table are those of the measurement-free tower of the 7-qubit code. -/
theorem steaneTable_gadget (W : Type) [Fintype W] [DecidableEq W] :
    steaneTable.gadget W = mfGadT W :=
  rfl

/-- The gadgets of the table are correct with at most one fault, the encoder of a magic state
without faults. -/
theorem steaneTable_correct {W : Type} [Fintype W] [DecidableEq W] (bit : W → Bool) :
    (steaneTable.gadget W).CorrectDF steaneTable.code.code bit (mfDomT bit) tFr 1 :=
  mfGadT_correctDF bit

/-- **The kit of the 7-qubit code** (Gottesman, Section 15.3.1, Figures 15.4, 15.5): the gadgets
of `steaneTable` tolerate one fault. -/
noncomputable def steaneKit : MFKit 1 where
  toMFTable := steaneTable
  m₀ := 15
  encN := mfM
  wf bit := mfGadT_wf bit
  correct bit := steaneTable_correct bit
  gad_mem hk l := mfGadT_gad_mem_dom hk l
  ec_mem bit w l := mfGadT_ec_mem_dom bit w l
  gad_notMem hk hf l h := hf ((mfGadT_gad_mem_tFr_iff hk l).1 h).1
  gad_unique {W _ _ k} hk l l' h h' := by
    obtain ⟨a, rfl⟩ := hk
    have ha : prepT a ∈ mfDomT (fun _ : W => false) := prepT_mem_mfDomT rfl
    exact ((mfGadT_gad_mem_tFr_iff ha l).1 h).2.trans ((mfGadT_gad_mem_tFr_iff ha l').1 h').2.symm
  gad_encN {W _ _ k} hk := by
    obtain ⟨a, rfl⟩ := hk
    have ha : prepT a ∈ mfDomT (fun _ : W => false) := prepT_mem_mfDomT rfl
    refine ⟨Icc 1 mfM, ((Nat.card_Icc 1 mfM).trans (Nat.add_sub_cancel mfM 1)).le,
      fun l hl h => mem_Icc.2 ⟨?_, hl⟩⟩
    exact Nat.one_le_iff_ne_zero.2 fun h0 => h ((mfGadT_gad_mem_tFr_iff ha l).2 ⟨⟨a, rfl⟩, h0⟩)
  ec_notMem b w l := mfGadT_ec_notMem_tFr b w l
  card_supp_gad hk l := card_supp_gadT_le hk l
  card_supp_ec b l := card_supp_ec_le (W := Unit) b l

/-- **The readout of a block of the 7-qubit code can be decoded** (Gottesman, Section 15.3.1): the
kit applies to circuits with an ideal final readout of all wires. -/
theorem steaneKit_read : steaneKit.code.Read false :=
  mfCode.reads false trivial

/-- The constant of the level reduction of the kit of the 7-qubit code. -/
theorem steaneKit_thrC (m : ℕ) : steaneKit.thrC m = MFGad.thrC m := by
  have hM : 112 ≤ mfM := Nat.le_add_left 112 _
  have h : steaneKit.exSize m = 2 * max m 15 * mfN + (mfM + 1) := by
    have hw : steaneKit.wires m = max m 15 := max_eq_left (le_max_right m 15)
    rw [MFKit.exSize, hw]
    exact max_eq_right ((show 1 + 1 ≤ mfM + 1 by omega).trans (Nat.le_add_left _ _))
  rw [MFKit.thrC, h, MFGad.thrC]

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The tower of compilations of a circuit with magic states** with the gadgets of the 7-qubit
code: the tower of the kit `steaneKit`. -/
noncomputable abbrev towerT (L : LvlT Out) : ℕ → LvlT Out :=
  steaneKit.tower L

/-- **`l` levels of the measurement-free tower with noisy encoded magic states** (Gottesman,
Section 15.3.1, pp. 290–291, with Section 13.5 and Theorems 10.4, 14.6, 14.7; restricted to
distance 3, phase gates controlled by at most one bit, and an ideal final readout): for a
circuit of `CNOT`, `H`, powers of the phase gate, gates on bits, copies, Pauli and phase gates
controlled by bits, preparations of `|0⟩` and of the magic state `T|+⟩`, acting on at most `m`
wires at a time, adversarial noise of rate `p` with `C p ≤ 1 / 2` on the level `l` of its
tower (block-local CP faults on every location, the other locations ideal up to operators
diagonal in the data they read) is such noise on the circuit, with the rate `(2 M + 3) p` at
the preparations of magic states and `(C p) ^ (2 ^ l) / C` at every other location, where
`C = C(A, 2)`, `A = 2 max(m, 15) N + M + 1`: an encoded magic state is made by encoders that
are not fault tolerant, level by level, with an error rate linear in `p` at every level. -/
theorem exists_advNoise_zero_towerT (L : LvlT Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ m)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p ≤
      1 / 2) (l : ℕ)
    (ν : AdvNoise (towerT L l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    ∃ ν₀ : AdvNoise L.Ws.noisy I, ν₀.out = ν.out ∧
      ∀ j, ν₀.rate j ≤ if L.isT j = true then (2 * ((mfGadT L.W).M : ℝ) + 3) * p
        else 1 / (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) *
          ((((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p) ^
            2 ^ l := by
  have h := steaneKit.exists_advNoise_zero_tower le_rfl
    (steaneKit.readsOn_of_read steaneKit_read L.Ws) (fun j => (hm j).trans (le_max_left _ _)) hp0
    (by rw [steaneKit_thrC]; exact hp) l ν hν
  rw [steaneKit_thrC] at h
  exact h

/-- **The accuracy of the level `l` of the measurement-free tower with noisy encoded magic
states** (Gottesman, Section 15.3.1, pp. 290–291; magic states not distilled): under noise of
rate `p` with `C p ≤ 1 / 2`, the outcome distribution is within
`T (2 M + 3) p + (n + 2) (C p) ^ (2 ^ l) / C` of the ideal one, `T` the number of preparations
of magic states of the circuit. -/
theorem statDist_towerT_le (L : LvlT Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ m)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p ≤
      1 / 2) (l : ℕ)
    (ν : AdvNoise (towerT L l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    statDist ν.out L.Ws.circuit.ideal ≤
      (#(univ.filter fun j => L.isT j = true) : ℝ) * ((2 * ((mfGadT L.W).M : ℝ) + 3) * p) +
        (L.n + 2 : ℝ) *
          (1 / (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) *
            ((((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p) ^
              2 ^ l) := by
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_towerT L hm hp0 hp l ν hν
  rw [← hout]
  set C := (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ)
  set a := (2 * ((mfGadT L.W).M : ℝ) + 3) * p
  set b := 1 / C * (C * p) ^ 2 ^ l
  have hb : 0 ≤ b := by positivity
  have hcard : (#(univ.filter fun j => ¬ L.isT j = true) : ℝ) ≤ L.n + 2 := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  calc statDist ν₀.out L.Ws.circuit.ideal ≤ ∑ j, ν₀.rate j := ν₀.statDist_out_ideal_le_sum_rate
    _ ≤ ∑ j, if L.isT j = true then a else b := sum_le_sum fun j _ => hrate j
    _ = #(univ.filter fun j => L.isT j = true) * a +
          #(univ.filter fun j => ¬ L.isT j = true) * b := by
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ #(univ.filter fun j => L.isT j = true) * a + (L.n + 2) * b := by gcongr

/-- **The two rates below `l` levels of the measurement-free tower** under noise of rate
`p`: `(2 M + 3) p` for the preparations of magic states (`true`) and `(C p) ^ (2 ^ l) / C`
for the other locations (`false`), `C = thrC m`. -/
noncomputable abbrev towerRate (m : ℕ) (p : ℝ) (l : ℕ) : Bool → ℝ :=
  steaneKit.rate m p l

/-- Two conditions for a rate to be at most the threshold rate of the kit of the 7-qubit code. -/
theorem le_steaneKit_threshold {m : ℕ} {p : ℝ} (hp : (thrC m : ℝ) * p ≤ 1 / 2)
    (hpT : 420 * (2 * (mfM : ℝ) + 3) * p ≤ 1) : p ≤ steaneKit.threshold m :=
  steaneKit.le_threshold_iff.2 ⟨by rwa [steaneKit_thrC], hpT⟩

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
        (X.n + 2 : ℝ) * (dStep^[k] (towerRate m p l)) false :=
  steaneKit.statDist_dist_le le_rfl X (steaneKit.readsOn_of_read steaneKit_read _)
    (fun j => (hm j).trans (le_max_left _ _)) hp0 (by rwa [steaneKit_thrC]) k l ν hν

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
      (∀ x, ν.rate x ≤ p) → statDist ν.out X.Ws.circuit.ideal ≤ ε :=
  steaneKit.exists_statDist_le le_rfl X (steaneKit.readsOn_of_read steaneKit_read _)
    (fun j => (hm j).trans (le_max_left _ _)) I hp0 (le_steaneKit_threshold hp hpT) hε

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
  exact steaneKit.exists_statDist_le le_rfl X.comp (steaneKit.readsOn_of_read steaneKit_read _)
    (X.card_supp_comp_le hm) I hp0 (le_steaneKit_threshold hp hpT) hε

end MFGad

end HilbertMB
