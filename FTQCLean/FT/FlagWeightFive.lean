/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagWeightFour

/-!
# Five gates: the two-ancilla flag circuit does not tolerate two faults

`FTQCLean.FT.FlagWeightFour` shows that the two-ancilla flag circuit of Chao and Reichardt is a
`t`-flag gadget for every `t` on checks of weight at most four. This file shows that the bound
on the weight is sharp: on a check of weight five the circuit is not a `t`-flag gadget for any
`t ≥ 2`, whatever sets of flagged errors are allowed (`FlagCircuit.not_isTFlag_of_five`).

The two faults (`FlagCircuit.badFaults`): an `X` fault on the syndrome ancilla after controlled
gate `1`, together with a data fault on the qubit of gate `1` that is neither trivial nor the
controlled Pauli there (one location), and an `X` fault on the syndrome ancilla after gate `3`.
Both ancilla faults lie between the two flag gates, so their effects on the flag cancel. The
hooks cover gates `2` and `3`; with the data fault the error is supported on gates `1, 2, 3`,
and up to the check on gates `0, 1, 4`: weight three in both cases.

So checks of weight five or more need more flag qubits or another schedule to tolerate two faults,
as in C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.

## Main statements

* `PauliFrame.weight_push_of_injective`: transport along an injective map keeps the weight.
* `PauliFrame.FlagCircuit.not_isTFlag_of_five`: five gates are not a `t`-flag gadget, `t ≥ 2`.
-/

open Finset

namespace PauliFrame

theorem x_push_of_injective {κ ι : Type*} [Fintype κ] [DecidableEq ι] {pos : κ → ι}
    (hpos : Function.Injective pos) (v : Symp κ F2) (k : κ) :
    Symp.x (push pos v) (pos k) = Symp.x v k := by
  rw [x_push, Finset.sum_eq_single_of_mem k (by simp) fun j hj hjk =>
    absurd (hpos (Finset.mem_filter.1 hj).2) hjk]

theorem z_push_of_injective {κ ι : Type*} [Fintype κ] [DecidableEq ι] {pos : κ → ι}
    (hpos : Function.Injective pos) (v : Symp κ F2) (k : κ) :
    Symp.z (push pos v) (pos k) = Symp.z v k := by
  rw [z_push, Finset.sum_eq_single_of_mem k (by simp) fun j hj hjk =>
    absurd (hpos (Finset.mem_filter.1 hj).2) hjk]

theorem weight_push_of_injective {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {pos : κ → ι} (hpos : Function.Injective pos) (v : Symp κ F2) :
    Symp.weight (push pos v) = Symp.weight v := by
  refine le_antisymm (weight_push_le pos v) ?_
  rw [Symp.weight, ← Finset.card_image_of_injective _ hpos]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
  have h1 := x_push_of_injective hpos v k
  have h2 := z_push_of_injective hpos v k
  simp only [Symp.x_apply, Symp.z_apply] at h1 h2
  rw [Symp.mem_support] at hk ⊢
  rwa [h1, h2]

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two faults that defeat five gates: an `X` fault on the syndrome ancilla after gate `1`
together with the data fault `ω c₁` on the qubit of gate `1` (one location), and an `X` fault on
the syndrome ancilla after gate `3`. -/
def badFaults (c : Symp (Fin 5) F2) : FlagFaults 5 where
  prepA := 0
  prepF := 0
  gateA := Symp.mk (fun k => if k = 1 ∨ k = 3 then 1 else 0) 0
  gateData := Symp.mk (Pi.single 1 (Symp.z c 1)) (Pi.single 1 (Symp.x c 1 + Symp.z c 1))
  cnotA := 0
  cnotF := 0
  flipA := 0
  flipF := 0

theorem badFaults_flag (c : Symp (Fin 5) F2) : (badFaults c).flag = 0 := by
  simp [FlagFaults.flag, badFaults, Fin.sum_univ_five, CharTwo.add_self_eq_zero]

theorem badFaults_count_le (c : Symp (Fin 5) F2) : (badFaults c).count ≤ 2 := by
  have hs : Symp.support (badFaults c).gateA ∪ Symp.support (badFaults c).gateData ⊆
      {1, 3} := by
    intro k hk
    fin_cases k <;> simp_all [badFaults]
  have := Finset.card_le_card hs
  simp only [FlagFaults.count, badFaults, Symp.support_zero, Finset.union_empty,
    Finset.card_empty, add_zero] at this ⊢
  have h0 : hammingNorm ![(0 : F2), 0, 0, 0] = 0 := by decide
  have h2 : (({1, 3} : Finset (Fin 5))).card = 2 := rfl
  omega

theorem hookPat_badFaults (c : Symp (Fin 5) F2) :
    hookPat (badFaults c) = fun k => if k = 2 ∨ k = 3 then 1 else 0 := by
  funext k
  fin_cases k <;> simp [hookPat, badFaults, tailPat, Fin.sum_univ_five, CharTwo.add_self_eq_zero]

theorem f2_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by decide +revert

theorem three_le_weight (c : Symp (Fin 5) F2) (hc : ∀ k, Symp.x c k ≠ 0 ∨ Symp.z c k ≠ 0)
    (a : F2) :
    3 ≤ Symp.weight (mask (hookPat (badFaults c)) c + (badFaults c).gateData + a • c) := by
  rw [hookPat_badFaults]
  have key : ∀ k : Fin 5, k ∈ (if a = 0 then {1, 2, 3} else {0, 1, 4} : Finset (Fin 5)) →
      k ∈ Symp.support (mask (fun k => if k = 2 ∨ k = 3 then 1 else 0) c +
        (badFaults c).gateData + a • c) := by
    intro k hk
    have k0 : ∀ p q : F2, p ≠ 0 ∨ q ≠ 0 → q ≠ 0 ∨ p + q ≠ 0 := by decide
    have k1 : ∀ p q : F2, p ≠ 0 ∨ q ≠ 0 → q + p ≠ 0 ∨ p + q + q ≠ 0 := by decide
    have e0 := k0 _ _ (hc 1)
    have e1 := k1 _ _ (hc 1)
    have h := hc k
    obtain rfl | rfl := f2_zero_or_one a
    all_goals fin_cases k <;> simp_all [mask, badFaults]
  refine le_trans ?_ (Finset.card_le_card key)
  obtain rfl | rfl := f2_zero_or_one a
  · exact le_of_eq (rfl : ({1, 2, 3} : Finset (Fin 5)).card = 3).symm
  · exact le_of_eq (rfl : ({0, 1, 4} : Finset (Fin 5)).card = 3).symm

/-- **Five gates do not tolerate two faults.** For a check of weight five (every controlled
Pauli nontrivial), the two-ancilla circuit is not a `t`-flag gadget for any `t ≥ 2`, whatever
the flagged errors: two faults leave the flag trivial and a data error of weight three up to the
check. -/
theorem not_isTFlag_of_five (C : FlagCircuit ι 5)
    (hc : ∀ k, Symp.x C.ctrl k ≠ 0 ∨ Symp.z C.ctrl k ≠ 0) {t : ℕ} (ht : 2 ≤ t)
    (H : F2 → ℕ → Set (Symp ι F2)) : ¬ C.flagGadget.IsTFlag C.pauli t H := by
  intro hG
  obtain ⟨a, g, hg, hout⟩ := hG.unflagged 0 (badFaults C.ctrl)
    ((badFaults_count_le _).trans ht) (badFaults_flag _)
  have hcount := badFaults_count_le C.ctrl
  change Symp.weight g ≤ (badFaults C.ctrl).count at hg
  change C.dataOut 0 (badFaults C.ctrl) = 0 + a • C.pauli + g at hout
  have hg' : g = push C.pos (mask (hookPat (badFaults C.ctrl)) C.ctrl +
      (badFaults C.ctrl).gateData + a • C.ctrl) := by
    have h1 : push C.pos (mask (hookPat (badFaults C.ctrl)) C.ctrl +
        (badFaults C.ctrl).gateData) = a • C.pauli + g := by
      simpa [dataOut] using hout
    rw [map_add, map_smul, h1, ← pauli]
    f2_abel
  have h3 := three_le_weight C.ctrl hc a
  rw [hg', weight_push_of_injective C.pos_injective] at hg
  omega

end FlagCircuit

end PauliFrame
