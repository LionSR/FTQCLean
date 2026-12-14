/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagWeightFive

/-!
# Two interleaved flags: a `2`-flag gadget for checks of weight five and six

The two-ancilla circuit of Chao and Reichardt is not a `2`-flag gadget for five or more gates
(`FTQCLean.FT.FlagWeightFive`). With two flag qubits it is, for five and six gates: the syndrome
ancilla controls the gates `0, …, w - 1`; flag `0` is the target of `CNOT`s from the syndrome
ancilla after gates `0` and `w - 3`, flag `1` after gates `1` and `w - 2` (the two flags
interleave). A computer search over all placements of two flags around six gates (not part of
the proof) finds this schedule as the only one that works.

## The model

`TwoFlagFaults w`: Pauli faults after every controlled gate (syndrome-ancilla part and data
part), after each of the four flag gates (syndrome-ancilla part and flag part), preparation
faults and outcome flips. An `X` fault on the syndrome ancilla after gate `k` (or after a flag
gate in slot `k`) spreads to the controlled Paulis of the gates after `k` and flips the flags
with exactly one flag gate after it. `FlagCircuit.twoFlagGadget` is the resulting flag gadget,
with flag values `Fin 2 → F2`.

## Main statements

* `PauliFrame.TwoFlag.core_two`: the finite core, checked by `decide` for five and six gates.
* `PauliFrame.FlagCircuit.twoFlagGadget_isTFlag`: for five or six gates the circuit with two
  interleaved flags is a `2`-flag gadget, with the exact data errors of the flagged faults as
  flagged errors (`FlagCircuit.twoFlagErrors`).

Source: flag circuits with several flag qubits for `t ≥ 2`: C. Chamberland, M. E. Beverland,
*Flag fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53 (2018),
arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace TwoFlag

/-- The slot of flag gate `c`: the flag gates sit after gates `0`, `1`, `w - 3`, `w - 2`. -/
def cslot (w : ℕ) (c : Fin 4) : ℕ := ![0, 1, w - 3, w - 2] c

/-- The flag qubit of flag gate `c`: flag `0` for gates `0, 2`, flag `1` for gates `1, 3`. -/
def cflag (c : Fin 4) : Fin 2 := ![0, 1, 0, 1] c

/-- The slot of the closing flag gate of flag `j`. -/
def closeSlot (w : ℕ) (j : Fin 2) : ℕ := w - 3 + j.val

/-- The hook pattern of the ancilla `X` faults `kx` after the controlled gates and `cA` after the
flag gates. -/
def hookPatOf (w : ℕ) (kx : Fin w → F2) (cA : Fin 4 → F2) : Fin w → F2 :=
  ∑ k : Fin w, kx k • tailPat w k + ∑ c : Fin 4, cA c • tailPat w (cslot w c)

/-- The flags of the ancilla `X` faults, the flag-qubit `X` faults `cF` after the flag gates and
the preparation and outcome faults of the flags. -/
def flagOf (w : ℕ) (kx : Fin w → F2) (cA cF : Fin 4 → F2) (pF fF : Fin 2 → F2) : Fin 2 → F2 :=
  fun j => pF j + fF j + ∑ c : Fin 4, (if cflag c = j then cF c else 0) +
    ∑ k : Fin w, (if j.val < k.val ∧ k.val ≤ closeSlot w j then kx k else 0) +
    ∑ c : Fin 4, (if j.val ≤ cslot w c ∧ cslot w c < closeSlot w j then cA c else 0)

/-- The number of faulty flag gates. -/
def nzc (cA cF : Fin 4 → F2) : ℕ := (univ.filter fun c => cA c ≠ 0 ∨ cF c ≠ 0).card

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most two locations.
/-- **Combinatorial core** for two faults on five or six gates with two interleaved flags: when
the flags stay trivial, the hook pattern is, up to the measured Pauli, supported on the faulty
gates and at most as many other gates as there are faults off the gates. -/
theorem core_two (w : ℕ) (hw : w = 5 ∨ w = 6) : ∀ S : Finset (Fin w), S.card ≤ 2 →
    ∀ kx : Fin w → F2, (∀ k, kx k ≠ 0 → k ∈ S) →
    ∀ cA cF : Fin 4 → F2, S.card + nzc cA cF ≤ 2 →
    ∀ pF fF : Fin 2 → F2, S.card + nzc cA cF + hammingNorm pF + hammingNorm fF ≤ 2 →
    flagOf w kx cA cF pF fF = 0 →
    ∃ a : F2, ((univ.filter fun k => hookPatOf w kx cA k + a ≠ 0) \ S).card ≤
      nzc cA cF + hammingNorm pF + hammingNorm fF := by
  rcases hw with rfl | rfl <;> decide +kernel

theorem hookPatOf_zero (w : ℕ) : hookPatOf w 0 0 = 0 := by
  simp [hookPatOf]

theorem flagOf_zero (w : ℕ) : flagOf w 0 0 0 0 0 = 0 := by
  funext j
  simp [flagOf]

end TwoFlag

/-- The faults of one measurement with two interleaved flags: the nontrivial components of the
preparations, Pauli faults after every controlled gate (ancilla part and data part) and after the
four flag gates (syndrome-ancilla part and flag part), and flips of the three outcomes. -/
structure TwoFlagFaults (w : ℕ) where
  /-- `Z` fault on the syndrome ancilla after its preparation in `|+⟩`. -/
  prepA : F2
  /-- `X` faults on the flag qubits after their preparation in `|0⟩`. -/
  prepF : Fin 2 → F2
  /-- Syndrome-ancilla part of the fault after controlled gate `k`. -/
  gateA : Symp (Fin w) F2
  /-- Data part of the fault after controlled gate `k`. -/
  gateData : Symp (Fin w) F2
  /-- Syndrome-ancilla part of the fault after flag gate `c`. -/
  cnotA : Symp (Fin 4) F2
  /-- Flag part of the fault after flag gate `c`. -/
  cnotF : Symp (Fin 4) F2
  /-- Flip of the syndrome outcome. -/
  flipA : F2
  /-- Flips of the flag outcomes. -/
  flipF : Fin 2 → F2

namespace TwoFlagFaults

variable {w : ℕ}

/-- The number of faulty locations. -/
def count (φ : TwoFlagFaults w) : ℕ :=
  hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF + hammingNorm φ.flipF +
    (Symp.support φ.gateA ∪ Symp.support φ.gateData).card +
    (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card

/-- The two flag outcomes relative to the ideal ones. -/
def flag (φ : TwoFlagFaults w) : Fin 2 → F2 :=
  TwoFlag.flagOf w (Symp.x φ.gateA) (Symp.x φ.cnotA) (Symp.x φ.cnotF) φ.prepF φ.flipF

/-- The hook pattern: gate `j` copies its Pauli to the data once for every `X` fault on the
syndrome ancilla before it. -/
def hookPat (φ : TwoFlagFaults w) : Fin w → F2 :=
  TwoFlag.hookPatOf w (Symp.x φ.gateA) (Symp.x φ.cnotA)

theorem eq_zero_of_count {φ : TwoFlagFaults w} (h : φ.count = 0) :
    φ.prepA = 0 ∧ φ.prepF = 0 ∧ φ.flipA = 0 ∧ φ.flipF = 0 ∧ φ.gateA = 0 ∧ φ.gateData = 0 ∧
      φ.cnotA = 0 ∧ φ.cnotF = 0 := by
  unfold count at h
  have h0 := hammingNorm_eq_zero.1 (show hammingNorm ![φ.prepA, φ.flipA] = 0 by omega)
  have hg : (Symp.support φ.gateA ∪ Symp.support φ.gateData) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  have hc : (Symp.support φ.cnotA ∪ Symp.support φ.cnotF) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  rw [Finset.union_eq_empty] at hg hc
  exact ⟨by simpa using congrFun h0 0, hammingNorm_eq_zero.1 (by omega),
    by simpa using congrFun h0 1, hammingNorm_eq_zero.1 (by omega),
    Symp.support_eq_empty.1 hg.1, Symp.support_eq_empty.1 hg.2,
    Symp.support_eq_empty.1 hc.1, Symp.support_eq_empty.1 hc.2⟩

/-- The location count of the four flag gates bounds the faults on them. -/
theorem nzc_le (φ : TwoFlagFaults w) :
    TwoFlag.nzc (Symp.x φ.cnotA) (Symp.x φ.cnotF) ≤
      (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := by
  refine Finset.card_le_card fun c hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases hc with h | h
  · exact Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl h))
  · exact Finset.mem_union_right _ (Symp.mem_support.2 (Or.inl h))

end TwoFlagFaults

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : FlagCircuit ι w)

/-- The data frame after the circuit with two interleaved flags. -/
def twoFlagOut (e : Symp ι F2) (φ : TwoFlagFaults w) : Symp ι F2 :=
  e + push C.pos (mask φ.hookPat C.ctrl + φ.gateData)

/-- The syndrome bit relative to the ideal outcome: the commutation bit of the incoming frame,
every `Z` fault on the syndrome ancilla, a `Z` fault on a flag qubit between its two flag gates
(copied back to the syndrome ancilla) and the outcome flip. -/
def twoFlagBit (e : Symp ι F2) (φ : TwoFlagFaults w) : F2 :=
  Symp.form e C.pauli + φ.prepA + ∑ k, Symp.z φ.gateA k + ∑ c, Symp.z φ.cnotA c +
    Symp.z φ.cnotF 0 + Symp.z φ.cnotF 1 + φ.flipA

/-- The measurement with two interleaved flags as a flag gadget: the syndrome ancilla controls
the gates `0, …, w - 1`; flag `0` is the target of `CNOT`s after gates `0` and `w - 3`, flag `1`
after gates `1` and `w - 2`. -/
def twoFlagGadget : FlagGadget ι (TwoFlagFaults w) (Fin 2 → F2) where
  out := C.twoFlagOut
  bit := C.twoFlagBit
  flag := TwoFlagFaults.flag
  faults := TwoFlagFaults.count

/-- The data errors left by the faults with `v` faulty locations and flags `c`. -/
def twoFlagErrors : (Fin 2 → F2) → ℕ → Set (Symp ι F2) :=
  fun c v => {h | ∃ φ : TwoFlagFaults w, φ.count = v ∧ φ.flag = c ∧
    h = push C.pos (mask φ.hookPat C.ctrl + φ.gateData)}

/-- **Two interleaved flags make a `2`-flag gadget for five or six gates.** -/
theorem twoFlagGadget_isTFlag (hw : w = 5 ∨ w = 6) :
    C.twoFlagGadget.IsTFlag C.pauli 2 C.twoFlagErrors where
  zero e φ h0 := by
    obtain ⟨hpA, hpF, hfA, hfF, hgA, hgD, hcA, hcF⟩ := TwoFlagFaults.eq_zero_of_count h0
    refine ⟨⟨0, ?_⟩, ?_, ?_⟩
    · change C.twoFlagOut e φ = _
      simp [twoFlagOut, TwoFlagFaults.hookPat, hgA, hgD, hcA, TwoFlag.hookPatOf_zero, mask]
    · change C.twoFlagBit e φ = _
      simp [twoFlagBit, hpA, hgA, hcA, hcF, hfA]
    · change TwoFlagFaults.flag φ = _
      simp [TwoFlagFaults.flag, hpF, hgA, hcA, hcF, hfF, TwoFlag.flagOf_zero]
  unflagged e φ h2 hfl := by
    change TwoFlagFaults.flag φ = 0 at hfl
    change φ.count ≤ 2 at h2
    set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
    have hcount : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
        hammingNorm φ.flipF + S.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
    have h3 := TwoFlagFaults.nzc_le φ
    have hkx : ∀ k, Symp.x φ.gateA k ≠ 0 → k ∈ S := fun k hk =>
      Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl hk))
    obtain ⟨a, ha⟩ := TwoFlag.core_two w hw S (by omega) (Symp.x φ.gateA) hkx (Symp.x φ.cnotA)
      (Symp.x φ.cnotF) (by omega) φ.prepF φ.flipF (by omega) hfl
    refine ⟨a, push C.pos (mask (φ.hookPat + fun _ => a) C.ctrl + φ.gateData), ?_, ?_⟩
    · refine (weight_push_le _ _).trans ?_
      have hsub := support_mask_add_subset (φ.hookPat + fun _ => a) C.ctrl φ.gateData
      have hgD : Symp.support φ.gateData ⊆ S := Finset.subset_union_right
      have hsub' : Symp.support (mask (φ.hookPat + fun _ => a) C.ctrl + φ.gateData) ⊆
          ((univ.filter fun k => TwoFlag.hookPatOf w (Symp.x φ.gateA) (Symp.x φ.cnotA) k + a ≠
            0) \ S) ∪ S := by
        intro k hk
        rcases Finset.mem_union.1 (hsub hk) with h | h
        · by_cases hkS : k ∈ S
          · exact Finset.mem_union_right _ hkS
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hkS⟩)
        · exact Finset.mem_union_right _ (hgD h)
      have := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
      change Symp.weight _ ≤ φ.count
      unfold Symp.weight
      omega
    · change C.twoFlagOut e φ = _
      rw [twoFlagOut, mask_add_left, mask_const, pauli, map_add, map_add, map_add, map_smul]
      f2_abel
  flagged e φ _ hfl := ⟨0, push C.pos (mask φ.hookPat C.ctrl + φ.gateData),
    ⟨φ, rfl, rfl, rfl⟩, by rw [zero_smul, add_zero]; rfl⟩

end FlagCircuit

end PauliFrame
