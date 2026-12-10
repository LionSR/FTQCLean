/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagWeightFive

/-!
# Measurement circuits with several flag qubits

A *flag schedule* on `w` gates places `nc` flag gates (`CNOT`s from the syndrome ancilla to one
of `nf` flag qubits) in the slots between the controlled gates: flag gate `c` sits in slot
`slot c` (right after controlled gate `slot c`) and targets flag `fl c`; the flag gates are
applied in the order of their indices, so several of them may share a slot. Flag `j` is opened
by flag gate `openC j` in slot `openS j` and closed by flag gate `closeC j` in slot `closeS j`;
each flag has exactly these two flag gates.

An `X` fault on the syndrome ancilla after controlled gate `k` spreads to the controlled Paulis
of the gates after `k` and flips the flags `j` with `openS j < k ≤ closeS j`; after flag gate
`c` it spreads to the gates after slot `slot c` and flips the flags with
`openC j ≤ c < closeC j`. An `X` fault on a flag qubit flips it; a `Z` fault on flag `j` after
its opening gate is copied back to the syndrome ancilla by the closing gate.

## Main statements

* `PauliFrame.FlagSchedule.Core`: the finite statement on fault configurations of at most `t`
  locations that makes the circuit a `t`-flag gadget; for a concrete schedule it is checked by
  `decide`.
* `PauliFrame.FlagCircuit.schedGadget_isTFlag`: the circuit of a schedule satisfying `Core t` is
  a `t`-flag gadget, with the exact data errors of the flagged faults as flagged errors.
* `PauliFrame.threeFlagEight_core`: three flags on eight gates, for two faults.
* `PauliFrame.threeFlagSix_core`: three flags on six gates, for three faults.

Source: flag circuits with several flag qubits: C. Chamberland, M. E. Beverland, *Flag
fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53 (2018),
arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

/-- A placement of `nc` flag gates on `nf` flag qubits between `w` controlled gates. -/
structure FlagSchedule (w nf nc : ℕ) where
  /-- The slot of flag gate `c`: right after controlled gate `slot c`. -/
  slot : Fin nc → ℕ
  /-- The flag qubit targeted by flag gate `c`. -/
  fl : Fin nc → Fin nf
  /-- The opening slot of flag `j`. -/
  openS : Fin nf → ℕ
  /-- The closing slot of flag `j`. -/
  closeS : Fin nf → ℕ
  /-- The index of the opening flag gate of flag `j`. -/
  openC : Fin nf → ℕ
  /-- The index of the closing flag gate of flag `j`. -/
  closeC : Fin nf → ℕ

namespace FlagSchedule

variable {w nf nc : ℕ} (σ : FlagSchedule w nf nc)

/-- The hook pattern of the ancilla `X` faults `kx` after the controlled gates and `cA` after the
flag gates. -/
def hookPatOf (kx : Fin w → F2) (cA : Fin nc → F2) : Fin w → F2 :=
  ∑ k : Fin w, kx k • tailPat w k + ∑ c : Fin nc, cA c • tailPat w (σ.slot c)

/-- The flags of the ancilla `X` faults, the flag-qubit `X` faults `cF` after the flag gates and
the preparation and outcome faults of the flags. -/
def flagOf (kx : Fin w → F2) (cA cF : Fin nc → F2) (pF fF : Fin nf → F2) : Fin nf → F2 :=
  fun j => pF j + fF j + ∑ c : Fin nc, (if σ.fl c = j then cF c else 0) +
    ∑ k : Fin w, (if σ.openS j < k.val ∧ k.val ≤ σ.closeS j then kx k else 0) +
    ∑ c : Fin nc, (if σ.openC j ≤ c.val ∧ c.val < σ.closeC j then cA c else 0)

/-- The number of faulty flag gates. -/
def nzc (cA cF : Fin nc → F2) : ℕ := (univ.filter fun c => cA c ≠ 0 ∨ cF c ≠ 0).card

/-- The indicator of a set of positions. -/
def ind {α : Type*} [DecidableEq α] (T : Finset α) : α → F2 := fun k => if k ∈ T then 1 else 0

/-- The finite core for the faulty gates `S`. -/
def CoreAt (t : ℕ) (S : Finset (Fin w)) : Prop :=
  ∀ T ∈ S.powerset,
    ∀ R : Finset (Fin nc), S.card + R.card ≤ t →
    ∀ P Q : Finset (Fin nf), S.card + R.card + P.card + Q.card ≤ t →
    ∀ A ∈ R.powerset, ∀ B ∈ R.powerset, A ∪ B = R →
    σ.flagOf (ind T) (ind A) (ind B) (ind P) (ind Q) = 0 →
    ∃ a : F2, ((univ.filter fun k => σ.hookPatOf (ind T) (ind A) k + a ≠ 0) \ S).card ≤
      R.card + P.card + Q.card

/-- **The finite core** for `t` faults: when the flags stay trivial, the hook pattern is, up to
the measured Pauli, supported on the faulty gates `S` and at most as many other gates as there
are faults off the gates. The faults are given by their supports: ancilla `X` faults after the
gates `T ⊆ S`, ancilla `X` faults `A` and flag `X` faults `B` after the flag gates, flag
preparation faults `P` and flag outcome flips `Q`. -/
def Core (t : ℕ) : Prop :=
  ∀ S : Finset (Fin w), S.card ≤ t → σ.CoreAt t S

theorem ind_support {α : Type*} [Fintype α] [DecidableEq α] (f : α → F2) :
    ind (univ.filter fun k => f k ≠ 0) = f := by
  funext k
  obtain h | h := FlagCircuit.f2_zero_or_one (f k) <;> simp [ind, h]

theorem nzc_eq (cA cF : Fin nc → F2) :
    nzc cA cF = ((univ.filter fun c => cA c ≠ 0) ∪ univ.filter fun c => cF c ≠ 0).card := by
  rw [nzc, Finset.filter_or]

/-- The core in terms of fault functions. -/
theorem Core.apply {t : ℕ} (hσ : σ.Core t) (S : Finset (Fin w)) (hS : S.card ≤ t)
    (kx : Fin w → F2) (hkx : ∀ k, kx k ≠ 0 → k ∈ S) (cA cF : Fin nc → F2)
    (h1 : S.card + nzc cA cF ≤ t) (pF fF : Fin nf → F2)
    (h2 : S.card + nzc cA cF + hammingNorm pF + hammingNorm fF ≤ t)
    (hfl : σ.flagOf kx cA cF pF fF = 0) :
    ∃ a : F2, ((univ.filter fun k => σ.hookPatOf kx cA k + a ≠ 0) \ S).card ≤
      nzc cA cF + hammingNorm pF + hammingNorm fF := by
  rw [nzc_eq] at h1 h2 ⊢
  have := hσ S hS (univ.filter fun k => kx k ≠ 0)
    (Finset.mem_powerset.2 fun k hk => hkx k (Finset.mem_filter.1 hk).2) _ h1
    (univ.filter fun k => pF k ≠ 0) (univ.filter fun k => fF k ≠ 0) h2
    (univ.filter fun c => cA c ≠ 0) (Finset.mem_powerset.2 Finset.subset_union_left)
    (univ.filter fun c => cF c ≠ 0) (Finset.mem_powerset.2 Finset.subset_union_right) rfl
  simp only [ind_support] at this
  exact this hfl

theorem hookPatOf_zero : σ.hookPatOf 0 0 = 0 := by
  simp [hookPatOf]

theorem flagOf_zero : σ.flagOf 0 0 0 0 0 = 0 := by
  funext j
  simp [flagOf]

end FlagSchedule

/-- The faults of one measurement with `nf` flags and `nc` flag gates: the nontrivial components
of the preparations, Pauli faults after every controlled gate (ancilla part and data part) and
after every flag gate (syndrome-ancilla part and flag part), and flips of the outcomes. -/
structure SchedFaults (w nf nc : ℕ) where
  /-- `Z` fault on the syndrome ancilla after its preparation in `|+⟩`. -/
  prepA : F2
  /-- `X` faults on the flag qubits after their preparation in `|0⟩`. -/
  prepF : Fin nf → F2
  /-- Syndrome-ancilla part of the fault after controlled gate `k`. -/
  gateA : Symp (Fin w) F2
  /-- Data part of the fault after controlled gate `k`. -/
  gateData : Symp (Fin w) F2
  /-- Syndrome-ancilla part of the fault after flag gate `c`. -/
  cnotA : Symp (Fin nc) F2
  /-- Flag part of the fault after flag gate `c`. -/
  cnotF : Symp (Fin nc) F2
  /-- Flip of the syndrome outcome. -/
  flipA : F2
  /-- Flips of the flag outcomes. -/
  flipF : Fin nf → F2

namespace SchedFaults

variable {w nf nc : ℕ}

/-- The number of faulty locations. -/
def count (φ : SchedFaults w nf nc) : ℕ :=
  hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF + hammingNorm φ.flipF +
    (Symp.support φ.gateA ∪ Symp.support φ.gateData).card +
    (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card

theorem eq_zero_of_count {φ : SchedFaults w nf nc} (h : φ.count = 0) :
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

/-- The location count of the flag gates bounds the faults on them. -/
theorem nzc_le (φ : SchedFaults w nf nc) :
    FlagSchedule.nzc (Symp.x φ.cnotA) (Symp.x φ.cnotF) ≤
      (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := by
  refine Finset.card_le_card fun c hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases hc with h | h
  · exact Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl h))
  · exact Finset.mem_union_right _ (Symp.mem_support.2 (Or.inl h))

end SchedFaults

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w nf nc : ℕ} (C : FlagCircuit ι w)
  (σ : FlagSchedule w nf nc)

/-- The flags of a fault configuration. -/
def schedFlag (φ : SchedFaults w nf nc) : Fin nf → F2 :=
  σ.flagOf (Symp.x φ.gateA) (Symp.x φ.cnotA) (Symp.x φ.cnotF) φ.prepF φ.flipF

/-- The hook pattern of a fault configuration. -/
def schedHook (φ : SchedFaults w nf nc) : Fin w → F2 :=
  σ.hookPatOf (Symp.x φ.gateA) (Symp.x φ.cnotA)

/-- The syndrome bit relative to the ideal outcome: the commutation bit of the incoming frame,
every `Z` fault on the syndrome ancilla, `Z` faults on the flag qubits after their opening gates
(copied back to the syndrome ancilla) and the outcome flip. -/
def schedBit (e : Symp ι F2) (φ : SchedFaults w nf nc) : F2 :=
  Symp.form e C.pauli + φ.prepA + ∑ k, Symp.z φ.gateA k + ∑ c, Symp.z φ.cnotA c +
    ∑ c, (if c.val = σ.openC (σ.fl c) then Symp.z φ.cnotF c else 0) + φ.flipA

/-- The measurement with the flags of a schedule as a flag gadget. -/
def schedGadget : FlagGadget ι (SchedFaults w nf nc) (Fin nf → F2) where
  out e φ := e + push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData)
  bit := C.schedBit σ
  flag := schedFlag σ
  faults := SchedFaults.count

/-- The data errors left by the faults with `v` faulty locations and flags `c`. -/
def schedErrors : (Fin nf → F2) → ℕ → Set (Symp ι F2) :=
  fun c v => {h | ∃ φ : SchedFaults w nf nc, φ.count = v ∧ schedFlag σ φ = c ∧
    h = push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData)}

/-- **A flag schedule satisfying the finite core for `t` faults gives a `t`-flag gadget.** -/
theorem schedGadget_isTFlag {t : ℕ} (hσ : σ.Core t) :
    (C.schedGadget σ).IsTFlag C.pauli t (C.schedErrors σ) where
  zero e φ h0 := by
    obtain ⟨hpA, hpF, hfA, hfF, hgA, hgD, hcA, hcF⟩ := SchedFaults.eq_zero_of_count h0
    refine ⟨⟨0, ?_⟩, ?_, ?_⟩
    · change e + push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData) = _
      simp [schedHook, hgA, hgD, hcA, σ.hookPatOf_zero, mask]
    · change C.schedBit σ e φ = _
      simp [schedBit, hpA, hgA, hcA, hcF, hfA]
    · change schedFlag σ φ = _
      simp [schedFlag, hpF, hgA, hcA, hcF, hfF, σ.flagOf_zero]
  unflagged e φ h2 hfl := by
    change schedFlag σ φ = 0 at hfl
    change φ.count ≤ t at h2
    set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
    have hcount : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
        hammingNorm φ.flipF + S.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
    have h3 := SchedFaults.nzc_le φ
    have hkx : ∀ k, Symp.x φ.gateA k ≠ 0 → k ∈ S := fun k hk =>
      Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl hk))
    obtain ⟨a, ha⟩ := FlagSchedule.Core.apply σ hσ S (by omega) (Symp.x φ.gateA) hkx
      (Symp.x φ.cnotA)
      (Symp.x φ.cnotF) (by omega) φ.prepF φ.flipF (by omega) hfl
    refine ⟨a, push C.pos (mask (schedHook σ φ + fun _ => a) C.ctrl + φ.gateData), ?_, ?_⟩
    · refine (weight_push_le _ _).trans ?_
      have hsub := support_mask_add_subset (schedHook σ φ + fun _ => a) C.ctrl φ.gateData
      have hgD : Symp.support φ.gateData ⊆ S := Finset.subset_union_right
      have hsub' : Symp.support (mask (schedHook σ φ + fun _ => a) C.ctrl + φ.gateData) ⊆
          ((univ.filter fun k => σ.hookPatOf (Symp.x φ.gateA) (Symp.x φ.cnotA) k + a ≠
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
    · change e + push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData) = _
      rw [mask_add_left, mask_const, pauli, map_add, map_add, map_add, map_smul]
      f2_abel
  flagged e φ _ hfl := ⟨0, push C.pos (mask (schedHook σ φ) C.ctrl + φ.gateData),
    ⟨φ, rfl, rfl, rfl⟩, by rw [zero_smul, add_zero]; rfl⟩

end FlagCircuit

/-- Three flags on eight gates: flag `j` is opened after gate `j` and closed after gate
`j + 4`. -/
def threeFlagEight : FlagSchedule 8 3 6 where
  slot := ![0, 1, 2, 4, 5, 6]
  fl := ![0, 1, 2, 0, 1, 2]
  openS := ![0, 1, 2]
  closeS := ![4, 5, 6]
  openC := ![0, 1, 2]
  closeC := ![3, 4, 5]

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most two locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
/-- **Three flags make eight gates a `2`-flag gadget.** -/
theorem threeFlagEight_core : threeFlagEight.Core 2 := by
  unfold FlagSchedule.Core FlagSchedule.CoreAt
  decide +kernel

/-- Three flags on six gates: flag `0` is opened and flag `1` is opened after gate `0`, flag `2`
is opened and flag `0` closed after gate `1`, flag `1` is closed after gate `3` and flag `2`
after gate `4`. -/
def threeFlagSix : FlagSchedule 6 3 6 where
  slot := ![0, 0, 1, 1, 3, 4]
  fl := ![0, 1, 2, 0, 1, 2]
  openS := ![0, 0, 1]
  closeS := ![1, 3, 4]
  openC := ![0, 1, 2]
  closeC := ![3, 4, 5]

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most three locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem threeFlagSix_coreAt_00 : ∀ S : Finset (Fin 6), 0 ∉ S → 1 ∉ S → S.card ≤ 3 →
    threeFlagSix.CoreAt 3 S := by
  unfold FlagSchedule.CoreAt
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most three locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem threeFlagSix_coreAt_01 : ∀ S : Finset (Fin 6), 0 ∉ S → 1 ∈ S → S.card ≤ 3 →
    threeFlagSix.CoreAt 3 S := by
  unfold FlagSchedule.CoreAt
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most three locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem threeFlagSix_coreAt_10 : ∀ S : Finset (Fin 6), 0 ∈ S → 1 ∉ S → S.card ≤ 3 →
    threeFlagSix.CoreAt 3 S := by
  unfold FlagSchedule.CoreAt
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel enumerates the fault configurations of at most three locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem threeFlagSix_coreAt_11 : ∀ S : Finset (Fin 6), 0 ∈ S → 1 ∈ S → S.card ≤ 3 →
    threeFlagSix.CoreAt 3 S := by
  unfold FlagSchedule.CoreAt
  decide +kernel

/-- **Three flags make six gates a `3`-flag gadget.** -/
theorem threeFlagSix_core : threeFlagSix.Core 3 := by
  intro S hS
  by_cases h0 : (0 : Fin 6) ∈ S <;> by_cases h1 : (1 : Fin 6) ∈ S
  · exact threeFlagSix_coreAt_11 S h0 h1 hS
  · exact threeFlagSix_coreAt_10 S h0 h1 hS
  · exact threeFlagSix_coreAt_01 S h0 h1 hS
  · exact threeFlagSix_coreAt_00 S h0 h1 hS

end PauliFrame
