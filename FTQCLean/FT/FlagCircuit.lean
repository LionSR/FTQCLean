/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagEC

/-!
# The two-qubit flagged measurement circuit

The circuit of Chao and Reichardt for measuring a Pauli operator `M = P₀ ⊗ ⋯ ⊗ P_{w-1}`
(supported on the data qubits `pos 0, …, pos (w - 1)`): a syndrome ancilla prepared in `|+⟩`
controls `P₀, …, P_{w-1}` in this order and is measured in the `X` basis; a flag ancilla
prepared in `|0⟩` is the target of two `CNOT` gates from the syndrome ancilla, one right after the
first and one right before the last controlled gate, and is measured in the `Z` basis.

An `X` fault on the syndrome ancilla after controlled gate `k` spreads to the *tail*
`P_{k+1} ⋯ P_{w-1}` of `M` on the data. Between the two flag gates it also flips the flag; before
the first flag gate its tail is `M P₀`, after the second it is `P_{w-1}`, both of weight one up
to `M`.

## Main statements

* `PauliFrame.FlagCircuit.dataOut`, `bit`, `PauliFrame.FlagFaults.flag`: the frame propagation
  of the circuit.
* `PauliFrame.FlagCircuit.gadget_isFlagStep`: the circuit is a flag step of `C.pauli`
  (`FlagStepGadget.IsFlagStep`), the flagged errors being the tail of `M` after some gate times
  a Pauli on the data qubit of that gate (`C.hooks`).
* `PauliFrame.flagCircuitEC_isECCP`: the Chao–Reichardt protocol with these circuits corrects
  one error, for every stabilizer code of distance at least three whose hooks are
  distinguishable.

Source: R. Chao, B. W. Reichardt, arXiv:1705.02329v1 (flagged syndrome
extraction and hook errors).
-/

open Finset

namespace PauliFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The flagged measurement circuit of one Pauli operator of weight `w`: controlled gate `k`
applies the single-qubit Pauli `ctrl` at `k` to the data qubit `pos k`. The measured operator is
`push pos ctrl`. -/
structure FlagCircuit (ι : Type*) [Fintype ι] (w : ℕ) where
  /-- The data qubit of each controlled gate, in the order of the gates. -/
  pos : Fin w → ι
  /-- Each data qubit is touched once. -/
  pos_injective : Function.Injective pos
  /-- The single-qubit Paulis applied by the controlled gates. -/
  ctrl : Symp (Fin w) F2

/-- The faults of one flagged measurement: the nontrivial component of each preparation, Pauli
faults after every controlled gate (ancilla part and data part) and after both flag `CNOT`s
(syndrome ancilla part and flag part), and flips of both outcomes. -/
structure FlagFaults (w : ℕ) where
  /-- `Z` fault on the syndrome ancilla after its preparation in `|+⟩`. -/
  prepA : F2
  /-- `X` fault on the flag ancilla after its preparation in `|0⟩`. -/
  prepF : F2
  /-- Syndrome-ancilla part of the fault after controlled gate `k`. -/
  gateA : Symp (Fin w) F2
  /-- Data part of the fault after controlled gate `k`. -/
  gateData : Symp (Fin w) F2
  /-- Syndrome-ancilla part of the fault after flag gate `c`. -/
  cnotA : Symp (Fin 2) F2
  /-- Flag-ancilla part of the fault after flag gate `c`. -/
  cnotF : Symp (Fin 2) F2
  /-- Flip of the syndrome outcome. -/
  flipA : F2
  /-- Flip of the flag outcome. -/
  flipF : F2

/-- The number of faulty locations. -/
def FlagFaults.count (φ : FlagFaults w) : ℕ :=
  hammingNorm ![φ.prepA, φ.prepF, φ.flipA, φ.flipF] +
    (Symp.support φ.gateA ∪ Symp.support φ.gateData).card +
    (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card

/-- The gates strictly after position `n`. -/
def tailPat (w n : ℕ) : Fin w → F2 := fun j => if n < j.val then 1 else 0

/-- The flag bit: an `X` fault on the syndrome ancilla between the two flag gates (after gate `k`
with `1 ≤ k ≤ w - 2`, or after the first flag gate), every `X` fault on the flag and the outcome
flip. -/
def FlagFaults.flag (φ : FlagFaults w) : F2 :=
  φ.prepF + ∑ k : Fin w, (if 1 ≤ k.val ∧ k.val + 2 ≤ w then Symp.x φ.gateA k else 0) +
    Symp.x φ.cnotA 0 + Symp.x φ.cnotF 0 + Symp.x φ.cnotF 1 + φ.flipF

omit [Fintype ι] [DecidableEq ι] in
theorem x_z_eq_zero_of_support_subset {κ : Type*} [Fintype κ] {v : Symp κ F2} {k j : κ}
    (h : Symp.support v ⊆ {k}) (hj : j ≠ k) : Symp.x v j = 0 ∧ Symp.z v j = 0 :=
  x_z_eq_zero_of_notMem fun hm => hj (Finset.mem_singleton.1 (h hm))

omit [Fintype ι] [DecidableEq ι] in
theorem eq_zero_of_card_union_support_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : Symp κ F2} (h0 : (Symp.support u ∪ Symp.support v).card = 0) : u = 0 ∧ v = 0 := by
  rw [Finset.card_eq_zero, Finset.union_eq_empty] at h0
  exact ⟨Symp.support_eq_empty.1 h0.1, Symp.support_eq_empty.1 h0.2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem exists_of_card_union_support_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u v : Symp κ F2} (h1 : (Symp.support u ∪ Symp.support v).card = 1) : ∃ k,
      (∀ j ≠ k, Symp.x u j = 0 ∧ Symp.z u j = 0) ∧
      (∀ j ≠ k, Symp.x v j = 0 ∧ Symp.z v j = 0) := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
  refine ⟨k, fun j hj => x_z_eq_zero_of_support_subset ?_ hj,
    fun j hj => x_z_eq_zero_of_support_subset ?_ hj⟩
  · rw [← hk]; exact Finset.subset_union_left
  · rw [← hk]; exact Finset.subset_union_right

namespace FlagCircuit

variable (C : FlagCircuit ι w)

/-- The measured Pauli operator. -/
def pauli : Symp ι F2 := push C.pos C.ctrl

/-- The tail of `M` after gate `n`: the controlled Paulis of the gates after `n`. -/
def tail (n : ℕ) : Symp ι F2 := push C.pos (mask (tailPat w n) C.ctrl)

/-- The hook pattern: gate `j` copies its Pauli to the data once for every `X` fault on the
syndrome ancilla before it. The first flag gate sits after gate `0`, the second after gate
`w - 2`. -/
def hookPat (φ : FlagFaults w) : Fin w → F2 :=
  ∑ k : Fin w, Symp.x φ.gateA k • tailPat w k + Symp.x φ.cnotA 0 • tailPat w 0 +
    Symp.x φ.cnotA 1 • tailPat w (w - 2)

/-- The data frame after the circuit: the incoming frame, the hook errors and the data parts of
the gate faults. -/
def dataOut (e : Symp ι F2) (φ : FlagFaults w) : Symp ι F2 :=
  e + push C.pos (mask (hookPat φ) C.ctrl + φ.gateData)

/-- The syndrome bit relative to the ideal outcome: the commutation bit of the incoming frame,
every `Z` fault on the syndrome ancilla, a `Z` fault on the flag before the second flag gate
(copied back to the syndrome ancilla) and the outcome flip. -/
def bit (e : Symp ι F2) (φ : FlagFaults w) : F2 :=
  Symp.form e C.pauli + φ.prepA + ∑ k, Symp.z φ.gateA k + Symp.z φ.cnotA 0 +
    Symp.z φ.cnotA 1 + Symp.z φ.cnotF 0 + φ.flipA

/-- The flagged errors: the tail of `M` after gate `n` times a Pauli on the data qubit of gate
`n`, where the Pauli is the identity unless gate `n` lies between the two flag gates
(`1 ≤ n ≤ w - 2`). -/
def hooks : Set (Symp ι F2) :=
  {h | ∃ (n : ℕ) (v : Symp (Fin w) F2),
    (∀ j : Fin w, j.val ≠ n → Symp.x v j = 0 ∧ Symp.z v j = 0) ∧
      (v ≠ 0 → 1 ≤ n ∧ n + 2 ≤ w) ∧ h = C.tail n + push C.pos v}


/-- The circuit as a flagged measurement gadget. -/
def gadget : FlagStepGadget ι (FlagFaults w) where
  out := C.dataOut
  bit := C.bit
  flag _ φ := φ.flag
  faults := FlagFaults.count

/-! #### Patterns -/

theorem tail_self : C.tail w = 0 := by
  have : tailPat w w = 0 := funext fun j => by simp [tailPat, not_lt.2 j.2.le]
  simp [tail, this, mask]

theorem zero_mem_hooks : (0 : Symp ι F2) ∈ C.hooks :=
  ⟨w, 0, fun _ _ => by simp, fun h => absurd rfl h, by simp [C.tail_self]⟩

theorem tail_mem_hooks (n : ℕ) : C.tail n ∈ C.hooks :=
  ⟨n, 0, fun _ _ => by simp, fun h => absurd rfl h, by simp⟩

theorem tailPat_of_le {n : ℕ} (h : w ≤ n + 1) : tailPat w n = 0 := by
  funext j
  simp only [tailPat, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun _ => by omega

theorem tailPat_zero :
    tailPat w 0 = 1 + fun j : Fin w => if j.val = 0 then 1 else 0 := by
  funext j
  simp only [tailPat, Pi.add_apply, Pi.one_apply]
  split_ifs <;> first | (exfalso; omega) | decide

omit [Fintype ι] [DecidableEq ι] in
theorem mask_one (v : Symp (Fin w) F2) : mask 1 v = v := by
  rw [show (1 : Fin w → F2) = fun _ => 1 from rfl, mask_const, one_smul]

/-- A vector supported on the gate with index `n` is pushed to a Pauli of weight at most
one. -/
theorem weight_push_le_one {v : Symp (Fin w) F2} (n : ℕ)
    (h : ∀ j : Fin w, j.val ≠ n → Symp.x v j = 0 ∧ Symp.z v j = 0) :
    Symp.weight (push C.pos v) ≤ 1 := by
  refine (weight_push_le _ _).trans ?_
  refine (Finset.card_le_card (t := univ.filter fun j : Fin w => j.val = n) fun j hj => ?_).trans
    (Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
      rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]))
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  by_contra hjn
  obtain ⟨hx, hz⟩ := h j hjn
  exact Symp.notMem_support.2 ⟨hx, hz⟩ hj

/-! #### Single-location faults -/

/-- With at most one fault, the faults sit on one location: none on the gates, one controlled
gate, or one flag gate. -/
theorem FlagFaults.cases {φ : FlagFaults w} (h : φ.count ≤ 1) :
    (φ.gateA = 0 ∧ φ.gateData = 0 ∧ φ.cnotA = 0 ∧ φ.cnotF = 0) ∨
    (∃ k : Fin w, (∀ j ≠ k, Symp.x φ.gateA j = 0 ∧ Symp.z φ.gateA j = 0) ∧
      (∀ j ≠ k, Symp.x φ.gateData j = 0 ∧ Symp.z φ.gateData j = 0) ∧
      φ.cnotA = 0 ∧ φ.cnotF = 0 ∧ φ.prepF = 0 ∧ φ.flipF = 0) ∨
    (∃ c : Fin 2, (∀ j ≠ c, Symp.x φ.cnotA j = 0 ∧ Symp.z φ.cnotA j = 0) ∧
      (∀ j ≠ c, Symp.x φ.cnotF j = 0 ∧ Symp.z φ.cnotF j = 0) ∧
      φ.gateA = 0 ∧ φ.gateData = 0 ∧ φ.prepF = 0 ∧ φ.flipF = 0) := by
  unfold FlagFaults.count at h
  set A := hammingNorm ![φ.prepA, φ.prepF, φ.flipA, φ.flipF]
  set Sg := Symp.support φ.gateA ∪ Symp.support φ.gateData
  set Sc := Symp.support φ.cnotA ∪ Symp.support φ.cnotF
  have hscal : A = 0 → φ.prepF = 0 ∧ φ.flipF = 0 := fun hA => by
    have h0 := hammingNorm_eq_zero.1 hA
    exact ⟨by simpa using congrFun h0 1, by simpa using congrFun h0 3⟩
  rcases Nat.lt_or_ge Sg.card 1 with hg | hg
  · obtain ⟨hgA, hgD⟩ := eq_zero_of_card_union_support_eq_zero (show Sg.card = 0 by omega)
    rcases Nat.lt_or_ge Sc.card 1 with hc | hc
    · obtain ⟨hcA, hcF⟩ := eq_zero_of_card_union_support_eq_zero (show Sc.card = 0 by omega)
      exact Or.inl ⟨hgA, hgD, hcA, hcF⟩
    · obtain ⟨c, hcA, hcF⟩ := exists_of_card_union_support_eq_one (show Sc.card = 1 by omega)
      exact Or.inr (Or.inr ⟨c, hcA, hcF, hgA, hgD, hscal (by omega)⟩)
  · obtain ⟨k, hgA, hgD⟩ := exists_of_card_union_support_eq_one (show Sg.card = 1 by omega)
    obtain ⟨hcA, hcF⟩ := eq_zero_of_card_union_support_eq_zero (show Sc.card = 0 by omega)
    exact Or.inr (Or.inl ⟨k, hgA, hgD, hcA, hcF, hscal (by omega)⟩)

theorem FlagFaults.eq_zero_of_count {φ : FlagFaults w} (h : φ.count = 0) :
    φ.prepA = 0 ∧ φ.prepF = 0 ∧ φ.flipA = 0 ∧ φ.flipF = 0 ∧ φ.gateA = 0 ∧ φ.gateData = 0 ∧
      φ.cnotA = 0 ∧ φ.cnotF = 0 := by
  unfold FlagFaults.count at h
  have h0 := hammingNorm_eq_zero.1 (show hammingNorm ![φ.prepA, φ.prepF, φ.flipA, φ.flipF] = 0
    by omega)
  have hg : (Symp.support φ.gateA ∪ Symp.support φ.gateData) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  have hc : (Symp.support φ.cnotA ∪ Symp.support φ.cnotF) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  rw [Finset.union_eq_empty] at hg hc
  exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1, by simpa using congrFun h0 2,
    by simpa using congrFun h0 3, Symp.support_eq_empty.1 hg.1, Symp.support_eq_empty.1 hg.2,
    Symp.support_eq_empty.1 hc.1, Symp.support_eq_empty.1 hc.2⟩

/-! #### The flag-step property -/

theorem dataOut_eq (e : Symp ι F2) (φ : FlagFaults w) :
    C.dataOut e φ = e + push C.pos (mask (hookPat φ) C.ctrl) + push C.pos φ.gateData := by
  rw [dataOut, map_add, add_assoc]

/-- Unflagged hook patterns that cover every gate after the first are `M` up to weight one. -/
theorem out_tailPat_zero (e : Symp ι F2) (g : Symp (Fin w) F2)
    (hg : ∀ j : Fin w, j.val ≠ 0 → Symp.x g j = 0 ∧ Symp.z g j = 0) :
    ∃ (a : F2) (g' : Symp ι F2), Symp.weight g' ≤ 1 ∧
      e + push C.pos (mask (tailPat w 0) C.ctrl + g) = e + a • C.pauli + g' := by
  refine ⟨1, push C.pos (mask (fun j : Fin w => if j.val = 0 then 1 else 0) C.ctrl + g),
    C.weight_push_le_one 0 fun j hj => ?_, ?_⟩
  · simpa [mask, hj] using hg j hj
  · rw [tailPat_zero, mask_add_left, mask_one, pauli, one_smul, map_add, map_add, map_add]
    f2_abel

/-- **The flagged circuit is a flag step** of its measured Pauli, with the hooks as flagged
errors (Chao–Reichardt). -/
theorem gadget_isFlagStep : C.gadget.IsFlagStep C.pauli C.hooks where
  zero e φ h0 := by
    obtain ⟨hpA, hpF, hfA, hfF, hgA, hgD, hcA, hcF⟩ := FlagFaults.eq_zero_of_count h0
    refine ⟨⟨0, ?_⟩, ?_, ?_⟩
    · change C.dataOut e φ = _
      simp [dataOut, hookPat, hgA, hgD, hcA, mask]
    · change C.bit e φ = _
      simp [bit, hpA, hgA, hcA, hcF, hfA]
    · change φ.flag = _
      simp [FlagFaults.flag, hpF, hgA, hcA, hcF, hfF]
  unflagged e φ h1 hfl := by
    change φ.flag = 0 at hfl
    change ∃ a g, Symp.weight g ≤ 1 ∧ C.dataOut e φ = e + a • C.pauli + g
    rcases FlagFaults.cases h1 with ⟨hgA, hgD, hcA, hcF⟩ | ⟨k, hgA, hgD, hcA, hcF, hpF, hfF⟩ |
        ⟨c, hcA, hcF, hgA, hgD, hpF, hfF⟩
    · exact ⟨0, 0, by simp, by simp [dataOut, hookPat, hgA, hgD, hcA, mask]⟩
    · have hpat : hookPat φ = Symp.x φ.gateA k • tailPat w k := by
        rw [hookPat, Finset.sum_eq_single k (fun j _ hj => by rw [(hgA j hj).1, zero_smul])
          (by simp)]
        simp [hcA]
      have hfl' : φ.flag = if 1 ≤ k.val ∧ k.val + 2 ≤ w then Symp.x φ.gateA k else 0 := by
        rw [FlagFaults.flag,
          Finset.sum_eq_single k (fun j _ hj => by split_ifs <;> simp [(hgA j hj).1])
          (by simp)]
        simp [hcA, hcF, hpF, hfF]
      have hgD' : ∀ j : Fin w, j.val ≠ k.val →
          Symp.x φ.gateData j = 0 ∧ Symp.z φ.gateData j = 0 :=
        fun j hj => hgD j fun e => hj (e ▸ rfl)
      rcases F2.eq_zero_or_eq_one (Symp.x φ.gateA k) with hx | hx
      · refine ⟨0, push C.pos φ.gateData, C.weight_push_le_one k.val hgD', ?_⟩
        rw [dataOut, hpat, hx]
        simp [mask]
      · rw [hfl', hx] at hfl
        have hk : k.val = 0 ∨ w ≤ k.val + 1 := by
          by_contra hcon
          simp [show 1 ≤ k.val by omega, show k.val + 2 ≤ w by omega] at hfl
        rcases hk with hk | hk
        · rw [dataOut, hpat, hx, one_smul, hk]
          exact C.out_tailPat_zero e _ fun j hj => hgD j fun e => hj (by rw [e, hk])
        · refine ⟨0, push C.pos φ.gateData, C.weight_push_le_one k.val hgD', ?_⟩
          rw [dataOut, hpat, hx, one_smul, tailPat_of_le hk]
          simp [mask]
    · have hpat : hookPat φ =
          Symp.x φ.cnotA 0 • tailPat w 0 + Symp.x φ.cnotA 1 • tailPat w (w - 2) := by
        simp [hookPat, hgA]
      fin_cases c
      · have h1' : Symp.x φ.cnotA 1 = 0 := (hcA 1 (by decide)).1
        rcases F2.eq_zero_or_eq_one (Symp.x φ.cnotA 0) with hx | hx
        · exact ⟨0, 0, by simp, by simp [dataOut, hpat, hx, h1', hgD, mask]⟩
        · rw [dataOut, hpat, hx, h1', one_smul, zero_smul, add_zero]
          exact C.out_tailPat_zero e _ fun j _ => by simp [hgD]
      · have h0' : Symp.x φ.cnotA 0 = 0 := (hcA 0 (by decide)).1
        refine ⟨0, push C.pos (mask (Symp.x φ.cnotA 1 • tailPat w (w - 2)) C.ctrl),
          C.weight_push_le_one (w - 1) fun j hj => ?_, ?_⟩
        · have : ¬ w - 2 < j.val := fun h => hj (by omega)
          simp [mask, tailPat, this]
        · simp [dataOut, hpat, h0', hgD]
  flagged e φ h1 hfl := by
    change φ.flag ≠ 0 at hfl
    change ∃ h ∈ C.hooks, C.dataOut e φ = e + h
    rcases FlagFaults.cases h1 with ⟨hgA, hgD, hcA, hcF⟩ | ⟨k, hgA, hgD, hcA, hcF, hpF, hfF⟩ |
        ⟨c, hcA, hcF, hgA, hgD, hpF, hfF⟩
    · exact ⟨0, C.zero_mem_hooks, by simp [dataOut, hookPat, hgA, hgD, hcA, mask]⟩
    · have hpat : hookPat φ = Symp.x φ.gateA k • tailPat w k := by
        rw [hookPat, Finset.sum_eq_single k (fun j _ hj => by rw [(hgA j hj).1, zero_smul])
          (by simp)]
        simp [hcA]
      have hfl' : φ.flag = if 1 ≤ k.val ∧ k.val + 2 ≤ w then Symp.x φ.gateA k else 0 := by
        rw [FlagFaults.flag,
          Finset.sum_eq_single k (fun j _ hj => by split_ifs <;> simp [(hgA j hj).1])
          (by simp)]
        simp [hcA, hcF, hpF, hfF]
      have hx : Symp.x φ.gateA k = 1 := by
        rcases F2.eq_zero_or_eq_one (Symp.x φ.gateA k) with hx | hx
        · exact absurd (by rw [hfl', hx]; split_ifs <;> rfl) hfl
        · exact hx
      refine ⟨C.tail k + push C.pos φ.gateData,
        ⟨k, φ.gateData, fun j hj => hgD j fun e => hj (e ▸ rfl), fun _ => ?_, rfl⟩, ?_⟩
      · by_contra hc
        exact hfl (by simp [hfl', hc])
      rw [dataOut, hpat, map_add, tail, hx, one_smul]
    · have hpat : hookPat φ =
          Symp.x φ.cnotA 0 • tailPat w 0 + Symp.x φ.cnotA 1 • tailPat w (w - 2) := by
        simp [hookPat, hgA]
      have hdata : C.dataOut e φ =
          e + (Symp.x φ.cnotA 0 • C.tail 0 + Symp.x φ.cnotA 1 • C.tail (w - 2)) := by
        rw [dataOut, hpat, hgD, add_zero, mask_add_left, map_add, tail, tail]
        rcases F2.eq_zero_or_eq_one (Symp.x φ.cnotA 0) with h0 | h0 <;>
        rcases F2.eq_zero_or_eq_one (Symp.x φ.cnotA 1) with h1 | h1 <;>
          simp only [h0, h1, zero_smul, one_smul] <;> try simp [mask]
      rw [hdata]
      refine ⟨_, ?_, rfl⟩
      fin_cases c
      · have h1' : Symp.x φ.cnotA 1 = 0 := (hcA 1 (by decide)).1
        rcases F2.eq_zero_or_eq_one (Symp.x φ.cnotA 0) with hx | hx
        · simpa [hx, h1'] using C.zero_mem_hooks
        · simpa [hx, h1'] using C.tail_mem_hooks 0
      · have h0' : Symp.x φ.cnotA 0 = 0 := (hcA 0 (by decide)).1
        rcases F2.eq_zero_or_eq_one (Symp.x φ.cnotA 1) with hx | hx
        · simpa [hx, h0'] using C.zero_mem_hooks
        · simpa [hx, h0'] using C.tail_mem_hooks (w - 2)

/-- The circuit with its flag ignored, as an unflagged measurement step (the extraction used
after a trigger). -/
def toStepGadget : StepGadget ι (FlagFaults w) where
  out := C.dataOut
  bit := C.bit
  faults := FlagFaults.count

/-- Without faults, the circuit is an ideal measurement of its Pauli. -/
theorem toStepGadget_isMeasStep : C.toStepGadget.IsMeasStep C.pauli 0 := by
  intro e φ h0
  obtain ⟨⟨a, ha⟩, hb, -⟩ := C.gadget_isFlagStep.zero e φ (Nat.le_zero.1 h0)
  exact ⟨⟨a, 0, by simp, by rw [add_zero]; exact ha⟩, fun _ => hb⟩

end FlagCircuit

/-! ### The protocol with flagged circuits -/

section Protocol

variable {V : Submodule F2 (Symp ι F2)} {m : ℕ} {wd : ℕ → ℕ} {Φ : ℕ → Type*}

/-- **Chao–Reichardt flag error correction with two ancillas** (ECCP, `t = 1`). For a
stabilizer code of distance at least three, generated by the Paulis measured by the flagged
circuits `C 0, …, C (m - 1)`, whose hooks are distinguishable, the flag protocol with these
circuits, any fault-free-ideal unflagged extraction, a weight-one decoder and the canonical flag
decoders corrects every combination of input errors and faults of total number at most one. -/
theorem flagCircuitEC_isECCP (hV : V ≤ Symp.dual V) (C : (j : ℕ) → FlagCircuit ι (wd j))
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V) (hd : DistGE V 3)
    (hH : ∀ i < m, Distinguishable (fun j : Fin m => (C j).pauli) V (C i).hooks)
    {P : (j : ℕ) → StepGadget ι (Φ j)} (hP : ∀ j, (P j).IsMeasStep (C j).pauli 0)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => (C j).pauli) 1 δ) :
    (flagEC m (fun j => (C j).gadget) P δ
      (fun i => flagDecoder (fun j : Fin m => (C j).pauli) (C i).hooks)).IsECCP V 1 :=
  flagEC_isECCP (M := fun j => (C j).pauli) (H := fun j => (C j).hooks) hV hM hd
    (fun j => (C j).gadget_isFlagStep) hP hδ fun i hi _ hh => flagDecoder_spec (hH i hi) hh

end Protocol

end PauliFrame
