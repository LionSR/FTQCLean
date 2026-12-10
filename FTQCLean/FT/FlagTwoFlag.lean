/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagRepEC
import FTQCLean.FT.FlagLookup

/-!
# Weight-four flagged circuits are `2`-flag circuits

Chamberland and Beverland call a circuit for measuring `P` a `t`-flag circuit if every set of
`v ≤ t` faults that raises no flag leaves a data error `E` with `min (wt E, wt (E P)) ≤ v`
(their Definition 6). The flagged circuit of Chao and Reichardt (`FTQCLean.FT.FlagCircuit`) is a
`1`-flag circuit for every weight. For weight four it is also a `2`-flag circuit: the data error of
a location fault is a multiple of a suffix of the controlled Paulis plus a single-qubit error on
the qubit of the gate, and for every pair of location faults that raises no flag the suffixes and
the touched qubits fit into two qubits, up to the measured operator (`PauliFrame.two_flag_comb`,
checked by `decide`).

With the flag error sets `FlagCircuit.flagErr v` of all data errors of at most `v` faults that
raise the flag (Chamberland–Beverland, Definition 9), the circuit has the `2`-flag property of
`FTQCLean.FT.FlagRepEC`, so repeated flag error correction with the canonical decoder corrects two
faults for every code with weight-four generators that satisfies the flag `2`-FTEC condition
(Chamberland–Beverland, Definition 11).

## Main statements

* `PauliFrame.FlagCircuit.unflagged_two`: two faults that raise no flag leave an error of weight
  at most two up to the measured operator.
* `PauliFrame.FlagCircuit.isTFlagStep_two`: the `2`-flag property of weight-four flagged circuits.
* `PauliFrame.flagRepCircuits4_isFTEC`: repeated flag error correction with weight-four flagged
  circuits corrects two faults under the flag `2`-FTEC condition.

Sources: C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, Definitions 6, 9, 11; R. Chao and
B. W. Reichardt, *Quantum error correction with only two extra qubits*, Phys. Rev. Lett. 121,
050502 (2018), arXiv:1705.02329.
-/

open Finset

namespace PauliFrame

section Local

variable {w : ℕ}

/-- The controlled gates whose Paulis a fault at a location copies onto the data, when the `X`
part of the fault on the ancilla is `b`. -/
def locMask : FLoc w → F2 → Fin w → F2
  | .prepA, b => fun _ => b
  | .gate j, b => b • sufN j.val
  | .cnot i, b => b • sufN (cnotAfter w i)
  | _, _ => 0

/-- The gate qubits on which a fault at a location leaves a single-qubit error. -/
def locJ : FLoc w → Finset (Fin w)
  | .gate j => {j}
  | _ => ∅

/-- The single-qubit error of a fault at a location, on the gate qubits. -/
def locSgl : FLoc w → LocFault → Symp (Fin w) F2
  | .gate j, v => single1 j (v 2) (v 3)
  | _, _ => 0

/-- The flag flip of a location fault in terms of its components `0` and `2`. -/
def flagB (L : FLoc w) (b c : F2) : F2 := flagEff L ![b, 0, c, 0]

theorem flagEff_eq_flagB (L : FLoc w) (v : LocFault) : flagEff L v = flagB L (v 0) (v 2) := by
  cases L <;> simp [flagB, flagEff]

theorem locSgl_supp (L : FLoc w) (v : LocFault) :
    ∀ k ∉ locJ L, locSgl L v (Sum.inl k) = 0 ∧ locSgl L v (Sum.inr k) = 0 := by
  intro k hk
  cases L with
  | gate j => exact FlagCircuit.single1_supp j _ _ k (by simpa [locJ] using hk)
  | _ => exact ⟨rfl, rfl⟩

theorem mask_smul_left {κ : Type*} (b : F2) (a : κ → F2) (v : Symp κ F2) :
    mask (b • a) v = b • mask a v := by
  apply Symp.ext_xz <;> funext k <;> simp [mask]

/-- **Pairs of location faults of a weight-four flagged circuit**: if the flag flips cancel, the
suffixes and the touched qubits lie in at most two qubits, up to the measured operator. -/
theorem two_flag_comb : ∀ (L₁ L₂ : FLoc 4) (b₁ c₁ b₂ c₂ : F2), L₁ ≠ L₂ →
    flagB L₁ b₁ c₁ + flagB L₂ b₂ c₂ = 0 → ∃ a : F2,
      (univ.filter (fun k => locMask L₁ b₁ k + locMask L₂ b₂ k + a ≠ 0) ∪ locJ L₁ ∪
        locJ L₂).card ≤ 2 := by
  decide +kernel

end Local

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : FlagCircuit ι w)

/-- **The flag error sets** (Chamberland–Beverland, Definition 9): the data errors of fault paths
with at most `v` faults that raise the flag. -/
def flagErr (v : ℕ) : Set (Symp ι F2) :=
  {g | ∃ φ : FLoc w → LocFault, C.gadget.faults φ ≤ v ∧ C.gadget.flag φ ≠ 0 ∧
    g = ∑ L, C.dataEff L (φ L)}

omit [Fintype ι] in
/-- The data error of a location fault: the mask of its location applied to the controlled
Paulis, and its single-qubit error. -/
theorem dataEff_eq (L : FLoc w) (v : LocFault) :
    C.dataEff L v = push C.pos (mask (locMask L (v 0)) C.ctrl + locSgl L v) := by
  have h0 : mask (0 : Fin w → F2) C.ctrl = 0 := by
    rw [show (0 : Fin w → F2) = fun _ => 0 from rfl, mask_const, zero_smul]
  cases L with
  | prepA =>
    change v 0 • C.pauli = push C.pos (mask (fun _ => v 0) C.ctrl + 0)
    rw [mask_const, add_zero, map_smul, pauli]
  | gate j =>
    change v 0 • push C.pos (mask (sufN j.val) C.ctrl) + push C.pos (single1 j (v 2) (v 3)) =
      push C.pos (mask (v 0 • sufN j.val) C.ctrl + single1 j (v 2) (v 3))
    rw [mask_smul_left, map_add, map_smul]
  | cnot i =>
    change v 0 • push C.pos (mask (sufN (cnotAfter w i)) C.ctrl) =
      push C.pos (mask (v 0 • sufN (cnotAfter w i)) C.ctrl + 0)
    rw [mask_smul_left, add_zero, map_smul]
  | prepF =>
    change (0 : Symp ι F2) = push C.pos (mask 0 C.ctrl + 0)
    rw [h0, add_zero, map_zero]
  | measA =>
    change (0 : Symp ι F2) = push C.pos (mask 0 C.ctrl + 0)
    rw [h0, add_zero, map_zero]
  | measF =>
    change (0 : Symp ι F2) = push C.pos (mask 0 C.ctrl + 0)
    rw [h0, add_zero, map_zero]

/-- **Two faults that raise no flag** in a weight-four flagged circuit leave a data error of
weight at most two, up to the measured operator. -/
theorem unflagged_two (C : FlagCircuit ι 4) {φ : FLoc 4 → LocFault}
    (h2 : C.gadget.faults φ = 2) (hf : C.gadget.flag φ = 0) :
    ∃ a : F2, Symp.weight (∑ L, C.dataEff L (φ L) + a • C.pauli) ≤ 2 := by
  change (univ.filter fun L => φ L ≠ 0).card = 2 at h2
  obtain ⟨L₁, L₂, hne, hS⟩ := Finset.card_eq_two.1 h2
  have hz : ∀ L, L ≠ L₁ → L ≠ L₂ → φ L = 0 := fun L h₁ h₂ => by
    by_contra h
    have : L ∈ univ.filter fun L => φ L ≠ 0 := by simp [h]
    rw [hS] at this
    simp [h₁, h₂] at this
  have hD : ∑ L, C.dataEff L (φ L) = C.dataEff L₁ (φ L₁) + C.dataEff L₂ (φ L₂) :=
    Finset.sum_eq_add L₁ L₂ hne (fun c _ hc => by rw [hz c hc.1 hc.2, C.dataEff_zero])
      (by simp) (by simp)
  have hF0 : C.gadget.flag φ = flagEff L₁ (φ L₁) + flagEff L₂ (φ L₂) :=
    Finset.sum_eq_add (s := univ) (f := fun L => flagEff L (φ L)) L₁ L₂ hne
      (fun c _ hc => by simp only [hz c hc.1 hc.2, flagEff_zero]) (by simp) (by simp)
  have hF : flagEff L₁ (φ L₁) + flagEff L₂ (φ L₂) = 0 := hF0 ▸ hf
  rw [flagEff_eq_flagB, flagEff_eq_flagB] at hF
  obtain ⟨a, ha⟩ := two_flag_comb L₁ L₂ _ _ _ _ hne hF
  refine ⟨a, ?_⟩
  have hx : ∑ L, C.dataEff L (φ L) + a • C.pauli = push C.pos
      (mask (locMask L₁ (φ L₁ 0) + locMask L₂ (φ L₂ 0) + fun _ => a) C.ctrl +
        (locSgl L₁ (φ L₁) + locSgl L₂ (φ L₂))) := by
    rw [hD, C.dataEff_eq, C.dataEff_eq, mask_add_left, mask_add_left, mask_const, pauli]
    simp only [map_add, map_smul]
    abel
  rw [hx]
  refine (weight_push_le _ _).trans ((weight_le_card_of_forall _ fun k hk => ?_).trans ha)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hk
  obtain ⟨⟨hm, hJ₁⟩, hJ₂⟩ := hk
  obtain ⟨h₁x, h₁z⟩ := locSgl_supp L₁ (φ L₁) k hJ₁
  obtain ⟨h₂x, h₂z⟩ := locSgl_supp L₂ (φ L₂) k hJ₂
  have hm' : (locMask L₁ (φ L₁ 0) + locMask L₂ (φ L₂ 0) + (fun _ => a : Fin 4 → F2)) k = 0 := by
    simpa using hm
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, mask_inl, hm', zero_mul, h₁x, h₂x]
    simp
  · rw [Pi.add_apply, Pi.add_apply, mask_inr, hm', zero_mul, h₁z, h₂z]
    simp

/-- **Weight-four flagged circuits are `2`-flag circuits** (Chamberland–Beverland, Definitions 6
and 9): with at most two faults, the data error is a multiple of the measured operator and an
error of weight at most the number of faults when no flag is raised, and a flag error of
`flagErr` when it is. -/
theorem isTFlagStep_two (C : FlagCircuit ι 4) : C.gadget.IsTFlagStep C.pauli C.flagErr 2 := by
  have h1 := C.isFlagStep (by norm_num)
  refine ⟨h1.clean, fun e φ h2 => ?_⟩
  by_cases hf : C.gadget.flag φ = 0
  · rcases Nat.lt_or_ge (C.gadget.faults φ) 2 with hlt | hge
    · obtain ⟨a, g, hout, hw, -⟩ := h1.single e φ (by omega)
      exact ⟨a, g, hout, hw, fun h => absurd hf h⟩
    · have h2' : C.gadget.faults φ = 2 := by omega
      obtain ⟨a, ha⟩ := C.unflagged_two h2' hf
      refine ⟨a, ∑ L, C.dataEff L (φ L) + a • C.pauli, ?_, fun _ => by rw [h2']; exact ha,
        fun h => absurd hf h⟩
      change e + ∑ L, C.dataEff L (φ L) = _
      f2_abel
  · refine ⟨0, ∑ L, C.dataEff L (φ L), ?_, fun h => absurd h hf,
      fun _ => ⟨φ, le_rfl, hf, rfl⟩⟩
    change e + ∑ L, C.dataEff L (φ L) = _
    rw [zero_smul, add_zero]

end FlagCircuit

section Protocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repeated flag error correction for two faults, for the code measured by the weight-four
flagged circuits `circ j`, `j < r`, with the canonical decoder and at most `N` rounds. -/
noncomputable def flagRep2CircuitsEC (circ : ℕ → FlagCircuit ι 4) (r N : ℕ) :
    ECGadget ι (FlagRepRounds ι fun _ => FLoc 4 → LocFault) :=
  flagRepEC (fun j => (circ j).gadget) r
    (flagRepDec (fun j v => (circ j).flagErr v) (fun j => (circ j).pauli) r 2
      (lookup (fun j : Fin r => (circ j).pauli) ∅)) 2 N

/-- **Repeated flag error correction with weight-four flagged circuits corrects two faults**
(Chamberland–Beverland, Section 3.1, for `t = 2`): for commuting generators measured by
weight-four flagged circuits, at least nine rounds, and the flag `2`-FTEC condition (errors of the
flag error sets with at most two faults and the same syndrome differ by a stabilizer), the
protocol satisfies ECRP and ECCP for two faults. -/
theorem flagRepCircuits4_isFTEC (circ : ℕ → FlagCircuit ι 4) (r : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0) {N : ℕ} (hN : 9 ≤ N)
    (hdist : ∀ P E E', (∀ j ∈ P, j < r) → InFlagErr (fun j v => (circ j).flagErr v) P 2 E →
      InFlagErr (fun j v => (circ j).flagErr v) P 2 E' →
      syn (fun j : Fin r => (circ j).pauli) E = syn (fun j : Fin r => (circ j).pauli) E' →
      E + E' ∈ circSpan circ r) :
    (flagRep2CircuitsEC circ r N).IsFTEC (circSpan circ r) 2 := by
  have : Nonempty ι := ⟨(circ 0).pos 0⟩
  exact flagRepDec_isFTEC (G := fun j => (circ j).gadget) (M := fun j => (circ j).pauli)
    (Hf := fun j v => (circ j).flagErr v) (span_le_dual_of_form hcomm)
    (fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    (fun _ h => mem_dual_of_syn_eq_zero rfl h) (fun j => (circ j).isTFlagStep_two)
    (by omega) (syn_lookup_syn _ _) hdist

end Protocol

end PauliFrame
