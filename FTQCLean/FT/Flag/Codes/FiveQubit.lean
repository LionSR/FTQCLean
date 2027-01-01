/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.Circuit
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# Flag error correction of the five-qubit code with two ancillas

The five-qubit `[[5, 1, 3]]` code is the example of Chao and Reichardt (arXiv:1705.02329):
its four cyclic generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` are measured with flagged
circuits (one syndrome and one flag ancilla each). The code is perfect, so every frame passes the
`1`-filter and the flag protocol is a full FT error-correction gadget for `t = 1` (ECRP and
ECCP, Gottesman, Definitions 10.17 and 10.18).

## Main statements

* `PauliFrame.FiveQubitFlag.circuit`: the four flagged circuits, gates in the order of the
  qubits.
* `PauliFrame.FiveQubitFlag.distinguishable`: their flagged errors are distinguishable (a
  kernel computation over a list of twelve errors containing the flagged errors of each
  circuit).
* `PauliFrame.FiveQubitFlag.passesFilter_one`: every frame is within one error of the normalizer.
* `PauliFrame.FiveQubitFlag.flagEC_isFTEC`: the flag protocol on the five-qubit code is an FT
  error-correction gadget for `t = 1`.
* `PauliFrame.FiveQubitFlag.flagEC_isFTEC_circuits`: the same with the flagged circuits, flags
  ignored, as the unflagged extraction; no hypothesis remains.
-/

open Finset

namespace PauliFrame

namespace FiveQubitFlag

open FiveQubit513

/-- The data qubits of the four generators, in gate order. -/
def supp : Fin 4 → Fin 4 → Fin 5 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4]]

/-- The `X` parts of the controlled Paulis. -/
def ctrlX : Fin 4 → Fin 4 → F2 :=
  ![![1, 0, 0, 1], ![1, 0, 0, 1], ![1, 1, 0, 0], ![0, 1, 1, 0]]

/-- The `Z` parts of the controlled Paulis. -/
def ctrlZ : Fin 4 → Fin 4 → F2 :=
  ![![0, 1, 1, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 1]]

theorem supp_injective (r : Fin 4) : Function.Injective (supp r) := by
  revert r; decide

/-- The flagged circuit of generator `j mod 4`. -/
def circuit (j : ℕ) : FlagCircuit (Fin 5) 4 where
  pos := supp ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩
  pos_injective := supp_injective _
  ctrl := Symp.mk (ctrlX ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)
    (ctrlZ ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)

/-- The symplectic forms of the cyclic generators. -/
def gen (j : Fin 4) : Symp (Fin 5) F2 := (cyclicGenerators j).toSymp

theorem pauli_circuit (j : Fin 4) : (circuit j).pauli = gen j := by
  revert j; decide

theorem span_pauli :
    Submodule.span F2 (Set.range fun j : Fin 4 => (circuit j).pauli) = cyclic.hat := by
  simp_rw [pauli_circuit]
  exact (cyclic_isBasis.isGeneratedBy.hat_eq).symm

theorem distGE : DistGE cyclic.hat 3 :=
  StabCode.distGE_iff_frame.1 distGE_cyclic

/-- Membership in the stabilizer space as a finite search over combinations of generators. -/
theorem mem_hat_iff (v : Symp (Fin 5) F2) :
    v ∈ cyclic.hat ↔ ∃ c : Fin 4 → F2, ∑ i, c i • gen i = v := by
  rw [← span_pauli]
  simp_rw [pauli_circuit]
  exact Submodule.mem_span_range_iff_exists_fun F2

/-- The four values of a pair of bits. -/
def pairs : List (F2 × F2) := [(0, 0), (0, 1), (1, 0), (1, 1)]

theorem mem_pairs (p : F2 × F2) : p ∈ pairs := by
  revert p; decide

/-- The flagged errors of a circuit on four gates, listed: the tails, and the tails after gates
`1` and `2` times a Pauli on the data qubit of that gate. -/
def flagList {ι : Type*} [Fintype ι] [DecidableEq ι] (C : FlagCircuit ι 4) : List (Symp ι F2) :=
  [C.tail 0, C.tail 1, C.tail 2, C.tail 3] ++
    ((([1, 2] : List (Fin 4)).product pairs).map fun p =>
      C.tail p.1 + push C.pos (Symp.mk (Pi.single p.1 p.2.1) (Pi.single p.1 p.2.2)))

/-- Every flagged error of a circuit on four gates is in `flagList`. -/
theorem mem_flagList {ι : Type*} [Fintype ι] [DecidableEq ι] (C : FlagCircuit ι 4)
    {h : Symp ι F2} (hh : h ∈ C.hooks) : h ∈ flagList C := by
  obtain ⟨n, v, hv, hn, rfl⟩ := hh
  by_cases v0 : v = 0
  · subst v0
    rw [map_zero, add_zero]
    have h3 : ∀ n, 3 ≤ n → C.tail n = C.tail 3 := fun n hn => by
      rw [FlagCircuit.tail, FlagCircuit.tail, tailPat_of_le (by omega),
        tailPat_of_le (by omega)]
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · interval_cases n <;> simp [flagList]
    · rw [h3 n hge]; simp [flagList]
  · obtain ⟨hn1, hn2⟩ := hn v0
    have hv' : v = Symp.mk (Pi.single (⟨n, by omega⟩ : Fin 4) (Symp.x v ⟨n, by omega⟩))
        (Pi.single (⟨n, by omega⟩ : Fin 4) (Symp.z v ⟨n, by omega⟩)) := by
      apply Symp.ext_xz <;> funext j <;> by_cases hj : j.val = n
      · have : j = ⟨n, by omega⟩ := Fin.ext hj
        rw [this]; simp
      · rw [Symp.x_mk, Pi.single_eq_of_ne (fun e => hj (by rw [e])), (hv j hj).1]
      · have : j = ⟨n, by omega⟩ := Fin.ext hj
        rw [this]; simp
      · rw [Symp.z_mk, Pi.single_eq_of_ne (fun e => hj (by rw [e])), (hv j hj).2]
    refine List.mem_append_right _ (List.mem_map.2 ⟨(⟨n, by omega⟩, (Symp.x v ⟨n, by omega⟩,
      Symp.z v ⟨n, by omega⟩)), ?_, by rw [← hv']⟩)
    refine List.mem_product.2 ⟨?_, mem_pairs _⟩
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> simp

theorem syn_circuit_eq :
    syn (fun j : Fin 4 => (circuit j).pauli) = syn gen := by
  funext e j
  rw [syn_apply, syn_apply, pauli_circuit]

/-- The sixteen elements of the stabilizer space. -/
def stabList : List (Symp (Fin 5) F2) :=
  (pairs.product pairs).map fun p => p.1.1 • gen 0 + p.1.2 • gen 1 + p.2.1 • gen 2 + p.2.2 • gen 3

theorem mem_hat_of_mem_stabList {v : Symp (Fin 5) F2} (hv : v ∈ stabList) : v ∈ cyclic.hat := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
  refine (mem_hat_iff _).2 ⟨![p.1.1, p.1.2, p.2.1, p.2.2], ?_⟩
  simp [Fin.sum_univ_four]

/-- The flagged errors of the four circuits, checked by computation. -/
theorem flagList_check : ∀ i : Fin 4, ∀ h ∈ flagList (circuit i), ∀ h' ∈ flagList (circuit i),
    syn gen h = syn gen h' → h + h' ∈ stabList := by
  decide +kernel

/-- **The flagged errors of the five-qubit circuits are distinguishable.** -/
theorem distinguishable (i : Fin 4) :
    Distinguishable (fun j : Fin 4 => (circuit j).pauli) cyclic.hat (circuit i).hooks := by
  intro h hh h' hh' hs
  rw [syn_circuit_eq] at hs
  exact mem_hat_of_mem_stabList
    (flagList_check i h (mem_flagList _ hh) h' (mem_flagList _ hh') hs)

/-- The frames of weight at most one. -/
def singles : List (Symp (Fin 5) F2) :=
  ((List.finRange 5).product pairs).map fun p =>
    Symp.mk (Pi.single p.1 p.2.1) (Pi.single p.1 p.2.2)

theorem singles_check : ∀ σ : Fin 4 → F2, ∃ g ∈ singles, syn gen g = σ := by
  decide +kernel

theorem weight_singles : ∀ g ∈ singles, Symp.weight g ≤ 1 := by
  decide +kernel

/-- **The five-qubit code is perfect**: every frame is within one error of the normalizer. -/
theorem passesFilter_one (e : Symp (Fin 5) F2) : PassesFilter cyclic.hat 1 e := by
  obtain ⟨g, hg, hs⟩ := singles_check (syn gen e)
  refine ⟨g, weight_singles g hg, ?_⟩
  have hM : Submodule.span F2 (Set.range gen) = cyclic.hat := by
    rw [← span_pauli]; simp_rw [pauli_circuit]
  exact (syn_eq_syn_iff hM).1 hs.symm

/-- **Flag error correction of the five-qubit code with two ancillas** (Chao–Reichardt):
the flag protocol with the four flagged circuits, any unflagged extraction that is
ideal when fault-free, the minimum-weight decoder and the canonical flag decoders is an FT
error-correction gadget for `t = 1` (ECRP and ECCP). -/
theorem flagEC_isFTEC {Φ : ℕ → Type*} {P : (j : ℕ) → StepGadget (Fin 5) (Φ j)}
    (hP : ∀ j, (P j).IsMeasStep (circuit j).pauli 0) :
    (flagEC 4 (fun j => (circuit j).gadget) P
      (minWeightSympDecoder fun j : Fin 4 => (circuit j).pauli)
      (fun i => flagDecoder (fun j : Fin 4 => (circuit j).pauli) (circuit i).hooks)).IsFTEC
        cyclic.hat 1 :=
  PauliFrame.flagEC_isFTEC (M := fun j => (circuit j).pauli) (H := fun j => (circuit j).hooks)
    (StabCode.hat_le_dual _) span_pauli distGE passesFilter_one
    (fun j => (circuit j).gadget_isFlagStep) hP (isSympDecoder_minWeightSympDecoder _ 1)
    fun i hi _ hh => flagDecoder_spec (distinguishable ⟨i, hi⟩) hh

/-- The same protocol with the flagged circuits, flags ignored, as the unflagged extraction:
no hypothesis remains. -/
theorem flagEC_isFTEC_circuits :
    (flagEC 4 (fun j => (circuit j).gadget) (fun j => (circuit j).toStepGadget)
      (minWeightSympDecoder fun j : Fin 4 => (circuit j).pauli)
      (fun i => flagDecoder (fun j : Fin 4 => (circuit j).pauli) (circuit i).hooks)).IsFTEC
        cyclic.hat 1 :=
  flagEC_isFTEC fun j => (circuit j).toStepGadget_isMeasStep

end FiveQubitFlag

end PauliFrame
