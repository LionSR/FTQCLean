/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed
import FTQCLean.Machine.Schedule
import FTQCLean.Semantics.SupportedGate
import QICLean.Circuit.Core.Cost
import QICLean.Circuit.Core.Seq

/-!
# Timed circuits in the circuit core

A timed circuit (`TimedCircuit`) lists the operations of every time step. Its flat circuit
`TimedCircuit.flat` is a sequence of gates and measurements, and forgets which operations are
simultaneous. This file translates a timed circuit into the circuit core
(`QuantumCircuit.Circuit`) with one layer for every time step: the cells are the operations, the
sites of a cell are the qubits of the operation, and the gate on it is the Kraus family of its gate
or measurement. So the depth is at most the number of steps, and the light cones of the core are
those of the schedule.

The translation keeps the Kraus family: there is a bijection between the branches and the
measurement records of the flat circuit, with the same Kraus operators.

As in the flat circuit, a preparation and a waiting qubit are the identity: the prepared state is a
part of the input state.

## Main definitions

* `TimedOp.gate`: the Kraus family of an operation on its qubits.
* `TimedCircuit.geometry`: the geometry whose cells are the operations.
* `TimedCircuit.layer n`, `TimedCircuit.toCircuit`: the layer of step `n` and the circuit.
* `TimedCircuit.record`: the measurement record of a branch, a bijection.

## Main statements

* `TimedCircuit.kraus_toCircuit`: the Kraus operators are the branch operators of the flat circuit.
* `TimedCircuit.map_toCircuit`, `TimedCircuit.outcomeProb_toCircuit`: the map and the law of the
  measurement record are those of the flat circuit.
* `TimedCircuit.depth_toCircuit_le`: the depth is at most the number of steps.
-/

open Matrix Finset ManyBody QuantumCircuit FTQCLean.Semantics

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Records of a concatenation -/

namespace FlatCircuit

/-- A measurement record of a concatenation is a pair of records. -/
def splitRecord (c₁ c₂ : FlatCircuit ι) :
    (Fin (numMeas (c₁ ++ c₂)) → F2) ≃ (Fin (numMeas c₁) → F2) × (Fin (numMeas c₂) → F2) :=
  ((finCongr (numMeas_append c₁ c₂)).arrowCongr (Equiv.refl F2)).trans
    (Fin.appendEquiv (numMeas c₁) (numMeas c₂)).symm

/-- The branch operator of a concatenation, in terms of the two records. -/
theorem branchOp_splitRecord_symm (c₁ c₂ : FlatCircuit ι) (r₁ : Fin (numMeas c₁) → F2)
    (r₂ : Fin (numMeas c₂) → F2) :
    branchOp (c₁ ++ c₂) ((splitRecord c₁ c₂).symm (r₁, r₂)) = branchOp c₂ r₂ * branchOp c₁ r₁ := by
  have h := (splitRecord c₁ c₂).apply_symm_apply (r₁, r₂)
  rw [branchOp_append]
  exact congrArg₂ (fun a b => branchOp c₂ a * branchOp c₁ b) (congrArg Prod.snd h)
    (congrArg Prod.fst h)

/-- The records of a concatenation along a list are the families of records of its parts, and the
branch operator is the product of the branch operators of the parts, the first one on the right. -/
theorem exists_equiv_flatMap {β : Type} (φ : β → FlatCircuit ι) : ∀ l : List β,
    ∃ e : ((k : Fin l.length) → Fin (numMeas (φ (l.get k))) → F2) ≃
        (Fin (numMeas (l.flatMap φ)) → F2),
      ∀ o, branchOp (l.flatMap φ) (e o) =
        (List.ofFn fun k => branchOp (φ (l.get k)) (o k)).reverse.prod
  | [] => ⟨⟨fun _ => Fin.elim0, fun _ k => Fin.elim0 k, fun _ => funext fun k => Fin.elim0 k,
      fun _ => funext fun k => Fin.elim0 k⟩, fun _ => rfl⟩
  | a :: l => by
    obtain ⟨e, he⟩ := exists_equiv_flatMap φ l
    refine ⟨(Fin.consEquiv fun k : Fin (l.length + 1) =>
      Fin (numMeas (φ ((a :: l).get k))) → F2).symm.trans
        (((Equiv.refl _).prodCongr e).trans (splitRecord (φ a) (l.flatMap φ)).symm), fun o => ?_⟩
    refine (branchOp_splitRecord_symm (φ a) (l.flatMap φ) (o 0) (e fun k => o k.succ)).trans ?_
    rw [he, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    rfl

end FlatCircuit

/-! ### Operations as gates -/

namespace TimedOp

open FlatCircuit

/-- The operators of an operation act on its qubits. -/
theorem isSupportedOn_branchOp : ∀ (op : TimedOp ι) (r : Fin (numMeas op.instrs) → F2),
    (branchOp op.instrs r).IsSupportedOn op.support
  | prep _ _, _ | idle _, _ => isSupportedOn_one _
  | had q, _ => by
    change ((1 : Matrix (ι → F2) (ι → F2) ℂ) * (CliffordGate.H q).toMatrix).IsSupportedOn {q}
    rw [Matrix.one_mul]
    exact (CliffordGate.H q).isSupportedOn_toMatrix
  | cnot c t, r => by
    by_cases h : c ≠ t
    · have e : (cnot c t).instrs = [.gate (.CNOT c t h)] := dite_eq_left h
      revert r
      rw [e]
      intro r
      change ((1 : Matrix (ι → F2) (ι → F2) ℂ) * (CliffordGate.CNOT c t h).toMatrix).IsSupportedOn
        {c, t}
      rw [Matrix.one_mul]
      exact (CliffordGate.CNOT c t h).isSupportedOn_toMatrix
    · have e : (cnot c t).instrs = [] := dite_eq_right h
      revert r
      rw [e]
      exact fun _ => isSupportedOn_one _
  | meas b q, r => by
    change ((1 : Matrix (ι → F2) (ι → F2) ℂ) *
      Pauli.measProj (b.op q) (r (0 : Fin 1))).IsSupportedOn {q}
    rw [Matrix.one_mul]
    have h : (b.op q : Pauli ι).support = {q} := by
      cases b
      exacts [GenPauli.support_X q, GenPauli.support_Z q]
    exact h ▸ Pauli.isSupportedOn_measProj (b.op q) _

/-- **An operation as a gate on its qubits**: the Kraus operators are the branch operators of its
gate or measurement, one for every outcome. -/
noncomputable def gate (op : TimedOp ι) :
    KrausGate op.support (QubitSystem ι) (QubitSystem ι) :=
  KrausGate.ofSupported op.support (fun r : Fin (numMeas op.instrs) → F2 => branchOp op.instrs r)
    op.isSupportedOn_branchOp

end TimedOp

/-! ### The circuit -/

namespace TimedCircuit

open FlatCircuit

/-- The geometry of a timed circuit: the cells are the operations. Preparations and waiting qubits
have cost `0`, gates and measurements have cost `1`. -/
abbrev geometry (ι : Type) [DecidableEq ι] : Geometry ι where
  Cell := TimedOp ι
  cell := TimedOp.support
  cost
    | .prep _ _ | .idle _ => 0
    | _ => 1

variable (C : TimedCircuit ι)

/-- **The layer of step `n`**: the operations of the step, applied in parallel. -/
noncomputable def layer (n : ℕ) :
    Layer (geometry ι) KrausGate (QubitSystem ι) (QubitSystem ι) :=
  Layer.ofCells (Γ := geometry ι) (C.ops n)
    (fun op hop op' hop' hne => C.disjoint n op hop op' hop' hne) fun op => op.val.gate

/-- The branches of the layer of a step are the records of its flat circuit, with the same
operators. -/
theorem exists_equiv_layer (n : ℕ) :
    ∃ e : (C.layer n).Index ≃ (Fin (numMeas ((C.ops n).toList.flatMap TimedOp.instrs)) → F2),
      ∀ i, (C.layer n).kraus KrausGate.ev i =
        branchOp ((C.ops n).toList.flatMap TimedOp.instrs) (e i) := by
  obtain ⟨l, hl⟩ : ∃ l : List (C.ops n), l.map Subtype.val = (C.ops n).toList :=
    ⟨(C.ops n).toList.attachWith (· ∈ C.ops n) fun _ => Finset.mem_toList.1, by simp⟩
  have hnd : l.Nodup := List.Nodup.of_map Subtype.val (hl ▸ (C.ops n).nodup_toList)
  have hmem : ∀ c, c ∈ l := fun c => by
    have : (c : TimedOp ι) ∈ l.map Subtype.val := hl ▸ Finset.mem_toList.2 c.property
    obtain ⟨c', hc', h⟩ := List.mem_map.1 this
    exact Subtype.ext h ▸ hc'
  rw [← hl, List.flatMap_map]
  obtain ⟨e, he⟩ := exists_equiv_flatMap (fun op : C.ops n => op.val.instrs) l
  refine ⟨((Layer.ofCellsIndexEquiv _ _ _).trans (Equiv.piCongrLeft
    (fun op : C.ops n => Fin (numMeas op.val.instrs) → F2)
      (hnd.getEquivOfForallMemList l hmem)).symm).trans e, fun i => ?_⟩
  refine (Layer.kraus_ofCells (Γ := geometry ι) KrausGate.ev (C.ops n) _ _ l.reverse
    (List.nodup_reverse.2 hnd) (fun c => List.mem_reverse.2 (hmem c)) i).trans ?_
  refine Eq.trans ?_ (he _).symm
  rw [List.map_reverse]
  congr 2
  rw [← List.ofFn_getElem_eq_map]
  exact congrArg List.ofFn (funext fun k =>
    KrausGate.place_ofSupported _ _ (l.get k).val.isSupportedOn_branchOp _)

/-- **A timed circuit as a circuit of the core**, with one layer for every time step. -/
noncomputable def toCircuit :
    Circuit (geometry ι) KrausGate (QubitSystem ι) (QubitSystem ι) :=
  Circuit.seq ((List.range' 0 C.N).map C.layer)

/-- The branches of the layers of a list of steps are the records of its flat circuit, with the
same operators. -/
theorem exists_equiv_seq : ∀ ks : List ℕ,
    ∃ e : (Circuit.seq (ks.map C.layer)).Index ≃
        (Fin (numMeas (ks.flatMap fun k => (C.ops k).toList.flatMap TimedOp.instrs)) → F2),
      ∀ p, (Circuit.seq (ks.map C.layer)).kraus KrausGate.ev p =
        branchOp (ks.flatMap fun k => (C.ops k).toList.flatMap TimedOp.instrs) (e p)
  | [] => ⟨⟨fun _ => Fin.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun k => Fin.elim0 k⟩,
      fun _ => rfl⟩
  | k :: ks => by
    obtain ⟨e₁, h₁⟩ := C.exists_equiv_layer k
    obtain ⟨e₂, h₂⟩ := exists_equiv_seq ks
    refine ⟨(Equiv.sigmaEquivProd _ _).trans ((e₁.prodCongr e₂).trans (splitRecord _ _).symm),
      fun ⟨i, p⟩ => ?_⟩
    refine Eq.trans ?_ (branchOp_splitRecord_symm _ _ (e₁ i) (e₂ p)).symm
    rw [← h₁, ← h₂]
    rfl

/-- The branches of the circuit are the measurement records of the flat circuit, with the same
operators. -/
theorem exists_record : ∃ e : C.toCircuit.Index ≃ (Fin (numMeas C.flat) → F2),
    ∀ p, C.toCircuit.kraus KrausGate.ev p = branchOp C.flat (e p) :=
  C.exists_equiv_seq (List.range' 0 C.N)

/-- **The measurement record of a branch** of the circuit; every record belongs to one branch. -/
noncomputable def record : C.toCircuit.Index ≃ (Fin (numMeas C.flat) → F2) :=
  C.exists_record.choose

/-- **The Kraus operators are preserved**: the operator of a branch is the branch operator of the
flat circuit at its record. -/
theorem kraus_toCircuit (p : C.toCircuit.Index) :
    C.toCircuit.kraus KrausGate.ev p = branchOp C.flat (C.record p) :=
  C.exists_record.choose_spec p

/-- **The map is preserved.** -/
theorem map_toCircuit :
    C.toCircuit.map KrausGate.ev = (toQICCircuit C.flat).map StabGate.ev :=
  KrausFamily.map_eq_of_equiv (K := C.toCircuit.krausFamily KrausGate.ev)
    (K' := (toQICCircuit C.flat).krausFamily StabGate.ev)
    (C.record.trans (readoutEquiv C.flat).symm) fun p =>
      (C.kraus_toCircuit p).trans ((toQICCircuit_kraus_eq_branchOp C.flat _).trans (congrArg _
        ((readoutEquiv_apply C.flat _).symm.trans
          ((readoutEquiv C.flat).apply_symm_apply (C.record p))))).symm

/-- The circuit is a completely positive trace-preserving map. -/
theorem isKrausCPTP_toCircuit : IsKrausCPTP (C.toCircuit.map KrausGate.ev) := by
  rw [map_toCircuit]
  exact toQICCircuit_isKrausCPTP _ C.measHermitian_flat

/-- **The law of the measurement record is preserved.** -/
theorem outcomeProb_toCircuit (ρ : Matrix (ι → F2) (ι → F2) ℂ) (r : Fin (numMeas C.flat) → F2) :
    C.toCircuit.outcomeProb KrausGate.ev C.record ρ r =
      (toQICCircuit C.flat).outcomeProb StabGate.ev (readout C.flat) ρ r := by
  rw [toQICCircuit_outcomeProb_eq_branchOp]
  exact Circuit.outcomeProb_of_bijective KrausGate.ev C.toCircuit C.record.bijective (ρ := ρ)
    (f := fun r => (branchOp C.flat r * ρ * (branchOp C.flat r)ᴴ).trace.re)
    (fun p => by rw [Circuit.prob, C.kraus_toCircuit p]) r

/-- **The depth is at most the number of time steps.** -/
theorem depth_toCircuit_le : C.toCircuit.depth ≤ C.N := by
  refine (Circuit.depth_seq_le _).trans ((List.sum_le_length_nsmul _ 1 fun d hd => ?_).trans
    (by simp))
  obtain ⟨L, -, rfl⟩ := List.mem_map.1 hd
  exact L.depth_le_one

end TimedCircuit
