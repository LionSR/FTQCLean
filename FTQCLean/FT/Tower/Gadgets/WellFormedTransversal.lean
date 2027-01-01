/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed
import FTQCLean.FT.Tower.Gadgets.Transversal

/-!
# Well-formedness of gadgets with transversal gates

The conditions of `Gadgets.IsWellFormed` split by fragment. On a preparation fragment they are
`Frag.PrepWF`, on the error-correction fragment `Frag.ECWF`; both are finite checks of an
instance. On every other gate fragment they follow from three facts that are cheap to check
(`Gadgets.isWellFormed_of_transversal`):

* the fragment is transversal, so it touches no ancilla and its ancillas are vacuously well
  formed;
* none of its operations prepares, and, unless the kind is a measurement, none measures;
* for a measurement, two operations never share a qubit (each qubit is measured once).

**Scope restriction:** gate fragments other than preparations act on their blocks only (no
ancillas), as in the transversal gadgets of Gottesman, Section 6.4 and Section 13.1.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Section 10.1.3 (well-formed circuits and rectangles), Section 6.4 (transversal gates).

## Main definitions

* `FTQCLean.Tower.Frag.PrepWF`: the conditions of `Gadgets.IsWellFormed` on a preparation
  fragment.
* `FTQCLean.Tower.Frag.ECWF`: the conditions of `Gadgets.IsWellFormed` on error correction.

## Main statements

* `FTQCLean.Tower.Frag.pairwise_iff_touching`, `FTQCLean.Tower.Frag.qubitWF_iff_touching`:
  well-formedness on one qubit through the kinds of the operations on it, a cheap form for a
  kernel check.
* `FTQCLean.Tower.Frag.qubitWF_inr_of_isTransversal`: a transversal fragment is well formed on
  every ancilla.
* `FTQCLean.Tower.Gadgets.isWellFormed_of_transversal`: well-formedness from the preparation and
  error-correction fragments and kind checks on the transversal fragments.
-/

namespace FTQCLean.Tower

namespace Frag

variable {n : ℕ} {B A : Type} [DecidableEq B] [DecidableEq A]

/-- **Well-formedness of a preparation fragment** (the conditions of `Gadgets.IsWellFormed` on
the gate fragment of a preparation; Gottesman, Definition 10.1): its ancillas are well formed,
any two operations on a data qubit may follow each other, the first operation on every data
qubit is a preparation, and no data qubit is measured. Decidable for a given fragment. -/
structure PrepWF (P : Frag (Fin n × B ⊕ A)) : Prop where
  anc (a : A) : P.QubitWF (.inr a)
  data (x : Fin n × B) : P.order.Pairwise fun l l' => .inl x ∈ (P.op l).support →
    .inl x ∈ (P.op l').support → Kind.MayPrecede (P.op l).kind (P.op l').kind
  first (x : Fin n × B) : ∃ l, P.order.find? (fun l => .inl x ∈ (P.op l).support) = some l ∧
    (P.op l).kind.IsPrep
  not_meas (l : P.Loc) (x : Fin n × B) : .inl x ∈ (P.op l).support → ¬(P.op l).kind.IsMeas

/-- **Well-formedness of an error-correction fragment** (the conditions of
`Gadgets.IsWellFormed` on error correction; Gottesman, Definition 10.1): its ancillas are well
formed, and it neither prepares nor measures its block. -/
structure ECWF (P : Frag (B ⊕ A)) : Prop where
  anc (a : A) : P.QubitWF (.inr a)
  data (l : P.Loc) (b : B) : .inl b ∈ (P.op l).support → ¬(P.op l).kind.IsPrep ∧
    ¬(P.op l).kind.IsMeas

/-- Any two operations on a qubit may follow each other iff the kinds of the operations on it, in
time order, may follow each other pairwise. The list of these kinds is short, so the right side
is cheap to decide. -/
theorem pairwise_iff_touching {Q : Type} [DecidableEq Q] (P : Frag Q) (q : Q) :
    (P.order.Pairwise fun l l' => q ∈ (P.op l).support → q ∈ (P.op l').support →
      Kind.MayPrecede (P.op l).kind (P.op l').kind) ↔
      ((P.touching q).map fun l => (P.op l).kind).Pairwise Kind.MayPrecede := by
  unfold touching
  rw [List.pairwise_map, List.pairwise_filter]
  simp only [decide_eq_true_eq]

/-- **Well-formedness on a qubit through the kinds of the operations on it**: the first
operation on `q` is a preparation, and the kinds of the operations on `q`, in time order, may
follow each other pairwise. -/
theorem qubitWF_iff_touching {Q : Type} [DecidableEq Q] (P : Frag Q) (q : Q) :
    P.QubitWF q ↔ (∀ l ∈ (P.touching q).head?, (P.op l).kind.IsPrep) ∧
      ((P.touching q).map fun l => (P.op l).kind).Pairwise Kind.MayPrecede := by
  rw [QubitWF, pairwise_iff_touching]
  unfold touching
  rw [← List.head?_filter]
  simp only [Option.mem_def]

variable {P : Frag (Fin n × B ⊕ A)}

/-- A transversal fragment is well formed on every ancilla: it does not touch it. -/
theorem qubitWF_inr_of_isTransversal (hT : P.IsTransversal) (a : A) : P.QubitWF (.inr a) := by
  have hn : ∀ l, .inr a ∉ (P.op l).support := fun l h => by
    obtain ⟨b, hb⟩ := hT l
    obtain ⟨j, hj⟩ := hb _ h
    cases hj
  refine ⟨fun l hl => ?_, List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ ?_⟩
  · exact absurd (List.find?_some hl) (by simpa using hn l)
  · exact fun _ _ _ h => absurd h (hn _)
  · exact List.pairwise_of_forall fun _ _ => trivial

/-- Any two operations on a data qubit may follow each other if no operation prepares or
measures. -/
theorem pairwise_data_of_forall (h : ∀ l, ¬(P.op l).kind.IsPrep ∧ ¬(P.op l).kind.IsMeas)
    (x : Fin n × B) : P.order.Pairwise fun l l' => .inl x ∈ (P.op l).support →
      .inl x ∈ (P.op l').support → Kind.MayPrecede (P.op l).kind (P.op l').kind :=
  List.pairwise_of_forall fun l l' _ _ => ⟨(h l').1, (h l).2⟩

/-- Any two operations on a data qubit may follow each other if no two operations share a
qubit. -/
theorem pairwise_data_of_disjoint
    (h : P.order.Pairwise fun l l' => ∀ q, q ∈ (P.op l).support → q ∉ (P.op l').support)
    (x : Fin n × B) : P.order.Pairwise fun l l' => .inl x ∈ (P.op l).support →
      .inl x ∈ (P.op l').support → Kind.MayPrecede (P.op l).kind (P.op l').kind :=
  h.imp fun h hl hl' => absurd hl' (h _ hl)

end Frag

namespace Gadgets

variable (G : Gadgets)

/-- **Well-formed gadgets with transversal gates** (Gottesman, Definition 10.1 with
Section 6.4): the conditions of `Gadgets.IsWellFormed` from the well-formedness of the
preparation and error-correction fragments, transversality of the other gate fragments, the
kinds of their operations, and, for a measurement, operations on pairwise disjoint qubits.

**Scope restriction:** the gate fragments other than preparations are transversal. -/
theorem isWellFormed_of_transversal (hP : ∀ k, k.IsPrep → (G.gate k).PrepWF)
    (hE : G.ec.ECWF) (hT : ∀ k, ¬k.IsPrep → (G.gate k).IsTransversal)
    (hK : ∀ k, ¬k.IsPrep → ∀ l, ¬((G.gate k).op l).kind.IsPrep ∧
      (¬k.IsMeas → ¬((G.gate k).op l).kind.IsMeas))
    (hM : ∀ k, k.IsMeas → (G.gate k).order.Pairwise fun l l' =>
      ∀ q, q ∈ ((G.gate k).op l).support → q ∉ ((G.gate k).op l').support) :
    G.IsWellFormed where
  gate_anc k a := by
    by_cases hk : k.IsPrep
    · exact (hP k hk).anc a
    · exact Frag.qubitWF_inr_of_isTransversal (hT k hk) a
  ec_anc := hE.anc
  gate_data k x := by
    by_cases hk : k.IsPrep
    · exact (hP k hk).data x
    by_cases hm : k.IsMeas
    · exact Frag.pairwise_data_of_disjoint (hM k hm) x
    · exact Frag.pairwise_data_of_forall (fun l => ⟨(hK k hk l).1, (hK k hk l).2 hm⟩) x
  gate_prep k hk x := (hP k hk).first x
  gate_not_prep k hk l _ _ := (hK k hk l).1
  gate_not_meas k hm l x hx := by
    by_cases hk : k.IsPrep
    · exact (hP k hk).not_meas l x hx
    · exact (hK k hk l).2 hm
  ec_data := hE.data

end Gadgets

end FTQCLean.Tower
