/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.KrausBridge
import FTQCLean.Semantics.SupportedGate
import QICLean.Circuit.Core.Cost

/-!
# Circuits with a classical memory in the circuit core

A circuit with a noiseless classical memory (`HilbertStrip.CMCircuit`) applies its locations in
time order; the Kraus operators of a location are chosen by the memory, and the outcome updates the
memory. In the circuit core (`QuantumCircuit.Circuit`) classical control is the dependence of the
rest of the circuit on the outcomes of the earlier layers. This file translates the first form into
the second. Every location becomes a layer of one gate, on a cell that contains the support of its
operators and may depend on the memory; the memory is a function of the branch.

The translation keeps the Kraus family: there is a bijection between the branches of the translated
circuit and the sequences of outcomes, with the same Kraus operators and the same final memory.
Hence the maps, the recorded outputs and the ideal outcome distribution agree.

## Main definitions

* `HilbertStrip.CMCircuit.LocalOn C Γ cell`: the operators of the location `j` at the memory `m` are
  supported on the cell `cell j m` of the geometry `Γ`.
* `HilbertStrip.CMCircuit.toCircuit`: the circuit of the core, and `toCircuitIndex`, `toCircuitMem`:
  the sequence of outcomes and the final memory of a branch.

## Main statements

* `HilbertStrip.CMCircuit.kraus_toCircuit`, `HilbertStrip.CMCircuit.map_toCircuit`: the Kraus
  operators and the map are those of `HilbertStrip.CMCircuit.kraus`.
* `HilbertStrip.CMCircuit.isTP_toCircuit`: the circuit is trace preserving.
* `HilbertStrip.CMCircuit.idealState_eq_toCircuit`, `HilbertStrip.CMCircuit.ideal_eq_toCircuit`:
  the final state for every value of the memory and the outcome distribution.
* `HilbertStrip.CMCircuit.localOn_univ`: every circuit on a register is local for the cell of all
  sites, so the translation applies to it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3.
-/

open Finset Matrix ManyBody QuantumCircuit FTQCLean.RecordedKraus

namespace HilbertStrip

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)] {M : Type} {Γ : Geometry S}

/-! ### Sequences of memory-controlled instruments -/

namespace CKFam

variable {f : ℕ → CKFam (Config X) M} {cell : ℕ → M → Γ.Cell}
  (h : ∀ t m k, (((f t).fam m).op k).IsSupportedOn (Γ.cell (cell t m)))

/-- The layer of the instrument `t` of a sequence when the memory is `m`: one gate on the cell of
the instrument. -/
noncomputable def layer (t : ℕ) (m : M) : Layer Γ KrausGate X X :=
  Layer.single (cell t m) (KrausGate.ofSupported _ ((f t).fam m).op (h t m))

/-- The Kraus operators of the layer of an instrument are those of the instrument. -/
theorem kraus_layer (t : ℕ) (m : M) (i : (layer h t m).Index) :
    (layer h t m).kraus KrausGate.ev i = ((f t).fam m).op (Layer.singleIndexEquiv _ _ i) :=
  (Layer.kraus_single KrausGate.ev _ _ i).trans (KrausGate.place_ofSupported _ _ (h t m) _)

/-- **The circuit of a sequence of memory-controlled instruments** started from the memory `m₀`,
with the bijection between its branches and the sequences of outcomes. The layer of the instrument
`t` is chosen by the memory after the earlier outcomes. -/
noncomputable def chainCircuit (m₀ : M) :
    (t : ℕ) → Σ c : Circuit Γ KrausGate X X, c.Index ≃ ((chain f 0 t).fam m₀).idx
  | 0 => ⟨Circuit.done X, Equiv.refl Unit⟩
  | t + 1 =>
      let r := chainCircuit m₀ t
      ⟨r.1.append fun p => Circuit.ofLayer (layer h (0 + t) ((chain f 0 t).nxt m₀ (r.2 p))),
        (r.1.appendIndexEquiv _).trans (Equiv.sigmaCongr r.2 fun _ =>
          (Equiv.sigmaPUnit _).trans (Layer.singleIndexEquiv _ _))⟩

/-- The Kraus operators of the circuit of a sequence are those of the composed instrument. -/
theorem kraus_chainCircuit (m₀ : M) : ∀ (t : ℕ) (p : (chainCircuit h m₀ t).1.Index),
    (chainCircuit h m₀ t).1.kraus KrausGate.ev p =
      ((chain f 0 t).fam m₀).op ((chainCircuit h m₀ t).2 p)
  | 0, _ => rfl
  | t + 1, p => by
    refine (Circuit.kraus_append KrausGate.ev (chainCircuit h m₀ t).1 _ p).trans ?_
    rw [Circuit.kraus_ofLayer, kraus_layer, kraus_chainCircuit m₀ t]
    rfl

/-- The circuit of `t` instruments has depth at most `t`. -/
theorem depth_chainCircuit_le (m₀ : M) : ∀ t : ℕ, (chainCircuit h m₀ t).1.depth ≤ t
  | 0 => le_rfl
  | t + 1 => by
    refine (Circuit.total_append (fun _ _ L => L.depth) _ _).trans (Nat.add_le_add
      (depth_chainCircuit_le m₀ t) (Finset.sup_le fun p _ => ?_))
    exact (Circuit.depth_ofLayer _).trans_le (Layer.depth_le_one _)

end CKFam

/-! ### Circuits with a classical memory -/

namespace CMCircuit

variable {n : ℕ} {Out : Type} (C : CMCircuit n (Config X) M Out)

/-- The location `j` at the memory `m` acts on the cell `cell j m` of the geometry `Γ`: its Kraus
operators are supported on the sites of the cell. -/
def LocalOn (Γ : Geometry S) (cell : Fin (n + 2) → M → Γ.Cell) : Prop :=
  ∀ j m o, (C.gate j m o).IsSupportedOn (Γ.cell (cell j m))

/-- Every circuit is local for a cell that contains all sites. -/
theorem localOn_univ {b : Γ.Cell} (hb : Γ.cell b = univ) : C.LocalOn Γ fun _ _ => b :=
  fun _ _ _ => hb ▸ isSupportedOn_univ _

variable {cell : Fin (n + 2) → M → Γ.Cell}

variable {C} in
/-- The operators of the sequence of the locations, extended by the identity, are supported on the
cells of the locations. -/
theorem LocalOn.idealN (h : C.LocalOn Γ cell) (t : ℕ) (m : M) (k : ((C.idealN t).fam m).idx) :
    (((C.idealN t).fam m).op k).IsSupportedOn
      (Γ.cell (if ht : t < n + 2 then cell ⟨t, ht⟩ m else cell 0 m)) := by
  by_cases ht : t < n + 2
  · have e : C.idealN t = C.idealLoc ⟨t, ht⟩ := dite_eq_left ht
    rw [dite_eq_left ht]
    revert k
    rw [e]
    exact h ⟨t, ht⟩ m
  · have e : C.idealN t = CKFam.one := dite_eq_right ht
    revert k
    rw [e]
    exact fun _ => isSupportedOn_one _

/-- **A circuit with a classical memory as a circuit of the core**: one layer for every location,
chosen by the memory after the earlier outcomes. -/
noncomputable def toCircuit (h : C.LocalOn Γ cell) : Circuit Γ KrausGate X X :=
  (CKFam.chainCircuit h.idealN C.m0 (n + 2)).1

/-- **The branches are the sequences of outcomes.** -/
noncomputable def toCircuitIndex (h : C.LocalOn Γ cell) : (C.toCircuit h).Index ≃ C.kraus.Index :=
  (CKFam.chainCircuit h.idealN C.m0 (n + 2)).2

/-- The final memory of a branch. -/
noncomputable def toCircuitMem (h : C.LocalOn Γ cell) (p : (C.toCircuit h).Index) : M :=
  C.finalMem (C.toCircuitIndex h p)

/-- **The Kraus operators are preserved.** -/
theorem kraus_toCircuit (h : C.LocalOn Γ cell) (p : (C.toCircuit h).Index) :
    (C.toCircuit h).kraus KrausGate.ev p = C.kraus.op (C.toCircuitIndex h p) :=
  CKFam.kraus_chainCircuit h.idealN C.m0 (n + 2) p

/-- **The map is preserved.** -/
theorem map_toCircuit (h : C.LocalOn Γ cell) : (C.toCircuit h).map KrausGate.ev = C.kraus.map :=
  KrausFamily.map_eq_of_equiv (K := (C.toCircuit h).krausFamily KrausGate.ev) (C.toCircuitIndex h)
    (C.kraus_toCircuit h)

/-- The circuit is trace preserving. -/
theorem isTP_toCircuit (h : C.LocalOn Γ cell) : ((C.toCircuit h).krausFamily KrausGate.ev).IsTP :=
  (KrausFamily.isTP_iff_of_equiv (C.toCircuitIndex h) (C.kraus_toCircuit h)).2 C.isTP_kraus

/-- The depth is at most the number of locations. -/
theorem depth_toCircuit_le (h : C.LocalOn Γ cell) : (C.toCircuit h).depth ≤ n + 2 :=
  CKFam.depth_chainCircuit_le h.idealN C.m0 (n + 2)

variable [DecidableEq M]

/-- **The recorded outputs are preserved**: the output of the branches with the final memory `m`. -/
theorem outcome_toCircuit (h : C.LocalOn Γ cell) (ρ : Matrix (Config X) (Config X) ℂ) (m : M) :
    outcome ((C.toCircuit h).krausFamily KrausGate.ev) (C.toCircuitMem h) ρ m =
      outcome C.kraus C.finalMem ρ m := by
  simp only [outcome, sum_filter]
  exact Fintype.sum_equiv (C.toCircuitIndex h) _ _ fun p =>
    congrArg (fun K => if C.toCircuitMem h p = m then K * ρ * Kᴴ else 0) (C.kraus_toCircuit h p)

variable [Fintype M]

/-- **The final classical-quantum state of the ideal circuit**, from the circuit of the core. -/
theorem idealState_eq_toCircuit (h : C.LocalOn Γ cell) (m : M) :
    C.idealState (n + 2) m =
      outcome ((C.toCircuit h).krausFamily KrausGate.ev) (C.toCircuitMem h) C.inState m := by
  rw [outcome_toCircuit, idealState_eq_outcome]

/-- **The outcome distribution of the ideal circuit**, from the circuit of the core. -/
theorem ideal_eq_toCircuit [DecidableEq Out] (h : C.LocalOn Γ cell) (o : Out) :
    C.ideal o = ∑ m, ∑ x with C.read m x = o,
      (outcome ((C.toCircuit h).krausFamily KrausGate.ev) (C.toCircuitMem h)
        C.inState m x x).re := by
  simp only [outcome_toCircuit, ideal_eq_outcome]

end CMCircuit

end HilbertStrip
