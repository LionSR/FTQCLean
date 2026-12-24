/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Support
import QICLean.Circuit.Core.Parallel

/-!
# Gates from operators with a given support

In the circuit core a gate on a cell `D` is a Kraus family on the configurations of `D`, and the
layer that applies it acts by the placements `K ⊗ 1`. The circuits of this library are often given
by operators on the whole register together with their supports. This file turns such a family of
operators, all supported on `D`, into a gate on `D` whose placements are the given operators, and
describes the Kraus indices of the layers of the gates.

## Main definitions

* `QuantumCircuit.KrausGate.ofSupported`: the gate on `D` of a family of operators supported on `D`.
* `QuantumCircuit.Layer.ofCellsIndexEquiv`, `QuantumCircuit.Layer.singleIndexEquiv`: the indices of
  a layer of gates are the families of outcomes of the gates.

## Main statements

* `QuantumCircuit.KrausGate.place_ofSupported`: the placements of the gate are the given operators.
* `KrausFamily.map_eq_of_equiv`, `KrausFamily.isTP_iff_of_equiv`: families with the same operators
  up to a bijection of their indices have the same map, and one is trace preserving iff the other
  is.
-/

open Matrix ManyBody

namespace KrausFamily

variable {α β : Type} [Fintype α]

/-- Two Kraus families with the same operators, up to a bijection of their indices, have the same
map. -/
theorem map_eq_of_equiv {K K' : KrausFamily α β} (e : K.Index ≃ K'.Index)
    (h : ∀ i, K.op i = K'.op (e i)) : K.map = K'.map := by
  ext1 ρ
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  exact Fintype.sum_equiv e _ _ fun i => by rw [h i]

omit [Fintype α] in
/-- Trace preservation does not depend on the names of the indices. -/
theorem isTP_iff_of_equiv [DecidableEq α] [Fintype β] {K K' : KrausFamily α β}
    (e : K.Index ≃ K'.Index) (h : ∀ i, K.op i = K'.op (e i)) : K.IsTP ↔ K'.IsTP := by
  have : ∑ i, (K.op i)ᴴ * K.op i = ∑ i, (K'.op i)ᴴ * K'.op i :=
    Fintype.sum_equiv e _ _ fun i => by rw [h i]
  exact ⟨fun hK => this.symm.trans hK, fun hK => this.trans hK⟩

end KrausFamily

namespace QuantumCircuit

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type} [∀ s, DecidableEq (X s)]

/-- **The gate on `D` of a family of operators supported on `D`**: every operator is `K ⊗ 1` for an
operator `K` on the configurations of `D`, and these are the Kraus operators of the gate. -/
noncomputable def KrausGate.ofSupported (D : Finset S) {I : Type} [Fintype I]
    (A : I → Matrix (Config X) (Config X) ℂ) (h : ∀ i, (A i).IsSupportedOn D) :
    KrausGate D X X :=
  ⟨I, fun i => (isSupportedOn_iff_exists_placeOn.1 (h i)).choose⟩

/-- The placements of the gate of a family of supported operators are the given operators. -/
theorem KrausGate.place_ofSupported (D : Finset S) {I : Type} [Fintype I]
    (A : I → Matrix (Config X) (Config X) ℂ) (h : ∀ i, (A i).IsSupportedOn D) (i : I) :
    place D ((KrausGate.ofSupported D A h).op i) = A i :=
  (isSupportedOn_iff_exists_placeOn.1 (h i)).choose_spec.symm

namespace Layer

variable {Γ : Geometry S} {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]

omit [Fintype S] in
/-- An index of a layer of gates on disjoint cells is a family of outcomes of its gates. -/
def ofCellsIndexEquiv (cells : Finset Γ.Cell)
    (h : (cells : Set Γ.Cell).PairwiseDisjoint Γ.cell) (g : (b : cells) → G (Γ.cell b) X X) :
    (ofCells cells h g).Index ≃ ((b : cells) → GateFamily.Outcome (g b)) where
  toFun i := i.1
  invFun o := (o, fun _ => ())
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype S] in
/-- An index of a layer of one gate is an outcome of the gate. -/
def singleIndexEquiv (b : Γ.Cell) (g : G (Γ.cell b) X X) :
    (single b g).Index ≃ GateFamily.Outcome g where
  toFun i := i.1 ⟨b, Finset.mem_singleton_self b⟩
  invFun o := (fun x => by
    obtain ⟨c, hc⟩ := x
    obtain rfl := Finset.mem_singleton.1 hc
    exact o, fun _ => ())
  left_inv i := by
    refine Prod.ext (funext fun x => ?_) rfl
    obtain ⟨c, hc⟩ := x
    obtain rfl := Finset.mem_singleton.1 hc
    rfl
  right_inv _ := rfl

end Layer

end QuantumCircuit
