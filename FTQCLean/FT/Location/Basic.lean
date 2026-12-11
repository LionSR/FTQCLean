/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Finset.Sum

/-!
# Circuits with a static type of locations, at the operator level

This file fixes what the fault-tolerance layer assumes of a circuit, independently of any
syntax of circuits, of codes and of Pauli operators.

A `LocCircuit R Slot W` has a type `Loc` of locations (the index type of `Slot`), for every
location `l` a module `Slot l` of operators that can be put at `l`, and an evaluation
`eval : MultilinearMap (RingHom.id R) Slot W` into a module `W` of operators of the whole
circuit. For every location it also records the submodule `good l` of the operators that count
as *fault-free* at `l`. This is a subspace and not a single operator because of the persistent
environment of adversarial noise: a fault-free location acts as its ideal gate tensored with an
arbitrary operator on the environment, and after one level of decoding the syndrome registers of
the code have joined the environment.

A family `N : ∀ l, Slot l` of operators is *faulty at most on* a fault path `Φ : Finset Loc`
(`C.Supported Φ N`) if `N l` is fault-free for every `l ∉ Φ`. A specification of the circuit is
a family `P : Finset Loc → Submodule R W`; the circuit satisfies it (`C.Satisfies P`) if every
family faulty at most on `Φ` evaluates into `P Φ`. All fault-tolerance properties of gadgets are
of this form, with `P Φ` depending on the number of elements of `Φ`: the admissible operators
form a linear subspace, so that it suffices to check a property on a spanning set of faults.

Circuits compose: `LocCircuit.comp m C₂ C₁` lives on the disjoint union of the locations of `C₁`
and `C₂`, and evaluates to `m (C₂.eval _) (C₁.eval _)` for a bilinear map `m` (the product of
operators for sequential composition, the Kronecker product for parallel composition). A fault
path of the composite is a pair of fault paths, and the numbers of faults add up. A measurement
with classical control is a family of circuits on the same locations indexed by the classical
record (the *branches*); nothing in this file depends on how branches are indexed.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1
(locations and fault paths), Sections 10.2-10.3 and 14.1 (what is assumed of faulty and of
fault-free locations).

## Main definitions

* `LocCircuit R Slot W`: a multilinear evaluation with fault-free subspaces.
* `LocCircuit.Supported`: a family of operators is faulty at most on a fault path.
* `LocCircuit.Satisfies`: a specification indexed by fault paths holds.
* `LocCircuit.single`: the circuit with one location.
* `LocCircuit.comp`: composition along a bilinear map, on the sum of the location types.

## Main statements

* `LocCircuit.supported_comp_iff`: fault paths of a composite are pairs of fault paths.
* `LocCircuit.Satisfies.comp`: specifications compose.
-/

open Finset

/-- A circuit with locations indexed by `Loc`, seen at the operator level: the operator of the
whole circuit is a multilinear function `eval` of the operators put at the locations, and
`good l` is the subspace of the operators that are fault-free at the location `l`. -/
structure LocCircuit (R : Type*) [CommSemiring R] {Loc : Type*} (Slot : Loc → Type*)
    [∀ l, AddCommMonoid (Slot l)] [∀ l, Module R (Slot l)]
    (W : Type*) [AddCommMonoid W] [Module R W] where
  /-- The operators that count as fault-free at a location. -/
  good : ∀ l, Submodule R (Slot l)
  /-- The operator of the circuit as a multilinear function of the operators at its locations. -/
  eval : MultilinearMap (RingHom.id R) Slot W

namespace LocCircuit

section Basic

variable {R : Type*} [CommSemiring R] {Loc : Type*} {Slot : Loc → Type*}
  [∀ l, AddCommMonoid (Slot l)] [∀ l, Module R (Slot l)]
  {W : Type*} [AddCommMonoid W] [Module R W]

/-- The family `N` of operators is faulty at most on the fault path `Φ`: outside `Φ` every
operator is fault-free (Gottesman, Definition 10.2, p. 161, and Definition 14.1, p. 246). -/
def Supported (C : LocCircuit R Slot W) (Φ : Finset Loc) (N : ∀ l, Slot l) : Prop :=
  ∀ l, l ∉ Φ → N l ∈ C.good l

theorem Supported.mono {C : LocCircuit R Slot W} {Φ Ψ : Finset Loc} {N : ∀ l, Slot l}
    (h : C.Supported Φ N) (hΦΨ : Φ ⊆ Ψ) : C.Supported Ψ N :=
  fun l hl => h l fun hlΦ => hl (hΦΨ hlΦ)

/-- Replacing a fault-free family by arbitrary operators on `Φ` gives a family that is faulty at
most on `Φ`. -/
theorem supported_piecewise [DecidableEq Loc] (C : LocCircuit R Slot W) (Φ : Finset Loc)
    (N : ∀ l, Slot l) {g : ∀ l, Slot l} (hg : ∀ l, g l ∈ C.good l) :
    C.Supported Φ (Φ.piecewise N g) := by
  intro l hl
  rw [piecewise_eq_of_notMem _ _ _ hl]
  exact hg l

/-- The circuit satisfies the specification `P`: whenever the operators are faulty at most on
`Φ`, the operator of the circuit lies in the subspace `P Φ`. -/
def Satisfies (C : LocCircuit R Slot W) (P : Finset Loc → Submodule R W) : Prop :=
  ∀ (Φ : Finset Loc) (N : ∀ l, Slot l), C.Supported Φ N → C.eval N ∈ P Φ

theorem Satisfies.mono {C : LocCircuit R Slot W} {P Q : Finset Loc → Submodule R W}
    (h : C.Satisfies P) (hPQ : ∀ Φ, P Φ ≤ Q Φ) : C.Satisfies Q :=
  fun Φ N hN => hPQ Φ (h Φ N hN)

/-- The circuit with a single location, whose operator is the operator at that location. -/
def single (g : Submodule R W) : LocCircuit R (fun _ : Unit => W) W where
  good _ := g
  eval := MultilinearMap.ofSubsingleton (RingHom.id R) W W () LinearMap.id

@[simp]
theorem single_eval (g : Submodule R W) (N : Unit → W) : (single g).eval N = N () := rfl

@[simp]
theorem single_good (g : Submodule R W) (l : Unit) : (single g).good l = g := rfl

end Basic

section Comp

variable {R : Type*} [CommSemiring R] {Loc₁ Loc₂ : Type*} {Slot : Loc₁ ⊕ Loc₂ → Type*}
  [∀ l, AddCommMonoid (Slot l)] [∀ l, Module R (Slot l)]
  {W₁ W₂ W : Type*} [AddCommMonoid W₁] [Module R W₁] [AddCommMonoid W₂] [Module R W₂]
  [AddCommMonoid W] [Module R W]

/-- Composition of two circuits along a bilinear map `m`: the locations are the disjoint union
of the locations of `C₁` and of `C₂`, and the operator is `m (C₂.eval _) (C₁.eval _)`. With `m`
the product of operators this is `C₁` followed by `C₂`; with `m` a Kronecker product it is the
two circuits side by side. -/
def comp (m : W₂ →ₗ[R] W₁ →ₗ[R] W) (C₂ : LocCircuit R (fun l : Loc₂ => Slot (.inr l)) W₂)
    (C₁ : LocCircuit R (fun l : Loc₁ => Slot (.inl l)) W₁) : LocCircuit R Slot W where
  good l :=
    match l with
    | .inl l => C₁.good l
    | .inr l => C₂.good l
  eval :=
    { toFun := fun N => m (C₂.eval fun l => N (.inr l)) (C₁.eval fun l => N (.inl l))
      map_update_add' := by
        let := Classical.decEq Loc₁
        let := Classical.decEq Loc₂
        rintro _ _ (_ | _) _ _ <;> simp
      map_update_smul' := by
        let := Classical.decEq Loc₁
        let := Classical.decEq Loc₂
        rintro _ _ (_ | _) _ _ <;> simp }

variable (m : W₂ →ₗ[R] W₁ →ₗ[R] W) (C₂ : LocCircuit R (fun l : Loc₂ => Slot (.inr l)) W₂)
  (C₁ : LocCircuit R (fun l : Loc₁ => Slot (.inl l)) W₁)

@[simp]
theorem comp_eval (N : ∀ l, Slot l) :
    (comp m C₂ C₁).eval N = m (C₂.eval fun l => N (.inr l)) (C₁.eval fun l => N (.inl l)) :=
  rfl

@[simp]
theorem comp_good_inl (l : Loc₁) : (comp m C₂ C₁).good (.inl l) = C₁.good l := rfl

@[simp]
theorem comp_good_inr (l : Loc₂) : (comp m C₂ C₁).good (.inr l) = C₂.good l := rfl

/-- A family of operators on a composite circuit is faulty at most on `Φ` exactly when its two
restrictions are faulty at most on the two parts `Φ.toLeft` and `Φ.toRight` of `Φ`. The numbers
of faults add up: `#Φ.toLeft + #Φ.toRight = #Φ` (`Finset.card_toLeft_add_card_toRight`). -/
theorem supported_comp_iff (Φ : Finset (Loc₁ ⊕ Loc₂)) (N : ∀ l, Slot l) :
    (comp m C₂ C₁).Supported Φ N ↔
      C₁.Supported Φ.toLeft (fun l => N (.inl l)) ∧
        C₂.Supported Φ.toRight (fun l => N (.inr l)) := by
  constructor
  · intro h
    exact ⟨fun l hl => h (.inl l) (by simpa using hl), fun l hl => h (.inr l) (by simpa using hl)⟩
  · rintro ⟨h₁, h₂⟩ (l | l) hl
    · exact h₁ l (by simpa using hl)
    · exact h₂ l (by simpa using hl)

variable {m C₂ C₁}

/-- Specifications compose: if `C₁` satisfies `P₁`, `C₂` satisfies `P₂`, and `m` maps
`P₂ Φ.toRight` and `P₁ Φ.toLeft` into `P Φ` for every fault path `Φ` of the composite, then the
composite satisfies `P`. -/
theorem Satisfies.comp {P₁ : Finset Loc₁ → Submodule R W₁} {P₂ : Finset Loc₂ → Submodule R W₂}
    {P : Finset (Loc₁ ⊕ Loc₂) → Submodule R W} (h₁ : C₁.Satisfies P₁) (h₂ : C₂.Satisfies P₂)
    (hm : ∀ Φ : Finset (Loc₁ ⊕ Loc₂), ∀ x ∈ P₂ Φ.toRight, ∀ y ∈ P₁ Φ.toLeft, m x y ∈ P Φ) :
    (LocCircuit.comp m C₂ C₁).Satisfies P := by
  intro Φ N hN
  obtain ⟨hN₁, hN₂⟩ := (supported_comp_iff m C₂ C₁ Φ N).mp hN
  exact hm Φ _ (h₂ _ _ hN₂) _ (h₁ _ _ hN₁)

end Comp

end LocCircuit
