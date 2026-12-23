/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedIdle
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import Mathlib.Data.ZMod.Basic

/-!
# Absorbing a faulty qudit initializer at first touch

The gate prefix commutes with the local input operator. Right
multiplication at the first touching gate preserves its declared ports.
The column identity exposes the arbitrary initialized ket explicitly.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.FactoryInitialization

open AddressedFaultSupport (Gate eval eval_append)

variable {I G : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [NeZero p]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Op (I : Type) (p : ℕ) := Matrix (Word I p) (Word I p) ℂ
abbrev DitGate (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [NeZero p] :=
  Gate (fun _ : I => ZMod p)

/-- On the blank input column the operator supplies an arbitrary
one-dit ket, for one fixed output of the initializer's environment. -/
noncomputable def inputOp (s : I) (a : ZMod p → ℂ) : Op I p :=
  placeAt s (Matrix.of fun i j : ZMod p => if j = 0 then a i else 0)

/-- Literal amplitudes obtained by initializing the selected blank
dit while retaining every other input coordinate. -/
theorem initializedColumn (U : Op I p) (s : I) (a : ZMod p → ℂ)
    (y x : Word I p) (hx : x s = 0) :
    (U * inputOp p s a) y x = ∑ b, U y (Function.update x s b) * a b := by
  classical
  let B : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun i j => if j = 0 then a i else 0
  have ht : (placeAt (X := fun _ : I => ZMod p) s B)ᵀ = placeAt s Bᵀ := by
    ext u v
    rw [Matrix.transpose_apply, placeAt_apply, placeAt_apply, Matrix.transpose_apply]
    congr 1
    exact propext ⟨fun h _ hi => (h _ hi).symm, fun h _ hi => (h _ hi).symm⟩
  change (U * placeAt (X := fun _ : I => ZMod p) s B) y x = _
  rw [← Matrix.transpose_apply (M := U * placeAt (X := fun _ : I => ZMod p) s B),
    Matrix.transpose_mul, ht]
  change (placeAt s Bᵀ *ᵥ fun z => U y z) x = _
  rw [placeAt_mulVec_apply]
  simp only [Matrix.transpose_apply, B, Matrix.of_apply, hx, ite_true, mul_comm]

/-- A witness carries the real chronological cut and all port facts
needed to move an initialization operator to the named gate. -/
structure FirstTouch (address : G → DitGate I p) (gs : List G) (s : I) where
  before : List G
  gate : G
  after : List G
  cut : gs = before ++ gate :: after
  touches : s ∈ (address gate).ports
  untouched : ∀ g ∈ before, s ∉ (address g).ports

/-- A wire that occurs in the addressed list has a first touch. -/
theorem FirstTouch.exists_of_mem (address : G → DitGate I p) (gs : List G) (s : I)
    (h : ∃ g ∈ gs, s ∈ (address g).ports) : Nonempty (FirstTouch p address gs s) := by
  obtain ⟨before, gate, after, hcut, ht, untouched⟩ :=
    AddressedIdle.exists_first_touch address gs s h
  exact ⟨⟨before, gate, after, hcut, ht, untouched⟩⟩

variable {p} {address : G → DitGate I p} {gs : List G} {s : I}

/-- Right multiplication at the first touching gate implements the
faulty initializer on its original wire. -/
noncomputable def FirstTouch.replacement (f : FirstTouch p address gs s)
    (a : ZMod p → ℂ) : Op I p :=
  (address f.gate).op * inputOp p s a

theorem FirstTouch.replacement_supported (f : FirstTouch p address gs s) (a : ZMod p → ℂ) :
    f.replacement a ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) (address f.gate).ports := by
  exact mul_mem (address f.gate).supported
    (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr f.touches)
      (ManyBody.placeAt_mem_supportedOperators _ _))

/-- A supported input operator reaches the first gate on its site
with the earlier disjoint gates unchanged. -/
theorem FirstTouch.eval_prepend (f : FirstTouch p address gs s) (E : Op I p)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {s}) :
    eval (gs.map address) * E =
      eval (f.after.map address) * ((address f.gate).op * E) * eval (f.before.map address) := by
  have hcut := congrArg (fun l : List G => eval (l.map address)) f.cut
  rw [hcut, List.map_append, List.map_cons, eval_append, eval]
  simp only [Matrix.mul_assoc]
  rw [(AddressedIdle.commute_gap address f.before hE f.untouched).eq]

/-- Equality of the entire circuit operators for the initialized input
operator, with the original dirty output retained. -/
theorem FirstTouch.eval_replacement (f : FirstTouch p address gs s) (a : ZMod p → ℂ) :
    eval (gs.map address) * inputOp p s a =
      eval (f.after.map address) * f.replacement a * eval (f.before.map address) :=
  f.eval_prepend (inputOp p s a) (ManyBody.placeAt_mem_supportedOperators _ _)

end FTQCLean.AharonovBenOr.FactoryInitialization
