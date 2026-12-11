/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.ManyBody.Sites.Support
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Forward support of a fault at an addressed unitary gate -/

open Matrix ManyBody
open scoped Matrix

namespace FTQCLean.AddressedFaultSupport

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The declared ports are the sites available to a faulty replacement.
The ideal operator is unitary and acts trivially outside these ports. -/
structure Gate (X : S → Type) [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] where
  ports : Finset S
  op : Matrix (Config X) (Config X) ℂ
  unitary : op ∈ Matrix.unitaryGroup (Config X) ℂ
  supported : op ∈ ManyBody.supportedOperators X ports

/-- The leftmost gate runs first. -/
def eval : List (Gate X) → Matrix (Config X) (Config X) ℂ
  | [] => 1
  | g :: gs => eval gs * g.op

theorem eval_append (gs hs : List (Gate X)) : eval (gs ++ hs) = eval hs * eval gs := by
  induction gs with
  | nil => simp [eval]
  | cons g gs ih => simp [eval, ih, Matrix.mul_assoc]

theorem eval_unitary (gs : List (Gate X)) : eval gs ∈ Matrix.unitaryGroup (Config X) ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.unitary

/-- A disjoint gate does not extend a disturbance. A gate that touches
the current region can transmit it to all of its ports. -/
def advance (R D : Finset S) : Finset S := if Disjoint R D then R else R ∪ D

/-- Follow a disturbance through the chronological gate suffix. -/
def forward : List (Gate X) → Finset S → Finset S
  | [], R => R
  | g :: gs, R => forward gs (advance R g.ports)

theorem forward_append (gs hs : List (Gate X)) (R : Finset S) :
    forward (gs ++ hs) R = forward hs (forward gs R) := by
  induction gs generalizing R with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- A region closed under all gates in a suffix contains the entire
forward support of any disturbance initially inside the region. -/
theorem forward_subset_of_closed (gs : List (Gate X)) {R T : Finset S}
    (hR : R ⊆ T) (hT : ∀ g ∈ gs, Disjoint T g.ports ∨ g.ports ⊆ T) :
    forward gs R ⊆ T := by
  induction gs generalizing R with
  | nil => exact hR
  | cons g gs ih =>
    apply ih _ (fun h hh => hT h (List.mem_cons_of_mem _ hh))
    unfold advance
    split
    · exact hR
    · rename_i h
      have hports : g.ports ⊆ T := by
        rcases hT g List.mem_cons_self with hd | hs
        · exact False.elim (h (Finset.disjoint_of_subset_left hR hd))
        · exact hs
      exact Finset.union_subset hR hports

private theorem gate_conj_mem (g : Gate X) {R : Finset S}
    {E : Matrix (Config X) (Config X) ℂ} (hE : E ∈ ManyBody.supportedOperators X R) :
    g.op * E * g.opᴴ ∈ ManyBody.supportedOperators X (advance R g.ports) := by
  unfold advance
  split
  · rename_i hd
    have hcomm := commute_of_mem_supportedOperators_of_disjoint g.supported hE hd.symm
    have hu : g.op * g.opᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp g.unitary
    rwa [hcomm.eq, Matrix.mul_assoc, hu, Matrix.mul_one]
  · have hu : g.op ∈ ManyBody.supportedOperators X (R ∪ g.ports) :=
      ManyBody.supportedOperators_mono Finset.subset_union_right g.supported
    have he : E ∈ ManyBody.supportedOperators X (R ∪ g.ports) :=
      ManyBody.supportedOperators_mono Finset.subset_union_left hE
    exact mul_mem (mul_mem hu he) (star_mem hu)

/-- Exact conjugation transports an arbitrary operator through an ideal
suffix, with forward support bounded by the addressed gate list. -/
theorem eval_conj_mem_forward (gs : List (Gate X)) {R : Finset S}
    {E : Matrix (Config X) (Config X) ℂ} (hE : E ∈ ManyBody.supportedOperators X R) :
    eval gs * E * (eval gs)ᴴ ∈ ManyBody.supportedOperators X (forward gs R) := by
  induction gs generalizing R E with
  | nil => simpa [eval, forward] using hE
  | cons g gs ih =>
    simpa only [eval, forward, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      ih (gate_conj_mem g hE)

/-- Replace a single addressed gate by any operator on its ports. For a
fixed Kraus index this transports its entire unnormalized contribution
to an output operator multiplying the ideal circuit on the left. -/
theorem replace_one (before after : List (Gate X)) (g : Gate X)
    (F : Matrix (Config X) (Config X) ℂ) (hF : F ∈ ManyBody.supportedOperators X g.ports) :
    ∃ E ∈ ManyBody.supportedOperators X (forward after g.ports),
      eval after * F * eval before = E * eval (before ++ g :: after) := by
  have hlocal : F * g.opᴴ ∈ ManyBody.supportedOperators X g.ports :=
    mul_mem hF (star_mem g.supported)
  have hafter : (eval after)ᴴ * eval after = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary after)
  have hg : g.opᴴ * g.op = 1 := Matrix.mem_unitaryGroup_iff'.mp g.unitary
  refine ⟨eval after * (F * g.opᴴ) * (eval after)ᴴ, eval_conj_mem_forward after hlocal, ?_⟩
  rw [eval_append, eval]
  symm
  calc
    _ = eval after * (F * g.opᴴ) * ((eval after)ᴴ * eval after) * g.op *
        eval before := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hafter, Matrix.mul_one]; simp [Matrix.mul_assoc, hg]

end FTQCLean.AddressedFaultSupport
