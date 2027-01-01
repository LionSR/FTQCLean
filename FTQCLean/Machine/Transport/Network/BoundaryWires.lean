/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskedTransfer
import FTQCLean.Machine.Transport.Network.WireNetwork

/-!
# Data boundaries for a temporal cut

One may insert a complete dephasing of every nondata site at either
boundary in the label test. This excludes one-ended wires, such as a
spare atom before its first interaction or after its final one.
-/

open Finset KrausFamily Symp

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {l r : List (Op A)} {L R : List (MaskedLayer A)}

/-- Sites incident to a previous contact or input and to a subsequent
contact or output. This upper bound on occupancy ignores dephasings. -/
def activeWires (g f : δ ↪ A) (l r : List (Op A)) : Finset A :=
  touched coupled (univ.map g) l ∩ touched coupled (univ.map f) r

namespace MaskedLayer

private noncomputable def boundary (g : δ ↪ A) : MaskedLayer A where
  gates := []
  hermitian := trivial
  weight := phaseLaw (fun i => if i ∈ univ.map g then 0 else 1 / 2)
  nonneg _ := phaseLaw_nonneg (fun _ => by split <;> norm_num)
    (fun _ => by split <;> norm_num) _
  total := sum_phaseLaw _
  mask i := if i ∈ univ.map g then 0 else 1
  kills v i hi hv := by
    have hn : i ∉ univ.map g := fun h => hi (ite_eq_left h)
    rw [character_phaseLaw]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ _, hv⟩) (by simp [hn])

private theorem boundary_back (g : δ ↪ A) (V : Submodule F2 (Symp A F2)) :
    back [boundary g] V = V ⊓ diagonalOff g := by
  change dephase (boundary g).mask V = _
  ext v
  change (v ∈ V ∧ ∀ i, (if i ∈ univ.map g then (0 : F2) else 1) ≠ 0 → x v i = 0) ↔
    (v ∈ V ∧ ∀ i ∉ univ.map g, x v i = 0)
  simp

private theorem boundary_past (g : δ ↪ A) (i : A) (ha : Aligned params c l L) :
    intactPast (boundary g :: L) i ↔
      intactPast L i ∧ i ∈ touched coupled (univ.map g) l := by
  induction l using List.reverseRecOn generalizing L with
  | nil =>
    have he : L = [] := List.map_eq_nil_iff.mp ha
    simp [he, intactPast, boundary, FlatCircuit.interactions]
  | append_singleton l o ih =>
    let emit : Op A → FlatCircuit A := fun p => (Machine params A).emit c p
    change L.map MaskedLayer.gates = (l ++ [o]).map emit at ha
    cases L using List.reverseRecOn with
    | nil => simp at ha
    | append_singleton L B =>
      simp only [List.map_append, List.map_singleton, List.append_singleton_inj] at ha
      obtain ⟨ha, he⟩ := ha
      have hb : B.gates.interactions = coupled o := by rw [he]; exact interactions_emit params c o
      rw [← List.cons_append, intactPast_snoc, intactPast_snoc, ih ha, hb,
        touched_append, touched_cons, touched_nil, mem_union]
      tauto

private theorem boundary_future (f : δ ↪ A) (i : A) (ha : Aligned params c r R) :
    intactFuture (R ++ [boundary f]) i ↔
      intactFuture R i ∧ i ∈ touched coupled (univ.map f) r := by
  induction r generalizing R with
  | nil =>
    have he : R = [] := List.map_eq_nil_iff.mp ha
    simp [he, intactFuture, boundary, FlatCircuit.interactions]
  | cons o r ih =>
    cases R with
    | nil => exact False.elim ((List.cons_ne_nil _ _) ha.symm)
    | cons B R =>
      replace ha := List.cons.inj ha
      have hb : B.gates.interactions = coupled o := by
        rw [ha.1]
        exact interactions_emit params c o
      rw [List.cons_append, intactFuture_cons, intactFuture_cons, ih ha.2, hb,
        touched_cons, mem_union]
      tauto

/-- A pair must occupy an unbroken wire connected at both ends. -/
theorem pairs_le_active (g f : δ ↪ A) (hl : Aligned params c l L) (hr : Aligned params c r R)
    (W : Submodule F2 (Symp δ F2)) :
    pairCount (back (L ++ R) (liftLabels f W) ⊓ diagonalOff g) ≤
      (intact L R ∩ activeWires g f l r).card := by
  have h := pairs_le_intact (boundary g :: L) (R ++ [boundary f]) (liftLabels f W)
  have he : intact (boundary g :: L) (R ++ [boundary f]) =
      intact L R ∩ activeWires g f l r := by
    ext i
    rw [mem_intact, boundary_past g i hl, boundary_future f i hr, mem_inter, mem_intact,
      activeWires, mem_inter]
    tauto
  have h' : liftLabels f W ⊓ diagonalOff f = liftLabels f W := inf_eq_left.mpr inf_le_left
  rw [he, List.cons_append, ← List.append_assoc, ← List.singleton_append, back_append,
    back_append, boundary_back, boundary_back, h'] at h
  exact h

end MaskedLayer

end AtomArray.Transport
