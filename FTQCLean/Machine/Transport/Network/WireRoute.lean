/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireNetwork
import FTQCLean.Machine.Transport.Array.Data

/-!
# Paying contracted wires from actual motion

Crossings of every cut can only decrease when replacing an atom's
route by straight wires between its contacts and erasing broken
wires. A potential from the current configuration to the next contact
accounts for each move exactly once. This comparison is deterministic
and applies to an arbitrary realized sequence of dephasing flags.
-/

open Finset

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {R : List (MaskedLayer A)}
  {pos : δ → Point} {d k : ℕ}

private theorem crosses_triangle (U : Finset Point) (p q r : Point) :
    crosses U (p, r) ≤ crosses U (p, q) + crosses U (q, r) := by
  by_cases hp : p ∈ U <;> by_cases hq : q ∈ U <;> by_cases hr : r ∈ U <;>
    simp [crosses, hp, hq, hr]

private theorem advance_crossings (U : Finset Point) (p q t : A → Point)
    (B : MaskedLayer A) (R : List (MaskedLayer A)) (S : Finset A) :
    let s := fun i => if i ∈ S then p i else q i
    crossings (moveLinks p s) U + crossings (moveLinks s (intactEnd B R s q)) U ≤
      crossings (moveLinks p t) U + crossings (moveLinks t q) U := by
  intro s
  simp only [crossings, sum_moveLinks, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · by_cases hm : B.mask i = 0 ∧ MaskedLayer.intactFuture R i
    · simpa [s, hi, intactEnd, hm, crosses] using crosses_triangle U (p i) (t i) (q i)
    simp [s, hi, intactEnd, hm, crosses]
  simpa [s, hi, intactEnd, crosses] using crosses_triangle U (p i) (t i) (q i)

private theorem cost_step (params : Params) (c : Conf A) (o : Op A) (U : Finset Point) :
    crossings (contacts c.pos o) U +
      crossings (moveLinks c.pos ((Machine params A).next c o).pos) U =
        crossings (stepLinks c o) U := by
  have h : crossings (moveLinks c.pos c.pos) U = 0 := by simp [crossings_moveLinks]
  cases o with
  | move => exact zero_add _
  | rydberg ps =>
    exact (congrArg (crossings (pulseLinks c.pos ps) U + ·) h).trans (add_zero _)
  | _ => exact (congrArg (0 + ·) h).trans (zero_add 0)

/-- The incoming route to the first contact can also be paid for,
even though the entanglement converse does not need this route. -/
theorem crossings_wire_route (h : Aligned params c σ R) (U : Finset Point) :
    crossings (moveLinks c.pos (nextContact params c σ)) U +
      crossings (wireNetwork params c σ R) U ≤ crossings (links params c σ) U := by
  induction σ generalizing c R with
  | nil => simp [nextContact, wireNetwork, crossings_moveLinks, links]
  | cons o σ ih =>
    cases R with
    | nil => exact False.elim ((List.cons_ne_nil _ _) h.symm)
    | cons B R =>
      let t := (Machine params A).next c o
      let q := nextContact params t σ
      have ht := ih (c := t) (R := R) (List.cons.inj h).2
      have hm := advance_crossings U c.pos q t.pos B R (coupled o)
      have he := cost_step params c o U
      simp only [wireNetwork, nextContact, links, crossings_append]
      unfold q t at *
      dsimp only at hm
      omega

/-- A spatial demand for the realized network also holds for the
full movement and interaction schedule. -/
theorem CutDemand.route (hc : CutDemand pos (wireNetwork params c σ R) d k)
    (ha : Aligned params c σ R) : CutDemand pos (links params c σ) d k := by
  intro F hf
  exact (hc F hf).trans (sum_le_sum fun U _ =>
    (Nat.le_add_left ..).trans (crossings_wire_route ha U))

end AtomArray.Transport
