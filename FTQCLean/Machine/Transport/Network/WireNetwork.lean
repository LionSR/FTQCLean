/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireFlux

/-!
# A spatial network after revealing the dephasings

Contract each atom's trajectory to the straight segment between successive
interactions or the last interaction and the output. There is no incoming
link before the first interaction. A dephasing anywhere along a segment
removes that whole link. Each two-atom gate contributes just one contact.
-/

open Finset Symp AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A I : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {L : List (MaskedLayer A)}

/-- A list of masked layers emits precisely the specified schedule of operations. -/
def Aligned (params : Params) (c : Conf A) (σ : List (Op A)) (L : List (MaskedLayer A)) : Prop :=
  L.map MaskedLayer.gates = List.map (β := FlatCircuit A)
    (fun o : Op A => (Machine params A).emit c o) σ

/-- Location of each site's next interaction, defaulting to the output. -/
def nextContact (params : Params) (c : Conf A) : List (Op A) → A → Point
  | [] => c.pos
  | o :: r => fun i => if i ∈ coupled o then c.pos i
      else nextContact params ((Machine params A).next c o) r i

/-- Surviving physical links, with multiplicities. We keep zero-length
links to simplify the accounting. -/
noncomputable def wireNetwork (params : Params) (c : Conf A) :
    List (Op A) → List (MaskedLayer A) → List Link
  | o :: r, B :: R =>
    let d := (Machine params A).next c o
    let p := nextContact params c (o :: r)
    let q := nextContact params d r
    contacts c.pos o ++ moveLinks p (intactEnd B R p q) ++ wireNetwork params d r R
  | _, _ => []

/-- The change in all commutators of the chosen representatives inside
any fixed region factors through the surviving links across its boundary. -/
theorem network_flux (hr : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ L) (U : Finset Point) {v w : I → Symp A F2}
    (ht : ∀ j, Trail L (v j) (w j)) :
    FormFlux (crossings (wireNetwork params c σ L) U)
      (cutTable (nextContact params c σ) U v) (cutTable (Conf.pos tr.finalConf) U w) := by
  induction σ generalizing c tr L v with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    have hL : L = [] := List.map_eq_nil_iff.mp (show L.map MaskedLayer.gates = [] from ha)
    subst L
    have he : v = w := funext fun j => ht j
    rw [he]
    exact .refl _
  | cons o r ih =>
    obtain ⟨hv, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    cases L with
    | nil => exact False.elim ((List.cons_ne_nil _ _) ha.symm)
    | cons B R =>
      replace ha := List.cons.inj ha
      simp only [Trail, ha.1] at ht
      choose y hy hm ht' using ht
      let p := nextContact params c (o :: r)
      let q := nextContact params ((Machine params A).next c o) r
      have hp : ∀ i ∈ coupled o, p i = c.pos i := by
        intro i hi
        simp [p, nextContact, hi]
      have hg := contact_flux hv U hp hy
      have hw := wire_flux p q U hm ht'
      rw [wireNetwork, crossings_append, crossings_append]
      exact (hg.trans hw).trans (ih hr' ha.2 ht')

end AtomArray.Transport
