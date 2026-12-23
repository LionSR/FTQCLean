/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Report

/-!
# An ideal comparison measurement between the actual and logical results
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    {L : Reader G S m} {e : A ↪ J} {o : B ↪ J} {u : Net G J A B}
    {t : Chain m w r (gates e)} {s : Chain m w r (gates o)}
    {F : Finset (J × Address m r)}

variable [Finite O] [DecidableEq O]

theorem local_read (g : Observed c v P R u (Terminal.root G o) s)
    (hs : s.project F = ∅) (L : Reader G S m) (e : A ↪ J)
    (x : Wire A Q) (f : Wire B Q → O) (d : Hardware G (sites m r J)) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := Entrance.compile P L r e u
    born (f ∘ R.ballot r B) (((T.finish b).run a d).map
      (density (repetition S r x))) =
      born f ((repeatedRead c v r B).map
        ((b.run a d).map (density (repetition S r x)))) := by
  intro a T b
  have hh := (g.report hs f).prior (compile_prefixed P L r e u a) d
  rw [density, ← KrausFamily.map_comp, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  rw [born, born, trace_dual, trace_dual, pull_comp, pull_comp, pull_comp, hh z]

omit [Nonempty B] [Finite O] in
theorem local_compare (h : Compares c v P L u e t)
    (ht : t.project F = ∅) (x : Wire A Q) (f : Wire B Q → O)
    (d : Hardware G (sites m r J)) :
    let a := flatten m r (marks F)
    let b := Entrance.compile P L r e u
    born f ((repeatedRead c v r B).map
      ((b.run a d).map (density (repetition S r x)))) = expected u x f := by
  intro a b
  exact h.born ht (b.run_tp a d) (.inr ⟨d, rfl⟩) x f

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
