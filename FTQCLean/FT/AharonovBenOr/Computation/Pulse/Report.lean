/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Retained
import FTQCLean.FT.AharonovBenOr.Computation.Input.Observable
import FTQCLean.FT.AharonovBenOr.Network.Basis.Timeline

/-!
# The observed distribution with real source and readout faults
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

omit [Nonempty A] [Finite O] in
theorem Observed.report (h : Observed c v P R u (Terminal.root G o) s)
    (hs : s.project F = ∅) (f : Wire B Q → O) :
    Observes ((Terminal.root G o).compile P R r) (P.compile r u)
      (flatten m r (marks F))
      (fun z => (repeatedRead c v r B).adjoint.map (test f z))
      (f ∘ R.ballot r B) := by
  apply h
  exact initial_test u o f fun j => by simp [bits, hs]

theorem joint_exact (h : Compares c v P L u e t)
    (g : Observed c v P R u (Terminal.root G o) s)
    (ht : t.project F = ∅) (hs : s.project F = ∅)
    (x : Wire A Q) (f : Wire B Q → O) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := Entrance.compile P L r e u
    ∀ (hn : (T.finish b).Timed) (d : (T.timeline b hn).Noise a),
      born (f ∘ R.ballot r B) (((T.timeline b hn).operate a d).map
        (density (repetition S r x))) = expected u x f := by
  intro a T b hn d
  obtain ⟨K, Y, hK, hY, hK', hY', he⟩ := T.factor b hn a d
  have hv := g.report hs f
  have hb := compile_prefixed P L r e u a
  rw [he, expected, density, density, ← KrausFamily.map_comp, ← KrausFamily.map_comp]
  funext z
  have hp := hv.before_loader hY' (pull_one _ hY) hb (b.response_le _ hK') z
  rw [born, born, trace_dual, trace_dual, pull_comp, pull_comp, pull_comp, hp,
    h F ht K hK (.inl hK') x]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
