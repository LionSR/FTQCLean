/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Compression

/-!
# The comparison after a fixed input need only preserve one diagonal entry
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable [DecidableEq O] [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)]
    {u : Net G J start B} {t : Chain m w r (univ : Finset J)}

theorem closed (ht : Strong c v P u t)
    {F : Finset (sites m r J)} (he : t.coarse (slotsWire m r J) F = ∅)
    (y : Wire (region S r start) Q) (f : Wire B Q → O)
    {L : Pull Q (region S r start) (region S r B)}
    (hl : L ∈ (P.compile r u).full (G.intact _) (fun j => decide (j ∈ F)))
    (hn : L 1 y y = 1) (z : O) :
    (L ((repeatedRead c v r B).adjoint.map (test f z)) y y).re = u.expected f z := by
  have hh := region_empty S start r ⟨fun i => Empty.elim i⟩
  let _ : Unique (Wire (region S r start) Q) :=
    ⟨⟨y⟩, fun _ => funext fun i => (hh.false i).elim⟩
  have ho : L 1 = 1 := by
    ext i j
    rw [Subsingleton.elim i y, Subsingleton.elim j y, Matrix.one_apply_eq, hn]
  rw [← slot_record F] at hl
  have hp := ht _ he L hl ho (test f z)
  rw [Net.expected, born, Terminal.Records.mass_at, ← hp,
    ← (repeatedEncode c r start).trace_map_mul, repeated_closed,
    Matrix.one_mul, Matrix.trace, Fintype.sum_unique]
  rfl

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
