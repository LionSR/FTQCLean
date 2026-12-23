/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Budget

/-!
# One layout for all inputs and tests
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

open Selector Release

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r (J ⊕ B))] (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (x : Q)

def cold (P : Book G S m) (r : ℕ) (u : Net G J start (grid Q A)) (B : Ports) (x : Q) :=
  memory x (bankOut P r u B).ticks (bankOut P r u B).ticks_pos

def beforeGates (r : ℕ) [DecidableEq (sites m r (J ⊕ B))]
    (a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)) :=
  let _ := occupied (A := A) (S := S) r
  (finished (cold P r u B x) (bankOut P r u B) (receiving P r p) a).packed

def layout (Y : JointBackend (menu G x) H n)
    (q : Y.compiler.Schedule (beforeGates P u p x r a) true) : Panel H A B :=
  ⟨_, _, Ports.of _, q.rows, fromPin S A r (cold P r u B x), R.ballot r B⟩

omit [DecidableEq J] [Nonempty B] [Fintype J] in
theorem before_timed
    (hm : (original (bankOut P r u B) (receiving P r p) a).events.Nodup)
    (ht : (original (bankOut P r u B) (receiving P r p) a).Timed) :
    (beforeGates P u p x r a).Numbered ∧ (beforeGates P u p x r a).Timed := by
  let _ := occupied (S := S) (A := A) r
  have hh := finished_time (cold P r u B x) (bankOut P r u B) (receiving P r p) a ht rfl
  exact ⟨Net.packed_numbered (finished_once _ _ _ _ hm), (Net.packed_timed _).mpr hh.1⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
