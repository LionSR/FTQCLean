/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Pins

/-!
# The installed circuit includes both the selector and the terminal body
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

variable (g : Adapter Q (words E T)) (a : Adapter T (words X Q)) {Y : Alphabet T}

open Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ grid B X))]
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]
    (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q (grid A X))) (p : Net G J (grid Q (grid A X)) (grid B X))
    {d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))}
    (x : Q)

def bundle (r : ℕ)
    (d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))) :=
  let _ := occupied (A := grid A X) (S := S) r
  finished (cold P r u (grid B X) x) (bankOut P r u (grid B X)) (receiving P r p) d'

def schedule (r : ℕ) [DecidableEq (sites m r (J ⊕ grid B X))]
    (d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))) :=
  install g a (bundle P u p x r d') (fromPin S _ r (cold P r u (grid B X) x))

def panel (Z : JointBackend (InputMap.alphabet (g.gates (menu G x))) Y n)
    (q : Z.compiler.Schedule (schedule g a P u p x r d') true) : Seam.Panel Y A B :=
  display g a (bundle P u p x r d') (fromPin S _ r (cold P r u (grid B X) x))
    (R.ballot r (grid B X)) Z q

omit [DecidableEq J] [Fintype J] [Nonempty B] in
theorem occupied_rows
    (ho : (original (bankOut P r u (grid B X)) (receiving P r p) d').events.Nodup)
    (ht : (original (bankOut P r u (grid B X)) (receiving P r p) d').Timed) :
    (schedule g a P u p x r d').Numbered ∧ (schedule g a P u p x r d').Timed := by
  let _ := occupied (S := S) (A := grid A X) r
  have hh := finished_time (cold P r u (grid B X) x)
    (bankOut P r u (grid B X)) (receiving P r p) d' ht rfl
  exact ⟨install_numbered g a _ _ (finished_once _ _ _ _ ho), install_timed g a _ _ hh.1⟩

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
