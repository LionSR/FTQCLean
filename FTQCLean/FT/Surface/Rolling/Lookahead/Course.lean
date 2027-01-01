/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Route
import FTQCLean.FT.Surface.Rolling.Lookahead.Interior

/-!
# The traversal fits the square without extra rounds

The entry and exit pieces each have length b + 2. There
are n stages between them. They need no extra holds and use
exactly the measurement slots of the existing preparation.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ}

abbrev rounds (m : ℕ) := Fintype.card (Qubit m m)

def path (m b : ℕ) (k : ℕ) := left m (b + 2 + k)

noncomputable def target (m b : ℕ) := aim (square m).x (path m b)

abbrev Hit (m : ℕ) := Fin (rounds m + 1) → RZ m m → Prop

def Full (m b n : ℕ) (f : Hit m) : Prop := Covers b (m + 1) n (target m b) f

theorem room (size : n + 2 * (b + 2) = m + 1) :
    tick b (m + 1) n ≤ rounds m + 1 := by
  apply (fits size).trans
  simp only [rounds, Qubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

theorem target_eq (k : ℕ) (h : b + 2 + k < m) :
    target m b k = Pi.single (detector (m := m) ⟨b + 2 + k,h⟩) 1 := by
  change HZ m m *ᵥ left m (b + 2 + (k + 1)) = _
  rw [← add_assoc]
  exact syndrome ⟨b + 2 + k,h⟩

noncomputable def word (b n : ℕ) (f : Hit m) :=
  recordAt (square m).x b (m + 1) n (path m b) f

theorem travel {f : Hit m} (size : n + 2 * (b + 2) = m + 1)
    (hits : Full m b n f) :
    (square m).x.state true
      (path m b 0 + final (emitted (square m).x.H (word b n f) b)) =
        (square m).x.state true (path m b n) := by
  refine traverse (square m).x b (m + 1) n (path m b) f (room size) ?_ ?_ hits
    (far (m := m) (a := b + 2 + n) (by omega) (by omega)) ?_
  · intro k hk
    exact link (m := m) (b := b) (a := b + 2 + k) (by omega) (by omega)
  · intro k hk
    exact ⟨_, target_eq (m := m) (b := b) k (by omega)⟩
  change hammingNorm (HZ m m *ᵥ left m (b + 2 + n)) = 1
  rw [singleton (by omega) (by omega), hammingNorm_single _ one_ne_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
