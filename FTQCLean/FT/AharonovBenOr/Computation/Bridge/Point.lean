/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Reference

/-!
# Changing the alphabet at the first occupied gates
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

variable (a : Adapter Q (words E T))

theorem lifted (u : Net G J A B) (h : J → Bool)
    (p : InputMap.Plan T (grid A E)) (y : Wire (grid A E) T)
    (x : Wire A Q) (hy : InputMap.value p y = a.load x)
    {K : Device T (grid A E) (grid B E)}
    (hk : ((a.expand u).primeInputs p).Supports ((InputMap.alphabet (a.gates G)).intact _) h K) :
    ∃ M, Point.Matches y (a.load x) K.adjoint.map M ∧
      gather M ∈ (u.guard a).full ((G.guard a).intact _) h ∧
      a.lowerPull (gather M) ∈ u.full (G.intact J) h ∧
      a.lowerPull (gather M) 1 x x = 1 := by
  obtain ⟨M, hm, he⟩ := Net.prime_full _ p h y hk.mem
  rw [hy] at he
  have hh := Net.unroll_full h (u.guard a) hm
  refine ⟨_, he, hh, lower_full a u h hh, ?_⟩
  rw [a.lowerPull_apply, a.pack_pull, unpack_one, gather_one, blocks, Matrix.submatrix_apply]
  change M 1 (a.load x) (a.load x) = 1
  rw [← he, pull_one _ hk.tp, Matrix.one_apply_eq]

theorem later (u : Net G J B B) (h : J → Bool)
    {K : Device T (grid B E) (grid B E)}
    (hk : ((a.expand u).primeInputs none).Supports ((InputMap.alphabet (a.gates G)).intact _)
      h K) :
    gather K.adjoint.map ∈ (u.guard a).full ((G.guard a).intact _) h ∧
      gather K.adjoint.map 1 = 1 := by
  have hm := hk.mem
  rw [Net.prime_none] at hm
  refine ⟨Net.unroll_full h (u.guard a) hm, ?_⟩
  rw [gather_one, pull_one _ hk.tp, blocks, Matrix.submatrix_one_equiv]

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
