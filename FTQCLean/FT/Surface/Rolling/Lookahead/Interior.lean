/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Row
import FTQCLean.FT.Surface.Rolling.Decoder.Stage

/-!
# Interior distance from the two complementary paths

If a short data word removed a single interior syndrome, it
would close both parts of the logical row at weight strictly
below distance. Both closed words would have to be logically
trivial, contradicting their sum.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b a : ℕ}

theorem far (lo : b + 1 < a) (hi : a + (b + 1) < m + 1) :
    Deep (HZ m m) b (HZ m m *ᵥ left m a) := by
  intro x hx h
  have eq : HZ m m *ᵥ (left m a + x) = 0 := by
    rw [Matrix.mulVec_add, h, F2.vec_add_self]
  have eq' : HZ m m *ᵥ (right m a + x) = 0 := by
    rw [right, add_assoc, Matrix.mulVec_add, eq, HZ_xL, add_zero]
  obtain ⟨u,v⟩ := lengths (m := m) a (by omega)
  have s := protX m m _ eq (by have := hammingNorm_add_le (left m a) x; omega)
  have t := protX m m _ eq' (by have := hammingNorm_add_le (right m a) x; omega)
  rw [right, add_assoc, dotProduct_add, s, add_zero, dotProduct_comm, xL_zL] at t
  exact one_ne_zero t

theorem singleton (pos : 0 < a) (h : a < m + 1) :
    HZ m m *ᵥ left m a = Pi.single (detector (m := m) ⟨a - 1, by omega⟩) 1 := by
  have e := syndrome (m := m) ⟨a - 1, by omega⟩
  rwa [show (⟨a - 1, by omega⟩ : Fin m).val + 1 = a by simp; omega] at e

theorem double {E : Type} [Fintype E] [DecidableEq E] {x y : E} (ne : x ≠ y) :
    hammingNorm ((Pi.single x 1 : E → F2) + Pi.single y 1) = 2 := by
  have e : F2.support ((Pi.single x 1 : E → F2) + Pi.single y 1) = {x,y} := by
    ext q
    by_cases h : q = x
    · subst q
      simp [ne]
    simp [Pi.single_apply, h]
  rw [← F2.card_support, e, card_pair ne]

theorem link (lo : b + 1 < a) (hi : a + 1 + (b + 1) < m + 1) :
    Link (square m).x b (left m a) (left m (a + 1)) := by
  have d : hammingNorm (left m a + left m (a + 1)) = 1 := by
    rw [step (m := m) ⟨a, by omega⟩, hammingNorm_single _ one_ne_zero]
  refine ⟨show 2 < m + 1 by omega, d, far lo (by omega), far (by omega) hi, ?_⟩
  change Neighbor (HZ m m) (HZ m m *ᵥ left m a) (HZ m m *ᵥ left m (a + 1))
  refine ⟨?_, ?_, ?_, ⟨_,d,Matrix.mulVec_add _ _ _⟩⟩
  · rw [singleton (by omega) (by omega), hammingNorm_single _ one_ne_zero]
  · rw [singleton (by omega) (by omega), hammingNorm_single _ one_ne_zero]
  rw [singleton (by omega) (by omega), singleton (by omega) (by omega)]
  apply double
  simp [detector, Fin.ext_iff]
  omega

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
