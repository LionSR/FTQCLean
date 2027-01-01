/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Bound
import FTQCLean.FT.Surface.Rolling.Decoder.Motion

/-!
# What a continuation must pay on each visible row

The observable input to a solve is the raw word translated
by the frame committed before it. A later data increment
can change that word only through its syndrome.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
    (b : ℕ) (i : Fin (T + 2))

noncomputable def adjusted (j : Fin (T + 1)) := r j + H *ᵥ prior i.val (emitted H r b)

theorem forecast (j : Fin (T + 1)) (hj : j ∈ visible T i.val b) :
    let g := look H r b i.val
    flip g j = adjusted H r b i j + H *ᵥ movement i.val g j.castSucc := by
  intro g
  obtain ⟨l, u⟩ := (mem_filter.mp hj).2
  have a : (chart H T).Agrees i.val (emitted H r b) g :=
    fun v h => cut H r b i.val v (Nat.lt_succ_of_lt h)
  have e : FrameDem.record H g j.castSucc = r j :=
    look_tracks H r b i.val (on_tape H r b _) j u
  have v : flipE g j.castSucc = flip g j := by
    simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
  rw [FrameDem.record, decompose i.val _ _ l, ← frozen_frame H i.val a,
    Matrix.mulVec_add, v] at e
  rw [adjusted, ← e, add_assoc, add_comm _ (flip g j), add_assoc, F2.vec_add_self, add_zero]

theorem window_card : (visible T i.val b).card ≤ b + 1 := by
  let emb : Fin (T + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  rw [← card_map (f := emb)]
  apply le_trans (b := (Ico i.val (i.val + b + 1)).card)
  · apply card_le_card
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ht
    exact mem_Ico.mpr (mem_filter.mp hj).2
  rw [Nat.card_Ico]
  omega

theorem estimate (x : P → F2) :
    let g := look H r b i.val
    work i.val g + readCost i.val g ≤ hammingNorm x +
      ∑ j ∈ visible T i.val b, hammingNorm (adjusted H r b i j + H *ᵥ x) := by
  simpa only [adjusted, Matrix.mulVec_add, add_assoc] using budget H r b i x

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
