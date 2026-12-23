/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProcedureTests

/-!
# Channel-level translation between a recipe and its interpreter

The proof accepts implementations with different hidden records.
The input and output registers, physical marks, and resulting
completely positive maps are compared on the full matrix algebra.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S : Ports} {m : ℕ} {h : Fin m → Bool}

theorem reset_mixed {c : Coding Q S} {K : KrausFamily (words S Q) (words S Q)}
    (h : ∀ i, Reset c.cut c.encode (K.op i)) :
    ∃ ρ : Mat Q Q, K.map 1 = c.encode * ρ * c.encodeᴴ := by
  choose L he using fun i => (h i).1
  refine ⟨∑ i, L i * (L i)ᴴ, ?_⟩
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_one, he, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem Stage.via_channel {u : Stage G m S A B} (hd : u.events.Nodup)
    {W : Space (words S Q) B A}
    (hx : ∀ d, ∃ K : Device (words S Q) A B,
      (grouped u h d).map = K.map ∧ ∀ i, K.op i ∈ W) :
    grouping (u.path h) ≤ W := by
  apply (passes_iff hd h W).mp
  intro d i
  obtain ⟨K, he, hK⟩ := hx d
  exact channel_span he hK i

theorem Stage.via_single {u : Stage G m S one one} (hd : u.events.Nodup)
    {P : Mat (words S Q) (words S Q) → Prop}
    (hx : ∀ d, ∃ K : KrausFamily (words S Q) (words S Q),
      (singleRun u h d).map = K.map ∧ ∀ i, P (K.op i)) :
    grouping (u.path h) ≤ onBlocks P one := by
  apply (passes_iff hd h _).mp
  intro d i
  obtain ⟨K, he, hK⟩ := hx d
  let F := rebase (oneBasis (words S Q)) (oneBasis (words S Q))
  have hs : ∀ j, K.op j ∈ (onBlocks P one).comap F := by
    intro j
    exact Submodule.subset_span ⟨fun _ => K.op j, fun _ => hK j, (one_bank (K.op j)).symm⟩
  exact channel_span he hs i

theorem Repair.via_single {u : Stage G m S one one} {c : Coding Q S} (hd : u.events.Nodup)
    (quiet : ∀ d, ∃ K : KrausFamily (words S Q) (words S Q),
      (Stage.singleRun u (fun _ => false) d).map = K.map ∧ ∀ i, Reset c.cut c.encode (K.op i))
    (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 →
      ∀ d, ∃ K : KrausFamily (words S Q) (words S Q),
        (Stage.singleRun u h d).map = K.map ∧ ∀ i, ContainsErrors c.cut (K.op i)) :
    Repair c u :=
  ⟨Stage.via_single hd quiet, fun flag hf => Stage.via_single hd (noisy flag hf)⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
