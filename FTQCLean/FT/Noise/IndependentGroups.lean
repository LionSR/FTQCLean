/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ForcedFaults
import FTQCLean.FT.Noise.Majority

/-!
# Independent faults grouped into disjoint blocks

The indicators that a block contains at least one fault are themselves
independent. The blocks may have different sizes or be empty, and need
not cover the sample space. We prove the identity for the whole law by
testing the probabilities of missing arbitrary collections of blocks.
The rates enter algebraically, so the identity does not need interval
hypotheses.
-/

open Finset

namespace IsLocalStochastic

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Expectations under the law of a random set. -/
theorem sum_mul_mapLaw (w : Ω → ℝ) (A : Ω → Finset X) (f : Finset X → ℝ) :
    ∑ S, f S * mapLaw w A S = ∑ ω, f (A ω) * w ω := by
  rw [← sum_fiberwise univ A (fun ω => f (A ω) * w ω)]
  refine sum_congr rfl fun S _ => ?_
  rw [mapLaw, mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.mp hω).2]

/-- A law on subsets is determined by the probabilities of avoiding
each test set. This is finite inclusion-exclusion in triangular form. -/
theorem eq_of_avoid {w v : Finset X → ℝ}
    (h : ∀ A : Finset X, ∑ S with Disjoint A S, w S = ∑ S with Disjoint A S, v S) :
    w = v := by
  funext B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    let R := univ.filter fun S : Finset X => Disjoint Bᶜ S
    have mem (S : Finset X) : S ∈ R ↔ S ⊆ B := by
      simp only [R, mem_filter, mem_univ, true_and, ← subset_compl_iff_disjoint_left,
        compl_compl]
    have hm := (mem B).mpr (Subset.rfl)
    have eq : ∑ S ∈ R.erase B, w S = ∑ S ∈ R.erase B, v S := by
      refine sum_congr rfl fun S hs => ih S ?_
      obtain ⟨hne, hS⟩ := mem_erase.mp hs
      exact ⟨(mem S).mp hS, fun h => hne (Subset.antisymm ((mem S).mp hS) h)⟩
    have total : ∑ S ∈ R, w S = ∑ S ∈ R, v S := h Bᶜ
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ v hm, eq] at total
    exact add_right_cancel total

omit [Fintype X] [DecidableEq Y] in
/-- Indices of the blocks containing at least one mark. -/
def hitBlocks (G : Y → Finset X) (S : Finset X) : Finset Y :=
  univ.filter fun i => ¬ Disjoint (G i) S

omit [Fintype X] [DecidableEq Y] in
theorem mem_hitBlocks {G : Y → Finset X} {S : Finset X} {i : Y} :
    i ∈ hitBlocks G S ↔ ¬ Disjoint (G i) S := by
  simp [hitBlocks]

omit [Fintype X] [DecidableEq Y] in
theorem disjoint_hitBlocks (G : Y → Finset X) (A : Finset Y) (S : Finset X) :
    Disjoint A (hitBlocks G S) ↔ Disjoint (A.biUnion G) S := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h x hx hxS
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact h hi (mem_hitBlocks.mpr fun hd => disjoint_left.mp hd hxi hxS)
  · intro h i hi hhit
    exact mem_hitBlocks.mp hhit (disjoint_left.mpr fun _ hx => h (mem_biUnion.mpr ⟨i, hi, hx⟩))

private theorem avoid (q : X → ℝ) (A : Finset X) :
    ∑ S with Disjoint A S, faultWeight q S = ∏ i ∈ A, (1 - q i) := by
  simpa using sum_faultWeight_forced q (S := ∅) (Z := A) (by simp)

/-- **Disjoint blocks of independent trials.** The OR of all trials in
each block has the product distribution with the indicated rates. -/
theorem hitBlocks_law (q : X → ℝ) (G : Y → Finset X)
    (hd : Pairwise fun i j => Disjoint (G i) (G j)) :
    mapLaw (faultWeight q) (hitBlocks G) =
      faultWeight (fun i => 1 - ∏ x ∈ G i, (1 - q x)) := by
  apply eq_of_avoid
  intro A
  rw [sum_mapLaw, avoid]
  have he : (univ.filter fun S => Disjoint A (hitBlocks G S)) =
      univ.filter fun S => Disjoint (A.biUnion G) S := by
    ext S
    simp [disjoint_hitBlocks]
  rw [he, avoid, prod_biUnion (show (A : Set Y).PairwiseDisjoint G from
    fun _ _ _ _ hij => hd hij)]
  simp only [sub_sub_cancel]

end IsLocalStochastic
