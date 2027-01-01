/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSSBasisExtension
import FTQCLean.Stabilizer.Concatenation.InterleavedIteration

/-!
# Exact distances for interleaved concatenation

New sharpening of the distance bound for the construction of
Yamasaki and Koashi (arXiv:2207.08826v3, Supplement, Theorem
`general_rate`). The two sector distances multiply separately as
lower bounds. One choice of logical bases attains both products at
every depth. Consequently the guaranteed distance is the minimum of
two products, which can be much larger than the product of the minima.
Here the products have explicit logical basis witnesses. The more
general tensor argument in `InterleavedTensor` proves equality for
arbitrary bases, including those without minimum-weight basis words.
-/

open Finset

namespace CSSCode

/-- Placing a word into a single logical column and encoding gives
a tensor product of words, with no cancellation across columns. -/
theorem encode_place {ι κ η : Type*} [Fintype κ] [DecidableEq κ]
    (v : ι → F2) (w : κ → η → F2) (k : κ) :
    encode w (placeColumn k v) = LinearCode.tensor v (w k) := by
  funext p
  simp [encode, placeColumn, LinearCode.tensor, ite_mul]

variable {Q K : ℕ → Type}

/-- Logical index obtained by choosing one index per level. -/
def iterLabel (k : ∀ i, K i) : ∀ L, IterIndex K L
  | 0 => ()
  | L + 1 => (k L, iterLabel k L)

variable [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

/-- Every logical basis word of the iterated code is a tensor product
and its weight is the product of the weights of its factors. -/
theorem hammingNorm_iterBits (w : ∀ i, K i → Q i → F2) (k : ∀ i, K i) (L : ℕ) :
    hammingNorm (iterBits w L (iterLabel k L)) =
      ∏ i ∈ range L, hammingNorm (w i (k i)) := by
  induction L with
  | zero =>
    change hammingNorm (fun _ : Unit => (1 : F2)) = _
    simp [hammingNorm]
  | succ L ih =>
    rw [prod_range_succ, ← ih, mul_comm]
    change hammingNorm (encode (iterBits w L) (placeColumn (iterLabel k L) (w L (k L)))) = _
    rw [encode_place, LinearCode.hammingNorm_tensor]

variable (C : ∀ i, CSSCode (Q i)) {lx lz : ∀ i, K i → Q i → F2}
    (b : ∀ i, (C i).IsLogicalBasis (lx i) (lz i)) {dx dz : ℕ → ℕ}

/-- Sector-wise lower bounds hold for every choice of basis. -/
theorem sector_bounds_iterate (h : ∀ i, (C i).XDistGE (dx i) ∧ (C i).ZDistGE (dz i)) (L : ℕ) :
    (iterate C b L).XDistGE (∏ i ∈ range L, dx i) ∧
    (iterate C b L).ZDistGE (∏ i ∈ range L, dz i) := by
  induction L with
  | zero => exact distGE_toStabCode_iff.mp distGE_unitCode
  | succ L ih =>
    rw [prod_range_succ, prod_range_succ, mul_comm _ (dx L), mul_comm _ (dz L)]
    exact ⟨xDistGE_interleave _ (iterateAux C b L).property (h L).1 ih.1,
      zDistGE_interleave _ (iterateAux C b L).property (h L).2 ih.2⟩

/-- Retain both products until the last step. -/
theorem distGE_min_products (h : ∀ i, (C i).XDistGE (dx i) ∧ (C i).ZDistGE (dz i)) (L : ℕ) :
    (iterate C b L).toStabCode.DistGE
      (min (∏ i ∈ range L, dx i) (∏ i ∈ range L, dz i)) := by
  obtain ⟨hx, hz⟩ := sector_bounds_iterate C b h L
  exact distGE_toStabCode_iff.mpr
    ⟨fun x hx' hw => hx x hx' (lt_min_iff.mp hw).1,
      fun z hz' hw => hz z hz' (lt_min_iff.mp hw).2⟩

/-- If the chosen bases include words attaining the two distances, the
lower bounds for both sectors are simultaneously exact. -/
theorem distances_iterate_eq (h : ∀ i, (C i).XDistGE (dx i) ∧ (C i).ZDistGE (dz i))
    (hw : ∀ i, ∃ a c, hammingNorm (lx i a) = dx i ∧ hammingNorm (lz i c) = dz i) (L : ℕ) :
    (iterate C b L).xDistance = ↑(∏ i ∈ range L, dx i) ∧
    (iterate C b L).zDistance = ↑(∏ i ∈ range L, dz i) := by
  choose a c ha hc using hw
  have hb := isLogicalBasis_iterate C b L
  obtain ⟨hx, hz⟩ := sector_bounds_iterate C b h L
  constructor
  · refine le_antisymm ?_ (le_xDistance_iff.mpr hx)
    simpa only [hammingNorm_iterBits, ha] using hb.xDistance_le_weight (iterLabel a L)
  · refine le_antisymm ?_ (le_zDistance_iff.mpr hz)
    simpa only [hammingNorm_iterBits, hc] using hb.zDistance_le_weight (iterLabel c L)

/-- **Exact interleaved distance theorem.** For any sequence of CSS
codes with finite X and Z distances, a single choice of bases gives
both distance products exactly, for every number of levels. -/
theorem exists_exact_iteration (hx : ∀ i, (C i).xDistance = dx i)
    (hz : ∀ i, (C i).zDistance = dz i) :
    ∃ lx lz : ∀ i, Fin (C i).toStabCode.numLogical → Q i → F2,
      ∃ b : ∀ i, (C i).IsLogicalBasis (lx i) (lz i), ∀ L,
        (iterate C b L).xDistance = ↑(∏ i ∈ range L, dx i) ∧
        (iterate C b L).zDistance = ↑(∏ i ∈ range L, dz i) := by
  choose x z h using fun i => exists_logicalBasis_min (hx i) (hz i)
  exact ⟨x, z, fun i => (h i).1, distances_iterate_eq C _
    (fun i => ⟨le_xDistance_iff.mp (hx i).ge, le_zDistance_iff.mp (hz i).ge⟩)
    (fun i => (h i).2)⟩

end CSSCode
