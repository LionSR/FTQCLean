/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Merging
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CutPacking

/-!
# From one-cut approximation penalties to transport demand

If every spatial cut falls short of the forced entanglement by at most
`t` bits, coarsening prevents the approximation error from being paid
for each microscopic cell. For low-weight checks one may also merge
far apart cells, even when their union is no longer correctable.
-/

open Finset StabCode

namespace AtomArray.Transport

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {E : List Link} {d t w k : ℕ} {C : StabCode ι} {M : β → Pauli ι}
  {F : Finset (Finset Point)}

/-- An additive allowance on the log rank of *every* spatial cut,
including disconnected unions of cells. -/
def CutSlack (pos : ι → Point) (E : List Link) (C : StabCode ι) (t : ℕ) : Prop :=
  ∀ U, C.cutEbits (sites pos U) ≤ crossings E U + t

/-- No sparsity assumption. Above half success the penalty is zero. -/
theorem CutSlack.demand (h : CutSlack pos E C t) (hd : C.DistGE d) (hpos : 0 < d) :
    CutDemand pos E d (C.numLogical - max 1 (2 * Fintype.card ι / d) * t) := by
  intro F hf
  obtain ⟨G, hg, hn, hc⟩ := hf.coarsen hpos E
  rw [card_univ] at hn
  apply Nat.sub_le_iff_le_add.mpr
  refine (C.numLogical_le_sum_cutEbits G _ hg.disjoint hg.cover
    (fun U hu => isCorrectable_of_card_lt hd _ (hg.small U hu))).trans ?_
  refine (sum_le_sum (s := G) fun U _ => h U).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  exact Nat.add_le_add hc (Nat.mul_le_mul_right t hn)

private theorem crossings_biUnion (E : List Link) (G : Finset β) (U : β → Finset Point) :
    crossings E (G.biUnion U) ≤ ∑ i ∈ G, crossings E (U i) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    induction E with
    | nil => simp [crossings]
    | cons a E ih =>
      simp only [biUnion_empty, sum_empty, crossings] at ih ⊢
      simpa [crosses] using ih
  | @insert a G ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (crossings_union ..).trans (Nat.add_le_add_left ih _)

/-- Each data site lies in a unique part of a light partition. -/
theorem Light.label (hf : Light pos d F univ) :
    ∃ f : ι → ↥F, ∀ i, Fintype.fiber f i = sites pos i.val := by
  classical
  have hl (j : ι) : ∃ i : ↥F, j ∈ sites pos i.val := by
    have hj : j ∈ F.biUnion (sites pos) := hf.cover.symm ▸ mem_univ _
    obtain ⟨U, hu, hj⟩ := mem_biUnion.mp hj
    exact ⟨⟨U, hu⟩, hj⟩
  choose f h using hl
  refine ⟨f, fun i => ?_⟩
  ext j
  rw [Fintype.mem_fiber]
  constructor
  · exact fun h' => h' ▸ h j
  intro hj
  by_contra h'
  exact disjoint_left.mp (hf.disjoint (f j).property i.property
    (fun he => h' (Subtype.ext he))) (h j) hj

private theorem sum_merged_le (E : List Link) (c : ↥F → Fin k) :
    (∑ a, crossings E ((Fintype.fiber c a).biUnion Subtype.val)) ≤ ∑ U ∈ F, crossings E U := by
  refine (sum_le_sum fun a _ => crossings_biUnion E (Fintype.fiber c a) Subtype.val).trans ?_
  rw [← sum_biUnion (pairwiseDisjoint_block c univ)]
  have hc : univ.biUnion (Fintype.fiber c) = univ := by ext; simp
  rw [hc, ← sum_attach F]
  exact le_rfl

/-- Merge a light partition into `k` groups. Only the sum of cut
ebits matters, and the total number of crossings cannot increase.
The merged groups themselves need not be correctable. -/
theorem Light.grouped (hf : Light pos d F univ) (E : List Link) (hd : C.DistGE d)
    (hM : C.IsGeneratedBy M) (hw : ∀ j, (M j).support.card ≤ w + 1) (hk : 0 < k) :
    ∃ V : Fin k → Finset Point,
      (k - 2 * w) * C.numLogical ≤ k * ∑ a, C.cutEbits (sites pos (V a)) ∧
      (∑ a, crossings E (V a)) ≤ ∑ U ∈ F, crossings E U := by
  obtain ⟨f, hf'⟩ := hf.label
  have hc (i : ↥F) : C.IsCorrectable (Fintype.fiber f i : Set ι) := by
    rw [hf' i]
    exact isCorrectable_of_card_lt hd _ (hf.small i.val i.property)
  obtain ⟨c, hm⟩ := exists_coarsening_cutEbits hM f hc
    (fun j => card_image_le.trans (hw j)) hk
  have he (a : Fin k) : Fintype.fiber (c ∘ f) a = sites pos ((Fintype.fiber c a).biUnion
      Subtype.val) := by
    ext j
    simp only [Fintype.mem_fiber, Function.comp_apply, mem_sites, mem_biUnion]
    constructor
    · exact fun ha => ⟨_, ha, mem_sites.mp ((hf' (f j)) ▸ Fintype.mem_fiber.mpr rfl)⟩
    rintro ⟨i, hi, hj⟩
    have hj' : j ∈ Fintype.fiber f i := by rw [hf' i]; exact mem_sites.mpr hj
    rwa [Fintype.mem_fiber.mp hj']
  refine ⟨fun a => (Fintype.fiber c a).biUnion Subtype.val, ?_, sum_merged_le E c⟩
  simp only [he] at hm
  exact (Nat.mul_le_mul_left _ (C.numLogical_le_sum_block_cutEbits f hc)).trans hm

/-- Arbitrary number `k` of merged colors. With checks of weight at
most `w+1`, the fractional loss before paying for the `k` allowances is
at most `2w/k`. No qubit degree bound or independence is needed. -/
theorem CutSlack.low_weight (h : CutSlack pos E C t) (hd : C.DistGE d)
    (hM : C.IsGeneratedBy M) (hw : ∀ j, (M j).support.card ≤ w + 1) (hk : 0 < k) :
    CutDemand pos E d (((k - 2 * w) * C.numLogical + k - 1) / k - k * t) := by
  intro F hf
  obtain ⟨V, hm, he⟩ := hf.grouped E hd hM hw hk
  have ht : (k - 2 * w) * C.numLogical ≤ k * ((∑ U ∈ F, crossings E U) + k * t) := by
    refine hm.trans (Nat.mul_le_mul_left k ?_)
    refine (sum_le_sum (s := univ) fun a _ => h (V a)).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    exact Nat.add_le_add_right he _
  rw [Nat.sub_le_iff_le_add, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, mul_comm _ k,
    Nat.mul_succ]
  omega

end AtomArray.Transport
