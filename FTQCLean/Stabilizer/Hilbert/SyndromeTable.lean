/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.CriticalRegions

/-!
# Classical syndrome collisions in the leading quantum error

A table lists distinct supports in a region, up to size `t`. Two
entries in the same bucket must induce different actions at a common
syndrome. Thus each bucket forces all but one unit of leading loss.
This count is tight if tables explain all critical pairs and their
regions intersect on fewer than `t` qubits.
-/

open Finset FinitePacking

namespace StabCode

variable {ι : Type} [Fintype ι] {S : StabCode ι} {t d : ℕ}

/-- A finite list with a classical key that certifies collisions.
Different tables may use unrelated sets of keys and labels. -/
structure SyndromeTable (S : StabCode ι) (t : ℕ) where
  Label : Type
  Key : Type
  labels : Finset Label
  sites : Finset ι
  err : Label → Pauli ι
  key : Label → Key
  inside : ∀ i ∈ labels, (err i).support ⊆ sites
  size : ∀ i ∈ labels, (err i).support.card ≤ t
  inj : Set.InjOn (fun i => (err i).support) labels
  collision : ∀ i ∈ labels, ∀ j ∈ labels, key i = key j → i ≠ j →
    (err i)⁻¹ * err j ∈ S.normalizer ∧ ((err i)⁻¹ * err j).toSymp ∉ S.hat

namespace SyndromeTable

variable (A : S.SyndromeTable t)

open scoped Classical in
/-- Entries in excess of one per occupied key. -/
noncomputable def loss : ℕ := A.labels.card - (A.labels.image A.key).card

/-- The two masks support different entries with equal key. -/
def Explains (X Y : Finset ι) : Prop :=
  ∃ i ∈ A.labels, ∃ j ∈ A.labels, A.key i = A.key j ∧ i ≠ j ∧
    (A.err i).support ⊆ X ∧ (A.err j).support ⊆ Y

open scoped Classical in
private theorem bucket (k : A.Key) : S.Rivals A.err (A.labels.filter fun i => A.key i = k) := by
  constructor
  · intro i hi j hj
    rcases eq_or_ne i j with rfl | hn
    · simp
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨hj, hf⟩ := mem_filter.mp hj
    exact (A.collision i hi j hj (he.trans hf.symm) hn).1
  · intro i hi j hj hn
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨hj, hf⟩ := mem_filter.mp hj
    exact (A.collision i hi j hj (he.trans hf.symm) hn).2

private theorem bucket_le {z : Finset ι → ℝ} (hz : S.LayerPrices t z)
    (T : Finset A.Label) (hs : T ⊆ A.labels) (h : S.Rivals A.err T) :
    (T.card : ℝ) - 1 ≤ ∑ i ∈ T, layerCap t z (A.err i).support := by
  classical
  have hi : Set.InjOn A.err (T : Set A.Label) := fun _ hp _ hq he =>
    A.inj (hs hp) (hs hq) (congrArg GenPauli.support he)
  have hr : S.Rivals id (T.image A.err) := by
    constructor
    · intro P hp Q hq
      obtain ⟨i, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨j, hb, rfl⟩ := mem_image.mp hq
      exact h.sector _ ha _ hb
    · intro P hp Q hq hn
      obtain ⟨i, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨j, hb, rfl⟩ := mem_image.mp hq
      exact h.distinct ha hb (mt (congrArg A.err) hn)
  have he := hz.rivals _ hr (by
    intro P hp
    obtain ⟨i, ha, rfl⟩ := mem_image.mp hp
    exact A.size _ (hs ha))
  rwa [card_image_of_injOn hi, sum_image hi] at he

/-- A table is a lower bound supported on the critical masks of its region. -/
theorem loss_le {z : Finset ι → ℝ} (hz : S.LayerPrices t z) :
    (A.loss : ℝ) ≤ ∑ X ∈ A.sites.powersetCard t, z X := by
  classical
  let f := fun i => layerCap t z (A.err i).support
  let K := A.labels.image A.key
  have hs : ∀ i ∈ A.labels, A.key i ∈ K := fun _ hi => mem_image_of_mem _ hi
  have he := sum_le_sum (s := K) fun k _ => A.bucket_le hz _ (filter_subset ..) (A.bucket k)
  rw [sum_fiberwise_of_maps_to hs f, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at he
  have hc := sum_fiberwise_of_maps_to hs (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hc
  rw [hc] at he
  unfold loss
  rw [Nat.cast_sub card_image_le]
  refine he.trans ?_
  let H := A.labels.filter fun i => (A.err i).support.card = t
  let U := fun i => (A.err i).support
  have hm : H.image U ⊆ A.sites.powersetCard t := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ⟨A.inside _ (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm fun X _ _ => hz.nonneg X)
  rw [sum_image (A.inj.mono (show (H : Set A.Label) ⊆ A.labels from filter_subset ..))]
  simp [H, f, layerCap, sum_filter]

/-- A minimum-weight representative per key leaves exactly `loss`
unselected entries. Every unselected entry has size exactly `t`. -/
theorem blocks (hd : S.DistGE d) (ht : 2 * t ≤ d + 1) :
    ∃ F : BadFamily ι, F.card = A.loss ∧ (∀ X ∈ F, X.card = t) ∧
      ∀ X Y : Finset ι, X.card ≤ t → Y.card ≤ t → A.Explains X Y → X ∈ F ∨ Y ∈ F := by
  classical
  let K := A.labels.image A.key
  have hs (i) (hi : i ∈ A.labels) : A.key i ∈ K := mem_image_of_mem _ hi
  have hn (k : K) : (A.labels.filter fun i => A.key i = k.val).Nonempty := by
    obtain ⟨i, hi, he⟩ := mem_image.mp k.property
    exact ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
  choose rep hrep hmin using fun k =>
    exists_min_image _ (fun i => (A.err i).support.card) (hn k)
  have hk k : A.key (rep k) = k.val := (mem_filter.mp (hrep k)).2
  have hi : Function.Injective rep := fun i j he => Subtype.ext
    ((hk i).symm.trans ((congrArg A.key he).trans (hk j)))
  let R := univ.image rep
  have hr : R ⊆ A.labels := by
    intro i h
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (hrep k)).1
  let B := A.labels \ R
  let U := fun i => (A.err i).support
  have hw (i) (hb : i ∈ B) : (U i).card = t := by
    obtain ⟨ha, hd'⟩ := mem_sdiff.mp hb
    let k : K := ⟨A.key i, hs i ha⟩
    have he : i ≠ rep k := fun h => hd' (h ▸ mem_image_of_mem _ (mem_univ k))
    have hc := A.collision i ha (rep k) (hr (mem_image_of_mem _ (mem_univ k))) (hk k).symm he
    have hh := (S.rivals_iff_union (U i) (U (rep k))).mpr
      ⟨_, _, le_rfl, le_rfl, hc⟩
    apply (A.size _ ha).antisymm
    by_contra! hl
    change (U i).card < t at hl
    have hm : (U (rep k)).card ≤ (U i).card := hmin k i (mem_filter.mpr ⟨ha, rfl⟩)
    exact hh (QCode.detects_iff_avoiding.mp (distGE_codeSpace_iff.mpr hd _
      ((card_union_le ..).trans_lt (by omega))))
  refine ⟨B.image U, ?_, ?_, fun X Y hx hy hxy => ?_⟩
  · rw [card_image_of_injOn (A.inj.mono (show (B : Set A.Label) ⊆ A.labels
      from fun _ h => (mem_sdiff.mp h).1)),
      show B = A.labels \ R from rfl, card_sdiff_of_subset hr]
    simp [R, K, loss, card_image_of_injective _ hi]
  · intro X hX
    obtain ⟨i, ha, rfl⟩ := mem_image.mp hX
    exact hw i ha
  · obtain ⟨i, ha, j, hb, he, hn, hiX, hjY⟩ := hxy
    have hf (a : A.Label) (ha : a ∈ A.labels) (T : Finset ι) (hT : T.card ≤ t)
        (hU : U a ⊆ T) (h : T ∉ B.image U) : a ∈ R := by
      by_contra hn
      have hm : a ∈ B := mem_sdiff.mpr ⟨ha, hn⟩
      exact h (mem_image.mpr ⟨a, hm, eq_of_subset_of_card_le hU (hT.trans (hw a hm).ge)⟩)
    by_contra! hm
    obtain ⟨k, _, hk'⟩ := mem_image.mp (hf i ha X hx hiX hm.1)
    obtain ⟨l, _, hl'⟩ := mem_image.mp (hf j hb Y hy hjY hm.2)
    have he' : k = l := Subtype.ext (by rw [← hk, ← hk, hk', hl', he])
    exact hn (hk'.symm.trans ((congrArg rep he').trans hl'))

variable [DecidableEq ι]

/-- **Sum of classical collision deficits.** The tables can overlap
on sites, but no size-`t` support is charged twice. Only the upper
bound needs coverage of every critical pair. -/
theorem leadingRisk_eq_sum {K : Type*} (hd : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (s : Finset K) (T : K → S.SyndromeTable t)
    (ho : (s : Set K).Pairwise fun i j => ((T i).sites ∩ (T j).sites).card < t)
    (hc : ∀ X Y : Finset ι, X.card ≤ t → Y.card ≤ t →
      ¬ S.codeSpace.logicalRegions.Avoiding (X ∪ Y) → ∃ k ∈ s, (T k).Explains X Y) :
    S.leadingRisk t = ∑ k ∈ s, ((T k).loss : ℝ) := by
  classical
  refine le_antisymm ?_ ?_
  · choose F hf hs hb using fun k => (T k).blocks hd ht
    refine le_trans (leadingRisk_le_of_blocks hd ht (s.biUnion F) ?_ ?_) ?_
    · intro X hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact hs i _ hi
    · intro X Y hx hy hu
      obtain ⟨i, hi, he⟩ := hc X Y hx hy hu
      exact (hb i _ _ hx hy he).imp (fun h => mem_biUnion.mpr ⟨i, hi, h⟩)
        (fun h => mem_biUnion.mpr ⟨i, hi, h⟩)
    · exact_mod_cast (card_biUnion_le.trans_eq (sum_congr rfl fun i _ => hf i))
  · obtain ⟨z, hz, he⟩ := (leadingRisk_le_iff hd ht).mp le_rfl
    let B := fun k => (T k).sites.powersetCard t
    have hh : (s : Set K).PairwiseDisjoint B := by
      intro i hi j hj hn
      apply Finset.disjoint_left.mpr
      intro X hX hY
      obtain ⟨hs, hw⟩ := mem_powersetCard.mp hX
      exact (ho hi hj hn).not_ge (hw.ge.trans <| card_le_card
        (subset_inter hs (mem_powersetCard.mp hY).1))
    refine (sum_le_sum fun i _ => (T i).loss_le hz).trans (le_trans ?_ he)
    rw [← sum_biUnion hh]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun U _ _ => hz.nonneg U
    intro U hu
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hi).2⟩

end SyndromeTable

end StabCode
