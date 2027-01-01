/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.CriticalRegions
import FTQCLean.Stabilizer.Hilbert.Recovery.ErrorPrices

/-!
# Classical syndrome collisions in the leading quantum error

A table lists distinct supports in a region, up to size `t`. Two
entries in the same bucket must induce different actions at a common
syndrome. Thus each bucket forces all but one unit of leading loss.
The same pricing argument works for a stochastic law and for the
worst case over local-stochastic errors.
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
private theorem key_rivals (k : A.Key) : S.Rivals A.err (A.labels.filter fun i => A.key i = k) := by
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

section

variable [DecidableEq ι]

/-- Charge a table against any collection of masks paying for its entries. -/
theorem paid (D : Finset (Finset ι)) {w : Pauli ι → ℝ} (hw : S.ErrorPrices t w)
    (z : Finset ι → ℝ) (hz : ∀ X, 0 ≤ z X)
    (hp : ∀ i ∈ A.labels, w (A.err i) ≤
      if (A.err i).support ∈ D then z (A.err i).support else 0) :
    (A.loss : ℝ) ≤ ∑ X ∈ D with X ⊆ A.sites, z X := by
  classical
  let K := A.labels.image A.key
  have hs : ∀ i ∈ A.labels, A.key i ∈ K := fun _ hi => mem_image_of_mem _ hi
  have he := sum_le_sum (s := K) fun k _ =>
    hw.reindex (A.key_rivals k) (fun i hi => A.size i (mem_filter.mp hi).1)
  rw [sum_fiberwise_of_maps_to hs (fun i => w (A.err i)), sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_one] at he
  have hc := sum_fiberwise_of_maps_to hs (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hc
  rw [hc] at he
  unfold loss
  rw [Nat.cast_sub card_image_le]
  refine (he.trans (sum_le_sum hp)).trans ?_
  let H := A.labels.filter fun i => (A.err i).support ∈ D
  let U := fun i => (A.err i).support
  have hm : H.image U ⊆ D.filter (fun X => X ⊆ A.sites) := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2, A.inside _ (mem_filter.mp hi).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm fun X _ _ => hz X)
  rw [sum_image (A.inj.mono (show (H : Set A.Label) ⊆ A.labels from filter_subset ..))]
  simp only [H, sum_filter, le_refl]

end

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

end SyndromeTable

end StabCode
