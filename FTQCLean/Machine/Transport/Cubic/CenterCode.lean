/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.DenseSquares
import FTQCLean.ForMathlib.Coding.BallGrowth

/-!
# Encoding output centers by the first position they influence

The integer plane is unbounded. The alphabet for a center consists
of a visit index and a bounded offset from that position. Decode a
letter only if its center does not influence any earlier position.
This makes every hypothesized profile predictable, even on a different
route from the one used to encode it.
-/

open Finset

namespace AtomArray.Transport

/-- An index in a list of at most `M` positions and a displacement
within the truncation radius of the spatial kernel. -/
abbrev CenterLetter (t M : ℕ) := Fin M ×
  ↥(square (-(2 ^ (t + 1) : ℕ), -(2 ^ (t + 1) : ℕ)) (2 * 2 ^ (t + 1)))

namespace CenterLetter

variable {t M : ℕ} {X Y : List Point} {w p : Point}

theorem cardinality (t M : ℕ) :
    Fintype.card (CenterLetter t M) = M * (4 * 2 ^ t) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_square]
  ring

open scoped Classical in
/-- A late prediction cannot change a previously charged site. -/
noncomputable def read (X : List Point) (k : CenterLetter t M) : Finset Point :=
  if hi : k.1.val < X.length then
    let w := X[k.1.val] + k.2.val
    if ∀ p ∈ X.take k.1.val, 2 ^ (t + 1) ≤ span (w, p) then {w} else ∅
  else ∅

private theorem read_append {k : CenterLetter t M} (h : k.1.val < X.length) (Y : List Point) :
    read (X ++ Y) k = read X k := by
  have h' : k.1.val < (X ++ Y).length := by rw [List.length_append]; omega
  simp only [read, h, h', ↓reduceDIte, List.getElem_append_left h,
    List.take_append_of_le_length h.le]

private theorem read_new {k : CenterLetter t M} (h : X.length ≤ k.1.val)
    (hw : w ∈ read (X ++ Y) k) (hp : p ∈ X) : 2 ^ (t + 1) ≤ span (w, p) := by
  unfold read at hw
  split at hw
  · dsimp only at hw
    split at hw
    · rename_i hall
      rw [mem_singleton.mp hw]
      apply hall
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
      refine List.mem_take_iff_getElem.mpr ⟨i, by rw [List.length_append]; omega, ?_⟩
      rwa [List.getElem_append_left hi]
    exact False.elim (notMem_empty _ hw)
  exact False.elim (notMem_empty _ hw)

/-- The predicted set, with duplicates removed. -/
noncomputable def decode (V : Finset (CenterLetter t M)) (X : List Point) : Finset Point :=
  V.biUnion (read X)

theorem stable (V : Finset (CenterLetter t M)) (X Y : List Point) (p : Point) (hp : p ∈ X) :
    centerDensity t (decode V (X ++ Y)) p = centerDensity t (decode V X) p := by
  have h : decode V X ⊆ decode V (X ++ Y) := by
    intro w hw
    obtain ⟨k, hk, he⟩ := mem_biUnion.mp hw
    have hi : k.1.val < X.length := by
      by_contra hn
      simp [read, hn] at he
    exact mem_biUnion.mpr ⟨k, hk, by rwa [read_append hi]⟩
  have hs : ∑ w ∈ decode V X, radial (t + 1) w p =
      ∑ w ∈ decode V (X ++ Y), radial (t + 1) w p := by
    refine sum_subset h fun w hw hn => ?_
    obtain ⟨k, hk, he⟩ := mem_biUnion.mp hw
    by_cases hi : k.1.val < X.length
    · exact False.elim (hn (mem_biUnion.mpr ⟨k, hk, by rwa [read_append hi] at he⟩))
    exact radial_far (read_new (not_lt.mp hi) he hp)
  rw [centerDensity, centerDensity, hs]

private theorem encode_one (t : ℕ) (h : X.length ≤ M)
    (hw : ∃ p ∈ X, span (w, p) < 2 ^ (t + 1)) :
    ∃ k : CenterLetter t M, read X k = {w} := by
  classical
  let hit (i : ℕ) := ∃ hi : i < X.length, span (w, X[i]) < 2 ^ (t + 1)
  have hh : ∃ i, hit i := by
    obtain ⟨p, hp, hw⟩ := hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i, hi, hw⟩
  let i := Nat.find hh
  obtain ⟨hi, hv⟩ : hit i := Nat.find_spec hh
  have hs : w - X[i] ∈ square (-(2 ^ (t + 1) : ℕ), -(2 ^ (t + 1) : ℕ))
      (2 * 2 ^ (t + 1)) := by
    simp only [square, mem_product, mem_Ico, Prod.fst_sub, Prod.snd_sub, span] at hv ⊢
    omega
  have hf : ∀ p ∈ X.take i, 2 ^ (t + 1) ≤ span (w, p) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
    exact le_of_not_gt fun he =>
      Nat.find_min hh (lt_min_iff.mp hj).1 ⟨(lt_min_iff.mp hj).2, he⟩
  refine ⟨(⟨i, hi.trans_le h⟩, ⟨_, hs⟩), ?_⟩
  simp only [read, hi, ↓reduceDIte, add_sub_cancel]
  exact ite_eq_left hf

private theorem encode_near (t : ℕ) (h : X.length ≤ M) {W : Finset Point}
    (hw : ∀ w ∈ W, ∃ p ∈ X, span (w, p) < 2 ^ (t + 1)) :
    ∃ V : Finset (CenterLetter t M), V.card ≤ W.card ∧ decode V X = W := by
  choose k hk using fun w : W => encode_one t h (hw _ w.property)
  refine ⟨W.attach.image k, card_image_le.trans card_attach.le, ?_⟩
  ext w
  constructor
  · intro he
    obtain ⟨u, hu, he⟩ := mem_biUnion.mp he
    obtain ⟨z, _, rfl⟩ := mem_image.mp hu
    rw [hk, mem_singleton] at he
    exact he.symm ▸ z.property
  intro he
  let z : W := ⟨w, he⟩
  exact mem_biUnion.mpr ⟨k z, mem_image_of_mem _ (mem_attach W z), by rw [hk, mem_singleton]⟩

/-- Every finite profile admits a description depending only on
visited points. Centers too far away to change any price can be
discarded. Even the total number of atoms need not enter the code. -/
theorem encode (t : ℕ) (h : X.length ≤ M) (W : Finset Point) :
    ∃ V : Finset (CenterLetter t M), V.card ≤ W.card ∧
      ∀ p ∈ X, centerDensity t (decode V X) p = centerDensity t W p := by
  classical
  let S := W.filter fun w => ∃ p ∈ X, span (w, p) < 2 ^ (t + 1)
  have hs : S ⊆ W := filter_subset _ _
  obtain ⟨V, hv, he⟩ := encode_near t h (W := S) fun _ hw => (mem_filter.mp hw).2
  refine ⟨V, hv.trans (card_le_card hs), fun p hp => ?_⟩
  rw [he, centerDensity, centerDensity]
  congr 2
  exact sum_subset hs fun w hw hn => radial_far (le_of_not_gt fun hl =>
    hn (mem_filter.mpr ⟨hw, p, hp, hl⟩))

/-- All predictable descriptions using at most `s` letters. -/
def catalog (t M s : ℕ) : Finset (Finset (CenterLetter t M)) :=
  (range (s + 1)).biUnion fun j => powersetCard j univ

theorem mem_catalog {s : ℕ} {V : Finset (CenterLetter t M)} :
    V ∈ catalog t M s ↔ V.card ≤ s := by
  simp [catalog, mem_powersetCard]

/-- The overhead for choosing the profile after seeing the route
is the volume of a binary Hamming ball. -/
theorem card_catalog (t M s : ℕ) :
    (catalog t M s).card = hammingBallCard 2 (M * (4 * 2 ^ t) ^ 2) s := by
  unfold catalog
  rw [card_biUnion]
  · simp only [hammingBallCard, card_powersetCard, card_univ, cardinality,
      show 2 - 1 = (1 : ℕ) by decide, one_pow, one_mul]
  intro i _ j _ hn
  exact disjoint_left.mpr fun _ hi hj =>
    hn ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

end CenterLetter

end AtomArray.Transport
