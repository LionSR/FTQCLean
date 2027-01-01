/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.SyndromeTable
import FTQCLean.Classical.Shannon.ListDecodingCapacity

/-!
# Counting ambiguities on binary logical lines

A copy of the coordinates of a classical check matrix inside a stabilizer code
gives a syndrome table if each nonzero word acts logically. Its contribution
counts the entries lost by passing from the Hamming ball to its syndrome image.
-/

open Finset Matrix ListDecoding

variable {ι M J : Type} [Fintype J] [DecidableEq J]

/-- Number of binary errors of weight at most `t` in excess of one per syndrome. -/
def Matrix.syndromeDeficit [Fintype M] (H : Matrix M J F2) (t : ℕ) : ℕ :=
  let W := ball (0 : J → F2) t
  W.card - (W.image H.mulVec).card

/-- Coordinates used by the kernel of a parity-check matrix. -/
def Matrix.activeSites [Fintype M] (H : Matrix M J F2) : Finset J :=
  univ.filter fun i => ∃ c, H *ᵥ c = 0 ∧ c i ≠ 0

@[simp] theorem Matrix.mem_activeSites [Fintype M] {H : Matrix M J F2} {i : J} :
    i ∈ H.activeSites ↔ ∃ c, H *ᵥ c = 0 ∧ c i ≠ 0 := by
  simp [activeSites]

namespace StabCode

variable [Fintype ι] {S : StabCode ι} {H : Matrix M J F2}

/-- Binary coordinates embedded in the qubits, with nontrivial logical action
for the difference of any two distinct errors with the same classical syndrome. -/
structure BinaryLine (S : StabCode ι) (H : Matrix M J F2) where
  embed : J ↪ ι
  err : (J → F2) → Pauli ι
  mark : ∀ x q, q ∈ (err x).support ↔ ∃ i, embed i = q ∧ x i ≠ 0
  logical : ∀ x y, H *ᵥ (x - y) = 0 → x ≠ y →
    (err x)⁻¹ * err y ∈ S.normalizer ∧ ((err x)⁻¹ * err y).toSymp ∉ S.hat

namespace BinaryLine

variable (L : S.BinaryLine H) (t : ℕ)

omit [DecidableEq J] in
private theorem size (x : J → F2) : (L.err x).support.card = hammingNorm x := by
  have he : (L.err x).support = (univ.filter fun i => x i ≠ 0).map L.embed := by
    ext q
    simp only [L.mark, Finset.mem_map, mem_filter, mem_univ, true_and, and_comm]
  rw [he, card_map]
  rfl

private theorem mem_ball {x : J → F2} :
    x ∈ ball 0 t ↔ hammingNorm x ≤ t := by
  simp [ball, hammingDist_zero_left]

/-- Read off the collisions on a binary line. -/
def table : S.SyndromeTable t where
  Label := J → F2
  Key := M → F2
  labels := ball 0 t
  key := H.mulVec
  sites := univ.map L.embed
  err := L.err
  inside x _ q h := by
    obtain ⟨i, rfl, _⟩ := (L.mark _ _).mp h
    exact mem_map_of_mem _ (mem_univ i)
  size x h := (L.size x).le.trans ((mem_ball t).mp h)
  inj := by
    intro x _ y _ he
    funext i
    have h : x i ≠ 0 ↔ y i ≠ 0 := by
      have := Finset.ext_iff.mp he (L.embed i)
      simpa only [L.mark, EmbeddingLike.apply_eq_iff_eq, exists_eq_left] using this
    rcases F2.eq_zero_or_eq_one (x i) with h₁ | h₁ <;>
      rcases F2.eq_zero_or_eq_one (y i) with h₂ | h₂ <;> simp_all
  collision x _ y _ h := L.logical x y (by rw [mulVec_sub, h, sub_self])

@[simp] theorem table_loss [Fintype M] : (L.table t).loss = H.syndromeDeficit t := by
  unfold SyndromeTable.loss Matrix.syndromeDeficit
  congr! 4

/-- Split a supported word on the two input masks. The pieces have the
same syndrome, irrespective of how the overlap is assigned. -/
theorem explains [DecidableEq ι] {X Y : Finset ι} (hx : X.card ≤ t) (hy : Y.card ≤ t)
    {c : J → F2} (hc : H *ᵥ c = 0) (hn : c ≠ 0)
    (hs : ∀ i, c i ≠ 0 → L.embed i ∈ X ∪ Y) :
    (L.table t).Explains X Y := by
  let x := fun i => if L.embed i ∈ X then c i else 0
  let y := x - c
  have hh : x - y = c := sub_sub_cancel ..
  have he : H *ᵥ x = H *ᵥ y := sub_eq_zero.mp (by rw [← mulVec_sub, hh, hc])
  have hX : (L.err x).support ⊆ X := by
    intro q h
    obtain ⟨i, rfl, hi⟩ := (L.mark _ _).mp h
    exact of_not_not fun hh => hi (ite_eq_right hh)
  have hY : (L.err y).support ⊆ Y := by
    intro q h
    obtain ⟨i, rfl, hi⟩ := (L.mark _ _).mp h
    by_cases h : L.embed i ∈ X
    · exact (hi (by simp [y, x, h])).elim
    · have hn : c i ≠ 0 := fun h' => hi (by simp [y, x, h, h'])
      exact (mem_union.mp (hs i hn)).resolve_left h
  refine ⟨x, (mem_ball t).mpr ?_, y, (mem_ball t).mpr ?_, he, ?_, hX, hY⟩
  · rw [← L.size]
    exact (card_le_card hX).trans hx
  · rw [← L.size]
    exact (card_le_card hY).trans hy
  · exact fun h => hn (hh.symm.trans (sub_eq_zero.mpr h))

end BinaryLine

end StabCode
