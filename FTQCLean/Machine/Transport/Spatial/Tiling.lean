/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Capacity
import FTQCLean.Codes.Quantum.LocalCodeGrid
import FTQCLean.Stabilizer.TopologicalCodes.BPT.Tradeoff

/-!
# Correctable interiors of shifted square tilings

The array need only occupy distinct integer points. A gap of `w` omitted rows or columns
separates two tile interiors by at least `w + 1` sites in the maximum-coordinate distance.
Only the splitting property of the normalizer is used. This allows the separation scale
to come from a channel without choosing geometrically local stabilizer generators.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {S : StabCode ι} {w p d : ℕ}

/-- The maximum-coordinate distance between two qubits in a given placement. -/
def spacing (pos : ι → Point) (i j : ι) : ℕ := span (pos i, pos j)

theorem span_comm (p q : Point) : span (p, q) = span (q, p) := by
  simp only [span]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem spacing_comm (pos : ι → Point) (i j : ι) : spacing pos i j = spacing pos j i :=
  span_comm _ _

omit [Fintype ι] [DecidableEq ι] in
theorem spacing_self (pos : ι → Point) (i : ι) : spacing pos i i = 0 := by
  simp [spacing, span]

/-- Count a shell of width `w`, including the case of an empty interior. -/
theorem shell_small {L : ℕ} (hdw : 4 * w ^ 2 < d) (hL : 4 * w * (L - w) < d) :
    L ^ 2 - (L - 2 * w) ^ 2 < d := by
  by_cases h : L ≤ 2 * w
  · exact (Nat.sub_le _ _).trans_lt ((Nat.pow_le_pow_left h 2).trans_lt
      (by simpa [mul_pow] using hdw))
  have hi : L ^ 2 = (L - 2 * w) ^ 2 + 4 * w * (L - w) := by
    have h1 : L - w = (L - 2 * w) + w := by omega
    have h2 : L = (L - 2 * w) + 2 * w := by omega
    rw [h1, show L ^ 2 = (L - 2 * w + 2 * w) ^ 2 by rw [← h2]]
    ring
  omega

/-- Peel a width-`w` collar. A shell costs exactly `4w(L-w)` lattice points at side `L ≥ 2w`. -/
theorem corrects_square (hp : Function.Injective pos) (hs : Splits (spacing pos) (w + 1) S)
    (hd : S.DistGE d) (hw : 0 < w) (hdw : 4 * w ^ 2 < d)
    (z : Point) (L : ℕ) (hL : 4 * w * (L - w) < d) :
    S.CorrectsErasure (sites pos (square z L)) := by
  induction L using Nat.strong_induction_on generalizing z with
  | ind L ih =>
    by_cases h : L ≤ 2 * w
    · apply StabCode.correctsErasure_of_card_lt hd
      refine (card_sites_le hp _).trans_lt ?_
      rw [card_square]
      exact (Nat.pow_le_pow_left h 2).trans_lt (by simpa [mul_pow] using hdw)
    let z' : Point := (z.1 + w, z.2 + w)
    let U := square z' (L - 2 * w)
    let V := square z L
    have hsub : U ⊆ V := by
      intro a ha
      simp only [U, V, square, mem_product, mem_Ico, z'] at ha ⊢
      omega
    have hU : S.CorrectsErasure (sites pos U) :=
      ih _ (by omega : L - 2 * w < L) z'
        ((Nat.mul_le_mul_left _ (by omega : L - 2 * w - w ≤ L - w)).trans_lt hL)
    have hB : S.CorrectsErasure (sites pos (V \ U)) := by
      apply StabCode.correctsErasure_of_card_lt hd
      refine (card_sites_le hp _).trans_lt ?_
      rw [card_sdiff_of_subset hsub, show V = square z L from rfl,
        show U = square z' (L - 2 * w) from rfl, card_square, card_square]
      exact shell_small hdw hL
    have he : sites pos U ∪ sites pos (V \ U) = sites pos V := by
      ext i
      simp only [mem_union, mem_sites, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ hsub h') And.left,
        fun h' ↦ or_iff_not_imp_left.mpr fun hn ↦ ⟨h', hn⟩⟩
    change S.CorrectsErasure (sites pos V)
    rw [← he]
    refine hs.correctsErasure_union_of_collar hU hB ?_
    rw [he]
    intro i hi j hj
    simp only [mem_compl, mem_sites, U, V, square, mem_product, mem_Ico, z'] at hi hj
    simp only [spacing, span]
    omega

/-- Remove a width-`w` strip at the top and right edge of every period-`p` tile. -/
def trim (pos : ι → Point) (p w : ℕ) (s : ℕ × ℕ) : Finset ι :=
  univ.filter fun i ↦ tile p s (pos i) = tile p s (pos i + ((w : ℤ), (w : ℤ)))

omit [DecidableEq ι] in
theorem mem_trim {i : ι} {s : ℕ × ℕ} :
    i ∈ trim pos p w s ↔ tile p s (pos i) = tile p s (pos i + ((w : ℤ), (w : ℤ))) := by
  simp [trim]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_trimmed_square (hp : 0 < p) (s : ℕ × ℕ) (w : ℕ) (x t : Point) :
    x ∈ square (corner p s t) (p - w) ↔
      tile p s x = t ∧ tile p s (x + ((w : ℤ), (w : ℤ))) = t := by
  rw [← mem_square_corner hp, ← mem_square_corner hp]
  simp only [square, mem_product, mem_Ico, Prod.fst_add, Prod.snd_add]
  omega

theorem trim_eq (hp : 0 < p) (s : ℕ × ℕ) (pos : ι → Point) (w : ℕ) :
    trim pos p w s = (occupied pos p s).biUnion
      (fun t ↦ sites pos (square (corner p s t) (p - w))) := by
  ext i
  simp only [mem_trim, mem_biUnion, mem_sites, mem_trimmed_square hp]
  constructor
  · intro h
    exact ⟨_, mem_image_of_mem _ (mem_univ i), rfl, h.symm⟩
  · rintro ⟨t, _, ha, hb⟩
    exact ha.trans hb.symm

private theorem far_coord (hp : 0 < p) (hw : w ≤ p) (a b i j s : ℤ)
    (ha : i * p - s ≤ a ∧ a < i * p - s + ↑(p - w))
    (hb : j * p - s ≤ b ∧ b < j * p - s + ↑(p - w))
    (hne : i ≠ j) : w + 1 ≤ (a - b).natAbs := by
  have hl (x y : ℤ) (h : x < y) : x * p + p ≤ y * p := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right
      (show x + 1 ≤ y by omega) (by omega : 0 ≤ (p : ℤ))
  rcases lt_or_gt_of_ne hne with h | h
  · have := hl _ _ h
    omega
  · have := hl _ _ h
    omega

omit [DecidableEq ι] in
/-- Disjoint tiles have well-separated interiors. -/
theorem interiors_separated (pos : ι → Point) (hp : 0 < p) (hw : w ≤ p)
    (s : ℕ × ℕ) {t t' : Point} (hne : t ≠ t') :
    IsSeparated (spacing pos) (w + 1)
      (sites pos (square (corner p s t) (p - w)))
      (sites pos (square (corner p s t') (p - w))) := by
  intro i hi j hj
  simp only [mem_sites, square, mem_product, mem_Ico, corner] at hi hj
  by_cases hx : t.1 = t'.1
  · have hy : t.2 ≠ t'.2 := fun hy ↦ hne (Prod.ext hx hy)
    exact (far_coord hp hw _ _ _ _ _ hi.2 hj.2 hy).trans (le_max_right _ _)
  · exact (far_coord hp hw _ _ _ _ _ hi.1 hj.1 hx).trans (le_max_left _ _)

/-- A union of interiors is correctable whenever individual squares of that side are. -/
theorem corrects_trim (hs : Splits (spacing pos) (w + 1) S) (hp : 0 < p) (hw : w ≤ p)
    (hc : ∀ z, S.CorrectsErasure (sites pos (square z (p - w)))) (s : ℕ × ℕ) :
    S.CorrectsErasure (trim pos p w s) := by
  rw [trim_eq hp]
  refine hs.correctsErasure_biUnion_of_separated (spacing_self _) (by omega)
    _ _ (fun _ _ ↦ hc _) ?_
  exact fun _ _ _ _ hne ↦ interiors_separated pos hp hw s hne

omit [Fintype ι] [DecidableEq ι] in
private theorem tile_offset (x : Point) (b p : ℕ) (s : ℕ × ℕ) :
    tile p (s + (b, b)) x = tile p s (x + ((b : ℤ), (b : ℤ))) := by
  simp only [tile, Prod.fst_add, Prod.snd_add, Nat.cast_add, add_comm, add_assoc]

omit [DecidableEq ι] in
/-- The mean fraction retained depends only on the pitch and the gap. -/
theorem sum_trim (pos : ι → Point) (hp : 0 < p) (w b : ℕ) :
    (∑ s ∈ range p ×ˢ range p, (trim pos p w (s + (b, b))).card) =
      Fintype.card ι * (p - w) ^ 2 := by
  have count (s : ℕ × ℕ) : (trim pos p w s).card =
      ∑ i, if tile p s (pos i) = tile p s (pos i + ((w : ℤ), (w : ℤ))) then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  simp only [count]
  rw [sum_comm, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i _ ↦ ?_
  let x := pos i + ((b : ℤ), (b : ℤ))
  have he : (pos i + ((w : ℤ), (w : ℤ))) + ((b : ℤ), (b : ℤ)) = x + ((w : ℤ), (w : ℤ)) := by
    unfold x
    exact add_right_comm _ _ _
  simp only [tile_offset, he]
  have hh := sum_common hp (x, x + ((w : ℤ), (w : ℤ)))
  have hx (a : ℤ) : (a - (a + w)).natAbs = w := by omega
  simpa only [Prod.fst_add, Prod.snd_add, hx, pow_two] using hh

omit [DecidableEq ι] in
theorem sum_trim_zero (pos : ι → Point) (hp : 0 < p) (w : ℕ) :
    ∑ s ∈ range p ×ˢ range p, (trim pos p w s).card = Fintype.card ι * (p - w) ^ 2 := by
  simpa only [show ((0, 0) : ℕ × ℕ) = 0 from rfl, add_zero] using sum_trim pos hp w 0

theorem inter_trim_subset (pos : ι → Point) (p w : ℕ) (s : ℕ × ℕ) :
    trim pos p w s ∩ trim pos p w (s + (w, w)) ⊆ trim pos p (2 * w) s := by
  intro i hi
  simp only [mem_inter, mem_trim, tile_offset] at hi
  rw [mem_trim, hi.1, hi.2]
  congr 1
  ext <;> simp <;> omega

/-- Pair each tiling with its diagonal offset. Averaged over one period, the
uncovered region occupies at most two gap squares per tile. -/
theorem sum_double_gap (pos : ι → Point) (hp : 0 < p) (hw : w ≤ p) :
    ∑ s ∈ range p ×ˢ range p, (trim pos p w s ∪ trim pos p w (s + (w, w)))ᶜ.card ≤
      2 * w ^ 2 * Fintype.card ι := by
  have gap (A B C : Finset ι) (hc : A ∩ B ⊆ C) :
      (A ∪ B)ᶜ.card + A.card + B.card ≤ Fintype.card ι + C.card := by
    have := card_compl_add_card (A ∪ B)
    have := card_union_add_card_inter A B
    have := card_le_card hc
    omega
  have h := sum_le_sum (s := range p ×ˢ range p) fun s _ ↦
    gap _ _ _ (inter_trim_subset pos p w s)
  simp only [sum_add_distrib, sum_trim_zero pos hp, sum_trim pos hp, sum_const, card_product,
    card_range, smul_eq_mul] at h
  suffices e : p * p + (p - 2 * w) ^ 2 ≤ 2 * (p - w) ^ 2 + 2 * w ^ 2 by
    nlinarith only [h, Nat.mul_le_mul_right (Fintype.card ι) e]
  have he : p - w + w = p := by omega
  generalize p - w = l at he ⊢
  by_cases hw' : 2 * w ≤ p
  · have hl : p - 2 * w + w = l := by omega
    generalize p - 2 * w = q at hl ⊢
    rw [← he, ← hl]
    exact le_of_eq (by ring)
  · rw [Nat.sub_eq_zero_of_le (by omega : p ≤ 2 * w), ← he]
    nlinarith only [sq_nonneg ((l : ℤ) - w)]

end AtomArray.Transport
