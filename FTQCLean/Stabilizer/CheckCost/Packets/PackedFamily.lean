/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.QuaternaryBalance
import FTQCLean.Stabilizer.CheckCost.Packets.PasteColumns
import FTQCLean.Stabilizer.CheckCost.Packets.ShortSpreads
import FTQCLean.Stabilizer.CheckCost.Packets.PackedColumns

/-!
# Distance-three codes with low check and site loads simultaneously

At every sufficiently large block length, within a constant number
of the minimum checks, reduce *both* the worst site load and
the worst check weight below the three-quarter benchmark by
a relative order of one over the square root of the log length.

Use the low-weight four-letter construction on the main register
and reserve the zero word for one short final register. This
gives the result with no divisibility constraint on the length.
-/

open Finset QuaternaryTail

namespace Symp.Checks.Packed

variable {s m l : ℕ}

theorem size_index (s : ℕ) : Fintype.card (Index s) = 2 * s + 6 := by
  simp [Index, Fintype.card_sum, Fintype.card_prod]
  omega

theorem size_site (m : ℕ) : Fintype.card (Site m) = 8 * m := by
  simp [Site, Fintype.card_prod, mul_comm]

theorem wt_tag (w : Fin m → Fin s → Letter) (j : Fin 6) :
    weight (checks w (.inl j)) = 4 * m := by
  have hh := tags_weight j
  rw [card_filter] at hh
  rw [weight_eq_sum, Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Fin m, (4 : ℕ) := sum_congr rfl fun _ _ => hh
    _ = _ := by simp [mul_comm]

theorem wt_word (w : Fin m → Fin s → Letter) (j : Fin s × Bool) :
    weight (checks w (.inr j)) = 8 * #(univ.filter fun i => w i j.1 ≠ 0) := by
  rw [weight_eq_sum, Fintype.sum_prod_type, card_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [checks, mk_inl, mk_inr, active, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

variable {n t : ℕ}

private theorem row_cap (hs : 4 ≤ s) (hl : 4 * l ^ 2 ≤ s)
    (hn : 16 * s ^ 2 + 24 * s ≤ n)
    (he : 8 * m + t = n) (ht : t ≤ 13) (w : Fin m → Fin s → Letter)
    (hc : ∀ j, 4 * s * #(univ.filter fun i => w i j ≠ 0) + l * m ≤
      3 * s * m + 2 * s ^ 2 + 3 * s)
    (g : Fin 6 → Symp (Fin t) F2) (j : Index s) :
    4 * s * weight (paste (checks w) g j) + l * n ≤ (3 * s + 1) * n := by
  have hl' : 2 * l ≤ s := by nlinarith
  rw [weight_paste]
  rcases j with j | j
  · rw [Sum.elim_inl, wt_tag]
    have ht' : weight (g j) ≤ t := (weight_le_card _).trans_eq (Fintype.card_fin _)
    have h₀ : 4 * t ≤ n := by omega
    have h₁ := Nat.mul_le_mul_left s h₀
    have h₂ := Nat.mul_le_mul_right n hl'
    have h₃ := Nat.mul_le_mul_left s ht'
    have h₄ := congrArg (s * ·) he
    linarith
  rw [Sum.elim_inr, add_zero, wt_word]
  have h₀ := Nat.mul_le_mul_right t (show l ≤ 3 * s by omega)
  have h₁ := hc j.1
  rw [← he] at hn ⊢
  linarith

/-- **Simultaneous maximum load bounds at every length.** There
are only `2s+6` rows. The maximum degree on sites is at most
`(3s+6-l)/2` and on checks at most `n(3s+1-l)/(4s)`, where one
can take `s = ⌈log₄(4n)⌉` and `l = ⌊√s/2⌋`. -/
theorem low_peaks (hs : 4 ≤ s) (hl : 4 * l ^ 2 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n)
    (hn' : 4 * n ≤ 4 ^ s) :
    ∃ (S : StabCode (Fin n)) (M : Fin (2 * s + 6) → Pauli (Fin n)),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
      (∀ i, 2 * #(univ.filter fun j => i ∈ (M j).support) + l ≤ 3 * s + 6) ∧
      (∀ j, 4 * s * (M j).weight + l * n ≤ (3 * s + 1) * n) ∧
      n ≤ S.numLogical + (2 * s + 6) := by
  let m := (n - 6) / 8
  let t := 6 + (n - 6) % 8
  have ht : 6 ≤ t ∧ t ≤ 13 := by dsimp [t]; omega
  have he : 8 * m + t = n := by dsimp [m, t]; omega
  have hm : 28 * (m + 1) ≤ 4 ^ s := by omega
  obtain ⟨w, hw, hzero, hv, hc⟩ := nonzero_words (by omega : 0 < s) hl hm
  obtain ⟨g, hg, ho⟩ := Presented.six ht.1 (by omega : t ≤ 17)
  let f := Fintype.equivFinOfCardEq (size_index s)
  have hsize : Fintype.card (Site m ⊕ Fin t) = n := by
    rw [Fintype.card_sum, size_site, Fintype.card_fin, he]
  let p := Fintype.equivFinOfCardEq hsize
  have hsep := (separate hw).paste_of_nonzero hg (bits_nonzero hzero)
  obtain ⟨S, M, hM, hd, hp, hwt, hi⟩ := hsep.numbered
    (paste_orthogonal (orthogonal w) ho) p f.symm
  refine ⟨S, M, hM, hd, hp, fun i => ?_, fun j => ?_, ?_⟩
  · rw [hi]
    cases p.symm i with
    | inl x =>
      rw [load_paste_left, load_eq]
      have := hv x.1
      omega
    | inr x =>
      rw [load_paste_right]
      have : #(univ.filter fun j => x ∈ support (g j)) ≤ 6 :=
        (card_le_univ _).trans_eq (Fintype.card_fin _)
      have : l ≤ s := by nlinarith
      omega
  · rw [hwt]
    exact row_cap hs hl hn he ht.2 w hc g _
  have hr := hM.rank_le_card
  have hS := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr hS
  omega

/-- The two bounds in a common normalization for scheduling. -/
theorem capacities (hs : 4 ≤ s) (hl : 4 * l ^ 2 ≤ s) (hl' : 1 ≤ l)
    (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 * n ≤ 4 ^ s) :
    ∃ (S : StabCode (Fin n)) (M : Fin (2 * s + 6) → Pauli (Fin n)) (d : ℕ),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧ n ≤ S.numLogical + (2 * s + 6) ∧
      0 < d ∧ 2 * d + l ≤ 3 * s + 11 ∧
      (∀ i, #(univ.filter fun j => i ∈ (M j).support) ≤ d) ∧
      ∀ j, (2 * s + 6) * (M j).weight ≤ d * n := by
  obtain ⟨S, M, hM, hd, hp, hi, hj, hk⟩ := low_peaks hs hl hn hn'
  let d := (3 * s + 11 - l) / 2
  have ht : l ≤ s := by nlinarith
  have hw : 3 * s + 10 ≤ 2 * d + l ∧ 2 * d + l ≤ 3 * s + 11 := by dsimp [d]; omega
  refine ⟨S, M, d, hM, hd, hp, hk, by omega, hw.2, fun i => by have := hi i; omega, fun j => ?_⟩
  have h₁ := hj j
  have h₂ : n ≤ l * n := by simpa using Nat.mul_le_mul_right n hl'
  have h₃ : 4 * (M j).weight ≤ 3 * n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s by omega)
    linarith
  have h₄ := Nat.mul_le_mul_right n hw.1
  linarith

end Symp.Checks.Packed
