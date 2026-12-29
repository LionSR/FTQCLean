/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Tiling

/-!
# A two-shift bound for sparse data placements

Pair each tiling with its translate by one gap width in both coordinates. The number
of double gaps, averaged over the first translation, is exactly two gap squares per
tile. This gives both the rate and distance constraints with no boundary correction
and no assumption on the ratio of data qubits to ambient area.

Compare C.-T. Chu and L. Jiang, *The Intrinsic Cost of Quantum Syndrome Extraction*,
arXiv:2609.39705v3, Appendix E.7, and Baspin, Fawzi and Shayeghi, arXiv:2302.04317.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {S : StabCode ι} {w p d : ℕ}

omit [DecidableEq ι] in
private theorem complement_size (hd : S.DistGE d) (hk : 0 < S.numLogical)
    {A : Finset ι} (hA : S.CorrectsErasure A) :
    d + A.card ≤ Fintype.card ι := by
  classical
  by_contra! h
  have hc := card_compl_add_card A
  have hB := StabCode.correctsErasure_of_card_lt (L := Aᶜ) hd (by omega)
  have he := StabCode.numLogical_le_card_of_cover (S := S) (A := A) (B := Aᶜ)
    (C := ∅) (StabCode.correctsErasure_iff_symp.mp hA)
    (StabCode.correctsErasure_iff_symp.mp hB) (by simp)
  exact hk.not_ge (by simpa using he)

omit [DecidableEq ι] in
/-- Two correctable tilings with offset `(w,w)`. Each shift is counted once. -/
theorem paired_tilings (hd : S.DistGE d) (hk : 0 < S.numLogical) (hp : 0 < p)
    (hw : w ≤ p) (hc : ∀ s, S.CorrectsErasure (trim pos p w s)) :
    d * p ≤ 2 * w * Fintype.card ι ∧
    S.numLogical * p ^ 2 ≤ 2 * w ^ 2 * Fintype.card ι := by
  classical
  constructor
  · have h := sum_le_sum (s := range p ×ˢ range p) fun s _ ↦ complement_size hd hk (hc s)
    simp only [sum_add_distrib, sum_trim_zero pos hp, sum_const, card_product, card_range,
      smul_eq_mul] at h
    apply Nat.le_of_mul_le_mul_right _ hp
    have he : p = p - w + w := by omega
    generalize p - w = q at h he
    rw [he] at h ⊢
    nlinarith only [h, Nat.zero_le (w ^ 2 * Fintype.card ι)]
  · refine le_trans ?_ (sum_double_gap pos hp hw)
    rw [mul_comm, show p ^ 2 = (range p ×ˢ range p).card by simp [pow_two],
      ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun s _ ↦ StabCode.numLogical_le_card_of_cover
      (StabCode.correctsErasure_iff_symp.mp (hc s))
      (StabCode.correctsErasure_iff_symp.mp (hc (s + (w, w)))) (union_compl _)

/-- **Finite-size separation bound.** The pitch includes the outer strips of the
largest correctable squares obtained by the collar argument. -/
theorem pitch_bound (hp : Function.Injective pos) (hs : Splits (spacing pos) (w + 1) S)
    (hd : S.DistGE d) (hk : 0 < S.numLogical) (hw : 0 < w) (hdw : 4 * w ^ 2 < d) :
    let P := 2 * w + (d - 1) / (4 * w)
    d * P ≤ 2 * w * Fintype.card ι ∧
      S.numLogical * P ^ 2 ≤ 2 * w ^ 2 * Fintype.card ι := by
  let P := 2 * w + (d - 1) / (4 * w)
  have hP : 2 * w ≤ P := Nat.le_add_right _ _
  have hp' : 0 < P := by omega
  refine paired_tilings hd hk hp' (by omega : w ≤ P) (pos := pos)
    (corrects_trim hs hp' (by omega) ?_)
  intro z
  refine corrects_square hp hs hd hw hdw z _ ?_
  have heq : P - w - w = (d - 1) / (4 * w) := by unfold P; omega
  rw [heq]
  exact (Nat.mul_div_le _ _).trans_lt (by omega)

/-- **Rate and distance for any separation scale.** Only the data placement matters,
including for a device whose ancillary region is arbitrarily large. -/
theorem split_bound (hp : Function.Injective pos) (hs : Splits (spacing pos) (w + 1) S)
    (hd : S.DistGE d) (hk : 0 < S.numLogical) (hd' : 2 ≤ d) :
    d ^ 2 ≤ 8 * w ^ 2 * Fintype.card ι ∧
      S.numLogical * d ^ 2 ≤ 32 * w ^ 4 * Fintype.card ι := by
  have hw : 0 < w := by
    by_contra! hw
    have h : w = 0 := by omega
    have hc : ∀ z, S.CorrectsErasure (sites pos (square z (1 - w))) := by
      intro z
      apply StabCode.correctsErasure_of_card_lt hd
      exact (card_sites_le hp _).trans_lt (by rw [card_square, h]; omega)
    have hh := (paired_tilings hd hk (p := 1) (by decide) (by omega : w ≤ 1)
      (corrects_trim hs (by decide) (by omega) hc)).2
    simp [h, hk.ne'] at hh
  by_cases hdw : 4 * w ^ 2 < d
  · obtain ⟨h1, h2⟩ := pitch_bound hp hs hd hk hw hdw
    let P := 2 * w + (d - 1) / (4 * w)
    have hle : d ≤ 4 * w * P := by
      have hm := Nat.lt_mul_div_succ (d - 1) (show 0 < 4 * w by omega)
      exact (show d ≤ 4 * w * ((d - 1) / (4 * w) + 1) by omega).trans
        (Nat.mul_le_mul_left _ (by unfold P; omega))
    constructor
    · calc
        d ^ 2 ≤ d * (4 * w * P) := by rw [pow_two]; exact Nat.mul_le_mul_left _ hle
        _ = 4 * w * (d * P) := by ring
        _ ≤ 4 * w * (2 * w * Fintype.card ι) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    · calc
        S.numLogical * d ^ 2 ≤ S.numLogical * (4 * w * P) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
        _ = 16 * w ^ 2 * (S.numLogical * P ^ 2) := by ring
        _ ≤ 16 * w ^ 2 * (2 * w ^ 2 * Fintype.card ι) := Nat.mul_le_mul_left _ h2
        _ = _ := by ring
  · have hdN := complement_size hd hk correctsErasure_empty
    have hkN := S.rank_add_numLogical
    constructor
    · rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by simpa using hdN)
    · calc
        S.numLogical * d ^ 2 ≤ Fintype.card ι * (4 * w ^ 2) ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * w ^ 4 * Fintype.card ι := by ring
        _ ≤ _ := by gcongr; norm_num

end AtomArray.Transport
