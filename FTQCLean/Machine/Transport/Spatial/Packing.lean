/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Tiling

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
theorem complement_size (hd : S.DistGE d) (hk : 0 < S.numLogical)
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
/-- A lower bound on every gap size gives a bound on the pitch. -/
theorem single_tiling (hp : 0 < p) (hw : w ≤ p)
    (hc : ∀ s, d + (trim pos p w s).card ≤ Fintype.card ι) :
    d * p ≤ 2 * w * Fintype.card ι := by
  have h := sum_le_sum (s := range p ×ˢ range p) fun s _ ↦ hc s
  simp only [sum_add_distrib, sum_trim_zero pos hp, sum_const, card_product, card_range,
    smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_right _ hp
  have he : p = p - w + w := by omega
  generalize p - w = q at h he
  rw [he] at h ⊢
  nlinarith only [h, Nat.zero_le (w ^ 2 * Fintype.card ι)]

omit [DecidableEq ι] in
/-- Two correctable tilings with offset `(w,w)`. Each shift is counted once. -/
theorem paired_tilings (hd : S.DistGE d) (hk : 0 < S.numLogical) (hp : 0 < p)
    (hw : w ≤ p) (hc : ∀ s, S.CorrectsErasure (trim pos p w s)) :
    d * p ≤ 2 * w * Fintype.card ι ∧
    S.numLogical * p ^ 2 ≤ 2 * w ^ 2 * Fintype.card ι := by
  classical
  constructor
  · exact single_tiling hp hw (fun s ↦ complement_size hd hk (hc s))
  · refine le_trans ?_ (sum_double_gap pos hp hw)
    rw [mul_comm, show p ^ 2 = (range p ×ˢ range p).card by simp [pow_two],
      ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun s _ ↦ StabCode.numLogical_le_card_of_cover
      (StabCode.correctsErasure_iff_symp.mp (hc s))
      (StabCode.correctsErasure_iff_symp.mp (hc (s + (w, w)))) (union_compl _)

/-- Pitch for a square whose outer width-`w` shell has fewer than `d` sites.
At zero separation use unit tiles. -/
def collarPitch (d w : ℕ) := max 1 (2 * w + (d - 1) / (4 * w))

theorem collarPitch_spec (hd : 2 ≤ d) (w : ℕ) :
    let p := collarPitch d w
    0 < p ∧ w ≤ p ∧ 4 * w * (p - w - w) < d ∧ (w = 0 → p ^ 2 < d) ∧
      (w = 0 ∨ d ≤ 4 * w * p) := by
  by_cases hw : w = 0
  · simp [hw, collarPitch]
    omega
  let P := collarPitch d w
  have hn := Nat.zero_le ((d - 1) / (4 * w))
  have he : P = 2 * w + (d - 1) / (4 * w) := max_eq_right (by omega)
  have hm := Nat.lt_mul_div_succ (d - 1) (show 0 < 4 * w by omega)
  have hp : d ≤ 4 * w * P :=
    (show d ≤ 4 * w * ((d - 1) / (4 * w) + 1) by omega).trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨show 0 < P by omega, show w ≤ P by omega, ?_, fun h => (hw h).elim, Or.inr hp⟩
  rw [show collarPitch d w - w - w = (d - 1) / (4 * w) by change P - w - w = _; omega]
  exact (Nat.mul_div_le _ _).trans_lt (by omega)

theorem scale_distance {n : ℕ} (hp : 0 < p) (hl : w = 0 ∨ d ≤ 4 * w * p)
    (h : d * p ≤ 2 * w * n) : d ^ 2 ≤ 8 * w ^ 2 * n := by
  rcases hl with rfl | hl
  · simp only [mul_zero, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
    simp [h.resolve_right hp.ne']
  calc
    d ^ 2 ≤ d * (4 * w * p) := by rw [pow_two]; exact Nat.mul_le_mul_left _ hl
    _ = 4 * w * (d * p) := by ring
    _ ≤ 4 * w * (2 * w * n) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Convert a finite pitch bound to a rate bound, retaining an additive cost. -/
theorem scale_rate {a b k n : ℕ} (hp : 0 < p) (hl : w = 0 ∨ d ≤ 4 * w * p)
    (h : k * p ^ 2 ≤ b * p ^ 2 + a * w ^ 2 * n) :
    k * d ^ 2 ≤ b * d ^ 2 + 16 * a * w ^ 4 * n := by
  have hw : a * w ^ 2 * n * d ^ 2 ≤ a * w ^ 2 * n * (4 * w * p) ^ 2 := by
    rcases hl with rfl | hl
    · simp
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  nlinarith only [Nat.mul_le_mul_right (d ^ 2) h, hw]

omit [DecidableEq ι] in
theorem large_gap_bounds (hd : S.DistGE d) (hk : 0 < S.numLogical) (hdw : d ≤ 4 * w ^ 2) :
    d ^ 2 ≤ 8 * w ^ 2 * Fintype.card ι ∧
      S.numLogical * d ^ 2 ≤ 32 * w ^ 4 * Fintype.card ι := by
  have hdN := complement_size hd hk correctsErasure_empty
  have hkN := S.rank_add_numLogical
  constructor
  · rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by simpa using hdN)
  · calc
      S.numLogical * d ^ 2 ≤ Fintype.card ι * (4 * w ^ 2) ^ 2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hdw 2)
      _ = 16 * w ^ 4 * Fintype.card ι := by ring
      _ ≤ _ := by gcongr; norm_num

/-- **Finite-size separation bound.** The pitch includes the outer strips of the
largest correctable squares obtained by the collar argument. -/
theorem pitch_bound (hp : Function.Injective pos) (hs : Splits (spacing pos) (w + 1) S)
    (hd : S.DistGE d) (hk : 0 < S.numLogical) (hd' : 2 ≤ d) (hdw : 4 * w ^ 2 < d) :
    let P := collarPitch d w
    d * P ≤ 2 * w * Fintype.card ι ∧
      S.numLogical * P ^ 2 ≤ 2 * w ^ 2 * Fintype.card ι := by
  obtain ⟨hp', hw, hL, h0, _⟩ := collarPitch_spec hd' w
  refine paired_tilings hd hk hp' hw (pos := pos) (corrects_trim hs hp' hw ?_)
  intro z
  by_cases h : w = 0
  · apply StabCode.correctsErasure_of_card_lt hd
    refine (card_sites_le hp _).trans_lt ?_
    simpa only [card_square, h, Nat.sub_zero] using h0 h
  exact corrects_square hp hs hd (by omega) hdw z _ hL

/-- **Rate and distance for any separation scale.** Only the data placement matters,
including for a device whose ancillary region is arbitrarily large. -/
theorem split_bound (hp : Function.Injective pos) (hs : Splits (spacing pos) (w + 1) S)
    (hd : S.DistGE d) (hk : 0 < S.numLogical) (hd' : 2 ≤ d) :
    d ^ 2 ≤ 8 * w ^ 2 * Fintype.card ι ∧
      S.numLogical * d ^ 2 ≤ 32 * w ^ 4 * Fintype.card ι := by
  by_cases hdw : 4 * w ^ 2 < d
  · obtain ⟨h1, h2⟩ := pitch_bound hp hs hd hk hd' hdw
    obtain ⟨hp', _, _, _, hl⟩ := collarPitch_spec hd' w
    refine ⟨scale_distance hp' hl h1, ?_⟩
    have h := scale_rate (a := 2) (b := 0) (k := S.numLogical) (n := Fintype.card ι)
      hp' hl (by simpa using h2)
    simpa using h
  exact large_gap_bounds hd hk (le_of_not_gt hdw)

end AtomArray.Transport
