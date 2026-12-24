/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomLocalCodes
import FTQCLean.Binary.F2

/-!
# Existence of good local codes for quantum Tanner codes

We instantiate the bound on bad pairs of `FTQCLean.Classical.RandomLocalCodes` over `𝔽₂` in the
parameter regime of the quantum Tanner family (`FTQCLean.FT.QuantumTannerOverhead`): local codes
of length `n` with `s⁸ ≤ n ≤ 2 s⁸`, local distance `dloc = n / D + 1`, robustness up to weight
`s¹⁰`, and
resistance to puncturing of `s⁷` positions with robustness up to weight `s¹¹`.

**Main result** (`LinearCode.exists_good_localCodes`). If `64 ≤ D` and
`512 D (log₂ s + 1) ≤ s`, then for any two index sets `A`, `B` of size `n`, `s⁸ ≤ n ≤ 2 s⁸`,
there are codes
`C_A ≤ 𝔽₂^A`, `C_B ≤ 𝔽₂^B` with

* `dim C_A + dim C_B = n` and `dim C_A ≠ dim C_B`;
* `C_A`, `C_B`, `C_A^⊥`, `C_B^⊥` of distance at least `dloc`, and `n ≤ D dloc`;
* `C_A ⊞ C_B` and `C_A^⊥ ⊞ C_B^⊥` both `s¹⁰`-robust with parameters `dloc`;
* every puncturing of either removing at most `s⁷` positions `s¹¹`-robust with parameters
  `dloc - s⁷`.

These are exactly the local-code hypotheses of `QuantumTannerFamily`. In fact the proof shows
that at least five eighths of all pairs of `n / 4 × n` matrices `(G, H)` give such codes, as
`C_A = rowspace G` and `C_B = ker H` (`LinearCode.card_not_goodPair_regime_le`), following
Leverrier–Zémor, Theorem 18.

The numerical inputs are the Chernoff-type bound `V₂(n, d) λ^d ≤ (1 + λ)^n` for the volume of a
Hamming ball (`LinearCode.hammingBallCard_two_mul_pow_le`), with `λ = 1 / 16` and
`(17 / 16)^11 ≤ 2`, and the crude bound `V₂(N, w) ≤ (N + 1)^w`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Theorem 18.
-/

open Finset Module

namespace LinearCode

universe u

/-! ### Hamming ball volumes -/

/-- **Chernoff-type bound** for binary Hamming balls: `V₂(n, d) λ^d ≤ (1 + λ)^n` for
`0 ≤ λ ≤ 1`. -/
theorem hammingBallCard_two_mul_pow_le (n d : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (hammingBallCard 2 n d : ℝ) * t ^ d ≤ (1 + t) ^ n := by
  have hsum : (1 + t) ^ n = ∑ j ∈ range (max d n + 1), t ^ j * (n.choose j : ℝ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    refine sum_subset (range_subset_range.2 (Nat.succ_le_succ (le_max_right _ _)))
      fun j _ hjn => ?_
    simp only [mem_range, not_lt] at hjn
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hsum, hammingBallCard]
  push_cast
  rw [sum_mul]
  calc ∑ j ∈ range (d + 1), (1 : ℝ) ^ j * (n.choose j : ℝ) * t ^ d
      ≤ ∑ j ∈ range (d + 1), t ^ j * (n.choose j : ℝ) := by
        refine sum_le_sum fun j hj => ?_
        rw [one_pow, one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one h0 h1 (by simpa [Nat.lt_succ_iff] using hj)) (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (Nat.succ_le_succ (le_max_left _ _))) fun _ _ _ => by positivity

/-- A crude bound for binary Hamming balls: `V₂(N, w) ≤ (N + 1)^w`. -/
theorem hammingBallCard_two_le (N w : ℕ) : hammingBallCard 2 N w ≤ (N + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [hammingBallCard_succ, show 2 - 1 = 1 from rfl, one_pow, one_mul, pow_succ]
    have h1 : N.choose (w + 1) ≤ N ^ (w + 1) := Nat.choose_le_pow _ _
    have h2 : N ^ (w + 1) ≤ N * (N + 1) ^ w := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    nlinarith

/-- `V₂(n, d) ≤ 2^{n / 11 + 1 + 4 d}`, from the Chernoff-type bound with `λ = 1 / 16`. -/
theorem hammingBallCard_two_le_pow (n d : ℕ) :
    (hammingBallCard 2 n d : ℝ) ≤ 2 ^ (n / 11 + 1 + 4 * d) := by
  have h := hammingBallCard_two_mul_pow_le n d (t := 1 / 16) (by norm_num) (by norm_num)
  have h17 : ((1 : ℝ) + 1 / 16) ^ n ≤ 2 ^ (n / 11 + 1) := by
    have hr : ((1 : ℝ) + 1 / 16) ^ (n % 11) ≤ 2 :=
      calc ((1 : ℝ) + 1 / 16) ^ (n % 11) ≤ (1 + 1 / 16) ^ 10 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ 2 := by norm_num
    calc ((1 : ℝ) + 1 / 16) ^ n = (((1 : ℝ) + 1 / 16) ^ 11) ^ (n / 11) *
          ((1 : ℝ) + 1 / 16) ^ (n % 11) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≤ 2 ^ (n / 11) * 2 :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hr (by positivity)
            (by positivity)
      _ = 2 ^ (n / 11 + 1) := by rw [pow_succ]
  have h16 : ((1 : ℝ) / 16) ^ d * 2 ^ (4 * d) = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  calc (hammingBallCard 2 n d : ℝ)
        = (hammingBallCard 2 n d : ℝ) * ((1 / 16) ^ d * 2 ^ (4 * d)) := by
        rw [h16, mul_one]
    _ = (hammingBallCard 2 n d : ℝ) * (1 / 16) ^ d * 2 ^ (4 * d) := by ring
    _ ≤ 2 ^ (n / 11 + 1) * 2 ^ (4 * d) := by gcongr; exact h.trans h17
    _ = 2 ^ (n / 11 + 1 + 4 * d) := by rw [← pow_add]

/-! ### The parameters -/

/-- The quantum Tanner local distance `n / D + 1` for local codes of length `n`. -/
def qtDloc (n D : ℕ) : ℕ := n / D + 1

/-- The number of rows of the random matrices, `n / 4`. -/
def qtRows (n : ℕ) : ℕ := n / 4

theorem le_mul_qtDloc (n D : ℕ) (hD : 0 < D) : n ≤ D * qtDloc n D := by
  unfold qtDloc
  have := Nat.lt_mul_div_succ n hD
  linarith

/-- The regime hypothesis: `512 D (log₂ s + 1) ≤ s`. -/
def QtRegime (s D : ℕ) : Prop := 64 ≤ D ∧ 512 * D * (Nat.log 2 s + 1) ≤ s

namespace QtRegime

variable {s D n : ℕ} (h : QtRegime s D)

include h

theorem D_pos : 0 < D := by have := h.1; omega

theorem s_ge : 32768 ≤ s := by
  have := h.1; have := h.2
  nlinarith

theorem D_le : 512 * D ≤ s := by
  have := h.2
  nlinarith

/-- `s⁷ ≤ n / D` for `s⁸ ≤ n`. -/
theorem pow_seven_le (hn : s ^ 8 ≤ n) : s ^ 7 ≤ n / D := by
  rw [Nat.le_div_iff_mul_le h.D_pos]
  have : D ≤ s := by have := h.D_le; omega
  calc s ^ 7 * D ≤ s ^ 7 * s := Nat.mul_le_mul_left _ this
    _ = s ^ 8 := by ring
    _ ≤ n := hn

theorem pow_seven_le_dloc (hn : s ^ 8 ≤ n) : s ^ 7 ≤ qtDloc n D := by
  have := h.pow_seven_le hn; unfold qtDloc; omega

/-- The number of rows exceeds the puncturing budget. -/
theorem pow_seven_le_rows (hn : s ^ 8 ≤ n) : s ^ 7 ≤ qtRows n := by
  unfold qtRows
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have := h.s_ge
  calc s ^ 7 * 4 ≤ s ^ 7 * s := Nat.mul_le_mul_left _ (by omega)
    _ = s ^ 8 := by ring
    _ ≤ n := hn

/-- The light-row threshold `q₀ = dloc / s⁴` is at least `512 (log₂ s + 1) s³`. -/
theorem le_q₀ (hn : s ^ 8 ≤ n) : 512 * (Nat.log 2 s + 1) * s ^ 3 ≤ qtDloc n D / s ^ 4 := by
  have hD := h.D_pos
  have hs := h.s_ge
  have hs4 : 0 < s ^ 4 := by positivity
  set L := Nat.log 2 s + 1
  have hu : 512 * L ≤ s / D := by
    rw [Nat.le_div_iff_mul_le hD]; have := h.2
    calc 512 * L * D = 512 * D * L := by ring
      _ ≤ s := this
  have hu' : s / D * D ≤ s := Nat.div_mul_le_self _ _
  have h1 : s / D * s ^ 3 ≤ s ^ 4 / D := by
    rw [Nat.le_div_iff_mul_le hD]
    calc s / D * s ^ 3 * D = s / D * D * s ^ 3 := by ring
      _ ≤ s * s ^ 3 := Nat.mul_le_mul_right _ hu'
      _ = s ^ 4 := by ring
  have h2 : s ^ 4 / D ≤ s ^ 8 / D / s ^ 4 := by
    rw [Nat.le_div_iff_mul_le hs4, Nat.le_div_iff_mul_le hD]
    calc s ^ 4 / D * s ^ 4 * D = s ^ 4 / D * D * s ^ 4 := by ring
      _ ≤ s ^ 4 * s ^ 4 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = s ^ 8 := by ring
  have h3 : s ^ 8 / D / s ^ 4 ≤ qtDloc n D / s ^ 4 := by
    refine Nat.div_le_div_right ?_
    have := Nat.div_le_div_right (c := D) hn
    unfold qtDloc; omega
  calc 512 * L * s ^ 3 ≤ s / D * s ^ 3 := Nat.mul_le_mul_right _ hu
    _ ≤ _ := h1.trans (h2.trans h3)

end QtRegime

theorem pow_three_mul_le_two_pow (L : ℕ) (hL : 16 ≤ L) : 2 ^ 14 * L ^ 3 ≤ 2 ^ (2 * L) := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h3 : (L + 1) ^ 3 ≤ 4 * L ^ 3 := by
      have e1 : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
      have e2 : 16 * L ^ 2 ≤ L ^ 3 := by
        rw [pow_succ L 2, mul_comm (L ^ 2) L]; exact Nat.mul_le_mul_right _ hL
      have e3 : 16 * L ≤ L ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ hL
      omega
    calc 2 ^ 14 * (L + 1) ^ 3 ≤ 2 ^ 14 * (4 * L ^ 3) := Nat.mul_le_mul_left _ h3
      _ = 4 * (2 ^ 14 * L ^ 3) := by ring
      _ ≤ 4 * 2 ^ (2 * L) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (2 * (L + 1)) := by rw [mul_add, pow_add]; ring

/-- **The regime from the family's polynomial condition.** If `64 ≤ D` and `32768 D³ ≤ s`, then
`512 D (log₂ s + 1) ≤ s`. -/
theorem qtRegime_of_le {s D : ℕ} (hD : 64 ≤ D) (hs : 32768 * D ^ 3 ≤ s) : QtRegime s D := by
  refine ⟨hD, ?_⟩
  set L := Nat.log 2 s + 1
  have hD3 : 64 ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left hD 3
  have hs0 : 2 ^ 33 ≤ s := by
    calc 2 ^ 33 = 32768 * 64 ^ 3 := by norm_num
      _ ≤ 32768 * D ^ 3 := Nat.mul_le_mul_left _ hD3
      _ ≤ s := hs
  have hlog : 2 ^ (L - 1) ≤ s := by
    simp only [L, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 2 (by omega)
  have hL : 16 ≤ L := by
    have : 33 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) hs0
    omega
  have hsq : 2 ^ 12 * L ^ 3 ≤ s ^ 2 := by
    have h1 := pow_three_mul_le_two_pow L hL
    have h2 : 2 ^ (2 * L) = 4 * (2 ^ (L - 1)) ^ 2 := by
      rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; omega
    have h3 : (2 ^ (L - 1)) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hlog 2
    have : 2 ^ 14 * L ^ 3 = 4 * (2 ^ 12 * L ^ 3) := by ring
    omega
  have hcube : (512 * D * L) ^ 3 ≤ s ^ 3 := by
    calc (512 * D * L) ^ 3 = 2 ^ 12 * (32768 * D ^ 3) * L ^ 3 := by ring
      _ ≤ 2 ^ 12 * s * L ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = s * (2 ^ 12 * L ^ 3) := by ring
      _ ≤ s * s ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = s ^ 3 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 hcube

theorem two_pow_div_le {a b : ℕ} (h : a + 4 ≤ b) : (2 : ℝ) ^ a / 2 ^ b ≤ 1 / 16 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  calc (2 : ℝ) ^ a * 16 = 2 ^ (a + 4) := by rw [pow_add]; norm_num
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

/-- The key nonlinear estimate: the decay of a bad light word beats the number of light words
and of puncturings. -/
theorem QtRegime.exponent_le {s D n : ℕ} (h : QtRegime s D) (hn : s ^ 8 ≤ n)
    (hn' : n ≤ 2 * s ^ 8) :
    2 * n + 1 + (16 * (Nat.log 2 s + 1) + 2) * s ^ 11 + 4 ≤
      (qtRows n - s ^ 7) * (qtDloc n D / s ^ 4) := by
  have hs := h.s_ge
  set L := Nat.log 2 s + 1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  set a := s / 8
  have ha : s ≤ 8 * a + 7 := by omega
  have ha1 : 4096 ≤ a := by omega
  -- `qtRows n - s⁷ ≥ s⁷ a`
  have hk : s ^ 7 * a ≤ qtRows n - s ^ 7 := by
    have h4 : s ^ 7 * (s / 4) ≤ qtRows n := by
      unfold qtRows
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc s ^ 7 * (s / 4) * 4 = s ^ 7 * (s / 4 * 4) := by ring
        _ ≤ s ^ 7 * s := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ = s ^ 8 := by ring
        _ ≤ n := hn
    have h48 : 2 * a ≤ s / 4 := by omega
    have : s ^ 7 * (2 * a) ≤ s ^ 7 * (s / 4) := Nat.mul_le_mul_left _ h48
    have h1 : s ^ 7 ≤ s ^ 7 * a := Nat.le_mul_of_pos_right _ (by omega)
    have : s ^ 7 * (2 * a) = s ^ 7 * a + s ^ 7 * a := by ring
    omega
  have hq := h.le_q₀ hn
  have hprod : s ^ 7 * a * (512 * L * s ^ 3) ≤ (qtRows n - s ^ 7) * (qtDloc n D / s ^ 4) :=
    Nat.mul_le_mul hk hq
  have he : s ^ 7 * a * (512 * L * s ^ 3) = 512 * L * a * s ^ 10 := by ring
  rw [he] at hprod
  refine le_trans ?_ hprod
  -- `(16 L + 2) s¹¹ ≤ (16 L + 2) (8 a + 7) s¹⁰`
  have hY : s ^ 8 ≤ s ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hY1 : 1 ≤ s ^ 8 := Nat.one_le_pow _ _ (by omega)
  have h11 : (16 * L + 2) * s ^ 11 ≤ (16 * L + 2) * (8 * a + 7) * s ^ 10 := by
    have : s ^ 11 = s * s ^ 10 := by ring
    rw [this, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
  have hLY : s ^ 10 ≤ L * s ^ 10 := Nat.le_mul_of_pos_left _ hL
  have hc : (16 * L + 2) * (8 * a + 7) + 10 ≤ 512 * L * a := by nlinarith
  have : (16 * L + 2) * (8 * a + 7) * s ^ 10 + 10 * s ^ 10 ≤ 512 * L * a * s ^ 10 := by
    have := Nat.mul_le_mul_right (s ^ 10) hc
    linarith
  omega

open scoped Classical in
/-- **Most random local codes are good** (Leverrier–Zémor, Theorem 18, in the quantum Tanner
regime). For a length `n` with `s⁸ ≤ n ≤ 2 s⁸`, at most three eighths of the pairs of
`n / 4 × n` matrices over `𝔽₂` fail to be good. -/
theorem card_not_goodPair_regime_le {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {s D n : ℕ} (h : QtRegime s D) (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    (#{GH : Matrix (Fin (qtRows n)) A F2 × Matrix (Fin (qtRows n)) B F2 |
        ¬ GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
          ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) GH.1 GH.2} : ℝ) ≤
      Fintype.card (Matrix (Fin (qtRows n)) A F2) *
        Fintype.card (Matrix (Fin (qtRows n)) B F2) * (3 / 8) := by
  have hs := h.s_ge
  set k := qtRows n
  set dl := qtDloc n D
  set q₀ := dl / s ^ 4
  set L := Nat.log 2 s + 1
  have hn0 : 32768 ≤ n := le_trans hs ((Nat.le_self_pow (by norm_num) _).trans hn)
  have hq₀ : q₀ * s ^ 4 ≤ dl := Nat.div_mul_le_self _ _
  have h7 := h.pow_seven_le_dloc (D := D) hn
  have hbound := card_not_goodPair_le (K := F2) (A := A) (B := B) (n := n) (k := k)
    (d := 2 * dl) (p := s ^ 7) (w := s ^ 11) (ℓ := s ^ 4) (q₀ := q₀) hA hB (by omega)
    (h.pow_seven_le_rows hn) (by omega)
  refine hbound.trans ?_
  rw [ZMod.card]
  gcongr
  -- the three terms
  have hnD : n / D ≤ n / 64 := Nat.div_le_div_left h.1 (by norm_num)
  have hdl : dl = n / D + 1 := rfl
  have hV := hammingBallCard_two_le_pow n (2 * dl)
  push_cast
  have t1 : (2 : ℝ) ^ k * hammingBallCard 2 n (2 * dl) / 2 ^ n ≤ 1 / 16 := by
    calc (2 : ℝ) ^ k * hammingBallCard 2 n (2 * dl) / 2 ^ n
        ≤ 2 ^ k * 2 ^ (n / 11 + 1 + 4 * (2 * dl)) / 2 ^ n := by gcongr
      _ = 2 ^ (k + (n / 11 + 1 + 4 * (2 * dl))) / 2 ^ n := by rw [← pow_add]
      _ ≤ 1 / 16 := two_pow_div_le (by simp only [k, qtRows]; omega)
  have t2 : (hammingBallCard 2 n (2 * dl) : ℝ) / 2 ^ k ≤ 1 / 16 := by
    calc (hammingBallCard 2 n (2 * dl) : ℝ) / 2 ^ k
        ≤ 2 ^ (n / 11 + 1 + 4 * (2 * dl)) / 2 ^ k := by gcongr
      _ ≤ 1 / 16 := two_pow_div_le (by simp only [k, qtRows]; omega)
  have t3 : ((2 : ℝ) ^ (2 * n) + 1) * hammingBallCard 2 (n * n) (s ^ 11) *
      ((2 : ℝ) ^ s ^ 7 / 2 ^ k) ^ q₀ ≤ 1 / 16 := by
    have hpk : s ^ 7 ≤ k := h.pow_seven_le_rows hn
    have hsL : n * n + 1 ≤ 2 ^ (16 * L + 2) := by
      have hlt : s < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
      have h16 : s ^ 16 < 2 ^ (16 * L) := by
        calc s ^ 16 < (2 ^ L) ^ 16 := Nat.pow_lt_pow_left hlt (by norm_num)
          _ = 2 ^ (16 * L) := by rw [← pow_mul, mul_comm]
      have : n * n ≤ 4 * s ^ 16 := by
        calc n * n ≤ (2 * s ^ 8) * (2 * s ^ 8) := Nat.mul_le_mul hn' hn'
          _ = 4 * s ^ 16 := by ring
      have e : 2 ^ (16 * L + 2) = 4 * 2 ^ (16 * L) := by rw [pow_add]; ring
      omega
    have hW : (hammingBallCard 2 (n * n) (s ^ 11) : ℝ) ≤ 2 ^ ((16 * L + 2) * s ^ 11) := by
      have := (hammingBallCard_two_le (n * n) (s ^ 11)).trans
        (Nat.pow_le_pow_left hsL (s ^ 11))
      rw [← pow_mul] at this
      exact_mod_cast this
    have h2n : (2 : ℝ) ^ (2 * n) + 1 ≤ 2 ^ (2 * n + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ (2 * n) := one_le_pow₀ (by norm_num); linarith
    have hθ : ((2 : ℝ) ^ s ^ 7 / 2 ^ k) ^ q₀ = 1 / 2 ^ ((k - s ^ 7) * q₀) := by
      rw [div_pow, ← pow_mul, ← pow_mul, eq_div_iff (by positivity), div_mul_eq_mul_div,
        div_eq_one_iff_eq (by positivity), ← pow_add]
      congr 1
      rw [← Nat.add_mul, Nat.add_sub_cancel' hpk]
    rw [hθ]
    calc ((2 : ℝ) ^ (2 * n) + 1) * hammingBallCard 2 (n * n) (s ^ 11) *
          (1 / 2 ^ ((k - s ^ 7) * q₀))
        ≤ 2 ^ (2 * n + 1) * 2 ^ ((16 * L + 2) * s ^ 11) * (1 / 2 ^ ((k - s ^ 7) * q₀)) := by
          gcongr
      _ = 2 ^ (2 * n + 1 + (16 * L + 2) * s ^ 11) / 2 ^ ((k - s ^ 7) * q₀) := by
          rw [pow_add]; ring
      _ ≤ 1 / 16 := two_pow_div_le (h.exponent_le hn hn')
  linarith

/-- **Good local codes** for quantum Tanner codes with parameters `s`, `D` and length `n`: every
local-code hypothesis of `QuantumTannerFamily`, with local distance `dloc = n / D + 1`. -/
structure GoodLocalCodes {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s D n : ℕ) (CA : LinearCode F2 A) (CB : LinearCode F2 B) : Prop where
  distA : ∀ a ∈ CA, a ≠ 0 → qtDloc n D ≤ hammingNorm a
  distB : ∀ b ∈ CB, b ≠ 0 → qtDloc n D ≤ hammingNorm b
  distA' : ∀ a ∈ CA.dual, a ≠ 0 → qtDloc n D ≤ hammingNorm a
  distB' : ∀ b ∈ CB.dual, b ≠ 0 → qtDloc n D ≤ hammingNorm b
  rob : IsRobust CA CB (qtDloc n D) (qtDloc n D) (s ^ 10)
  rob' : IsRobust CA.dual CB.dual (qtDloc n D) (qtDloc n D) (s ^ 10)
  punct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
    IsRobust (CA.puncture A') (CB.puncture B') (qtDloc n D - s ^ 7) (qtDloc n D - s ^ 7) (s ^ 11)
  punct' : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
    IsRobust (CA.dual.puncture A') (CB.dual.puncture B') (qtDloc n D - s ^ 7)
      (qtDloc n D - s ^ 7) (s ^ 11)
  rank : finrank F2 CA + finrank F2 CB = n
  rank_ne : finrank F2 CA ≠ finrank F2 CB

/-- **Good pairs give good local codes.** In the quantum Tanner regime, a good pair `(G, H)`
yields local codes `ofGenerator G` and `ofCheck H` with every property required by
`QuantumTannerFamily`. -/
theorem goodLocalCodes_of_goodPair {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {s D n : ℕ} (h : QtRegime s D) (hn : s ^ 8 ≤ n) (hB : Fintype.card B = n)
    {G : Matrix (Fin (qtRows n)) A F2} {H : Matrix (Fin (qtRows n)) B F2}
    (hGH : GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
      ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) G H) :
    GoodLocalCodes s D n (ofGenerator G) (ofCheck H) := by
  set dl := qtDloc n D
  have hs := h.s_ge
  have h7 := h.pow_seven_le_dloc (D := D) hn
  have hm : (dl / s ^ 4 - 1) * s ^ 4 ≤ dl :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _)
  have hw : s ^ 11 / (s ^ 4 + 1) ≤ s ^ 7 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : s ^ 11 = s ^ 7 * s ^ 4 := by ring
    nlinarith [Nat.zero_le (s ^ 7)]
  refine ⟨fun a ha ha0 => ?_, fun b hb hb0 => ?_, fun a ha ha0 => ?_,
    fun b hb hb0 => ?_, ?_, ?_, fun A' B' hAB => ?_, fun A' B' hAB => ?_, ?_, ?_⟩
  · have := hGH.dist_A a ha ha0; omega
  · have := hGH.dist_B b hb hb0; omega
  · have := hGH.dist_A_dual a ha ha0; omega
  · have := hGH.dist_B_dual b hb hb0; omega
  · exact (hGH.isRobust (by omega) (by omega)).mono (by omega) (by omega)
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  · exact (hGH.isRobust_dual (by omega) (by omega)).mono (by omega) (by omega)
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  · exact (hGH.isRobust_puncture (by omega) (by omega) A' B' hAB).mono (by omega) (by omega)
      le_rfl
  · exact (hGH.isRobust_dual_puncture (by omega) (by omega) A' B' hAB).mono (by omega)
      (by omega) le_rfl
  · have := hGH.finrank_B
    rw [hGH.finrank_A, hB] at *
    omega
  · have hB' := hGH.finrank_B
    rw [hGH.finrank_A]
    rw [hB] at hB'
    have : 4 * qtRows n ≤ n := by unfold qtRows; omega
    have : 1 ≤ qtRows n := le_trans (Nat.one_le_pow _ _ (by omega)) (h.pow_seven_le_rows hn)
    omega

/-- **Existence of good local codes** for quantum Tanner codes. In the regime
`64 ≤ D`, `512 D (log₂ s + 1) ≤ s`, there are local codes of every length `n` with
`s⁸ ≤ n ≤ 2 s⁸` with every property required by `QuantumTannerFamily`. -/
theorem exists_good_localCodes {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {s D n : ℕ} (h : QtRegime s D) (hn : s ^ 8 ≤ n) (hn' : n ≤ 2 * s ^ 8)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    ∃ (CA : LinearCode F2 A) (CB : LinearCode F2 B), GoodLocalCodes s D n CA CB := by
  classical
  have hcount := card_not_goodPair_regime_le h hn hn' hA hB
  set N := Fintype.card (Matrix (Fin (qtRows n)) A F2) *
    Fintype.card (Matrix (Fin (qtRows n)) B F2)
  have hN : 0 < N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  obtain ⟨⟨G, H⟩, hGH⟩ : ∃ GH : Matrix (Fin (qtRows n)) A F2 × Matrix (Fin (qtRows n)) B F2,
      GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
        ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) GH.1 GH.2 := by
    by_contra hall
    simp only [not_exists] at hall
    have : (#{GH : Matrix (Fin (qtRows n)) A F2 × Matrix (Fin (qtRows n)) B F2 |
        ¬ GoodPair (qtRows n) (2 * qtDloc n D) (s ^ 7) (s ^ 11) (s ^ 4)
          ((qtDloc n D / s ^ 4 - 1) * s ^ 4 + 1) GH.1 GH.2} : ℝ) = N := by
      rw [filter_true_of_mem fun GH _ => hall GH, card_univ, Fintype.card_prod]
    rw [this] at hcount
    have : (0 : ℝ) < N := by exact_mod_cast hN
    push_cast [N] at hcount this
    linarith
  dsimp only at hGH
  exact ⟨_, _, goodLocalCodes_of_goodPair h hn hB hGH⟩

end LinearCode
