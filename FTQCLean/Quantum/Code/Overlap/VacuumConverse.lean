/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.ShellTransition
import FTQCLean.ForMathlib.Coding.TransitionFilter
import FTQCLean.ForMathlib.Coding.ClippedMoment

/-!
# A stronger distance penalty for high overlap

When the projection probability of a basis word is close to one, all
logical states have small expected Hamming distance to the word after
truncation at any chosen radius. An orthogonal logical state has no
vacuum component. Off-diagonal detectability also controls its first
shell, increasing the leading constant of the rejection bound to two.
-/

open Finset Module Polynomial.HammingFilter

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {m b : ℕ} {v : (ι → X) → ℂ} {x : ι → X}

/-- The mean Hamming distance truncated at `b+1`, in any logical
state. At small rejection probability this strengthens the usual
constraint from one logical state missing the entire ball. -/
theorem DistGE.truncated_mean_le (hd : Q.DistGE (m + 1)) (hv : v ∈ Q)
    (x : ι → X) (hb : b + 1 < Fintype.card ι) :
    (m : ℝ) ^ 2 * ∑ y, Complex.normSq (v y) * (min (hammingDist x y) (b + 1) : ℕ) ≤
      ((Fintype.card ι : ℝ) - b - 1 + (m : ℝ) ^ 2 * (b + 1 : ℝ)) *
        (1 - Q.basisOverlap x) * ∑ y, Complex.normSq (v y) := by
  let N := Fintype.card ι
  let G := gain N b 0 m
  let p := chebyshevPoly N b m
  let D := (N : ℝ) - b - 1
  let B := (b : ℝ) + 1
  let T := ∑ y, Complex.normSq (v y)
  let M := ∑ y, Complex.normSq (v y) * (min (hammingDist x y) (b + 1) : ℕ)
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by
    have : (b : ℝ) + 1 < N := by exact_mod_cast hb
    unfold D
    linarith
  have hT : 0 ≤ T := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hx := sub_nonneg.mpr (Q.basisOverlap_mem x).2
  change (m : ℝ) ^ 2 * M ≤ (D + (m : ℝ) ^ 2 * B) * (1 - Q.basisOverlap x) * T
  by_cases hm : m = 0
  · subst m
    rw [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hg : (m : ℝ) ^ 2 * B ≤ D * (G - 1) := (gain_bounds hb m).1
  have hg' : 0 < G - 1 := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hg) hD.le
  have hp (y : ι → X) : 0 ≤ p.eval (hammingDist x y : ℝ) :=
    (chebyshev (Nat.zero_le b) hb m).nonneg _ hammingDist_le_card_fintype
  have hvp : Q.basisOverlap x * G * T ≤
      ∑ y, Complex.normSq (v y) * p.eval (hammingDist x y : ℝ) := by
    rcases (Q.basisOverlap_mem x).1.eq_or_lt with he | hp'
    · rw [← he, zero_mul, zero_mul]
      exact sum_nonneg fun y _ => mul_nonneg (Complex.normSq_nonneg _) (hp y)
    have he : p.eval 0 = G := by
      simpa only [Nat.cast_zero] using eval_chebyshevPoly_at (Nat.zero_le b) hb m
    rw [← he]
    exact hd.basisOverlap_mul_le x p (Nat.lt_succ_of_le (natDegree_chebyshevPoly _ _ _))
      (fun y _ => hp y) v hv hp'
  have hclip : (G - 1) * M ≤ B * (G * T -
      ∑ y, Complex.normSq (v y) * p.eval (hammingDist x y : ℝ)) := by
    unfold M T
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    have ht : (G - 1) * (min (hammingDist x y) (b + 1) : ℕ) ≤
        B * (G - p.eval (hammingDist x y : ℝ)) :=
      gain_sub_eval_ge_min hb _ _ hammingDist_le_card_fintype
    linarith only [mul_le_mul_of_nonneg_left ht (Complex.normSq_nonneg (v y))]
  have hc : (G - 1) * M ≤ B * G * (1 - Q.basisOverlap x) * T := by
    linarith only [hclip, mul_le_mul_of_nonneg_left hvp hB.le]
  have he : (m : ℝ) ^ 2 * B * G ≤ (D + (m : ℝ) ^ 2 * B) * (G - 1) := by
    linarith only [hg]
  apply (mul_le_mul_iff_right₀ hg').mp
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hx) hT]

/-- A shifted Dirichlet kernel bounds the first shell of a logical
vector vanishing on the tested word. The distance cost is `2h+1`. -/
theorem DistGE.first_shell_le {h : ℕ} (hd : Q.DistGE (m + 1)) (hh : 2 * h + 1 ≤ m)
    (hv : v ∈ Q) (hvx : v x = 0) (hp : 0 < Q.basisOverlap x) :
    (∑ y ∈ univ.filter (fun y => hammingDist x y = 1), Complex.normSq (v y)) *
        (2 * (h : ℝ) + 1) ^ 2 ≤
      (1 - Q.basisOverlap x) ^ 2 * ((Fintype.card ι : ℝ) + (2 * (h : ℝ) + 1) ^ 2) *
        ∑ z, Complex.normSq (v z) := by
  obtain ⟨p, hdeg, he, hb⟩ := exists_transition_filter (Fintype.card ι) 1 h
  rw [← he]
  apply hd.shell_transition_sq_le (by decide) (by omega) _ hv hvx hp
  intro j hj
  rw [Nat.choose_one_right, he]
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    positivity
  · have hc := hb j h hj
    rw [Nat.cast_one] at hc
    linarith [hc.1, hc.2]

/-- **Two-shell converse.** Write `δ` for the basis rejection probability.
The first term charges distance two to every nonvacuum word. The quadratic
correction accounts for the first shell. One may take `2h+1` to be the
largest odd number at most `m`. -/
theorem DistGE.two_shell_converse {h : ℕ} (hd : Q.DistGE (m + 1))
    (hk : 2 ≤ finrank ℂ Q) (hh : 2 * h + 1 ≤ m) (x : ι → X) :
    let A := (m : ℝ) ^ 2
    let B := (2 * (h : ℝ) + 1) ^ 2
    let N := (Fintype.card ι : ℝ)
    let δ := 1 - Q.basisOverlap x
    2 * A * B ≤ (N - 2 + 2 * A) * B * δ + A * (N + B) * δ ^ 2 := by
  intro A B N δ
  have hn : 1 + 1 < Fintype.card ι := by
    have := two_mul_add_one_le_card_of_distGE hk hd
    omega
  have hN : 2 < N := by
    unfold N
    exact_mod_cast (show 2 < Fintype.card ι from hn)
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  rcases (Q.basisOverlap_mem x).1.eq_or_lt with he | hp
  · have hδ : δ = 1 := by simp [δ, ← he]
    rw [hδ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hN.le) hB, mul_nonneg hA
      (show 0 ≤ N + B by linarith)]
  obtain ⟨v, hv, hx, hv'⟩ := exists_avoiding (fun _ : Unit => x)
    (by rw [Fintype.card_unit]; exact hk : Fintype.card Unit < finrank ℂ Q)
  have hvx : v x = 0 := hx ()
  let T := ∑ z, Complex.normSq (v z)
  let S := ∑ y ∈ univ.filter (fun y => hammingDist x y = 1), Complex.normSq (v y)
  have ht : 0 < T := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, mem_univ _, Complex.normSq_pos.mpr hi⟩
  have hsum : (∑ y, Complex.normSq (v y) * (min (hammingDist x y) (1 + 1) : ℕ)) =
      2 * T - S := by
    unfold T S
    rw [Finset.mul_sum, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst y
      simp [hvx]
    have hh' := hammingDist_pos.mpr h
    by_cases he : hammingDist x y = 1
    · rw [ite_eq_left he, he, min_eq_left (by decide), Nat.cast_one]
      ring
    · rw [ite_eq_right he, min_eq_right (by omega), Nat.cast_add, Nat.cast_one]
      ring
  have hmean : A * (2 * T - S) ≤ (N - 2 + 2 * A) * δ * T := by
    have hm := hd.truncated_mean_le hv x hn
    rw [hsum, Nat.cast_one] at hm
    unfold A N δ
    linarith
  have hs : S * B ≤ δ ^ 2 * (N + B) * T := hd.first_shell_le hh hv hvx hp
  apply (mul_le_mul_iff_left₀ ht).mp
  linarith only [mul_le_mul_of_nonneg_right hmean hB, mul_le_mul_of_nonneg_right hs hA]

/-- In particular the leading coefficient of `m²/N` is at least two,
uniformly over local alphabets and logical dimensions above one. -/
theorem DistGE.vacuum_rejection (hd : Q.DistGE (m + 1))
    (hk : 2 ≤ finrank ℂ Q) (hm : 0 < m) (x : ι → X) :
    2 * (m : ℝ) ^ 2 ≤ ((Fintype.card ι : ℝ) - 2 + 10 * (m : ℝ) ^ 2) *
      (1 - Q.basisOverlap x) := by
  let h := (m - 1) / 2
  let A := (m : ℝ) ^ 2
  let B := (2 * (h : ℝ) + 1) ^ 2
  let N := (Fintype.card ι : ℝ)
  let δ := 1 - Q.basisOverlap x
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Q.basisOverlap_mem x).2
  have h₁ : 2 * h + 1 ≤ m := by unfold h; omega
  have h₂ : m ≤ 2 * (2 * h + 1) := by unfold h; omega
  have hA : 1 ≤ A := one_le_pow₀ (by exact_mod_cast hm : 1 ≤ (m : ℝ))
  have hB : 0 < B := by unfold B; positivity
  have hBA : B ≤ A := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast h₁ : 2 * (h : ℝ) + 1 ≤ m) 2
  have hAB : A ≤ 4 * B := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m)
      (by exact_mod_cast h₂ : (m : ℝ) ≤ 2 * (2 * h + 1 : ℝ)) 2
    unfold A B
    linarith
  change 2 * A ≤ (N - 2 + 10 * A) * δ
  rcases le_total ((N + B) * δ) (2 * A) with hle | hle
  · have hh : 2 * A * B ≤ (N - 2 + 2 * A) * B * δ + A * (N + B) * δ ^ 2 :=
      hd.two_shell_converse hk h₁ x
    apply (mul_le_mul_iff_left₀ hB).mp
    have haux := mul_le_mul_of_nonneg_right hle (mul_nonneg (zero_le_one.trans hA) hδ)
    have haux' := mul_le_mul_of_nonneg_right hAB (mul_nonneg (zero_le_one.trans hA) hδ)
    linarith only [hh, haux, haux']
  · exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hδ)

end QCode
