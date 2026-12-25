/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillRecursiveLayout

/-!
# Knill's `C4/C6` scheme: the threshold of the recursion as a function of the counts

Knill (*Quantum computing with realistically noisy devices*, quant-ph/0410199, Discussion) asks
whether the high thresholds of his `C4/C6` scheme can be mathematically proven. The library
proves a threshold for the scheme under adversarial local stochastic noise
(`KnillConcat.Top.knill_scheme_threshold_e2`, `q ≤ 10 ^ (-42)`), through the rate recursion
`KnillConcat.kb c d r` of `FTQCLean.FT.KnillFlaggedDecoding` and the bound
`KnillConcat.kb_odd_le` (`(κ (4 + d) r) ^ (2 ^ k) / κ`, `κ = kκ c d`). This file locates where
the constant is lost and removes the part of the loss that does not depend on the circuit.

## Where the constant is lost

With `A = 1 + c`, for every level `m ≥ 1` the recursion `kb` is exactly
`x' = B x ^ 2 + 3 A z`, `z' = B x ^ 2` (`x`: not correct, `z`: wrong; `B = A ^ 2 (3 + d)`,
`KnillConcat.kb_succ_of_pos`), started from `x₁ = 4 r + d r ^ 2`, `z₁ = 6 r ^ 2 + d r ^ 2`. The
term `3 A z` is linear: one wrong sub-block makes a `C6` decoding fail. The bound
`KnillConcat.two_level_step` of the library bounds `x` and `z` by the same `A a` at odd
levels and then uses `a ^ 2 ≤ a`, which squares the growth factor `μ ≈ A ^ 2 d` once more:
`κ ≈ A ^ 6 d ^ 3`. The wrong rate is in fact one order smaller than the not-correct rate at every
second level, and the right invariant is on the **wrong rates of two consecutive levels**
(`KnillConcat.pair_step`): if `z_m, z_{m+1} ≤ t` and `K t ≤ 1`, `K = B (1 + 3 A) ^ 2`, then
`z_{m+2}, z_{m+3} ≤ K t ^ 2`. This is the exact two-level dynamics of the recursion: the
sufficient condition `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1` and the divergence condition
`3 A B (4 r + d r ^ 2) > 1` (`KnillConcat.rec_unbounded`) differ by the factor
`(1 + 3 A) / (3 A)`, so the condition is the threshold of the recursion itself up to that factor.
For the counts of the scheme with `e = 2` it is `q ≤ 2.80 · 10 ^ (-19)` per location, against
`q ≤ 1.66 · 10 ^ (-42)` for the condition `κ (4 + d) r ≤ 1`.

A second loss is in the counts: in `KnillConcat.RecLayout.Counts` the two halves of a Bell pair
are bounded by `1 + c` gadgets each (`KnillConcat.RecLayout.hsz`), so a damaged Bell pair costs
`d A ^ 2 X ^ 2`; but the Bell pairs of the layout of the scheme have **singleton halves**
(`KnillConcat.Nested.half_gBell`, used inside `KnillConcat.Top.layout_counts`). With singleton
halves the cost is `d X ^ 2` and `B = 3 A ^ 2 + d` instead of `A ^ 2 (3 + d)`.

## Main results

* `KnillConcat.pair_step`, `KnillConcat.pairs_le` (**the two-level invariant**).
* `KnillConcat.rec_le` (**the threshold of the two-type recursion**): for any sequences with
  `x₁ = 4 r + d r ^ 2`, `z₁ = 6 r ^ 2 + d r ^ 2` and `x' = B x ^ 2 + 3 A z`, `z' = B x ^ 2` above
  level `1` (`3 + d ≤ B`), with `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`:
  `x_{2K+1}, z_{2K+1} ≤ θ ^ (2 ^ K) / ((1 + 3 A) B)` and
  `x_{2K+2} ≤ θ ^ (2 ^ (K + 1)) / ((1 + 3 A) B)`.
* `KnillConcat.rec_unbounded` (**the threshold is sharp**): if `3 A B (4 r + d r ^ 2) > 1`, the
  wrong rates of the even levels are unbounded.
* `KnillConcat.kb_odd_le_sharp`, `KnillConcat.kb_even_le_sharp`, `KnillConcat.kb_unbounded`:
  this applies to the library's `kb` with `B = (1 + c) ^ 2 (3 + d)`; the condition `θ ≤ 1`
  replaces `κ (4 + d) r ≤ 1`.
* `KnillConcat.kbS`: the recursion with singleton Bell halves; `KnillConcat.kbS_odd_le`,
  `KnillConcat.kbS_even_le`, `KnillConcat.kbS_unbounded`: its threshold,
  `B = 3 (1 + c) ^ 2 + d`.
* `KnillConcat.kbS_ceiling` (**a ceiling of the argument**): with at least `c ≥ 5` local gadgets
  per node and `r ≥ q`, the bound is unbounded for every `q > 1 / 7776`: no layout of this form
  certifies a threshold above `1.29 · 10 ^ (-4)`.
* `KnillConcat.RecLayout.CountsS` (the counts with singleton halves),
  `KnillConcat.RecLayout.wt_fam_leS` (**the failure families weigh at most `kbS`**),
  `KnillConcat.RecLayout.prob_fail_leDS`, `KnillConcat.RecLayout.prob_fail_odd_leDS`
  (**the threshold of a recursive layout as a function of its counts** `c`, `d`, `r`).
* `KnillConcat.kθ_le_of_lib`, `KnillConcat.kθS_le_of_lib`: the explicit conditions for the
  counts of the scheme (`e = 2`) hold for `q ≤ 2.5 · 10 ^ (-19)` and `q ≤ 10 ^ (-14)`.

The application to the whole scheme (the nested factories and the computation fed by them) is
in `FTQCLean.FT.KnillCountedThreshold`.

## Restrictions

* The recursion is a statement about counts `c`, `d`, `r`; the counts of the layout of the scheme
  are proved in `FTQCLean.FT.KnillCountedThreshold` and `FTQCLean.FT.KnillTopComputation`. Exact
  malignant-set counts of the factory circuit do not enter this argument, and by
  `KnillConcat.kbS_ceiling` no choice of counts of this form gives a threshold above
  `1.29 · 10 ^ (-4)` (see `docs/new-results/knill-c4c6-threshold.tex`).
-/

open Finset KnillHTower

namespace KnillConcat

/-! ### The two-level invariant -/

section TwoLevel

/-- **One step of the two-level invariant.** If the wrong rates `s₀`, `s₁` of two consecutive
levels are at most `t` and `K t ≤ 1`, `K = B (1 + 3 A) ^ 2`, then the wrong rates of the next two
levels, `s₂ = B (s₁ + 3 A s₀) ^ 2` and `B (s₂ + 3 A s₁) ^ 2`, are at most `K t ^ 2`. -/
theorem pair_step {A B t s₀ s₁ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hK : B * (1 + 3 * A) ^ 2 * t ≤ 1) (h₀ : 0 ≤ s₀) (h₁ : 0 ≤ s₁) (hs₀ : s₀ ≤ t)
    (hs₁ : s₁ ≤ t) :
    B * (s₁ + 3 * A * s₀) ^ 2 ≤ B * (1 + 3 * A) ^ 2 * t ^ 2 ∧
      B * (B * (s₁ + 3 * A * s₀) ^ 2 + 3 * A * s₁) ^ 2 ≤ B * (1 + 3 * A) ^ 2 * t ^ 2 := by
  have hu0 : 0 ≤ s₁ + 3 * A * s₀ := by positivity
  have hu : s₁ + 3 * A * s₀ ≤ (1 + 3 * A) * t := by nlinarith
  have hsq := pow_le_pow_left₀ hu0 hu 2
  rw [mul_pow] at hsq
  have h2 : B * (s₁ + 3 * A * s₀) ^ 2 ≤ B * (1 + 3 * A) ^ 2 * t ^ 2 := by
    calc B * (s₁ + 3 * A * s₀) ^ 2 ≤ B * ((1 + 3 * A) ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hB
      _ = B * (1 + 3 * A) ^ 2 * t ^ 2 := by ring
  refine ⟨h2, ?_⟩
  have h2t : B * (s₁ + 3 * A * s₀) ^ 2 ≤ t := by
    calc B * (s₁ + 3 * A * s₀) ^ 2 ≤ B * (1 + 3 * A) ^ 2 * t ^ 2 := h2
      _ = (B * (1 + 3 * A) ^ 2 * t) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right hK ht
      _ = t := one_mul t
  have hv0 : 0 ≤ B * (s₁ + 3 * A * s₀) ^ 2 + 3 * A * s₁ := by positivity
  have hv : B * (s₁ + 3 * A * s₀) ^ 2 + 3 * A * s₁ ≤ (1 + 3 * A) * t := by nlinarith
  have hsq' := pow_le_pow_left₀ hv0 hv 2
  rw [mul_pow] at hsq'
  calc B * (B * (s₁ + 3 * A * s₀) ^ 2 + 3 * A * s₁) ^ 2 ≤ B * ((1 + 3 * A) ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hsq' hB
    _ = B * (1 + 3 * A) ^ 2 * t ^ 2 := by ring

/-- **The wrong rates square every two levels.** If `z (m + 2) = B (z (m + 1) + 3 A z m) ^ 2`
above level `1`, `z 1, z 2 ≤ t` and `K t ≤ 1` (`K = B (1 + 3 A) ^ 2`), then
`z (2 j + 1), z (2 j + 2) ≤ (K t) ^ (2 ^ j) / K`. -/
theorem pairs_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) {z : ℕ → ℝ}
    (hz0 : ∀ m, 1 ≤ m → 0 ≤ z m)
    (hz : ∀ m, 1 ≤ m → z (m + 2) = B * (z (m + 1) + 3 * A * z m) ^ 2) {t : ℝ} (ht : 0 ≤ t)
    (h1 : z 1 ≤ t) (h2 : z 2 ≤ t) (hK : B * (1 + 3 * A) ^ 2 * t ≤ 1) : ∀ j : ℕ,
    z (2 * j + 1) ≤ (B * (1 + 3 * A) ^ 2 * t) ^ (2 ^ j) / (B * (1 + 3 * A) ^ 2) ∧
      z (2 * j + 2) ≤ (B * (1 + 3 * A) ^ 2 * t) ^ (2 ^ j) / (B * (1 + 3 * A) ^ 2)
  | 0 => by
    have hK0 : 0 < B * (1 + 3 * A) ^ 2 := by positivity
    simp only [mul_zero, zero_add, pow_zero, pow_one]
    rw [mul_div_cancel_left₀ _ hK0.ne']
    exact ⟨h1, h2⟩
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := pairs_le hA hB hz0 hz ht h1 h2 hK j
    have hK0 : 0 < B * (1 + 3 * A) ^ 2 := by positivity
    set K := B * (1 + 3 * A) ^ 2 with hKdef
    set T := (K * t) ^ (2 ^ j) / K with hT
    have hT0 : 0 ≤ T := by positivity
    have hKT : K * T ≤ 1 := by
      rw [hT, mul_div_cancel₀ _ hK0.ne']
      exact pow_le_one₀ (by positivity) hK
    have hnext : (K * t) ^ (2 ^ (j + 1)) / K = K * T ^ 2 := by
      rw [hT, pow_succ, pow_mul]
      field_simp
    rw [hnext]
    have e3 : z (2 * (j + 1) + 1) = B * (z (2 * j + 2) + 3 * A * z (2 * j + 1)) ^ 2 := by
      have := hz (2 * j + 1) (by omega)
      rwa [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring,
        show 2 * j + 1 + 1 = 2 * j + 2 by ring] at this
    have e4 : z (2 * (j + 1) + 2) =
        B * (z (2 * (j + 1) + 1) + 3 * A * z (2 * j + 2)) ^ 2 := by
      have := hz (2 * j + 2) (by omega)
      rwa [show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by ring,
        show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring] at this
    have hp := pair_step hA hB.le hT0 hKT (hz0 _ (by omega)) (hz0 _ (by omega)) ih1 ih2
    rw [e4, e3]
    exact hp

/-- **The threshold of the two-type recursion of Knill's scheme.** Let `x` (not correct) and
`z` (wrong) satisfy `x₁ = 4 r + d r ^ 2`, `z₁ = 6 r ^ 2 + d r ^ 2` (the `C4` level) and, at every
level `m ≥ 1`, `x_{m+1} = B x_m ^ 2 + 3 A z_m`, `z_{m+1} = B x_m ^ 2` (a `C6` level), with
`A ≥ 0`, `B ≥ 3 + d`. If `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`, then
`x_{2K+1} ≤ θ ^ (2 ^ K) / ((1 + 3 A) B)`, `z_{2K+1}` too, and
`x_{2K+2} ≤ θ ^ (2 ^ (K + 1)) / ((1 + 3 A) B)`. -/
theorem rec_le {A B d r : ℝ} {x z : ℕ → ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (hB : 3 + d ≤ B)
    (hr : 0 ≤ r) (hx1 : x 1 = 4 * r + d * r ^ 2) (hz1 : z 1 = 6 * r ^ 2 + d * r ^ 2)
    (hxs : ∀ m, 1 ≤ m → x (m + 1) = B * x m ^ 2 + 3 * A * z m)
    (hzs : ∀ m, 1 ≤ m → z (m + 1) = B * x m ^ 2)
    (hθ : (1 + 3 * A) * B * (4 * r + d * r ^ 2) ≤ 1) (K : ℕ) :
    x (2 * K + 1) ≤ ((1 + 3 * A) * B * (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * A) * B) ∧
      z (2 * K + 1) ≤ ((1 + 3 * A) * B * (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * A) * B) ∧
      x (2 * K + 2) ≤
        ((1 + 3 * A) * B * (4 * r + d * r ^ 2)) ^ (2 ^ (K + 1)) / ((1 + 3 * A) * B) := by
  have hB0 : 0 < B := by linarith
  have h3A : 1 ≤ 1 + 3 * A := by linarith
  have hD0 : 0 < (1 + 3 * A) * B := by positivity
  set x1 := 4 * r + d * r ^ 2 with hx1def
  have hx10 : 0 ≤ x1 := by positivity
  set θ := (1 + 3 * A) * B * x1 with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  -- nonnegativity
  have hnn : ∀ m, 1 ≤ m → 0 ≤ x m ∧ 0 ≤ z m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨by rw [hx1]; positivity, by rw [hz1]; positivity⟩
    | succ m hm ih =>
      rw [hxs m hm, hzs m hm]
      exact ⟨by have := ih.2; positivity, by positivity⟩
  have hzz : ∀ m, 1 ≤ m → z (m + 2) = B * (z (m + 1) + 3 * A * z m) ^ 2 := by
    intro m hm
    rw [hzs (m + 1) (by omega), hxs m hm, hzs m hm]
  have hxz : ∀ m, 1 ≤ m → x (m + 1) = z (m + 1) + 3 * A * z m := by
    intro m hm
    rw [hxs m hm, hzs m hm]
  -- the start of the invariant
  set t := B * x1 ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hz2 : z 2 = t := by rw [hzs 1 le_rfl, hx1]
  have hz1t : z 1 ≤ t := by
    rw [hz1, ht, hx1def]
    have hsq : 16 * r ^ 2 ≤ (4 * r + d * r ^ 2) ^ 2 := by
      nlinarith [mul_nonneg hd (pow_nonneg hr 3), sq_nonneg (d * r ^ 2)]
    have h6 : (6 + d) * r ^ 2 ≤ B * (16 * r ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg r), sq_nonneg r]
    have h7 := mul_le_mul_of_nonneg_left hsq hB0.le
    nlinarith
  have hKt : B * (1 + 3 * A) ^ 2 * t = θ ^ 2 := by rw [ht, hθdef]; ring
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ0 hθ
  have hpairs := pairs_le hA hB0 (fun m hm => (hnn m hm).2) hzz ht0 hz1t hz2.le
    (by rw [hKt]; exact hθ2)
  rw [hKt] at hpairs
  have hKD : B * (1 + 3 * A) ^ 2 = (1 + 3 * A) * ((1 + 3 * A) * B) := by ring
  -- the bound of the pairs, in terms of `θ`
  have hpow : ∀ j : ℕ, (θ ^ 2) ^ (2 ^ j) = θ ^ (2 ^ (j + 1)) := fun j => by
    rw [← pow_mul, pow_succ, mul_comm]
  have hmono : ∀ j : ℕ, θ ^ (2 ^ (j + 1)) ≤ θ ^ (2 ^ j) := fun j =>
    pow_le_pow_of_le_one hθ0 hθ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
  have hpair' : ∀ j : ℕ, z (2 * j + 1) ≤ θ ^ (2 ^ (j + 1)) / (B * (1 + 3 * A) ^ 2) ∧
      z (2 * j + 2) ≤ θ ^ (2 ^ (j + 1)) / (B * (1 + 3 * A) ^ 2) := fun j => by
    rw [← hpow j]; exact hpairs j
  -- `θ ^ e / K ≤ θ ^ e / D`, and `(1 + 3 A) (θ ^ e / K) = θ ^ e / D`
  have hKD' : ∀ e : ℝ, 0 ≤ e → e / (B * (1 + 3 * A) ^ 2) ≤ e / ((1 + 3 * A) * B) := by
    intro e he
    rw [hKD]
    exact div_le_div_of_nonneg_left he hD0 (le_mul_of_one_le_left hD0.le h3A)
  have hmulK : ∀ e : ℝ, (1 + 3 * A) * (e / (B * (1 + 3 * A) ^ 2)) = e / ((1 + 3 * A) * B) := by
    intro e
    rw [hKD]
    field_simp
  -- `x (2 j + 2)` and `x (2 j + 3)`
  have hxe : ∀ j : ℕ, x (2 * j + 2) ≤ θ ^ (2 ^ (j + 1)) / ((1 + 3 * A) * B) := by
    intro j
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, hxz (2 * j + 1) (by omega)]
    have h1 := (hpair' j).1
    have h2 := (hpair' j).2
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, ← hmulK]
    nlinarith
  have hxo : ∀ j : ℕ, x (2 * j + 3) ≤ θ ^ (2 ^ (j + 1)) / ((1 + 3 * A) * B) := by
    intro j
    rw [show 2 * j + 3 = (2 * j + 2) + 1 by ring, hxz (2 * j + 2) (by omega)]
    have h1 := (hpair' (j + 1)).1
    have h2 := (hpair' j).2
    have hm := div_le_div_of_nonneg_right (hmono (j + 1)) (by positivity : (0 : ℝ) ≤
      B * (1 + 3 * A) ^ 2)
    rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring] at h1
    rw [← hmulK]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rcases K with _ | j
    · rw [hx1, pow_zero, pow_one, hθdef, mul_div_cancel_left₀ _ hD0.ne']
    · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
      exact hxo j
  · rcases K with _ | j
    · have h1 := (hpair' 0).1
      simp only [mul_zero, zero_add, pow_zero, pow_one] at h1 ⊢
      have hθθ : θ ^ 2 ≤ θ := by nlinarith
      calc z 1 ≤ θ ^ 2 / (B * (1 + 3 * A) ^ 2) := h1
        _ ≤ θ ^ 2 / ((1 + 3 * A) * B) := hKD' _ (by positivity)
        _ ≤ θ / ((1 + 3 * A) * B) := div_le_div_of_nonneg_right hθθ hD0.le
    · have h1 := (hpair' (j + 1)).1
      calc z (2 * (j + 1) + 1) ≤ θ ^ (2 ^ (j + 1 + 1)) / (B * (1 + 3 * A) ^ 2) := h1
        _ ≤ θ ^ (2 ^ (j + 1 + 1)) / ((1 + 3 * A) * B) := hKD' _ (by positivity)
        _ ≤ θ ^ (2 ^ (j + 1)) / ((1 + 3 * A) * B) :=
            div_le_div_of_nonneg_right (hmono (j + 1)) hD0.le
  · exact hxe K

/-- **The threshold of the two-type recursion is sharp.** Under the hypotheses of
`KnillConcat.rec_le`, if `3 A B (4 r + d r ^ 2) > 1` (the condition `θ ≤ 1` with `1 + 3 A`
replaced by `3 A`), the wrong rates of the even levels are unbounded: the recursion gives no
bound below `1` at high levels. Between the two conditions the rate `r` moves by the factor
`(1 + 3 A) / (3 A)`. -/
theorem rec_unbounded {A B d r : ℝ} {x z : ℕ → ℝ} (hA : 0 ≤ A) (hd : 0 ≤ d) (hB : 0 < B)
    (hr : 0 ≤ r) (hx1 : x 1 = 4 * r + d * r ^ 2) (hz1 : z 1 = 6 * r ^ 2 + d * r ^ 2)
    (hxs : ∀ m, 1 ≤ m → x (m + 1) = B * x m ^ 2 + 3 * A * z m)
    (hzs : ∀ m, 1 ≤ m → z (m + 1) = B * x m ^ 2)
    (h : 1 < 3 * A * B * (4 * r + d * r ^ 2)) (M : ℝ) : ∃ j : ℕ, M < z (2 * j + 2) := by
  have hnn : ∀ m, 1 ≤ m → 0 ≤ x m ∧ 0 ≤ z m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨by rw [hx1]; positivity, by rw [hz1]; positivity⟩
    | succ m hm ih =>
      rw [hxs m hm, hzs m hm]
      exact ⟨by have := ih.2; positivity, by positivity⟩
  have hzz : ∀ m, 1 ≤ m → z (m + 2) = B * (z (m + 1) + 3 * A * z m) ^ 2 := by
    intro m hm
    rw [hzs (m + 1) (by omega), hxs m hm, hzs m hm]
  set ρ := 3 * A * B * (4 * r + d * r ^ 2) with hρ
  have hA0 : 0 < A := by
    rcases hA.lt_or_eq with hA' | hA'
    · exact hA'
    · rw [hρ, ← hA'] at h; simp at h; linarith
  set C := 9 * A ^ 2 * B with hC
  have hC0 : 0 < C := by positivity
  have hgrow : ∀ j : ℕ, ρ ^ (2 ^ (j + 1)) ≤ C * z (2 * j + 2) := by
    intro j
    induction j with
    | zero =>
      have : z 2 = B * (4 * r + d * r ^ 2) ^ 2 := by rw [hzs 1 le_rfl, hx1]
      rw [show 2 * 0 + 2 = 2 by rfl, this, hρ, hC]
      apply le_of_eq; ring
    | succ j ih =>
      have e : z (2 * (j + 1) + 2) = B * (z (2 * j + 3) + 3 * A * z (2 * j + 2)) ^ 2 := by
        have := hzz (2 * j + 2) (by omega)
        rwa [show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by ring,
          show 2 * j + 2 + 1 = 2 * j + 3 by ring] at this
      have h3 := (hnn (2 * j + 3) (by omega)).2
      have h2 := (hnn (2 * j + 2) (by omega)).2
      have hlow : C * z (2 * j + 2) ^ 2 ≤ z (2 * (j + 1) + 2) := by
        rw [e, hC]
        have : 3 * A * z (2 * j + 2) ≤ z (2 * j + 3) + 3 * A * z (2 * j + 2) := by linarith
        have hsq := pow_le_pow_left₀ (by positivity) this 2
        nlinarith [mul_le_mul_of_nonneg_left hsq hB.le]
      have hpow : ρ ^ (2 ^ (j + 1 + 1)) = (ρ ^ (2 ^ (j + 1))) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have hρ0 : 0 ≤ ρ ^ (2 ^ (j + 1)) := by positivity
      calc ρ ^ (2 ^ (j + 1 + 1)) = (ρ ^ (2 ^ (j + 1))) ^ 2 := hpow
        _ ≤ (C * z (2 * j + 2)) ^ 2 := pow_le_pow_left₀ hρ0 ih 2
        _ = C * (C * z (2 * j + 2) ^ 2) := by ring
        _ ≤ C * z (2 * (j + 1) + 2) := mul_le_mul_of_nonneg_left hlow hC0.le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * M) h
  refine ⟨n, ?_⟩
  have h1 : ρ ^ n ≤ ρ ^ (2 ^ (n + 1)) :=
    pow_le_pow_right₀ h.le (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))
  have := (hn.trans_le h1).trans_le (hgrow n)
  exact lt_of_mul_lt_mul_left this hC0.le

end TwoLevel

/-! ### The library's recursion `kb` -/

section Library

theorem kb_one (c d r : ℝ) : kb c d r 1 = (4 * r + d * r ^ 2, 6 * r ^ 2 + d * r ^ 2) := by
  rw [kb_succ]
  simp [kX, kZ, topE]

/-- **Above level `1` the recursion `kb` is the two-type recursion** with `A = 1 + c` and
`B = (1 + c) ^ 2 (3 + d)`. -/
theorem kb_succ_of_pos (c d r : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    kb c d r (m + 1) = ((1 + c) ^ 2 * (3 + d) * (kb c d r m).1 ^ 2 + 3 * (1 + c) * (kb c d r m).2,
      (1 + c) ^ 2 * (3 + d) * (kb c d r m).1 ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [kb_succ]
  simp only [kX, kZ, Nat.add_one_ne_zero, ↓reduceIte, topE]
  ext <;> ring

/-- **The sharp threshold of the library's recursion at odd levels.** With `A = 1 + c`,
`B = (1 + c) ^ 2 (3 + d)` and `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`, the rates of a
level-`(2 K + 1)` gadget are at most `θ ^ (2 ^ K) / ((1 + 3 A) B)`. This replaces the condition
`κ (4 + d) r ≤ 1` of `KnillConcat.kb_odd_le`, `κ = kκ c d ≈ A ^ 6 d ^ 3`, by one with the
factor `(1 + 3 A) B ≈ 3 A ^ 3 d`. -/
theorem kb_odd_le_sharp {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hθ : (1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d)) * (4 * r + d * r ^ 2) ≤ 1) (K : ℕ) :
    (kb c d r (2 * K + 1)).1 ≤ ((1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d)) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d))) ∧
      (kb c d r (2 * K + 1)).2 ≤ ((1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d)) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d))) := by
  have hB : 3 + d ≤ (1 + c) ^ 2 * (3 + d) := le_mul_of_one_le_left (by linarith) (by nlinarith)
  have h := rec_le (x := fun m => (kb c d r m).1) (z := fun m => (kb c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd hB hr (by simp [kb_one]) (by simp [kb_one])
    (fun m hm => by simp [kb_succ_of_pos c d r hm])
    (fun m hm => by simp [kb_succ_of_pos c d r hm]) hθ K
  exact ⟨h.1, h.2.1⟩

/-- **The sharp threshold of the library's recursion at even levels.** -/
theorem kb_even_le_sharp {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hθ : (1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d)) * (4 * r + d * r ^ 2) ≤ 1) (K : ℕ) :
    (kb c d r (2 * K + 2)).1 ≤ ((1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d)) *
        (4 * r + d * r ^ 2)) ^ (2 ^ (K + 1)) / ((1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d))) := by
  have hB : 3 + d ≤ (1 + c) ^ 2 * (3 + d) := le_mul_of_one_le_left (by linarith) (by nlinarith)
  exact (rec_le (x := fun m => (kb c d r m).1) (z := fun m => (kb c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd hB hr (by simp [kb_one]) (by simp [kb_one])
    (fun m hm => by simp [kb_succ_of_pos c d r hm])
    (fun m hm => by simp [kb_succ_of_pos c d r hm]) hθ K).2.2

/-- **The solution `KnillConcat.kb_odd_le_sharp` is sharp for the recursion `kb`**: if
`3 A B (4 r + d r ^ 2) > 1` (`A = 1 + c`, `B = (1 + c) ^ 2 (3 + d)`), the wrong rates
`(kb c d r (2 j + 2)).2` are unbounded. -/
theorem kb_unbounded {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h : 1 < 3 * (1 + c) * ((1 + c) ^ 2 * (3 + d)) * (4 * r + d * r ^ 2)) (M : ℝ) :
    ∃ j : ℕ, M < (kb c d r (2 * j + 2)).2 :=
  rec_unbounded (x := fun m => (kb c d r m).1) (z := fun m => (kb c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd (by positivity) hr (by simp [kb_one]) (by simp [kb_one])
    (fun m hm => by simp [kb_succ_of_pos c d r hm])
    (fun m hm => by simp [kb_succ_of_pos c d r hm]) h M

end Library

/-! ### The recursion with singleton Bell halves -/

section Singleton

/-- **The rates of the recursive scheme with singleton Bell halves**: as `KnillConcat.kb`, but a
whole Bell pair of level `m + 1` is damaged at the rate `d X_m ^ 2` with `X_m = (kbS m).1` the
failure rate of **one** level-`m` gadget (two failed gadgets, one in each singleton half), not
`d ((1 + c) X_m) ^ 2`. -/
def kbS (c d r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r, r)
  | m + 1 =>
    ((topE m (if m = 0 then r else (1 + c) * (kbS c d r m).1)
        (if m = 0 then r else (1 + c) * (kbS c d r m).2)).1 + d * (kbS c d r m).1 ^ 2,
      (topE m (if m = 0 then r else (1 + c) * (kbS c d r m).1)
        (if m = 0 then r else (1 + c) * (kbS c d r m).2)).2 + d * (kbS c d r m).1 ^ 2)

/-- The not-correct rate of a level-`m` sub-block (its own record and `c` gadgets). -/
def kXS (c d r : ℝ) (m : ℕ) : ℝ := if m = 0 then r else (1 + c) * (kbS c d r m).1

/-- The wrong rate of a level-`m` sub-block. -/
def kZS (c d r : ℝ) (m : ℕ) : ℝ := if m = 0 then r else (1 + c) * (kbS c d r m).2

theorem kbS_succ (c d r : ℝ) (m : ℕ) :
    kbS c d r (m + 1) = ((topE m (kXS c d r m) (kZS c d r m)).1 + d * (kbS c d r m).1 ^ 2,
      (topE m (kXS c d r m) (kZS c d r m)).2 + d * (kbS c d r m).1 ^ 2) := rfl

theorem kbS_nonneg {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    ∀ m, 0 ≤ (kbS c d r m).1 ∧ 0 ≤ (kbS c d r m).2
  | 0 => ⟨hr, hr⟩
  | m + 1 => by
    have h := kbS_nonneg hc hd hr m
    have hX : 0 ≤ kXS c d r m := by unfold kXS; split_ifs <;> nlinarith [h.1]
    have hZ : 0 ≤ kZS c d r m := by unfold kZS; split_ifs <;> nlinarith [h.2]
    have ht := topE_nonneg m hX hZ
    rw [kbS_succ]
    exact ⟨add_nonneg ht.1 (mul_nonneg hd (sq_nonneg _)),
      add_nonneg ht.2 (mul_nonneg hd (sq_nonneg _))⟩

theorem kbS_one (c d r : ℝ) : kbS c d r 1 = (4 * r + d * r ^ 2, 6 * r ^ 2 + d * r ^ 2) := by
  rw [kbS_succ]
  simp [kXS, kZS, topE, kbS]

/-- **Above level `1` the recursion `kbS` is the two-type recursion** with `A = 1 + c` and
`B = 3 (1 + c) ^ 2 + d`. -/
theorem kbS_succ_of_pos (c d r : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    kbS c d r (m + 1) = ((3 * (1 + c) ^ 2 + d) * (kbS c d r m).1 ^ 2 +
        3 * (1 + c) * (kbS c d r m).2, (3 * (1 + c) ^ 2 + d) * (kbS c d r m).1 ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [kbS_succ]
  simp only [kXS, kZS, Nat.add_one_ne_zero, ↓reduceIte, topE]
  ext <;> ring

/-- **The threshold of the recursion with singleton Bell halves at odd levels**: with
`A = 1 + c`, `B = 3 A ^ 2 + d` and `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`, the rates of a
level-`(2 K + 1)` gadget are at most `θ ^ (2 ^ K) / ((1 + 3 A) B)`. -/
theorem kbS_odd_le {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hθ : (1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) * (4 * r + d * r ^ 2) ≤ 1) (K : ℕ) :
    (kbS c d r (2 * K + 1)).1 ≤ ((1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d)) ∧
      (kbS c d r (2 * K + 1)).2 ≤ ((1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d)) := by
  have hB : 3 + d ≤ 3 * (1 + c) ^ 2 + d := by nlinarith
  have h := rec_le (x := fun m => (kbS c d r m).1) (z := fun m => (kbS c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd hB hr (by simp [kbS_one]) (by simp [kbS_one])
    (fun m hm => by simp [kbS_succ_of_pos c d r hm])
    (fun m hm => by simp [kbS_succ_of_pos c d r hm]) hθ K
  exact ⟨h.1, h.2.1⟩

/-- **The threshold of the recursion with singleton Bell halves at even levels.** -/
theorem kbS_even_le {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hθ : (1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) * (4 * r + d * r ^ 2) ≤ 1) (K : ℕ) :
    (kbS c d r (2 * K + 2)).1 ≤ ((1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) *
        (4 * r + d * r ^ 2)) ^ (2 ^ (K + 1)) / ((1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d)) := by
  have hB : 3 + d ≤ 3 * (1 + c) ^ 2 + d := by nlinarith
  exact (rec_le (x := fun m => (kbS c d r m).1) (z := fun m => (kbS c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd hB hr (by simp [kbS_one]) (by simp [kbS_one])
    (fun m hm => by simp [kbS_succ_of_pos c d r hm])
    (fun m hm => by simp [kbS_succ_of_pos c d r hm]) hθ K).2.2

/-- **The solution `KnillConcat.kbS_odd_le` is sharp for the recursion `kbS`**: if
`3 A B (4 r + d r ^ 2) > 1` (`A = 1 + c`, `B = 3 (1 + c) ^ 2 + d`), the wrong rates
`(kbS c d r (2 j + 2)).2` are unbounded. -/
theorem kbS_unbounded {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h : 1 < 3 * (1 + c) * (3 * (1 + c) ^ 2 + d) * (4 * r + d * r ^ 2)) (M : ℝ) :
    ∃ j : ℕ, M < (kbS c d r (2 * j + 2)).2 :=
  rec_unbounded (x := fun m => (kbS c d r m).1) (z := fun m => (kbS c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd (by positivity) hr (by simp [kbS_one])
    (by simp [kbS_one]) (fun m hm => by simp [kbS_succ_of_pos c d r hm])
    (fun m hm => by simp [kbS_succ_of_pos c d r hm]) h M

/-- **A ceiling of the mark recursion.** For any counts with at least `c ≥ 5` local gadgets per
node (a level-`(m + 1)` factory teleports each sub-block of an output block at least `e + 3 ≥ 5`
times), any `d ≥ 0` and a qubit rate `r = ρ q` with `ρ ≥ 1`, the bound `kbS c d r` is unbounded
for every `q > 1 / 7776`: no argument through this recursion (or through `kb ≥ kbS`) certifies a
threshold above `1.29 · 10 ^ (-4)`. -/
theorem kbS_ceiling {c d ρ q : ℝ} (hc : 5 ≤ c) (hd : 0 ≤ d) (hρ : 1 ≤ ρ) (hq : 1 / 7776 < q)
    (M : ℝ) : ∃ j : ℕ, M < (kbS c d (ρ * q) (2 * j + 2)).2 := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hr : q ≤ ρ * q := le_mul_of_one_le_left hq0.le hρ
  refine kbS_unbounded (by linarith) hd (by positivity) ?_ M
  have hA : 6 ≤ 1 + c := by linarith
  have hB : 108 ≤ 3 * (1 + c) ^ 2 + d := by nlinarith
  have h1 : 18 ≤ 3 * (1 + c) := by linarith
  have h2 : 4 * q ≤ 4 * (ρ * q) + d * (ρ * q) ^ 2 := by nlinarith [sq_nonneg (ρ * q)]
  have h3 : 18 * 108 ≤ 3 * (1 + c) * (3 * (1 + c) ^ 2 + d) := by nlinarith
  calc (1 : ℝ) < 18 * 108 * (4 * q) := by nlinarith
    _ ≤ 3 * (1 + c) * (3 * (1 + c) ^ 2 + d) * (4 * (ρ * q) + d * (ρ * q) ^ 2) :=
        mul_le_mul h3 h2 (by positivity) (by nlinarith)

/-- **The flagged decoding meets the recursion with singleton halves** (the analogue of
`KnillConcat.ebF_le_kb`): qubits at rate `r`, nodes of level `1 ≤ m < n` flagged or damaged at the
rate `c kbS m + d X_{m - 1} ^ 2`, `X_{m - 1} = (kbS (m - 1)).1`, the root at `d X_{n - 1} ^ 2`. -/
theorem ebF_le_kbS {c d r : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {ν : ℕ → Bool → ℝ} (hν0 : ∀ m b, 0 ≤ ν m b) (hν₀ : ∀ b, ν 0 b ≤ r)
    (hνF : ∀ m, 1 ≤ m → m < n →
      ν m false ≤ c * (kbS c d r m).1 + d * (kbS c d r (m - 1)).1 ^ 2)
    (hνT : ∀ m, 1 ≤ m → m < n →
      ν m true ≤ c * (kbS c d r m).2 + d * (kbS c d r (m - 1)).1 ^ 2)
    (hνn : ∀ b, ν n b ≤ d * (kbS c d r (n - 1)).1 ^ 2) :
    (ebF ν n).1 ≤ (kbS c d r n).1 ∧ (ebF ν n).2 ≤ (kbS c d r n).2 := by
  have hlow : ∀ m, m < n → (ebF ν m).1 ≤ kXS c d r m ∧ (ebF ν m).2 ≤ kZS c d r m := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by simpa [ebF, kXS] using hν₀ false, by simpa [ebF, kZS] using hν₀ true⟩
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      have hmono := topE_mono m (ebF_nonneg hν0 m).1 (ebF_nonneg hν0 m).2 h.1 h.2
      have hF := hνF (m + 1) (by omega) hm
      have hT := hνT (m + 1) (by omega) hm
      simp only [Nat.add_sub_cancel] at hF hT
      simp only [kXS, kZS, Nat.add_one_ne_zero, ↓reduceIte]
      rw [kbS_succ] at hF hT ⊢
      simp only [ebF]
      constructor <;> nlinarith [hmono.1, hmono.2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hlow m (by omega)
  have hmono := topE_mono m (ebF_nonneg hν0 m).1 (ebF_nonneg hν0 m).2 h.1 h.2
  have h1 := hνn false
  have h2 := hνn true
  simp only [Nat.add_sub_cancel] at h1 h2
  rw [kbS_succ]
  simp only [ebF]
  constructor <;> linarith [hmono.1, hmono.2]

end Singleton

/-! ### Recursive layouts with singleton Bell halves -/

namespace RecLayout

variable {Loc : Type*} [DecidableEq Loc] {Gd : ℕ → Type*} {Λ : RecLayout Loc Gd}

section WeightS

variable {p : Loc → ℝ} {c d : ℕ} {r : ℝ}

/-- **The counts of a layout with singleton Bell halves**: as `KnillConcat.RecLayout.Counts`,
but every half of a Bell pair holds at most one gadget, and the local gadgets and Bell pairs are
counted only at the nodes above the qubits (the explanations of the marks of a qubit are its
physical locations, `KnillConcat.RecLayout.markFam`). -/
structure CountsS (Λ : RecLayout Loc Gd) (p : Loc → ℝ) (c d : ℕ) (r : ℝ) : Prop where
  rate_nonneg : ∀ l, 0 ≤ p l
  r_nonneg : 0 ≤ r
  loc_le : ∀ m (g : Gd m) β, nlev m β ≠ 0 → #(Λ.loc g β) ≤ c
  bell_le : ∀ m (g : Gd m) β, nlev m β ≠ 0 → #(Λ.bell g β) ≤ d
  half_le : ∀ m (g : Gd m) β, ∀ SS ∈ Λ.bell g β, #SS.1 ≤ 1 ∧ #SS.2 ≤ 1
  phys_le : ∀ m (g : Gd m) β, nlev m β = 0 → ∑ l ∈ Λ.phys g β, p l ≤ r

/-- The rates of the marks of a level-`m` block with singleton halves: `r` at a qubit;
`c kbS + d X ^ 2` below the root; `d X ^ 2` at the root (`X = (kbS (k - 1)).1`). -/
noncomputable def νLS (c d : ℕ) (r : ℝ) (m k : ℕ) (b : Bool) : ℝ :=
  if k = 0 then r else
    (if k < m then (c : ℝ) * famPick b (kbS c d r k) else 0) + d * (kbS c d r (k - 1)).1 ^ 2

theorem famPick_kbS_nonneg (hr : 0 ≤ r) (b : Bool) (k : ℕ) :
    0 ≤ famPick b (kbS c d r k) := by
  have := kbS_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hr k
  cases b
  · exact this.1
  · exact this.2

theorem νLS_nonneg (hr : 0 ≤ r) (m k : ℕ) (b : Bool) : 0 ≤ νLS c d r m k b := by
  unfold νLS
  split_ifs
  · exact hr
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg c) (famPick_kbS_nonneg hr b k))
      (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
  · rw [zero_add]
    exact mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)

theorem ebF_νLS_le (hr : 0 ≤ r) (m : ℕ) :
    (ebF (νLS c d r m) m).1 ≤ (kbS c d r m).1 ∧ (ebF (νLS c d r m) m).2 ≤ (kbS c d r m).2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ebF, νLS, kbS]
  refine ebF_le_kbS hm (νLS_nonneg hr m)
    (fun b => by simp [νLS]) (fun k hk hkm => ?_) (fun k hk hkm => ?_) fun b => ?_
  · simp [νLS, show k ≠ 0 by omega, hkm, famPick]
  · simp [νLS, show k ≠ 0 by omega, hkm, famPick]
  · simp [νLS, show m ≠ 0 by omega]

/-- A half of at most one gadget weighs at most the failure rate of a gadget. -/
theorem wt_half_leS (hC : Λ.CountsS p c d r) {k : ℕ} (S : Finset (Gd k)) (hS : #S ≤ 1)
    (hk : ∀ h ∈ S, wt p (Λ.fam k h).1 ≤ (kbS c d r k).1) :
    wt p (S.biUnion fun h => (Λ.fam k h).1) ≤ (kbS c d r k).1 := by
  refine (wt_biUnion_le_card hC.rate_nonneg S _ hk).trans ?_
  have hkb := (kbS_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg k).1
  have hS' : (#S : ℝ) ≤ 1 := by exact_mod_cast hS
  calc (#S : ℝ) * (kbS c d r k).1 ≤ 1 * (kbS c d r k).1 := mul_le_mul_of_nonneg_right hS' hkb
    _ = (kbS c d r k).1 := one_mul _

/-- **The weight of the explanations of a mark** with singleton halves. -/
theorem wt_markFam_leS (hC : Λ.CountsS p c d r) {m : ℕ}
    (ih : ∀ k < m, ∀ h : Gd k, wt p (Λ.fam k h).1 ≤ (kbS c d r k).1 ∧
      wt p (Λ.fam k h).2 ≤ (kbS c d r k).2)
    (g : Gd m) (μ : Mark m) :
    wt p (Λ.markFam (fun k _ h => Λ.fam k h) g μ) ≤ νLS c d r m (nlev m μ.1) μ.2 := by
  have hp := hC.rate_nonneg
  unfold markFam νLS
  by_cases h0 : nlev m μ.1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    exact (wt_image_singleton hp _).trans (hC.phys_le m g μ.1 h0)
  simp only [h0, ↓reduceDIte, ↓reduceIte]
  refine (wt_union_le hp _ _).trans (add_le_add ?_ ?_)
  · by_cases hr : nlev m μ.1 < m
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      refine wt_biUnion_le_card hp _ _ (b := famPick μ.2 (kbS c d r (nlev m μ.1)))
        (fun h _ => ?_) |>.trans ?_
      · have := ih _ hr h
        cases μ.2
        · exact this.1
        · exact this.2
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC.loc_le m g μ.1 h0)
          (famPick_kbS_nonneg hC.r_nonneg _ _)
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      simp [wt]
  · have hk := bell_lt h0
    have hX := (kbS_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg
      (nlev m μ.1 - 1)).1
    refine (wt_biUnion_le_card hp _ _ (b := (kbS c d r (nlev m μ.1 - 1)).1 ^ 2)
      (fun SS hSS => ?_)).trans ?_
    · refine (wt_pairFam_le hp _ _).trans ?_
      have hs := hC.half_le m g μ.1 SS hSS
      have h1 := wt_half_leS hC SS.1 hs.1 fun h _ => (ih _ hk h).1
      have h2 := wt_half_leS hC SS.2 hs.2 fun h _ => (ih _ hk h).1
      rw [sq]
      exact mul_le_mul h1 h2 (wt_nonneg hp _) hX
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC.bell_le m g μ.1 h0) (sq_nonneg _)

/-- **The recursion with singleton halves is closed**: the failure families of every level-`m`
gadget weigh at most `kbS c d r m`. -/
theorem wt_fam_leS (hC : Λ.CountsS p c d r) : ∀ (m : ℕ) (g : Gd m),
    wt p (Λ.fam m g).1 ≤ (kbS c d r m).1 ∧ wt p (Λ.fam m g).2 ≤ (kbS c d r m).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g
    have hp := hC.rate_nonneg
    have hmk := wt_markFam_leS hC ih g
    have hsum := sum_witF_le (ν := νLS c d r m) m
      (fun μ => wt p (Λ.markFam (fun k _ h => Λ.fam k h) g μ)) (fun μ => wt_nonneg hp _) hmk
    have heb := ebF_νLS_le (c := c) (d := d) hC.r_nonneg m
    rw [fam_eq]
    exact ⟨(wt_glueFam_le hp _ _).trans (hsum.1.trans heb.1),
      (wt_glueFam_le hp _ _).trans (hsum.2.trans heb.2)⟩

end WeightS

section ThresholdS

variable [Fintype Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ} {c d : ℕ} {r : ℝ}

open scoped Classical in
/-- **The decoding of a level-`n` gadget fails rarely** (dynamic layout, singleton halves):
with probability at most `(kbS c d r n).1`, and it is wrong with probability at most
`(kbS c d r n).2`. -/
theorem prob_fail_leDS (hw : IsLocalStochastic w p) (hC : Λ.CountsS p c d r) (hS : Λ.SoundD)
    {n : ℕ} (g : Gd n) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kbS c d r n).1 ∧
      ∑ Ψ with Λ.Wrong g Ψ, w Ψ ≤ (kbS c d r n).2 :=
  ⟨(hw.sum_le_sum_of_exists_subset _ _ fun Ψ h => (fail_soundD hS n g Ψ).1 h).trans
      (wt_fam_leS hC n g).1,
    (hw.sum_le_sum_of_exists_subset _ _ fun Ψ h => (fail_soundD hS n g Ψ).2 h).trans
      (wt_fam_leS hC n g).2⟩

open scoped Classical in
/-- **The threshold of a recursive layout as a function of its counts** (singleton halves): with
`A = 1 + c`, `B = 3 A ^ 2 + d` and `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`, the decoding of a
level-`(2 K + 1)` gadget fails with probability at most `θ ^ (2 ^ K) / ((1 + 3 A) B)`. -/
theorem prob_fail_odd_leDS (hw : IsLocalStochastic w p) (hC : Λ.CountsS p c d r)
    (hS : Λ.SoundD)
    (hθ : (1 + 3 * (1 + (c : ℝ))) * (3 * (1 + (c : ℝ)) ^ 2 + d) * (4 * r + d * r ^ 2) ≤ 1)
    (K : ℕ) (g : Gd (2 * K + 1)) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ ((1 + 3 * (1 + (c : ℝ))) * (3 * (1 + (c : ℝ)) ^ 2 + d) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * (1 + (c : ℝ))) * (3 * (1 + (c : ℝ)) ^ 2 + d)) :=
  (prob_fail_leDS hw hC hS g).1.trans
    (kbS_odd_le (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg hθ K).1

open scoped Classical in
/-- **The sharp threshold of a recursive layout with the library's counts** (no singleton
halves): with `A = 1 + c`, `B = A ^ 2 (3 + d)` and `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`, the
decoding of a level-`(2 K + 1)` gadget fails with probability at most
`θ ^ (2 ^ K) / ((1 + 3 A) B)` (compare `KnillConcat.RecLayout.prob_fail_odd_leD`). -/
theorem prob_fail_odd_leD_sharp (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r)
    (hS : Λ.SoundD)
    (hθ : (1 + 3 * (1 + (c : ℝ))) * ((1 + (c : ℝ)) ^ 2 * (3 + d)) * (4 * r + d * r ^ 2) ≤ 1)
    (K : ℕ) (g : Gd (2 * K + 1)) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ ((1 + 3 * (1 + (c : ℝ))) * ((1 + (c : ℝ)) ^ 2 * (3 + d)) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) /
        ((1 + 3 * (1 + (c : ℝ))) * ((1 + (c : ℝ)) ^ 2 * (3 + d))) :=
  (prob_fail_leD hw hC hS g).1.trans
    (kb_odd_le_sharp (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg hθ K).1

end ThresholdS

end RecLayout

/-! ### The explicit conditions for the counts of the scheme -/

section Explicit

/-- **The sharp condition for the library's counts** (`c = 912`, `d = 138624`,
`r = 2816 q`, the counts of the scheme for three-step encoders): `θ ≤ 1` for every
`q ≤ 2.5 · 10 ^ (-19)`. The condition `κ (4 + d) r ≤ 1` of the library needs
`q ≤ 1.66 · 10 ^ (-42)`. -/
theorem kθ_le_of_lib {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / (4 * 10 ^ 18)) :
    (1 + 3 * (1 + (912 : ℝ))) * ((1 + (912 : ℝ)) ^ 2 * (3 + 138624)) *
      (4 * (2816 * q) + 138624 * (2816 * q) ^ 2) ≤ 1 := by
  have h1 : 2816 * q ≤ 2816 / (4 * 10 ^ 18) := by
    have := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2816)
    calc 2816 * q ≤ 2816 * (1 / (4 * 10 ^ 18)) := this
      _ = 2816 / (4 * 10 ^ 18) := by ring
  have h0 : 0 ≤ 2816 * q := by positivity
  have h2 : (2816 * q) ^ 2 ≤ (2816 / (4 * 10 ^ 18)) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : 4 * (2816 * q) + 138624 * (2816 * q) ^ 2 ≤
      4 * (2816 / (4 * 10 ^ 18)) + 138624 * (2816 / (4 * 10 ^ 18)) ^ 2 := by nlinarith
  calc _ ≤ (1 + 3 * (1 + (912 : ℝ))) * ((1 + (912 : ℝ)) ^ 2 * (3 + 138624)) *
        (4 * (2816 / (4 * 10 ^ 18)) + 138624 * (2816 / (4 * 10 ^ 18)) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 1 := by norm_num

/-- **The condition with singleton halves for the counts of the scheme** (`c = 912`,
`d = 138624`, `r = 2816 q`): `θ ≤ 1` for every `q ≤ 10 ^ (-14)`. -/
theorem kθS_le_of_lib {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 10 ^ 14) :
    (1 + 3 * (1 + (912 : ℝ))) * (3 * (1 + (912 : ℝ)) ^ 2 + 138624) *
      (4 * (2816 * q) + 138624 * (2816 * q) ^ 2) ≤ 1 := by
  have h1 : 2816 * q ≤ 2816 / 10 ^ 14 := by
    have := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2816)
    calc 2816 * q ≤ 2816 * (1 / 10 ^ 14) := this
      _ = 2816 / 10 ^ 14 := by ring
  have h0 : 0 ≤ 2816 * q := by positivity
  have h2 : (2816 * q) ^ 2 ≤ (2816 / 10 ^ 14) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : 4 * (2816 * q) + 138624 * (2816 * q) ^ 2 ≤
      4 * (2816 / 10 ^ 14) + 138624 * (2816 / 10 ^ 14) ^ 2 := by nlinarith
  calc _ ≤ (1 + 3 * (1 + (912 : ℝ))) * (3 * (1 + (912 : ℝ)) ^ 2 + 138624) *
        (4 * (2816 / 10 ^ 14) + 138624 * (2816 / 10 ^ 14) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ 1 := by norm_num

end Explicit

end KnillConcat
