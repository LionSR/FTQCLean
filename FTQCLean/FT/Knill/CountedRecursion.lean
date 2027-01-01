/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.SquaringSequence
import FTQCLean.FT.Knill.RecursiveLayout
import FTQCLean.FT.Knill.CountedRecursionDefs

/-!
# Knill's `C4/C6` scheme: the threshold of the recursion as a function of the counts

Knill (*Quantum computing with realistically noisy devices*, quant-ph/0410199, Discussion) asks
whether the high thresholds of his `C4/C6` scheme can be mathematically proven. The library
proves a threshold for the scheme under adversarial local stochastic noise
(`KnillConcat.Top.knill_scheme_threshold_e2`, `q ≤ 10 ^ (-42)`), through the rate recursion
`KnillConcat.kb c d r` of `FTQCLean.FT.Knill.FlaggedDecoding` and the bound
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

* `KnillConcat.pair_step`, `KnillConcat.pairs_le` (**the two-level invariant**; the doubly
  exponential decay is `le_pow_two_pow_div_of_sq` of
  `FTQCLean.ForMathlib.Probability.SquaringSequence`).
* `KnillConcat.rec_le` (**the threshold of the two-type recursion**): for any sequences with
  `x₁ = 4 r + d r ^ 2`, `z₁ = 6 r ^ 2 + d r ^ 2` and `x' = B x ^ 2 + 3 A z`, `z' = B x ^ 2` above
  level `1` (`3 + d ≤ B`), with `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`:
  `x_{2K+1}, z_{2K+1} ≤ θ ^ (2 ^ K) / ((1 + 3 A) B)` and
  `x_{2K+2} ≤ θ ^ (2 ^ (K + 1)) / ((1 + 3 A) B)`.
* `KnillConcat.rec_unbounded` (**the threshold is sharp**): if `3 A B (4 r + d r ^ 2) > 1`, the
  wrong rates of the even levels are unbounded.
* `KnillConcat.kb_odd_le_sharp`, `KnillConcat.kb_unbounded`:
  this applies to the library's `kb` with `B = (1 + c) ^ 2 (3 + d)`; the condition `θ ≤ 1`
  replaces `κ (4 + d) r ≤ 1`.
* `KnillConcat.kbS` (defined in `FTQCLean.FT.Knill.CountedRecursionDefs`): the recursion with
  singleton Bell halves; `KnillConcat.kbS_odd_le`, `KnillConcat.kbS_unbounded`: its threshold,
  `B = 3 (1 + c) ^ 2 + d`.
* `KnillConcat.kbS_ceiling` (**a ceiling of the argument**): with at least `c ≥ 5` local gadgets
  per node and `r ≥ q`, the bound is unbounded for every `q > 1 / 7776`: no layout of this form
  certifies a threshold above `1.29 · 10 ^ (-4)`.
* `KnillConcat.RecLayout.CountsS` (the counts with singleton halves),
  `KnillConcat.RecLayout.wt_fam_leS` (**the failure families weigh at most `kbS`**),
  `KnillConcat.RecLayout.prob_fail_leS`, `KnillConcat.RecLayout.prob_fail_odd_leS`
  (**the threshold of a recursive layout as a function of its counts** `c`, `d`, `r`).

The application to the whole scheme (the nested factories and the computation fed by them), with
the explicit conditions for the counts of the scheme, is in `FTQCLean.FT.Knill.CountedThreshold`.

## Restrictions

* The recursion is a statement about counts `c`, `d`, `r`; the counts of the layout of the scheme
  are proved in `FTQCLean.FT.Knill.CountedThreshold` and `FTQCLean.FT.Knill.TopComputation`. Exact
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
    (h1 : z 1 ≤ t) (h2 : z 2 ≤ t) (hK : B * (1 + 3 * A) ^ 2 * t ≤ 1) (j : ℕ) :
    z (2 * j + 1) ≤ (B * (1 + 3 * A) ^ 2 * t) ^ (2 ^ j) / (B * (1 + 3 * A) ^ 2) ∧
      z (2 * j + 2) ≤ (B * (1 + 3 * A) ^ 2 * t) ^ (2 ^ j) / (B * (1 + 3 * A) ^ 2) := by
  have h := le_pow_two_pow_div_of_sq (a := fun j => max (z (2 * j + 1)) (z (2 * j + 2)))
    (by positivity) ht hK (max_le h1 h2) (fun j T hT hKT hj => ?_) j
  · exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨hs₀, hs₁⟩ := max_le_iff.1 hj
  have e3 : z (2 * (j + 1) + 1) = B * (z (2 * j + 2) + 3 * A * z (2 * j + 1)) ^ 2 := by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, hz _ (by omega)]
  have e4 : z (2 * (j + 1) + 2) = B * (z (2 * (j + 1) + 1) + 3 * A * z (2 * j + 2)) ^ 2 := by
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring, hz _ (by omega)]
    ring_nf
  have hp := pair_step hA hB.le hT hKT (hz0 _ (by omega)) (hz0 _ (by omega)) hs₀ hs₁
  rw [e4, e3]
  exact max_le hp.1 hp.2

/-- The wrong rates of the two-type recursion are nonnegative above level `0`, and they follow
a recursion of their own: `z (m + 2) = B (z (m + 1) + 3 A z m) ^ 2`. -/
theorem rec_wrong {A B d r : ℝ} {x z : ℕ → ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hz1 : z 1 = 6 * r ^ 2 + d * r ^ 2)
    (hxs : ∀ m, 1 ≤ m → x (m + 1) = B * x m ^ 2 + 3 * A * z m)
    (hzs : ∀ m, 1 ≤ m → z (m + 1) = B * x m ^ 2) :
    (∀ m, 1 ≤ m → 0 ≤ z m) ∧ ∀ m, 1 ≤ m → z (m + 2) = B * (z (m + 1) + 3 * A * z m) ^ 2 := by
  refine ⟨fun m hm => ?_, fun m hm => by rw [hzs (m + 1) (by omega), hxs m hm, hzs m hm]⟩
  obtain rfl | ⟨m', hm', rfl⟩ : m = 1 ∨ ∃ m', 1 ≤ m' ∧ m = m' + 1 := by
    rcases m with _ | _ | m
    · omega
    · exact .inl rfl
    · exact .inr ⟨m + 1, by omega, rfl⟩
  · rw [hz1]; positivity
  · rw [hzs m' hm']; positivity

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
  obtain ⟨hz0, hzz⟩ := rec_wrong hd hB0.le hz1 hxs hzs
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
  have hpairs := pairs_le hA hB0 hz0 hzz ht0 hz1t hz2.le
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
    (hx1 : x 1 = 4 * r + d * r ^ 2) (hz1 : z 1 = 6 * r ^ 2 + d * r ^ 2)
    (hxs : ∀ m, 1 ≤ m → x (m + 1) = B * x m ^ 2 + 3 * A * z m)
    (hzs : ∀ m, 1 ≤ m → z (m + 1) = B * x m ^ 2)
    (h : 1 < 3 * A * B * (4 * r + d * r ^ 2)) (M : ℝ) : ∃ j : ℕ, M < z (2 * j + 2) := by
  obtain ⟨hz0, hzz⟩ := rec_wrong hd hB.le hz1 hxs hzs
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
      have h3 := hz0 (2 * j + 3) (by omega)
      have h2 := hz0 (2 * j + 2) (by omega)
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

/-- **The solution `KnillConcat.kb_odd_le_sharp` is sharp for the recursion `kb`**: if
`3 A B (4 r + d r ^ 2) > 1` (`A = 1 + c`, `B = (1 + c) ^ 2 (3 + d)`), the wrong rates
`(kb c d r (2 j + 2)).2` are unbounded. -/
theorem kb_unbounded {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 1 < 3 * (1 + c) * ((1 + c) ^ 2 * (3 + d)) * (4 * r + d * r ^ 2)) (M : ℝ) :
    ∃ j : ℕ, M < (kb c d r (2 * j + 2)).2 :=
  rec_unbounded (x := fun m => (kb c d r m).1) (z := fun m => (kb c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd (by positivity) (by simp [kb_one]) (by simp [kb_one])
    (fun m hm => by simp [kb_succ_of_pos c d r hm])
    (fun m hm => by simp [kb_succ_of_pos c d r hm]) h M

end Library

/-! ### The recursion with singleton Bell halves -/

section Singleton

/-- **The recursion with singleton Bell halves is the recursion with halves of one gadget**
(`KnillConcat.kbG`). -/
theorem kbG_one (c d r : ℝ) : kbG c d r (fun _ => 1) = kbS c d r := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [kbG_succ, ih, one_mul]; rfl

theorem kbS_succ (c d r : ℝ) (m : ℕ) :
    kbS c d r (m + 1) =
      ((topE m (kSub c r m (kbS c d r m).1) (kSub c r m (kbS c d r m).2)).1 +
          d * (kbS c d r m).1 ^ 2,
        (topE m (kSub c r m (kbS c d r m).1) (kSub c r m (kbS c d r m).2)).2 +
          d * (kbS c d r m).1 ^ 2) := rfl

theorem kbS_nonneg {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    ∀ m, 0 ≤ (kbS c d r m).1 ∧ 0 ≤ (kbS c d r m).2 := by
  rw [← kbG_one]
  exact kbG_nonneg hc hd hr

theorem kbS_one (c d r : ℝ) : kbS c d r 1 = (4 * r + d * r ^ 2, 6 * r ^ 2 + d * r ^ 2) := by
  rw [kbS_succ]
  simp [kSub, topE, kbS]

/-- **Above level `1` the recursion `kbS` is the two-type recursion** with `A = 1 + c` and
`B = 3 (1 + c) ^ 2 + d`. -/
theorem kbS_succ_of_pos (c d r : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    kbS c d r (m + 1) = ((3 * (1 + c) ^ 2 + d) * (kbS c d r m).1 ^ 2 +
        3 * (1 + c) * (kbS c d r m).2, (3 * (1 + c) ^ 2 + d) * (kbS c d r m).1 ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [kbS_succ]
  simp only [kSub, Nat.add_one_ne_zero, ↓reduceIte, topE]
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

/-- **The solution `KnillConcat.kbS_odd_le` is sharp for the recursion `kbS`**: if
`3 A B (4 r + d r ^ 2) > 1` (`A = 1 + c`, `B = 3 (1 + c) ^ 2 + d`), the wrong rates
`(kbS c d r (2 j + 2)).2` are unbounded. -/
theorem kbS_unbounded {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 1 < 3 * (1 + c) * (3 * (1 + c) ^ 2 + d) * (4 * r + d * r ^ 2)) (M : ℝ) :
    ∃ j : ℕ, M < (kbS c d r (2 * j + 2)).2 :=
  rec_unbounded (x := fun m => (kbS c d r m).1) (z := fun m => (kbS c d r m).2)
    (by linarith : (0 : ℝ) ≤ 1 + c) hd (by positivity) (by simp [kbS_one]) (by simp [kbS_one])
    (fun m hm => by simp [kbS_succ_of_pos c d r hm])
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
  refine kbS_unbounded (by linarith) hd ?_ M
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
  rw [← kbG_one] at hνF hνT hνn ⊢
  exact ebF_le_kbG hn hν0 hν₀ (by simpa only [one_mul] using hνF)
    (by simpa only [one_mul] using hνT) (by simpa only [one_mul] using hνn)

end Singleton

/-! ### Recursive layouts with singleton Bell halves -/

namespace RecLayout

variable {Loc : Type*} [DecidableEq Loc] {Gd : ℕ → Type*} {Λ : RecLayout Loc Gd}

section WeightS

variable {p : Loc → ℝ} {c d : ℕ} {r : ℝ}

/-- **The counts of a layout with singleton Bell halves**: as `KnillConcat.RecLayout.Counts`,
but every half of a Bell pair holds at most one gadget, and the local gadgets and Bell pairs are
counted only at the nodes above the qubits (the explanations of the marks of a qubit are its
physical locations, `KnillConcat.RecLayout.markFam`): the counts
`KnillConcat.RecLayout.CountsG` with halves of one gadget. -/
abbrev CountsS (Λ : RecLayout Loc Gd) (p : Loc → ℝ) (c d : ℕ) (r : ℝ) : Prop :=
  Λ.CountsG p c d r fun _ => 1

/-- **The recursion with singleton halves is closed**: the failure families of every level-`m`
gadget weigh at most `kbS c d r m`. -/
theorem wt_fam_leS (hC : Λ.CountsS p c d r) : ∀ (m : ℕ) (g : Gd m),
    familyWeight p (Λ.fam m g).1 ≤ (kbS c d r m).1 ∧
      familyWeight p (Λ.fam m g).2 ≤ (kbS c d r m).2 := by
  simpa only [Nat.cast_one, kbG_one] using wt_fam_leG hC

end WeightS

section ThresholdS

variable [Fintype Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ} {c d : ℕ} {r : ℝ}

open scoped Classical in
/-- **The decoding of a level-`n` gadget fails rarely** (dynamic layout, singleton halves):
with probability at most `(kbS c d r n).1`, and it is wrong with probability at most
`(kbS c d r n).2`. -/
theorem prob_fail_leS (hw : IsLocalStochastic w p) (hC : Λ.CountsS p c d r) (hS : Λ.SoundD)
    {n : ℕ} (g : Gd n) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kbS c d r n).1 ∧
      ∑ Ψ with Λ.Wrong g Ψ, w Ψ ≤ (kbS c d r n).2 := by
  simpa only [Nat.cast_one, kbG_one] using prob_fail_leG hw hC hS g

open scoped Classical in
/-- **The threshold of a recursive layout as a function of its counts** (singleton halves): with
`A = 1 + c`, `B = 3 A ^ 2 + d` and `θ = (1 + 3 A) B (4 r + d r ^ 2) ≤ 1`, the decoding of a
level-`(2 K + 1)` gadget fails with probability at most `θ ^ (2 ^ K) / ((1 + 3 A) B)`. -/
theorem prob_fail_odd_leS (hw : IsLocalStochastic w p) (hC : Λ.CountsS p c d r)
    (hS : Λ.SoundD)
    (hθ : (1 + 3 * (1 + (c : ℝ))) * (3 * (1 + (c : ℝ)) ^ 2 + d) * (4 * r + d * r ^ 2) ≤ 1)
    (K : ℕ) (g : Gd (2 * K + 1)) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ ((1 + 3 * (1 + (c : ℝ))) * (3 * (1 + (c : ℝ)) ^ 2 + d) *
        (4 * r + d * r ^ 2)) ^ (2 ^ K) / ((1 + 3 * (1 + (c : ℝ))) * (3 * (1 + (c : ℝ)) ^ 2 + d)) :=
  (prob_fail_leS hw hC hS g).1.trans
    (kbS_odd_le (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg hθ K).1

end ThresholdS

end RecLayout

end KnillConcat
