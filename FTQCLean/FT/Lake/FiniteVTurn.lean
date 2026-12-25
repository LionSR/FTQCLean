/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteVRetard

/-!
# Two facing ends approach each other after a quiet window

E. Lake, arXiv:2506.03266v4, Definition 3.1, at finite speed `v` (`LakeFin.run`). Two world-lines
`X < Y` of anyons face each other. Their far readings (`m⁺` at `X`, `m⁻` at `Y`) are large. Suppose
that for `R` steps neither end has moved away from the other (a *quiet window*). Then from then on
both move towards each other at every step: each end's near ray hits the other's world-line, so
its near reading is the retarded distance `≤ D + R`, smaller than its far reading.

* `LakeFin.Turn.moveRF_of_track`, `LakeFin.Turn.moveLF_of_track`: one decision.
* `LakeFin.Turn.approach`: the induction.

## Why a quiet window is needed

Without it the statement fails. Suppose one end recedes because a leak of the other's recession
makes its near reading large (`LakeFin.Mm_continue`), and the other way round. The two leak
equations then force `δ_{k+1} (v + 1) = δ_k (v - 1) + 2` for the delays between successive
recessions. So a ping-pong chain converges to a lock at gap `v + 1`, where one end recedes and the
other approaches at every step, and the gap never closes. Simulations with arbitrary stale message
states show such locks at gap exactly `v + 1` lasting `≥ 50` steps at `v = 11`
(`docs/research/lake_finite_v_turn.md`). Positions and far readings alone therefore cannot force
the turn. Some control of the message history is needed, and the quiet window is the simplest.
-/

open Finset LakeInf

namespace LakeFin.Turn

variable {v : ℕ} {E : Finset ℤ}

/-- **The left end moves right** if the right end has not moved away over the last `j` steps,
the ray of length `(j + 1) v` reaches it, and the far reading is larger than `D + j`. -/
theorem moveRF_of_track (hv : 1 ≤ v) {t j : ℕ} (hj : j ≤ t) {X Y : ℕ → ℤ}
    (hY : ∀ i ≤ j, Y (t - i) ∈ An v E (t - i))
    (hmono : ∀ i < j, Y (t - i) ≤ Y (t - (i + 1)) ∧ Y (t - (i + 1)) ≤ Y (t - i) + 1)
    (hlt : X t < Y t) (hreach : Y (t - j) ≤ X t + ((j + 1) * v : ℕ))
    (hfar : Mp v E t (X t) = 0 ∨ Y t - X t + j < Mp v E t (X t)) :
    MoveRF (Mp v E t) (Mm v E t) (X t) := by
  obtain ⟨hpos, -, hle⟩ := Mm_pos_le_of_track (E := E) hv hj hY hmono hlt hreach
  refine moveRF_of_lt (B := (Y t - X t + j).toNat) hpos (by omega) ?_
  rcases hfar with h | h
  · exact Or.inl h
  · right; omega

/-- **The right end moves left**: the mirror of `moveRF_of_track`. -/
theorem moveLF_of_track (hv : 1 ≤ v) {t j : ℕ} (hj : j ≤ t) {X Y : ℕ → ℤ}
    (hX : ∀ i ≤ j, X (t - i) ∈ An v E (t - i))
    (hmono : ∀ i < j, X (t - (i + 1)) ≤ X (t - i) ∧ X (t - i) ≤ X (t - (i + 1)) + 1)
    (hlt : X t < Y t) (hreach : Y t - ((j + 1) * v : ℕ) ≤ X (t - j))
    (hfar : Mm v E t (Y t) = 0 ∨ Y t - X t + j < Mm v E t (Y t)) :
    MoveLF (Mp v E t) (Mm v E t) (Y t) := by
  obtain ⟨hpos, -, hle⟩ := Mp_pos_le_of_track (E := E) hv hj hX hmono hlt hreach
  refine moveLF_of_lt (B := (Y t - X t + j).toNat) hpos (by omega) ?_
  rcases hfar with h | h
  · exact Or.inl h
  · right; omega


theorem dlt_bounds (mp mm : ℤ → ℕ) (x : ℤ) : -1 ≤ dlt mp mm x ∧ dlt mp mm x ≤ 1 := by
  unfold dlt; split_ifs <;> norm_num

/-- **After a quiet window both ends approach.** Two world-lines `X < Y` follow their decisions
(`dlt`) on the steps `T₀ - R, …, T₁`. During the `R` steps before `T₀` neither moved away from the
other. At every step from `T₀` to `T₁` the gap `D` satisfies `D + R ≤ (R + 1) v`, so a ray of
length `(R + 1) v` reaches the other end. Each far reading is `0` or larger than `D + R`. Then at
every step from `T₀` to `T₁` the left end moves right and the right end moves left. -/
theorem approach (hv : 1 ≤ v) {X Y : ℕ → ℤ} {T₀ T₁ R : ℕ} (hRT : R ≤ T₀)
    (hX : ∀ s, T₀ - R ≤ s → s ≤ T₁ → X s ∈ An v E s)
    (hY : ∀ s, T₀ - R ≤ s → s ≤ T₁ → Y s ∈ An v E s)
    (hXstep : ∀ s, T₀ - R ≤ s → s < T₁ → X (s + 1) = X s + dlt (Mp v E s) (Mm v E s) (X s))
    (hYstep : ∀ s, T₀ - R ≤ s → s < T₁ → Y (s + 1) = Y s + dlt (Mp v E s) (Mm v E s) (Y s))
    (hqX : ∀ s, T₀ - R ≤ s → s < T₀ → X s ≤ X (s + 1))
    (hqY : ∀ s, T₀ - R ≤ s → s < T₀ → Y (s + 1) ≤ Y s)
    (hlt : ∀ s, T₀ ≤ s → s ≤ T₁ → X s < Y s)
    (hreach : ∀ s, T₀ ≤ s → s ≤ T₁ → Y s - X s + R ≤ ((R + 1) * v : ℕ))
    (hfarX : ∀ s, T₀ ≤ s → s ≤ T₁ → Mp v E s (X s) = 0 ∨ Y s - X s + R < Mp v E s (X s))
    (hfarY : ∀ s, T₀ ≤ s → s ≤ T₁ → Mm v E s (Y s) = 0 ∨ Y s - X s + R < Mm v E s (Y s)) :
    ∀ s, T₀ ≤ s → s ≤ T₁ →
      MoveRF (Mp v E s) (Mm v E s) (X s) ∧ MoveLF (Mp v E s) (Mm v E s) (Y s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs0 hs1
    -- the steps `u` in `[s - R, s)`: monotone and Lipschitz
    have hYu : ∀ u, s - R ≤ u → u < s → Y (u + 1) ≤ Y u ∧ Y u ≤ Y (u + 1) + 1 := by
      intro u hu1 hu2
      have hst := hYstep u (by omega) (by omega)
      have hb := dlt_bounds (Mp v E u) (Mm v E u) (Y u)
      by_cases hu : u < T₀
      · have := hqY u (by omega) hu
        constructor <;> linarith
      · have := (ih u hu2 (by omega) (by omega)).2
        rw [dlt_of_moveLF this] at hst
        constructor <;> linarith
    have hXu : ∀ u, s - R ≤ u → u < s → X u ≤ X (u + 1) ∧ X (u + 1) ≤ X u + 1 := by
      intro u hu1 hu2
      have hst := hXstep u (by omega) (by omega)
      have hb := dlt_bounds (Mp v E u) (Mm v E u) (X u)
      by_cases hu : u < T₀
      · have := hqX u (by omega) hu
        constructor <;> linarith
      · have := (ih u hu2 (by omega) (by omega)).1
        rw [dlt_of_moveRF this] at hst
        constructor <;> linarith
    have hYback : ∀ i ≤ R, Y (s - i) ≤ Y s + i := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ihi =>
        have h1 := ihi (by omega)
        have h2 := hYu (s - (i + 1)) (by omega) (by omega)
        rw [show s - (i + 1) + 1 = s - i by omega] at h2
        push_cast; linarith [h2.1, h2.2]
    have hXback : X s - R ≤ X (s - R) := by
      have : ∀ i ≤ R, X s - i ≤ X (s - i) := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ihi =>
          have h1 := ihi (by omega)
          have h2 := hXu (s - (i + 1)) (by omega) (by omega)
          rw [show s - (i + 1) + 1 = s - i by omega] at h2
          push_cast; linarith [h2.1, h2.2]
      exact this R le_rfl
    have hreach' := hreach s hs0 hs1
    constructor
    · refine moveRF_of_track hv (j := R) (by omega) (fun i hi => hY _ (by omega) (by omega))
        (fun i hi => ?_) (hlt s hs0 hs1) ?_ (hfarX s hs0 hs1)
      · have h := hYu (s - (i + 1)) (by omega) (by omega)
        rw [show s - (i + 1) + 1 = s - i by omega] at h
        exact ⟨h.1, h.2⟩
      · have := hYback R le_rfl; linarith
    · refine moveLF_of_track hv (j := R) (by omega) (fun i hi => hX _ (by omega) (by omega))
        (fun i hi => ?_) (hlt s hs0 hs1) ?_ (hfarY s hs0 hs1)
      · have h := hXu (s - (i + 1)) (by omega) (by omega)
        rw [show s - (i + 1) + 1 = s - i by omega] at h
        exact ⟨h.1, h.2⟩
      · linarith

end LakeFin.Turn
