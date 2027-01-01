/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteVRetard
import FTQCLean.FT.LocalDecoder.Lake.FiniteVLeak
import FTQCLean.FT.LocalDecoder.Lake.InfGerry

/-!
# Two facing ends approach each other after a quiet window

E. Lake, arXiv:2506.03266v4, Definition 3.1, at finite speed `v` (`LakeFin.run`). Two world-lines
`X < Y` of anyons face each other. Their far readings (`m⁺` at `X`, `m⁻` at `Y`) are large. Suppose
that for `R` steps neither end has moved away from the other (a *quiet window*). Then from then on
both move towards each other at every step: each end's near ray hits the other's world-line, so
its near reading is the retarded distance `≤ D + R`, smaller than its far reading.

* `LakeFin.Turn.moveRF_of_track`, `LakeFin.Turn.moveLF_of_track`: one decision.
* `LakeFin.Turn.approach`: the induction.
* `LakeFin.Turn.moveRF_of_margin`, `LakeFin.Turn.moveLF_of_margin`: decisions from a non-receding
  near track and a clear far back-cone, for arbitrary tracks.
* `LakeFin.Turn.Mm_le_of_lip`, `LakeFin.Turn.moveRF_of_noLeak`: whatever the near neighbour does
  (one site per step at most), an end with a clear far side moves towards it unless the ray leaks.
* `LakeFin.Turn.Mm_le_of_leak_bound`, `LakeFin.Turn.moveRF_of_leak_bound`: a leaked reading is
  the distance to the emitter's position at emission plus the emitter's far reading there. So if
  the far readings emitted while receding are at most `F` and the reader's far side is clear
  beyond `D + Q + F`, the reader approaches even when its ray leaks.
* `LakeFin.Turn.Mp_le_of_lip`, `LakeFin.Turn.Mp_le_of_leak_bound`,
  `LakeFin.Turn.moveLF_of_leak_bound`: the mirrors for the left neighbour.
* `LakeFin.Turn.merge_turn`, **the turn at a merge**: suppose the far readings emitted while
  receding are at most `F`, the gap is at most `D`, and the far sides are clear beyond
  `D + Q + F` from `t₁` on. Then both ends approach at every step from `t₁` on.
* `LakeFin.Turn.leak_of_not_moveRF`, `LakeFin.Turn.link_unique`: a wrong step of an end whose far
  side is clear is a leak of a recession of the other end within the lookback window. Each such
  recession is read by at most one step (`v ≥ 2`). So wrong steps map injectively to earlier
  recessions of the other end.
* `LakeFin.Turn.dvd_of_leak_receding`, `LakeFin.Turn.not_dvd_both`: while the near neighbour
  recedes at unit speed, a leak needs `v + 1 ∣ D`. Under mutual recession `D` grows by `2` per step,
  so for `v ≥ 2` no two consecutive steps leak.

## Why a quiet window is needed

Without it the statement fails. Suppose one end recedes because a leak of the other's recession
makes its near reading large (`LakeFin.Mm_continue`), and the other way round. The two leak
equations then force `δ_{k+1} (v + 1) = δ_k (v - 1) + 2` for the delays between successive
recessions. So a ping-pong chain converges to a lock at gap `v + 1`, where one end recedes and the
other approaches at every step, and the gap never closes. Simulations with arbitrary stale message
states show such locks at gap exactly `v + 1` lasting `≥ 50` steps at `v = 11`
(`docs/research/lake/lake_finite_v_turn.md`). Positions and far readings alone therefore cannot
force the turn. Some control of the message history is needed, and the quiet window is the simplest.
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


/-! ### Decisions with a margin -/

/-- **The decision with a margin.** The right neighbour has not moved away over the last `j`
steps and its ray is reached. On the left, no anyon lay within `K` during the last `j'` steps, with
`D + j < K ≤ (j' + 1) v`. Then the anyon moves right, as at `v = ∞`. -/
theorem moveRF_of_margin (hv : 1 ≤ v) {t j j' K : ℕ} (hj : j ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ j, Y (t - i) ∈ An v E (t - i))
    (hmono : ∀ i < j, Y (t - i) ≤ Y (t - (i + 1)) ∧ Y (t - (i + 1)) ≤ Y (t - i) + 1)
    (hlt : x < Y t) (hreach : Y (t - j) ≤ x + ((j + 1) * v : ℕ))
    (hK : Y t - x + j < K) (hKv : K ≤ (j' + 1) * v)
    (hclear : ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (x - K ≤ z ∧ z < x)) :
    MoveRF (Mp v E t) (Mm v E t) x := by
  have hfar := Mp_eq_zero_or_lt (E := E) hv hKv hclear
  exact moveRF_of_track (X := fun _ => x) hv hj hY hmono hlt hreach
    (by rcases hfar with h | h
        · exact Or.inl h
        · right; omega)

/-- **The decision with a margin**, the mirror of `moveRF_of_margin`. -/
theorem moveLF_of_margin (hv : 1 ≤ v) {t j j' K : ℕ} (hj : j ≤ t) {X : ℕ → ℤ} {y : ℤ}
    (hX : ∀ i ≤ j, X (t - i) ∈ An v E (t - i))
    (hmono : ∀ i < j, X (t - (i + 1)) ≤ X (t - i) ∧ X (t - i) ≤ X (t - (i + 1)) + 1)
    (hlt : X t < y) (hreach : y - ((j + 1) * v : ℕ) ≤ X (t - j))
    (hK : y - X t + j < K) (hKv : K ≤ (j' + 1) * v)
    (hclear : ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (y < z ∧ z ≤ y + K)) :
    MoveLF (Mp v E t) (Mm v E t) y := by
  have hfar := Mm_eq_zero_or_lt (E := E) hv hKv hclear
  exact moveLF_of_track (Y := fun _ => y) hv hj hX hmono hlt hreach
    (by rcases hfar with h | h
        · exact Or.inl h
        · right; omega)

/-! ### A receding neighbour without a leak -/

/-- **A receding neighbour, read without a leak, is read no farther than it is now.** Let the right
neighbour `Y` move by at most one site per step and never towards `x` over the last `Q` steps
(`Y (t - (b + 1)) ≤ Y (t - b)`). Suppose the ray of `x` reaches it within `Q` steps
(`Y (t - Q) ≤ x + (Q + 1) v`) and does not leak (no block boundary `q < Q` with
`Y (t - q) = x + (q + 1) v + 1` and `Y` moving away exactly then). Then `x` reads
`0 < m⁻ ≤ Y t - x`. By `LakeFin.Leak.leak_of_misses`, a receding neighbour can be read as farther
only through a leak. -/
theorem Mm_le_of_receding (hv : 1 ≤ v) {t Q : ℕ} (hQ : Q ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ Q, Y (t - i) ∈ An v E (t - i))
    (hrec : ∀ b < Q, Y (t - (b + 1)) ≤ Y (t - b) ∧ Y (t - b) ≤ Y (t - (b + 1)) + 1)
    (hlt : x < Y t) (hreach : Y (t - Q) ≤ x + (Q + 1) * v)
    (hno : ¬ ∃ q < Q, Y (t - q) = x + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1) :
    0 < Mm v E t x ∧ (Mm v E t x : ℤ) ≤ Y t - x := by
  have hL : Leak.Lip t Q Y := fun b hb => by
    have := hrec b hb; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  -- the ray hits `Y`
  have hhit : ∃ i : ℕ, 1 ≤ i ∧ i ≤ (Q + 1) * v ∧ x + i = Y (t - (i - 1) / v) := by
    by_contra hc
    push Not at hc
    exact hno (Leak.leak_of_misses hv hL hlt hreach fun i h1 h2 => hc i h1 h2)
  obtain ⟨i, hi1, hi2, hix⟩ := hhit
  have hτ : i ≤ (t + 1) * v := hi2.trans (Nat.mul_le_mul_right _ (by omega))
  have hq : (i - 1) / v ≤ Q := div_ray_le hv hi2
  have hmem : x + i ∈ hist v E ((t + 1) * v - i) := by
    unfold hist
    rw [(div_ray hv hi1 hτ).1, hix]
    exact hY _ hq
  have h := msgM_pos_le hi1 hτ hmem
  rw [← Mm_eq_msgM] at h
  refine ⟨h.1, ?_⟩
  -- `Y` was not farther in the past
  have hback : ∀ b ≤ Q, Y (t - b) ≤ Y t := by
    intro b hb
    induction b with
    | zero => simp
    | succ b ih => have := hrec b (by omega); have := ih (by omega); linarith [this]
  have h2 : (Mm v E t x : ℤ) ≤ i := by exact_mod_cast h.2
  have := hback _ hq
  linarith


/-- **Any neighbour, read without a leak, is read within its retarded distance.** The right
neighbour `Y` moves by at most one site per step over the last `Q` steps, in either direction. If
the ray of `x` reaches it within `Q` steps and does not leak, then `x` reads
`0 < m⁻ ≤ (Y t - x) + Q`. -/
theorem Mm_le_of_lip (hv : 1 ≤ v) {t Q : ℕ} (hQ : Q ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ Q, Y (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q Y)
    (hlt : x < Y t) (hreach : Y (t - Q) ≤ x + (Q + 1) * v)
    (hno : ¬ ∃ q < Q, Y (t - q) = x + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1) :
    0 < Mm v E t x ∧ (Mm v E t x : ℤ) ≤ Y t - x + Q := by
  have hhit : ∃ i : ℕ, 1 ≤ i ∧ i ≤ (Q + 1) * v ∧ x + i = Y (t - (i - 1) / v) := by
    by_contra hc
    push Not at hc
    exact hno (Leak.leak_of_misses hv hL hlt hreach fun i h1 h2 => hc i h1 h2)
  obtain ⟨i, hi1, hi2, hix⟩ := hhit
  have hτ : i ≤ (t + 1) * v := hi2.trans (Nat.mul_le_mul_right _ (by omega))
  have hq : (i - 1) / v ≤ Q := div_ray_le hv hi2
  have hmem : x + i ∈ hist v E ((t + 1) * v - i) := by
    unfold hist
    rw [(div_ray hv hi1 hτ).1, hix]
    exact hY _ hq
  have h := msgM_pos_le hi1 hτ hmem
  rw [← Mm_eq_msgM] at h
  refine ⟨h.1, ?_⟩
  have hb := hL.bound (b := 0) _ (Nat.zero_le _) hq
  rw [Nat.sub_zero, abs_le] at hb
  have h2 : (Mm v E t x : ℤ) ≤ i := by exact_mod_cast h.2
  have h3 : (((i - 1) / v : ℕ) : ℤ) ≤ Q := by exact_mod_cast hq
  linarith [hb.2]

/-- **Without a leak, an end with a clear far side approaches**, whatever its near neighbour
did. The near neighbour `Y` moves at most one site per step over the last `Q` steps and is reached.
The ray of `x` does not leak through it. On the left, no anyon lay within `K` during the last `j'`
steps, with `(Y t - x) + Q < K ≤ (j' + 1) v`. Then `x` moves right. So a wrong move of an end whose
far side is clear needs a leak: the near neighbour moved away exactly when the ray passed. -/
theorem moveRF_of_noLeak (hv : 1 ≤ v) {t Q j' K : ℕ} (hQ : Q ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ Q, Y (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q Y)
    (hlt : x < Y t) (hreach : Y (t - Q) ≤ x + (Q + 1) * v)
    (hno : ¬ ∃ q < Q, Y (t - q) = x + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1)
    (hK : Y t - x + Q < K) (hKv : K ≤ (j' + 1) * v)
    (hclear : ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (x - K ≤ z ∧ z < x)) :
    MoveRF (Mp v E t) (Mm v E t) x := by
  obtain ⟨hpos, hle⟩ := Mm_le_of_lip hv hQ hY hL hlt hreach hno
  have hfar := Mp_eq_zero_or_lt (E := E) hv hKv hclear
  refine moveRF_of_lt (B := (Y t - x + Q).toNat) hpos (by omega) ?_
  rcases hfar with h | h
  · exact Or.inl h
  · right; omega


/-- **Leaks from a neighbour receding at unit speed need `v + 1 ∣ D`.** If the right neighbour
moved away from `x` at every one of the last `Q` steps (`Y (t - b) = Y t - b`), a leak block for the
ray of `x` exists only if `v + 1` divides the gap `Y t - x`. -/
theorem dvd_of_leak_receding {t Q : ℕ} {x : ℤ} {Y : ℕ → ℤ}
    (hrec : ∀ b ≤ Q, Y (t - b) = Y t - b)
    (hleak : ∃ q < Q, Y (t - q) = x + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1) :
    ((v : ℤ) + 1) ∣ Y t - x := by
  obtain ⟨q, hq, h1, -⟩ := hleak
  rw [hrec q hq.le] at h1
  exact ⟨q + 1, by linarith⟩

/-- **No leak on two consecutive steps of mutual recession**: if the gap grew by `2` (both ends
moved away from each other) and `v ≥ 2`, then `v + 1` cannot divide both gaps. -/
theorem not_dvd_both (hv : 2 ≤ v) {D : ℤ} (h1 : ((v : ℤ) + 1) ∣ D) (h2 : ((v : ℤ) + 1) ∣ D + 2) :
    False := by
  have h := (Int.dvd_add_right h1).1 h2
  have hpos : (0 : ℤ) < 2 := by norm_num
  have := Int.le_of_dvd hpos h
  have : (2 : ℤ) ≤ v := by exact_mod_cast hv
  omega


/-! ### Leaks carry bounded values -/

/-- **A leaked reading is bounded by the emitter's far reading.** The right neighbour `Y` of the
reader `X` moves at most one site per step over the last `Q` steps; the reader moves at most one
site per step; nothing lies strictly between them. At every step at which `Y` moved away from `X`
in this window, `Y`'s far reading (its `m⁻`) was nonzero and at most `F`. Then `X` reads
`0 < m⁻ ≤ (Y t - X t) + Q + F`. If the ray does not leak, the bound is the retarded distance
(`Mm_le_of_lip`). If it leaks at block `q`, `X` reads the distance to `Y`'s position at the
emission step plus `Y`'s far reading there (`LakeFin.Mm_continue`). -/
theorem Mm_le_of_leak_bound (hv : 1 ≤ v) {t Q : ℕ} (hQt : Q + 1 ≤ t) {X Y : ℕ → ℤ}
    (hY : ∀ i ≤ Q, Y (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q Y)
    (hXL : ∀ i ≤ Q, |X (t - i) - X t| ≤ i)
    (hgap : ∀ i ≤ Q, ∀ z ∈ An v E (t - i), ¬ (X (t - i) < z ∧ z < Y (t - i)))
    (hlt : X t < Y t) (hreach : Y (t - Q) ≤ X t + (Q + 1) * v) {F : ℕ}
    (hF : ∀ q < Q, Y (t - (q + 1)) = Y (t - q) - 1 →
      0 < Mm v E (t - (q + 1)) (Y (t - (q + 1))) ∧ Mm v E (t - (q + 1)) (Y (t - (q + 1))) ≤ F) :
    0 < Mm v E t (X t) ∧ (Mm v E t (X t) : ℤ) ≤ Y t - X t + Q + F := by
  by_cases hno : ∃ q < Q, Y (t - q) = X t + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1
  · obtain ⟨q, hq, h1, h2⟩ := hno
    have hLq : Leak.Lip t q Y := fun b hb => hL b (by omega)
    have hshort := Leak.lt_of_far hv hLq (le_of_eq h1.symm)
    have hcont := Mm_continue (E := E) hv (t := t) (q := q) (by omega) (x := X t)
      (fun i hi1 hi2 hmem => by
      have hb := (div_ray_le hv hi2)
      have hlt' := hshort i hi1 hi2
      obtain ⟨hb1, -⟩ := Leak.block_bounds hv hi1
      have hX := hXL ((i - 1) / v) (by omega)
      rw [abs_le] at hX
      have hbv : (((i - 1) / v : ℕ) : ℤ) * 1 ≤ (((i - 1) / v : ℕ) : ℤ) * v := by
        apply mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity)
      have hb1' : (((i - 1) / v : ℕ) : ℤ) * v + 1 ≤ i := by exact_mod_cast hb1
      exact hgap _ (by omega) _ hmem ⟨by linarith [hX.2], hlt'⟩)
    have hsite : X t + (((q + 1) * v : ℕ) : ℤ) = Y (t - (q + 1)) := by
      push_cast; rw [h2, h1]; ring
    rw [hsite] at hcont
    obtain ⟨hF0, hF1⟩ := hF q hq h2
    rw [hcont, ite_eq_right (by omega)]
    refine ⟨by omega, ?_⟩
    have hb := hL.bound (b := 0) (q + 1) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero, abs_le] at hb
    have : ((q + 1 : ℕ) : ℤ) ≤ Q := by exact_mod_cast (show q + 1 ≤ Q by omega)
    have hsite' : (((q + 1) * v : ℕ) : ℤ) = Y (t - (q + 1)) - X t := by linarith
    push_cast at hsite' ⊢
    have hF1' : (Mm v E (t - (q + 1)) (Y (t - (q + 1))) : ℤ) ≤ F := by exact_mod_cast hF1
    push_cast at this hb
    linarith [hb.2]
  · obtain ⟨h0, h1⟩ := Mm_le_of_lip (E := E) hv (by omega) hY hL hlt hreach hno
    exact ⟨h0, by linarith [show (0 : ℤ) ≤ F by positivity]⟩


/-- **Bounded leaks cannot turn an end around.** Under the hypotheses of `Mm_le_of_leak_bound`,
suppose no anyon lay within `K` on the far side of `X t` during the last `j'` steps, with
`(Y t - X t) + Q + F < K ≤ (j' + 1) v`. Then `X t` moves towards `Y`, even if its ray leaks. So in a
transition the ends turn for good once each end's far side is clear beyond the gap plus the far
readings that the other end emitted while it receded. -/
theorem moveRF_of_leak_bound (hv : 1 ≤ v) {t Q j' K : ℕ} (hQt : Q + 1 ≤ t) {X Y : ℕ → ℤ}
    (hY : ∀ i ≤ Q, Y (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q Y)
    (hXL : ∀ i ≤ Q, |X (t - i) - X t| ≤ i)
    (hgap : ∀ i ≤ Q, ∀ z ∈ An v E (t - i), ¬ (X (t - i) < z ∧ z < Y (t - i)))
    (hlt : X t < Y t) (hreach : Y (t - Q) ≤ X t + (Q + 1) * v) {F : ℕ}
    (hF : ∀ q < Q, Y (t - (q + 1)) = Y (t - q) - 1 →
      0 < Mm v E (t - (q + 1)) (Y (t - (q + 1))) ∧ Mm v E (t - (q + 1)) (Y (t - (q + 1))) ≤ F)
    (hK : Y t - X t + Q + F < K) (hKv : K ≤ (j' + 1) * v)
    (hclear : ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (X t - K ≤ z ∧ z < X t)) :
    MoveRF (Mp v E t) (Mm v E t) (X t) := by
  obtain ⟨hpos, hle⟩ := Mm_le_of_leak_bound hv hQt hY hL hXL hgap hlt hreach hF
  have hfar := Mp_eq_zero_or_lt (E := E) hv hKv hclear
  refine moveRF_of_lt (B := (Y t - X t + Q + F).toNat) hpos (by omega) ?_
  rcases hfar with h | h
  · exact Or.inl h
  · right; omega


/-! ### The left neighbour (mirrors) -/

/-- The mirror of `Mm_le_of_lip`: the left neighbour `X` of the reader `y`. -/
theorem Mp_le_of_lip (hv : 1 ≤ v) {t Q : ℕ} (hQ : Q ≤ t) {y : ℤ} {X : ℕ → ℤ}
    (hX : ∀ i ≤ Q, X (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q X)
    (hlt : X t < y) (hreach : y - (Q + 1) * v ≤ X (t - Q))
    (hno : ¬ ∃ q < Q, X (t - q) = y - (q + 1) * v - 1 ∧ X (t - (q + 1)) = X (t - q) + 1) :
    0 < Mp v E t y ∧ (Mp v E t y : ℤ) ≤ y - X t + Q := by
  have hhit : ∃ i : ℕ, 1 ≤ i ∧ i ≤ (Q + 1) * v ∧ y - i = X (t - (i - 1) / v) := by
    by_contra hc
    push Not at hc
    exact hno (Leak.leak_of_misses_left hv hL hlt hreach fun i h1 h2 => hc i h1 h2)
  obtain ⟨i, hi1, hi2, hix⟩ := hhit
  have hτ : i ≤ (t + 1) * v := hi2.trans (Nat.mul_le_mul_right _ (by omega))
  have hq : (i - 1) / v ≤ Q := div_ray_le hv hi2
  have hmem : y - i ∈ hist v E ((t + 1) * v - i) := by
    unfold hist
    rw [(div_ray hv hi1 hτ).1, hix]
    exact hX _ hq
  have h := msgP_pos_le hi1 hτ hmem
  rw [← Mp_eq_msgP] at h
  refine ⟨h.1, ?_⟩
  have hb := hL.bound (b := 0) _ (Nat.zero_le _) hq
  rw [Nat.sub_zero, abs_le] at hb
  have h2 : (Mp v E t y : ℤ) ≤ i := by exact_mod_cast h.2
  have h3 : (((i - 1) / v : ℕ) : ℤ) ≤ Q := by exact_mod_cast hq
  linarith [hb.1]

/-- The mirror of `Mm_le_of_leak_bound`: leaked readings from the left neighbour. -/
theorem Mp_le_of_leak_bound (hv : 1 ≤ v) {t Q : ℕ} (hQt : Q + 1 ≤ t) {X Y : ℕ → ℤ}
    (hX : ∀ i ≤ Q, X (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q X)
    (hYL : ∀ i ≤ Q, |Y (t - i) - Y t| ≤ i)
    (hgap : ∀ i ≤ Q, ∀ z ∈ An v E (t - i), ¬ (X (t - i) < z ∧ z < Y (t - i)))
    (hlt : X t < Y t) (hreach : Y t - (Q + 1) * v ≤ X (t - Q)) {F : ℕ}
    (hF : ∀ q < Q, X (t - (q + 1)) = X (t - q) + 1 →
      0 < Mp v E (t - (q + 1)) (X (t - (q + 1))) ∧ Mp v E (t - (q + 1)) (X (t - (q + 1))) ≤ F) :
    0 < Mp v E t (Y t) ∧ (Mp v E t (Y t) : ℤ) ≤ Y t - X t + Q + F := by
  by_cases hno : ∃ q < Q, X (t - q) = Y t - (q + 1) * v - 1 ∧ X (t - (q + 1)) = X (t - q) + 1
  · obtain ⟨q, hq, h1, h2⟩ := hno
    have hLq : Leak.Lip t q X := fun b hb => hL b (by omega)
    have hshort := Leak.gt_of_far_left (y := Y t) hv hLq (le_of_eq (by linarith))
    have hcont := Mp_continue (E := E) hv (t := t) (q := q) (by omega) (x := Y t)
      (fun i hi1 hi2 hmem => by
      have hb := (div_ray_le hv hi2)
      have hlt' := hshort i hi1 hi2
      obtain ⟨hb1, -⟩ := Leak.block_bounds hv hi1
      have hY := hYL ((i - 1) / v) (by omega)
      rw [abs_le] at hY
      have hbv : (((i - 1) / v : ℕ) : ℤ) * 1 ≤ (((i - 1) / v : ℕ) : ℤ) * v := by
        apply mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (by positivity)
      have hb1' : (((i - 1) / v : ℕ) : ℤ) * v + 1 ≤ i := by exact_mod_cast hb1
      exact hgap _ (by omega) _ hmem ⟨hlt', by linarith [hY.1]⟩)
    have hsite : Y t - (((q + 1) * v : ℕ) : ℤ) = X (t - (q + 1)) := by
      push_cast; rw [h2, h1]; ring
    rw [hsite] at hcont
    obtain ⟨hF0, hF1⟩ := hF q hq h2
    rw [hcont, ite_eq_right (by omega)]
    refine ⟨by omega, ?_⟩
    have hb := hL.bound (b := 0) (q + 1) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero, abs_le] at hb
    have : ((q + 1 : ℕ) : ℤ) ≤ Q := by exact_mod_cast (show q + 1 ≤ Q by omega)
    have hsite' : (((q + 1) * v : ℕ) : ℤ) = Y t - X (t - (q + 1)) := by linarith
    push_cast at hsite' ⊢
    have hF1' : (Mp v E (t - (q + 1)) (X (t - (q + 1))) : ℤ) ≤ F := by exact_mod_cast hF1
    push_cast at this hb
    linarith [hb.1]
  · obtain ⟨h0, h1⟩ := Mp_le_of_lip (E := E) hv (by omega) hX hL hlt hreach hno
    exact ⟨h0, by linarith [show (0 : ℤ) ≤ F by positivity]⟩

/-- The mirror of `moveRF_of_leak_bound`: the right end moves left. -/
theorem moveLF_of_leak_bound (hv : 1 ≤ v) {t Q j' K : ℕ} (hQt : Q + 1 ≤ t) {X Y : ℕ → ℤ}
    (hX : ∀ i ≤ Q, X (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q X)
    (hYL : ∀ i ≤ Q, |Y (t - i) - Y t| ≤ i)
    (hgap : ∀ i ≤ Q, ∀ z ∈ An v E (t - i), ¬ (X (t - i) < z ∧ z < Y (t - i)))
    (hlt : X t < Y t) (hreach : Y t - (Q + 1) * v ≤ X (t - Q)) {F : ℕ}
    (hF : ∀ q < Q, X (t - (q + 1)) = X (t - q) + 1 →
      0 < Mp v E (t - (q + 1)) (X (t - (q + 1))) ∧ Mp v E (t - (q + 1)) (X (t - (q + 1))) ≤ F)
    (hK : Y t - X t + Q + F < K) (hKv : K ≤ (j' + 1) * v)
    (hclear : ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (Y t < z ∧ z ≤ Y t + K)) :
    MoveLF (Mp v E t) (Mm v E t) (Y t) := by
  obtain ⟨hpos, hle⟩ := Mp_le_of_leak_bound hv hQt hX hL hYL hgap hlt hreach hF
  have hfar := Mm_eq_zero_or_lt (E := E) hv hKv hclear
  refine moveLF_of_lt (B := (Y t - X t + Q + F).toNat) hpos (by omega) ?_
  rcases hfar with h | h
  · exact Or.inl h
  · right; omega


/-! ### The turn at a merge -/

theorem abs_sub_le_of_lip {Z : ℕ → ℤ} {t Q : ℕ} (h : ∀ i < Q, |Z (t - (i + 1)) - Z (t - i)| ≤ 1) :
    ∀ i ≤ Q, |Z (t - i) - Z t| ≤ i := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h i (by omega)
    have h2 := ih (by omega)
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The turn at a merge.** Two ends `X < Y` face each other on the steps `a - Q, …, T₁`. Both
move at most one site per step, and nothing lies strictly between them. While receding, each
emitted a nonzero far reading at most `F`. From `t₁ ≥ a` on, the gap is at most `D` with
`D + Q ≤ (Q + 1) v`, and each end's far side is clear within `K` over the last `j'` steps, with
`D + Q + F < K ≤ (j' + 1) v`. Then at every step from `t₁` to `T₁` the left end moves right and
the right end moves left. -/
theorem merge_turn (hv : 1 ≤ v) {X Y : ℕ → ℤ} {a t₁ T₁ Q j' K F D : ℕ} (ha : a ≤ t₁)
    (hQa : Q + 1 ≤ a)
    (hX : ∀ s, a - Q ≤ s → s ≤ T₁ → X s ∈ An v E s)
    (hY : ∀ s, a - Q ≤ s → s ≤ T₁ → Y s ∈ An v E s)
    (hXs : ∀ s, a - Q ≤ s → s < T₁ → |X (s + 1) - X s| ≤ 1)
    (hYs : ∀ s, a - Q ≤ s → s < T₁ → |Y (s + 1) - Y s| ≤ 1)
    (hgap : ∀ s, a - Q ≤ s → s ≤ T₁ → ∀ z ∈ An v E s, ¬ (X s < z ∧ z < Y s))
    (hFY : ∀ s, a - Q ≤ s → s < T₁ → Y (s + 1) = Y s + 1 →
      0 < Mm v E s (Y s) ∧ Mm v E s (Y s) ≤ F)
    (hFX : ∀ s, a - Q ≤ s → s < T₁ → X (s + 1) = X s - 1 →
      0 < Mp v E s (X s) ∧ Mp v E s (X s) ≤ F)
    (hlt : ∀ t, t₁ ≤ t → t ≤ T₁ → X t < Y t)
    (hD : ∀ t, t₁ ≤ t → t ≤ T₁ → Y t - X t ≤ D) (hDQ : D + Q ≤ (Q + 1) * v)
    (hK : D + Q + F < K) (hKv : K ≤ (j' + 1) * v)
    (hclearX : ∀ t, t₁ ≤ t → t ≤ T₁ → ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (X t - K ≤ z ∧ z < X t))
    (hclearY : ∀ t, t₁ ≤ t → t ≤ T₁ → ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (Y t < z ∧ z ≤ Y t + K)) :
    ∀ t, t₁ ≤ t → t ≤ T₁ →
      MoveRF (Mp v E t) (Mm v E t) (X t) ∧ MoveLF (Mp v E t) (Mm v E t) (Y t) := by
  intro t ht1 ht2
  have hQt : Q + 1 ≤ t := by omega
  have lipY : Leak.Lip t Q Y := fun b hb => by
    have := hYs (t - (b + 1)) (by omega) (by omega)
    rwa [show t - (b + 1) + 1 = t - b by omega, abs_sub_comm] at this
  have lipX : Leak.Lip t Q X := fun b hb => by
    have := hXs (t - (b + 1)) (by omega) (by omega)
    rwa [show t - (b + 1) + 1 = t - b by omega, abs_sub_comm] at this
  have hXL := abs_sub_le_of_lip (Z := X) (t := t) (Q := Q) lipX
  have hYL := abs_sub_le_of_lip (Z := Y) (t := t) (Q := Q) lipY
  have hgap' : ∀ i ≤ Q, ∀ z ∈ An v E (t - i), ¬ (X (t - i) < z ∧ z < Y (t - i)) :=
    fun i hi => hgap _ (by omega) (by omega)
  have hDt := hD t ht1 ht2
  have hDQ' : ((D : ℤ) + Q) ≤ ((Q : ℤ) + 1) * v := by exact_mod_cast hDQ
  constructor
  · have hYQ := hYL Q le_rfl
    rw [abs_le] at hYQ
    refine moveRF_of_leak_bound hv hQt (fun i hi => hY _ (by omega) (by omega)) lipY hXL hgap'
      (hlt t ht1 ht2) (by linarith [hYQ.2]) (F := F) (fun q hq hmv => ?_)
      (by linarith) hKv (hclearX t ht1 ht2)
    have := hFY (t - (q + 1)) (by omega) (by omega)
      (by rw [show t - (q + 1) + 1 = t - q by omega]; linarith)
    exact this
  · have hXQ := hXL Q le_rfl
    rw [abs_le] at hXQ
    refine moveLF_of_leak_bound hv hQt (fun i hi => hX _ (by omega) (by omega)) lipX hYL hgap'
      (hlt t ht1 ht2) (by linarith [hXQ.1]) (F := F) (fun q hq hmv => ?_)
      (by linarith) hKv (hclearY t ht1 ht2)
    have := hFX (t - (q + 1)) (by omega) (by omega)
      (by rw [show t - (q + 1) + 1 = t - q by omega]; linarith)
    exact this


/-! ### Wrong steps are links of leak chains -/

/-- **Every wrong step is a leak.** If the end `x` does not move towards its right neighbour `Y`,
although its far side is clear beyond `(Y t - x) + Q`, then its ray leaks: `Y` moved away from `x`
at the step `t - (q + 1)` for some `q < Q`, exactly as the ray passed. -/
theorem leak_of_not_moveRF (hv : 1 ≤ v) {t Q j' K : ℕ} (hQ : Q ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ Q, Y (t - i) ∈ An v E (t - i)) (hL : Leak.Lip t Q Y)
    (hlt : x < Y t) (hreach : Y (t - Q) ≤ x + (Q + 1) * v)
    (hK : Y t - x + Q < K) (hKv : K ≤ (j' + 1) * v)
    (hclear : ∀ i ≤ j', ∀ z ∈ An v E (t - i), ¬ (x - K ≤ z ∧ z < x))
    (hnot : ¬ MoveRF (Mp v E t) (Mm v E t) x) :
    ∃ q < Q, Y (t - q) = x + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1 := by
  by_contra h
  exact hnot (moveRF_of_noLeak hv hQ hY hL hlt hreach h hK hKv hclear)

/-- **Each emission is read at most once.** Suppose two readings of `X`, at steps `t` and `t'`,
both leak through the same step `e` at which `Y` moved away: `Y (e + 1) = X t + (t - e) v + 1` and
`Y (e + 1) = X t' + (t' - e) v + 1`. If `X` moves at most one site per step and `v ≥ 2`, then
`t = t'`. -/
theorem link_unique (hv : 2 ≤ v) {X : ℕ → ℤ} {t t' e : ℕ} (c : ℤ)
    (hX : |X t' - X t| ≤ |(t' : ℤ) - t|)
    (h1 : c = X t + ((t : ℤ) - e) * v + 1) (h2 : c = X t' + ((t' : ℤ) - e) * v + 1) : t = t' := by
  by_contra hne
  have hd : X t' - X t = -(((t' : ℤ) - t) * v) := by linarith
  rw [hd, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ v)] at hX
  have hpos : 0 < |(t' : ℤ) - t| := abs_pos.2 (by omega)
  have : (2 : ℤ) ≤ v := by exact_mod_cast hv
  nlinarith

end LakeFin.Turn
