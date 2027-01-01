/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteVErosion

/-!
# Retarded distances in Lake's decoder at finite speed

E. Lake, arXiv:2506.03266 (v4), Definition 3.1, for the decoder at speed `v` (`LakeFin.stepF`)
run from trivial messages (`LakeFin.run`). A message is the first hit of a backward light ray in
the space-time set of anyons (`LakeFin.msgP_of_hit`). This file turns that into bounds on what an
anyon reads, in terms of anyon world-lines.

## Main results

* `LakeFin.msgP_pos_le`, `LakeFin.msgP_eq_zero_or_lt`, `LakeFin.msgP_continue` (and the `msgM`
  versions): a hit at `k` bounds the message by `k`; no hit up to `K` makes it `0` or larger than
  `K`; without a hit in the first `j` points the ray continues from `(r - j, τ - j)`.
* `LakeFin.Mp_pos_le_of_track`, `LakeFin.Mm_pos_le_of_track`, **retarded distance to a
  world-line**: if a track of anyons on the left of `x` never moves left (away from `x`) and moves
  at most one site per step, and `x - (j + 1) v` is at or left of it `j` steps back, then `x` reads
  a nonzero `m⁺` with `m⁺ ≤ (j + 1) v` and `m⁺ ≤ (x - Y t) + j` at step `t`.
* `LakeFin.Mp_continue`, `LakeFin.Mm_continue`, **leaks**: a track moving away from `x` can be
  jumped over by the ray at a step boundary. Then `x` reads the distance to the jumped site plus
  what that site read one step earlier; for a receding anyon this is its own reading on the far
  side. So the hypothesis "never moves away" in the track bounds cannot be dropped.
* `LakeFin.Mp_eq_zero_or_lt`, `LakeFin.Mm_eq_zero_or_lt`, **clear back-cone**: if no anyon lies in
  `[x - K, x)` at the steps `t - j, …, t`, with `K ≤ (j + 1) v`, then `m⁺` at `x` is `0` or more
  than `K`.
* `LakeFin.Mp_eq_zero_or_lt_of_ray`, `LakeFin.Mm_eq_zero_or_lt_of_ray`: the same along the ray only,
  which allows the reader's own past positions off the ray.
* `LakeFin.mem_An_succ_iff_of_sep`, **separated anyons move independently**: if the anyons at step
  `t` are pairwise at distance at least `3`, the anyons at step `t + 1` are the anyons at step `t`,
  each moved by its own decision `dlt`.

* `LakeFin.moveRF_of_linear`, `LakeFin.moveLF_of_linear`, **a clean decision**: in a history where
  every anyon moved at unit speed in a fixed direction over the last `L` steps, an anyon moves
  towards an approaching anyon at distance `D` if everything on its other side is farther than
  `B + (B - 1) / v` with `B = D + j`, `D + j ≤ (j + 1) v`, `j ≤ L`.
* `LakeFin.An_succ_eq_image`: one step of an indexed separated configuration.
* `LakeFin.linear_step`, `LakeFin.linear_iter`, **clean evolution**: if every anyon carries a
  certificate (`LakeFin.LinCert`) at every step and the anyons stay separated, a linear history
  stays linear. This is the clean part of a phase. Phase transitions, where an end turns, are not
  covered: see `docs/research/lake/lake_finite_v_collapse.md` and the matching-growth branch
  (`LakeFin.Turn.approach`).

## Scope

These are tools for the collapse of the Gerrymandered pattern at finite speed (plan in
`docs/research/lake/lake_finite_v_collapse.md`). Nothing here is specific to that pattern.
-/

open Finset LakeInf

namespace LakeFin

/-! ### Bounds from the first hit -/

section Rays

variable {A : ℕ → Finset ℤ}

/-- **A hit bounds the message.** If `r - k` holds an anyon during substep `τ - k`, then
`0 < m⁺_r ≤ k` after `τ` substeps. -/
theorem msgP_pos_le {τ k : ℕ} {r : ℤ} (hk1 : 1 ≤ k) (hkτ : k ≤ τ) (hA : r - k ∈ A (τ - k)) :
    0 < msgP A τ r ∧ msgP A τ r ≤ k := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ j ≤ τ ∧ r - j ∈ A (τ - j) := ⟨k, hk1, hkτ, hA⟩
  have hj := Nat.find_spec hex
  have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk1, hkτ, hA⟩
  rw [msgP_of_hit hj.1 hj.2.1 hj.2.2 (fun k' h1 h2 hmem =>
    Nat.find_min hex h2 ⟨h1, by omega, hmem⟩)]
  omega

theorem msgM_pos_le {τ k : ℕ} {r : ℤ} (hk1 : 1 ≤ k) (hkτ : k ≤ τ) (hA : r + k ∈ A (τ - k)) :
    0 < msgM A τ r ∧ msgM A τ r ≤ k := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ j ≤ τ ∧ r + j ∈ A (τ - j) := ⟨k, hk1, hkτ, hA⟩
  have hj := Nat.find_spec hex
  have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk1, hkτ, hA⟩
  rw [msgM_of_hit hj.1 hj.2.1 hj.2.2 (fun k' h1 h2 hmem =>
    Nat.find_min hex h2 ⟨h1, by omega, hmem⟩)]
  omega

/-- **No hit up to `K`**: then `m⁺_r` is `0` or more than `K`. -/
theorem msgP_eq_zero_or_lt {τ K : ℕ} {r : ℤ}
    (hno : ∀ k : ℕ, 1 ≤ k → k ≤ K → k ≤ τ → r - k ∉ A (τ - k)) :
    msgP A τ r = 0 ∨ K < msgP A τ r := by
  classical
  by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ τ ∧ r - j ∈ A (τ - j)
  · right
    have hj := Nat.find_spec hex
    rw [msgP_of_hit hj.1 hj.2.1 hj.2.2 (fun k' h1 h2 hmem =>
      Nat.find_min hex h2 ⟨h1, by omega, hmem⟩)]
    by_contra hc
    exact hno _ hj.1 (by omega) hj.2.1 hj.2.2
  · left
    exact msgP_of_no_hit (fun k h1 h2 hmem => hex ⟨k, h1, h2, hmem⟩)

theorem msgM_eq_zero_or_lt {τ K : ℕ} {r : ℤ}
    (hno : ∀ k : ℕ, 1 ≤ k → k ≤ K → k ≤ τ → r + k ∉ A (τ - k)) :
    msgM A τ r = 0 ∨ K < msgM A τ r := by
  classical
  by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ τ ∧ r + j ∈ A (τ - j)
  · right
    have hj := Nat.find_spec hex
    rw [msgM_of_hit hj.1 hj.2.1 hj.2.2 (fun k' h1 h2 hmem =>
      Nat.find_min hex h2 ⟨h1, by omega, hmem⟩)]
    by_contra hc
    exact hno _ hj.1 (by omega) hj.2.1 hj.2.2
  · left
    exact msgM_of_no_hit (fun k h1 h2 hmem => hex ⟨k, h1, h2, hmem⟩)

/-- **Ray continuation.** If the backward ray from `(r, τ)` hits nothing in its first `j` points,
the message is that at `(r - j, τ - j)` advanced by `j` (or `0`). -/
theorem msgP_continue {τ : ℕ} {r : ℤ} (j : ℕ) (hj : j ≤ τ)
    (hno : ∀ i : ℕ, 1 ≤ i → i ≤ j → r - i ∉ A (τ - i)) :
    msgP A τ r = if msgP A (τ - j) (r - j) = 0 then 0 else msgP A (τ - j) (r - j) + j := by
  induction j generalizing τ r with
  | zero => simp
  | succ j ih =>
    obtain ⟨τ', rfl⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
    simp only [msgP]
    rw [substepP_apply]
    have h1 : r - 1 ∉ A τ' := by simpa using hno 1 le_rfl (by omega)
    simp only [h1, ↓reduceIte]
    rw [ih (τ := τ') (r := r - 1) (by omega) (fun i hi1 hi2 => by
      have := hno (i + 1) (by omega) (by omega)
      rw [show r - 1 - (i : ℤ) = r - ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        show τ' - i = τ' + 1 - (i + 1) by omega]
      exact this)]
    rw [show τ' - j = τ' + 1 - (j + 1) by omega,
      show r - 1 - (j : ℤ) = r - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    split_ifs <;> omega

theorem msgM_continue {τ : ℕ} {r : ℤ} (j : ℕ) (hj : j ≤ τ)
    (hno : ∀ i : ℕ, 1 ≤ i → i ≤ j → r + i ∉ A (τ - i)) :
    msgM A τ r = if msgM A (τ - j) (r + j) = 0 then 0 else msgM A (τ - j) (r + j) + j := by
  induction j generalizing τ r with
  | zero => simp
  | succ j ih =>
    obtain ⟨τ', rfl⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
    simp only [msgM]
    rw [substepM_apply]
    have h1 : r + 1 ∉ A τ' := by simpa using hno 1 le_rfl (by omega)
    simp only [h1, ↓reduceIte]
    rw [ih (τ := τ') (r := r + 1) (by omega) (fun i hi1 hi2 => by
      have := hno (i + 1) (by omega) (by omega)
      rw [show r + 1 + (i : ℤ) = r + ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        show τ' - i = τ' + 1 - (i + 1) by omega]
      exact this)]
    rw [show τ' - j = τ' + 1 - (j + 1) by omega,
      show r + 1 + (j : ℤ) = r + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    split_ifs <;> omega

end Rays

/-! ### A discrete intermediate value theorem -/

/-- An integer sequence that starts `≥ 0`, ends `≤ 0` and drops by `0` or `1` per index takes the
value `0`. -/
theorem exists_eq_zero_of_steps (d : ℕ → ℤ) :
    ∀ K : ℕ, 1 ≤ K → 0 ≤ d 1 → d K ≤ 0 →
      (∀ k, 1 ≤ k → k < K → d k - 1 ≤ d (k + 1) ∧ d (k + 1) ≤ d k) →
      ∃ k, 1 ≤ k ∧ k ≤ K ∧ d k = 0
  | 0, h, _, _, _ => by omega
  | K + 1, _, h0, hK, hstep => by
    by_cases hK1 : K = 0
    · subst hK1; exact ⟨1, le_rfl, le_rfl, by simp only [zero_add] at hK; omega⟩
    by_cases hdK : d K ≤ 0
    · obtain ⟨k, h1, h2, h3⟩ := exists_eq_zero_of_steps d K (by omega) h0 hdK
        (fun k h1 h2 => hstep k h1 (by omega))
      exact ⟨k, h1, by omega, h3⟩
    · have := hstep K (by omega) (by omega)
      exact ⟨K + 1, by omega, le_rfl, by omega⟩

/-! ### Messages read at a step -/

variable {v : ℕ} {E : Finset ℤ}

theorem Mp_eq_msgP (t : ℕ) : Mp v E t = msgP (hist v E) ((t + 1) * v) := by
  rw [← run_succ_mp]; exact (run_msg v E (t + 1)).1

theorem Mm_eq_msgM (t : ℕ) : Mm v E t = msgM (hist v E) ((t + 1) * v) := by
  rw [← run_succ_mm]; exact (run_msg v E (t + 1)).2

/-- The step of the substep `(t + 1) v - k`, for `1 ≤ k ≤ (t + 1) v`, is `t - (k - 1) / v`. -/
theorem div_ray (hv : 1 ≤ v) {t k : ℕ} (hk1 : 1 ≤ k) (hkτ : k ≤ (t + 1) * v) :
    ((t + 1) * v - k) / v = t - (k - 1) / v ∧ (k - 1) / v ≤ t := by
  have hvpos : 0 < v := hv
  have hq := Nat.div_add_mod (k - 1) v
  have hr := Nat.mod_lt (k - 1) hvpos
  set q := (k - 1) / v
  set r := (k - 1) % v
  have hqt : q ≤ t := by
    by_contra hc
    have : (t + 1) * v ≤ v * q := by nlinarith
    omega
  refine ⟨?_, hqt⟩
  have h1 : (t + 1) * v - k = (v - 1 - r) + (t - q) * v := by
    have e : (t + 1) * v = (t - q) * v + v * q + v := by
      rw [show t + 1 = (t - q) + q + 1 by omega]; ring
    omega
  rw [h1, Nat.add_mul_div_right _ _ hvpos, Nat.div_eq_of_lt (by omega), zero_add]

theorem div_ray_le (hv : 1 ≤ v) {j k : ℕ} (hk : k ≤ (j + 1) * v) : (k - 1) / v ≤ j := by
  have hvpos : 0 < v := hv
  rw [Nat.div_le_iff_le_mul_add_pred hvpos]
  have : (j + 1) * v = v * j + v := by ring
  omega

/-- **Clear back-cone.** If no anyon lies in `[x - K, x)` at any of the steps `t - j, …, t` and
`K ≤ (j + 1) v`, then `m⁺` read at `x` at step `t` is `0` or more than `K`. -/
theorem Mp_eq_zero_or_lt (hv : 1 ≤ v) {t j K : ℕ} {x : ℤ} (hK : K ≤ (j + 1) * v)
    (hclear : ∀ i ≤ j, ∀ y ∈ An v E (t - i), ¬ (x - K ≤ y ∧ y < x)) :
    Mp v E t x = 0 ∨ K < Mp v E t x := by
  rw [Mp_eq_msgP]
  apply msgP_eq_zero_or_lt
  intro k hk1 hkK hkτ hmem
  unfold hist at hmem
  rw [(div_ray hv hk1 hkτ).1] at hmem
  exact hclear _ (div_ray_le hv (hkK.trans hK)) _ hmem ⟨by omega, by omega⟩

theorem Mm_eq_zero_or_lt (hv : 1 ≤ v) {t j K : ℕ} {x : ℤ} (hK : K ≤ (j + 1) * v)
    (hclear : ∀ i ≤ j, ∀ y ∈ An v E (t - i), ¬ (x < y ∧ y ≤ x + K)) :
    Mm v E t x = 0 ∨ K < Mm v E t x := by
  rw [Mm_eq_msgM]
  apply msgM_eq_zero_or_lt
  intro k hk1 hkK hkτ hmem
  unfold hist at hmem
  rw [(div_ray hv hk1 hkτ).1] at hmem
  exact hclear _ (div_ray_le hv (hkK.trans hK)) _ hmem ⟨by omega, by omega⟩

/-- **Clear ray.** If the ray points `x - i` at step `t - (i - 1) / v`, for `1 ≤ i ≤ K`, hold no
anyon, then `m⁺` read at `x` at step `t` is `0` or more than `K`. Unlike `Mp_eq_zero_or_lt`, this
allows anyons in `[x - K, x)` off the ray, such as the reader's own past positions. -/
theorem Mp_eq_zero_or_lt_of_ray (hv : 1 ≤ v) {t K : ℕ} {x : ℤ}
    (hray : ∀ i : ℕ, 1 ≤ i → i ≤ K → i ≤ (t + 1) * v → x - i ∉ An v E (t - (i - 1) / v)) :
    Mp v E t x = 0 ∨ K < Mp v E t x := by
  rw [Mp_eq_msgP]
  apply msgP_eq_zero_or_lt
  intro k hk1 hkK hkτ hmem
  unfold hist at hmem
  rw [(div_ray hv hk1 hkτ).1] at hmem
  exact hray k hk1 hkK hkτ hmem

theorem Mm_eq_zero_or_lt_of_ray (hv : 1 ≤ v) {t K : ℕ} {x : ℤ}
    (hray : ∀ i : ℕ, 1 ≤ i → i ≤ K → i ≤ (t + 1) * v → x + i ∉ An v E (t - (i - 1) / v)) :
    Mm v E t x = 0 ∨ K < Mm v E t x := by
  rw [Mm_eq_msgM]
  apply msgM_eq_zero_or_lt
  intro k hk1 hkK hkτ hmem
  unfold hist at hmem
  rw [(div_ray hv hk1 hkτ).1] at hmem
  exact hray k hk1 hkK hkτ hmem

/-- The ray outruns a track of speed at most `1`: if `Y` is right of `x` by more than `i` plus the
number of steps back, the ray point `x + i` is left of `Y`. A helper for `Mm_eq_zero_or_lt_of_ray`
with the reader's own past or a slow neighbour. -/
theorem ray_lt_of_lip {t : ℕ} {x : ℤ} {Y : ℕ → ℤ} {i : ℕ} (hv : 1 ≤ v)
    (hY : Y (t - (i - 1) / v) ≥ Y t - ((i - 1) / v : ℕ)) (hfar : x + i + ((i - 1) / v : ℕ) < Y t) :
    x + i < Y (t - (i - 1) / v) := by
  have := hv; omega

/-- **Retarded distance to an approaching world-line, from the left.** Let `Y (t - i)` be an
anyon at step `t - i` for `i ≤ j`, moving right by `0` or `1` per step (never away from `x`), with
`Y t < x`, and `x - (j + 1) v ≤ Y (t - j)`. Then `x` reads `0 < m⁺ ≤ (j + 1) v` at step `t`,
and `m⁺ ≤ (x - Y t) + j`: the distance now plus the retardation. -/
theorem Mp_pos_le_of_track (hv : 1 ≤ v) {t j : ℕ} (hj : j ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ j, Y (t - i) ∈ An v E (t - i))
    (hmono : ∀ i < j, Y (t - (i + 1)) ≤ Y (t - i) ∧ Y (t - i) ≤ Y (t - (i + 1)) + 1)
    (hlt : Y t < x) (hreach : x - ((j + 1) * v : ℕ) ≤ Y (t - j)) :
    0 < Mp v E t x ∧ Mp v E t x ≤ (j + 1) * v ∧ (Mp v E t x : ℤ) ≤ x - Y t + j := by
  have hback : ∀ i ≤ j, Y t - i ≤ Y (t - i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := (hmono i (by omega)).2
      have := ih (by omega)
      push_cast; linarith
  have hvpos : 0 < v := hv
  rw [Mp_eq_msgP]
  set K := (j + 1) * v with hKdef
  have hKτ : K ≤ (t + 1) * v := Nat.mul_le_mul_right _ (by omega)
  set d : ℕ → ℤ := fun k => x - k - Y (t - (k - 1) / v) with hd
  have hK1 : 1 ≤ K := by rw [hKdef]; nlinarith
  have hqK : (K - 1) / v = j := by
    apply le_antisymm (div_ray_le hv le_rfl)
    rw [Nat.le_div_iff_mul_le hvpos]
    have : (j + 1) * v = j * v + v := by ring
    omega
  obtain ⟨k, hk1, hkK, hk0⟩ := exists_eq_zero_of_steps d K hK1
    (by simp only [hd]; rw [show (1 - 1) / v = 0 by simp, Nat.sub_zero]; push_cast; omega)
    (by simp only [hd]; rw [hqK]; omega)
    (by
      intro k h1 h2
      simp only [hd]
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.succ_div]
      split_ifs with hdvd
      · have hi : (k - 1) / v < j := by
          have := div_ray_le hv (show k + 1 ≤ (j + 1) * v by omega)
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.succ_div] at this
          simp only [hdvd, ↓reduceIte] at this
          omega
        have := hmono _ hi
        push_cast
        constructor <;> linarith
      · simp only [add_zero]; push_cast; constructor <;> linarith)
  have hmem : x - k ∈ hist v E ((t + 1) * v - k) := by
    unfold hist
    rw [(div_ray hv hk1 (hkK.trans hKτ)).1]
    have := hY _ (div_ray_le hv hkK)
    simp only [hd] at hk0
    rwa [show x - (k : ℤ) = Y (t - (k - 1) / v) by linarith]
  have := msgP_pos_le hk1 (hkK.trans hKτ) hmem
  refine ⟨this.1, this.2.trans hkK, ?_⟩
  have hq := div_ray_le hv hkK
  have hb := hback _ hq
  simp only [hd] at hk0
  have h2 : (msgP (hist v E) ((t + 1) * v) x : ℤ) ≤ k := by exact_mod_cast this.2
  have h3 : (((k - 1) / v : ℕ) : ℤ) ≤ j := by exact_mod_cast hq
  linarith

/-- **Retarded distance to an approaching world-line, from the right.** The mirror of
`Mp_pos_le_of_track`: the track `Y` is right of `x` and moves left by `0` or `1` per step. -/
theorem Mm_pos_le_of_track (hv : 1 ≤ v) {t j : ℕ} (hj : j ≤ t) {x : ℤ} {Y : ℕ → ℤ}
    (hY : ∀ i ≤ j, Y (t - i) ∈ An v E (t - i))
    (hmono : ∀ i < j, Y (t - i) ≤ Y (t - (i + 1)) ∧ Y (t - (i + 1)) ≤ Y (t - i) + 1)
    (hlt : x < Y t) (hreach : Y (t - j) ≤ x + ((j + 1) * v : ℕ)) :
    0 < Mm v E t x ∧ Mm v E t x ≤ (j + 1) * v ∧ (Mm v E t x : ℤ) ≤ Y t - x + j := by
  have hback : ∀ i ≤ j, Y (t - i) ≤ Y t + i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := (hmono i (by omega)).2
      have := ih (by omega)
      push_cast; linarith
  have hvpos : 0 < v := hv
  rw [Mm_eq_msgM]
  set K := (j + 1) * v with hKdef
  have hKτ : K ≤ (t + 1) * v := Nat.mul_le_mul_right _ (by omega)
  set d : ℕ → ℤ := fun k => Y (t - (k - 1) / v) - x - k with hd
  have hK1 : 1 ≤ K := by rw [hKdef]; nlinarith
  have hqK : (K - 1) / v = j := by
    apply le_antisymm (div_ray_le hv le_rfl)
    rw [Nat.le_div_iff_mul_le hvpos]
    have : (j + 1) * v = j * v + v := by ring
    omega
  obtain ⟨k, hk1, hkK, hk0⟩ := exists_eq_zero_of_steps d K hK1
    (by simp only [hd]; rw [show (1 - 1) / v = 0 by simp, Nat.sub_zero]; push_cast; omega)
    (by simp only [hd]; rw [hqK]; omega)
    (by
      intro k h1 h2
      simp only [hd]
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.succ_div]
      split_ifs with hdvd
      · have hi : (k - 1) / v < j := by
          have := div_ray_le hv (show k + 1 ≤ (j + 1) * v by omega)
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.succ_div] at this
          simp only [hdvd, ↓reduceIte] at this
          omega
        have := hmono _ hi
        push_cast
        constructor <;> linarith
      · simp only [add_zero]; push_cast; constructor <;> linarith)
  have hmem : x + k ∈ hist v E ((t + 1) * v - k) := by
    unfold hist
    rw [(div_ray hv hk1 (hkK.trans hKτ)).1]
    have := hY _ (div_ray_le hv hkK)
    simp only [hd] at hk0
    rwa [show x + (k : ℤ) = Y (t - (k - 1) / v) by linarith]
  have := msgM_pos_le hk1 (hkK.trans hKτ) hmem
  refine ⟨this.1, this.2.trans hkK, ?_⟩
  have hq := div_ray_le hv hkK
  have hb := hback _ hq
  simp only [hd] at hk0
  have h2 : (msgM (hist v E) ((t + 1) * v) x : ℤ) ≤ k := by exact_mod_cast this.2
  have h3 : (((k - 1) / v : ℕ) : ℤ) ≤ j := by exact_mod_cast hq
  linarith

/-- **A leaked reading.** If the backward ray from `x` at step `t` hits nothing during the steps
`t, …, t - q`, then `x` reads `0` or `(q + 1) v` plus what the site `x - (q + 1) v` read at step
`t - q - 1`. When a world-line on the left of `x` recedes and the ray jumps over it at that step
boundary, this is `(q + 1) v` plus that anyon's own left reading. -/
theorem Mp_continue (hv : 1 ≤ v) {t q : ℕ} (hq : q + 1 ≤ t) {x : ℤ}
    (hno : ∀ i : ℕ, 1 ≤ i → i ≤ (q + 1) * v → x - i ∉ An v E (t - (i - 1) / v)) :
    Mp v E t x = if Mp v E (t - (q + 1)) (x - ((q + 1) * v : ℕ)) = 0 then 0 else
      Mp v E (t - (q + 1)) (x - ((q + 1) * v : ℕ)) + (q + 1) * v := by
  have hτ : (q + 1) * v ≤ (t + 1) * v := Nat.mul_le_mul_right _ (by omega)
  rw [Mp_eq_msgP, Mp_eq_msgP, msgP_continue ((q + 1) * v) hτ (fun i h1 h2 hmem => by
    unfold hist at hmem
    rw [(div_ray hv h1 (h2.trans hτ)).1] at hmem
    exact hno i h1 h2 hmem)]
  rw [show (t + 1) * v - (q + 1) * v = (t - (q + 1) + 1) * v by
    rw [← Nat.sub_mul]; congr 1; omega]

theorem Mm_continue (hv : 1 ≤ v) {t q : ℕ} (hq : q + 1 ≤ t) {x : ℤ}
    (hno : ∀ i : ℕ, 1 ≤ i → i ≤ (q + 1) * v → x + i ∉ An v E (t - (i - 1) / v)) :
    Mm v E t x = if Mm v E (t - (q + 1)) (x + ((q + 1) * v : ℕ)) = 0 then 0 else
      Mm v E (t - (q + 1)) (x + ((q + 1) * v : ℕ)) + (q + 1) * v := by
  have hτ : (q + 1) * v ≤ (t + 1) * v := Nat.mul_le_mul_right _ (by omega)
  rw [Mm_eq_msgM, Mm_eq_msgM, msgM_continue ((q + 1) * v) hτ (fun i h1 h2 hmem => by
    unfold hist at hmem
    rw [(div_ray hv h1 (h2.trans hτ)).1] at hmem
    exact hno i h1 h2 hmem)]
  rw [show (t + 1) * v - (q + 1) * v = (t - (q + 1) + 1) * v by
    rw [← Nat.sub_mul]; congr 1; omega]

/-! ### Decisions -/

theorem moveLF_of_lt {mp mm : ℤ → ℕ} {x : ℤ} {B : ℕ} (h1 : 0 < mp x) (h2 : mp x ≤ B)
    (h3 : mm x = 0 ∨ B < mm x) : MoveLF mp mm x :=
  ⟨by omega, by omega⟩

theorem moveRF_of_lt {mp mm : ℤ → ℕ} {x : ℤ} {B : ℕ} (h1 : 0 < mm x) (h2 : mm x ≤ B)
    (h3 : mp x = 0 ∨ B < mp x) : MoveRF mp mm x :=
  ⟨by omega, by omega⟩

/-- The displacement of an anyon by the feedback: `+1`, `-1` or `0`. -/
def dlt (mp mm : ℤ → ℕ) (x : ℤ) : ℤ :=
  if MoveRF mp mm x then 1 else if MoveLF mp mm x then -1 else 0

theorem dlt_of_moveRF {mp mm : ℤ → ℕ} {x : ℤ} (h : MoveRF mp mm x) : dlt mp mm x = 1 := by
  simp [dlt, h]

theorem dlt_of_moveLF {mp mm : ℤ → ℕ} {x : ℤ} (h : MoveLF mp mm x) : dlt mp mm x = -1 := by
  have : ¬ MoveRF mp mm x := fun h' => not_moveRF_and_moveLF ⟨h', h⟩
  simp [dlt, h, this]

/-! ### Separated anyons move independently -/

/-- **Separated anyons move independently.** If the anyons at step `t` are pairwise at distance at
least `3`, then `y` is an anyon at step `t + 1` iff it is `x + dlt x` for an anyon `x` at step `t`.
-/
theorem mem_An_succ_iff_of_sep {t : ℕ}
    (hsep : ∀ x ∈ An v E t, ∀ y ∈ An v E t, x ≠ y → 3 ≤ |x - y|) (y : ℤ) :
    y ∈ An v E (t + 1) ↔ ∃ x ∈ An v E t, y = x + dlt (Mp v E t) (Mm v E t) x := by
  have hnot : ∀ x, ¬ (MoveRF (Mp v E t) (Mm v E t) x ∧ MoveLF (Mp v E t) (Mm v E t) x) :=
    fun x => not_moveRF_and_moveLF
  have far : ∀ a ∈ An v E t, ∀ b ∈ An v E t, |a - b| ≤ 2 → a = b := by
    intro a ha b hb hab
    by_contra hne
    have := hsep a ha b hb hne
    omega
  have key := (mem_An_succ (v := v) (E := E) (t := t) (x := y))
  rw [mem_flipsF, mem_flipsF, sub_add_cancel] at key
  have rhs : (∃ x ∈ An v E t, y = x + dlt (Mp v E t) (Mm v E t) x) ↔
      (y - 1 ∈ An v E t ∧ MoveRF (Mp v E t) (Mm v E t) (y - 1)) ∨
      (y ∈ An v E t ∧ ¬ MoveRF (Mp v E t) (Mm v E t) y ∧ ¬ MoveLF (Mp v E t) (Mm v E t) y) ∨
      (y + 1 ∈ An v E t ∧ MoveLF (Mp v E t) (Mm v E t) (y + 1)) := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hr : MoveRF (Mp v E t) (Mm v E t) x
      · rw [dlt_of_moveRF hr, add_sub_cancel_right]; exact Or.inl ⟨hx, hr⟩
      · by_cases hl : MoveLF (Mp v E t) (Mm v E t) x
        · rw [dlt_of_moveLF hl, show x + -1 + 1 = x by ring]; exact Or.inr (Or.inr ⟨hx, hl⟩)
        · have h0 : dlt (Mp v E t) (Mm v E t) x = 0 := by unfold dlt; simp [hr, hl]
          rw [h0, add_zero]; exact Or.inr (Or.inl ⟨hx, hr, hl⟩)
    · rintro (⟨hx, hr⟩ | ⟨hx, hr, hl⟩ | ⟨hx, hl⟩)
      · exact ⟨y - 1, hx, by rw [dlt_of_moveRF hr]; ring⟩
      · exact ⟨y, hx, by unfold dlt; simp [hr, hl]⟩
      · exact ⟨y + 1, hx, by rw [dlt_of_moveLF hl]; ring⟩
  rw [rhs, key]
  have n1 : y - 1 ∈ An v E t → y ∉ An v E t := fun h h' => by
    have := far _ h _ h' (by rw [abs_le]; omega); omega
  have n2 : y ∈ An v E t → y + 1 ∉ An v E t := fun h h' => by
    have := far _ h _ h' (by rw [abs_le]; omega); omega
  have n3 : y - 1 ∈ An v E t → y + 1 ∉ An v E t := fun h h' => by
    have := far _ h _ h' (by rw [abs_le]; omega); omega
  have := hnot y
  clear key rhs far hnot hsep
  generalize (y - 1 ∈ An v E t) = a at n1 n2 n3 this ⊢
  generalize (y ∈ An v E t) = b at n1 n2 n3 this ⊢
  generalize (y + 1 ∈ An v E t) = c at n1 n2 n3 this ⊢
  generalize (MoveRF (Mp v E t) (Mm v E t) (y - 1)) = r1 at n1 n2 n3 this ⊢
  generalize (MoveRF (Mp v E t) (Mm v E t) y) = r2 at n1 n2 n3 this ⊢
  generalize (MoveLF (Mp v E t) (Mm v E t) y) = l2 at n1 n2 n3 this ⊢
  generalize (MoveLF (Mp v E t) (Mm v E t) (y + 1)) = l3 at n1 n2 n3 this ⊢
  tauto


/-! ### A clean step of a linearly moving configuration -/

/-- **The decision of a right-moving anyon in a linear history.** Over the last `L` steps the anyons
were `z k - d k * q` (`q` steps back), with `d k = ± 1`. The anyon at `z i` has an anyon `n` on its
right that moves left, at distance `D`, with `D + j ≤ (j + 1) v` for some `j ≤ L`. Every anyon on
its left is at distance more than `B + (B - 1) / v`, where `B = D + j`. Then the anyon at `z i`
moves right, whichever way it moved before. Anyons between `z i` and `n` are allowed. -/
theorem moveRF_of_linear (hv : 1 ≤ v) {t L M : ℕ} {z d : ℕ → ℤ}
    (hhist : ∀ q ≤ L, q ≤ t → An v E (t - q) = (range M).image (fun k => z k - d k * q))
    (hd : ∀ k < M, d k = 1 ∨ d k = -1)
    {i n : ℕ} (hn : n < M) (hdn : d n = -1) (hlt : z i < z n)
    {j : ℕ} (hjL : j ≤ L) (hjt : j ≤ t) (hreach : z n - z i + j ≤ ((j + 1) * v : ℕ))
    (hBL : ((z n - z i).toNat + j - 1) / v ≤ L)
    (hfar : ∀ k < M, z k < z i →
      z k + ((z n - z i).toNat + j : ℕ) + (((z n - z i).toNat + j - 1) / v : ℕ) < z i) :
    MoveRF (Mp v E t) (Mm v E t) (z i) := by
  set D := (z n - z i).toNat with hD
  have hDz : (D : ℤ) = z n - z i := by rw [hD]; omega
  set B := D + j with hB
  -- the near side: the track of `n`
  set Y : ℕ → ℤ := fun s => z n + ((t - s : ℕ) : ℤ) with hY
  have hYq : ∀ q ≤ t, Y (t - q) = z n + q := by
    intro q hq; simp only [hY]; congr 2; omega
  have hYt : Y t = z n := by simp [hY]
  have hnear := Mm_pos_le_of_track (E := E) hv hjt (x := z i) (Y := Y)
    (fun q hq => by
      rw [hYq q (hq.trans hjt), hhist q (hq.trans hjL) (hq.trans hjt), mem_image]
      exact ⟨n, mem_range.2 hn, by rw [hdn]; ring⟩)
    (fun q hq => by
      rw [hYq q (by omega), hYq (q + 1) (by omega)]; push_cast; constructor <;> linarith)
    (by rw [hYt]; exact hlt)
    (by rw [hYq j hjt]; linarith)
  rw [hYt] at hnear
  obtain ⟨hpos, -, hle⟩ := hnear
  have hleB : Mm v E t (z i) ≤ B := by
    have : (Mm v E t (z i) : ℤ) ≤ B := by push_cast [hB]; rw [hDz]; linarith
    exact_mod_cast this
  -- the far side: a clear ray
  have hfarray := Mp_eq_zero_or_lt_of_ray (E := E) hv (t := t) (K := B) (x := z i)
    (fun i' h1 h2 h3 hmem => by
      have hq : (i' - 1) / v ≤ (B - 1) / v := Nat.div_le_div_right (by omega)
      have hqi : (i' - 1) / v < i' := by
        have := Nat.div_le_self (i' - 1) v; omega
      rw [hhist _ (hq.trans hBL) (by
        have := (div_ray hv h1 h3).2; exact this), mem_image] at hmem
      obtain ⟨k, hk, hkx⟩ := hmem
      rw [mem_range] at hk
      have hqi' : (((i' - 1) / v : ℕ) : ℤ) < i' := by exact_mod_cast hqi
      have hq' : (((i' - 1) / v : ℕ) : ℤ) ≤ (((B - 1) / v : ℕ) : ℤ) := by exact_mod_cast hq
      have hi'B : (i' : ℤ) ≤ B := by exact_mod_cast h2
      have hq0 : (0 : ℤ) ≤ (((i' - 1) / v : ℕ) : ℤ) := by positivity
      by_cases hki : z k < z i
      · have := hfar k hk hki
        rcases hd k hk with h | h <;> rw [h] at hkx <;> linarith
      · rcases hd k hk with h | h <;> rw [h] at hkx <;> linarith)
  exact moveRF_of_lt hpos hleB hfarray

/-- **The decision of a left-moving anyon in a linear history**: the mirror of
`moveRF_of_linear`. -/
theorem moveLF_of_linear (hv : 1 ≤ v) {t L M : ℕ} {z d : ℕ → ℤ}
    (hhist : ∀ q ≤ L, q ≤ t → An v E (t - q) = (range M).image (fun k => z k - d k * q))
    (hd : ∀ k < M, d k = 1 ∨ d k = -1)
    {i n : ℕ} (hn : n < M) (hdn : d n = 1) (hlt : z n < z i)
    {j : ℕ} (hjL : j ≤ L) (hjt : j ≤ t) (hreach : z i - z n + j ≤ ((j + 1) * v : ℕ))
    (hBL : ((z i - z n).toNat + j - 1) / v ≤ L)
    (hfar : ∀ k < M, z i < z k →
      z i + ((z i - z n).toNat + j : ℕ) + (((z i - z n).toNat + j - 1) / v : ℕ) < z k) :
    MoveLF (Mp v E t) (Mm v E t) (z i) := by
  set D := (z i - z n).toNat with hD
  have hDz : (D : ℤ) = z i - z n := by rw [hD]; omega
  set B := D + j with hB
  set Y : ℕ → ℤ := fun s => z n - ((t - s : ℕ) : ℤ) with hY
  have hYq : ∀ q ≤ t, Y (t - q) = z n - q := by
    intro q hq; simp only [hY]; congr 2; omega
  have hYt : Y t = z n := by simp [hY]
  have hnear := Mp_pos_le_of_track (E := E) hv hjt (x := z i) (Y := Y)
    (fun q hq => by
      rw [hYq q (hq.trans hjt), hhist q (hq.trans hjL) (hq.trans hjt), mem_image]
      exact ⟨n, mem_range.2 hn, by rw [hdn]; ring⟩)
    (fun q hq => by
      rw [hYq q (by omega), hYq (q + 1) (by omega)]; push_cast; constructor <;> linarith)
    (by rw [hYt]; exact hlt)
    (by rw [hYq j hjt]; linarith)
  rw [hYt] at hnear
  obtain ⟨hpos, -, hle⟩ := hnear
  have hleB : Mp v E t (z i) ≤ B := by
    have : (Mp v E t (z i) : ℤ) ≤ B := by push_cast [hB]; rw [hDz]; linarith
    exact_mod_cast this
  have hfarray := Mm_eq_zero_or_lt_of_ray (E := E) hv (t := t) (K := B) (x := z i)
    (fun i' h1 h2 h3 hmem => by
      have hq : (i' - 1) / v ≤ (B - 1) / v := Nat.div_le_div_right (by omega)
      have hqi : (i' - 1) / v < i' := by
        have := Nat.div_le_self (i' - 1) v; omega
      rw [hhist _ (hq.trans hBL) (by
        have := (div_ray hv h1 h3).2; exact this), mem_image] at hmem
      obtain ⟨k, hk, hkx⟩ := hmem
      rw [mem_range] at hk
      have hqi' : (((i' - 1) / v : ℕ) : ℤ) < i' := by exact_mod_cast hqi
      have hq' : (((i' - 1) / v : ℕ) : ℤ) ≤ (((B - 1) / v : ℕ) : ℤ) := by exact_mod_cast hq
      have hi'B : (i' : ℤ) ≤ B := by exact_mod_cast h2
      have hq0 : (0 : ℤ) ≤ (((i' - 1) / v : ℕ) : ℤ) := by positivity
      by_cases hki : z i < z k
      · have := hfar k hk hki
        rcases hd k hk with h | h <;> rw [h] at hkx <;> linarith
      · rcases hd k hk with h | h <;> rw [h] at hkx <;> linarith)
  exact moveLF_of_lt hpos hleB hfarray

/-- **One step of an indexed configuration.** If the anyons at step `t` are `z 0, …, z (M - 1)`,
pairwise at distance at least `3`, and anyon `i` moves by `δ i`, the anyons at step `t + 1` are the
`z i + δ i`. -/
theorem An_succ_eq_image {t M : ℕ} {z δ : ℕ → ℤ} (hA : An v E t = (range M).image z)
    (hsep : ∀ i < M, ∀ j < M, i ≠ j → 3 ≤ |z i - z j|)
    (hδ : ∀ i < M, dlt (Mp v E t) (Mm v E t) (z i) = δ i) :
    An v E (t + 1) = (range M).image (fun i => z i + δ i) := by
  have hsep' : ∀ x ∈ An v E t, ∀ y ∈ An v E t, x ≠ y → 3 ≤ |x - y| := by
    intro x hx y hy hxy
    rw [hA, mem_image] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    rw [mem_range] at hi hj
    exact hsep i hi j hj (fun h => hxy (h ▸ rfl))
  ext y
  rw [mem_An_succ_iff_of_sep hsep', mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hA, mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, hi, by rw [hδ i (mem_range.1 hi)]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨z i, by rw [hA]; exact mem_image_of_mem z hi, by rw [hδ i (mem_range.1 hi)]⟩

/-- A certificate that anyon `i` of a linear history moves in its direction `d i`: an approaching
anyon `n` on that side, and a clear far side (the hypotheses of `moveRF_of_linear` and
`moveLF_of_linear`). -/
def LinCert (v t L M : ℕ) (z d : ℕ → ℤ) (i : ℕ) : Prop :=
  (d i = 1 ∧ ∃ n < M, d n = -1 ∧ z i < z n ∧ ∃ j ≤ L, j ≤ t ∧
      z n - z i + j ≤ ((j + 1) * v : ℕ) ∧ ((z n - z i).toNat + j - 1) / v ≤ L ∧
      ∀ k < M, z k < z i →
        z k + ((z n - z i).toNat + j : ℕ) + (((z n - z i).toNat + j - 1) / v : ℕ) < z i) ∨
  (d i = -1 ∧ ∃ n < M, d n = 1 ∧ z n < z i ∧ ∃ j ≤ L, j ≤ t ∧
      z i - z n + j ≤ ((j + 1) * v : ℕ) ∧ ((z i - z n).toNat + j - 1) / v ≤ L ∧
      ∀ k < M, z i < z k →
        z i + ((z i - z n).toNat + j : ℕ) + (((z i - z n).toNat + j - 1) / v : ℕ) < z k)

/-- **A clean step.** In a linear history over the last `L` steps, if every anyon has a certificate
and the anyons are pairwise at distance at least `3`, each anyon moves one site in its direction. -/
theorem linear_step (hv : 1 ≤ v) {t L M : ℕ} {z d : ℕ → ℤ}
    (hhist : ∀ q ≤ L, q ≤ t → An v E (t - q) = (range M).image (fun k => z k - d k * q))
    (hd : ∀ k < M, d k = 1 ∨ d k = -1)
    (hsep : ∀ i < M, ∀ j < M, i ≠ j → 3 ≤ |z i - z j|)
    (hcert : ∀ i < M, LinCert v t L M z d i) :
    An v E (t + 1) = (range M).image (fun k => z k + d k) := by
  have h0 : An v E t = (range M).image z := by
    have := hhist 0 (Nat.zero_le _) (Nat.zero_le _)
    simpa using this
  apply An_succ_eq_image h0 hsep
  intro i hi
  rcases hcert i hi with ⟨hdi, n, hn, hdn, hlt, j, hjL, hjt, hreach, hBL, hfar⟩ |
      ⟨hdi, n, hn, hdn, hlt, j, hjL, hjt, hreach, hBL, hfar⟩
  · rw [hdi]; exact dlt_of_moveRF
      (moveRF_of_linear hv hhist hd hn hdn hlt hjL hjt hreach hBL hfar)
  · rw [hdi]; exact dlt_of_moveLF
      (moveLF_of_linear hv hhist hd hn hdn hlt hjL hjt hreach hBL hfar)

/-- **Clean evolution.** If the history is linear over the `L` steps before `t₀`, and at every
`s < T` the configuration `z + s d` is separated and certified, then the anyons at step `t₀ + s` are
`z k + s d k` for all `s ≤ T`. -/
theorem linear_iter (hv : 1 ≤ v) {t₀ L M T : ℕ} {z d : ℕ → ℤ}
    (hhist : ∀ q ≤ L, q ≤ t₀ → An v E (t₀ - q) = (range M).image (fun k => z k - d k * q))
    (hd : ∀ k < M, d k = 1 ∨ d k = -1)
    (hsep : ∀ s < T, ∀ i < M, ∀ j < M, i ≠ j → 3 ≤ |(z i + d i * s) - (z j + d j * s)|)
    (hcert : ∀ s < T, ∀ i < M, LinCert v (t₀ + s) L M (fun k => z k + d k * s) d i) :
    ∀ s ≤ T, ∀ q ≤ L, q ≤ t₀ + s →
      An v E (t₀ + s - q) = (range M).image (fun k => z k + d k * s - d k * q) := by
  intro s hs
  induction s with
  | zero =>
    intro q hq hqt
    simpa using hhist q hq (by omega)
  | succ s ih =>
    have ih' := ih (by omega)
    have hstep := linear_step (E := E) hv (t := t₀ + s) (L := L) (M := M)
      (z := fun k => z k + d k * s) (d := d) (fun q hq hqt => ih' q hq hqt) hd
      (hsep s (by omega)) (hcert s (by omega))
    intro q hq hqt
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [show t₀ + (s + 1) - 0 = t₀ + s + 1 by omega, hstep]
      apply Finset.image_congr
      intro k _
      simp only; push_cast; ring
    · rw [show t₀ + (s + 1) - q = t₀ + s - (q - 1) by omega, ih' (q - 1) (by omega) (by omega)]
      apply Finset.image_congr
      intro k _
      simp only; push_cast [Nat.cast_sub (show 1 ≤ q by omega)]; ring

end LakeFin
