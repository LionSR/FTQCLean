/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteV

/-!
# Leaks: when a backward ray jumps over a receding world-line

In Lake's decoder at speed `v` (E. Lake, arXiv:2506.03266v4, Definition 3.1), the reading of an
anyon at `x` at step `t` is the first hit of a backward light ray. Its point at distance `i ≥ 1`
lies at step `t - (i - 1) / v` (`LakeFin.div_ray`). This file is pure arithmetic about such a ray
and a world-line `Y` that moves by at most one site per step (`LakeFin.Leak.Lip`), on the right of
`x`. The left side is the mirror image (`x ↦ -x`, `Y ↦ -Y`).

## Main results

* `LakeFin.Leak.misses_of_leak`, `LakeFin.Leak.leak_of_misses`, **exactly when the ray jumps over
  the world-line**: the ray from `x` misses `Y` iff, at some step boundary `q`,
  `Y (t - q) = x + (q + 1) v + 1` and `Y (t - q - 1) = Y (t - q) - 1`. That is, `Y` moved right
  (away from `x`) between steps `t - q - 1` and `t - q`, exactly when the ray passed. Then
  `LakeFin.Mm_continue` makes `x` read the leaked value.
* `LakeFin.Leak.leak_unique`: for `v ≥ 2`, a reading has at most one leak block.
* `LakeFin.Leak.chain_length_le`, **leak chains are short**: if the delays `δ_k = u_k + 1` of a
  ping-pong chain satisfy `u_{k+1} (v + 1) = u_k (v - 1)`, then either `u₀ = 0` (the lock at
  gap `v + 1`) or `((v + 1) / 2)^m ≤ u₀` after `m` links.
* `LakeFin.Leak.leak_spacing`, **leaks are rare unless the reader moves in lockstep**: suppose two
  readings, at steps `t₁ ≤ t₂`, leak through points `s₁, s₂` of a world-line receding at unit speed
  between them. Then either the reader moved right at every step from `t₁` to `t₂`, or
  `2 (t₂ - t₁) ≥ v + 1`. `LakeFin.Leak.leak_identity` is the identity behind it, without the
  unit-speed assumption.
-/

namespace LakeFin.Leak

variable {v t : ℕ} {x : ℤ} {Y : ℕ → ℤ}

/-- The world-line `Y` moves by at most one site per step over the steps `t - Q, …, t`. -/
def Lip (t Q : ℕ) (Y : ℕ → ℤ) : Prop := ∀ b < Q, |Y (t - (b + 1)) - Y (t - b)| ≤ 1

theorem Lip.bound {Q : ℕ} (h : Lip t Q Y) {b : ℕ} :
    ∀ c, b ≤ c → c ≤ Q → |Y (t - c) - Y (t - b)| ≤ (c : ℤ) - b := by
  intro c hbc hcQ
  induction c, hbc using Nat.le_induction with
  | base => simp
  | succ c hbc ih =>
    have h1 := h c (by omega)
    have h2 := ih (by omega)
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem block_bounds (hv : 1 ≤ v) {i : ℕ} (hi : 1 ≤ i) :
    (i - 1) / v * v + 1 ≤ i ∧ i ≤ ((i - 1) / v + 1) * v := by
  have hvpos : 0 < v := hv
  have h1 := Nat.div_add_mod (i - 1) v
  have h2 := Nat.mod_lt (i - 1) hvpos
  set a := (i - 1) / v
  have e1 : a * v = v * a := mul_comm _ _
  have e2 : (a + 1) * v = v * a + v := by ring
  constructor <;> omega

/-- **Before the leak block the ray is short of the world-line**: if `Y (t - q)` is beyond the end
`x + (q + 1) v` of block `q`, the ray hits nothing of `Y` in blocks `0, …, q`. -/
theorem lt_of_far (hv : 1 ≤ v) {q : ℕ} (hL : Lip t q Y) (hfar : x + (q + 1) * v + 1 ≤ Y (t - q)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ (q + 1) * v → x + i < Y (t - (i - 1) / v) := by
  intro i hi1 hi2
  obtain ⟨hb1, hb2⟩ := block_bounds hv hi1
  set b := (i - 1) / v
  have hbq : b ≤ q := by
    by_contra hc
    push Not at hc
    have : (q + 1) * v ≤ b * v := Nat.mul_le_mul_right _ hc
    omega
  have h1 := hL.bound q hbq le_rfl
  rw [abs_le] at h1
  have h3 : ((b : ℤ) + 1) * v + (q - b) ≤ ((q : ℤ) + 1) * v := by
    have : ((q : ℤ) - b) * 1 ≤ ((q : ℤ) - b) * v := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast hv)
      have : (b : ℤ) ≤ q := by exact_mod_cast hbq
      linarith
    linarith
  have h4 : (i : ℤ) ≤ ((b : ℤ) + 1) * v := by exact_mod_cast hb2
  linarith [h1.1]

/-- **After the leak block the ray is past the world-line**: if `Y (t - (q + 1)) = x + (q + 1) v`,
the ray hits nothing of `Y` in blocks `q + 1, …, Q`. -/
theorem gt_of_past (hv : 1 ≤ v) {q Q : ℕ} (hL : Lip t Q Y)
    (hpast : Y (t - (q + 1)) = x + (q + 1) * v) :
    ∀ i : ℕ, (q + 1) * v < i → i ≤ (Q + 1) * v → Y (t - (i - 1) / v) < x + i := by
  intro i hi1 hi2
  obtain ⟨hb1, hb2⟩ := block_bounds hv (show 1 ≤ i by
    have : 0 < (q + 1) * v := Nat.mul_pos (by omega) hv
    omega)
  set b := (i - 1) / v
  have hqb : q + 1 ≤ b := by
    by_contra hc
    push Not at hc
    have : (b + 1) * v ≤ (q + 1) * v := Nat.mul_le_mul_right _ (by omega)
    omega
  have hbQ : b ≤ Q := by
    by_contra hc
    push Not at hc
    have : (Q + 1) * v ≤ b * v := Nat.mul_le_mul_right _ hc
    omega
  have h1 := hL.bound (b := q + 1) b hqb hbQ
  rw [abs_le] at h1
  have h3 : ((q : ℤ) + 1) * v + (b - (q + 1)) ≤ (b : ℤ) * v := by
    have : ((b : ℤ) - (q + 1)) * 1 ≤ ((b : ℤ) - (q + 1)) * v := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast hv)
      have : ((q : ℤ) + 1) ≤ b := by exact_mod_cast hqb
      linarith
    linarith
  have h4 : (b : ℤ) * v + 1 ≤ i := by exact_mod_cast hb1
  push_cast at h1
  linarith [h1.2]

/-- **A leak makes the ray miss the world-line.** -/
theorem misses_of_leak (hv : 1 ≤ v) {q Q : ℕ} (hL : Lip t Q Y) (hqQ : q + 1 ≤ Q)
    (h1 : Y (t - q) = x + (q + 1) * v + 1) (h2 : Y (t - (q + 1)) = Y (t - q) - 1) :
    ∀ i : ℕ, 1 ≤ i → i ≤ (Q + 1) * v → x + i ≠ Y (t - (i - 1) / v) := by
  intro i hi1 hi2 heq
  by_cases hiq : i ≤ (q + 1) * v
  · have := lt_of_far hv (fun b hb => hL b (by omega)) (le_of_eq h1.symm) i hi1 hiq
    linarith
  · have := gt_of_past hv hL (by rw [h2, h1]; ring) i (by omega) hi2
    linarith

/-- **A ray that misses the world-line has leaked**: if the ray from `x` starts short of `Y`, ends
past it at block `Q`, and never hits it, then there is a block boundary `q < Q` at which `Y`
moved away from `x` exactly when the ray passed. -/
theorem leak_of_misses (hv : 1 ≤ v) {Q : ℕ} (hL : Lip t Q Y) (h0 : x < Y t)
    (hend : Y (t - Q) ≤ x + (Q + 1) * v)
    (hmiss : ∀ i : ℕ, 1 ≤ i → i ≤ (Q + 1) * v → x + i ≠ Y (t - (i - 1) / v)) :
    ∃ q < Q, Y (t - q) = x + (q + 1) * v + 1 ∧ Y (t - (q + 1)) = Y (t - q) - 1 := by
  classical
  have hvpos : 0 < v := hv
  set φ : ℕ → ℤ := fun i => Y (t - (i - 1) / v) - x - i with hφ
  have hK : 1 ≤ (Q + 1) * v := Nat.mul_pos (by omega) hv
  have hφne : ∀ i, 1 ≤ i → i ≤ (Q + 1) * v → φ i ≠ 0 := fun i h1 h2 h => by
    apply hmiss i h1 h2; simp only [hφ] at h; linarith
  have hlast : φ ((Q + 1) * v) < 0 := by
    have hq : ((Q + 1) * v - 1) / v = Q := by
      apply le_antisymm
      · rw [Nat.div_le_iff_le_mul_add_pred hvpos]
        have : (Q + 1) * v = v * Q + v := by ring
        omega
      · rw [Nat.le_div_iff_mul_le hvpos]
        have : (Q + 1) * v = Q * v + v := by ring
        omega
    have := hφne _ hK le_rfl
    simp only [hφ, hq] at this ⊢
    push_cast at this hend ⊢
    omega
  have hex : ∃ i, 1 ≤ i ∧ i ≤ (Q + 1) * v ∧ φ i < 0 := ⟨_, hK, le_rfl, hlast⟩
  obtain ⟨i₀, ⟨hi1, hi2, hi3⟩, hmin⟩ : ∃ i₀, (1 ≤ i₀ ∧ i₀ ≤ (Q + 1) * v ∧ φ i₀ < 0) ∧
      ∀ m < i₀, ¬ (1 ≤ m ∧ m ≤ (Q + 1) * v ∧ φ m < 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hfirst : 1 < i₀ := by
    by_contra hc
    have h1 : i₀ = 1 := by omega
    subst h1
    simp only [hφ, Nat.sub_self, Nat.zero_div, Nat.sub_zero, Nat.cast_one] at hi3
    linarith
  set j := i₀ - 1 with hjdef
  have hj1 : 1 ≤ j := by omega
  have hprev : 0 < φ j := by
    have hnot := hmin j (by omega)
    have := hφne j hj1 (by omega)
    by_contra hc
    exact hnot ⟨hj1, by omega, lt_of_le_of_ne (not_lt.1 hc) this⟩
  have hi0 : i₀ = j + 1 := by omega
  have hcur : φ (j + 1) < 0 := hi0 ▸ hi3
  by_cases hdvd : v ∣ j
  · obtain ⟨c, hc⟩ := hdvd
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc; omega
      · exact h
    set q := c - 1 with hqdef
    have hjq : j = (q + 1) * v := by rw [hc, mul_comm]; congr 1; omega
    have hd1 : (j - 1) / v = q := by
      apply Nat.div_eq_of_lt_le
      · rw [hjq]; have : (q + 1) * v = q * v + v := by ring
        omega
      · rw [hjq]; omega
    have hd2 : (j + 1 - 1) / v = q + 1 := by
      rw [Nat.add_sub_cancel, hjq, Nat.mul_div_cancel _ hvpos]
    have hqQ : q < Q := by
      by_contra hc'
      push Not at hc'
      have : (Q + 1) * v ≤ (q + 1) * v := Nat.mul_le_mul_right _ (by omega)
      omega
    have hl := hL q hqQ
    rw [abs_le] at hl
    simp only [hφ, hd1, hd2] at hprev hcur
    have hjz : ((j : ℤ)) = ((q : ℤ) + 1) * v := by exact_mod_cast hjq
    push_cast at hcur hprev
    refine ⟨q, hqQ, ?_, ?_⟩
    · linarith [hl.1, hl.2]
    · linarith [hl.1, hl.2]
  · have hd : (j + 1 - 1) / v = (j - 1) / v := by
      rw [Nat.add_sub_cancel, show j = (j - 1) + 1 by omega, Nat.succ_div_of_not_dvd
        (by rwa [show j - 1 + 1 = j by omega]), Nat.add_sub_cancel]
    simp only [hφ, hd] at hprev hcur
    push_cast at hcur hprev
    linarith

/-- **One leak block per reading** when `v ≥ 2`. -/
theorem leak_unique (hv : 2 ≤ v) {Q : ℕ} (hL : Lip t Q Y) {q q' : ℕ} (hq : q ≤ Q) (hq' : q' ≤ Q)
    (h : Y (t - q) = x + (q + 1) * v + 1) (h' : Y (t - q') = x + (q' + 1) * v + 1) : q = q' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hb := hL.bound q' hlt.le hq'
    rw [h, h', abs_le] at hb
    have : ((q' : ℤ) - q) * 2 ≤ ((q' : ℤ) - q) * v := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast hv)
      have : (q : ℤ) < q' := by exact_mod_cast hlt
      linarith
    have : (q : ℤ) < q' := by exact_mod_cast hlt
    nlinarith [hb.1, hb.2]
  · have hb := hL.bound q hlt.le hq
    rw [h, h', abs_le] at hb
    have : ((q : ℤ) - q') * 2 ≤ ((q : ℤ) - q') * v := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast hv)
      have : (q' : ℤ) < q := by exact_mod_cast hlt
      linarith
    have : (q' : ℤ) < q := by exact_mod_cast hlt
    nlinarith [hb.1, hb.2]

/-- **The leak identity.** Suppose a reader at `X t₁` (step `t₁`) and at `X t₂` (step `t₂`) leaks
through the points `s₁ = t₁ - q₁` and `s₂ = t₂ - q₂` of `Y`. Then
`(Y s₂ - Y s₁) - (X t₂ - X t₁) = ((t₂ - s₂) - (t₁ - s₁)) v`. -/
theorem leak_identity {X : ℕ → ℤ} {t₁ t₂ q₁ q₂ : ℕ}
    (h₁ : Y (t₁ - q₁) = X t₁ + (q₁ + 1) * v + 1) (h₂ : Y (t₂ - q₂) = X t₂ + (q₂ + 1) * v + 1) :
    (Y (t₂ - q₂) - Y (t₁ - q₁)) - (X t₂ - X t₁) = ((q₂ : ℤ) - q₁) * v := by
  rw [h₁, h₂]; ring

/-- **Leaks are rare unless the reader moves in lockstep.** Suppose two readings, at steps
`t₁` and `t₂`, of a reader moving at most one site per step, leak through points `s₁ = t₁ - q₁ ≤ t₁`
and `s₂ = t₂ - q₂ ≤ t₂` of a world-line receding at unit speed between them
(`Y s₂ - Y s₁ = s₂ - s₁`). Then either the reader moved right at every step
(`X t₂ - X t₁ = t₂ - t₁`), or the readings are at least `(v + 1) / 2` steps apart. -/
theorem leak_spacing {X : ℕ → ℤ} {t₁ t₂ q₁ q₂ : ℕ} (hq₁ : q₁ ≤ t₁) (hq₂ : q₂ ≤ t₂)
    (hX : |X t₂ - X t₁| ≤ (t₂ : ℤ) - t₁)
    (hY : Y (t₂ - q₂) - Y (t₁ - q₁) = ((t₂ - q₂ : ℕ) : ℤ) - (t₁ - q₁ : ℕ))
    (h₁ : Y (t₁ - q₁) = X t₁ + (q₁ + 1) * v + 1) (h₂ : Y (t₂ - q₂) = X t₂ + (q₂ + 1) * v + 1) :
    X t₂ - X t₁ = (t₂ : ℤ) - t₁ ∨ (v : ℤ) + 1 ≤ 2 * ((t₂ : ℤ) - t₁) := by
  have hid := leak_identity h₁ h₂
  rw [hY] at hid
  push_cast [Nat.cast_sub hq₁, Nat.cast_sub hq₂] at hid
  -- (t₂ - t₁) - (X t₂ - X t₁) = (v + 1) (q₂ - q₁)
  have key : ((t₂ : ℤ) - t₁) - (X t₂ - X t₁) = ((v : ℤ) + 1) * ((q₂ : ℤ) - q₁) := by linarith
  rw [abs_le] at hX
  rcases lt_trichotomy (q₂ : ℤ) q₁ with hlt | heq | hgt
  · have : ((v : ℤ) + 1) * ((q₂ : ℤ) - q₁) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith [hX.2]
  · left; rw [heq, sub_self, mul_zero] at key; linarith
  · right
    have h1 : ((v : ℤ) + 1) * 1 ≤ ((v : ℤ) + 1) * ((q₂ : ℤ) - q₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hX.1]


/-! ### The left side, by reflection -/

theorem Lip.neg {Q : ℕ} (h : Lip t Q Y) : Lip t Q (fun s => -Y s) := fun b hb => by
  have := h b hb
  rw [show -Y (t - (b + 1)) - -Y (t - b) = -(Y (t - (b + 1)) - Y (t - b)) by ring, abs_neg]
  exact this

/-- `lt_of_far` for a world-line on the left of the reader `y`. -/
theorem gt_of_far_left (hv : 1 ≤ v) {y : ℤ} {X : ℕ → ℤ} {q : ℕ} (hL : Lip t q X)
    (hfar : X (t - q) + (q + 1) * v + 1 ≤ y) :
    ∀ i : ℕ, 1 ≤ i → i ≤ (q + 1) * v → X (t - (i - 1) / v) < y - i := by
  intro i h1 h2
  have := lt_of_far (x := -y) (Y := fun s => -X s) hv hL.neg (by linarith) i h1 h2
  linarith

/-- `leak_of_misses` for a world-line on the left of the reader `y`. -/
theorem leak_of_misses_left (hv : 1 ≤ v) {y : ℤ} {X : ℕ → ℤ} {Q : ℕ} (hL : Lip t Q X)
    (h0 : X t < y) (hend : y - (Q + 1) * v ≤ X (t - Q))
    (hmiss : ∀ i : ℕ, 1 ≤ i → i ≤ (Q + 1) * v → y - i ≠ X (t - (i - 1) / v)) :
    ∃ q < Q, X (t - q) = y - (q + 1) * v - 1 ∧ X (t - (q + 1)) = X (t - q) + 1 := by
  obtain ⟨q, hq, h1, h2⟩ := leak_of_misses (x := -y) (Y := fun s => -X s) hv hL.neg
    (by linarith) (by linarith)
    (fun i h1 h2 h => hmiss i h1 h2 (by linarith))
  exact ⟨q, hq, by linarith, by linarith⟩


/-! ### Leak chains are short -/

theorem chain_mul {v : ℕ} {u : ℕ → ℕ} :
    ∀ {m : ℕ}, (∀ k < m, u (k + 1) * (v + 1) = u k * (v - 1)) →
      u m * (v + 1) ^ m = u 0 * (v - 1) ^ m
  | 0, _ => by simp
  | m + 1, h => by
    have ih := chain_mul (m := m) fun k hk => h k (by omega)
    have hm := h m (by omega)
    calc u (m + 1) * (v + 1) ^ (m + 1) = (u (m + 1) * (v + 1)) * (v + 1) ^ m := by ring
      _ = (u m * (v - 1)) * (v + 1) ^ m := by rw [hm]
      _ = (u m * (v + 1) ^ m) * (v - 1) := by ring
      _ = u 0 * (v - 1) ^ (m + 1) := by rw [ih]; ring

/-- **A leak chain is short.** Suppose consecutive delays `δ_k = u_k + 1` of a ping-pong leak
chain satisfy `u_{k+1} (v + 1) = u_k (v - 1)` for `m` links (from the two leak equations of each
link). Then either `u₀ = 0`, the lock at gap `v + 1`, or `u₀` is divisible by `d^m` with
`d = (v + 1) / gcd(v + 1, v - 1) ≥ (v + 1) / 2`. So the chain has at most
`log u₀ / log ((v + 1) / 2)` links. -/
theorem chain_dvd {v : ℕ} {u : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < m, u (k + 1) * (v + 1) = u k * (v - 1)) :
    ((v + 1) / Nat.gcd (v + 1) (v - 1)) ^ m ∣ u 0 := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd (v + 1) (v - 1) := ⟨_, rfl⟩
  rw [← hgdef]
  have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨d, hd⟩ : g ∣ v + 1 := hgdef ▸ Nat.gcd_dvd_left (v + 1) (v - 1)
  obtain ⟨e, he⟩ : g ∣ v - 1 := hgdef ▸ Nat.gcd_dvd_right (v + 1) (v - 1)
  have hdiv : (v + 1) / g = d := by rw [hd, Nat.mul_div_cancel_left _ hg]
  have hcop : Nat.Coprime d e := by
    have := Nat.coprime_div_gcd_div_gcd (m := v + 1) (n := v - 1) (hgdef ▸ hg)
    rwa [← hgdef, hdiv, show (v - 1) / g = e by rw [he, Nat.mul_div_cancel_left _ hg]] at this
  rw [hdiv]
  have key := chain_mul h
  rw [hd, he, mul_pow, mul_pow] at key
  have hgm : 0 < g ^ m := pow_pos hg m
  have key' : u m * d ^ m = u 0 * e ^ m := by
    have : (u m * d ^ m) * g ^ m = (u 0 * e ^ m) * g ^ m := by
      calc (u m * d ^ m) * g ^ m = u m * (g ^ m * d ^ m) := by ring
        _ = u 0 * (g ^ m * e ^ m) := key
        _ = (u 0 * e ^ m) * g ^ m := by ring
    exact Nat.eq_of_mul_eq_mul_right hgm this
  have : d ^ m ∣ u 0 * e ^ m := ⟨u m, by rw [← key', mul_comm]⟩
  exact (Nat.Coprime.pow m m hcop).dvd_of_dvd_mul_right this

/-- The number of links: if `u₀ > 0`, then `((v + 1) / 2) ^ m ≤ u₀`. -/
theorem chain_length_le {v : ℕ} {u : ℕ → ℕ} {m : ℕ}
    (h : ∀ k < m, u (k + 1) * (v + 1) = u k * (v - 1)) (hu : 0 < u 0) :
    ((v + 1) / 2) ^ m ≤ u 0 := by
  have hd := Nat.le_of_dvd hu (chain_dvd h)
  refine le_trans (Nat.pow_le_pow_left ?_ m) hd
  -- `gcd (v + 1) (v - 1) ≤ 2`
  apply Nat.div_le_div_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
  by_cases hv : 2 ≤ v
  · have : Nat.gcd (v + 1) (v - 1) ∣ 2 := by
      have h1 := Nat.gcd_dvd_left (v + 1) (v - 1)
      have h2 := Nat.gcd_dvd_right (v + 1) (v - 1)
      have := Nat.dvd_sub h1 h2
      rwa [show v + 1 - (v - 1) = 2 by omega] at this
    exact Nat.le_of_dvd (by norm_num) this
  · interval_cases v <;> simp

end LakeFin.Leak
