/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.RingProb
import FTQCLean.FT.LocalDecoder.Lake.InfAsymp

/-!
# The mean decoding time at `v = ∞` on the ring is not `O(log N)`

The ring analogue of `FTQCLean.FT.LocalDecoder.Lake.InfAsymp`, in the geometry of Lake,
arXiv:2506.03266v4 (the torus `ℤ_L^D`, Sec. 2.1, here with `D = 1`): for Lake's decoder with
instantaneous messages on the ring `ℤ_N` (`LakeRing.step`) and independent noise of rate
`0 < p ≤ 1/416`, `(log N)^(21/20) ≤ E τ` for large `N` (`LakeRing.exists_log_rpow_le_mean_time`).
The parameters are those of `LakeInf`; the ring needs at least two windows, which holds since
`m ≥ 208`.
-/

open Finset LakeInf

namespace LakeRing

variable {l : ℕ}

theorem two_le_ml {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) : 2 ≤ ml p l := by
  have hf0 : 0 < fl p l := fl_pos hp0 (by linarith)
  have hf1 : fl p l ≤ p := fl_le hp0 (by linarith)
  unfold ml
  generalize fl p l = f at hf0 hf1 ⊢
  have h : (2 : ℝ) ≤ 1 / (2 * f) := by rw [le_div_iff₀ (by positivity)]; linarith
  exact Nat.lt_ceil.2 (by push_cast; linarith)

/-- **Mean decoding time at level `l`, on the ring.** -/
theorem mean_time_level (hl : 14 ≤ l) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) {N : ℕ}
    (hN : Gl p l ≤ N) (τ : Finset (Fin N) → ℕ)
    (hτ : ∀ Φ, anyons N ((step N)^[τ Φ] (emb Φ)) = ∅) :
    (6 : ℝ) ^ l / 32 ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
  have hN2 : 2 * width 6 l (Rl l) (Bl l) ≤ N := by
    have := two_le_ml (l := l) hp0 hp
    calc 2 * width 6 l (Rl l) (Bl l) ≤ ml p l * Wl l := Nat.mul_le_mul_right _ this
      _ ≤ N := hN
  have h := LakeRing.mean_time_ge (n := 6) (by norm_num) (one_le_Kl l) (Kl_lt hl) (Q := 16)
    (K' := Kp l) (m := ml p l) (R := Rl l) (B := Bl l) (D := Dl l) (by norm_num) hN hN2
    (Tl_le_tau l) hD1_l hD2_l hB_l hR_l (tl_spec hl) hp0.le (by linarith) (hε_l hl hp0.le hp)
    (by have h := hmf_l (l := l) hp0 (by linarith); unfold fl al bl at h; exact h) τ hτ
  have h8 : ((6 ^ l : ℕ) : ℝ) ≤ ((8 * tl l : ℕ) : ℝ) := by exact_mod_cast tl_ge hl
  push_cast at h8
  linarith

/-- **The decoding time of Lake's decoder at `v = ∞` on the ring `ℤ_N` grows faster than
`log N`.** Under independent faults of any rate `0 < p ≤ 1/416` on the `N` edges of the ring,
for every stopping time `τ` at which the decoder (`LakeRing.step`, Lake's Def. 3.1 on `ℤ_N` with
message speed `v ≥ N`) has removed all anyons, `(log N)^21 ≤ (E τ)^20` once `N` is large. This
is the mean-time formulation of `LocalDecoderTorus.exists_log_le_mean_time`. It shows that the bound
`E τ = O(log N)`, which Lake conjectures in arXiv:2506.03266 (Conjecture 1 of v4), fails for this
automaton. It says nothing about the decoder at a fixed finite speed `v`. -/
theorem exists_log_pow_le_mean_time {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ τ : Finset (Fin N) → ℕ,
      (∀ Φ, anyons N ((step N)^[τ Φ] (emb Φ)) = ∅) →
      Real.log N ^ 21 ≤ (∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ) ^ 20 := by
  classical
  have hp2 : p ≤ 1 / 2 := by linarith
  obtain ⟨Lp, hLp_def⟩ : ∃ x : ℝ, x = Real.log (1 / p) := ⟨_, rfl⟩
  have hLp : 0 < Lp := hLp_def ▸ Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  obtain ⟨C0, hC0⟩ : ∃ x : ℝ, x = 1228800000000000 := ⟨_, rfl⟩
  have hC0pos : 0 < C0 := by rw [hC0]; norm_num
  obtain ⟨r, hr_def⟩ : ∃ x : ℝ, x = 6 ^ 20 / 5 ^ 21 := ⟨_, rfl⟩
  have hr : 1 < r := by rw [hr_def]; norm_num
  obtain ⟨K0, hK0_def⟩ : ∃ x : ℝ, x = C0 ^ 21 * 5 ^ 21 * Lp ^ 21 * 32 ^ 20 := ⟨_, rfl⟩
  have hK0 : 0 < K0 := by rw [hK0_def]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 8 * 21 := ⟨_, rfl⟩
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k hr
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K0 * r ^ 2) by positivity))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Gl p (max n₀ 14), fun N hN τ hτ => ?_⟩
  -- the choice of the level
  have hG1 : ∀ k, Wl k ≤ Gl p k := fun k => by
    unfold Gl; exact Nat.le_mul_of_pos_left _ (one_le_ml hp0 hp2)
  have hGk : ∀ k, k < Gl p k := fun k =>
    (Nat.lt_pow_self (by norm_num : 1 < 6)).trans_le ((six_pow_le_Wl k).trans (hG1 k))
  let P : ℕ → Prop := fun k => max n₀ 14 ≤ k ∧ Gl p k ≤ N
  have hl₀N : max n₀ 14 ≤ N := (hGk _).le.trans hN
  have hP : P (Nat.findGreatest P N) := Nat.findGreatest_spec hl₀N ⟨le_rfl, hN⟩
  obtain ⟨l, hl_def⟩ : ∃ k, k = Nat.findGreatest P N := ⟨_, rfl⟩
  rw [← hl_def] at hP
  have hl14 : 14 ≤ l := (le_max_right _ _).trans hP.1
  have hn₀l : n₀ ≤ l := (le_max_left _ _).trans hP.1
  have hNG : N < Gl p (l + 1) := by
    by_contra h
    push Not at h
    by_cases hle : l + 1 ≤ N
    · exact Nat.findGreatest_is_greatest (show Nat.findGreatest P N < l + 1 by omega) hle
        ⟨hP.1.trans (Nat.le_succ l), h⟩
    · have := hGk (l + 1); omega
  -- the mean time
  have hmean := LakeRing.mean_time_level hl14 hp0 hp hP.2 τ hτ
  -- the length of the chain
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : Real.log N ≤ Ml (l + 1) * Lp := by
    have hG0 : (0 : ℝ) < Gl p (l + 1) := by exact_mod_cast (show 0 < Gl p (l + 1) by omega)
    calc Real.log N ≤ Real.log (Gl p (l + 1)) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hNG.le)
      _ ≤ Real.log ((1 / p) ^ Ml (l + 1)) := Real.log_le_log hG0 (Gl_le (by omega) hp0 hp2)
      _ = Ml (l + 1) * Lp := by rw [Real.log_pow, hLp_def]
  have hM : (Ml (l + 1) : ℝ) ≤ 5 ^ l * 5 * (C0 * ((l : ℝ) + 2) ^ 8) := by
    have h := Ml_le_poly (show 14 ≤ l + 1 by omega)
    have h' : ((Ml (l + 1) : ℕ) : ℝ) ≤
        ((5 ^ (l + 1) * (1228800000000000 * (l + 1 + 1) ^ 8) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [hC0]
    calc _ ≤ _ := h'
      _ = _ := by ring
  obtain ⟨x, hx_def⟩ : ∃ y : ℝ, y = ((l : ℝ) + 2) ^ 8 := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ y : ℝ, y = (5 : ℝ) ^ l := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ y : ℝ, y = (6 : ℝ) ^ l := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  have hx : 0 ≤ x := by rw [hx_def]; positivity
  obtain ⟨X, hX_def⟩ : ∃ y : ℝ, y = a * 5 * (C0 * x) * Lp := ⟨_, rfl⟩
  have hlogX : Real.log N ≤ X := by
    rw [hX_def, ha_def, hx_def]; exact hlogN.trans (mul_le_mul_of_nonneg_right hM hLp.le)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  -- the comparison of `5^21` and `6^20`
  have hk2 : K0 * x ^ 21 ≤ r ^ l := by
    have h : (((l + 2 : ℕ) : ℝ)) ^ k / r ^ (l + 2) < 1 / (K0 * r ^ 2) :=
      hn₀ (l + 2) (hn₀l.trans (Nat.le_add_right l 2))
    rw [Nat.cast_add, Nat.cast_two, hk, pow_mul, ← hx_def] at h
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add] at h
    have e1 : x ^ 21 * (K0 * r ^ 2) = (K0 * x ^ 21) * r ^ 2 := by ring
    rw [e1, one_mul] at h
    exact (lt_of_mul_lt_mul_right h (by positivity)).le
  have hrl : r ^ l = b ^ 20 / a ^ 21 := by
    rw [hr_def, ha_def, hb_def, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm 20 l, mul_comm 21 l]
  have hX : X ^ 21 ≤ (b / 32) ^ 20 := by
    have e1 : X ^ 21 = a ^ 21 * (K0 * x ^ 21) / 32 ^ 20 := by
      rw [hX_def, hK0_def]; ring
    have e2 : (b / 32) ^ 20 = a ^ 21 * r ^ l / 32 ^ 20 := by
      rw [hrl]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (by positivity))
      (by positivity)
  have hb : (6 : ℝ) ^ l / 32 = b / 32 := by rw [hb_def]
  calc Real.log N ^ 21 ≤ X ^ 21 := pow_le_pow_left₀ hlog0 hlogX 21
    _ ≤ (b / 32) ^ 20 := hX
    _ ≤ _ := pow_le_pow_left₀ (by rw [← hb]; positivity) (hb ▸ hmean) 20

/-- The same bound with a real exponent: `(log N)^(21/20) ≤ E τ` once `N` is large. -/
theorem exists_log_rpow_le_mean_time {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ τ : Finset (Fin N) → ℕ,
      (∀ Φ, anyons N ((step N)^[τ Φ] (emb Φ)) = ∅) →
      Real.log N ^ ((21 : ℝ) / 20) ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
  obtain ⟨N₀, h⟩ := LakeRing.exists_log_pow_le_mean_time hp0 hp
  refine ⟨max N₀ 1, fun N hN τ hτ => ?_⟩
  have hw : ∀ Φ, 0 ≤ faultWeight (fun _ : Fin N => p) Φ :=
    faultWeight_nonneg (fun _ => hp0.le) (fun _ => by linarith)
  have hS : 0 ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ :=
    Finset.sum_nonneg fun Φ _ => mul_nonneg (hw Φ) (by positivity)
  have hlog0 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h1 := h N ((le_max_left _ _).trans hN) τ hτ
  set S := ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ
  have e1 : Real.log N ^ ((21 : ℝ) / 20) = (Real.log N ^ 21) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; norm_num
  have e2 : S = (S ^ 20) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  rw [e1, e2]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

end LakeRing
