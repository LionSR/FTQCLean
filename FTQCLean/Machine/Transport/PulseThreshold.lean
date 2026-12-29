/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.PulseScale

/-!
# Adaptive pulse threshold with arbitrary workspace

Write `N` for the atom count, `n` for the code length and `J` for the
gate range plus one and a half coherence lengths. Below
`k sqrt(d / (n N)) / (48 J)` pulses, a reference test of extraction
has score at most `(1 + N k d / (12 n)) 2^(-k d / (16 n))`.
Only accepted outcomes count towards the pulse cap.
-/

open Real Finset

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : I → Pauli δ}
  {u B P d n k N e v r : ℕ} {H : ℕ → ℕ} {D T₂ : ℝ}

/-- A sufficient pulse cap, written without division or square roots. -/
def BelowThreshold (params : Params) (D : ℝ) (N n k d P : ℕ) : Prop :=
  2304 * (transportRange params D) ^ 2 * P ^ 2 * N * n ≤ (k : ℝ) ^ 2 * d

/-- The cost of allowing unrestricted final locations, as a probability multiplier. -/
noncomputable def placementFactor (N n k d : ℕ) : ℝ :=
  1 + (N : ℝ) * k * d / (12 * n)

theorem factor_ge (N n k d : ℕ) : 1 ≤ placementFactor N n k d :=
  le_add_of_nonneg_right (by positivity)

private theorem pulse_budget (hb : 2 * B ≤ N * P) (hn : 0 < n) (hk : 0 < k)
    (h : BelowThreshold params D N n k d P) :
    1152 * (transportRange params D) ^ 2 * B * P * n ≤ ((k : ℝ) / 2) ^ 2 * d ∧
    selection params D B (k / 2) ≤ placementFactor N n k d := by
  unfold BelowThreshold at h
  let J := transportRange params D
  have he : (2 : ℝ) * B ≤ N * (P : ℝ) := by exact_mod_cast hb
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ J ^ 2 * P * n)
    unfold J at h₁
    linarith only [h₁, h]
  rw [selection, placementFactor]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity : 0 ≤ J ^ 2 * n)
  have h₂ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)
  have h₃ := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
    (by positivity : 0 ≤ J ^ 2 * B ^ 2 * n)
  unfold J at h₁ h₃
  linarith only [h₁, h₂, h₃]

private theorem pulse_exponent {z : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hz : k ≤ z) :
    (k : ℝ) * d / (16 * n) ≤ ((z : ℝ) - k / 2) / (4 * (1 + n / (d : ℝ))) := by
  have hn := hd.trans_le hdn
  have h₀ : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
  have h₁ : (k : ℝ) ≤ z := Nat.cast_le.mpr hz
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n)]

/-- **Pulse-only strong converse.** There is no bound on adaptation
rounds, record length, array diameter or the number of idle sites.
Use `Deficit.extraction` or `Deficit.ball` to choose the experiment. -/
theorem pulse_deficit (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk' : 0 < C.numLogical)
    (hP : ∀ ω σ R s, Path K c prog ω σ R s → ok ω → (σ.map pulsing).sum ≤ P)
    (h : BelowThreshold params D (Fintype.card A) (Fintype.card δ) C.numLogical d P) :
    let n := Fintype.card δ
    let k := C.numLogical
    Deficit K c prog ok C f
      (k * (d : ℝ) / (16 * n) - log (placementFactor (Fintype.card A) n k d) / log 2) := by
  intro n k
  let B := Fintype.card A * P / 2
  have hn : 0 < n := by unfold n; have := C.rank_add_numLogical; omega
  have hdn : d ≤ n := Nat.cast_le.mp
    ((StabCode.le_distance_iff.mpr hd).trans (StabCode.distance_le_card hk'.ne'))
  have hb : Bounded K c prog ok B P := by
    intro ω σ R s hpath hok
    obtain ⟨tr, hr⟩ := hpath.run hl
    have h₁ := hP _ _ _ _ hpath hok
    refine ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_, h₁⟩
    rw [mul_comm]
    exact (gate_count_le_pulses hr).trans (Nat.mul_le_mul_left _ h₁)
  have hB : 2 * B ≤ Fintype.card A * P := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  obtain ⟨hc, hs⟩ := pulse_budget hB hn hk' h
  obtain ⟨M, hM⟩ := C.exists_isBasis
  have hw : ∀ i, (M i).support.card ≤ n := fun _ => card_le_univ _
  have hz := surviving_lower (k := k) (width_pos hd hd' hk' hM.isGeneratedBy hw)
  refine (gate_pulse_deficit (f := f) hl hk hu hH hD hD' hp hsep hd hd' hk'
    hM.isGeneratedBy hw hb (by positivity) hc).mono ?_
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact sub_le_sub (pulse_exponent (by omega) hdn hz)
    (div_le_div_of_nonneg_right (log_le_log (by unfold selection; positivity) hs) hl.le)

end AtomArray.Transport.PhaseNoise.Feedback
