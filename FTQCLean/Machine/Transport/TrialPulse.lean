/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialCost
import FTQCLean.Machine.Transport.PulseThreshold

/-!
# Pulse threshold for arbitrary causal scores

Spatial demand `X` and bit penalty `4(1+n/d)` imply the same geometric
limit as for syndrome extraction. The effective demand may be real.
Only positive-score paths count towards the prescribed budgets.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport.PhaseNoise.Trial

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {u B d L : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X D T₂ y b : ℝ} {f : Ω → δ ↪ A}

/-- The demand guarantee used at every positive-score leaf.
The physical path and alignment checks are supplied by the controller. -/
def Demands (params : Params) (c : Conf A) (P : LeafRule A Ω) (V : Ω → ℝ)
    (f : Ω → δ ↪ A) (d : ℕ) (X b : ℝ)
    (m : ℝ := 4 * (1 + Fintype.card δ / (d : ℝ))) : Prop :=
  ∀ ω σ R, P ω σ R → 0 < V ω → Aligned params c σ R →
    ∀ tr, Schedule.run (Machine params A) c σ = some tr →
      ScoreDemand (Conf.pos tr.finalConf ∘ f ω) (wireNetwork params c σ R) d X m b (V ω)

theorem nonneg (h : Trial K u H V c P v) (hV : ∀ ω, 0 ≤ V ω) : 0 ≤ v := by
  induction h with
  | stop ω => exact hV ω
  | sample _ hn _ _ ih => exact sum_nonneg fun i _ => mul_nonneg (hn i) (ih i)
  | act _ _ _ ih => exact sum_nonneg fun j _ => mul_nonneg (κ.masks_nonneg ..) (ih j)

/-- Simultaneous bound on the total number of pair operations and the
number of parallel matching pulses. -/
theorem gate_pulses [Nonempty δ] (h : Trial K u H V c P v) (hV : ∀ ω, 0 ≤ V ω)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hB : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      (σ.map czCount).sum ≤ B ∧ (σ.map pulsing).sum ≤ L)
    (hy : 0 < y)
    (hcap : 1152 * (transportRange params D) ^ 2 * B * L * Fintype.card δ ≤ y ^ 2 * d)
    (hb : 0 < b) (hc : Demands params c P V f d X b) :
    exp ((X - y) / (4 * (1 + Fintype.card δ / (d : ℝ))) * log 2) * v ≤
      b * selection params D B y := by
  obtain ⟨t, ht, hs⟩ := scale_budget (A := A) hD' (by omega) hy hcap
  refine (h.placement hV hk hu hH hD hD' hp hsep hd
    (fun ω σ R hw hv hr => (hB ω σ R hw hv hr).1) ?_ hb hc).trans
      (mul_le_mul_of_nonneg_left ht hb.le)
  intro ω σ R hw hv hr
  exact hs σ (hB ω σ R hw hv hr).1 (hB ω σ R hw hv hr).2

/-- **Causal pulse bound with arbitrary placement.** Write `N` for all
atoms and `n` for the output qubits. If at most `X sqrt(d/(N n))/(48 J)`
matching pulses are used on positive outcomes, the expected score is
at most `b (1 + N X d/(12 n)) 2^(-X d/(16 n))`. -/
theorem pulses (h : Trial K u H V c P v) (hV : ∀ ω, 0 ≤ V ω)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : 2 ≤ d) (hdn : d ≤ Fintype.card δ)
    (hL : ∀ ω σ R, P ω σ R → 0 < V ω → (σ.map pulsing).sum ≤ L)
    (hX : 0 < X)
    (hcap : 2304 * (transportRange params D) ^ 2 * L ^ 2 * Fintype.card A *
      Fintype.card δ ≤ X ^ 2 * d)
    (hb : 0 < b) (hc : Demands params c P V f d X b) :
    let n := (Fintype.card δ : ℝ)
    exp (X * d / (16 * n) * log 2) * v ≤ b * (1 + Fintype.card A * X * d / (12 * n)) := by
  intro n
  have hn : 0 < Fintype.card δ := by omega
  have : Nonempty δ := Fintype.card_pos_iff.mp hn
  let B := Fintype.card A * L / 2
  have hB : 2 * B ≤ Fintype.card A * L := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  obtain ⟨hg, hs⟩ := pulse_budget hB hn hX hcap
  have hr := pulse_exponent (by omega) hdn hX.le le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num)))) (h.nonneg hV)) ?_
  refine (h.gate_pulses hV hk hu hH hD hD' hp hsep hd ?_ (by positivity) hg hb hc).trans
    (mul_le_mul_of_nonneg_left hs hb.le)
  rintro ω σ R hw hv ⟨tr, ht⟩
  have hl := hL _ _ _ hw hv
  refine ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_, hl⟩
  rw [mul_comm]
  exact (gate_count_le_pulses ht).trans (Nat.mul_le_mul_left _ hl)

end AtomArray.Transport.PhaseNoise.Trial
