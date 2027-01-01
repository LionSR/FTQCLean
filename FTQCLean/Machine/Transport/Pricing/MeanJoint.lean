/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentMixture

/-!
# A product of two conditional means

Take the mean number of launched endpoints and the mean number of
pulses, each conditioned on the actual terminal test. A single choice
of grid scale depending on those two numbers suffices. There is no
assumption on either tail or on the correlations between the costs.
-/

open Matrix Real Filter
open scoped Matrix.Norms.Frobenius Topology

namespace AtomArray.Transport.PhaseNoise

open Feedback InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e w : ℕ}
  {f : Ω → δ ↪ A} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {η Z x m T₂ : ℝ} {g : List (Op A) → ℝ}
  {B L : List (Op A) → ℝ} {Y : ℝ}

/-- Upper bounds on the active endpoints and pulse count on all
realized schedules. Examples include the actual counts and the
number of atoms times the pulse count. -/
def Resources (params : Params) (c : Conf A) (B L : List (Op A) → ℝ) : Prop :=
  ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
    2 * ((σ.map czCount).sum : ℝ) ≤ B σ ∧ ((σ.map pulsing).sum : ℝ) ≤ L σ

private theorem choose_price {D M P y : ℝ} {n : ℕ}
    (hr : Resources params c B L) (hd : 2 ≤ d) (hD : 0 ≤ D) (hm : 4 ≤ m)
    (hy : 0 < y) (hcap : 144 * spatialCharge params D m ^ 2 * M * P *
      ((n / d : ℕ) : ℝ) ≤ y ^ 2) :
    ∃ a b : ℝ, CoherentPrice params c D n d m (fun σ => a * B σ + b * L σ) ∧
      a * M + b * P ≤ y := by
  let Q := spatialCharge params D m
  let s := n / d
  have hq : 0 < Q := spatialCharge_pos _ hD (by linarith)
  by_cases hsmall : M ≤ y / Q
  · refine ⟨Q, 0, Or.inl ⟨1, by decide, by omega, ?_⟩, ?_⟩
    · intro σ tr h
      simp only [Nat.cast_one, div_one, zero_mul, add_zero]
      have hQ : 4 * transportRange params D ≤ Q := le_add_of_nonneg_right (by positivity)
      have hn : 0 ≤ ((σ.map czCount).sum : ℝ) := by positivity
      exact mul_le_mul hQ (by linarith only [(hr σ tr h).1, hn]) hn hq.le
    simpa only [zero_mul, add_zero, mul_comm Q M] using (le_div_iff₀ hq).mp hsmall
  have h : 9 * M * (32 * s * P) ≤ 2 * (y / Q) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    unfold s Q
    linarith only [hcap]
  obtain ⟨t, ht, _⟩ := balance_large (div_pos hy hq) (not_le.mp hsmall) h
  let a := (2 : ℝ) ^ t
  refine ⟨Q / a, Q * (32 * s * a), Or.inr ⟨hm, t, ?_⟩, ?_⟩
  · intro σ tr hσ
    obtain ⟨hb, hl⟩ := hr σ tr hσ
    simp only [centerWork, Nat.cast_mul, Nat.cast_ofNat]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right hb (by unfold a; positivity : 0 ≤ a))
      (mul_le_mul_of_nonneg_right hl (by unfold a; positivity : 0 ≤ 32 * s * a))) hq.le)
      (le_of_eq ?_)
    ring
  refine le_trans (le_of_eq ?_) ((le_div_iff₀ hq).mp ht)
  unfold a
  ring

/-- **Joint mean gate and pulse converse.** Only test-weighted means
enter the product. Rare paths may exceed both typical costs by any
factor. The result includes zero expected work or zero pulses. -/
theorem Protocol.mean_joint (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hd' : 2 ≤ d) (hm : 4 ≤ m) (hm' : 4 * w ≤ m * r)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hres : Resources params c B L) (hY : 0 ≤ Y)
    (hcap : 144 * spatialCharge params (coherentLength u v e T₂) m ^ 2 *
      p.givenPass κ f T X B * p.givenPass κ f T X L *
      ((Fintype.card δ / d : ℕ) : ℝ) ≤ Y ^ 2) :
    exp ((Z - Y) / m * log 2) * p.score κ f T X ≤ 2 ^ β / x := by
  let F := fun y => exp ((Z - y) / m * log 2) * p.score κ f T X
  have hF : Continuous F := by unfold F; fun_prop
  refine le_of_tendsto (hF.continuousWithinAt (x := Y) (s := Set.Ioi Y))
    (eventually_mem_nhdsWithin.mono ?_)
  intro y hy
  have hy' : Y < y := hy
  have hD : 0 ≤ coherentLength u v e T₂ := by unfold coherentLength; positivity
  obtain ⟨a, b, ha, hb⟩ := choose_price hres hd' hD hm (hY.trans_lt hy')
    (hcap.trans (pow_le_pow_left₀ hY hy'.le 2))
  have h := p.mean_coherent hτ hκ hu he hp hsep hX hx hr hd hG hw hw'
    hη hZ hd' (by linarith : 2 ≤ m) hm' hdisc hT ht ha
  rw [p.givenPass_linear] at h
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
    (p.score_nonneg κ (fun t => (hT t.out t.bits).nonneg _) X)) h
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_left hb _)
    (by linarith)) (log_nonneg (by norm_num))

end AtomArray.Transport.PhaseNoise
