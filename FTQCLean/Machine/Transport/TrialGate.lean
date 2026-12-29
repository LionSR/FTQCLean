/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialMoment

/-!
# A gate-count converse without a placement overhead

The same constant price applies everywhere. A single clipped transport
statistic therefore works simultaneously for all placements, even if
the tested carriers depend on the entire history. Only pair operations
on successful paths count against the budget.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport

variable {δ : Type} [Fintype δ] [DecidableEq δ] {pos : δ → Point}
  {E : List Link} {d k l : ℕ}

/-- Express the uniform tiling estimate in the units of a clipped
spatial moment. Each link contributes at most one. -/
theorem CutDemand.constant (h : CutDemand pos E d k) (hp : Function.Injective pos)
    (hl : 0 < l) (hs : l ^ 2 < d) :
    (k : ℝ) ≤ 2 * (E.map (clipped fun _ => (l : ℝ)⁻¹)).sum := by
  have he (F : List Link) : (F.map (clipped fun _ => (l : ℝ)⁻¹)).sum * l =
      ((F.map fun e => min l (length e)).sum : ℝ) := by
    induction F with
    | nil => simp
    | cons e F ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, ih, Nat.cast_add, Nat.cast_min]
      rw [clipped, min_mul_of_nonneg _ _ (by positivity), one_mul,
        mul_comm _ (length e : ℝ), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (l : ℝ))
  rw [mul_assoc, he]
  exact_mod_cast h.clipped_bound hp hl hs

namespace PhaseNoise.Trial

variable {A Ω : Type} [Fintype A] [DecidableEq A]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {u B : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X m D T₂ b : ℝ} {f : Ω → δ ↪ A}

/-- **Gate bound for arbitrary adaptive trajectories** with bit penalty
`m`. Neither the number of atoms nor the number of possible placements
enters the estimate. The largest integer `l` with `l² < d` is allowed. -/
theorem priced_gates {y : ℝ} {W : Ω → ℝ}
    (h : Trial K u H (fun ω => W ω * V ω) c P v) (hW : ∀ ω, 0 ≤ W ω)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hl : 0 < l) (hs : l ^ 2 < d)
    (hB : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
        W ω ≤ exp ((y - 4 * transportRange params D * (σ.map czCount).sum / l) / m * log 2))
    (hm : 2 ≤ m) (hb : 0 < b) (hc : Demands params c P V f d X b m) :
    exp ((X - y) / m * log 2) * v ≤ b := by
  have hm' : 0 < m := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let a := fun _ : Point => (l : ℝ)⁻¹
  let s := 2 / m * log 2
  have hs' : s ≤ log 2 :=
    mul_le_of_le_one_left hlog.le ((div_le_one hm').mpr hm)
  rw [← mul_one b]
  refine h.from_moment hW hb hc fun prog hprog => ?_
  refine ⟨fun _ σ R _ => exp (s * surplus params D a c σ R),
    spatial_moment hprog hk hu hH hD hD' (fun _ => by unfold a; positivity)
      (by unfold s; positivity) hs' 0, ?_⟩
  intro ω σ R t _
  refine ⟨(exp_pos _).le, ?_⟩
  intro hω hv tr hr k hcut
  have hj := (run_spec hp hsep hr).1.comp (f ω).injective
  have he : (k : ℝ) - 4 * transportRange params D * (σ.map czCount).sum / l ≤
      2 * surplus params D a c σ R := by
    have hw := hcut.constant hj hl hs
    unfold surplus a
    rw [launches_const hr, div_eq_mul_inv]
    linarith only [hw]
  refine (mul_le_mul_of_nonneg_left (hB ω σ R hω hv ⟨tr, hr⟩) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right he hm'.le) hlog.le).trans_eq ?_)
  · ring
  unfold s
  ring

/-- Specialize the exponential test to a cap on successful paths. -/
theorem gates (h : Trial K u H V c P v)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hl : 0 < l) (hs : l ^ 2 < d)
    (hB : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) → (σ.map czCount).sum ≤ B)
    (hm : 2 ≤ m) (hb : 0 < b) (hc : Demands params c P V f d X b m) :
    exp ((X - 4 * transportRange params D * B / l) / m * log 2) * v ≤ b := by
  have ht : Trial K u H (fun ω => 1 * V ω) c P v := by simpa
  refine ht.priced_gates (W := fun _ => 1) (fun _ => zero_le_one) hk hu hH hD hD' hp hsep
    hl hs ?_ hm hb hc
  intro ω σ R hω hv hr
  rw [one_le_exp_iff]
  have hj := range_nonneg params hD'
  have hc' := hB ω σ R hω hv hr
  refine mul_nonneg (div_nonneg (sub_nonneg.mpr ?_) (by linarith)) (log_nonneg (by norm_num))
  gcongr

end PhaseNoise.Trial

end AtomArray.Transport
