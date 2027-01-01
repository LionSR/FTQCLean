/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.LiveWork
import FTQCLean.Machine.Transport.Trial.CausalExperiment

/-!
# Expected intact traffic under arbitrary spatial correlations

The experiment may use the whole mask to choose later measurements,
moves, matching sizes and stopping time. A gate can contribute its
contact length and start two coherent wires. Each wire costs at most
the single-atom displacement envelope at the given coherence time.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.Trial

variable {A Ω : Type} [Fintype A] [DecidableEq A] {κ : JointLaw A}
  {params : Params} {K : κ.Records params} {u : ℕ} {H : ℕ → ℕ} {T₂ D z : ℝ}
  {c : Conf A} {V : Ω → ℝ} {P : LeafRule A Ω} {v : ℝ}
  {g : Link → ℝ} {a : ℝ}
  {w : A → Point → ℝ} {b : A → ℝ}

private theorem ongoing (h : Trial K u H V c P v)
    (hk : κ.marginal.OnMovers T₂) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (h₀ : ∀ p, g (p, p) = 0) (hc : ∀ e, length e ≤ contactLength params → g e ≤ a)
    (hg : LinkPrice params u H T₂ a D (fun e => 1 + g e))
    (hb : Pending u H T₂ c w b)
    (hle : ∀ ω σ R, P ω σ R → Aligned params c σ R →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      V ω ≤ z + liveWork params g w c σ R -
        (a + 2 * D) * (σ.map czCount).sum) :
    v ≤ z + ∑ i, b i := by
  induction h generalizing w b z with
  | stop ω hp =>
    have ht := hle ω [] [] hp rfl ⟨_, rfl⟩
    simp only [liveWork_stop, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, sub_zero] at ht
    exact ht.trans (add_le_add_right (sum_le_sum fun i _ => by linarith only [hb.close i]) z)
  | @sample c P I inst p hn ht v _ ih =>
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i hb hle) (hn i)).trans_eq ?_
    rw [← sum_mul, ht, one_mul]
  | @act c P o hv hm v _ ih =>
    let B (j : A → F2) (i : A) := advanceBudget params T₂ (fun _ => D) c o b i (j i)
    let p := (∑ i ∈ coupled o, (w i (c.pos i) - 1)) - (2 : ℝ) * D * czCount o
    have hi (j) : v j ≤ z + p + ∑ i, B j i := by
      apply ih j (hb.advance hH hg hm j)
      rintro ω σ R hp ha ⟨tr, hr⟩
      have ha' : Aligned params c (o :: σ) (K.layer c o j :: R) := by
        rw [Aligned, List.map_cons, K.emits]
        exact congrArg (List.cons ((Machine params A).emit c o : FlatCircuit A)) ha
      have hl := hle ω _ _ hp ha' (by simp [Schedule.run, hv, hr])
      rw [K.liveWork_cons h₀, List.map_cons, List.sum_cons, Nat.cast_add] at hl
      unfold p
      linarith only [hl, contacts_work hv hc]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (κ.masks_nonneg ..)).trans ?_
    simp_rw [mul_add (κ.masks _ _ _) (z + p)]
    rw [sum_add_distrib, ← sum_mul, κ.masks_total, one_mul]
    have ha := hb.sum_bound (κ := κ) hk hg.budget params o
    rw [sum_const, card_coupled hv, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at ha
    unfold p B
    linarith only [ha]

/-- **Additive traffic law.** The link statistic can grow faster
than linearly. It suffices that a single surviving wire pays its
price after discounting for the total time spent moving. -/
theorem mean_cost (h : Trial K u H V c P v) (hk : κ.marginal.OnMovers T₂)
    (hH : ∀ i j, H i + H j ≤ H (i + j))
    (h₀ : ∀ p, g (p, p) = 0) (hn : ∀ e, 0 ≤ g e)
    (hc : ∀ e, length e ≤ contactLength params → g e ≤ a)
    (hw : ∀ e t, u * length e ≤ H t → g e * exp (-(t / T₂)) ≤ D)
    (hle : ∀ ω σ R, P ω σ R → Aligned params c σ R →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      V ω ≤ z + ((wireNetwork params c σ R).map g).sum -
        (a + 2 * D) * (σ.map czCount).sum) :
    v ≤ z := by
  have hg : LinkPrice params u H T₂ a D (fun e => 1 + g e) := by
    refine ⟨by simp [h₀], fun e => add_nonneg zero_le_one (hn e), ?_, ?_⟩
    · intro e he
      rw [add_comm, add_halves]
      exact (add_one_le_exp _).trans (exp_le_exp.mpr (hc e he))
    intro e t ht
    rw [add_sub_cancel_left]
    exact hw e t ht
  have hb : Pending u H T₂ c (fun _ _ => 1) (fun _ => 0) :=
    ⟨fun _ _ => zero_le_one, fun _ => le_rfl, by intros; simp⟩
  simpa only [sum_const_zero, add_zero] using h.ongoing hk hH h₀ hc hg
    hb (z := z) (by simp only [liveWork_start]; exact hle)

/-- **Linear traffic law.** If every payoff is at most the excess
of intact link length over the stated gate charge plus a constant,
then its expectation is at most the constant. The payoff may be signed. -/
theorem mean_work (h : Trial K u H V c P v) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hle : ∀ ω σ R, P ω σ R → Aligned params c σ R →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      V ω ≤ z + work (wireNetwork params c σ R) -
        (contactLength params + 2 * D) * (σ.map czCount).sum) :
    v ≤ z := by
  refine h.mean_cost (g := fun e => length e) (a := contactLength params) (D := D) hk hH
    (by simp [length]) (fun _ => by positivity) (fun _ he => Nat.cast_le.mpr he) ?_ ?_
  · intro e t ht
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (exp_pos _).le).trans (hD t)
  simpa only [work, Nat.cast_list_sum, List.map_map, Function.comp_def] using hle

end AtomArray.Transport.PhaseNoise.Trial
