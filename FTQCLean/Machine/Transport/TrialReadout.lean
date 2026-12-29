/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialPulse

/-!
# Three readout guarantees for adaptive trajectories

At each successful leaf the test is a projector on the returned ray.
Exact projection costs no discount. For the entire coherent span of
`a` Pauli errors, a factor `(24 w)^a` and half the effective demand
suffice. For `a` incorrect syndrome bits the factor is just `8^a`.
The latter applies even to dense checks.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport.PhaseNoise.Trial

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {V : Ω → ℝ} {P : LeafRule A Ω}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : I → Pauli δ} {Q : Ω → QCode (δ → F2)}
  {r β d w a : ℕ} {η x X : ℝ}

/-- The nonzero scores are conditional probabilities on delivered
rays. Rejection can depend on the complete history. -/
def Projects (P : LeafRule A Ω) (V : Ω → ℝ) (f : Ω → δ ↪ A) (r β : ℕ)
    (Q : Ω → QCode (δ → F2)) : Prop :=
  ∀ ω σ R, P ω σ R → 0 < V ω →
    ∃ z, Delivered r β σ R (f ω) z ∧ V ω = projectionScore (Q ω) z

theorem width_charge {n : ℕ} (hd : 0 < d) (hr : 1 ≤ r) :
    ((max 1 (2 * n / d) : ℕ) : ℝ) ≤ 4 * (1 + n / (d : ℝ)) * r := by
  refine (coarse_width hd).trans ?_
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr)

/-- Transfer any pointwise rank certificate to the causal experiment. -/
theorem Projects.demands (h : Projects P V f r β Q) (hr : 1 ≤ r)
    (hd : C.DistGE d) (hd' : 0 < d) (hη : 0 ≤ η) (hx : 0 < x)
    (hX : X * (r * log 2) ≤ C.numLogical * η)
    (ht : ∀ ω z, RankScore C z η (x * projectionScore (Q ω) z)) :
    Demands params c P V f d X (2 ^ β / x) := by
  intro ω σ R hp hv ha tr hrun
  obtain ⟨z, hz, he⟩ := h ω σ R hp hv
  have hh := hz.demand hr hrun ha (ht ω z) hη hd hd' hX (by positivity) (width_charge hd' hr)
  obtain ⟨k, hk, hb⟩ := hh
  refine ⟨k, hk, ?_⟩
  rw [he, le_div_iff₀ hx, mul_assoc, mul_comm _ x]
  exact hb

theorem Projects.code (h : Projects P V f r β (fun _ => C.codeSpace)) (hr : 1 ≤ r)
    (hd : C.DistGE d) (hd' : 0 < d) :
    Demands params c P V f d (C.numLogical / (r : ℝ)) (2 ^ β) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [← div_one ((2 : ℝ) ^ β)]
  apply h.demands hr hd hd' (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) zero_lt_one
  · field_simp
    exact le_rfl
  exact fun _ z => by rw [one_mul]; exact RankScore.code C z

private theorem half_demand (hr : 1 ≤ r) (k : ℕ) :
    (k / (2 * (r : ℝ))) * (r * log 2) ≤ k * (log 2 / 2) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  field_simp
  exact le_rfl

/-- Only a check weight bound enters the price per physical error. -/
theorem Projects.repair (h : Projects P V f r β (fun _ => C.errorSpace a))
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d)
    (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w) (hw' : 0 < w) :
    Demands params c P V f d (C.numLogical / (2 * (r : ℝ))) (2 ^ β * (24 * (w : ℝ)) ^ a) := by
  have ht : 1 ≤ (24 : ℝ) * w := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw'
    linarith
  rw [← div_inv_eq_mul ((2 : ℝ) ^ β), ← inv_pow]
  have hl := log_two_gt_d9
  apply h.demands hr hd hd' (by linarith : 0 ≤ log 2 / 2) (by positivity) (half_demand hr _)
  intro ω z
  apply RankScore.repair hG hw z a (by positivity) (inv_le_one_of_one_le₀ ht)
  have he : (6 : ℝ) * w * (24 * (w : ℝ))⁻¹ = 1 / 4 := by field_simp; ring
  rw [he]
  linarith

/-- Test around any adaptively chosen syndrome, allowing `a` failed
checks, without a weight or degree bound. -/
theorem Projects.energy [Fintype I] [DecidableEq I] {s : Ω → I → F2}
    (h : Projects P V f r β (fun ω => Pauli.syndromeBand G (Pauli.energyWindow (s ω) a)))
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d) (hG : C.IsGeneratedBy G) :
    Demands params c P V f d (C.numLogical / (2 * (r : ℝ))) (2 ^ β * 8 ^ a) := by
  rw [← div_inv_eq_mul ((2 : ℝ) ^ β), ← inv_pow]
  have hl := log_two_gt_d9
  apply h.demands hr hd hd' (by linarith : 0 ≤ log 2 / 2) (by positivity) (half_demand hr _)
  intro ω z
  exact RankScore.energy hG z (s ω) a (by norm_num) (by linarith) (by linarith)

end AtomArray.Transport.PhaseNoise.Trial
