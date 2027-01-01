/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.EnergyPrice
import FTQCLean.Machine.Transport.CodeTests.SyndromeAverage

/-!
# Energy measured by individual checks in a noisy adaptive protocol

Pay separately for the number of bits of initial entanglement and
the wrong report on each check. No assumption is required on how
often a data qubit participates in the measurements.
-/

open Matrix Real Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype I] [Fintype J]
  {params : Params} {c : Conf A} {r u v e β d : ℕ} {T₂ q μ η : ℝ}
  {X : Matrix (A → F2) I ℂ} {C : StabCode δ} {G : J → Pauli δ}
  {B L : List (Op A) → ℝ}

/-- **Mean energy with nonuniform check weights.** Use
`C.blockBound` for the full logical count, or `hG.blockBound`
for the improved coefficient under a maximum weight bound. -/
theorem Protocol.weighted_energy (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hX : Seed β X) (hX' : X ≠ 0)
    (f : Ω → δ ↪ A) (s : ∀ ω, Outside (f ω) → J → F2)
    (hq : C.BlockBound q) (hμ : 0 ≤ μ) (hη : 0 ≤ η)
    (hdisc : exp η * (1 + exp (-μ)) ^ 2 ≤ 2) (hres : Resources params c B L) :
    let m := max 1 (2 * Fintype.card δ / d)
    q * η ≤ log 2 * marginalLimit params u v e r (Fintype.card δ) d T₂
        (p.expected κ X B) (p.expected κ X L) + m * (β * log 2) +
      μ * ∑ j, (min (G j).support.card m : ℕ) * p.score κ f
        (fun z => ‖measProj (G j) (s z.out z.bits j + 1) * z.amplitude‖ ^ 2) X := by
  intro m
  let T : Result f I → ℝ := fun z => weightedErrors m G (s z.out z.bits) z.amplitude
  have hs : p.score κ f T X = ∑ j, (min (G j).support.card m : ℕ) * p.score κ f
      (fun z => ‖measProj (G j) (s z.out z.bits j + 1) * z.amplitude‖ ^ 2) X := by
    let P (j : J) (z : Result f I) := ‖measProj (G j) (s z.out z.bits j + 1) * z.amplitude‖ ^ 2
    let w (j : J) : ℝ := (min (G j).support.card m : ℕ)
    refine (p.score_sum κ f (fun j z => w j * P j z) X).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [zero_mul, add_zero] using! p.score_linear κ f (P j) (P j) X (w j) 0
  rw [← hs, add_right_comm, ← sub_le_iff_le_add]
  refine Protocol.LinearDemand.defect ?_ hτ hk hu he hp hsep hr hd' hX'
    (fun ω i => weightedErrors_born m G (s ω i)) hres
  unfold Protocol.LinearDemand
  intro f' P V y σ R hy ha tr htr
  by_cases hz : y.amplitude = 0
  · refine ⟨0, fun _ _ => Nat.zero_le _, ?_⟩
    simp [V, conditional, hz]
  have hv := energy_demand hr hd (by omega) hq hG (s y.out.2 y.bits) hμ hη hdisc hz
    (fun U i => (hy.delivered (p.valid.recorded []) hX i).rank_le hr htr ha U)
  obtain ⟨k, hk', hl⟩ := hv
  refine ⟨k, hk', ?_⟩
  rw [sub_zero, div_mul_eq_mul_div, one_mul]
  change ((q * η - m * (β * log 2)) * ‖y.amplitude‖ ^ 2 -
    μ * weightedErrors m G (s y.out.2 y.bits) y.amplitude) / ‖y.amplitude‖ ^ 2 / log 2 ≤ _
  rw [sub_div, mul_div_cancel_right₀ _ (by positivity), mul_div_assoc]
  exact hl

end AtomArray.Transport.PhaseNoise
