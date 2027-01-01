/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.MeanDefect
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeMoment

/-!
# Mean cost of a joint explanation of the residual syndrome

After the run measure the actual commuting checks and compare with a
classical report. Each discrepancy can be explained by a choice of
data faults and wrong check outcomes. In the bound, that choice may
use the entire measured syndrome as well as the controller's record.
It need not be available to the controller during the computation.
-/

open Matrix Real Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype I] [Fintype J] [DecidableEq J]
  {params : Params} {c : Conf A} {r u v e β w d : ℕ} {T₂ x y η : ℝ}
  {X : Matrix (A → F2) I ℂ} {C : StabCode δ} {G : J → Pauli δ}
  {B L : List (Op A) → ℝ}

/-- The cost need not be a probability. Its protocol score is the
unconditional mean, with the given reference still attached. -/
noncomputable def faultCost (G : J → Pauli δ) (f : Ω → δ ↪ A)
    (cost : ∀ ω, Outside (f ω) → (J → F2) → ℝ) (z : Result f I) : ℝ :=
  syndromeCost G (cost z.out z.bits) z.amplitude

/-- **Residual fault converse.** With per-data and per-check costs
`λ, μ` take `x = exp (-λ)`, `y = exp (-μ)` and charge `λ i + μ j`
for any valid explanation. One can minimize over all explanations.
There is no probability cutoff on either count. -/
theorem Protocol.fault_cost (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hX : Seed β X) (hX' : X ≠ 0)
    (f : Ω → δ ↪ A) (s : ∀ ω, Outside (f ω) → J → F2)
    (cost : ∀ ω, Outside (f ω) → (J → F2) → ℝ)
    (hc : ∀ ω u t, ∃ i j : ℕ,
      t ∈ faultWindow G (s ω u) i j ∧ exp (-(cost ω u t)) ≤ x ^ i * y ^ j)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hη : 0 ≤ η) (hdisc : exp η * (1 + 3 * x) ^ (2 * (w + 1)) * (1 + y) ^ 2 ≤ 2)
    (hres : Resources params c B L) {a : ℕ} (ha : 0 < a) :
    ((a : ℝ) - 2 * w) * C.numLogical * η / a ≤
      log 2 * marginalLimit params u v e r (Fintype.card δ) d T₂
        (p.expected κ X B) (p.expected κ X L) +
      a * (β * log 2 + p.score κ f (faultCost G f cost) X) := by
  refine p.mean_defect κ hτ hk hu he hp hsep hr hd hd' hG hw hX hX' hη ?_
    (fun ω u => syndromeCost_born G (cost ω u)) hres ha
  intro ω u
  refine ⟨zero_lt_one, fun Y => by unfold retention; positivity, fun Y D m hm => ?_⟩
  rw [one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (syndromeCost_exp_le hG (cost ω u) Y)
    (exp_pos _).le) ?_
  exact syndromeCost_tilt hG hw (hc ω u) hx hx' hy hy' hdisc Y D m hm

end AtomArray.Transport.PhaseNoise
