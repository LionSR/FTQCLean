/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Perturbation
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Cost

/-!
# Thresholds and circuit budgets for the recursive basis compiler

The depth choice precedes the noise quantifiers. The two noise models
share the same physical compiler. One proof uses the law on a single
draw, the other uses signed superoperator differences at each device.
The ideal circuits in this file compute basis functions.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

open PhysicalClock

noncomputable section

variable {n m t r k : ℕ}

theorem labels_card (m r : ℕ) : Fintype.card (Labels m r) = 2 ^ (m ^ r) := by
  induction r with
  | zero => exact Fintype.card_bool
  | succ r ih =>
    change Fintype.card (Fin m → Labels m r) = _
    rw [Fintype.card_fun, Fintype.card_fin, ih, ← pow_mul, pow_succ]

theorem state_card (n m r : ℕ) :
    Fintype.card (State n m r) = 2 ^ (n * m * m ^ r) := by
  change Fintype.card ((Fin n × Fin m) → Labels m r) = _
  rw [Fintype.card_fun, labels_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm]

def budget (k v : ℕ) (ε : ℝ) (u b : ℕ) : ℝ :=
  u * ((b : ℝ) ^ 2 * logTarget v ε ^ Real.logb (k + 1 : ℝ) b)

/-- Actual channel composition, physical clock, elapsed layers, peak
parallel gate count and number of bits on every data boundary. -/
structure Resources (k : ℕ) (ε : ℝ) (r : ℕ) (p : Program n m t) (z : Data n m) : Prop where
  implementation : ∀ F d, Cost m (simulate (r := r) p z F d).channel
    (roots n m t * width m ^ r) ((2 + t) * 3 ^ r) (n * m * (m * m) ^ r)
  volume : (Fintype.card (Clock n m t r) : ℝ) ≤
    budget k (roots n m t) ε (roots n m t) (width m)
  time : (((2 + t) * 3 ^ r : ℕ) : ℝ) ≤ budget k (roots n m t) ε (2 + t) 3
  parallelism : ((n * m * (m * m) ^ r : ℕ) : ℝ) ≤ budget k (roots n m t) ε (n * m) (m * m)
  boundary : Fintype.card (State n m r) = 2 ^ (n * m * m ^ r)
  storage : ((n * m * m ^ r : ℕ) : ℝ) ≤ budget k (roots n m t) ε (n * m) m

theorem resources (hk : 0 < k) (hm : 1 ≤ m) (p : Program n m t) (z : Data n m) (ε : ℝ) :
    Resources k ε (depth k (roots n m t) ε) p z where
  implementation := simulation_budget hm p z
  volume := by
    rw [card_clock]
    exact resource_at_depth _ hk _ _ _ (by rw [width_eq]; omega)
  time := resource_at_depth _ hk _ _ _ (by decide)
  parallelism := resource_at_depth _ hk _ _ _ (Nat.mul_pos hm hm)
  boundary := state_card _ _ _
  storage := resource_at_depth _ hk _ _ _ hm

/-- Single-draw stochastic threshold and all resource bounds. -/
theorem stochastic_threshold (hk : 0 < k) (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k (roots n m t) ε
    0 < cap (width m) k ∧ Resources k ε r p z ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (Clock n m t r) Ω),
      (∀ a, law.rates a ≤ cap (width m) k) →
      ∀ (d : Record n m t r Ω → Plant n m t r)
        (ρ : Record n m t r Ω → Matrix (State n m r) (State n m r) ℂ),
        (∀ x, (ρ x).PosSemidef) → (∀ x, (ρ x).trace.re = 1) →
        IsProbDist (output p z law d ρ) ∧
          statDist (output p z law d ρ) (point (computeProgram p z)) ≤ ε := by
  have h := threshold hk hm p z hε
  exact ⟨h.1, resources hk (by omega) p z ε, h.2.2⟩

/-- Local signed-channel threshold. The only norm surrogate is the
one-port scaled difference of two complete comparison channels. -/
theorem signed_threshold (hk : 0 < k) (hm : 4 * k < m)
    (p : Program n m t) (z : Data n m) {ε : ℝ} (hε : 0 < ε) :
    let r := SignedClock.depth k (roots n m t) ε
    0 < SignedClock.limit (width m) ∧ Resources k (min (ε / 2) (1 / 2)) r p z ∧
    ∀ (b : Perturbation n m t r), (∀ i, 2 * b.scale i ≤ SignedClock.limit (width m)) →
      ∀ (ρ : Matrix (State n m r) (State n m r) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
        IsProbDist (b.observe p z ρ (fun _ => .actual)) ∧
        statDist (b.observe p z ρ (fun _ => .actual)) (point (computeProgram p z)) ≤ ε := by
  intro r
  refine ⟨SignedClock.limit_pos _, resources hk (by omega) p z _, ?_⟩
  intro b hd ρ hρ ht
  refine ⟨b.output_dist p z ρ hρ ht _, (b.error p z ρ hk hm hd hρ ht).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (SignedClock.rate_at_depth (width m) (roots n m t) hk hε)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (by linarith)

end

end FTQCLean.AharonovBenOr.Repetition
