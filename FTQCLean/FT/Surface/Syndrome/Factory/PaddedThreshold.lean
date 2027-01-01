/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Execution
import FTQCLean.FT.Surface.Syndrome.Clock
import FTQCLean.FT.Surface.Syndrome.TerminalLaw

/-!
# A threshold on the padded occurrence table

The public law runs a physical data controller and one private draw per
reserved tree. Its hypotheses constrain the physical path distribution.
All effective decoder histories are computed from that draw, including
joint gate faults, preparations, measurements and waits of each extraction
round. The bound counts padding as well as all unused reservations.

The elapsed clock is still in protected instructions. This result retains
ideal terminal syndrome reads, full-history classical decoding, immediate
noiseless classical control, ideal reset and code tests, arbitrary patch
pairing, and the existing seam instrument. The matching construction does
not assert planar routing, elementary synchronization across unlike
instructions, or a fixed decoding window.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

noncomputable def rate : ℝ := (1 / (10 : ℝ) ^ 16) ^ 17 / 357

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem count (K r n k : ℕ) :
    Fintype.card (Address K r n k) = 21 * Fintype.card (Locations K r n k) := by
  rw [Fintype.card_prod, beat_count, mul_comm]

/-- One logarithmic scale works for every adaptive circuit, seed space,
joint physical path law, set of Pauli labels and normalized logical input.
An execution certificate is given for each seed before averaging. -/
theorem padded_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        ((Timing.ticks K r + 1 : ℕ) : ℝ) ≤ 1148 * L * t ∧
        (Fintype.card (Address K r n k) : ℝ) ≤
          21 * (1148 * 124 * N * (L * t) ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * (L * t) ^ 8) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations K r n k)]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Address K r n k))
          (L : Labels Ω (Locations K r n k) (K + 1)),
          (∀ ω : Ω, Executes hn K (Timing.ticks K r) (steps n (Timing.ticks K r) k)
            (rows (path' path L) (marks path L) ω) (P.compile selectSite) 0
            (evaluate (L.seed path ω) hn P)) ∧
          ∀ (μ : Ω → ℝ) (p : Address K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              let actual := paddedOutput path L hn P μ ψ
              IsProbDist actual ∧ IsProbDist (P.law ψ) ∧ statDist actual (P.law ψ) ≤ ε := by
  obtain ⟨L, hL, bound⟩ := Concurrent.uniform_threshold
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hn ε hε he N t
  obtain ⟨K, r, hd, hr, time, vol, all⟩ := bound n k hn ε hε he
  refine ⟨K, r, hd, hr, time, ?_, ?_⟩
  · rw [count, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left vol (by norm_num)
  · intro Ω Y _ _ _ _ P path M
    obtain ⟨schedule, law⟩ := all P (path' path M) (marks path M)
    constructor
    · intro ω
      rw [show evaluate (M.seed path ω) hn P = _ from
        funext fun ψ => funext (evaluate_eq path M hn P ω ψ)]
      exact schedule ω
    · intro μ p hμ noise hp ψ unit
      have lifted := (board K r n k).stochastic path M.pauli
        (q := 1 / (10 : ℝ) ^ 16) hμ noise (by norm_num) (by norm_num) hp
      rw [output_eq]
      exact law μ _ hμ lifted (fun _ => le_rfl) ψ unit

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome
