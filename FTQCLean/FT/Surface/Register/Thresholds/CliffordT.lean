/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Measurement
import FTQCLean.FT.Surface.Register.Threshold

/-!
# Compiled adaptive Clifford+T output threshold in the register model

The input program acts on ordinary qubits. It can use H, T, CNOT and
Z measurement with reset to zero. Future commands and the final answer
may depend on all decoded measurement bits. The compiler uses one clean
work patch and at most eight register instructions per command. The
logical output distribution is independent of the patch distance.

The physical theorem takes the fixed global law and site table of
`Register.output_threshold`. It requires encoded input, arbitrary patch
pairing, ideal classical control, ideal stabilizer resets and transpose
relabellings, the stated ideal syndrome operations, and grown factory
slots with the explicit round, noise and liveness hypotheses. It charges
all reserved alternatives, with no noise on untouched patches. The
compiler derives conditional gate corrections from measured records.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Logical

variable {n m : ℕ}
variable {Y : Type} {k s : ℕ}

/-- A depth bound, with early termination permitted. -/
inductive Circuit (n : ℕ) (Y : Type) : ℕ → Type
  | output {k : ℕ} (y : Y) : Circuit n Y k
  | gate {k : ℕ} (g : Gate n) (next : Circuit n Y k) : Circuit n Y (k + 1)
  | measure {k : ℕ} (i : Fin n) (next : F2 → Circuit n Y k) : Circuit n Y (k + 1)

namespace Circuit

/-- The site selection may use the instruction chosen by the controller.
It does not have access to the fault seed. -/
def compile (select : Act (n + 1) → Fin s) : {k : ℕ} → Circuit n Y k →
    Controller (n + 1) s Y (8 * k)
  | _, .output y => .output y
  | _, .gate g next => g.gadget.follow select (next.compile select)
  | _, .measure i next => .step (select (.read i.succ .zero)) (.read i.succ .zero)
      (fun b => ((next b).compile select).pad 7)

variable [DecidableEq Y]

/-- Ideal Born law of the source circuit, without a code or work patch. -/
noncomputable def law : {k : ℕ} → Circuit n Y k → State n → Y → ℝ
  | _, .output z, ψ, y => if y = z then mass ψ else 0
  | _, .gate g next, ψ, y => next.law (g.apply ψ) y
  | _, .measure i next, ψ, y => ∑ b, (next b).law (read i b ψ) y

/-- The ideal register computation returned by the compiler implements
the source output distribution exactly, including for unnormalized inputs. -/
theorem compile_correct (P : Circuit n Y k) (select : Act (n + 1) → Fin s)
    (m : ℕ) (ψ : State n) : (P.compile select).ideal (encode m ψ) = P.law ψ := by
  induction P generalizing ψ with
  | output z =>
    funext y
    rw [compile, Controller.ideal_output, encode_mass, law]
  | gate g next ih =>
    funext y
    rw [compile, Gate.follow, ih, law]
  | measure i next ih =>
    funext y
    rw [compile, Controller.ideal_step, read_continue, law]
    exact sum_congr rfl fun b _ => by rw [Controller.ideal_pad, ih]

theorem law_dist [Fintype Y] (P : Circuit n Y k) {ψ : State n} (unit : mass ψ = 1) :
    IsProbDist (P.law ψ) := by
  rw [← P.compile_correct (fun _ => (0 : Fin 1)) 0]
  exact Controller.ideal_dist _ ((encode_mass 0 ψ).trans unit)

variable {Ω : Type} [Fintype Ω]

/-- Sample the global fault seed and sum the detailed instrument records
of the compiled program. A failed or rejected supply still gives an output. -/
noncomputable def physical (P : Circuit n Y k) (select : Act (n + 1) → Fin s)
    (D : Schedule Ω m (8 * k) s) (μ : Ω → ℝ) (ψ : State n) : Y → ℝ :=
  (P.compile select).physical D μ (encode m ψ)

end Circuit

/-- For any physical rate below the positive cutoff, one choice of
distance and distillation level works for all adaptive circuits with
at most `N` reserved sites, inputs and admissible physical histories. -/
theorem compiled_threshold {N₀ cR p : ℝ} (hN₀ : 0 ≤ N₀) (hcR : 0 ≤ cR) (hp : 0 ≤ p)
    (small : p < cutoff N₀) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 2 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {n k s : ℕ} {Loc Ω Y : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          [Fintype Y] [DecidableEq Y] (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
          ∀ (P : Circuit n Y k) (select : Act (n + 1) → Fin s)
            (D : Table path p N₀ (cR * cost p d) (d - 1) r (8 * k) s),
            8 * k * s ≤ N → Table.Live D μ →
            ∀ ψ : State n, mass ψ = 1 →
              IsProbDist (P.physical select (Table.schedule D) μ ψ) ∧ IsProbDist (P.law ψ) ∧
                statDist (P.physical select (Table.schedule D) μ ψ) (P.law ψ) ≤ ε := by
  obtain ⟨a, b, h⟩ := output_threshold hN₀ hcR hp small
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h N ε hN hε he
  refine ⟨d, r, hd, hd', hr', ?_⟩
  intro n k s Loc Ω Y _ _ _ _ _ path μ hμ noise P select D size live ψ unit
  rw [← P.compile_correct select (d - 1)]
  exact hall path μ hμ noise (P.compile select) D size live _ (encode_mem _ _)
    ((encode_mass _ _).trans unit)

end LatticeSurgery.Seam.Parallel.Register.Logical
