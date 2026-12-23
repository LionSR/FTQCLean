/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.CoarsenedRecoveryLaw
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Examples

/-!
# Measured native recovery controlled by physical child flags

This is a use of the counting theorem on the actual native ledger.
The physical model here installs a local replacement **only** at a
nonsparse child. It does not assert that a concatenated polynomial
implementation of that child has been reduced to such a replacement.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets PhysicalClock ChildClock

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A B Ω R : Type} [DecidableEq B] [Fintype B] [Fintype A] [DecidableEq A]
  [Fintype Ω] [Fintype R] {t n m r : ℕ}

local notation "Q" => (ZMod p × ZMod p)

variable (c : Fin t → f.PhysicalClock w ↪ B) (s : ReadClock I p B) (hp : 0 < f.degree)

/-- An arbitrary controller defined only on actual microscopic input
pairs. The default instrument is used only on inconsistent zero-mass
rows of the extended law. -/
def fillRows (mark : Finset A → Finset B)
    (d : ∀ x : Finset A × Ω, f.Machine c s hp (mark x.1))
    (y : Finset B × (Finset A × Ω)) : f.Machine c s hp y.1 :=
  if h : mark y.2.1 = y.1 then h ▸ d y.2 else f.omissionsMachine hp c s y.1

omit [Fintype B] [Fintype A] [DecidableEq A] [Fintype Ω] in
theorem fillRows_eq (mark : Finset A → Finset B)
    (d : ∀ x : Finset A × Ω, f.Machine c s hp (mark x.1)) (x : Finset A × Ω) :
    f.fillRows c s hp mark d (mark x.1, x) = d x := by
  simp [fillRows]

theorem factory_from_clocks (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (trees : B → ChildClock m A r) (k : ℕ) {μ : ℕ}
    (hm : ReuseLE (forest trees) μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ)
    (d : ∀ x : Finset A × Ω, f.Machine c s hp (coarse (forest trees) k x.1))
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      let F := coarse (forest trees) k x.1
      readoutCQ i (f.outputBlocks s F (d x).read c
        (f.compileControl hp c F (d x).control) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤
      2 * f.loss c s (bound m k q r) := by
  let mark := coarse (forest trees) k
  let g := f.fillRows c s hp mark d
  let obs (y : Finset B × (Finset A × Ω)) :=
    readoutCQ i (f.outputBlocks s y.1 (g y).read c
      (f.compileControl hp c y.1 (g y).control) ψ)
  have he := joint_sum law trees k hm hq hq1 hr obs
  have hh := f.factory_accuracy c s hp i (joint law trees k hm hq hq1 hr)
    (bound m k q r) (fun _ => le_rfl) g ψ hψ
  dsimp only at hh ⊢
  rw [he] at hh
  simpa only [obs, g, mark, fillRows_eq] using hh

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
