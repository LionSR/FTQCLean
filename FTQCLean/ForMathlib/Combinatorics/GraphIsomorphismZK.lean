/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.GraphNonIsomorphism

/-!
# Zero-knowledge proof of graph isomorphism

The Goldreich–Micali–Wigderson protocol for proving that `x₁` lies in the orbit of `x₀` under a
finite group action, with witness `σ` such that `x₁ = σ • x₀`:

1. the prover draws `π ∈ G` and commits to `H = π • x₀`;
2. the verifier sends a bit `b`;
3. the prover answers `ρ = π` if `b = 0`, and `ρ = π σ⁻¹` if `b = 1`;
4. the verifier accepts iff `ρ • x_b = H`.

## Main results

* `complete`: honest transcripts are accepting.
* `extract`: **special soundness** — accepting answers to both challenges for one commitment
  yield a witness `ρ₁⁻¹ ρ₀`.
* `unique_challenge`: if `x₀, x₁` lie in different orbits, a cheating prover can answer at most
  one challenge per commitment (soundness error `1/2` per round).
* `hvzk`: **honest-verifier perfect zero knowledge** — for every challenge the honest transcript
  distribution equals that of the simulator `ρ ↦ (ρ • x_b, b, ρ)`, which does not use `σ`.

Applied to `Perm V` acting on adjacency matrices (`GNI` instance), this is the zero-knowledge
proof for graph isomorphism.
-/

open Finset

namespace GIZK

variable {G X : Type*} [Group G] [MulAction G X]

/-- The verifier's check. -/
def Accepts (x : Bool → X) (H : X) (b : Bool) (ρ : G) : Prop := ρ • x b = H

/-- The honest prover's response. -/
def response (σ π : G) (b : Bool) : G := if b then π * σ⁻¹ else π

/-- The honest transcript `(H, b, ρ)`. -/
def honest (x : Bool → X) (σ π : G) (b : Bool) : X × Bool × G :=
  (π • x false, b, response σ π b)

/-- The simulator: choose the answer first, then the matching commitment. -/
def sim (x : Bool → X) (b : Bool) (ρ : G) : X × Bool × G := (ρ • x b, b, ρ)

/-- **Completeness.** -/
theorem complete {x : Bool → X} {σ : G} (hσ : x true = σ • x false) (π : G) (b : Bool) :
    Accepts x (π • x false) b (response σ π b) := by
  cases b
  · rfl
  · simp only [Accepts, response, ↓reduceIte, hσ, mul_smul, inv_smul_smul]

/-- **Special soundness.**  Answers to both challenges for the same commitment yield a
witness. -/
theorem extract {x : Bool → X} {H : X} {ρ₀ ρ₁ : G} (h₀ : Accepts x H false ρ₀)
    (h₁ : Accepts x H true ρ₁) : x true = (ρ₁⁻¹ * ρ₀) • x false := by
  unfold Accepts at h₀ h₁
  rw [mul_smul, h₀, ← h₁, inv_smul_smul]

/-- **Soundness.**  If `x₀` and `x₁` lie in different orbits, then for any commitment at most one
challenge can be answered. -/
theorem unique_challenge {x : Bool → X} (hx : ∀ σ : G, x true ≠ σ • x false) {H : X}
    {ρ₀ ρ₁ : G} (h₀ : Accepts x H false ρ₀) : ¬Accepts x H true ρ₁ :=
  fun h₁ => hx _ (extract h₀ h₁)

/-- The simulator's transcripts are accepting. -/
theorem sim_accepts (x : Bool → X) (b : Bool) (ρ : G) :
    Accepts x (sim x b ρ).1 (sim x b ρ).2.1 (sim x b ρ).2.2 := rfl

/-- **Honest-verifier perfect zero knowledge.**  For each challenge `b`, the honest transcript
over a uniform `π` has the same distribution as the simulator over a uniform `ρ`: every
statistic `f` has the same sum over both. -/
theorem hvzk [Fintype G] {β : Type*} [AddCommMonoid β] {x : Bool → X} {σ : G}
    (hσ : x true = σ • x false) (b : Bool) (f : X × Bool × G → β) :
    ∑ π : G, f (honest x σ π b) = ∑ ρ : G, f (sim x b ρ) := by
  cases b
  · rfl
  · refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun π => ?_
    simp only [honest, sim, response, ↓reduceIte, Equiv.coe_mulRight, hσ, mul_smul,
      inv_smul_smul]

/-- Graph isomorphism: the witness is a relabelling `σ` with `B = σ • A`. -/
theorem gi_complete {V : Type*} {A B : V → V → Bool} {σ : Equiv.Perm V} (hσ : B = σ • A)
    (π : Equiv.Perm V) (b : Bool) :
    Accepts (fun b => if b then B else A) (π • A) b (response σ π b) :=
  complete (x := fun b => if b then B else A) (by simpa using hσ) π b

end GIZK
