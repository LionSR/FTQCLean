/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.OutputLaw

/-!
# Causal instruments: the Born law of a run and its distance from the ideal law

A run of `n` steps is described by a path `ω : Fin n → Θ`; the coordinate `ω t` carries the
faults `flt (ω t)` and the record `rec (ω t)` of step `t`, and the operator `A t ω` of step `t`
depends on the coordinates up to `t` only. If, for every past and every fault, the operators of
a step are a complete Kraus family, the run is a quantum instrument for every word of faults
(`sum_vecNormSq_runProd_eq`); this constructs the `BornRun` of a sequence of steps
(`BornRun.ofCausal`). If moreover on the good paths every step acts on encoded states as an
unbiased multiple of an ideal operation selected by the records, the law of the output is
within the probability of the bad paths of the ideal law (`causal_statDist_le`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 and Theorem 10.4 (the output distribution of the simulation).
-/

open Finset Matrix

namespace SurfaceComputation

section Causal

variable {V W Θ Φ R X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype Θ]

-- SKEL unit=g17.su3_instrument size=M route=induction on n, last coordinate split by Fin.snoc
/-- **Completeness of a causal run.** If the operator of step `t` depends on the path up to `t`
only and, for every path and every fault `f`, the operators of step `t` with fault `f` preserve
the total squared norm of every vector, then for every word of faults the operators of the
paths with these faults preserve the total squared norm. -/
theorem sum_vecNormSq_runProd_eq [Nonempty Θ] [DecidableEq Φ] (n : ℕ)
    (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (flt : Θ → Φ)
    (hA : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → A t ω = A t ω')
    (hcomp : ∀ t ω (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f, vecNormSq (A t (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (f : Fin n → Φ) (ψ : V → ℂ) :
    ∑ ω with ∀ t, flt (ω t) = f t, vecNormSq (runProd n A ω *ᵥ ψ) = vecNormSq ψ := by
  sorry

-- SKEL unit=g17.su3_instrument size=S route=runOp is a runProd, then sum_vecNormSq_runProd_eq
/-- **Completeness of a sequence of steps on causal paths**: the statement of
`sum_vecNormSq_runProd_eq` for the operators `Step.runOp` of a list of steps on the paths
`Fin k → Θ`, the fault pattern of a path being the word of the faults of its coordinates. -/
theorem sum_vecNormSq_runOp_eq [Nonempty Θ] [DecidableEq Φ] {S : Submodule ℂ (V → ℂ)} {k : ℕ}
    (l : List (Step (Fin k → Θ) V S)) (hk : l.length = k) (flt : Θ → Φ)
    (hA : ∀ (t : Fin k) (ω ω' : Fin k → Θ), (∀ s ≤ t, ω s = ω' s) →
      (l.get (t.cast hk.symm)).op ω = (l.get (t.cast hk.symm)).op ω')
    (hcomp : ∀ (t : Fin k) (ω : Fin k → Θ) (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f,
        vecNormSq ((l.get (t.cast hk.symm)).op (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (f : Fin k → Φ) (ψ : V → ℂ) :
    ∑ ω with (fun t => flt (ω t)) = f, vecNormSq (Step.runOp l ω *ᵥ ψ) = vecNormSq ψ := by
  sorry

/-- **The Born run of a sequence of steps with complete operators.** On the paths `Fin k → Θ`,
if every step is causal and its operators are complete for every past and every fault, the
sequence is a `BornRun` for every law `ν` of the words of faults and every normalized initial
code state. -/
noncomputable def BornRun.ofCausal [Nonempty Θ] [Fintype Φ] [DecidableEq Φ]
    {S : Submodule ℂ (V → ℂ)} {k : ℕ} (l : List (Step (Fin k → Θ) V S)) (hk : l.length = k)
    (flt : Θ → Φ)
    (hA : ∀ (t : Fin k) (ω ω' : Fin k → Θ), (∀ s ≤ t, ω s = ω' s) →
      (l.get (t.cast hk.symm)).op ω = (l.get (t.cast hk.symm)).op ω')
    (hcomp : ∀ (t : Fin k) (ω : Fin k → Θ) (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f,
        vecNormSq ((l.get (t.cast hk.symm)).op (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (ν : (Fin k → Φ) → ℝ) (hν : ∀ f, 0 ≤ ν f) (hν1 : ∑ f, ν f = 1)
    (out : (Fin k → Θ) → X) (Ψ : V → ℂ) (hΨ : Ψ ∈ S) (hΨ1 : vecNormSq Ψ = 1) :
    BornRun l (Fin k → Φ) X where
  ν := ν
  ν_nonneg := hν
  ν_sum := hν1
  fault ω t := flt (ω t)
  out := out
  Ψ := Ψ
  mem := hΨ
  complete f := by rw [sum_vecNormSq_runOp_eq l hk flt hA hcomp f Ψ, hΨ1]

/-- The law of the output of a causal run from the state `ψ`: the faults have the law `ν`, a
path has its Born weight, and the output is the function `out` of the word of records. -/
def causalLaw [DecidableEq X] (n : ℕ) (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (flt : Θ → Φ)
    (rec : Θ → R) (ν : (Fin n → Φ) → ℝ) (out : (Fin n → R) → X) (ψ : V → ℂ) (x : X) : ℝ :=
  ∑ ω with out (fun t => rec (ω t)) = x,
    ν (fun t => flt (ω t)) * vecNormSq (runProd n A ω *ᵥ ψ)

/-- The law of the output of the ideal instrument `l ↦ runProd n M l` from the state `φ`. -/
def idealLaw [Fintype R] [DecidableEq X] (n : ℕ) (M : Fin n → (Fin n → R) → Matrix W W ℂ)
    (out : (Fin n → R) → X) (φ : W → ℂ) (x : X) : ℝ :=
  ∑ l with out l = x, vecNormSq (runProd n M l *ᵥ φ)

open Classical in
-- SKEL unit=g17.su3_instrument size=M route=sum_abs_outputLaw_sub_le, domination on range enc
/-- **The output law of a causal run is close to the ideal law.** Let the steps be causal with
complete operators. Let `enc` be a norm-preserving encoding of an ideal register and suppose
that on good paths step `t` acts on encoded states as `c t ω` times the encoded ideal operation
`M t` of the records, with scalars that are causal and unbiased: for every past, fault and
record, the good continuations have total squared scalar at most one. If the ideal instrument
is complete on the normalized state `φ`, the law of the output of the run from `enc φ` is within
the probability of the paths that are not good, in statistical distance, of the ideal law. -/
theorem causal_statDist_le [Nonempty Θ] [Fintype Φ] [Fintype R] [Fintype X] [DecidableEq X]
    (n : ℕ) (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (flt : Θ → Φ) (rec : Θ → R)
    (hA : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → A t ω = A t ω')
    (hcomp : ∀ t ω (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f, vecNormSq (A t (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)) (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (M : Fin n → (Fin n → R) → Matrix W W ℂ) (c : Fin n → (Fin n → Θ) → ℂ)
    (good : Fin n → (Fin n → Θ) → Prop)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (hlaw : ∀ t ω, good t ω → ∀ φ : W → ℂ,
      A t ω *ᵥ enc φ = c t ω • enc (M t (fun s => rec (ω s)) *ᵥ φ))
    (ν : (Fin n → Φ) → ℝ) (hν : ∀ f, 0 ≤ ν f) (hν1 : ∑ f, ν f = 1)
    (out : (Fin n → R) → X) (φ : W → ℂ) (hφ : vecNormSq φ = 1)
    (hM : ∑ l, vecNormSq (runProd n M l *ᵥ φ) = 1) :
    statDist (causalLaw n A flt rec ν out (enc φ)) (idealLaw n M out φ) ≤
      ∑ ω with ¬ ∀ t, good t ω, ν (fun t => flt (ω t)) * vecNormSq (runProd n A ω *ᵥ enc φ) := by
  sorry

end Causal

end SurfaceComputation
