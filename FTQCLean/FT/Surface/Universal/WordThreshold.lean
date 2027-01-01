/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Computation
import FTQCLean.FT.Surface.Universal.Instrument
import FTQCLean.FT.Surface.Universal.LogicalProgram

/-!
# Noisy realizations of a lattice-surgery program

A `Realization` of a lattice-surgery program on logical qubits is a noisy physical run of it:
one coordinate of the path per instruction, carrying the faults and the recorded bit of the
gadget of that instruction; complete Kraus operators that depend on the past only; an encoding
of the logical register; and, on the good paths, the law of each gadget: it acts on encoded
states as an unbiased multiple of the encoded Kraus operator of its instruction for the
recorded bit.

* `Realization.statDist_le`: the distance between the law of the output of a realization and the
  ideal law of the program is at most the probability that some gadget is not good.
* `Realization.prob_not_good_le`: this probability is at most the number of instructions times
  the weight of a gadget, under local stochastic noise.

`Realization.ofGadgets` (`FTQCLean.FT.Surface.Universal.RealRun`) builds the realization of a
program from gadgets of its instructions, and `Src.surface_threshold_words_had` is the threshold
theorem.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13)) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

variable {κ : Type} [Fintype κ] [DecidableEq κ]

open Classical in
/-- **A noisy physical run of a lattice-surgery program.** The path of a run has one coordinate
in `Θ` per instruction, with its faults `flt` and its recorded bit `bit`; `A t ω` is the
operator applied by the gadget of instruction `t`. -/
structure Realization (P : List (GInstr κ)) (Loc Θ Φ V : Type) [Fintype Θ] [Fintype V]
    [DecidableEq V] where
  /-- The fault path of a run. -/
  path : (Fin P.length → Θ) → Finset Loc
  /-- The faults of a coordinate. -/
  flt : Θ → Φ
  /-- The recorded bit of a coordinate. -/
  bit : Θ → F2
  /-- The operator of the gadget of instruction `t`. -/
  A : Fin P.length → (Fin P.length → Θ) → Matrix V V ℂ
  /-- The operator of a gadget depends on the path up to its own coordinate only. -/
  causal : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → A t ω = A t ω'
  /-- For every past and every fault the operators of a gadget are a complete Kraus family. -/
  complete : ∀ t ω (f : Φ) (ψ : V → ℂ),
    ∑ θ with flt θ = f, vecNormSq (A t (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ
  /-- The encoding of the logical register. -/
  enc : ((κ → F2) → ℂ) →ₗ[ℂ] (V → ℂ)
  /-- The encoding preserves the norm. -/
  enc_norm : ∀ φ, vecNormSq (enc φ) = vecNormSq φ
  /-- The gadget of instruction `t` is good on the run. -/
  good : Fin P.length → (Fin P.length → Θ) → Prop
  /-- The scalar of the gadget of instruction `t` on the run. -/
  c : Fin P.length → (Fin P.length → Θ) → ℂ
  /-- The scalar and the good event of a gadget depend on the path up to its coordinate only. -/
  causal_c : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω')
  /-- The scalars are unbiased: for every past, fault and recorded bit, the good continuations
  have total squared scalar at most one. -/
  unbiased : ∀ t ω (f : Φ) (l : F2),
    ∑ θ with flt θ = f ∧ bit θ = l ∧ good t (Function.update ω t θ),
      Complex.normSq (c t (Function.update ω t θ)) ≤ 1
  /-- **The law of a gadget**: on a good run it acts on encoded states as its scalar times the
  encoded Kraus operator of its instruction for the recorded bits. -/
  law : ∀ t ω, good t ω → ∀ φ : (κ → F2) → ℂ,
    A t ω *ᵥ enc φ = c t ω • enc (progOp P t (fun s => bit (ω s)) *ᵥ φ)

namespace Realization

variable {P : List (GInstr κ)} {Loc Θ Φ V X : Type} [Fintype Θ] [Fintype V] [DecidableEq V]

/-- The law of the runs of a realization from the encoded state `φ`: the law `ν` of the word of
faults times the Born weight of the path. -/
def μ (R : Realization P Loc Θ Φ V) (ν : (Fin P.length → Φ) → ℝ) (φ : (κ → F2) → ℂ)
    (ω : Fin P.length → Θ) : ℝ :=
  ν (fun t => R.flt (ω t)) * vecNormSq (runProd P.length R.A ω *ᵥ R.enc φ)

/-- The law of the output `out` of the records of a realization. -/
def outputLaw [DecidableEq X] (R : Realization P Loc Θ Φ V) (ν : (Fin P.length → Φ) → ℝ)
    (out : (Fin P.length → F2) → X) (φ : (κ → F2) → ℂ) (x : X) : ℝ :=
  ∑ ω with out (fun t => R.bit (ω t)) = x, R.μ ν φ ω

open Classical in
/-- **The output of a realization is close to the ideal output of the program**: the
statistical distance is at most the probability that some gadget is not good. -/
theorem statDist_le [Nonempty (Fin P.length → Θ)] [Fintype Φ] [Fintype X] [DecidableEq X]
    (R : Realization P Loc Θ Φ V) (ν : (Fin P.length → Φ) → ℝ) (hν : ∀ f, 0 ≤ ν f)
    (hν1 : ∑ f, ν f = 1) (out : (Fin P.length → F2) → X) (φ : (κ → F2) → ℂ)
    (hφ : vecNormSq φ = 1) :
    statDist (R.outputLaw ν out φ) (progLaw P out φ) ≤
      ∑ ω with ¬ ∀ t, R.good t ω, R.μ ν φ ω :=
  causal_statDist_le (W := κ → F2) P.length R.A R.flt R.bit R.causal R.complete R.enc
    R.enc_norm (progOp P) R.c R.good R.causal_c
    (fun t ω f l => by convert R.unbiased t ω f l) R.law ν hν hν1 out φ hφ
    (sum_vecNormSq_progOp P φ ▸ hφ)

open Classical in
/-- **The probability that some gadget is not good.** If the event that gadget `t` is not good
is witnessed by fault sets in `region t` with bound `β`, then under local stochastic noise of
strength `p` on the fault path the probability that some gadget is not good is at most the
number of instructions times `β`. -/
theorem prob_not_good_le [Fintype Loc] [DecidableEq Loc] (R : Realization P Loc Θ Φ V)
    {p β : ℝ} (hp : 0 ≤ p) (region : Fin P.length → Finset Loc)
    (hW : ∀ t, Witnessed R.path (fun _ => p) (region t) (fun ω => ¬ R.good t ω) β)
    (μ : (Fin P.length → Θ) → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight R.path μ) (fun _ => p)) :
    ∑ ω with ¬ ∀ t, R.good t ω, μ ω ≤ P.length * β := by
  have h := Witnessed.biUnion (fun _ => hp) univ (fun t _ => hW t)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine Witnessed.prob_le hμ noise (h.mono subset_rfl (fun ω hω => ?_) le_rfl)
  obtain ⟨t, ht⟩ := not_forall.mp hω
  exact ⟨t, mem_univ t, ht⟩

end Realization

end SurfaceComputation
