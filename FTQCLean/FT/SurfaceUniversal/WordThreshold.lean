/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.Instrument
import FTQCLean.FT.SurfaceUniversal.LogicalProgram

/-!
# The surface-code threshold for Clifford + `T` words

A `Realization` of a lattice-surgery program on logical qubits is a noisy physical run of it:
one coordinate of the path per instruction, carrying the faults and the recorded bit of the
gadget of that instruction; complete Kraus operators that depend on the past only; an encoding
of the logical register; and, on the good paths, the law of each gadget: it acts on encoded
states as an unbiased multiple of the encoded Kraus operator of its instruction for the
recorded bit.

`Realization.statDist_le` bounds the distance between the law of the output of a realization
and the ideal law of the program by the probability that some gadget is not good.
`surface_threshold_words` is the threshold statement of Section 17.3.5 in the form of
Theorem 10.4: below the threshold, with a distance `d` and a factory level `r` logarithmic in
`N / ε`, every word over `{H, T, T†, CNOT}` of size at most `N` has a program of which every
realization, with gadgets failing only on witnessed fault sets, under local stochastic noise
has its output within `ε` of the Born distribution of the word.

## What a realization leaves to be constructed

The theorem holds for every realization; that the gadgets of the library (noisy merges and
splits, memory, the rotation of a patch, the delivery of `|T⟩` and `|Y⟩` by factories) form one
is not proved here: it needs their complete Kraus families and the scalars of their laws.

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
theorem statDist_le [Nonempty Θ] [Fintype Φ] [Fintype X] [DecidableEq X]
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
    (noise : IsLocalStochastic (pathLaw R.path μ) (fun _ => p)) :
    ∑ ω with ¬ ∀ t, R.good t ω, μ ω ≤ P.length * β := by
  have h := Witnessed.biUnion (fun _ => hp) univ (fun t _ => hW t)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine Witnessed.prob_le hμ noise (h.mono subset_rfl (fun ω hω => ?_) le_rfl)
  obtain ⟨t, ht⟩ := not_forall.mp hω
  exact ⟨t, mem_univ t, ht⟩

end Realization

open Classical in
/-- **The threshold for surface-code computation, for words over `{H, T, T†, CNOT}`**
(Section 17.3.5, in the form of Theorem 10.4). Below the threshold there are constants `a`, `b`
such that for every size `N` and every `ε` a distance `d` and a factory level `r` with
`d, 3 ^ r ≤ a log (N / ε) + b` suffice: every word `gl` with `6 |gl| + 2 |ι| ≤ N` has a
lattice-surgery program of at most `6 |gl| + 2 |ι|` instructions and an output function such
that, for every realization of the program whose gadgets are good except on fault sets
witnessed with the bound of `cG` operations at distance `d` and one factory of level `r`, and
every local stochastic noise of strength `p`, the law of the output is within `ε` in statistical
distance of the Born distribution of the circuit `gl` applied to `|0…0⟩`. -/
theorem surface_threshold_words {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∃ (P : List (GInstr (Option ι))) (out : (Fin P.length → F2) → ι → F2),
            P.length ≤ 6 * gl.length + 2 * Fintype.card ι ∧
            ∀ {Loc Θ Φ V : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Θ] [Nonempty Θ]
              [Fintype Φ] [Fintype V] [DecidableEq V] (R : Realization P Loc Θ Φ V)
              (region : Fin P.length → Finset Loc),
              (∀ t, Witnessed R.path (fun _ => p) (region t) (fun ω => ¬ R.good t ω)
                (cG * uniformBound c Δ p d +
                  factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r)) →
              ∀ (ν : (Fin P.length → Φ) → ℝ) (φ : (Option ι → F2) → ℂ),
                (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
                IsLocalStochastic (pathLaw R.path (R.μ ν φ)) (fun _ => p) →
                statDist (R.outputLaw ν out φ) (CompilingBudget.born
                  (CompilingBudget.circuitOut (gl.reverse.map MagicRealize.RGate.mat).prod
                    (EuclideanSpace.single 0 1))) ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_numbers hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hbound⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, fun {ι} _ _ gl hgl => ?_⟩
  obtain ⟨P, out, hlen, hlaw⟩ := exists_program gl
  refine ⟨P, out, hlen, fun {Loc Θ Φ V} _ _ _ _ _ _ _ R region hW ν φ hν hν1 hφ noise => ?_⟩
  rw [show CompilingBudget.born _ = progLaw P out φ from funext fun x => (hlaw φ hφ x).symm]
  refine (R.statDist_le ν hν hν1 out φ hφ).trans <| (R.prob_not_good_le hp.le region hW _
    (fun ω => mul_nonneg (hν _) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)) noise).trans ?_
  have hU : 0 ≤ uniformBound c Δ p d := by
    unfold uniformBound
    exact clusterBound_nonneg (by positivity) hr
  have hF : 0 ≤ factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r :=
    factoryBound_nonneg hε₀.le (mul_nonneg hcR hU) r
  have hPN : (P.length : ℝ) ≤ N := by exact_mod_cast hlen.trans hgl
  calc (P.length : ℝ) * (cG * uniformBound c Δ p d +
        factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r)
      ≤ N * (cG * uniformBound c Δ p d +
        factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r) :=
        mul_le_mul_of_nonneg_right hPN (by positivity)
    _ ≤ ε := by linarith

end SurfaceComputation
