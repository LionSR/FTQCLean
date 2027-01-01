/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.BornError
import FTQCLean.FT.CircuitMemory.TimeVarying.FaultSets

/-!
# Bounds on the decoded error of an extraction circuit

By `FT/CircuitMemory/TimeVarying/BornError.lean` the decoded error of a logical experiment is at
most the failure probability of the decoder, with equality on the product input. So the bounds for
decoders give:

* below threshold, the decoded error of cluster decoding is at most
  `clusterBound M Δ D p = O(M p^⌈D/2⌉)`, on every input and for every local-stochastic noise;
* minimum-weight decoding is within `C(M, ⌈D/2⌉) p^⌈D/2⌉`, with no threshold condition;
* if `n` logical operators of weight `N` flip the same observables and have their faults at
  different locations, no decoder does better than `(1 - (1 - a)^n) / 2` on the product input under
  depolarizing noise, where `a = depolTerm N k p` is of order `p^k` and `N ≤ 2k`.

If the distance is attained by such operators, one per round, these bounds show that the decoded
error is `Θ(T p^⌈D/2⌉)`. All bounds hold for the experiment in both bases.

## Main definitions

* `TVExtraction.IsExperiment`: the conditions on the schedule, the kept comparisons and the
  observables.

## Main results

* `TVExtraction.IsExperiment.bornErr_le_clusterBound`: **the threshold bound**.
* `TVExtraction.IsExperiment.bornErr_le_choose`: the union bound for minimum-weight decoding.
* `TVExtraction.IsExperiment.rounds_le_bornErr`: **the lower bound for every decoder**.
* `TVExtraction.IsExperiment.sum_le_bornErr`: a lower bound for minimum-weight decoding, for every
  noise.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- The schedule `S`, the excluded comparisons `E` and the observables `W` define a logical
experiment on the inputs stabilized by `B`, with at most `cX` slots of `X`-checks and `cZ` slots of
`Z`-checks at every qubit. -/
structure IsExperiment (S : TSched V T) (B : LinearCode F2 V)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (cX cZ : ℕ) : Prop where
  /-- Every round measures a subset of the slots of the layout. -/
  isSub : S.IsSub
  /-- A kept comparison compares equal checks. -/
  const : ∀ d ∉ E, ConstAt S d
  /-- A kept comparison is deterministic on the inputs. -/
  det : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2)
  /-- An observable measures its data region at the start, on every input. -/
  obs : ∀ o, DetCond ⊥ (W o)
  card_sX_le : ∀ q, (univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
    S.sh.sX p.1 p.2 = some q).card ≤ cX
  card_sZ_le : ∀ q, (univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
    S.sh.sZ p.1 p.2 = some q).card ≤ cZ

namespace IsExperiment

variable {B : LinearCode F2 V} {E : Finset (Fin (T + 2) × Fin S.sh.nZ)}
  {W : O → Fin (circT S).numMeas → F2} {cX cZ : ℕ} (h : IsExperiment S B E W cX cZ)
  {dec : Decoder (memDemTM S E W)} (b : CheckBasis) {D : ℕ} (hD1 : 1 ≤ D)
  (hdist : (memDemTM S E W).DistGE D) {ψ : (Qb V S.sh T → F2) → ℂ}
  {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ}
include h

include hD1 hdist in
/-- **The threshold bound.** Below the threshold `(2 e Δ)⁻²`, on every input and for every
local-stochastic noise of strength `p`, the decoded law is the Born law up to the cluster bound, for
the number of fault mechanisms, the degree `Δ = memDelta w cX cZ` and the circuit distance `D`. -/
theorem bornErr_le_clusterBound (hdec : dec.IsClusterHalving)
    (hψ : ψ ∈ (inputCode S.sh T b B).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hw : IsLocalStochastic wt fun _ => p) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    bornErr S b E W dec ψ wt ≤
      clusterBound (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T)) (memDelta S.sh.W cX cZ) D p :=
  (bornErr_le_failProb b h.det h.obs dec hw.nonneg hw.sum_eq_one hψ hnorm).trans
    (hdec.failProb_le_clusterBound
      (degree_memDemTM_le h.isSub E h.const W h.card_sX_le h.card_sZ_le) (one_le_memDelta _ _ _)
      hdist hD1 hw hp0 hp)

include hD1 hdist in
/-- **The union bound for minimum-weight decoding**, for every local-stochastic noise and every
strength `p`. -/
theorem bornErr_le_choose (hdec : dec.IsMinWeight)
    (hψ : ψ ∈ (inputCode S.sh T b B).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (hw : IsLocalStochastic wt fun _ => p) (hp0 : 0 ≤ p) :
    bornErr S b E W dec ψ wt ≤
      ((Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T)).choose ((D + 1) / 2) : ℝ) *
        p ^ ((D + 1) / 2) :=
  (bornErr_le_failProb b h.det h.obs dec hw.nonneg hw.sum_eq_one hψ hnorm).trans
    (hdec.failProb_le_choose hdist hD1 hw hp0)

variable (dec) in
/-- **The lower bound for every decoder.** Let the sets `G i`, `i ∈ 𝓑`, of `N` faults trigger no
detector and all flip the same nonempty set `v` of observables, and let the faults of all these sets
be at different locations. Under depolarizing noise of strength `p`, every decoder has error at
least `(1 - (1 - depolTerm N k p)^|𝓑|) / 2` on the product input, for every `k`. -/
theorem rounds_le_bornErr {ι : Type*} (G : ι → Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T))
    (𝓑 : Finset ι)
    (hinj : ∀ i ∈ 𝓑, Set.InjOn (mechLoc (S := S.sh) (T := T)) (G i : Set _))
    (hdisj : ∀ i ∈ 𝓑, ∀ j ∈ 𝓑, i ≠ j → Disjoint ((G i).image (mechLoc (S := S.sh) (T := T)))
      ((G j).image (mechLoc (S := S.sh) (T := T))))
    {v : O → F2} (hv : v ≠ 0) (hH : ∀ i ∈ 𝓑, (memDemTM S E W).H *ᵥ F2.indicator (G i) = 0)
    (hL : ∀ i ∈ 𝓑, (memDemTM S E W).L *ᵥ F2.indicator (G i) = v) {N : ℕ}
    (hN : ∀ i ∈ 𝓑, (G i).card = N) (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - (1 - depolTerm N k p) ^ 𝓑.card) / 2 ≤
      bornErr S b E W dec (basisInput S.sh T b) (depolWeight S.sh T p) := by
  classical
  have hw := isLocalStochastic_depolWeight (S := S.sh) (T := T) hp0 hp1
  rw [bornErr_basisInput b h.det h.obs dec hw.nonneg hw.sum_eq_one]
  refine dec.rounds_le_failProb G 𝓑 hinj hdisj hv hH hL hN k (by positivity) (by linarith) hp0 hp1
    fun l => ?_
  have hc : ((univ.filter fun μ : Mech V S.sh.nX S.sh.nZ S.sh.W T => mechLoc μ = l).card : ℝ) ≤
      16 := by exact_mod_cast card_fiber_mechLoc_le (S := S.sh) (T := T) l
  rw [sum_const, nsmul_eq_mul]
  nlinarith

variable (dec) in
/-- **One logical operator** of `N` faults at different locations already gives every decoder an
error of at least `depolTerm N k p / 2`. -/
theorem depolTerm_le_bornErr {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hinj : Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set _))
    (hG : (memDemTM S E W).IsLogical (F2.indicator G)) (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolTerm G.card k p / 2 ≤
      bornErr S b E W dec (basisInput S.sh T b) (depolWeight S.sh T p) := by
  have h := h.rounds_le_bornErr dec b (fun _ : Unit => G) univ (fun _ _ => hinj)
    (fun _ _ _ _ h => absurd rfl h) hG.2 (fun _ _ => hG.1) (fun _ _ => rfl) (fun _ _ => rfl) k
    hp0 hp1
  rwa [card_univ, Fintype.card_unit, pow_one, sub_sub_cancel] at h

include hdist in
/-- **The lower bound for minimum-weight decoding under any noise.** If the faults `G` form a
logical operator, the decoder fails on every subset of `G` that misses less than `D / 2` of them. -/
theorem sum_le_bornErr (hdec : dec.IsMinWeight) (hw0 : ∀ F, 0 ≤ wt F) (hw1 : ∑ F, wt F = 1)
    {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hG : (memDemTM S E W).IsLogical (F2.indicator G)) :
    ∑ Y ∈ G.powerset with 2 * (G \ Y).card < D, wt Y ≤
      bornErr S b E W dec (basisInput S.sh T b) wt := by
  classical
  rw [bornErr_basisInput b h.det h.obs dec hw0 hw1]
  refine dec.sum_le_failProb hw0 _ fun Y hY => ?_
  obtain ⟨hYG, hY⟩ := mem_filter.1 hY
  refine hdec.fails_of_half hdist (c := F2.indicator (G \ Y)) ?_
    (by rwa [F2.hammingNorm_indicator])
  rwa [F2.indicator_add_of_disjoint disjoint_sdiff, union_sdiff_of_subset (mem_powerset.1 hYG)]

end IsExperiment

end TVExtraction
