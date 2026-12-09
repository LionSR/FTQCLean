/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadGateChain

/-!
# The chain of memory and gate stages followed by a transversal readout

Gottesman's constant-overhead protocol ends every logical block with a transversal measurement,
decoded classically (Gottesman, `arXiv:1310.2984v3`, Main Theorem 1, lines 139–154, and
Section 6, lines 441–502, where the outcomes of the transversal measurements of a teleported
gate and of the final logical measurement are decoded on their classically computed syndrome).
This file runs the chain of memory and teleported-gate stages of
`FT/ConstantOverheadGateChain.lean` at the level of Pauli frames and appends that readout: the
logical outcome of the run is a function `GateChain.outcome` of the sample, and its law is
compared with the law of the ideal logical outcome by a coupling, with no hypothesis relating
an output law to the chain.

## Main definitions

* `CircuitMemory.GateChain.Readout`: the data of the final readout: the ideal final outcome
  string, the logical readout map, and the readout flips with a region containing them.
* `CircuitMemory.GateChain.outcome`: the logical outcome of the run, the logical readout of the
  outcome string (ideal string plus the residual after `N` stages plus the readout flips)
  corrected by small-set-flip on its classically computed syndrome.

## Main statements

* `ComposableFT.tvDist_map_le_of_agree`: the coupling bound, the laws of two random variables on
  one probability space are within total variation the probability that they differ.
* `CircuitMemory.IsSSFSector.outcome_eq_of_not_fails`: deterministically, if the chain has not
  failed and the last region together with the readout flips is sparse, the logical outcome is
  the ideal one.
* `CircuitMemory.IsSSFSector.gateChain_outcome_tv_le`: the law of the logical outcome is within
  total variation the initial failure probability plus `∑_{k < N} (T ε + [k ∈ gate] (δ k + ε))`
  plus one more Peierls bound `ε` for the final readout of the law of the ideal logical outcome.

**Scope restriction (frame level; initial block; one sector):** the ideal run is represented by
its ideal outcome strings as data (the strings `ideal k` of the gates and the final string
`final`), whose zero syndrome is a hypothesis (`hideal`, `hfin`), not by a state; the comparison
is a coupling, the actual and ideal outcomes being functions of the same sample. Equality of the
outcomes needs the initial residual to be supported in the initial region up to a stabilizer:
in the circuit statements the block starts perfect (`init = 0`, `initReg = ∅`), since a residual
`Z̄` on the initial block would change the outcome without being detected. One sector of errors
is treated (the `Z`-errors read by a transversal `X`-basis measurement in the instances); for a
circuit of CSS-preserving gates ending with a transversal `X`-basis readout only the `Z`-error
sector affects the outcome, which is a remark here, not a theorem. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`, section *The run of the chain*.
-/

open Finset Matrix

namespace ComposableFT

open Classical in
/-- **The coupling bound**: the laws of two random variables `f`, `g` on one probability space
are within total variation the probability that they differ (`w` need not be normalized). -/
theorem tvDist_map_le_of_agree {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (f g : Ω → α) :
    tvDist (fun x ↦ ∑ ω with f ω = x, w ω) (fun x ↦ ∑ ω with g ω = x, w ω) ≤
      ∑ ω with f ω ≠ g ω, w ω := by
  rw [tvDist_eq_half_mul]
  have key : ∀ x, |∑ ω with f ω = x, w ω - ∑ ω with g ω = x, w ω| ≤
      ∑ ω with f ω ≠ g ω, (if f ω = x then w ω else 0) +
        ∑ ω with f ω ≠ g ω, (if g ω = x then w ω else 0) := by
    intro x
    have e : ∑ ω with f ω = x, w ω - ∑ ω with g ω = x, w ω =
        ∑ ω with f ω ≠ g ω, (if f ω = x then w ω else 0) -
          ∑ ω with f ω ≠ g ω, (if g ω = x then w ω else 0) := by
      rw [sum_filter, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ ↦ ?_
      by_cases h : f ω = g ω
      · simp [h]
      · simp [h]
    rw [e]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sum_nonneg fun ω _ ↦ by split_ifs <;> simp [hw0]),
      abs_of_nonneg (sum_nonneg fun ω _ ↦ by split_ifs <;> simp [hw0])]
  have hsum : ∀ h : Ω → α, ∑ x, ∑ ω with f ω ≠ g ω, (if h ω = x then w ω else 0) =
      ∑ ω with f ω ≠ g ω, w ω := fun h ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun ω _ ↦ by simp
  calc (1 / 2) * ∑ x, |∑ ω with f ω = x, w ω - ∑ ω with g ω = x, w ω|
      ≤ (1 / 2) * ∑ x, (∑ ω with f ω ≠ g ω, (if f ω = x then w ω else 0) +
          ∑ ω with f ω ≠ g ω, (if g ω = x then w ω else 0)) := by
        gcongr with x
        exact key x
    _ = ∑ ω with f ω ≠ g ω, w ω := by
        rw [sum_add_distrib, hsum f, hsum g]
        ring

end ComposableFT

namespace CircuitMemory

open SmallSetFlip ConstantOverheadCircuit ComposableFT

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

/-- **The final readout of a chain** (Gottesman `1310.2984v3`, Section 6: a block is finally
measured transversally and the outcomes are decoded classically): the ideal final outcome
string `final` (the outcome string of the block in the absence of errors), the logical readout
`logical` of a corrected outcome string, the readout flips `flip`, and a set `flipReg`
containing them. -/
structure GateChain.Readout (Ω Q K : Type*) where
  /-- The ideal final outcome string. -/
  final : Ω → Q → F2
  /-- The logical readout of a corrected outcome string. -/
  logical : (Q → F2) →ₗ[F2] (K → F2)
  /-- The readout flips. -/
  flip : Ω → Q → F2
  /-- A set containing the readout flips. -/
  flipReg : Ω → Finset Q

namespace GateChain

variable {Ω K : Type*}

/-- **The logical outcome of the run of the chain after `N` stages**: the outcome string of the
final transversal readout is the ideal string plus the residual after `N` stages plus the
readout flips; it is corrected by small-set-flip on its classically computed syndrome and read
by the logical readout. -/
noncomputable def outcome (c : GateChain Ω Q C T) (H : Matrix C Q F2) (𝓕 : Finset (Q → F2))
    (G : SimpleGraph Q) (d : ℕ) (ρ : Readout Ω Q K) (N : ℕ) (ω : Ω) : K → F2 :=
  let y := ρ.final ω + (c.state H 𝓕 G d N).1 ω + ρ.flip ω
  ρ.logical (y + decoder H 𝓕 (H *ᵥ y))

end GateChain

variable {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)}
  {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

/-- **The logical outcome is ideal when the chain has not failed and the readout is sparse**
(Gottesman `1310.2984v3`, Section 6, lines 441–502; FGL `1808.03821`, §4, Theorem 2 with a
noiseless syndrome). If the chain has not failed within `N` stages, the ideal final string has
zero syndrome, the readout flips lie in `flipReg`, the logical readout vanishes on `S`, and the
last region together with `flipReg` is sparse, then the logical outcome of the run is the
logical readout of the ideal final string. -/
theorem IsSSFSector.outcome_eq_of_not_fails (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hdW : d ≤ W + 1) {Ω K : Type*} (γ : GateChain Ω Q C T) (ρ : GateChain.Readout Ω Q K)
    {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} {N : ℕ} {ω : Ω}
    (hℓ : ∀ s ∈ S, ρ.logical s = 0) (hfin : H *ᵥ ρ.final ω = 0)
    (hm : ∀ q, ρ.flip ω q ≠ 0 → q ∈ ρ.flipReg ω) (hnf : ¬ γ.Fails H 𝓕 G d S Sp N ω)
    (hsp : ¬ NotSparse G d (1 + M * Δ) ((γ.state H 𝓕 G d N).2 ω ∪ ρ.flipReg ω)) :
    γ.outcome H 𝓕 G d ρ N ω = ρ.logical (ρ.final ω) := by
  set R := (γ.state H 𝓕 G d N).1 ω
  have hmem := hH.readout_mem hdW (GateChain.supported_state hnf) hm hsp
  have hsyn : H *ᵥ (ρ.final ω + R + ρ.flip ω) = H *ᵥ (R + ρ.flip ω) := by
    simp only [mulVec_add, hfin, zero_add]
  have e : ρ.final ω + R + ρ.flip ω + decoder H 𝓕 (H *ᵥ (ρ.final ω + R + ρ.flip ω)) =
      ρ.final ω + (R + ρ.flip ω + decoder H 𝓕 (H *ᵥ (R + ρ.flip ω))) := by
    rw [hsyn]
    abel
  simp only [GateChain.outcome]
  rw [e, map_add, hℓ _ hmem, add_zero]

open Classical in
/-- **The run of a chain of memory and teleported-gate stages with a final readout, in total
variation** (Gottesman `1310.2984v3`, Main Theorem 1, lines 139–154, Sections 5 to 7, the
teleported gates of Section 6, lines 441–502; FGL `1808.03821`, §4, Theorem 2 and the proof of
Theorem 1). Under the hypotheses of `IsSSFSector.gateChain_fails_le`, let the block be read out
transversally after `N` stages, with an ideal final string of zero syndrome, readout flips in a
region local stochastic at rate `memResRate D k₀`, and a logical readout vanishing on `S`. Then
the law of the logical outcome of the run is within total variation
`P(initial failure) + ∑_{k < N} (T ε + [k ∈ gate] (δ k + ε)) + ε` of the law of the logical
readout of the ideal final string, `ε = n / (e D) · (1/2)^d / (1 - 1/2)`.

**Scope restriction (frame level; initial block; one sector):** see the module docstring. -/
theorem IsSSFSector.gateChain_outcome_tv_le (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω Q C T) {r : ℝ}
    (hΦ : ∀ k, IsLocalStochasticSet w (fun ω ↦ γ.bits ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate D (1 + M * Δ) ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ V')
    (hinit : IsLocalStochasticSet w γ.initReg (memResRate D (1 + M * Δ)))
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} (hSp : ∀ k ∈ γ.gate, IsPairStab H S (Sp k) (γ.corr k))
    (δ : ℕ → ℝ)
    (hanc : ∀ k ∈ γ.gate, AncillaQuality w (Sp k) (γ.anc k) (γ.ancReg k)
      (memResRate D (1 + M * Δ)) (δ k))
    {K : Type*} [Fintype K] [DecidableEq K] (ρ : GateChain.Readout Ω Q K)
    (hℓ : ∀ s ∈ S, ρ.logical s = 0) (hfin : ∀ ω, H *ᵥ ρ.final ω = 0)
    (hm : ∀ ω q, ρ.flip ω q ≠ 0 → q ∈ ρ.flipReg ω)
    (hflip : IsLocalStochasticSet w ρ.flipReg (memResRate D (1 + M * Δ))) (N : ℕ) :
    tvDist (fun x ↦ ∑ ω with γ.outcome H 𝓕 G d ρ N ω = x, w ω)
        (fun x ↦ ∑ ω with ρ.logical (ρ.final ω) = x, w ω) ≤
      ∑ ω with ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card Q) D d +
          if k ∈ γ.gate then δ k + memPeierls (Fintype.card Q) D d else 0) +
        memPeierls (Fintype.card Q) D d := by
  obtain ⟨hf, hreg⟩ := hH.gateChain_fails_le hd1 hdW hw0 hw1 γ hΦ hr0 hr hinit hideal hSp δ
    hanc N
  have hD1 := hH.one_le_deg
  have ha0 := (memResRate_pos hD1 (1 + M * Δ)).le
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hrq : 2 * Real.exp 1 * (D : ℝ) * memQ D < 1 := by rw [two_mul_memQ hD1]; norm_num
  have hU := (hreg.union hw0 ha0 ha0 hreg).union hw0 (by positivity) ha0 hflip
  simp only [union_self] at hU
  have hsp := hH.prob_notSparse_le hd1 hw0 hw1 hU hq0 (memResRate_gate_spec hD1 _) hrq
  rw [two_mul_memQ hD1] at hsp
  have hε : memPeierls (Fintype.card Q) D d =
      (Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2) := rfl
  rw [← hε] at hsp
  have h := sum_filter_le_of_imp hw0
    (A := fun ω ↦ γ.outcome H 𝓕 G d ρ N ω ≠ ρ.logical (ρ.final ω))
    (B := fun ω ↦ γ.Fails H 𝓕 G d S Sp N ω)
    (C := fun ω ↦ NotSparse G d (1 + M * Δ) ((γ.state H 𝓕 G d N).2 ω ∪ ρ.flipReg ω))
    fun ω hne ↦ by
      by_contra hn
      simp only [not_or] at hn
      exact hne (hH.outcome_eq_of_not_fails hdW γ ρ hℓ (hfin ω) (hm ω) hn.1 hn.2)
  have hc := tvDist_map_le_of_agree hw0 (fun ω ↦ γ.outcome H 𝓕 G d ρ N ω)
    (fun ω ↦ ρ.logical (ρ.final ω))
  linarith

end CircuitMemory
