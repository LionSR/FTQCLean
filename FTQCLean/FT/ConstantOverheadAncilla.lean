/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadGateChain
import FTQCLean.FT.Counting.BadFamily

/-!
# Ancilla blocks prepared by a concatenated code and unencoding

In Gottesman's constant-overhead scheme the encoded ancilla blocks that carry the teleported gates
are prepared by simulating a (non-fault-tolerant) encoding circuit of the LDPC code
fault-tolerantly inside a concatenated code, and then decoding the concatenated code level by
level, separately for every physical qubit of the LDPC block (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502 and Figure `fig:FTprep`; Fawzi–Grospellier–Leverrier,
`arXiv:1808.03821`, Lemma 5 (`lem:concat`, line 477)). The result is the ideal state up to a
local stochastic error of rate `O(p)` from the unencoding step, except on a logical failure
event of the concatenated computation, whose probability is made small by the choice of level.

This file states the unencoding step as an interface at the level of Pauli errors of the
output block (the level of `FT/ConstantOverheadGate.lean`) and derives from it the hypothesis
`CircuitMemory.AncillaQuality` of the gate stages (link 7 of the chain in
`docs/coverage/constant_overhead.md`).

## Main definitions

* `CircuitMemory.UnencodeGadget`: for every output qubit, a set of locations (the gadget that
  unencodes that qubit) and a bad family of sets of its own locations; the location sets of
  different qubits are disjoint.
* `CircuitMemory.UnencodeGadget.region`: the output qubits whose gadget contains a bad set of a
  fault set.

## Main statements

* `CircuitMemory.UnencodeGadget.isLocalStochasticSet_region`: if the faults have a local
  stochastic law of rate `p ≥ 0` and the enumerator of the bad family of every qubit at rate `p`
  is at most `c p`, the bad region has a local stochastic law of rate `c p`. No independence is
  used: the bad sets of distinct qubits are disjoint, so the event that a set `A` of qubits is
  bad is witnessed by the union of disjoint bad sets, whose enumerator is the product of the
  enumerators (He–Nguyen–Pattison, `2508.08246v2`, Proposition 2.8).
* `CircuitMemory.UnencodeGadget.ancillaQuality`: if moreover, outside a logical failure event of
  probability at most `η`, the residuals of an ancilla pair prepared jointly (one gadget on the
  disjoint union `Q ⊕ Q` of the two blocks) are supported, up to stabilizers, in the two halves
  of the bad region, the pair satisfies `AncillaQuality` at rate `c p` with failure probability
  `η`; `ancillaQuality_of_le` raises the rate to any `b ≥ c p`, such as `memResRate D k`.
* `CircuitMemory.IsSSFSector.gateChain_fails_le_of_unencode`: the chain of memory and gate
  stages of `FT/ConstantOverheadGateChain.lean` with the ancilla hypothesis replaced by an
  unencoding gadget at every gate stage.

**Scope restriction (unencoding interface; FGL single-shot constants):** the concatenated
computation and its unencoding are not constructed here. What is assumed, at every gate stage:
a fault set of the preparation with a local stochastic law of rate `p` on the probability space
of all errors (no independence from the other errors); an unencoding gadget whose bad families
for distinct output qubits lie on disjoint location sets, with enumerator at most `c p` at rate
`p` for each qubit; a logical failure event of the concatenated computation of probability at
most `η`; and, outside that event, the residual of the ancilla pair supported up to stabilizers
in the bad region (a logical success of the concatenated computation leaves only the errors of
the unencoding gadgets, each on its own qubit). The rate `c p` must be at most the memory
residual rate `memResRate D k`, whose constants are those of BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex` (threshold depending on the cluster radius
`d`). FGL Lemma 5 states the output error conditionally on the complement of the failure event;
here, as in `AncillaQuality`, the bad region is local stochastic unconditionally, and the
residual is supported in it outside the failure event.
-/

open Finset Matrix

namespace CircuitMemory

open SmallSetFlip

/-! ## The unencoding gadget -/

/-- **An unencoding gadget** with locations `Λ` and output qubits `Q` (Gottesman `1310.2984v3`,
Section 6, lines 449–502: every physical qubit of the prepared block is decoded from its own
block of the concatenated code). Every output qubit `q` has its own set of locations `loc q`,
and a bad family `bad q` of sets of those locations: the output error on `q` can be nonzero only
if a member of `bad q` is faulty. Distinct qubits have disjoint location sets. -/
structure UnencodeGadget (Λ Q : Type*) where
  /-- The locations of the gadget that unencodes the qubit `q`. -/
  loc : Q → Finset Λ
  /-- The bad family of the gadget that unencodes the qubit `q`. -/
  bad : Q → BadFamily Λ
  /-- The bad sets of `q` lie in the locations of `q`. -/
  bad_subset : ∀ q, ∀ f ∈ bad q, f ⊆ loc q
  /-- Distinct qubits have disjoint location sets. -/
  disjoint : ∀ q q', q ≠ q' → Disjoint (loc q) (loc q')

namespace UnencodeGadget

variable {Λ Q : Type*} (U : UnencodeGadget Λ Q)

/-- The bad sets of distinct qubits are disjoint. -/
theorem disjoint_bad {q q' : Q} (h : q ≠ q') {f g : Finset Λ} (hf : f ∈ U.bad q)
    (hg : g ∈ U.bad q') : Disjoint f g :=
  Disjoint.mono (U.bad_subset q f hf) (U.bad_subset q' g hg) (U.disjoint q q' h)

variable [DecidableEq Λ] [Fintype Q] [DecidableEq Q]

/-- **The bad region** of a fault set `Φ`: the output qubits whose gadget contains a faulty bad
set. -/
def region (Φ : Finset Λ) : Finset Q := univ.filter fun q ↦ ¬ (U.bad q).Avoiding Φ

/-- **The bad region of local stochastic faults is local stochastic** at rate `c p`, when the
enumerator of the bad family of every qubit at rate `p` is at most `c p` (Gottesman
`1310.2984v3`, Section 6, line 455: "a physical error rate per physical qubit … bounded by some
constant value"; FGL `1808.03821`, Lemma 5). The proof uses only the disjointness of the bad
sets of distinct qubits: `A ⊆ region Φ` means that `Φ` contains a member of the substituted
family `{A}.comp bad`, whose enumerator is at most `∏_{q ∈ A}` of the enumerators
(He–Nguyen–Pattison `2508.08246v2`, Proposition 2.8). -/
theorem isLocalStochasticSet_region {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {F : Ω → Finset Λ} {p c : ℝ} (hp : 0 ≤ p)
    (hF : IsLocalStochasticSet w F p)
    (henum : ∀ q, (U.bad q).enumerator (fun _ ↦ p) ≤ c * p) :
    IsLocalStochasticSet w (fun ω ↦ U.region (F ω)) (c * p) := by
  classical
  intro A
  set 𝒮 : BadFamily Λ := ({A} : BadFamily Q).comp U.bad with h𝒮
  have hev : ∀ ω, A ⊆ U.region (F ω) → ∃ S ∈ 𝒮, S ⊆ F ω := by
    intro ω h
    refine (BadFamily.not_avoiding_iff 𝒮 (F ω)).1 fun hav ↦ ?_
    rw [h𝒮, BadFamily.avoiding_comp_iff] at hav
    exact hav A (mem_singleton_self A) h
  have hen0 : ∀ q, 0 ≤ (U.bad q).enumerator (fun _ ↦ p) :=
    fun q ↦ BadFamily.enumerator_nonneg _ fun _ ↦ hp
  calc ∑ ω with A ⊆ U.region (F ω), w ω
      ≤ ∑ ω ∈ 𝒮.biUnion (fun S ↦ univ.filter fun ω ↦ S ⊆ F ω), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦ hw0 ω
        obtain ⟨S, hS, hSF⟩ := hev ω (mem_filter.1 hω).2
        exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, hSF⟩⟩
    _ ≤ ∑ S ∈ 𝒮, ∑ ω with S ⊆ F ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ S ∈ 𝒮, ∏ _ ∈ S, p := sum_le_sum fun S _ ↦ by rw [prod_const]; exact hF S
    _ ≤ ({A} : BadFamily Q).enumerator fun q ↦ (U.bad q).enumerator fun _ ↦ p :=
        BadFamily.enumerator_comp_le _ _ (fun _ ↦ hp)
          fun _ _ h _ hf _ hg ↦ U.disjoint_bad h hf hg
    _ = ∏ q ∈ A, (U.bad q).enumerator fun _ ↦ p := BadFamily.enumerator_singleton _ _
    _ ≤ ∏ _ ∈ A, c * p := prod_le_prod₀ (fun q _ ↦ hen0 q) fun q _ ↦ henum q
    _ = (c * p) ^ #A := prod_const _

open Classical in
/-- **An ancilla pair prepared jointly and unencoded satisfies `AncillaQuality`** (Gottesman
`1310.2984v3`, Section 6, lines 449–502; FGL `1808.03821`, Lemma 5). Let `U` be an unencoding
gadget whose output qubits are the two blocks `Q ⊕ Q` of the pair (the pair is one computation),
let the preparation faults `F` have a local stochastic law of rate `p ≥ 0` on the probability
space `(Ω, w)` of all errors, with the enumerator of every bad family at most `c p`, and let the
residuals `A₁, A₂` be supported (up to `S`) in the two halves of the bad region outside an event
`fail` (the logical failure of the concatenated computation) of probability at most `η`. Then
the pair satisfies `AncillaQuality` with region the bad region, rate `c p` and failure
probability `η`.

**Scope restriction (unencoding interface; FGL single-shot constants):** see the module
docstring. -/
theorem ancillaQuality {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (U : UnencodeGadget Λ (Q ⊕ Q)) {S : Submodule F2 (Q → F2)} {A₁ A₂ : Ω → Q → F2}
    {F : Ω → Finset Λ} {fail : Ω → Prop} {p c η : ℝ} (hp : 0 ≤ p)
    (hF : IsLocalStochasticSet w F p)
    (henum : ∀ q, (U.bad q).enumerator (fun _ ↦ p) ≤ c * p)
    (hsupp : ∀ ω, ¬ fail ω → IsSupportedMod S (A₁ ω) (inlPart (U.region (F ω))) ∧
      IsSupportedMod S (A₂ ω) (inrPart (U.region (F ω))))
    (hη : ∑ ω with fail ω, w ω ≤ η) :
    AncillaQuality w S A₁ A₂ (fun ω ↦ U.region (F ω)) (c * p) η where
  region := U.isLocalStochasticSet_region hw0 hp hF henum
  fail_le := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦ hw0 ω) hη
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hf
    obtain ⟨h1, h2⟩ := hsupp ω hf
    rcases (mem_filter.1 hω).2 with h | h
    · exact h h1
    · exact h h2

open Classical in
/-- **`AncillaQuality` at any larger rate**, such as the memory residual rate `memResRate D k`:
under the hypotheses of `ancillaQuality`, with `0 ≤ c` and `c p ≤ b`, the pair satisfies
`AncillaQuality` at rate `b` with failure probability `η`.

**Scope restriction (unencoding interface; FGL single-shot constants):** see the module
docstring. -/
theorem ancillaQuality_of_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (U : UnencodeGadget Λ (Q ⊕ Q)) {S : Submodule F2 (Q → F2)} {A₁ A₂ : Ω → Q → F2}
    {F : Ω → Finset Λ} {fail : Ω → Prop} {p c η b : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hcb : c * p ≤ b) (hF : IsLocalStochasticSet w F p)
    (henum : ∀ q, (U.bad q).enumerator (fun _ ↦ p) ≤ c * p)
    (hsupp : ∀ ω, ¬ fail ω → IsSupportedMod S (A₁ ω) (inlPart (U.region (F ω))) ∧
      IsSupportedMod S (A₂ ω) (inrPart (U.region (F ω))))
    (hη : ∑ ω with fail ω, w ω ≤ η) :
    AncillaQuality w S A₁ A₂ (fun ω ↦ U.region (F ω)) b η :=
  have h := U.ancillaQuality hw0 hp hF henum hsupp hη
  ⟨h.region.mono_rate (mul_nonneg hc hp) hcb, h.fail_le⟩

end UnencodeGadget

/-! ## The chain with unencoded ancillas -/

section Chain

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}
  {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)}
  {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

omit [Fintype C] [DecidableEq C] in
open Classical in
/-- **Every gate stage of a chain receives an ancilla pair of `AncillaQuality`** from an
unencoding gadget `U k` at every gate stage `k`: the region of the pair of stage `k` is the bad
region of the preparation faults `F`, the faults have a local stochastic law of rate `p ≥ 0`, the
enumerators are at most `cU p ≤ b` with `0 ≤ cU`, and outside the logical failure event
`fail k`, of probability at most `η k`, the residuals are supported in the two halves of the
region. -/
theorem GateChain.ancillaQuality_of_unencode {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (γ : GateChain Ω Q C T) {Λ : Type*} [DecidableEq Λ]
    (U : ℕ → UnencodeGadget Λ (Q ⊕ Q)) (F : Ω → Finset Λ) (fail : ℕ → Ω → Prop)
    {p cU b : ℝ} (η : ℕ → ℝ) (hp : 0 ≤ p) (hc : 0 ≤ cU) (hcb : cU * p ≤ b)
    (hF : IsLocalStochasticSet w F p)
    (henum : ∀ k ∈ γ.gate, ∀ q, ((U k).bad q).enumerator (fun _ ↦ p) ≤ cU * p)
    (hreg : ∀ k ∈ γ.gate, ∀ ω, γ.ancReg k ω = (U k).region (F ω))
    (hsupp : ∀ k ∈ γ.gate, ∀ ω, ¬ fail k ω →
      IsSupportedMod S (γ.anc₁ k ω) (inlPart (γ.ancReg k ω)) ∧
        IsSupportedMod S (γ.anc₂ k ω) (inrPart (γ.ancReg k ω)))
    (hη : ∀ k ∈ γ.gate, ∑ ω with fail k ω, w ω ≤ η k) :
    ∀ k ∈ γ.gate, AncillaQuality w S (γ.anc₁ k) (γ.anc₂ k) (γ.ancReg k) b (η k) := by
  intro k hk
  have hJ : γ.ancReg k = fun ω ↦ (U k).region (F ω) := funext (hreg k hk)
  rw [hJ]
  exact (U k).ancillaQuality_of_le hw0 hp hc hcb hF (henum k hk)
    (fun ω hf ↦ by rw [← hreg k hk ω]; exact hsupp k hk ω hf) (hη k hk)

open Classical in
/-- **A chain of memory and teleported-gate stages with unencoded ancillas** (Gottesman
`1310.2984v3`, Main Theorem 1 condition (iv), Sections 5 to 7, the ancillas of Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5). The hypotheses of
`CircuitMemory.IsSSFSector.gateChain_fails_le`, with its ancilla hypothesis replaced by: the
preparation faults `F` of all ancilla pairs have a local stochastic law of rate `p ≥ 0` on the
probability space of all errors; at every gate stage `k` an unencoding gadget `U k` on the two
blocks has enumerators at most `cU p` at rate `p`, with `0 ≤ cU` and
`cU p ≤ memResRate D k₀`; the ancilla region of stage `k` is the bad region of `U k`; and outside
a logical failure event of probability at most `η k` the ancilla residuals are supported in its
two halves. Then the probability that the chain fails within `N` stages is at most the initial
failure probability plus `∑_{k < N} (T ε + [k ∈ gate] (η k + ε))`, and the region after `N`
stages is local stochastic at rate `memResRate D k₀`.

**Scope restriction (unencoding interface; FGL single-shot constants):** see the module
docstring. -/
theorem IsSSFSector.gateChain_fails_le_of_unencode (hH : IsSSFSector H 𝓕 S G c W M Δ D V')
    {d : ℕ} (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω Q C T) {r : ℝ}
    (hΦ : ∀ k, IsLocalStochasticSet w (fun ω ↦ γ.bits ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate D (1 + M * Δ) ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ V')
    (hinit : IsLocalStochasticSet w γ.initReg (memResRate D (1 + M * Δ)))
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    (hcorr : ∀ k x s, s ∈ S → γ.corr k (x + s) = γ.corr k x)
    {Λ : Type*} [DecidableEq Λ] (U : ℕ → UnencodeGadget Λ (Q ⊕ Q)) (F : Ω → Finset Λ)
    (fail : ℕ → Ω → Prop) {p cU : ℝ} (η : ℕ → ℝ) (hp : 0 ≤ p) (hc : 0 ≤ cU)
    (hcb : cU * p ≤ memResRate D (1 + M * Δ)) (hF : IsLocalStochasticSet w F p)
    (henum : ∀ k ∈ γ.gate, ∀ q, ((U k).bad q).enumerator (fun _ ↦ p) ≤ cU * p)
    (hreg : ∀ k ∈ γ.gate, ∀ ω, γ.ancReg k ω = (U k).region (F ω))
    (hsupp : ∀ k ∈ γ.gate, ∀ ω, ¬ fail k ω →
      IsSupportedMod S (γ.anc₁ k ω) (inlPart (γ.ancReg k ω)) ∧
        IsSupportedMod S (γ.anc₂ k ω) (inrPart (γ.ancReg k ω)))
    (hη : ∀ k ∈ γ.gate, ∑ ω with fail k ω, w ω ≤ η k) (N : ℕ) :
    ∑ ω with γ.Fails H 𝓕 G d S N ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card Q) D d +
          if k ∈ γ.gate then η k + memPeierls (Fintype.card Q) D d else 0) ∧
    IsLocalStochasticSet w (γ.state H 𝓕 G d N).2 (memResRate D (1 + M * Δ)) :=
  hH.gateChain_fails_le hd1 hdW hw0 hw1 γ hΦ hr0 hr hinit hideal hcorr η
    (γ.ancillaQuality_of_unencode hw0 U F fail η hp hc hcb hF henum hreg hsupp hη) N

end Chain

end CircuitMemory
