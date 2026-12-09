/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncilla
import FTQCLean.FT.ConstantOverheadGateHGP

/-!
# Unencoded ancillas in the composition on quantum expander codes

This file feeds the unencoding interface of `FT/ConstantOverheadAncilla.lean` into the
composition under circuit noise of `FT/ConstantOverheadGateHGP.lean` (Gottesman,
`arXiv:1310.2984v3`, Sections 5 to 7, the ancillas of Section 6, lines 449–502;
Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5 and the proof of Theorem 1): the
hypothesis `AncillaQuality` of `CSSCode.hgp_composed_tv_le_of_gates` is replaced by an unencoding
gadget at every gate stage (links 7 and 8 of the chain in `docs/coverage/constant_overhead.md`).

## The joint law

The probability space of `CSSCode.hgp_composed_tv_le_of_gates` is the set of pairs `(E, ξ)` of a
spacetime bit pattern `E` of the memory stages, with the law induced by the circuit faults, and
an extra variable `ξ` with any conditional law `ν E ξ` given `E`. Here `ξ` is the fault set of
the ancilla preparations, a set of locations `Λ`, and the only hypothesis on its joint law with
the memory faults is that its marginal `ξ ↦ ∑_E P(E) ν E ξ` is local stochastic of rate `p`
(`SmallSetFlip.isLocalStochasticSet_snd`): the preparation faults may depend on the memory faults
in any way. Independent preparation noise, or any conditional law that is local stochastic of
rate `p` for every `E`, is a special case (`isLocalStochastic_marginal`).

## Main statements

* `SmallSetFlip.isLocalStochasticSet_snd`, `SmallSetFlip.isLocalStochastic_marginal`: the fault
  set `ξ` of the ancilla preparations is local stochastic on the joint space when its marginal is.
* `CSSCode.hgp_composed_tv_le_of_unencode`: the composition with small-set-flip memory and
  teleported gates on `hgp H₁ H₂` under circuit noise, with unencoded ancillas, followed by a
  transversal readout: the law of the logical outcome is within total variation
  `∑_{k < N} (T ε + [k ∈ gate] (η k + ε)) + ε` of the law of the ideal logical outcome.

**Scope restriction (unencoding interface; FGL single-shot constants; one sector per
circuit):** the concatenated computation and its unencoding are not constructed. What is assumed
at every gate stage `k`: an unencoding gadget on the two ancilla blocks whose bad families for
distinct output qubits lie on disjoint location sets, with enumerator at most `cU p` at the rate
`p` of the preparation faults, `cU p ≤ memResRate D k₀`; the ancilla region of the stage equal
to the bad region of the preparation faults; a logical failure event of probability at most
`η k`, outside which the residual of the ancilla pair is supported in that region up to an
element of a subspace `Sp k` that matches the correction of the gate (`IsPairStab`). The
constants of the memory stages are those of BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex` (threshold depending on the cluster radius
`d`, failure not decaying with the block length). As in `CSSCode.hgp_composed_tv_le_of_gates`,
the run acts on one sector from a perfect block, the ideal gate and final outcome strings are
data assumed to have zero syndrome, the law of the final readout flips is a hypothesis, and the
logical action of the gates enters only through `IsPairStab`, with the one-sector restriction
recorded in `FT/ConstantOverheadGate.lean` and the frame-level restriction recorded in
`FT/ConstantOverheadChainRun.lean`.
-/

open Finset Matrix

namespace SmallSetFlip

variable {α Λ : Type*} [Fintype α] [Fintype Λ] [DecidableEq Λ]

/-- **The second coordinate of a joint law is local stochastic when its marginal is**: on pairs
`(a, ξ)` with the law `Wm a · ν a ξ`, the random set `ξ` has a local stochastic law of rate `p`
when the marginal `ξ ↦ ∑_a Wm a · ν a ξ` is local stochastic of rate `p`. -/
theorem isLocalStochasticSet_snd {Wm : α → ℝ} {ν : α → Finset Λ → ℝ} {p : ℝ}
    (hμ : IsLocalStochastic (fun ξ ↦ ∑ a, Wm a * ν a ξ) fun _ ↦ p) :
    IsLocalStochasticSet (fun ω : α × Finset Λ ↦ Wm ω.1 * ν ω.1 ω.2) (fun ω ↦ ω.2) p := by
  intro A
  have h : ∑ ω : α × Finset Λ with A ⊆ ω.2, Wm ω.1 * ν ω.1 ω.2 =
      ∑ ξ with A ⊆ ξ, ∑ a, Wm a * ν a ξ := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun ξ _ ↦ ?_
    split_ifs <;> simp
  rw [h]
  simpa [prod_const] using hμ.sum_superset_le A

/-- **A marginal of local stochastic conditional laws is local stochastic**: if `Wm` is a
probability law and every conditional law `ν a` is local stochastic of rate `p`, the marginal
`ξ ↦ ∑_a Wm a · ν a ξ` is local stochastic of rate `p` (for instance independent preparation
noise, `ν a = faultWeight`, whatever the memory faults). -/
theorem isLocalStochastic_marginal {Wm : α → ℝ} {ν : α → Finset Λ → ℝ} {p : ℝ}
    (hW0 : ∀ a, 0 ≤ Wm a) (hW1 : ∑ a, Wm a = 1)
    (hν : ∀ a, IsLocalStochastic (ν a) fun _ ↦ p) :
    IsLocalStochastic (fun ξ ↦ ∑ a, Wm a * ν a ξ) fun _ ↦ p where
  nonneg ξ := sum_nonneg fun a _ ↦ mul_nonneg (hW0 a) ((hν a).nonneg ξ)
  sum_eq_one := by
    rw [sum_comm]
    simp_rw [← mul_sum, fun a ↦ (hν a).sum_eq_one, mul_one, hW1]
  sum_superset_le A := by
    rw [sum_comm]
    calc ∑ a, ∑ ξ with A ⊆ ξ, Wm a * ν a ξ = ∑ a, Wm a * ∑ ξ with A ⊆ ξ, ν a ξ :=
          sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm
      _ ≤ ∑ a, Wm a * ∏ _ ∈ A, p :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((hν a).sum_superset_le A) (hW0 a)
      _ = ∏ _ ∈ A, p := by rw [← sum_mul, hW1, one_mul]

end SmallSetFlip

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **Composition with small-set-flip memory and teleported gates with unencoded ancillas,
under circuit noise** (Gottesman `1310.2984v3`, Sections 5 to 7, the ancillas of Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5 and the proof of Theorem 1; HNP `2508.08246v2`,
Propositions 2.8 and 4.9). The setting of `CSSCode.hgp_composed_tv_le_of_gates` (a quantum
expander code `hgp H₁ H₂`, `1 ≤ d ≤ min(m₁, m₂) + 1`, `D = hgpDeg Δ₁ Δ₂ w₁ w₂`,
`k₀ = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`, `N` stages of `T` rounds of the bit-flip extraction circuit
under local stochastic circuit faults of rate `p` with adversarial faulty operations,
`0 ≤ r ≤ memBitRate`, `extK (w₁ + w₂) L · p ≤ r ^ (max(Δ₁, Δ₂) + 1)`), where the extra variable
is the fault set `ξ ⊆ Λ` of the ancilla preparations, with any conditional law `ν E` given the
bit pattern `E` of the memory stages whose marginal is local stochastic of the same rate `p`.
If at every gate stage `k`

* an unencoding gadget `U k` on the two ancilla blocks has, for every output qubit, enumerator
  at most `cU p` at rate `p`, with `0 ≤ cU` and `cU p ≤ memResRate D k₀`;
* the ancilla region of stage `k` is the bad region of `U k` at `ξ`;
* outside a logical failure event `fail k` of probability at most `η k`, the residual of the
  ancilla pair is supported in that region up to an element of a subspace `Sp k` that matches
  the correction of the gate (`IsPairStab`; Gottesman `1310.2984v3`, Section 6, lines
  441–449);

and the block is read out transversally after the `N` stages (`ρ`, as in
`CSSCode.hgp_composed_tv_le_of_gates`), then the law of the logical outcome of the run from a
perfect block is within total variation `∑_{k < N} (T ε + [k ∈ gate] (η k + ε)) + ε` of the law
of the logical readout of the ideal final string, `ε = n / (e D) · (1/2)^d / (1 - 1/2)`.

**Scope restriction (unencoding interface; FGL single-shot constants; one sector per
circuit):** see the module docstring. -/
theorem hgp_composed_tv_le_of_unencode {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T N : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
      ((Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (w₁ + w₂)))
    (hKp : (extK (w₁ + w₂) L : ℝ) * p ≤ r ^ (max Δ₁ Δ₂ + 1))
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {ν : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) → Finset Λ → ℝ}
    (hν0 : ∀ E ξ, 0 ≤ ν E ξ) (hν1 : ∀ E, ∑ ξ, ν E ξ = 1)
    (hμ : IsLocalStochastic
      (fun ξ ↦ ∑ E, inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) E * ν E ξ) fun _ ↦ p)
    (γ : GateChain (Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Finset Λ)
      ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T)
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2
      (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂)) → F2)}
    (hSp : ∀ k ∈ γ.gate, IsPairStab (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Sp k) (γ.corr k))
    (U : ℕ → UnencodeGadget Λ (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
    (fail : ℕ →
      Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Finset Λ → Prop)
    {cU : ℝ} (η : ℕ → ℝ) (hc : 0 ≤ cU)
    (hcb : cU * p ≤ memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))
    (henum : ∀ k ∈ γ.gate, ∀ q, ((U k).bad q).enumerator (fun _ ↦ p) ≤ cU * p)
    (hreg : ∀ k ∈ γ.gate, ∀ ω, γ.ancReg k ω = (U k).region ω.2)
    (hsupp : ∀ k ∈ γ.gate, ∀ ω, ¬ fail k ω → IsSupportedMod (Sp k) (γ.anc k ω) (γ.ancReg k ω))
    (hη : ∀ k ∈ γ.gate, ∑ ω with fail k ω,
      inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 ≤ η k)
    {K : Type*} [Fintype K] [DecidableEq K]
    (ρ : GateChain.Readout
      (Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Finset Λ)
      ((n₁ × n₂) ⊕ (r₁ × r₂)) K)
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, ρ.logical s = 0)
    (hfin : ∀ ω, hgpHX H₁ H₂ *ᵥ ρ.final ω = 0) (hm : ∀ ω q, ρ.flip ω q ≠ 0 → q ∈ ρ.flipReg ω)
    (hflip : IsLocalStochasticSet
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) ρ.flipReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))) :
    tvDist (fun x ↦ ∑ ω with γ.onStages.outcome (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
          (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d ρ N ω = x,
          inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2)
        (fun x ↦ ∑ ω with ρ.logical (ρ.final ω) = x,
          inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
        if k ∈ γ.gate then
          η k + memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d := by
  have hI0 : ∀ E, 0 ≤ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) E := fun E ↦
    sum_nonneg fun Φ _ ↦ sum_nonneg fun x _ ↦ by
      split_ifs
      · exact mul_nonneg (hw.nonneg _) (hκ0 _ _)
      · exact le_rfl
  have hW0 : ∀ ω : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Finset Λ,
      0 ≤ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 :=
    fun ω ↦ mul_nonneg (hI0 ω.1) (hν0 ω.1 ω.2)
  have hanc := γ.ancillaQuality_of_unencode hW0 U Prod.snd fail
    η hp0 hc hcb (isLocalStochasticSet_snd hμ) henum hreg hsupp hη
  exact hgp_composed_tv_le_of_gates hL hw₁ hw₂ hw₁0 hd1 hdm τ hw hκ0 hκ1 hp0 hr0 hr hKp hν0
    hν1 γ hideal hSp η hanc ρ hℓ hfin hm hflip

end CSSCode
