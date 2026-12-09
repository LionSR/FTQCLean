/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemory

/-!
# Composing gate stages with small-set-flip memory stages

`ConstantOverheadCircuit.circuit_constant_overhead_threshold` composes `B × D` block-rounds, each
`T` noisy extraction rounds followed by a transversal readout and decoded by the spacetime
cluster decoder, and assumes that the protocol is exact whenever every block-round avoids the bad
clusters of that decoder (Gottesman `arXiv:1310.2984v3`, Section 7, the composition of the gadgets
of the Main Theorem 1). A block that waits during a time step is not read out in Gottesman's
scheme: it is kept in memory by repeated syndrome extraction and decoding (Section 5, and
condition (iv) of the Main Theorem). This file treats the wait stages that way.

* `CircuitMemory.tvDist_mixedLaw_le_stages`: a `N`-stage protocol that is exact whenever every
  gate stage avoids a bad family `Bg` and no wait stage fails an event `Fails` is within total
  variation `#gates · enumerator(Bg) + #waits · δ` of ideal under local stochastic stage faults of
  rate `p`, when `Fails` has probability at most `δ` under every local stochastic law of rate `p`.
* `CSSCode.hgp_composed_tv_le_of_memory`: the circuit-level instance for a quantum expander code
  `hgp H₁ H₂`. Every stage runs `T` rounds of the bit-flip extraction circuit under local
  stochastic circuit noise of rate `p` with adversarial faults; at the wait stages, the hypothesis
  of exactness asks only that the small-set-flip memory gadget succeed (`MemFails` fails), and its
  failure probability `T · n / (e D) · (1/2)^d / (1 - 1/2)` is proved
  (`CSSCode.hgp_memory_circuit`), not assumed; the cluster condition of the spacetime decoder and
  the transversal readout are not used there.

**Scope restriction (gate stages and residual hand-off):** the gate stages keep the hypothesis
that the protocol is exact when they avoid `Bg`; that hypothesis carries the teleported gates and
their ancillas (Gottesman Section 6, links 6 and 7 of the chain in
`docs/coverage/constant_overhead.md`), and the use of the residual left by a successful memory
stage by the next stage (link 4). The memory constants are those of
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-17.
-/

open Finset Matrix ConstantOverheadCircuit SmallSetFlip ComposableFT

namespace CircuitMemory

section Stages

variable {N : ℕ} {β : Type*} [Fintype β] [DecidableEq β] {Out : Type*} [Fintype Out]

/-- The law of the restriction to stage `k` of a random fault support. -/
noncomputable def stageMarginal (w : Finset (Σ _ : Fin N, β) → ℝ) (k : Fin N) (Φ : Finset β) :
    ℝ :=
  ∑ E with restrictStage k E = Φ, w E

/-- The restriction to one stage of a local stochastic fault support is local stochastic with the
same rate. -/
theorem isLocalStochastic_stageMarginal {w : Finset (Σ _ : Fin N, β) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (k : Fin N) :
    IsLocalStochastic (stageMarginal w k) fun _ => p := by
  have hX : IsLocalStochasticSet w (restrictStage (Ω := fun _ : Fin N => β) k) p :=
    isLocalStochasticSet_of_embedding hw (restrictStage (Ω := fun _ : Fin N => β) k)
      (stageEmb (Ω := fun _ : Fin N => β) k) fun _ _ hb => mem_restrictStage.1 hb
  exact IsLocalStochasticSet.isLocalStochastic hw.nonneg hw.sum_eq_one hX

/-- **Gate stages and memory stages** (Gottesman `1310.2984v3`, Section 7; HNP `2508.08246v2`,
Proposition 4.9, with the wait stages bounded by probability instead of a weight enumerator).
Let a protocol on `N` stages produce the ideal output whenever every stage outside `Wait` avoids
the bad family `Bg` and no stage in `Wait` satisfies `Fails`. If `Fails` has probability at most
`δ` under every local stochastic law of rate `p` on the locations of one stage, then under a
local stochastic law of rate `p ≥ 0` on all stages the output is within total variation
`#(univ \ Wait) · Bg.enumerator p + #Wait · δ` of ideal. -/
theorem tvDist_mixedLaw_le_stages (Wait : Finset (Fin N)) (Bg : BadFamily β)
    (Fails : Finset β → Prop) [DecidablePred Fails]
    {run : Finset (Σ _ : Fin N, β) → OptionOutLaw Out} {ideal : Out → ℝ}
    (hstages : ∀ E, (∀ k ∉ Wait, Bg.Avoiding (restrictStage k E)) →
      (∀ k ∈ Wait, ¬ Fails (restrictStage k E)) → run E = liftIdeal ideal)
    (hrun : ∀ E, IsProbDist (run E)) (hideal : IsProbDist ideal)
    {w : Finset (Σ _ : Fin N, β) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) {δ : ℝ}
    (hfail : ∀ W : Finset β → ℝ, IsLocalStochastic W (fun _ => p) →
      ∑ Φ with Fails Φ, W Φ ≤ δ) :
    tvDist (mixedLaw w run) (liftIdeal ideal) ≤
      (#(univ \ Wait) : ℝ) * Bg.enumerator (fun _ => p) + (#Wait : ℝ) * δ := by
  classical
  let bad : Fin N → Finset (Σ _ : Fin N, β) → Prop := fun k E =>
    if k ∈ Wait then Fails (restrictStage k E) else ¬ Bg.Avoiding (restrictStage k E)
  have h1 : tvDist (mixedLaw w run) (liftIdeal ideal) ≤ ∑ E with ∃ k, bad k E, w E :=
    tvDist_mixture_le_pred hw.nonneg hw.sum_eq_one hrun (isProbDist_liftIdeal hideal)
      (fun E => ∃ k, bad k E) fun E hE => hstages E
        (fun k hk => by
          by_contra hav
          exact hE ⟨k, by simpa [bad, hk] using hav⟩)
        (fun k hk hf => hE ⟨k, by simpa [bad, hk] using hf⟩)
  have h2 : ∑ E with ∃ k, bad k E, w E ≤ ∑ k, ∑ E with bad k E, w E := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.biUnion fun k =>
      univ.filter fun E => bad k E) (fun E hE => ?_) fun E _ _ => hw.nonneg E)
      (sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg)
    obtain ⟨k, hk⟩ := (mem_filter.1 hE).2
    exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨mem_univ _, hk⟩⟩
  have hgate : ∀ k ∉ Wait, ∑ E with bad k E, w E ≤ Bg.enumerator (fun _ => p) := by
    intro k hk
    have hb : ∀ E, bad k E ↔ ¬ (liftStageBad k Bg).Avoiding E := fun E => by
      simp only [bad, hk, ↓reduceIte, avoiding_liftStageBad_iff]
    rw [filter_congr fun E _ => hb E]
    exact (BadFamily.prob_not_avoiding_le hw _).trans_eq
      (enumerator_liftStageBad (Ω := fun _ : Fin N => β) k Bg (fun _ => p))
  have hwait : ∀ k ∈ Wait, ∑ E with bad k E, w E ≤ δ := by
    intro k hk
    have hb : ∀ E, bad k E ↔ Fails (restrictStage k E) := fun E => by
      simp only [bad, hk, ↓reduceIte]
    rw [filter_congr fun E _ => hb E, sum_filter_eq_sum_fiber w (restrictStage k) Fails]
    exact hfail _ (isLocalStochastic_stageMarginal hw k)
  refine h1.trans (h2.trans ?_)
  rw [← sum_filter_add_sum_filter_not univ (· ∈ Wait), add_comm]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun k hk => hgate k (mem_filter.1 hk).2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, filter_not, filter_mem_eq_inter, univ_inter]
  · refine (sum_le_sum fun k hk => hwait k (mem_filter.1 hk).2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]

end Stages

end CircuitMemory

namespace CSSCode

open CircuitMemory

/-- Equality of the locations of `N` stages is decidable (stated once, so that instance search
stays small for the qubit types of hypergraph products). -/
instance instDecidableEqStageLoc (Q C : Type*) [DecidableEq Q] [DecidableEq C] (N L T : ℕ) :
    DecidableEq (Σ _ : Fin N, ExtLoc Q C L T) :=
  inferInstance

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **Composition with small-set-flip memory at the wait stages, under circuit noise**
(Gottesman `1310.2984v3`, Sections 5 and 7; FGL `1808.03821`, §4, Theorem 2 and the proof of
Theorem 1). Let `hgp H₁ H₂` be a quantum expander code (`IsLTZExpanding`, rows of `H₁` of weight
at most `w₁ ≥ 1`, columns of `H₂` of weight at most `w₂`), `1 ≤ d ≤ min(m₁, m₂) + 1` and
`D = hgpDeg Δ₁ Δ₂ w₁ w₂`. Every one of `N` stages runs `T` rounds of the bit-flip extraction
circuit of the `X`-checks (schedule `τ` of depth `L`), under local stochastic circuit faults of
rate `p` on all stages with adversarial faulty operations; let `0 ≤ r ≤ memBitRate` with
`extK (w₁ + w₂) L · p ≤ r ^ (max(Δ₁, Δ₂) + 1)`. If the protocol is exact whenever every stage
outside `Wait` avoids `Bg` and the small-set-flip memory gadget succeeds at every stage of
`Wait`, then its output is within total variation
`#(univ \ Wait) · Bg.enumerator r + #Wait · T · n / (e D) · (1/2)^d / (1 - 1/2)` of ideal.

At the wait stages the hypothesis is only the success of the memory gadget, whose failure
probability is bounded here (`hgp_memory_bitLaw`), and no transversal readout or spacetime
cluster condition is involved.

**Scope restriction (gate stages and residual hand-off):** see the module docstring. -/
theorem hgp_composed_tv_le_of_memory {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T N : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    (Wait : Finset (Fin N)) (Bg : BadFamily (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T))
    {Out : Type*} [Fintype Out]
    {run : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) → OptionOutLaw Out}
    {ideal : Out → ℝ}
    (hstages : ∀ E, (∀ k ∉ Wait, Bg.Avoiding (restrictStage k E)) →
      (∀ k ∈ Wait, ¬ MemFails (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (restrictStage k E)) →
      run E = liftIdeal ideal)
    (hrun : ∀ E, IsProbDist (run E)) (hideal : IsProbDist ideal)
    {w : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
      ((Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (w₁ + w₂)))
    (hKp : (extK (w₁ + w₂) L : ℝ) * p ≤ r ^ (max Δ₁ Δ₂ + 1)) :
    tvDist (mixedLaw (inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ)) run) (liftIdeal ideal) ≤
      (#(univ \ Wait) : ℝ) * Bg.enumerator (fun _ => r) +
        (#Wait : ℝ) * (T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
          (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2))) := by
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  have hV := one_le_clusterBound hD1 hd1
  have hV' : 1 ≤ max (max Δ₁ Δ₂) (w₁ + w₂) := le_max_of_le_right (by omega)
  obtain ⟨-, -, -, -, -, -, -, hpb1, -⟩ :=
    memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) hD1 hV hV'
  have hLS : IsLocalStochastic (inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ)) fun _ => r :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (stageSpread (hgpHX H₁ H₂) τ)
      (stageBits_subset (hgpHX H₁ H₂) τ) (Nat.succ_pos (max Δ₁ Δ₂))
      (card_stageSpread_le hcX τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_stageTouch_le hrX τ b) hp0)
      hr0 (hr.trans hpb1) hKp
  exact tvDist_mixedLaw_le_stages Wait Bg _ hstages hrun hideal hLS
    fun W hW => (hgp_memory_bitLaw hL hw₁ hw₂ hw₁0 hd1 hdm hW hr0 hr).1

end CSSCode
