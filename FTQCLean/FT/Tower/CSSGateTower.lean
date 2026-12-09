/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncillaTower
import FTQCLean.FT.Tower.CSSGateState

/-!
# Ancillas of sector-preserving teleported gates from the Steane unencoding tower

The chain of teleported gates with ancillas from the Steane unencoding tower
(`CircuitMemory.IsSSFSector.gateChain_fails_le_of_steaneTower`) is stated for arbitrary
preparations `X k` and linear corrections `Lc k` preserving the stabilizers `S`, with the circuit
hypotheses of each preparation, the hypothesis `h0` and three identifications as hypotheses.
With the preparation `cssGate H S (Lc k)` of `FTQCLean/FT/Tower/CSSGateState.lean` (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–443: the ancilla `(I ⊗ U)(|00⟩ + |11⟩)`; the circuit is
our choice) all of these are discharged here for every such chain of corrections; the identity
correction `Lc k = id`, whose ancilla is at frame level the encoded Bell pair
(`cssGate_id_mem_bellStab`), is one case. The fault laws of the towers are hypotheses here; they
are derived from one noise law on all locations of the protocol in
`FT/ConstantOverheadJointNoise.lean`.

## Main statements

* `FTQCLean.Tower.cssGate_ancillaQuality_lev`: the ancilla `cssGate H S L` unencoded at level `n`
  of the Steane tower has the ancilla quality in `graphStab H S L`, a pair stabilizer of `L`.
* `FTQCLean.Tower.cssGateChain`: the chain of stages whose gate of stage `k` is fed with
  `cssGate H S (Lc k)` and corrected by `Lc k`.
* `CircuitMemory.IsSSFSector.cssGateChain_fails_le`: the failure bound of that chain.
* `FTQCLean.Tower.isPairStab_logicalCnotZ`: the logical controlled-NOT within one block is such a
  correction.
* `CSSCode.hgp_cssGate_id_mem_bellStab`: for `hgp H₁ H₂` and its `X` check matrix,
  `cssGate (hgpHX H₁ H₂) C_Z id` prepares the encoded Bell pair at frame level.

**Scope restriction (frame level; one sector):** the correction `Lc k` is the action of the gate
on `Z`-type operators; that `cssGate H C_Z (Lc k)` prepares the logical state `(I ⊗ Ū)|Φ̄⟩` is not
proved, and the chain treats the `Z` sector only (`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset Matrix

namespace FTQCLean.Tower

open CircuitMemory SmallSetFlip ConstantOverheadCircuit FTQCLean.Tower.Steane

/-- **The ancilla of a teleported gate with linear correction from the Steane unencoding tower**
(Gottesman `1310.2984v3`, Section 6, lines 441–443; Sections 3 and 5 for the tower). For any
linear correction `L` preserving `S`, the ancilla prepared by `cssGate H S L` (our choice of
circuit) and unencoded at level `n` has the ancilla quality `AncillaQuality` in `graphStab H S L`
at rate `2 · |unencoding gadget| · p` with failure probability
`|cssGate H S L| · p · levelRatio 1 p ^ (2 ^ n - 1)`, and that subspace is a pair stabilizer of
`L`. -/
theorem cssGate_ancillaQuality_lev {Q : Type} [Fintype Q] [DecidableEq Q] {ρ : Type*}
    [Fintype ρ] (H : Matrix ρ Q F2) (S : Submodule F2 (Q → F2)) (L : (Q → F2) →ₗ[F2] (Q → F2))
    (hL : ∀ s ∈ S, L s ∈ S) (n : ℕ)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (steaneUnenc.lev (cssGate H S L) n).circ.Loc}
    {F : Ω → (steaneUnenc.lev (cssGate H S L) n).circ.Loc →
      Symp (steaneUnenc.lev (cssGate H S L) n).circ.Q F2}
    {s : Ω → (steaneUnenc.lev (cssGate H S L) n).circ.Loc → F2}
    (hadm : ∀ ω, (steaneUnenc.lev (cssGate H S L) n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (steaneUnenc.lev (cssGate H S L) n).circ.frag.recLaw (s ω) = 0 → μ ω = 0)
    {p : ℝ} (hp : 0 ≤ p) (hΦ : IsLocalStochasticSet μ Φ p) (hc : steane.levelRatio 1 p ≤ 1 / 2) :
    AncillaQuality μ (graphStab H S L)
      (fun ω => zSector ((steaneUnenc.lev (cssGate H S L) n).residual
        (steaneUnenc.frLev (cssGate H S L) decTrX decTrZ n) (F ω) (s ω)))
      (fun ω => (steaneUnenc.unencodeGadget 1 (cssGate H S L) n).region (Φ ω))
      (2 * Fintype.card steaneUnenc.frag.Loc * p)
      (Fintype.card (cssGate H S L).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n - 1))) ∧
    IsPairStab H S (graphStab H S L) L :=
  ⟨steane_ancillaQuality_lev (cssState_wellFormed _) (cssState_out_mem _) (cssState_not_isMeas _)
    n zSector_local (cssGate_h0 H S L) hμ0 hadm hs0 hp hΦ hc, isPairStab_graphStab hL⟩

/-- **The chain of stages with ancillas of linear corrections from the Steane tower** (Gottesman
`1310.2984v3`, Sections 5 to 7, the ancillas of Section 6, lines 441–443). From the bits of the
stages, the stages `gate` followed by a teleported gate, the ideal outcome strings, the initial
residual and region, the corrections `Lc k`, and, for each stage `k`, the level `n k` of the
tower and the fault path `Φ k`, the faults `F k` and the records `s k` of the tower unencoding
the ancilla prepared by `cssGate H S (Lc k)` (our choice of circuit): the ancilla residual of
stage `k` is the `Z` sector of the residual of the tower, its region is the region of the
unencoding gadget on the fault path, and the correction is `Lc k`. -/
noncomputable def cssGateChain {Ω : Type*} {Q C : Type} [Fintype Q] [DecidableEq Q] [Fintype C]
    {T : ℕ} (H : Matrix C Q F2) (S : Submodule F2 (Q → F2))
    (Lc : ℕ → (Q → F2) →ₗ[F2] (Q → F2)) (bits : Ω → ℕ → Finset (Bit Q C T))
    (gate : Finset ℕ) (ideal : ℕ → Ω → Q → F2) (init : Ω → Q → F2) (initReg : Ω → Finset Q)
    (n : ℕ → ℕ)
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Loc → F2) :
    GateChain Ω Q C T where
  bits := bits
  gate := gate
  anc k ω := zSector ((steaneUnenc.lev (cssGate H S (Lc k)) (n k)).residual
    (steaneUnenc.frLev (cssGate H S (Lc k)) decTrX decTrZ (n k)) (F k ω) (s k ω))
  ancReg k ω := (steaneUnenc.unencodeGadget 1 (cssGate H S (Lc k)) (n k)).region (Φ k ω)
  ideal := ideal
  corr k := Lc k
  init := init
  initReg := initReg

/-- **The logical controlled-NOT within one block is a correction of the chain** (Gottesman
`1310.2984v3`, Section 6, line 443; FGL `1808.03821`, Section 4): for the logical `X` operator
`xt` of the target, which commutes with the `Z` stabilizers, and the logical `Z` operator `zc` of
the control, `graphStab H S (logicalCnotZ xt zc)` is a pair stabilizer of `logicalCnotZ xt zc`;
its ancilla is `cssGate H S (logicalCnotZ xt zc)`. -/
theorem isPairStab_logicalCnotZ {Q : Type} [Fintype Q] {ρ : Type*} [Fintype ρ]
    (H : Matrix ρ Q F2) {S : LinearCode F2 Q} {xt : Q → F2} (hx : xt ∈ S.dual) (zc : Q → F2) :
    IsPairStab H S (graphStab H S (logicalCnotZ xt zc)) (logicalCnotZ xt zc) :=
  isPairStab_graphStab (logicalCnotZ_mem hx zc)

end FTQCLean.Tower

namespace CircuitMemory

open SmallSetFlip ConstantOverheadCircuit FTQCLean.Tower FTQCLean.Tower.Steane

variable {Q C : Type} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}
  {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)}
  {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

open Classical in
/-- **The chain of memory and teleported-gate stages with the ancillas `cssGate` from the Steane
tower** (Gottesman `1310.2984v3`, Main Theorem 1 condition (iv), Sections 5 to 7, the ancillas of
Section 6, lines 441–443; FGL `1808.03821`, Lemma 5).
`IsSSFSector.gateChain_fails_le_of_steaneTower` for the chain `cssGateChain`, whose gate of
stage `k` uses the ancilla `cssGate H S (Lc k)` (our choice of circuit) and the correction `Lc k`,
for linear corrections preserving `S`: the circuit hypotheses are `cssState_wellFormed`,
`cssState_out_mem` and `cssState_not_isMeas`, `h0` is `cssGate_h0`, and the identifications of
the correction, the ancilla residual and the ancilla region hold by definition of
`cssGateChain`. For `40 p ≤ memResRate D k₀`, the probability that the chain fails within `N`
stages is at most the initial failure probability plus
`∑_{k < N} (T ε + [k ∈ gate] (|cssGate H S (Lc k)| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε))`.

**Scope restriction (frame level; one sector):** see the module docstring. -/
theorem IsSSFSector.cssGateChain_fails_le (hH : IsSSFSector H 𝓕 S G c W M Δ D V')
    {d : ℕ} (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Lc : ℕ → (Q → F2) →ₗ[F2] (Q → F2))
    (bits : Ω → ℕ → Finset (Bit Q C T)) (gate : Finset ℕ) (hL : ∀ k ∈ gate, ∀ x ∈ S, Lc k x ∈ S)
    (ideal : ℕ → Ω → Q → F2) (init : Ω → Q → F2) (initReg : Ω → Finset Q) (n : ℕ → ℕ)
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.Loc → F2) {r : ℝ}
    (hΦb : ∀ k, IsLocalStochasticSet w (fun ω ↦ bits ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate D (1 + M * Δ) ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ V')
    (hinit : IsLocalStochasticSet w initReg (memResRate D (1 + M * Δ)))
    (hideal : ∀ k ω, H *ᵥ ideal k ω = 0)
    (hadm : ∀ k ∈ gate, ∀ ω,
      (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ gate, ∀ ω,
      (steaneUnenc.lev (cssGate H S (Lc k)) (n k)).circ.frag.recLaw (s k ω) = 0 → w ω = 0)
    {p : ℝ} (hp : 0 ≤ p) (hΦ : ∀ k ∈ gate, IsLocalStochasticSet w (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) (hb : 40 * p ≤ memResRate D (1 + M * Δ)) (N : ℕ) :
    ∑ ω with (cssGateChain H S Lc bits gate ideal init initReg n Φ F s).Fails H 𝓕 G d S
        (fun k ↦ graphStab H S (Lc k)) N ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (init ω) (initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card Q) D d +
          if k ∈ gate then
            Fintype.card (cssGate H S (Lc k)).circ.Loc *
                (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
              memPeierls (Fintype.card Q) D d
          else 0) ∧
    IsLocalStochasticSet w
      ((cssGateChain H S Lc bits gate ideal init initReg n Φ F s).state H 𝓕 G d N).2
      (memResRate D (1 + M * Δ)) :=
  hH.gateChain_fails_le_of_steaneTower hd1 hdW hw0 hw1
    (cssGateChain H S Lc bits gate ideal init initReg n Φ F s) hΦb hr0 hr hinit hideal Lc hL
    (fun _ _ ↦ rfl) (fun k ↦ cssGate H S (Lc k)) n (fun _ _ ↦ cssState_wellFormed _)
    (fun _ _ ↦ cssState_out_mem _) (fun _ _ ↦ cssState_not_isMeas _)
    (fun k _ ↦ cssGate_h0 H S (Lc k)) Φ F s hadm hs0 hp hΦ hc hb (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) N

end CircuitMemory

namespace CSSCode

open CircuitMemory FTQCLean.Tower

variable {r₁ n₁ r₂ n₂ : Type} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The kernel of the `X` check matrix of a hypergraph product code is exactly `C_X^⊥`. -/
theorem hgpHX_mulVec_eq_zero_iff (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (z : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) :
    hgpHX H₁ H₂ *ᵥ z = 0 ↔ z ∈ (CSSCode.hgp H₁ H₂).C_X.dual :=
  ofCheck_mulVec_eq_zero_iff _ _ _ z

/-- **The ancilla of the identity gate on a hypergraph product code is the encoded Bell pair at
frame level** (Gottesman `1310.2984v3`, Section 6, lines 441–449): every `Z`-type input error of
`cssGate (hgpHX H₁ H₂) C_Z id`, the ancilla of the stages with `Lc k = id` in
`CSSCode.hgp_cssGateChain_outcome_tv_le_of_jointNoise`, propagates into the stabilizer group
`bellStab` of the encoded Bell pair of `hgp H₁ H₂`. -/
theorem hgp_cssGate_id_mem_bellStab (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (v : Symp (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id).circ.Q F2)
    (hv : Symp.x v = 0) :
    Symp.comap (cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id).out
      ((cssGate (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id).circ.frag.outFrame v 0) ∈
        (CSSCode.hgp H₁ H₂).bellStab :=
  cssGate_id_mem_bellStab _ (hgpHX_mulVec_eq_zero_iff H₁ H₂) v hv

end CSSCode
