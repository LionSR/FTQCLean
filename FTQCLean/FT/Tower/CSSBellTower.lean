/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncillaTower
import FTQCLean.FT.Tower.CSSBell

/-!
# Encoded Bell pairs of CSS codes from the Steane unencoding tower

The run of a chain of stages on quantum expander codes under circuit noise with ancillas from
the Steane unencoding tower and a final readout (`CSSCode.hgp_composed_tv_le_of_steaneTower`) is
stated for an arbitrary chain of stages and arbitrary preparations `X k`. It takes as hypotheses
that every preparation is well formed, acts on and never measures its outputs, and satisfies the
hypothesis `h0` at level `0`, and three equations identifying the ancilla residual, the ancilla
region and the correction of the chain with those of the tower. For the teleported gates whose
ancilla is the encoded Bell pair (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449,
with the identity correction), all of these are discharged here: the preparation is `cssBell C`
of `FTQCLean/FT/Tower/CSSBell.lean`, built for every CSS code `C` (the circuit is our choice),
and the chain `cssBellChain` is built from the tower, so that its ancilla residual, its ancilla
region and its correction are those of the tower by definition. What is not discharged is the
law of the tower faults (the hypothesis `hΦ`), the law of the final readout flips, and the ideal
outcome strings, which are data of zero syndrome.

## Main statements

* `cssBell_ancillaQuality_lev`: for any CSS code `C`, the encoded Bell pair prepared by
  `cssBell C` and unencoded at level `n` of the Steane tower has the ancilla quality, in the
  graph subspace of the identity, of the gate teleportation, and that subspace is a pair
  stabilizer of the identity correction.
* `cssBellChain`: the chain of stages whose gates are fed with these encoded Bell pairs.
* `CSSCode.hgp_composed_tv_le_of_cssBellTower`: the run on `hgp H₁ H₂` from a perfect block,
  with the encoded Bell pairs of `hgp H₁ H₂` as ancillas and a final transversal readout, in total
  variation from the ideal logical outcome, stated on the primitive data of the chain (the stages
  followed by a gate, the ideal outcome strings, the levels, and the fault paths, faults and
  records of each tower), without the circuit hypotheses, `h0` and the identifications.

**Scope restriction (identity correction; tower fault laws):** every gate stage uses the encoded
Bell pair, so the Pauli-frame correction of every gate is the identity; teleported gates with
another correction need another ancilla. The fault paths, faults and records of the towers are
arbitrary functions of the sample, and their law (`hΦ`, local stochastic of rate `p` on the
joint law) is a hypothesis, not derived from the circuit noise of the extraction rounds
(`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset Matrix

namespace FTQCLean.Tower

open CircuitMemory SmallSetFlip ConstantOverheadCircuit FTQCLean.Tower.Steane

/-- **The encoded Bell pair of a CSS code from the Steane unencoding tower** (Gottesman
`1310.2984v3`, Section 6, lines 441–449; Sections 3 and 5 for the tower). For a CSS code `C` and
a check matrix `H` vanishing on `C_X^⊥`, the pair prepared by `cssBell C` (our choice of circuit)
and unencoded at level `n` has the ancilla quality `AncillaQuality` in the graph subspace of the
identity at rate `2 · |unencoding gadget| · p` with failure probability
`|cssBell C| · p · levelRatio 1 p ^ (2 ^ n - 1)`, and that subspace is a pair stabilizer of the
identity correction. -/
theorem cssBell_ancillaQuality_lev {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    {ρ : Type*} [Fintype ρ] {H : Matrix ρ Q F2} (hH : ∀ z ∈ C.C_X.dual, H *ᵥ z = 0) (n : ℕ)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (steaneUnenc.lev (cssBell C) n).circ.Loc}
    {F : Ω → (steaneUnenc.lev (cssBell C) n).circ.Loc →
      Symp (steaneUnenc.lev (cssBell C) n).circ.Q F2}
    {s : Ω → (steaneUnenc.lev (cssBell C) n).circ.Loc → F2}
    (hadm : ∀ ω, (steaneUnenc.lev (cssBell C) n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (steaneUnenc.lev (cssBell C) n).circ.frag.recLaw (s ω) = 0 → μ ω = 0) {p : ℝ}
    (hp : 0 ≤ p) (hΦ : IsLocalStochasticSet μ Φ p) (hc : steane.levelRatio 1 p ≤ 1 / 2) :
    AncillaQuality μ (graphStab H C.C_Z LinearMap.id)
      (fun ω => zSector ((steaneUnenc.lev (cssBell C) n).residual
        (steaneUnenc.frLev (cssBell C) decTrX decTrZ n) (F ω) (s ω)))
      (fun ω => (steaneUnenc.unencodeGadget 1 (cssBell C) n).region (Φ ω))
      (2 * Fintype.card steaneUnenc.frag.Loc * p)
      (Fintype.card (cssBell C).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n - 1))) ∧
    IsPairStab H C.C_Z (graphStab H C.C_Z LinearMap.id)
      (LinearMap.id : (Q → F2) →ₗ[F2] (Q → F2)) :=
  ⟨steane_ancillaQuality_lev (cssBell_wellFormed C) (cssBell_out_mem C) (cssBell_not_isMeas C)
    n zSector_local (cssBell_h0 C hH) hμ0 hadm hs0 hp hΦ hc,
    isPairStab_graphStab fun _ h => h⟩

/-- **The chain of stages with encoded Bell pairs from the Steane tower** (Gottesman
`1310.2984v3`, Sections 5 to 7, the ancillas of Section 6, lines 441–449). From the bits of the
stages, the stages `gate` followed by a teleported gate, the ideal outcome strings, the initial
residual and region, and, for each stage `k`, the level `n k` of the tower and the fault path
`Φ k`, the faults `F k` and the records `s k` of the tower unencoding the encoded Bell pair
prepared by `cssBell Cc` (our choice of circuit): the ancilla residual of stage `k` is the
`Z` sector of the residual of the tower, its region is the region of the unencoding gadget on
the fault path, and the correction is the identity. -/
noncomputable def cssBellChain {Ω : Type*} {Q C : Type} [Fintype Q] [DecidableEq Q] {T : ℕ}
    (Cc : CSSCode Q) (bits : Ω → ℕ → Finset (Bit Q C T)) (gate : Finset ℕ)
    (ideal : ℕ → Ω → Q → F2) (init : Ω → Q → F2) (initReg : Ω → Finset Q) (n : ℕ → ℕ)
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (cssBell Cc) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (cssBell Cc) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (cssBell Cc) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (cssBell Cc) (n k)).circ.Loc → F2) :
    GateChain Ω Q C T where
  bits := bits
  gate := gate
  anc k ω := zSector ((steaneUnenc.lev (cssBell Cc) (n k)).residual
    (steaneUnenc.frLev (cssBell Cc) decTrX decTrZ (n k)) (F k ω) (s k ω))
  ancReg k ω := (steaneUnenc.unencodeGadget 1 (cssBell Cc) (n k)).region (Φ k ω)
  ideal := ideal
  corr _ := (LinearMap.id : (Q → F2) →ₗ[F2] (Q → F2))
  init := init
  initReg := initReg

end FTQCLean.Tower

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT FTQCLean.Tower
  FTQCLean.Tower.Steane

variable {r₁ n₁ r₂ n₂ : Type} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

variable {Ξ : Type*} [Fintype Ξ]

open Classical in
/-- **Composition with small-set-flip memory and teleported gates under circuit noise, with
encoded Bell pairs of the hypergraph product code as ancillas** (Gottesman `1310.2984v3`,
Sections 5 to 7, the ancillas of Section 6, lines 441–502; FGL `1808.03821`, Lemma 5 and the
proof of Theorem 1). The specialization of the general statement
`CSSCode.hgp_composed_tv_le_of_steaneTower` to the chain `cssBellChain` on the stages of the
sample `ω = (E, ξ)` (bits `stageBitsAt E k`, from a perfect block), whose every ancilla is prepared
by `cssBell (hgp H₁ H₂)` (our choice of circuit) and unencoded at level `n k` of the Steane
tower, with the identity correction. The circuit hypotheses are `cssBell_wellFormed`,
`cssBell_out_mem` and `cssBell_not_isMeas`, `h0` is `cssBell_h0` with
`hgpHX_mulVec_eq_zero_of_mem_dual`, and the identifications of the ancilla residual, the
ancilla region and the correction hold by definition of `cssBellChain`. The law of the logical
outcome of the run, read out transversally after `N` stages, is within total variation
`∑_{k < N} (T ε + [k ∈ gate] (|cssBell| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε)) + ε` of the law
of the logical readout of the ideal final string.

**Scope restriction (identity correction; tower fault laws):** see the module docstring. -/
theorem hgp_composed_tv_le_of_cssBellTower {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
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
    {ν : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) → Ξ → ℝ}
    (hν0 : ∀ E ξ, 0 ≤ ν E ξ) (hν1 : ∀ E, ∑ ξ, ν E ξ = 1) (gate : Finset ℕ)
    (idealOut : ℕ → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ idealOut k ω = 0) (n : ℕ → ℕ)
    (Φ : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      Finset (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Loc)
    (F : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Loc →
        Symp (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Q F2)
    (s : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ gate, ∀ ω,
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ gate, ∀ ω,
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.frag.recLaw (s k ω) = 0 →
        inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 = 0)
    (hΦ : ∀ k ∈ gate, IsLocalStochasticSet
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2)
    (hb : 40 * p ≤ memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))
    {K : Type*} [Fintype K] [DecidableEq K]
    (ρ : GateChain.Readout (Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ)
      ((n₁ × n₂) ⊕ (r₁ × r₂)) K)
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, ρ.logical s = 0)
    (hfin : ∀ ω, hgpHX H₁ H₂ *ᵥ ρ.final ω = 0) (hm : ∀ ω q, ρ.flip ω q ≠ 0 → q ∈ ρ.flipReg ω)
    (hflip : IsLocalStochasticSet
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) ρ.flipReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))) :
    tvDist (fun x ↦ ∑ ω with (cssBellChain (CSSCode.hgp H₁ H₂) (fun ω k ↦ stageBitsAt ω.1 k)
          gate idealOut (fun _ ↦ 0) (fun _ ↦ ∅) n Φ F s).outcome (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
          (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d ρ N ω = x,
          inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2)
        (fun x ↦ ∑ ω with ρ.logical (ρ.final ω) = x,
          inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
        if k ∈ gate then
          Fintype.card (cssBell (CSSCode.hgp H₁ H₂)).circ.Loc *
              (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d :=
  hgp_composed_tv_le_of_steaneTower hL hw₁ hw₂ hw₁0 hd1 hdm τ hw hκ0 hκ1 hp0 hr0 hr hKp hν0 hν1
    (cssBellChain (CSSCode.hgp H₁ H₂) (fun ω k ↦ stageBitsAt ω.1 k) gate idealOut (fun _ ↦ 0)
      (fun _ ↦ ∅) n Φ F s)
    hideal (fun _ ↦ LinearMap.id) (fun _ _ _ hx ↦ hx) (fun _ _ ↦ rfl)
    (fun _ ↦ cssBell (CSSCode.hgp H₁ H₂)) n (fun _ _ ↦ cssBell_wellFormed _)
    (fun _ _ ↦ cssBell_out_mem _) (fun _ _ ↦ cssBell_not_isMeas _)
    (fun _ _ ↦ cssBell_h0 _ (hgpHX_mulVec_eq_zero_of_mem_dual H₁ H₂)) Φ F s hadm hs0 hΦ hc hb
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ρ hℓ hfin hm hflip

end CSSCode
