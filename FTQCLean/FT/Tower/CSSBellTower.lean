/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncillaTower
import FTQCLean.FT.Tower.CSSBell

/-!
# Encoded Bell pairs of hypergraph product codes from the Steane unencoding tower

The composition on quantum expander codes under circuit noise with ancillas from the Steane
unencoding tower (`CSSCode.hgp_composed_tv_le_of_steaneTower`) takes as hypotheses, for the
preparation `X k` of the ancilla pair of every gate stage, that it is well formed, acts on and
never measures its outputs, and satisfies the hypothesis `h0` at level `0`. For the teleported
gates whose ancilla is the encoded Bell pair of the hypergraph product code `hgp H₁ H₂`
(Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449, with the identity correction), all four
are discharged here by the preparation `cssBell (hgp H₁ H₂)` of
`FTQCLean/FT/Tower/CSSBell.lean`, built for every CSS code (the circuit is our choice).

## Main statements

* `CSSCode.hgp_composed_tv_le_of_cssBellTower`: the composition on `hgp H₁ H₂` with the encoded
  Bell pairs of `hgp H₁ H₂` as ancillas, prepared and unencoded in the Steane tower, without the
  circuit hypotheses and `h0`.

**Scope restriction (identity correction; identifications):** every gate stage uses the encoded
Bell pair, so the Pauli-frame correction of every gate is the identity (`hcorr`); the
identifications `hanc` and `hreg` of the ancilla residual and region with the tower remain
hypotheses, as in `FTQCLean/FT/ConstantOverheadAncillaTower.lean`
(`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset Matrix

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
proof of Theorem 1). `CSSCode.hgp_composed_tv_le_of_steaneTower` with every ancilla prepared by
`cssBell (hgp H₁ H₂)` (our choice of circuit) and unencoded at level `n k` of the Steane tower,
and the identity correction: the circuit hypotheses are `cssBell_wellFormed`,
`cssBell_out_mem` and `cssBell_not_isMeas`, and `h0` is `cssBell_h0` with
`hgpHX_mulVec_eq_zero_of_mem_dual`.

**Scope restriction (identity correction; identifications):** see the module docstring. -/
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
    (hν0 : ∀ E ξ, 0 ≤ ν E ξ) (hν1 : ∀ E, ∑ ξ, ν E ξ = 1)
    (γ : GateChain (Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ)
      ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T)
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ γ.ideal k ω = 0)
    (hcorr : ∀ k ∈ γ.gate,
      γ.corr k = (LinearMap.id : ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] _)) (n : ℕ → ℕ)
    (Φ : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      Finset (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Loc)
    (F : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Loc →
        Symp (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Q F2)
    (s : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ γ.gate, ∀ ω,
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ γ.gate, ∀ ω,
      (steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).circ.frag.recLaw (s k ω) = 0 →
        inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 = 0)
    (hΦ : ∀ k ∈ γ.gate, IsLocalStochasticSet
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2)
    (hb : 40 * p ≤ memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))
    (hanc : ∀ k ∈ γ.gate, ∀ ω, γ.anc k ω = zSector
      ((steaneUnenc.lev (cssBell (CSSCode.hgp H₁ H₂)) (n k)).residual
        (steaneUnenc.frLev (cssBell (CSSCode.hgp H₁ H₂)) decTrX decTrZ (n k)) (F k ω) (s k ω)))
    (hreg : ∀ k ∈ γ.gate, ∀ ω,
      γ.ancReg k ω =
        (steaneUnenc.unencodeGadget 1 (cssBell (CSSCode.hgp H₁ H₂)) (n k)).region (Φ k ω))
    {Out' : Type*} [Fintype Out']
    {run : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      OptionOutLaw Out'}
    {ideal : Out' → ℝ}
    (hstages : ∀ ω, ¬ γ.onStages.Fails (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
      (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (CSSCode.hgp H₁ H₂).C_Z
      (fun _ ↦ graphStab (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z LinearMap.id) N ω →
      run ω = liftIdeal ideal)
    (hrun : ∀ ω, IsProbDist (run ω)) (hideal' : IsProbDist ideal) :
    tvDist (fun x ↦ ∑ ω, inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 *
        run ω x) (liftIdeal ideal) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
        if k ∈ γ.gate then
          Fintype.card (cssBell (CSSCode.hgp H₁ H₂)).circ.Loc *
              (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) :=
  hgp_composed_tv_le_of_steaneTower hL hw₁ hw₂ hw₁0 hd1 hdm τ hw hκ0 hκ1 hp0 hr0 hr hKp hν0 hν1 γ
    hideal (fun _ ↦ LinearMap.id) (fun _ _ _ hx ↦ hx) hcorr (fun _ ↦ cssBell (CSSCode.hgp H₁ H₂)) n
    (fun _ _ ↦ cssBell_wellFormed _) (fun _ _ ↦ cssBell_out_mem _)
    (fun _ _ ↦ cssBell_not_isMeas _)
    (fun _ _ ↦ cssBell_h0 _ (hgpHX_mulVec_eq_zero_of_mem_dual H₁ H₂)) Φ F s hadm hs0 hΦ hc hb hanc
    hreg hstages hrun hideal'

end CSSCode
