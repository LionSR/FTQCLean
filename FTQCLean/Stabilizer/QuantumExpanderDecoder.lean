/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPDecoder
import FTQCLean.Stabilizer.QuantumExpander

/-!
# Quantum expander codes: the choice of codes and the decoder

Section 3 of the hypergraph product notes builds the quantum expander code from a good LDPC code
`C` with a parity-check matrix `H` of full row rank, and decodes it with Lemma 3.1 and a decoder
of `C`.

**Local fix (§3.1, the second code).** The notes take `C_A = C` and `C_B = Cᵀ`, the code checked
by `Hᵀ`, and claim `k_Q = k²`. By their own Proposition 2.3 this product encodes
`k_A k_B + k_Aᵀ k_Bᵀ = k · 0 + 0 · k = 0` qubits: `k_B = k_Aᵀ = dim Cᵀ = 0` because `H` has
independent rows (`CSSCode.numLogical_hgp_transpose_eq_zero`). The
parameters `k_Q = k²` and `d_Q ≥ d` hold for the product of `C` with itself, which is also the
setting of Lemma 3.1; it has `n² + (n - k)²` qubits rather than `2 n (n - k)`. That code and its
parameters are `CSSCode.hgp_self_of_linearIndependent` and `CSSCode.exists_hgp_tannerCode`.

The decoder for the quantum expander code follows from Lemma 3.1 and any decoder of `C`
correcting `t` errors. The notes use the bit-flip decoder; here the minimum-weight decoder of `C`
is used, which corrects every error of weight `t` with `2 t + 1 ≤ d`. For the Tanner code of an
expander, `d` is linear in `n`, so the quantum decoder corrects a number of errors proportional to
`n`, the square root of the number of qubits.

Source: R. Trivedi, NAT7038: High rate codes (Winter 2026), *Hypergraph product codes*, §3.1
and the closing paragraph of §3.2.

## Main statements

* `CSSCode.numLogical_hgp_transpose_eq_zero`: the product of `C` with `Cᵀ` encodes no qubit.
* `CSSCode.exists_hgpCorrection_of_minDist`: Lemma 3.1 with the minimum-weight decoder.
* `CSSCode.exists_hgp_tannerCode_correction`: the decoder of the quantum expander code.
-/

open Finset Matrix Module

namespace CSSCode

/-- **Trivedi, NAT7038 (2026), HGP notes, §3.1 (the printed choice `C_B = Cᵀ`).** If the rows
of `H` are linearly independent, the hypergraph product of the code checked by `H` with the code
checked by `Hᵀ` encodes no logical qubit, by Proposition 2.3.

**Local fix (§3.1):** the notes claim `k_Q = k²` for this product; that count holds for the
product of the code with itself, `CSSCode.hgp_self_of_linearIndependent`. -/
theorem numLogical_hgp_transpose_eq_zero {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    [DecidableEq n] {H : Matrix r n F2} (hH : LinearIndependent F2 H.row) :
    (CSSCode.hgp H Hᵀ).toStabCode.numLogical = 0 := by
  have hbot : LinearCode.ofCheck Hᵀ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [LinearCode.mem_ofCheck, Matrix.mulVec_transpose] at hy
    rw [Submodule.mem_bot]
    funext i
    refine Fintype.linearIndependent_iff.1 hH y ?_ i
    rw [← hy, Matrix.vecMul_eq_sum]
    rfl
  rw [CSSCode.numLogical_hgp, hbot, finrank_bot]
  simp

/-- **Trivedi, NAT7038 (2026), HGP notes, Lemma 3.1, with the minimum-weight decoder.** If `H`
has linearly independent rows and `2 t + 1` is at most the distance of the code checked by `H`,
the hypergraph product `CSSCode.hgp H H` has a correction, a function of the syndrome, that undoes
every Pauli error whose `X` and `Z` parts have weight at most `t`, up to a global phase. -/
theorem exists_hgpCorrection_of_minDist {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r]
    [DecidableEq n] {H : Matrix r n F2} (hH : LinearIndependent F2 H.row) {t : ℕ}
    (ht : ((2 * t + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (n → F2))) :
    ∃ corr : ((r × n) ⊕ (n × r) → F2) → Pauli ((n × n) ⊕ (r × r)),
      ∀ E : Pauli ((n × n) ⊕ (r × r)), hammingNorm E.x ≤ t → hammingNorm E.z ≤ t →
        ∀ ψ ∈ (CSSCode.hgp H H).toStabCode.codeSpace, ∃ k : ZMod 4,
          Pauli.toMatrix (corr (Pauli.syndrome (checkGenerators (hgpHX H H) (hgpHZ H H)) E)) *ᵥ
            (Pauli.toMatrix E *ᵥ ψ) = Complex.I ^ k.val • ψ :=
  exists_hgpCorrection hH (LinearCode.isSyndromeDecoder_minWeightDecoder H ht)

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Trivedi, NAT7038 (2026), HGP notes, closing paragraph of §3.2: the decoder of the quantum
expander code.** Let `G` be a `Δ`-regular `λ`-spectral expander and let every local code be a
binary `[Δ, k_B, ≥ d_B]` code. There is a parity-check matrix `H` of the Tanner code with
independent rows such that, for every `t` with `2 t + 1 ≤ ε_B (ε_B - λ / Δ) |E|`
(`ε_B = d_B / Δ`), the quantum expander code `CSSCode.hgp H H` has a correction that undoes every
Pauli error whose `X` and `Z` parts have weight at most `t`, up to a global phase.

**Local fix (§3.1):** the quantum expander code is the product of the Tanner code with itself,
see the module docstring. The decoder is built from the minimum-weight decoder of the Tanner code
instead of the bit-flip decoder of the notes. -/
theorem exists_hgp_tannerCode_correction {Δ kB dB : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)} (hBdim : ∀ v, finrank F2 (B v) = kB)
    (hBdist : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) :
    ∃ (r : ℕ) (H : Matrix (Fin r) G.edgeSet F2),
      LinearCode.ofCheck H = LinearCode.tannerCode G B ∧ LinearIndependent F2 H.row ∧
      ∀ t : ℕ, ((2 * t + 1 : ℕ) : ℝ) ≤ (dB : ℝ) / Δ * ((dB : ℝ) / Δ - lam / Δ) * #G.edgeFinset →
        ∃ corr : ((Fin r × G.edgeSet) ⊕ (G.edgeSet × Fin r) → F2) →
            Pauli ((G.edgeSet × G.edgeSet) ⊕ (Fin r × Fin r)),
          ∀ E : Pauli ((G.edgeSet × G.edgeSet) ⊕ (Fin r × Fin r)),
            hammingNorm E.x ≤ t → hammingNorm E.z ≤ t →
            ∀ ψ ∈ (CSSCode.hgp H H).toStabCode.codeSpace, ∃ k : ZMod 4,
              Pauli.toMatrix
                (corr (Pauli.syndrome (checkGenerators (hgpHX H H) (hgpHZ H H)) E)) *ᵥ
                (Pauli.toMatrix E *ᵥ ψ) = Complex.I ^ k.val • ψ := by
  obtain ⟨r, H, hH, hli, -, -, -, hdist⟩ :=
    LinearCode.exists_check_tannerCode hG hexp hlam hBdim hBdist
  refine ⟨r, H, hH, hli, fun t ht ↦ exists_hgpCorrection_of_minDist hli ?_⟩
  rw [hH, LinearCode.natCast_le_minDist_iff]
  intro x hx hx0
  exact_mod_cast ht.trans (hdist x hx hx0)

end CSSCode
