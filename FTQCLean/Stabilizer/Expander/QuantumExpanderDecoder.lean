/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.Decoder
import FTQCLean.Stabilizer.Expander.QuantumExpander
import FTQCLean.Classical.LDPC.TannerDecoding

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
Recorded in `docs/paper-gaps/trivedi_hgp_transpose_choice.tex`.

The decoder for the quantum expander code follows from Lemma 3.1 and any decoder of `C`
correcting `t` errors. The notes use the bit-flip decoder of Sipser and Spielman: a syndrome `σ`
is lifted to a word `R σ` with that syndrome (`H R = 1`), the bit-flip decoder is run on it for
`T` rounds, and the codeword it returns is subtracted (`LinearCode.bitFlipSyndromeDecoder`). By
Theorem 5.1 of the recap notes this corrects every error of weight `t` with
`t / |E| < θ² d_B² / Δ² ((1 - 3θ) / (1 - θ) - λ / (θ d_B))` once `T` exceeds `log |E| / α`
(`CSSCode.exists_hgp_tannerCode_bitFlipCorrection`). The minimum-weight decoder of `C`, which
corrects every error of weight `t` with `2 t + 1 ≤ d`, gives the same conclusion without the
running time (`CSSCode.exists_hgp_tannerCode_correction`). For the Tanner code of an expander,
both bounds are linear in `n`, so the quantum decoder corrects a number of errors proportional
to `n`, the square root of the number of qubits.

Source: R. Trivedi, NAT7038: High rate codes (Winter 2026), *Hypergraph product codes*, §3.1
and the closing paragraph of §3.2.

## Main statements

* `CSSCode.numLogical_hgp_transpose_eq_zero`: the product of `C` with `Cᵀ` encodes no qubit.
* `CSSCode.exists_hgpCorrection_of_minDist`: Lemma 3.1 with the minimum-weight decoder.
* `CSSCode.exists_hgp_tannerCode_correction`: the decoder of the quantum expander code, from
  the minimum-weight decoder.
* `LinearCode.isSyndromeDecoder_bitFlipSyndromeDecoder`: the bit-flip decoder of a Tanner code on
  an expander, run on a lift of the syndrome, is a syndrome decoder.
* `CSSCode.exists_hgp_tannerCode_bitFlipCorrection`: the decoder of the quantum expander code,
  from the bit-flip decoder.

Source for the bit-flip decoder: R. Trivedi, NAT7038 (2026), *Recap of classical codes*,
Theorem 5.1.
-/

open Finset Matrix Module

namespace LinearCode

section BitFlip

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The syndrome decoder obtained from the bit-flip decoder: lift the syndrome `σ` to the word
`R σ`, run `T` rounds of the bit-flip decoder on it, and add the codeword it returns (Trivedi,
NAT7038 (2026), HGP notes, closing paragraph of §3.2, with the decoder of the Recap notes,
Section 5). -/
noncomputable def bitFlipSyndromeDecoder (B : ∀ v, LinearCode F2 (G.incidenceSet v)) (θ : ℝ)
    (dB T : ℕ) {r : Type*} [Fintype r] (R : Matrix G.edgeSet r F2) (σ : r → F2) :
    G.edgeSet → F2 :=
  R *ᵥ σ + (bitFlipStep B θ dB)^[T] (R *ᵥ σ)

/-- **The bit-flip decoder as a syndrome decoder** (Trivedi, NAT7038 (2026), Recap, Theorem 5.1,
used in the HGP notes, closing paragraph of §3.2). Let `G` be a `Δ`-regular `λ`-spectral
expander, let every local code have distance at least `d_B`, let `0 < θ < 1 / 3`, let `H` check
the Tanner code and `H R = 1`. If `t / |E| < θ² d_B² / Δ² ((1 - 3θ) / (1 - θ) - λ / (θ d_B))`
(equation (5.3) at distance `t`) and
`log |E| < ((1 - 3θ) / (1 - θ) - λ / (θ d_B) - Δ² t / (θ² d_B² |E|)) T`, then `T` rounds of the
bit-flip decoder on the lifted syndrome recover every error of weight at most `t`. -/
theorem isSyndromeDecoder_bitFlipSyndromeDecoder {Δ dB T t : ℕ} {lam θ : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)}
    (hB : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) (hθ0 : 0 < θ) (hθ : θ < 1 / 3)
    {r : Type*} [Fintype r] [DecidableEq r] {H : Matrix r G.edgeSet F2}
    (hH : ofCheck H = tannerCode G B)
    {R : Matrix G.edgeSet r F2} (hR : H * R = 1)
    (ht : (t : ℝ) / #G.edgeFinset <
      θ ^ 2 * dB ^ 2 / Δ ^ 2 * ((1 - 3 * θ) / (1 - θ) - lam / (θ * dB)))
    (hT : Real.log #G.edgeFinset < ((1 - 3 * θ) / (1 - θ) - lam / (θ * dB) -
      Δ ^ 2 * t / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) * T) :
    IsSyndromeDecoder H {x | hammingNorm x ≤ t} (bitFlipSyndromeDecoder B θ dB T R) := by
  intro e he
  obtain ⟨y, hy⟩ : ∃ y, y = R *ᵥ (H *ᵥ e) := ⟨_, rfl⟩
  have hHy : H *ᵥ y = H *ᵥ e := by rw [hy, mulVec_mulVec, hR, one_mulVec]
  have hc : y + e ∈ tannerCode G B := by
    rw [← hH, mem_ofCheck, mulVec_add, hHy, F2.vec_add_self]
  have hdt : (hammingDist y (y + e) : ℝ) ≤ t := by
    rw [hammingDist_eq_hammingNorm_sub, sub_add_cancel_left, hammingNorm_neg]
    exact_mod_cast he
  have hE : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
  have h := bitFlipStep_iterate_eq hG hexp hlam hB hθ0 hθ hc y
    (lt_of_le_of_lt (div_le_div_of_nonneg_right hdt hE) ht) rfl (t := T)
    (lt_of_lt_of_le hT (mul_le_mul_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)))
  rw [bitFlipSyndromeDecoder, ← hy, h, ← add_assoc, F2.vec_add_self, zero_add]

end BitFlip

end LinearCode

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

/-- **Trivedi, NAT7038 (2026), HGP notes, closing paragraph of §3.2: the decoder of the quantum
expander code, from the bit-flip decoder.** Let `G` be a `Δ`-regular `λ`-spectral expander, let
every local code be a binary `[Δ, k_B, ≥ d_B]` code and let `0 < θ < 1 / 3`. There is a
parity-check matrix `H` of the Tanner code with independent rows such that, for all `t` and `T`
satisfying the bounds of Theorem 5.1 of the recap notes
(`LinearCode.isSyndromeDecoder_bitFlipSyndromeDecoder`), the quantum expander code
`CSSCode.hgp H H` has a correction that undoes every Pauli error whose `X` and `Z` parts have
weight at most `t`, up to a global phase. The correction is the one of Lemma 3.1 built from `T`
rounds of the bit-flip decoder.

**Local fix (§3.1):** the quantum expander code is the product of the Tanner code with itself,
see the module docstring. -/
theorem exists_hgp_tannerCode_bitFlipCorrection {Δ kB dB : ℕ} {lam θ : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)} (hBdim : ∀ v, finrank F2 (B v) = kB)
    (hBdist : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) (hθ0 : 0 < θ) (hθ : θ < 1 / 3) :
    ∃ (r : ℕ) (H : Matrix (Fin r) G.edgeSet F2),
      LinearCode.ofCheck H = LinearCode.tannerCode G B ∧ LinearIndependent F2 H.row ∧
      ∀ t T : ℕ, (t : ℝ) / #G.edgeFinset <
          θ ^ 2 * dB ^ 2 / Δ ^ 2 * ((1 - 3 * θ) / (1 - θ) - lam / (θ * dB)) →
        Real.log #G.edgeFinset < ((1 - 3 * θ) / (1 - θ) - lam / (θ * dB) -
          Δ ^ 2 * t / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) * T →
        ∃ corr : ((Fin r × G.edgeSet) ⊕ (G.edgeSet × Fin r) → F2) →
            Pauli ((G.edgeSet × G.edgeSet) ⊕ (Fin r × Fin r)),
          ∀ E : Pauli ((G.edgeSet × G.edgeSet) ⊕ (Fin r × Fin r)),
            hammingNorm E.x ≤ t → hammingNorm E.z ≤ t →
            ∀ ψ ∈ (CSSCode.hgp H H).toStabCode.codeSpace, ∃ k : ZMod 4,
              Pauli.toMatrix
                (corr (Pauli.syndrome (checkGenerators (hgpHX H H) (hgpHZ H H)) E)) *ᵥ
                (Pauli.toMatrix E *ᵥ ψ) = Complex.I ^ k.val • ψ := by
  obtain ⟨r, H, hH, hli, -⟩ := LinearCode.exists_check_tannerCode hG hexp hlam hBdim hBdist
  obtain ⟨R, hR, -⟩ := exists_rightInverse_data hli
  exact ⟨r, H, hH, hli, fun t T ht hT ↦ exists_hgpCorrection hli
    (LinearCode.isSyndromeDecoder_bitFlipSyndromeDecoder hG hexp hlam hBdist hθ0 hθ hH hR ht hT)⟩

end CSSCode
