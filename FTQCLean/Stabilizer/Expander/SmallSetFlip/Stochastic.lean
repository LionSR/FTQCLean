/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.SmallSetFlip.Clusters
import FTQCLean.Stabilizer.Expander.SmallSetFlip.HGPDual
import FTQCLean.FT.Counting.Peierls.FractionalPeierls

/-!
# A threshold of the small-set-flip decoder against local stochastic noise

Fawzi, Grospellier and Leverrier proved that quantum expander codes decoded by the small-set-flip
decoder have a threshold against local stochastic noise (FGL, arXiv:1808.03821, Theorem 2, for a
perfect syndrome; Breuckmann–Eberhardt, arXiv:2103.06309v2, §5, L724). This file proves the
statement for the generic decoder and for the `Z`-errors of `CSSCode.hgp H₁ H₂`.

**The argument.** By `SmallSetFlip.add_decoder_mem_of_sparse`, the decoder corrects every error
supported in a fault set `Φ` that contains no connected set `C` of at least `d` qubits with
`|C| ≤ k |C ∩ Φ|`, where `k = 1 + M Δ`, `M` bounds the weight of a flip, `Δ` the column weight of
the check matrix, and `d` is one more than the adversarial radius. By the Peierls bound at
fraction `1/k` (`SimpleGraph.prob_exists_fracFaulty_connected_le`, which rests on the count
`(e D)^{m-1}` of connected sets of size `m` through a vertex in a graph of degree at most `D`,
`SimpleGraph.card_connectedFinset_mem_le`), such a connected set occurs with probability at most
`n / (e D) · (2 e D q)^d / (1 - 2 e D q)` whenever `p ≤ q^k` and `2 e D q < 1`. The threshold
is therefore `p₀ = (2 e D)^{-k}`, and below it the failure probability decays exponentially in
the adversarial radius.

**Noise model.** The fault set `Φ` is drawn from a local stochastic distribution with rate `p`
(`IsLocalStochastic`), and the error is any vector `err Φ` supported in `Φ`: the faults at the
faulty qubits may be chosen adversarially. The syndrome is read without error.

**Scope restriction (perfect syndrome, adversarial-radius constant):** the syndrome is measured
perfectly; FGL's Theorem 2 with syndrome errors (their single-shot statement) is formalized only
in its deterministic core, in `Stabilizer/Expander/SmallSetFlip/NoisyClusters.lean`.
The constants are those of the cluster argument here (density `1 / (1 + M Δ)`, threshold
`(2 e D)^{-(1 + M Δ)}`), not FGL's; recorded in `docs/paper-gaps/be21_errata.tex`,
section BE-17.

Source: O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance
with quantum expander codes*, arXiv:1808.03821, §4, Theorem 2; N. P. Breuckmann and
J. N. Eberhardt, *Quantum low-density parity-check codes*, arXiv:2103.06309v2, §4.1 (L504) and
§5 (L724); D. Gottesman, arXiv:1310.2984v3, Lemma 2 and Theorem 3 (the counting and the Peierls
bound).

## Main definitions

* `SmallSetFlip.checkGraph H K`: qubits adjacent when they share a row of `H` or of `K`.

## Main statements

* `SmallSetFlip.card_neighborFinset_checkGraph_le`: its degree is at most `a b + a' b'`.
* `SmallSetFlip.sum_decoder_fail_le`: the generic threshold theorem.
* `CSSCode.sum_ssfDecoder_hgp_fail_le`: the threshold theorem for the `Z`-errors of quantum
  expander codes.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]

/-- **The adjacency graph of a code** (FGL, arXiv:1808.03821, §4: the graph `𝒢` on the qubits
in which two qubits are adjacent when they share a check or a generator). Two distinct qubits are
adjacent when they lie in the support of one row of `H` or of one row of `K`. -/
def checkGraph (H : Matrix ρ ι F2) (K : Matrix κ ι F2) : SimpleGraph ι where
  Adj q q' := q ≠ q' ∧ ((∃ i, H i q ≠ 0 ∧ H i q' ≠ 0) ∨ ∃ g, K g q ≠ 0 ∧ K g q' ≠ 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.imp (fun ⟨i, a, b⟩ ↦ ⟨i, b, a⟩) (fun ⟨i, a, b⟩ ↦ ⟨i, b, a⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The neighbours of a qubit through the rows of `H` number at most `a b` when the columns of
`H` have weight at most `a` and its rows weight at most `b`. -/
theorem card_biUnion_rows_le [DecidableEq ι] (H : Matrix ρ ι F2) {a b : ℕ}
    (ha : H.ColWeightLe a) (hb : H.RowWeightLe b) (q : ι) :
    ((univ.filter fun i ↦ H i q ≠ 0).biUnion fun i ↦ univ.filter fun q' ↦ H i q' ≠ 0).card ≤
      a * b := by
  refine card_biUnion_le.trans ?_
  calc ∑ i ∈ univ.filter (fun i ↦ H i q ≠ 0), (univ.filter fun q' ↦ H i q' ≠ 0).card
      ≤ ∑ _i ∈ univ.filter (fun i ↦ H i q ≠ 0), b := sum_le_sum fun i _ ↦ hb i
    _ = (univ.filter fun i ↦ H i q ≠ 0).card * b := by rw [sum_const, smul_eq_mul]
    _ ≤ a * b := Nat.mul_le_mul_right b (ha q)

/-- **The degree of the adjacency graph** (FGL, arXiv:1808.03821, §4: `𝒢` has bounded degree
for LDPC codes): if the columns of `H` and `K` have weight at most `a`, `a'` and their rows weight
at most `b`, `b'`, every qubit has at most `a b + a' b'` neighbours. -/
theorem card_neighborFinset_checkGraph_le (H : Matrix ρ ι F2)
    (K : Matrix κ ι F2) [DecidableRel (checkGraph H K).Adj] {a b a' b' : ℕ}
    (ha : H.ColWeightLe a) (hb : H.RowWeightLe b) (ha' : K.ColWeightLe a')
    (hb' : K.RowWeightLe b') (q : ι) :
    ((checkGraph H K).neighborFinset q).card ≤ a * b + a' * b' := by
  classical
  have hsub : (checkGraph H K).neighborFinset q ⊆
      ((univ.filter fun i ↦ H i q ≠ 0).biUnion fun i ↦ univ.filter fun q' ↦ H i q' ≠ 0) ∪
        ((univ.filter fun g ↦ K g q ≠ 0).biUnion fun g ↦ univ.filter fun q' ↦ K g q' ≠ 0) := by
    intro q' hq'
    rw [SimpleGraph.mem_neighborFinset] at hq'
    rcases hq'.2 with ⟨i, h1, h2⟩ | ⟨g, h1, h2⟩
    · exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, h1⟩,
        mem_filter.2 ⟨mem_univ _, h2⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨g, mem_filter.2 ⟨mem_univ _, h1⟩,
        mem_filter.2 ⟨mem_univ _, h2⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_biUnion_rows_le H ha hb q) (card_biUnion_rows_le K ha' hb' q)))

open Classical in
/-- **Threshold of the small-set-flip decoder against local stochastic noise** (FGL,
arXiv:1808.03821, Theorem 2 with a perfect syndrome, in generic form; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §5, L724). Under the hypotheses of `add_decoder_mem_of_sparse` (robustness
and distance up to weight `W`, flips of weight at most `M` inside cliques of `G`, columns of `H`
of weight at most `Δ`), with `1 ≤ d ≤ W + 1`, `G` of degree at most `D ≥ 1`, a local stochastic
distribution `w` of fault sets with rate `p`, and `q ≥ 0` with `p ≤ q ^ (1 + M Δ)` and
`2 e D q < 1`: for every choice `err Φ` of an error supported in each fault set `Φ`, the
probability that the decoder fails to return `err Φ` up to an element of `S` is at most
`n / (e D) · (2 e D q) ^ d / (1 - 2 e D q)`. -/
theorem sum_decoder_fail_le [DecidableEq ι] (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {w : Finset ι → ℝ} {p q : ℝ} (hw : IsLocalStochastic w fun _ ↦ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ (1 + M * Δ)) (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (err : Finset ι → ι → F2) (herr : ∀ Φ q, err Φ q ≠ 0 → q ∈ Φ) :
    ∑ Φ with ¬ (H *ᵥ (err Φ + decoder H 𝓕 (H *ᵥ err Φ)) = 0 ∧
        err Φ + decoder H 𝓕 (H *ᵥ err Φ) ∈ S), w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q) := by
  refine le_trans ?_ (G.prob_exists_kFracFaulty_connected_le (k := 1 + M * Δ) (by omega) hD hD1
    hd1 hw hq0 hpq hr)
  refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ ↦ ?_) fun Φ _ _ ↦ hw.nonneg Φ
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hne
  exact (mem_filter.1 hΦ).2 (add_decoder_mem_of_sparse H 𝓕 S G hcheck hflip hM hcol hrob hdist
    hdW Φ hne (err Φ) (herr Φ))

end SmallSetFlip

namespace CSSCode

open SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **Threshold of the small-set-flip decoder for quantum expander codes** (Fawzi–Grospellier–
Leverrier, arXiv:1808.03821, Theorem 2 with a perfect syndrome, for the `Z`-errors of the
hypergraph product; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504 and §5, L724). Under
the expansion hypotheses `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, rows of `H₁` of weight at most
`w₁ ≥ 1` and columns of `H₂` of weight at most `w₂`, let

* `D = max(Δ₁, Δ₂) (w₁ + w₂) + max(w₂, w₁) (Δ₂ + Δ₁)` (a degree bound of the adjacency graph),
* `k = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`.

For a local stochastic distribution `w` of fault sets of qubits with rate `p` such that
`2 e D p^{1/k} < 1` (that is, `p < (2 e D)^{-k}`), and any errors `err Φ` supported in the fault
sets, the small-set-flip decoder fails (leaves a residual that is not a `Z`-stabilizer) with
probability at most `n / (e D) · (2 e D p^{1/k})^{min(m₁, m₂) + 1} / (1 - 2 e D p^{1/k})`:
exponentially small in the adversarial radius `min(m₁, m₂)`. -/
theorem sum_ssfDecoder_hgp_fail_le {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁)
    {w : Finset ((n₁ × n₂) ⊕ (r₁ × r₂)) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ ↦ p)
    (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * ((max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁) : ℕ) : ℝ) *
      p ^ (((1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂ : ℕ) : ℝ)⁻¹) < 1)
    (err : Finset ((n₁ × n₂) ⊕ (r₁ × r₂)) → (n₁ × n₂) ⊕ (r₁ × r₂) → F2)
    (herr : ∀ Φ q, err Φ q ≠ 0 → q ∈ Φ) :
    ∑ Φ with ¬ (hgpHX H₁ H₂ *ᵥ (err Φ + decoder (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
        (hgpHX H₁ H₂ *ᵥ err Φ)) = 0 ∧
        err Φ + decoder (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ err Φ) ∈
          (CSSCode.hgp H₁ H₂).C_Z), w Φ ≤
      (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
        (Real.exp 1 * ((max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁) : ℕ) : ℝ) *
          p ^ (((1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂ : ℕ) : ℝ)⁻¹)) ^ (min m₁ m₂ + 1) /
        (1 - 2 * Real.exp 1 * ((max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁) : ℕ) : ℝ) *
          p ^ (((1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂ : ℕ) : ℝ)⁻¹)) := by
  have hZ := zDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max w₂ w₁) := colWeightLe_hgpHZ hw₁ hw₂
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (Δ₂ + Δ₁) :=
    rowWeightLe_hgpHZ (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hD1 : 1 ≤ max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁) := by
    have h1 : 1 ≤ max Δ₁ Δ₂ := le_max_of_le_left hL.pos₁
    have h2 : 1 ≤ w₁ + w₂ := by omega
    have := Nat.mul_le_mul h1 h2
    omega
  have hk : (1 : ℕ) ≤ 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂ := by omega
  have h := sum_decoder_fail_le (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
    (LinearCode.ofGenerator (hgpHZ H₁ H₂)) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
    (c := 3) (W := min m₁ m₂) (M := Δ₁ + Δ₂) (Δ := max Δ₁ Δ₂) (d := min m₁ m₂ + 1)
    (fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩)
    (fun F hF q q' hne h1 h2 ↦ by
      simp only [hgpFlips, mem_filter, mem_univ, true_and] at hF
      obtain ⟨g, hg⟩ := hF
      exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩)
    (fun F hF ↦ hammingNorm_le_of_mem_hgpFlips hL.col_weight₁ hL.row_weight₂ hF)
    hcX (exists_flip_hgp hL) (fun ε hε h0 ↦ hZ ε h0 (by omega)) le_rfl (by omega)
    (card_neighborFinset_checkGraph_le _ _ hcX hrX hcZ hrZ) hD1 hw
    (Real.rpow_nonneg hp0 _) (Real.rpow_inv_natCast_pow hp0 (by omega)).ge hr err herr
  exact h

end CSSCode
