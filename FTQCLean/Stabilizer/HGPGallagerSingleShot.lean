/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPGallagerSSF
import FTQCLean.Stabilizer.HGPSingleShot

/-!
# Single-shot decoding of hypergraph products of Gallager codes

A parity-check matrix whose bits all have degree `c ≥ 121` and whose sets `S` of fewer than `W`
bits have more than `(c - 2)|S|` checks has `39/40`-unique-neighbour expansion below `W`
(`uniqA40_of_expansion`). The unique neighbours of `S` number more than `(c - 4)|S|`, so some
bit of `S` has at least `c - 3` of them, and `40 (c - 3) > 39 c` once `c > 120`.

Random Gallager codes of linear size expand on both sides (`Gallager.exists_expanding_linear`).
With the single-shot theorems `HGPSSF.round` and `HGPSSF.round_preserves` this gives
`exists_hgp_single_shot_linear`. For `121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, there is a
Gallager code `H` with the following properties:

* the hypergraph product has `(n - m)²` logical qubits, where `m = c b`;
* both distances of the hypergraph product exceed `A`;
* one round of the noisy-syndrome small-set-flip decoder leaves a residual within `100 |D|` of
  a stabilizer whenever `|e| + 10 |HX e + D| ≤ A`;
* repeated rounds keep the residual below `100 B` when every syndrome error weighs at most `B`,
  the new qubit errors weigh at most `B'`, and `(100 B + B') + 10 (r (100 B + B') + B) ≤ A`.

This is the adversarial single-shot statement of Fawzi–Grospellier–Leverrier: the residual is
bounded linearly by the syndrome error and does not accumulate over rounds.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 17 and Lemma 18 (with unique-neighbour
expansion of random Gallager codes in place of their expansion hypothesis).
-/

open Finset Matrix SingleShot

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

omit [Fintype ι] in
/-- **Strong unique-neighbour expansion from expansion.** If every bit has degree `c ≥ 121` and
every nonempty set `S` of fewer than `W` bits has more than `(c - 2)|S|` checks, some bit of
every such `S` has more than `39/40` of its checks as unique neighbours. -/
theorem uniqA40_of_expansion {c W : ℕ} (hdeg : ∀ a, #(FlipDecoder.nbr H a) = c) (hc : 121 ≤ c)
    (hexp : ∀ S : Finset ι, S.Nonempty → #S < W → (c - 2) * #S < #(FlipDecoder.nbhd H S)) :
    UniqA40 H W := by
  intro S hS hW
  by_contra h
  push Not at h
  have hle : ∀ a ∈ S, #(uA H S a) ≤ c - 4 := by
    intro a ha
    have := h a ha
    rw [hdeg a] at this
    omega
  have hU : #(FlipDecoder.uniq H S) ≤ #S * (c - 4) :=
    (card_le_card (uniq_subset_biUnion S)).trans (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ _ hle))
  have h2 := FlipDecoder.two_mul_card_nbhd_le (H := H) S
  have hsum : ∑ q ∈ S, #(FlipDecoder.nbr H q) = #S * c := by
    rw [sum_congr rfl fun q _ => hdeg q, sum_const, smul_eq_mul]
  have h3 := hexp S hS hW
  rw [hsum] at h2
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 121 := ⟨c - 121, by omega⟩
  have e1 : d + 121 - 4 = d + 117 := by omega
  have e2 : d + 121 - 2 = d + 119 := by omega
  rw [e1] at hU
  rw [e2] at h3
  nlinarith

omit [Fintype κ] in
/-- Strong unique-neighbour expansion of the checks is that of the bits of the transpose. -/
theorem uniqB40_of_uniqA40_transpose {W : ℕ} (h : UniqA40 Hᵀ W) : UniqB40 H W := h

/-- **Linear-size Gallager codes with strong unique-neighbour expansion.** For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree `r`) has
`39/40`-unique-neighbour expansion of its bits and checks below `A + 1`, and its hypergraph
product has at least `(n - c b)²` logical qubits and both distances greater than `A`. -/
theorem exists_gallager_uniq40 {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      UniqA40 H (A + 1) ∧ UniqB40 H (A + 1) := by
  obtain ⟨σ, hL, hR⟩ := Gallager.exists_expanding_linear (b := b) (by omega) hc hA
  set H := Gallager.checkMatrix σ
  have hcn : ∀ q, #(FlipDecoder.nbr H q) = c := Gallager.hammingNorm_col σ
  have hrn : ∀ i, #(rn H i) = r := Gallager.hammingNorm_row σ
  have hUA : UniqA H (A + 1) :=
    uniqA_of_expansion hcn (by omega) fun S hS hW => hL S hS (by omega)
  have hUB : UniqB H (A + 1) :=
    uniqB_of_uniqA_transpose (uniqA_of_expansion (H := Hᵀ) (c := r) hrn (by omega)
      fun T hT hW => hR T hT (by omega))
  have hUA40 : UniqA40 H (A + 1) :=
    uniqA40_of_expansion hcn hc121 fun S hS hW => hL S hS (by omega)
  have hUB40 : UniqB40 H (A + 1) :=
    uniqB40_of_uniqA40_transpose (uniqA40_of_expansion (H := Hᵀ) (c := r) hrn (by omega)
      fun T hT hW => hR T hT (by omega))
  have hd1 := HGPGallager.le_minDist_of fun x hx hHx => lt_hammingNorm_of_uniqA hUA hx hHx
  have hd2 := HGPGallager.le_minDist_of fun x hx hHx =>
    lt_hammingNorm_of_uniqA (H := Hᵀ) hUB hx hHx
  have hdist : (CSSCode.hgp H H).ZDistGE (A + 1) := by
    rw [← CSSCode.le_zDistance_iff]
    exact le_trans (le_min hd1 hd2) (CSSCode.min_minDist_le_zDistance_hgp H H)
  have hdistX : (CSSCode.hgp H H).XDistGE (A + 1) := by
    rw [← CSSCode.le_xDistance_iff]
    exact le_trans (le_min hd1 hd2) (CSSCode.min_minDist_le_xDistance_hgp H H)
  have hk : b * r - c * b ≤ Module.finrank F2 (LinearCode.ofCheck H) := by
    have h := Gallager.finrank_ker_add σ
    change _ ≤ Module.finrank F2 (LinearMap.ker (Gallager.checkMatrix σ).mulVecLin)
    omega
  have hrate : (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical := by
    rw [CSSCode.numLogical_hgp, sq]
    exact (Nat.mul_le_mul hk hk).trans (Nat.le_add_right _ _)
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩

/-- **Single-shot decoding of hypergraph products of Gallager codes** (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 17, adversarial form). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree `r`) has the
following properties. Its hypergraph product has at least `(n - c b)²` logical qubits and both
distances greater than `A`. For an `X`-error `e` and a syndrome error `D` with
`|e| + 10 |HX e + D| ≤ A`, the noisy-syndrome decoder run on `HX e + D` stops, and every stopped
run leaves a residual within `100 |D|` of a `Z`-stabilizer. In repeated rounds with syndrome
errors of weight at most `B` and new qubit errors of weight at most `B'`, where
`(100 B + B') + 10 (r (100 B + B') + B) ≤ A`, a residual of weight at most `100 B` stays of
weight at most `100 B`, up to a `Z`-stabilizer. -/
theorem exists_hgp_single_shot_linear {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      (∀ (e : Qb (Fin c × Fin b) (Fin b × Fin r) → F2) (D : (Fin c × Fin b) × (Fin b × Fin r) → F2),
        hammingNorm e + 5 * (2 * hammingNorm (hgpHX H H *ᵥ e + D)) ≤ A →
        (∃ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5) (hgpHX H H *ᵥ e + D, 0) s ∧
            Terminal (hgpHX H H) (gen H) 5 s) ∧
          ∀ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5) (hgpHX H H *ᵥ e + D, 0) s →
            Terminal (hgpHX H H) (gen H) 5 s →
            ∃ y ∈ stab H, hammingNorm (e + s.2 + y) ≤ 100 * hammingNorm D) ∧
      ∀ B B' : ℕ, (100 * B + B') + 5 * (2 * (r * (100 * B + B') + B)) ≤ A →
        ∀ (e₀ n : Qb (Fin c × Fin b) (Fin b × Fin r) → F2)
          (D : (Fin c × Fin b) × (Fin b × Fin r) → F2),
          hammingNorm e₀ ≤ 100 * B → hammingNorm n ≤ B' → hammingNorm D ≤ B →
          ∀ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5)
            (hgpHX H H *ᵥ (e₀ + n) + D, 0) s → Terminal (hgpHX H H) (gen H) 5 s →
            ∃ y ∈ stab H, hammingNorm (e₀ + n + s.2 + y) ≤ 100 * B := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  refine ⟨H, hcn, hrn, hrate, hdistX, hdist, fun e D he => ?_,
    fun B B' hBA e₀ n D he₀ hn hD => ?_⟩
  · exact round hUA40 hUB40 hdist (by omega)
  · exact (round_preserves (Δ := r) hUA40 hUB40 (fun q => (hcn q).trans_le hc)
      (fun i => (hrn i).le) hdist (by omega) he₀ hn hD).2

end HGPSSF
