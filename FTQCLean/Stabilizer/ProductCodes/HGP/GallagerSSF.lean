/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.SmallSetFlip
import FTQCLean.Stabilizer.ProductCodes.HGP.Gallager
import FTQCLean.Classical.LDPC.GallagerLinear

/-!
# Small-set-flip decoding of hypergraph products of Gallager codes

A parity-check matrix whose bits all have degree `c ≥ 14` and whose sets `S` of fewer than `W`
bits have more than `(c - 2)|S|` checks has unique-neighbour expansion `HGPSSF.UniqA` below `W`
(`uniqA_of_expansion`): the unique neighbours number more than `(c - 4)|S|`, so some bit of `S`
has at least `c - 3` of them, and `4 (c - 3) ≥ 3 c + 2`. Unique-neighbour expansion also bounds
the distance (`lt_hammingNorm_of_uniqA`).

Random Gallager codes expand on both sides (`Gallager.exists_expanding_both`). Together with the
decoding theorem `HGPSSF.decodes` this gives `exists_hgp_ssf`: **for `14 ≤ c ≤ r` and
`4 (2 c A² r)^c ≤ n`, `4 (r A)^r ≤ n`, `n = b r`, there is a Gallager code `H` whose hypergraph
product has `Z`-distance greater than `A`, and on which small-set-flip corrects every `X`-error
`e` with `(1 + r)|e| ≤ A`.**

This is a special case of Leverrier–Tillich–Zémor, Theorem 2. The bit degree is at least `14`,
only `X`-errors are corrected, and the running time of the decoder is not bounded.

Sources: A. Leverrier, J.-P. Tillich, G. Zémor, *Quantum expander codes*, arXiv:1504.00822,
Theorem 2; M. Sipser and D. A. Spielman, *Expander codes* (1996).
-/

open Finset Matrix

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

omit [Fintype ι] in
/-- The unique neighbours of `S` are the unique neighbours of its bits. -/
theorem uniq_subset_biUnion (S : Finset ι) :
    FlipDecoder.uniq H S ⊆ S.biUnion (uA H S) := by
  intro i hi
  simp only [FlipDecoder.uniq, mem_filter] at hi
  obtain ⟨a, ha⟩ := card_eq_one.1 hi.2
  have haS : a ∈ S.filter (H i · ≠ 0) := by rw [ha]; exact mem_singleton_self a
  rw [mem_filter] at haS
  refine mem_biUnion.2 ⟨a, haS.1, mem_sdiff.2 ⟨by simpa [FlipDecoder.nbr] using haS.2, fun h => ?_⟩⟩
  obtain ⟨a', ha', hia'⟩ := mem_biUnion.1 h
  rw [mem_erase] at ha'
  have : a' ∈ S.filter (H i · ≠ 0) := mem_filter.2 ⟨ha'.2, by simpa [FlipDecoder.nbr] using hia'⟩
  rw [ha, mem_singleton] at this
  exact ha'.1 this

omit [Fintype ι] in
/-- If every bit has degree `c ≥ 4` and every nonempty set `S` of fewer than `W` bits has more than
`(c - 2)|S|` checks, some bit of every such `S` has at least `c - 3` unique neighbours: the unique
neighbours of `S` number more than `(c - 4)|S|`. -/
theorem exists_lt_card_uA {c W : ℕ} (hdeg : ∀ a, #(FlipDecoder.nbr H a) = c) (hc : 4 ≤ c)
    (hexp : ∀ S : Finset ι, S.Nonempty → #S < W → (c - 2) * #S < #(FlipDecoder.nbhd H S))
    {S : Finset ι} (hS : S.Nonempty) (hW : #S < W) : ∃ a ∈ S, c - 4 < #(uA H S a) := by
  by_contra! h
  have hU : #(FlipDecoder.uniq H S) ≤ #S * (c - 4) :=
    (card_le_card (uniq_subset_biUnion S)).trans (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ _ h))
  have h2 := FlipDecoder.two_mul_card_nbhd_le (H := H) S
  have hsum : ∑ q ∈ S, #(FlipDecoder.nbr H q) = #S * c := by
    rw [sum_congr rfl fun q _ => hdeg q, sum_const, smul_eq_mul]
  have h3 := hexp S hS hW
  rw [hsum] at h2
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 4 := ⟨c - 4, by omega⟩
  rw [Nat.add_sub_cancel] at hU
  rw [show d + 4 - 2 = d + 2 by omega] at h3
  nlinarith

omit [Fintype ι] in
/-- **Unique-neighbour expansion from expansion.** If every bit has degree `c ≥ 14` and every
nonempty set `S` of fewer than `W` bits has more than `(c - 2)|S|` checks, some bit of every such
`S` has more than three quarters of its checks as unique neighbours. -/
theorem uniqA_of_expansion {c W : ℕ} (hdeg : ∀ a, #(FlipDecoder.nbr H a) = c) (hc : 14 ≤ c)
    (hexp : ∀ S : Finset ι, S.Nonempty → #S < W → (c - 2) * #S < #(FlipDecoder.nbhd H S)) :
    UniqA H W := by
  intro S hS hW
  obtain ⟨a, ha, h⟩ := exists_lt_card_uA hdeg (by omega) hexp hS hW
  exact ⟨a, ha, by rw [hdeg a]; omega⟩

omit [Fintype κ] in
/-- Unique-neighbour expansion of the checks is unique-neighbour expansion of the bits of the
transpose. -/
theorem uniqB_of_uniqA_transpose {W : ℕ} (h : UniqA Hᵀ W) : UniqB H W := h

/-- **Unique-neighbour expansion bounds the distance**: a nonzero word of `ker H` has weight at
least `W`. -/
theorem lt_hammingNorm_of_uniqA {W : ℕ} (hA : UniqA H W) {x : ι → F2} (hx : x ≠ 0)
    (hHx : H *ᵥ x = 0) : W ≤ hammingNorm x := by
  by_contra hW
  push Not at hW
  set S := univ.filter (x · ≠ 0)
  obtain ⟨a, haS, hc⟩ := hA S (card_pos.1 (hammingNorm_pos_iff.2 hx)) hW
  obtain ⟨i, hi⟩ : (uA H S a).Nonempty := by rw [← card_pos]; omega
  have hxa : x a ≠ 0 := by simpa [S] using haS
  simp only [uA, mem_sdiff, mem_biUnion, not_exists, not_and] at hi
  have hsum : (H *ᵥ x) i = x a := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single a]
    · rw [F2.eq_one_of_ne_zero (show H i a ≠ 0 by simpa [FlipDecoder.nbr] using hi.1), one_mul]
    · intro j _ hne
      by_cases hxj : x j = 0
      · rw [hxj, mul_zero]
      · have : H i j = 0 := by
          by_contra h
          exact hi.2 j (mem_erase.2 ⟨hne, by
              simpa [S] using hxj⟩) (by simpa [FlipDecoder.nbr] using h)
        rw [this, zero_mul]
    · simp
  exact hxa (by rw [← hsum, hHx, Pi.zero_apply])

/-- Unique-neighbour expansion of the bits and the checks below `A + 1` makes both
distances of the hypergraph product `hgp H H` greater than `A`. -/
theorem distGE_hgp_of_uniq {A : ℕ} (hA : UniqA H (A + 1)) (hB : UniqB H (A + 1)) :
    (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) := by
  have hd1 := HGPGallager.le_minDist_of fun x hx hHx => lt_hammingNorm_of_uniqA hA hx hHx
  have hd2 := HGPGallager.le_minDist_of fun x hx hHx =>
    lt_hammingNorm_of_uniqA (H := Hᵀ) hB hx hHx
  rw [← CSSCode.le_xDistance_iff, ← CSSCode.le_zDistance_iff]
  exact ⟨(le_min hd1 hd2).trans (CSSCode.min_minDist_le_xDistance_hgp H H),
    (le_min hd1 hd2).trans (CSSCode.min_minDist_le_zDistance_hgp H H)⟩

/-- The hypergraph product of a Gallager code with `n = b r` bits and `m = c b` checks has at
least `(n - m)²` logical qubits. -/
theorem sq_le_numLogical_hgp_gallager {b r c : ℕ} (σ : Fin c → Equiv.Perm (Fin b × Fin r)) :
    (b * r - c * b) ^ 2 ≤
      (CSSCode.hgp (Gallager.checkMatrix σ) (Gallager.checkMatrix σ)).toStabCode.numLogical := by
  have hk : b * r - c * b ≤ Module.finrank F2 (LinearCode.ofCheck (Gallager.checkMatrix σ)) := by
    have h := Gallager.finrank_ker_add σ
    change _ ≤ Module.finrank F2 (LinearMap.ker (Gallager.checkMatrix σ).mulVecLin)
    omega
  rw [CSSCode.numLogical_hgp, sq]
  exact (Nat.mul_le_mul hk hk).trans (Nat.le_add_right _ _)

/-- **Small-set-flip decoding of hypergraph products of Gallager codes.** For `14 ≤ c ≤ r` and
`n = b r` large enough (`4 (2 c A² r)^c ≤ n` and `4 (r A)^r ≤ n`), some Gallager code `H` (bit
degree `c`, check degree `r`) has the following property. The `Z`-distance of `hgp H H` is
greater than `A`, and small-set-flip corrects every `X`-error `e` with `(1 + r)|e| ≤ A` up to a
`Z`-stabilizer: the decoder started from the syndrome of `e` stops, and every stopped run
corrects `e`. -/
theorem exists_hgp_ssf {b r c A : ℕ} (hc14 : 14 ≤ c) (hc : c ≤ r)
    (hA : 4 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) (hB : 4 * (r * A) ^ r ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ e : Qb (Fin c × Fin b) (Fin b × Fin r) → F2, (1 + r) * hammingNorm e ≤ A →
        (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
            (hgpHX H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHX H H) (gen H) s) ∧
          ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
            (hgpHX H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHX H H) (gen H) s →
            e + s.2 ∈ LinearCode.ofGenerator (hgpHZ H H) := by
  obtain ⟨σ, hL, hR⟩ := Gallager.exists_expanding_both (b := b) (A := A) (B := A)
    (fun s => (c - 2) * s) (fun t => (r - 2) * t) hc
    (fun s => by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right s (show 2 ≤ c by omega); omega)
    (fun t => by rw [Nat.sub_mul, mul_comm t r]
                 have := Nat.mul_le_mul_right t (show 2 ≤ r by omega); omega)
    hA hB
  set H := Gallager.checkMatrix σ
  have hcn : ∀ q, #(FlipDecoder.nbr H q) = c := Gallager.hammingNorm_col σ
  have hrn : ∀ i, #(rn H i) = r := Gallager.hammingNorm_row σ
  have hUA : UniqA H (A + 1) :=
    uniqA_of_expansion hcn hc14 fun S hS hW => hL S hS (by omega)
  have hUB : UniqB H (A + 1) :=
    uniqB_of_uniqA_transpose (uniqA_of_expansion (H := Hᵀ) (c := r) hrn (by omega)
      fun T hT hW => hR T hT (by omega))
  have hdist := (distGE_hgp_of_uniq hUA hUB).2
  refine ⟨H, hcn, hrn, hdist, fun e he => ?_⟩
  exact decodes hUA hUB (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) hdist
    (by omega)

/-- **Quantum expander codes: small-set-flip corrects errors of weight linear in `n`**
(a special case of Leverrier–Tillich–Zémor, Theorem 2: random Gallager codes of bit degree at
least `14`, `X`-errors only, and no bound on the running time). For
`14 ≤ c ≤ r` and `4 · 36^r r² A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree
`r`, `n` bits) has the following property. The hypergraph product `hgp H H`, on `n² + (c b)²`
qubits, has `Z`-distance greater than `A`, and small-set-flip corrects every `X`-error `e` with
`(1 + r)|e| ≤ A` up to a `Z`-stabilizer. Both `A` and the correctable weight are linear in `n`,
i.e. of order the square root of the number of qubits. -/
theorem exists_hgp_ssf_linear {b r c A : ℕ} (hc14 : 14 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ e : Qb (Fin c × Fin b) (Fin b × Fin r) → F2, (1 + r) * hammingNorm e ≤ A →
        (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
            (hgpHX H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHX H H) (gen H) s) ∧
          ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
            (hgpHX H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHX H H) (gen H) s →
            e + s.2 ∈ LinearCode.ofGenerator (hgpHZ H H) := by
  obtain ⟨σ, hL, hR⟩ := Gallager.exists_expanding_linear (b := b) (by omega) hc hA
  set H := Gallager.checkMatrix σ
  have hcn : ∀ q, #(FlipDecoder.nbr H q) = c := Gallager.hammingNorm_col σ
  have hrn : ∀ i, #(rn H i) = r := Gallager.hammingNorm_row σ
  have hUA : UniqA H (A + 1) :=
    uniqA_of_expansion hcn hc14 fun S hS hW => hL S hS (by omega)
  have hUB : UniqB H (A + 1) :=
    uniqB_of_uniqA_transpose (uniqA_of_expansion (H := Hᵀ) (c := r) hrn (by omega)
      fun T hT hW => hR T hT (by omega))
  obtain ⟨hdistX, hdist⟩ := distGE_hgp_of_uniq hUA hUB
  refine ⟨H, hcn, hrn, sq_le_numLogical_hgp_gallager σ, hdistX, hdist, fun e he => ?_⟩
  exact decodes hUA hUB (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) hdist
    (by omega)

end HGPSSF
