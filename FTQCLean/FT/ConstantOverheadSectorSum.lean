/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemoryHandoff
import FTQCLean.FT.Noise.FaultSetBound
import FTQCLean.FT.ConstantOverheadGate
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# The direct sum of two small-set-flip sectors

The small-set-flip analysis of the memory (`CircuitMemory.IsSSFSector`) concerns one check
matrix, its flips, its stabilizers and a graph on its qubits. A Pauli error on a CSS code has two
sectors: its `X` part, seen by the `Z` checks, and its `Z` part, seen by the `X` checks. Placing
the two sectors side by side on the disjoint union of their qubits gives one sector whose checks
are the block-diagonal matrix `fromBlocks H₁ 0 0 H₂`, whose flips are the flips of either sector
extended by zero, whose stabilizers are the pairs of stabilizers and whose graph is the disjoint
sum of the two graphs. This file shows that the direct sum satisfies `IsSSFSector` with the
worse of the two constants (`CircuitMemory.IsSSFSector.sum`), so the chain of teleported gates
can be run once on full Pauli errors, with corrections that may mix the sectors (Gottesman,
`arXiv:1310.2984v3`, Section 6: Clifford gates by teleportation; FGL `arXiv:1808.03821`, §4, the
two sectors of a quantum expander code).

The spacetime bits of the two sectors combine into the bits of the direct sum
(`CircuitMemory.sumBits`), with a local stochastic law of rate `√a + √b` from rates `a` and `b`
(`SmallSetFlip.IsLocalStochasticSet.sumBits`), and a region of qubits of one block gives the
region of both sectors (`CircuitMemory.sympRegion`), with rate `√p` from rate `p ≤ 1`
(`SmallSetFlip.IsLocalStochasticSet.sympRegion`). A Pauli error on two blocks is read as a pair
of Pauli errors of one block (`CircuitMemory.pairSymp`), the form in which the chain of
teleported gates sees an ancilla, and the region of both sectors is carried along
(`CircuitMemory.pairRegion`, `CircuitMemory.isSupportedMod_pairSymp`).

## Main definitions

* `CircuitMemory.sumCheck`, `CircuitMemory.sumFlips`, `CircuitMemory.sumStab`: the checks,
  flips and stabilizers of the direct sum.
* `CircuitMemory.bitSum`, `CircuitMemory.sumBits`: the spacetime bits of the direct sum.
* `CircuitMemory.sympRegion`: the region of both sectors over a region of qubits.
* `CircuitMemory.pairSymp`, `CircuitMemory.pairRegion`: a Pauli error on two blocks as a pair of
  Pauli errors, and its region.

## Main statements

* `CircuitMemory.sumCheck_mulVec`: the syndrome of the direct sum is computed block by block.
* `CircuitMemory.IsSSFSector.sum`: the direct sum of two small-set-flip sectors is one.
* `SmallSetFlip.IsLocalStochasticSet.sumBits`, `SmallSetFlip.IsLocalStochasticSet.sympRegion`:
  the local stochastic laws of the combined bits and of the doubled region;
  `SmallSetFlip.IsLocalStochasticSet.pairRegion` for the region read in pair coordinates.
-/

open Finset Matrix

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Adjacency in the disjoint sum of two graphs with decidable adjacency is decidable. -/
instance instDecidableRelSumAdj [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) sum_adj_inl.symm
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)
  | .inr u, .inr v => decidable_of_iff (H.Adj u v) sum_adj_inr.symm

end SimpleGraph

namespace CircuitMemory

open ConstantOverheadCircuit SmallSetFlip

section Sum

variable {Q₁ Q₂ C₁ C₂ : Type*}

/-- **The checks of the direct sum of two sectors**: the block-diagonal matrix with blocks `H₁`
and `H₂`. -/
def sumCheck (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) : Matrix (C₁ ⊕ C₂) (Q₁ ⊕ Q₂) F2 :=
  Matrix.fromBlocks H₁ 0 0 H₂

/-- **The stabilizers of the direct sum of two sectors**: the pairs of stabilizers. -/
def sumStab (S₁ : Submodule F2 (Q₁ → F2)) (S₂ : Submodule F2 (Q₂ → F2)) :
    Submodule F2 (Q₁ ⊕ Q₂ → F2) :=
  S₁.comap (LinearMap.funLeft F2 F2 Sum.inl) ⊓ S₂.comap (LinearMap.funLeft F2 F2 Sum.inr)

/-- Membership in the stabilizers of the direct sum is membership of both blocks. -/
theorem mem_sumStab {S₁ : Submodule F2 (Q₁ → F2)} {S₂ : Submodule F2 (Q₂ → F2)}
    {ε : Q₁ ⊕ Q₂ → F2} : ε ∈ sumStab S₁ S₂ ↔ ε ∘ Sum.inl ∈ S₁ ∧ ε ∘ Sum.inr ∈ S₂ :=
  Iff.rfl

/-- Membership in the stabilizers of the direct sum is membership of both blocks. -/
@[simp]
theorem sumElim_mem_sumStab {S₁ : Submodule F2 (Q₁ → F2)} {S₂ : Submodule F2 (Q₂ → F2)}
    {a : Q₁ → F2} {b : Q₂ → F2} : Sum.elim a b ∈ sumStab S₁ S₂ ↔ a ∈ S₁ ∧ b ∈ S₂ :=
  Iff.rfl

/-- An entry of the direct sum in the first diagonal block. -/
@[simp]
theorem sumCheck_inl_inl (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (i : C₁) (q : Q₁) :
    sumCheck H₁ H₂ (.inl i) (.inl q) = H₁ i q := rfl

/-- An entry of the direct sum off the diagonal blocks. -/
@[simp]
theorem sumCheck_inl_inr (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (i : C₁) (q : Q₂) :
    sumCheck H₁ H₂ (.inl i) (.inr q) = 0 := rfl

/-- An entry of the direct sum off the diagonal blocks. -/
@[simp]
theorem sumCheck_inr_inl (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (i : C₂) (q : Q₁) :
    sumCheck H₁ H₂ (.inr i) (.inl q) = 0 := rfl

/-- An entry of the direct sum in the second diagonal block. -/
@[simp]
theorem sumCheck_inr_inr (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (i : C₂) (q : Q₂) :
    sumCheck H₁ H₂ (.inr i) (.inr q) = H₂ i q := rfl

/-- The column of the direct sum at a qubit of the first block. -/
theorem sumCheck_col_inl (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (q : Q₁) :
    (fun i ↦ sumCheck H₁ H₂ i (.inl q)) = Sum.elim (fun i ↦ H₁ i q) (0 : C₂ → F2) := by
  funext i
  rcases i with i | i <;> rfl

/-- The column of the direct sum at a qubit of the second block. -/
theorem sumCheck_col_inr (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (q : Q₂) :
    (fun i ↦ sumCheck H₁ H₂ i (.inr q)) = Sum.elim (0 : C₁ → F2) (fun i ↦ H₂ i q) := by
  funext i
  rcases i with i | i <;> rfl

/-- The row of the direct sum at a check of the first block. -/
theorem sumCheck_row_inl (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (i : C₁) :
    (fun q ↦ sumCheck H₁ H₂ (.inl i) q) = Sum.elim (fun q ↦ H₁ i q) (0 : Q₂ → F2) := by
  funext q
  rcases q with q | q <;> rfl

/-- The row of the direct sum at a check of the second block. -/
theorem sumCheck_row_inr (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (i : C₂) :
    (fun q ↦ sumCheck H₁ H₂ (.inr i) q) = Sum.elim (0 : Q₁ → F2) (fun q ↦ H₂ i q) := by
  funext q
  rcases q with q | q <;> rfl

/-- A vector on two blocks is nonzero when one of its blocks is. -/
theorem sumElim_ne_zero {a : Q₁ → F2} {b : Q₂ → F2} (h : Sum.elim a b ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [hc.1, hc.2, Sum.elim_zero_zero] at h
  exact h rfl

/-- **Passing to a larger robustness constant.** If a nonzero flip of weight `f ≥ 1` lowers the
syndrome weight from `a` to `b` with `f + c₁ b ≤ c₁ a`, the same holds for every `c ≥ c₁`: the
inequality forces `b < a`. -/
theorem robust_mono {f c₁ c a b : ℕ} (hf : 1 ≤ f) (hc : c₁ ≤ c) (h : f + c₁ * b ≤ c₁ * a) :
    f + c * b ≤ c * a := by
  have hba : b < a := by
    by_contra hab
    push Not at hab
    have := Nat.mul_le_mul_left c₁ hab
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hba
  have hk := Nat.mul_le_mul_right (k + 1) hc
  nlinarith

variable [Fintype Q₁] [Fintype Q₂]

/-- **The syndrome of the direct sum is computed block by block.** -/
@[simp]
theorem sumCheck_mulVec_sumElim (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (a : Q₁ → F2)
    (b : Q₂ → F2) : sumCheck H₁ H₂ *ᵥ Sum.elim a b = Sum.elim (H₁ *ᵥ a) (H₂ *ᵥ b) := by
  rw [sumCheck, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    zero_mulVec, add_zero, zero_add]

/-- **The syndrome of the direct sum is computed block by block.** -/
theorem sumCheck_mulVec (H₁ : Matrix C₁ Q₁ F2) (H₂ : Matrix C₂ Q₂ F2) (ε : Q₁ ⊕ Q₂ → F2) :
    sumCheck H₁ H₂ *ᵥ ε = Sum.elim (H₁ *ᵥ (ε ∘ Sum.inl)) (H₂ *ᵥ (ε ∘ Sum.inr)) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr ε]
  exact sumCheck_mulVec_sumElim H₁ H₂ _ _

/-- The neighbours of a vertex of the first summand of a disjoint sum of graphs. -/
theorem neighborFinset_sum_inl {G₁ : SimpleGraph Q₁} {G₂ : SimpleGraph Q₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v : Q₁) :
    (G₁ ⊕g G₂).neighborFinset (.inl v) = (G₁.neighborFinset v).map Function.Embedding.inl := by
  ext u
  rcases u with u | u <;> simp

/-- The neighbours of a vertex of the second summand of a disjoint sum of graphs. -/
theorem neighborFinset_sum_inr {G₁ : SimpleGraph Q₁} {G₂ : SimpleGraph Q₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v : Q₂) :
    (G₁ ⊕g G₂).neighborFinset (.inr v) = (G₂.neighborFinset v).map Function.Embedding.inr := by
  ext u
  rcases u with u | u <;> simp

/-- **The flips of the direct sum of two sectors**: the flips of either sector, extended by zero
on the other. -/
def sumFlips (𝓕₁ : Finset (Q₁ → F2)) (𝓕₂ : Finset (Q₂ → F2)) : Finset (Q₁ ⊕ Q₂ → F2) :=
  𝓕₁.image (fun F ↦ Sum.elim F 0) ∪ 𝓕₂.image (fun F ↦ Sum.elim 0 F)

/-- The flips of the direct sum: a flip of the first sector extended by zero, or a flip of the
second sector extended by zero. -/
theorem mem_sumFlips {𝓕₁ : Finset (Q₁ → F2)} {𝓕₂ : Finset (Q₂ → F2)} {F : Q₁ ⊕ Q₂ → F2} :
    F ∈ sumFlips 𝓕₁ 𝓕₂ ↔ (∃ F₁ ∈ 𝓕₁, Sum.elim F₁ (0 : Q₂ → F2) = F) ∨
      ∃ F₂ ∈ 𝓕₂, Sum.elim (0 : Q₁ → F2) F₂ = F := by
  simp [sumFlips]

variable [Fintype C₁] [Fintype C₂]

/-- **The direct sum of two small-set-flip sectors is a small-set-flip sector**, with the larger
of the two robustness constants, flip weights, column weights, degrees and check weights, and the
smaller of the two distances (FGL `1808.03821`, §4, applied to the `X` and the `Z` sector of a
quantum expander code at once). A vector of weight at most `min W₁ W₂` with nonzero syndrome has
nonzero syndrome in one of the blocks, where that block's flip lowers the syndrome weight; the
other block's syndrome is unchanged. -/
theorem IsSSFSector.sum {H₁ : Matrix C₁ Q₁ F2} {H₂ : Matrix C₂ Q₂ F2} {𝓕₁ : Finset (Q₁ → F2)}
    {𝓕₂ : Finset (Q₂ → F2)} {S₁ : Submodule F2 (Q₁ → F2)} {S₂ : Submodule F2 (Q₂ → F2)}
    {G₁ : SimpleGraph Q₁} {G₂ : SimpleGraph Q₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {c₁ W₁ M₁ Δ₁ D₁ V₁ c₂ W₂ M₂ Δ₂ D₂ V₂ : ℕ}
    (h₁ : IsSSFSector H₁ 𝓕₁ S₁ G₁ c₁ W₁ M₁ Δ₁ D₁ V₁)
    (h₂ : IsSSFSector H₂ 𝓕₂ S₂ G₂ c₂ W₂ M₂ Δ₂ D₂ V₂) :
    IsSSFSector (sumCheck H₁ H₂) (sumFlips 𝓕₁ 𝓕₂) (sumStab S₁ S₂) (G₁ ⊕g G₂)
      (max c₁ c₂) (min W₁ W₂) (max M₁ M₂) (max Δ₁ Δ₂) (max D₁ D₂) (max V₁ V₂) where
  check i q q' hqq' hq hq' := by
    rcases i with i | i <;> rcases q with q | q <;> rcases q' with q' | q' <;>
      simp only [sumCheck_inl_inl, sumCheck_inl_inr, sumCheck_inr_inl, sumCheck_inr_inr,
        ne_eq, not_true_eq_false, Sum.inl.injEq, Sum.inr.injEq] at hq hq' hqq' ⊢
    · exact SimpleGraph.sum_adj_inl.2 (h₁.check i q q' hqq' hq hq')
    · exact SimpleGraph.sum_adj_inr.2 (h₂.check i q q' hqq' hq hq')
  flip F hF q q' hqq' hq hq' := by
    rcases mem_sumFlips.1 hF with ⟨F₁, hF₁, rfl⟩ | ⟨F₂, hF₂, rfl⟩ <;>
      rcases q with q | q <;> rcases q' with q' | q' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false,
        Sum.inl.injEq, Sum.inr.injEq] at hq hq' hqq' ⊢
    · exact SimpleGraph.sum_adj_inl.2 (h₁.flip F₁ hF₁ q q' hqq' hq hq')
    · exact SimpleGraph.sum_adj_inr.2 (h₂.flip F₂ hF₂ q q' hqq' hq hq')
  flip_le F hF := by
    rcases mem_sumFlips.1 hF with ⟨F₁, hF₁, rfl⟩ | ⟨F₂, hF₂, rfl⟩
    · rw [hammingNorm_sumElim, hammingNorm_zero, add_zero]
      exact (h₁.flip_le F₁ hF₁).trans (le_max_left _ _)
    · rw [hammingNorm_sumElim, hammingNorm_zero, zero_add]
      exact (h₂.flip_le F₂ hF₂).trans (le_max_right _ _)
  col q := by
    rcases q with q | q
    · rw [sumCheck_col_inl, hammingNorm_sumElim, hammingNorm_zero, add_zero]
      exact (h₁.col q).trans (le_max_left _ _)
    · rw [sumCheck_col_inr, hammingNorm_sumElim, hammingNorm_zero, zero_add]
      exact (h₂.col q).trans (le_max_right _ _)
  robust ε hε hs := by
    obtain ⟨a, b, rfl⟩ : ∃ a b, ε = Sum.elim a b :=
      ⟨ε ∘ Sum.inl, ε ∘ Sum.inr, (Sum.elim_comp_inl_inr ε).symm⟩
    rw [hammingNorm_sumElim] at hε
    rw [sumCheck_mulVec_sumElim] at hs ⊢
    rcases sumElim_ne_zero hs with ha | hb
    · obtain ⟨F₁, hF₁, hF0, hle⟩ := h₁.robust a (by omega) ha
      refine ⟨Sum.elim F₁ 0, mem_sumFlips.2 (Or.inl ⟨F₁, hF₁, rfl⟩), fun h ↦ hF0 ?_, ?_⟩
      · funext q
        exact congrFun h (.inl q)
      · rw [← Sum.elim_add_add, add_zero, sumCheck_mulVec_sumElim, hammingNorm_sumElim,
          hammingNorm_zero, add_zero, hammingNorm_sumElim, hammingNorm_sumElim, mul_add,
          mul_add, ← add_assoc]
        have h1 : 1 ≤ hammingNorm F₁ := Nat.one_le_iff_ne_zero.2 (hammingNorm_ne_zero_iff.2 hF0)
        have := robust_mono h1 (le_max_left c₁ c₂) hle
        omega
    · obtain ⟨F₂, hF₂, hF0, hle⟩ := h₂.robust b (by omega) hb
      refine ⟨Sum.elim 0 F₂, mem_sumFlips.2 (Or.inr ⟨F₂, hF₂, rfl⟩), fun h ↦ hF0 ?_, ?_⟩
      · funext q
        exact congrFun h (.inr q)
      · rw [← Sum.elim_add_add, add_zero, sumCheck_mulVec_sumElim, hammingNorm_sumElim,
          hammingNorm_zero, zero_add, hammingNorm_sumElim, hammingNorm_sumElim, mul_add,
          mul_add]
        have h1 : 1 ≤ hammingNorm F₂ := Nat.one_le_iff_ne_zero.2 (hammingNorm_ne_zero_iff.2 hF0)
        have := robust_mono h1 (le_max_right c₁ c₂) hle
        omega
  dist ε hε hs := by
    obtain ⟨a, b, rfl⟩ : ∃ a b, ε = Sum.elim a b :=
      ⟨ε ∘ Sum.inl, ε ∘ Sum.inr, (Sum.elim_comp_inl_inr ε).symm⟩
    rw [hammingNorm_sumElim] at hε
    rw [sumCheck_mulVec_sumElim, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at hs
    exact sumElim_mem_sumStab.2 ⟨h₁.dist a (by omega) hs.1, h₂.dist b (by omega) hs.2⟩
  stab x hx := by
    rw [sumCheck_mulVec]
    exact (congrArg₂ Sum.elim (h₁.stab _ hx.1) (h₂.stab _ hx.2)).trans Sum.elim_zero_zero
  deg v := by
    rcases v with v | v
    · rw [neighborFinset_sum_inl, card_map]
      exact (h₁.deg v).trans (le_max_left _ _)
    · rw [neighborFinset_sum_inr, card_map]
      exact (h₂.deg v).trans (le_max_right _ _)
  one_le_deg := h₁.one_le_deg.trans (le_max_left _ _)
  one_le_V' := h₁.one_le_V'.trans (le_max_left _ _)
  colV' q := by
    rcases q with q | q
    · have e := congrArg hammingNorm (sumCheck_col_inl H₁ H₂ q)
      rw [hammingNorm_sumElim, hammingNorm_zero, add_zero] at e
      exact e.le.trans ((h₁.colV' q).trans (le_max_left _ _))
    · have e := congrArg hammingNorm (sumCheck_col_inr H₁ H₂ q)
      rw [hammingNorm_sumElim, hammingNorm_zero, zero_add] at e
      exact e.le.trans ((h₂.colV' q).trans (le_max_right _ _))
  rowV' j := by
    rcases j with j | j
    · have e := congrArg hammingNorm (sumCheck_row_inl H₁ H₂ j)
      rw [hammingNorm_sumElim, hammingNorm_zero, add_zero] at e
      exact e.le.trans ((h₁.rowV' j).trans (le_max_left _ _))
    · have e := congrArg hammingNorm (sumCheck_row_inr H₁ H₂ j)
      rw [hammingNorm_sumElim, hammingNorm_zero, zero_add] at e
      exact e.le.trans ((h₂.rowV' j).trans (le_max_right _ _))

end Sum

/-! ## Spacetime bits and regions of the direct sum -/

section Bits

variable {Q₁ Q₂ C₁ C₂ : Type*} {T : ℕ}

/-- **The spacetime bits of the direct sum of two sectors**: a data bit `(q, t)` or check bit
`(j, t)` of either sector is the data bit or check bit of the same round at the image of `q` or
`j` in the disjoint union. -/
def bitSum : Bit Q₁ C₁ T ⊕ Bit Q₂ C₂ T ≃ Bit (Q₁ ⊕ Q₂) (C₁ ⊕ C₂) T :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _).symm (Equiv.sumProdDistrib _ _ _).symm)

/-- A data bit of the first sector. -/
@[simp]
theorem bitSum_inl_inl (q : Q₁) (t : Fin (T + 1)) :
    bitSum (C₁ := C₁) (Q₂ := Q₂) (C₂ := C₂) (.inl (.inl (q, t))) = .inl (.inl q, t) := rfl

/-- A check bit of the first sector. -/
@[simp]
theorem bitSum_inl_inr (j : C₁) (t : Fin T) :
    bitSum (Q₁ := Q₁) (Q₂ := Q₂) (C₂ := C₂) (.inl (.inr (j, t))) = .inr (.inl j, t) := rfl

/-- A data bit of the second sector. -/
@[simp]
theorem bitSum_inr_inl (q : Q₂) (t : Fin (T + 1)) :
    bitSum (Q₁ := Q₁) (C₁ := C₁) (C₂ := C₂) (.inr (.inl (q, t))) = .inl (.inr q, t) := rfl

/-- A check bit of the second sector. -/
@[simp]
theorem bitSum_inr_inr (j : C₂) (t : Fin T) :
    bitSum (Q₁ := Q₁) (C₁ := C₁) (Q₂ := Q₂) (.inr (.inr (j, t))) = .inr (.inr j, t) := rfl

/-- **The spacetime bits of the direct sum** of the bits `Φ₁` of the first sector and `Φ₂` of
the second. -/
def sumBits (Φ₁ : Finset (Bit Q₁ C₁ T)) (Φ₂ : Finset (Bit Q₂ C₂ T)) :
    Finset (Bit (Q₁ ⊕ Q₂) (C₁ ⊕ C₂) T) :=
  (Φ₁.disjSum Φ₂).map bitSum.toEmbedding

variable [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq C₁] [DecidableEq C₂]

/-- The bits of the direct sum are the union of the images of the bits of the two sectors. -/
theorem sumBits_eq_union (Φ₁ : Finset (Bit Q₁ C₁ T)) (Φ₂ : Finset (Bit Q₂ C₂ T)) :
    sumBits Φ₁ Φ₂ = Φ₁.map (Function.Embedding.inl.trans bitSum.toEmbedding) ∪
      Φ₂.map (Function.Embedding.inr.trans bitSum.toEmbedding) := by
  rw [sumBits, map_disjSum, disjUnion_eq_union]

/-- **The region of both sectors over a region of qubits**: every qubit of `J` in the `X` and in
the `Z` sector. -/
def sympRegion {O : Type*} (J : Finset O) : Finset (O ⊕ O) := J.disjSum J

/-- A point of the doubled region is a point of `J` in either sector. -/
@[simp]
theorem mem_sympRegion {O : Type*} {J : Finset O} {x : O ⊕ O} :
    x ∈ sympRegion J ↔ Sum.elim (· ∈ J) (· ∈ J) x := by
  rcases x with x | x <;> simp [sympRegion]

/-- A point of the doubled region lies over a point of `J`. -/
theorem mem_sympRegion_iff {O : Type*} {J : Finset O} {x : O ⊕ O} :
    x ∈ sympRegion J ↔ Sum.elim id id x ∈ J := by
  rcases x with x | x <;> simp [sympRegion]

/-- The doubled region of the empty region is empty. -/
@[simp]
theorem sympRegion_empty {O : Type*} : sympRegion (∅ : Finset O) = ∅ := by
  simp [sympRegion]

/-- The doubled region is monotone. -/
theorem sympRegion_mono {O : Type*} {J J' : Finset O} (h : J ⊆ J') :
    sympRegion J ⊆ sympRegion J' :=
  disjSum_mono h h

end Bits

/-! ## Two blocks of symplectic vectors -/

section Pair

variable {Q : Type*}

/-- **A symplectic vector on two blocks as a pair of symplectic vectors**: the vector with `X`
part `(x₁, x₂)` and `Z` part `(z₁, z₂)` is read as the pair `((x₁, z₁), (x₂, z₂))`, whose first
and second blocks (`fstBlock`, `sndBlock`) are the Pauli errors of the two blocks. -/
def pairSymp : Symp (Q ⊕ Q) F2 ≃ₗ[F2] ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :=
  LinearEquiv.funCongrLeft F2 F2 (Equiv.sumSumSumComm Q Q Q Q)

/-- The first block of `pairSymp w` is the Pauli error of `w` on the first block. -/
@[simp]
theorem fstBlock_pairSymp (w : Symp (Q ⊕ Q) F2) :
    fstBlock (pairSymp w) = Symp.mk (fstBlock (Symp.x w)) (fstBlock (Symp.z w)) := by
  funext i
  rcases i with i | i <;> rfl

/-- The second block of `pairSymp w` is the Pauli error of `w` on the second block. -/
@[simp]
theorem sndBlock_pairSymp (w : Symp (Q ⊕ Q) F2) :
    sndBlock (pairSymp w) = Symp.mk (sndBlock (Symp.x w)) (sndBlock (Symp.z w)) := by
  funext i
  rcases i with i | i <;> rfl

/-- **The region of a pair of blocks over a region of qubits**: the doubled region of `J`, read
in the coordinates of `pairSymp`. -/
def pairRegion (J : Finset (Q ⊕ Q)) : Finset ((Q ⊕ Q) ⊕ (Q ⊕ Q)) :=
  (sympRegion J).map (Equiv.sumSumSumComm Q Q Q Q).toEmbedding

/-- **Support modulo stabilizers, read in the coordinates of `pairSymp`**: a symplectic vector
on two blocks supported in the doubled region of `J` modulo the preimage of `Sp` is, after
`pairSymp`, supported in `pairRegion J` modulo `Sp`. -/
theorem isSupportedMod_pairSymp {Sp : Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)}
    {x : Symp (Q ⊕ Q) F2} {J : Finset (Q ⊕ Q)}
    (h : IsSupportedMod (Sp.comap (pairSymp (Q := Q)).toLinearMap) x (sympRegion J)) :
    IsSupportedMod Sp (pairSymp x) (pairRegion J) := by
  obtain ⟨y, hy, hP⟩ := h
  refine ⟨pairSymp y, hy, fun i hi ↦ mem_map.2 ⟨_, hP _ hi, ?_⟩⟩
  rcases i with (i | i) | (i | i) <;> rfl

end Pair

end CircuitMemory

namespace SmallSetFlip.IsLocalStochasticSet

open CircuitMemory ConstantOverheadCircuit

variable {Ω : Type*} [Fintype Ω]

/-- An image along an embedding keeps the rate of a local stochastic law (the case `k = 1` of
`IsLocalStochasticSet.image`). -/
theorem map_embedding {β γ : Type*} [Finite β] [DecidableEq β] [DecidableEq γ] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → Finset β} {p : ℝ} (hX : IsLocalStochasticSet w X p)
    (hp : 0 ≤ p) (e : β ↪ γ) : IsLocalStochasticSet w (fun ω ↦ (X ω).map e) p := by
  have := Fintype.ofFinite β
  have h := hX.image hw0 hp e (k := 1) fun c ↦ card_le_one.2 fun b hb b' hb' ↦
    e.injective ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm)
  simp only [Nat.cast_one, one_mul] at h
  simpa only [map_eq_image] using h

variable {Q₁ Q₂ C₁ C₂ : Type*} [Finite Q₁] [Finite Q₂] [Finite C₁] [Finite C₂]
  [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq C₁] [DecidableEq C₂] {T : ℕ}

/-- **The spacetime bits of the direct sum have a local stochastic law of rate `√a + √b`** when
the bits of the two sectors have laws of rates `a` and `b` on the same probability space, with no
independence assumed (`IsLocalStochasticSet.union`). -/
theorem sumBits {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {Φ₁ : Ω → Finset (Bit Q₁ C₁ T)}
    {Φ₂ : Ω → Finset (Bit Q₂ C₂ T)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : IsLocalStochasticSet w Φ₁ a) (h₂ : IsLocalStochasticSet w Φ₂ b) :
    IsLocalStochasticSet w (fun ω ↦ CircuitMemory.sumBits (Φ₁ ω) (Φ₂ ω))
      (Real.sqrt a + Real.sqrt b) := by
  simp only [sumBits_eq_union]
  exact (h₁.map_embedding hw0 ha _).union hw0 ha hb (h₂.map_embedding hw0 hb _)

/-- **The region of both sectors has a local stochastic law of rate `√p`** when the region of
qubits has one of rate `0 ≤ p ≤ 1`: a set `A` of the doubled region projects onto a set of at
least `|A| / 2` qubits of the region. -/
theorem sympRegion {O : Type*} [DecidableEq O] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {J : Ω → Finset O} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hJ : IsLocalStochasticSet w J p) :
    IsLocalStochasticSet w (fun ω ↦ CircuitMemory.sympRegion (J ω)) (Real.sqrt p) := by
  intro A
  set A' : Finset O := A.image (Sum.elim id id) with hA'
  have hsub : A ⊆ A'.disjSum A' := by
    intro x hx
    rcases x with x | x
    · exact inl_mem_disjSum.2 (mem_image.2 ⟨.inl x, hx, rfl⟩)
    · exact inr_mem_disjSum.2 (mem_image.2 ⟨.inr x, hx, rfl⟩)
  have hcard : #A ≤ 2 * #A' := by
    have := card_le_card hsub
    rw [card_disjSum] at this
    omega
  calc ∑ ω with A ⊆ CircuitMemory.sympRegion (J ω), w ω ≤ ∑ ω with A' ⊆ J ω, w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, ?_⟩)
          fun ω _ _ ↦ hw0 ω
        intro q hq
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
        have hxJ := (mem_filter.1 hω).2 hx
        rcases x with x | x <;> simpa using hxJ
    _ ≤ p ^ #A' := hJ A'
    _ = Real.sqrt p ^ (2 * #A') := by rw [pow_mul, Real.sq_sqrt hp0]
    _ ≤ Real.sqrt p ^ #A :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.2 hp1) hcard

/-- **The region of a pair of blocks has a local stochastic law of rate `√p`** when the region
of qubits has one of rate `0 ≤ p ≤ 1`. -/
theorem pairRegion {Q : Type*} [Finite Q] [DecidableEq Q] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {J : Ω → Finset (Q ⊕ Q)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hJ : IsLocalStochasticSet w J p) :
    IsLocalStochasticSet w (fun ω ↦ CircuitMemory.pairRegion (J ω)) (Real.sqrt p) :=
  (hJ.sympRegion hw0 hp0 hp1).map_embedding hw0 (Real.sqrt_nonneg p) _

end SmallSetFlip.IsLocalStochasticSet
