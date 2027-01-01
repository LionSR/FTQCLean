/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.LogicalSplits
import FTQCLean.Stabilizer.Hilbert.Recovery.MaskMinimax
import FTQCLean.Quantum.Code.Locality.CutRecovery

/-!
# The accuracy of replacing rival lists by logical cuts

The cut packing discards the syndrome information, the Pauli labels
and all lists of more than two errors. Its value is a lower bound
on the exact minimax error. Multiplying by `2 (1 - 1/K²)` gives an
upper bound, where `K` is the logical dimension. Both comparisons
hold with arbitrary bounds on joint fault events.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity FinitePacking QCode

namespace StabCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {z b : Finset ι → ℝ} {V : Encoder S.codeSpace B}

omit [DecidableEq ι] in
/-- Two errors with a nontrivial relative logical action form a rival list. -/
theorem pair_rivals {P Q : Pauli ι}
    (hs : P⁻¹ * Q ∈ S.normalizer) (ha : (P⁻¹ * Q).toSymp ∉ S.hat) :
    S.Rivals id {P, Q} := by
  have he := syndrome_coset_iff.mpr hs
  have hn := mt action_coset_iff.mp ha
  constructor
  · intro i hi j hj
    rw [← syndrome_coset_iff]
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [he]
  · intro i hi j hj hij
    rw [← action_coset_iff]
    simp only [mem_coe, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · exact hn
    · exact fun h => hn h.symm
    · exact (hij rfl).elim

/-- Restrict the dual to pairs and erase all Pauli labels. -/
theorem cutCover_of_listCover
    (hz : Covers (demand (S.Rivals id) (maskCharge GenPauli.support)) z) :
    Covers S.codeSpace.logicalRegions.cutLoad z := by
  refine BadFamily.cutCover_iff.mpr ⟨hz.1, fun R hr T ht => ?_⟩
  obtain ⟨P, Q, hp, hq, hs, ha⟩ := (S.rivals_iff_union T (R \ T)).mp
    (fun he => he R hr (union_sdiff_of_subset ht).ge)
  have hn : P ≠ Q := fun h => ha (action_coset_iff.mp (congrArg (fun P : Pauli ι =>
    S.hat.mkQ P.toSymp) h))
  have hl := (listCover_iff.mp hz).2 _ (pair_rivals hs ha) (by simp [hn])
  rw [sum_pair hn, card_pair hn] at hl
  norm_num at hl
  exact hl.trans (add_le_add (price_mono hz.1 hp) (price_mono hz.1 hq))

/-- Extend cut prices to cover every rival list. -/
theorem listCover_of_cutCover [Nonempty B] (V : Encoder S.codeSpace B)
    (hz : Covers S.codeSpace.logicalRegions.cutLoad z) :
    Covers (demand (S.Rivals id) (maskCharge GenPauli.support))
      (fun A => 2 * (1 - 1 / (Fintype.card B : ℝ) ^ 2) * z A) := by
  have hb : (1 : ℝ) ≤ (Fintype.card B : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := B))
  refine listCover_of_pairs hb (fun _ h => by exact_mod_cast h.card_le V) hz.1 ?_
  intro T ht i hi j hj hij
  exact BadFamily.price_add_of_union hz ((S.rivals_iff_union i.support j.support).mpr
    ⟨i, j, le_rfl, le_rfl, ht.sector i hi j hj, ht.distinct hi hj hij⟩)

/-- One Pauli law witnesses *every* feasible packing simultaneously.
No independence between the sites of a logical region is imposed. -/
theorem cut_adversary [Nonempty B] (V : Encoder S.codeSpace B)
    (hb : ∀ A, 0 ≤ b A) (he : b ∅ = 1) :
    ∃ w : Pauli ι → ℝ, (∀ P, 0 ≤ w P) ∧ ∑ P, w P = 1 ∧
      (∀ A, ∑ P with A ⊆ P.support, w P ≤ b A) ∧
      ∀ p, Packs S.codeSpace.logicalRegions.cutLoad b p → Forces V id w (∑ L, p L) := by
  have hc : Budget (maskCharge (fun P : Pauli ι => P.support)) b :=
    maskCharge_budget ⟨1, by simp [GenPauli.support_def]⟩ hb he
  obtain ⟨x, z, w, D, _, hz, hval, hw, ht, _, hf, _⟩ := minimax V id hc
  refine ⟨w, hw.1, ht, (packs_maskCharge_iff.mp hw).2, fun p hp E hE => ?_⟩
  exact (weak hp (cutCover_of_listCover hz)).trans (hval.ge.trans (hf E hE))

/-- A cut cover of cost `r` gives half-diamond error at most
`2 (1 - 1/K²) r`. For one encoded qubit the factor is `3/2`. -/
theorem decoder_of_cutCover [Nonempty B] (V : Encoder S.codeSpace B)
    (hz : Covers S.codeSpace.logicalRegions.cutLoad z) (b : Finset ι → ℝ) :
    ∃ D, D.IsTP ∧ HandlesMasks V id b D
      (2 * (1 - 1 / (Fintype.card B : ℝ) ^ 2) * ∑ A, z A * b A) := by
  obtain ⟨D, hd, hr⟩ := decoder_of_cover V (maskCharge_nonneg _) (listCover_of_cutCover V hz) b
  simp only [mul_assoc, ← Finset.mul_sum] at hr
  rw [mul_assoc]
  refine ⟨D, hd, hr.handlesMasks (F := id) ?_⟩
  exact fun T P hp => ⟨P, rfl, hp⟩

end StabCode
