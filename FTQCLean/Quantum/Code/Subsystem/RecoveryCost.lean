/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.UnitaryCriterion
import QICLean.Channel.Dilation.Stinespring
import QICLean.Channel.PartialTrace.MarginalSupportAbsorption

/-!
# Exact recovery with a bounded environment

Let a channel N carry the code W to a noisy register Y. We wish to
restore the logical factor to a prescribed code V in Z. The recovery
can use an isometry from Y to Z ⊗ K and discard K. Equivalently, it
can have at most |K| Kraus operators.

There are two dimension constraints. The isometry must accommodate all
of Y. On the noisy code, its image must fit in the target code tensored
with K. Together with ordinary correctability these constraints suffice,
even when the two physical registers have different dimensions.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace KrausFamily.IsTP

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] {D : KrausFamily Y Z}

theorem card_le_mul (hd : D.IsTP) :
    Fintype.card Y ≤ Fintype.card Z * Fintype.card D.Index := by
  rw [← Fintype.card_prod]
  exact IsIsometry.card_le _ (D.stinespringVGen_conjTranspose_mul.trans hd)

/-- Tracing out a system of dimension k can reduce the rank of a
positive operator by at most a factor k. -/
theorem rank_le_rank_map_mul (hd : D.IsTP) {M : Matrix Y Y ℂ} (hm : M.PosSemidef) :
    M.rank ≤ (D.map M).rank * Fintype.card D.Index := by
  rw [D.map_eq_partialTraceRight]
  have h := hm.mul_mul_conjTranspose_same (stinespringVGen D.op)
  exact (OperatorQEC.rank_conjugate (D.stinespringVGen_conjTranspose_mul.trans hd) M).symm.trans_le
    (h.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft.trans
      (Nat.mul_le_mul_left _ (Matrix.rank_le_card_height _)))

end KrausFamily.IsTP

namespace OperatorQEC

variable {X Y Z A G H K : Type} [Fintype Z] [Fintype A] [Fintype H] [Fintype K]
  [DecidableEq A] [DecidableEq H] [DecidableEq K] {V : Matrix Z (A × H) ℂ}

omit [Fintype Z] [Fintype A] [Fintype H] [Fintype K] [DecidableEq A] [DecidableEq H] in
/-- Adjoin a system K to the output gauge, reassociating the tensor product. -/
def extendGauge (V : Matrix Z (A × H) ℂ) (K : Type) [DecidableEq K] :
    Matrix (Z × K) (A × H × K) ℂ :=
  (V ⊗ₖ (1 : Matrix K K ℂ)).submatrix id (fun p ↦ ((p.1, p.2.1), p.2.2))

omit [Fintype A] [Fintype H] in
theorem extendGauge_isometry (hv : Vᴴ * V = 1) :
    (extendGauge V K)ᴴ * extendGauge V K = 1 := by
  have ht := IsIsometry.kronecker V (1 : Matrix K K ℂ) hv (by simp [IsIsometry])
  ext ⟨a, h, i⟩ ⟨b, g, j⟩
  change ((V ⊗ₖ (1 : Matrix K K ℂ))ᴴ * (V ⊗ₖ (1 : Matrix K K ℂ)))
    ((a, h), i) ((b, g), j) = _
  unfold IsIsometry at ht
  rw [ht]
  simp [Matrix.one_apply, and_assoc]

omit [Fintype Z] [DecidableEq H] in
theorem extendGauge_mul_apply (B : Matrix (H × K) G ℂ) (z : Z) (k : K) (p : A × G) :
    (extendGauge V K * ((1 : Matrix A A ℂ) ⊗ₖ B)) (z, k) p =
      (V * ((1 : Matrix A A ℂ) ⊗ₖ B.submatrix (fun h ↦ (h, k)) id)) z p := by
  simp [extendGauge, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_ite_irrel]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty A]
  {N : KrausFamily X Y} {W : Matrix X (A × G) ℂ} {k : ℕ}

/-- A channel with at most k Kraus operators restores the logical factor
to V. The channel must be trace preserving on the entire noisy register. -/
def CanRestore (N : KrausFamily X Y) (W : Matrix X (A × G) ℂ)
    (V : Matrix Z (A × H) ℂ) (k : ℕ) : Prop :=
  ∃ D : KrausFamily Y Z, D.IsTP ∧ Fintype.card D.Index ≤ k ∧ Transmits (D.comp N) W V

omit [DecidableEq X] [DecidableEq A] [Nonempty A] [Nonempty G] [DecidableEq G] in
theorem outputRank_le_mul {D : KrausFamily Y Z} (hd : D.IsTP) :
    outputRank W N ≤ outputRank W (D.comp N) * Fintype.card D.Index := by
  rw [outputRank, outputRank, KrausFamily.map_comp]
  exact hd.rank_le_rank_map_mul (N.map_posSemidef (posSemidef_self_mul_conjTranspose W))

/-- Exact characterization of recovery with a bounded environment.
There is no divisibility assumption on the physical dimensions. -/
theorem canRestore_iff (hw : Wᴴ * W = 1) (hn : N.IsTP) (hv : Vᴴ * V = 1) :
    CanRestore N W V k ↔ Correctable N W ∧ Fintype.card Y ≤ Fintype.card Z * k ∧
      outputRank W N ≤ Fintype.card (A × H) * k := by
  classical
  constructor
  · rintro ⟨D, hd, hk, ht⟩
    exact ⟨(ht.correctable hv).before hd, hd.card_le_mul.trans (Nat.mul_le_mul_left _ hk),
      (outputRank_le_mul hd).trans (Nat.mul_le_mul ht.outputRank_le hk)⟩
  · rintro ⟨hc, hy, hr⟩
    obtain ⟨S, hs, he⟩ := ((correctable_iff_oqec hw hn).mp hc).fit
      (extendGauge_isometry (K := Fin k) hv)
      (by simpa using hy) (by simpa [Fintype.card_prod, Nat.mul_assoc] using hr)
    let D : KrausFamily Y Z := ⟨Fin k, fun j ↦ S.submatrix (fun z ↦ (z, j)) id⟩
    have hd : D.IsTP := D.stinespringVGen_conjTranspose_mul.symm.trans hs
    refine ⟨D, hd, (Fintype.card_fin k).le, transmits_of_kraus hw hv (hd.comp hn) ?_⟩
    rintro ⟨j, i⟩
    obtain ⟨B, hb⟩ := he i
    refine ⟨B.submatrix (fun h ↦ (h, j)) id, ?_⟩
    rw [KrausFamily.comp_op, Matrix.mul_assoc]
    ext z p
    change (S * (N.op i * W)) (z, j) p = _
    rw [hb, extendGauge_mul_apply]

end OperatorQEC
