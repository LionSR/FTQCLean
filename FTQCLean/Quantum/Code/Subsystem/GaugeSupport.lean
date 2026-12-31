/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.UnitaryCriterion

/-!
# The subsystem after a noise step

Suppose a code with protected factor A is exactly correctable after two
successive channels N and R. It follows at once that it is correctable
after N. The converse question is more interesting. What must R preserve?

The support after N carries a copy of A with a new gauge. Every matrix
element between gauge vectors in this support has to be correctable by
R, even if the gauge channel produced by N is constant. The proof uses
all pairs of Kraus indices in the correction condition. Surjectivity of
the gauge channel on states would in general be false.
-/

open Matrix Reliability.Decode
open scoped Kronecker ComplexOrder

namespace OperatorQEC

variable {X Y Z A G H : Type} [Fintype X] [Fintype A] [Fintype G]
  {N : KrausFamily X Y} {W : Matrix X (A × G) ℂ}

/-- The columns of the noisy encoders, grouped by the logical index. -/
def errorColumns (W : Matrix X (A × G) ℂ) (N : KrausFamily X Y) :
    Matrix Y (A × N.Index × G) ℂ :=
  columns fun i ↦ N.op i * W

theorem outputRank_eq_rank [Finite Y] (W : Matrix X (A × G) ℂ) (N : KrausFamily X Y) :
    outputRank W N = (errorColumns W N).rank := by
  classical
  rw [outputRank_eq, errorColumns, ← columns_output, rank_self_mul_conjTranspose]

/-- The output rank is monotone in the input subspace. -/
theorem outputRank_restrict [Finite Y] [Fintype H] [DecidableEq A] (N : KrausFamily X Y)
    (W : Matrix X (A × G) ℂ) (B : Matrix G H ℂ) :
    outputRank (W * ((1 : Matrix A A ℂ) ⊗ₖ B)) N ≤ outputRank W N := by
  classical
  have he : errorColumns (W * ((1 : Matrix A A ℂ) ⊗ₖ B)) N =
      errorColumns W N * ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix N.Index N.Index ℂ) ⊗ₖ B)) := by
    ext y ⟨a, i, h⟩
    change (N.op i * (W * ((1 : Matrix A A ℂ) ⊗ₖ B))) y (a, h) = _
    rw [← Matrix.mul_assoc]
    simp [errorColumns, columns, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Finset.sum_ite_irrel]
  rw [outputRank_eq_rank, outputRank_eq_rank, he]
  exact rank_mul_le_left _ _

theorem outputRank_comp [Fintype Y] (W : Matrix X (A × G) ℂ) (N : KrausFamily X Y)
    (R : KrausFamily Y Z) :
    outputRank W (R.comp N) = outputRank (errorColumns W N) R := by
  rw [outputRank, outputRank, KrausFamily.map_comp, errorColumns, columns_output]
  simp only [KrausFamily.map_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- Replacing the identity on the input code by any operator cannot
increase the dimension of the output support. -/
theorem rank_map_le_outputRank [Finite Y] (W : Matrix X (A × G) ℂ)
    (N : KrausFamily X Y) (M : Matrix (A × G) (A × G) ℂ) :
    (N.map (W * M * Wᴴ)).rank ≤ outputRank W N := by
  let L := columns fun i ↦ N.op i * W * Mᴴ
  have he : N.map (W * M * Wᴴ) = errorColumns W N * Lᴴ := by
    calc
      _ = ∑ i, N.op i * W * (N.op i * W * Mᴴ)ᴴ := by
        simp only [KrausFamily.map_apply, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by
        ext x y
        simp only [errorColumns, L, columns, Matrix.sum_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.of_apply]
        rw [Finset.sum_comm]
  rw [he, outputRank_eq_rank]
  exact rank_mul_le_left _ _

theorem Transmits.outputRank_comp_le [Fintype Y] [Finite Z] [DecidableEq G] [Fintype H]
    {V : Matrix Y (A × H) ℂ} (ht : Transmits N W V) (R : KrausFamily Y Z) :
    outputRank W (R.comp N) ≤ outputRank V R := by
  classical
  obtain ⟨F, _, he⟩ := ht
  have hf := he 1
  rw [Matrix.mul_one] at hf
  rw [outputRank, KrausFamily.map_comp, hf]
  exact rank_map_le_outputRank V R _

section Compression

variable [DecidableEq A] [Fintype Y]

/-- The correction condition is preserved by arbitrary linear changes
of gauge, including restrictions to subspaces. -/
theorem OQECCondition.restrict {E : Set (Matrix Y X ℂ)} (h : OQECCondition W E)
    (B : Matrix G H ℂ) : OQECCondition (W * ((1 : Matrix A A ℂ) ⊗ₖ B)) E := by
  intro L hL R hR
  obtain ⟨K, hK⟩ := h L hL R hR
  refine ⟨Bᴴ * K * B, ?_⟩
  let U := (1 : Matrix A A ℂ) ⊗ₖ B
  calc
    _ = Uᴴ * (Wᴴ * (Lᴴ * R) * W) * U := by simp only [U, conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hK]
      unfold U
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul,
        ← mul_kronecker_mul, one_mul]

omit [Fintype A] [Fintype G] in
/-- A later channel satisfies the correction equations on the full
family of columns produced by an earlier one. -/
theorem OQECCondition.after [Fintype Z] {R : KrausFamily Y Z}
    (h : OQECCondition W (Set.range (R.comp N).op)) :
    OQECCondition (errorColumns W N) (Set.range R.op) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  choose L hL using fun u v ↦ h.images (i, u) (j, v)
  refine ⟨blocks L, ?_⟩
  ext ⟨a, u, g⟩ ⟨b, v, f⟩
  change ((N.op u * W)ᴴ * ((R.op i)ᴴ * R.op j) * (N.op v * W)) (a, g) (b, f) = _
  have he := hL u v
  simp only [KrausFamily.comp_op, conjTranspose_mul, Matrix.mul_assoc] at he ⊢
  rw [he, kronecker_apply, kronecker_apply]
  rfl

end Compression

variable [Fintype Y] [DecidableEq Y] [DecidableEq A] [Nonempty A] [Fintype H]
  [DecidableEq H] {V : Matrix Y (A × H) ℂ}

omit [DecidableEq Y] [DecidableEq H] [Fintype Y] in
/-- If the output code has minimum dimension, its encoder is generated
by the noisy columns using only linear combinations on the gauge. -/
theorem generated_of_rank_eq [Finite Y]
    (hr : outputRank W N = Fintype.card (A × H))
    (hf : ∀ i, ∃ B : Matrix H G ℂ, N.op i * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B)) :
    ∃ (B : Matrix H (N.Index × G) ℂ) (C : Matrix (N.Index × G) H ℂ),
      errorColumns W N = V * ((1 : Matrix A A ℂ) ⊗ₖ B) ∧
      V = errorColumns W N * ((1 : Matrix A A ℂ) ⊗ₖ C) := by
  classical
  choose B hB using hf
  let S : Matrix H (N.Index × G) ℂ := Matrix.of fun h p ↦ B p.1 h p.2
  have he : errorColumns W N = V * ((1 : Matrix A A ℂ) ⊗ₖ S) := by
    ext y ⟨a, i, g⟩
    exact congrArg (fun M : Matrix Y (A × G) ℂ ↦ M y (a, g)) (hB i)
  have hl := rank_mul_le_right V ((1 : Matrix A A ℂ) ⊗ₖ S)
  rw [← he, ← outputRank_eq_rank, hr, rank_kronecker, rank_one, Fintype.card_prod] at hl
  have hs : S.rank = Fintype.card H :=
    le_antisymm S.rank_le_card_height (Nat.le_of_mul_le_mul_left hl Fintype.card_pos)
  obtain ⟨C, hc⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hs)
  exact ⟨S, C, he, by rw [he, Matrix.mul_assoc, ← mul_kronecker_mul, hc, one_mul, one_kronecker_one,
    Matrix.mul_one]⟩

variable [DecidableEq G] [DecidableEq X] [Nonempty G]

/-- On its support a correctable channel transmits the logical factor.
The last equality expresses every output gauge direction in terms of
the Kraus images, using the same coefficients for every logical label. -/
theorem Correctable.support (h : Correctable N W) (hw : Wᴴ * W = 1) (hn : N.IsTP) :
    ∃ (m : ℕ) (V : Matrix Y (A × Fin m) ℂ), 0 < m ∧ Vᴴ * V = 1 ∧
      outputRank W N = Fintype.card A * m ∧ Transmits N W V ∧
      ∃ (B : Matrix (Fin m) (N.Index × G) ℂ) (C : Matrix (N.Index × G) (Fin m) ℂ),
        errorColumns W N = V * ((1 : Matrix A A ℂ) ⊗ₖ B) ∧
        V = errorColumns W N * ((1 : Matrix A A ℂ) ⊗ₖ C) := by
  obtain ⟨m, e, hm, hr, _⟩ := h.minimum hw hn
  have he : outputRank W N = Fintype.card (A × Fin m) := by simp [hr]
  have hi := basisInclusion_isIsometry e
  obtain ⟨U, hu, hb⟩ := ((correctable_iff_oqec hw hn).mp h).fit hi le_rfl he.le
  let V := Uᴴ * basisInclusion e
  have hv : Vᴴ * V = 1 := IsIsometry.mul _ _
    (IsCoisometry.conjTranspose _ (IsIsometry.isUnitaryBetween_of_card_eq U hu rfl).2) hi
  have hf (i : N.Index) : ∃ B : Matrix (Fin m) G ℂ,
      N.op i * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B) := by
    obtain ⟨B, hB⟩ := hb i
    refine ⟨B, ?_⟩
    unfold V
    rw [Matrix.mul_assoc, ← hB, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  exact ⟨m, V, hm, hv, hr, transmits_of_kraus hw hv hn hf, generated_of_rank_eq he hf⟩

variable [Fintype Z] [DecidableEq Z] {R : KrausFamily Y Z}

omit [DecidableEq X] [Nonempty G] [Nonempty A] [DecidableEq A] [DecidableEq H]
  [DecidableEq Y] in
theorem Transmits.comp_correctable (ht : Transmits N W V) (hc : Correctable R V) :
    Correctable (R.comp N) W := by
  obtain ⟨F, hf, he⟩ := ht
  obtain ⟨D, hd, hD⟩ := hc
  refine ⟨D, hd, fun ρ ↦ ?_⟩
  rw [KrausFamily.map_comp, he, hD]
  exact partialTraceRight_idTensorMap (KrausFamily.trace_map hf) ρ

/-- A choice of coordinates for the support after N that works for
*every* continuation R. Both the correction condition and the output
rank can be read off from the restriction of R to this support. -/
theorem Correctable.continuation (h : Correctable N W) (hw : Wᴴ * W = 1) (hn : N.IsTP) :
    ∃ (m : ℕ) (V : Matrix Y (A × Fin m) ℂ), 0 < m ∧ Vᴴ * V = 1 ∧
      outputRank W N = Fintype.card A * m ∧ Transmits N W V ∧
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (R : KrausFamily Y Z), R.IsTP →
        (Correctable (R.comp N) W ↔ Correctable R V) ∧
          outputRank W (R.comp N) = outputRank V R := by
  obtain ⟨m, V, hm, hv, hr, ht, B, C, hb, he⟩ := h.support hw hn
  refine ⟨m, V, hm, hv, hr, ht, fun Z _ _ R hR ↦
    ⟨⟨fun hc ↦ ?_, ht.comp_correctable⟩, ?_⟩⟩
  · let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    apply (correctable_iff_oqec hv hR).mpr
    rw [he]
    exact ((correctable_iff_oqec hw (hR.comp hn)).mp hc).after.restrict C
  · rw [outputRank_comp]
    exact le_antisymm (hb ▸ outputRank_restrict R V B) (he ▸ outputRank_restrict R _ C)

end OperatorQEC
