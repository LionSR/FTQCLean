/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.OperatorQEC
import FTQCLean.Quantum.Code.Subsystem.DecodeUnitary

/-!
# The rank of the corrupted code

Let W encode the protected system A and a gauge G. If the errors are
correctable, the span of their images is a copy of A tensored with a
new gauge. Its dimension is the rank of the image of the code projector.
The new gauge may be larger or smaller than G.

We first work with a finite family of matrices. Neither the presence
of the identity error nor preservation of trace is needed for the rank
calculation. We then specialize to the Kraus operators of a channel.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Reliability.Decode

variable {X Y A G H T : Type} [Fintype X] [Fintype A] [DecidableEq A]
  [Fintype G] [Fintype T]

/-- The nonzero part of the output has dimension equal to the logical
dimension times the rank of the matrix of gauge blocks. -/
theorem rank_output (M : T → Matrix X (A × G) ℂ) (K : T → T → Matrix G G ℂ)
    (hg : ∀ i j, (M i)ᴴ * M j = (1 : Matrix A A ℂ) ⊗ₖ K i j) :
    (∑ i, M i * (M i)ᴴ).rank = Fintype.card A * (blocks K).rank := by
  classical
  rw [← columns_output, rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self,
    columns_gram M K hg, rank_kronecker, rank_one]

/-- An isometry can transport all the error images to a prescribed factor
of the target, as soon as both dimension bounds hold. -/
theorem fit [DecidableEq X] [Fintype Y] [Nonempty A] [Fintype H] [DecidableEq H]
    (M : T → Matrix X (A × G) ℂ) (V : Matrix Y (A × H) ℂ)
    (hv : Vᴴ * V = 1) (hxy : Fintype.card X ≤ Fintype.card Y)
    (hr : (∑ i, M i * (M i)ᴴ).rank ≤ Fintype.card (A × H))
    (hg : ∀ i j, ∃ K : Matrix G G ℂ, (M i)ᴴ * M j = (1 : Matrix A A ℂ) ⊗ₖ K) :
    ∃ U : Matrix Y X ℂ, Uᴴ * U = 1 ∧
      ∀ i, ∃ B : Matrix H G ℂ, U * M i = V * ((1 : Matrix A A ℂ) ⊗ₖ B) := by
  classical
  choose K hK using hg
  rw [rank_output M K hK, Fintype.card_prod] at hr
  have hh : (blocks K).rank ≤ Fintype.card H :=
    Nat.le_of_mul_le_mul_left hr Fintype.card_pos
  have he := columns_gram M K hK
  obtain ⟨B, hB⟩ := realize_gram _ _ hh he
  let R := (1 : Matrix A A ℂ) ⊗ₖ B
  have hb : (V * R)ᴴ * (V * R) = (columns M)ᴴ * columns M := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]
    unfold R
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.one_mul, hB, he]
  obtain ⟨U, hU, h⟩ := embed _ _ hxy hb.symm
  refine ⟨U, hU, fun i ↦ ⟨B.submatrix id (fun g ↦ (i, g)), ?_⟩⟩
  ext y ⟨a, g⟩
  exact congrArg (fun L : Matrix Y (A × T × G) ℂ ↦ L y (a, i, g)) h

end Reliability.Decode

namespace OperatorQEC

open Reliability.Decode

variable {X Y Z A G H : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype G]

/-- Rank of the output on the code projector. Equivalently, the dimension
of the span of all images of the code under the Kraus operators. -/
noncomputable def outputRank (W : Matrix X (A × G) ℂ) (N : KrausFamily X Y) : ℕ :=
  (N.map (W * Wᴴ)).rank

variable {W : Matrix X (A × G) ℂ} {N : KrausFamily X Y}

theorem outputRank_le (W : Matrix X (A × G) ℂ) (N : KrausFamily X Y) :
    outputRank W N ≤ Fintype.card Y :=
  Matrix.rank_le_card_height _

omit [Fintype Y] in
theorem outputRank_eq (W : Matrix X (A × G) ℂ) (N : KrausFamily X Y) :
    outputRank W N = (∑ i, N.op i * W * (N.op i * W)ᴴ).rank := by
  simp only [outputRank, KrausFamily.map_apply, conjTranspose_mul, Matrix.mul_assoc]

variable [DecidableEq A]

omit [Fintype A] [Fintype G] in
theorem OQECCondition.images (h : OQECCondition W (Set.range N.op)) (i j : N.Index) :
    ∃ K : Matrix G G ℂ, (N.op i * W)ᴴ * (N.op j * W) = (1 : Matrix A A ℂ) ⊗ₖ K := by
  obtain ⟨K, hK⟩ := h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨K, by simpa only [conjTranspose_mul, Matrix.mul_assoc] using hK⟩

/-- The output rank of a correctable subsystem is a multiple of the
protected dimension. -/
theorem OQECCondition.dvd_outputRank (h : OQECCondition W (Set.range N.op)) :
    Fintype.card A ∣ outputRank W N := by
  choose K hK using h.images
  rw [outputRank_eq, rank_output (fun i ↦ N.op i * W) K hK]
  exact dvd_mul_right _ _

/-- Simultaneous factorization for the specified Kraus representation. -/
theorem OQECCondition.fit [DecidableEq Y] [Nonempty A] [Fintype Z] [Fintype H] [DecidableEq H]
    (h : OQECCondition W (Set.range N.op))
    {V : Matrix Z (A × H) ℂ} (hv : Vᴴ * V = 1) (hyz : Fintype.card Y ≤ Fintype.card Z)
    (hr : outputRank W N ≤ Fintype.card (A × H)) :
    ∃ U : Matrix Z Y ℂ, Uᴴ * U = 1 ∧
      ∀ i, ∃ B : Matrix H G ℂ, U * (N.op i * W) = V * ((1 : Matrix A A ℂ) ⊗ₖ B) := by
  rw [outputRank_eq] at hr
  exact Reliability.Decode.fit (fun i ↦ N.op i * W) V hv hyz hr h.images

end OperatorQEC
