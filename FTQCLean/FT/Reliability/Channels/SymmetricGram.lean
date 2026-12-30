/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import QICLean.Analysis.Order.FiniteKroneckerOrder
import QICLean.Algebra.Kronecker.PartialTranspose

/-!
# A decomposable certificate for the symmetrized Schwarz inequality

Consider a matrix J of cross products on two identical receivers. Its centered
version is bounded in both signs by the ordinary covariance. The lemma below
allows different local matrices at each site.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace Reliability.SymmetricGram

noncomputable section

/-- Two-sided comparison after subtracting K. The variables G and J play
the roles of an ordinary Gram matrix and a cross Gram matrix. -/
structure Bound {ι : Type*} (G J K : Matrix ι ι ℂ) : Prop where
  base : K.PosSemidef
  diff : (G - J).PosSemidef
  centered : (G + J - (K + K)).PosSemidef

variable {ι β : Type*} [Finite ι] [Finite β]

omit [Finite ι] in
theorem Bound.pos {G J K : Matrix ι ι ℂ} (h : Bound G J K) :
    (G + J).PosSemidef := by
  simpa only [sub_add_cancel] using h.centered.add (h.base.add h.base)

/-- All three matrices can be tensored. No sign hypothesis on J is needed. -/
theorem Bound.kron {G J K : Matrix ι ι ℂ} {D L M : Matrix β β ℂ}
    (h : Bound G J K) (f : Bound D L M) :
    Bound (G ⊗ₖ D) (J ⊗ₖ L) (K ⊗ₖ M) := by
  refine ⟨h.base.kronecker f.base,
    (kronecker_add_sub_posSemidef h.pos h.diff f.pos f.diff).2, ?_⟩
  have hh : (0 : ℂ) ≤ 1 / 2 := by rw [Complex.nonneg_iff]; norm_num
  have p := (((h.centered.kronecker f.pos).add (h.diff.kronecker f.diff)).smul hh).add
    (h.base.kronecker f.centered)
  convert p using 1
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    kroneckerMap_apply]
  ring

variable {n : ℕ}

/-- The two covariance inequalities, including the empty product. -/
theorem tensor (G J K : Fin n → Matrix ι ι ℂ) (h : ∀ i, Bound (G i) (J i) (K i)) :
    Bound (piKronecker G) (piKronecker J) (piKronecker K) := by
  induction n with
  | zero =>
    have hG := piKronecker_posSemidef (I := fun _ ↦ ι) G (fun i ↦ Fin.elim0 i)
    rw [show J = G from Subsingleton.elim _ _, show K = G from Subsingleton.elim _ _]
    exact ⟨hG, by rw [sub_self]; exact PosSemidef.zero, by rw [sub_self]; exact PosSemidef.zero⟩
  | succ n ih =>
    have t := (h 0).kron (ih (Fin.tail G) (Fin.tail J) (Fin.tail K) (fun i ↦ h i.succ))
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ ι)
    refine ⟨piKronecker_posSemidef K (fun i ↦ (h i).base), ?_, ?_⟩
    · rw [← posSemidef_submatrix_equiv (M := piKronecker G - piKronecker J) e, submatrix_sub]
      simpa only [e, Pi.sub_apply, piKronecker_submatrix_cons] using t.diff
    · rw [← posSemidef_submatrix_equiv
        (M := piKronecker G + piKronecker J - (piKronecker K + piKronecker K)) e,
        submatrix_sub, submatrix_add, submatrix_add]
      simpa only [e, Pi.sub_apply, Pi.add_apply, piKronecker_submatrix_cons] using t.centered

/-- The order on the tensor product before transposing all labels. -/
abbrev Op (L A : Type*) := Matrix (L × A) (L × A) ℂ

variable {L A : Type*}

/-- Regroup the label and channel indices of an ordered tensor product. -/
def grouped (G : Fin n → Op L A) : Op (Fin n → L) (Fin n → A) :=
  let p : (Fin n → L) × (Fin n → A) → Fin n → L × A := fun z i ↦ (z.1 i, z.2 i)
  (piKronecker (ι := fun _ ↦ L × A) (κ := fun _ ↦ L × A) G).submatrix p p

theorem transpose_grouped (G : Fin n → Op L A) :
    (grouped G).partialTransposeFst = grouped (fun i ↦ (G i).partialTransposeFst) := by
  ext i j
  rfl

variable [Finite L] [Finite A]

/-- At every block length the difference is the sum of a positive matrix
and the partial transpose of another positive matrix. -/
theorem decompose (G J K : Fin n → Op L A) (h : ∀ i, Bound (G i) (J i) (K i))
    (hs : ∀ i, (J i).partialTransposeFst = J i) :
    ∃ U V : Op (Fin n → L) (Fin n → A),
      U.PosSemidef ∧ V.PosSemidef ∧
        grouped G + (grouped G).partialTransposeFst - (grouped K + grouped K) =
          U + V.partialTransposeFst := by
  have ht := tensor G J K h
  let p : (Fin n → L) × (Fin n → A) → Fin n → L × A := fun z i ↦ (z.1 i, z.2 i)
  refine ⟨grouped G + grouped J - (grouped K + grouped K), grouped G - grouped J, ?_, ?_, ?_⟩
  · exact ht.centered.submatrix p
  · exact ht.diff.submatrix p
  · rw [partialTransposeFst_sub, transpose_grouped J, funext hs]
    abel

end

end Reliability.SymmetricGram
