/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.DiagonalFilter

/-!
# A reversible subspace of a contraction with large trace

If the trace guarantees k singular values at least s, there is an
isometric restriction to k dimensions and a contractive filter whose
composite is exactly s times the identity. This argument uses the
trace itself, before squaring, and retains the k−1 endpoint.
-/

open Finset
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} {s : ℝ}

omit [DecidableEq n] in
private theorem many_large_entries (x : n → ℝ) (hx : ∀ i, x i ≤ 1)
    (hk : k ≤ Fintype.card n) (hs : s ≤ 1)
    (h : Fintype.card n * s + ((k : ℝ) - 1) * (1 - s) ≤ ∑ i, x i) :
    ∃ e : Fin k ↪ n, ∀ j, s ≤ x (e j) := by
  let S := univ.filter fun i => s ≤ x i
  have ha : k ≤ S.card := by
    by_contra! he
    have hn : ∃ i, x i < s := by
      by_contra! he'
      simp [S, he'] at he
      exact he.not_ge hk
    obtain ⟨i, hi⟩ := hn
    have hu : ∑ j, x j < ∑ j, (s + (if s ≤ x j then 1 else 0) * (1 - s)) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
      · split_ifs <;> linarith [hx j]
      rw [ite_eq_right hi.not_ge, zero_mul, add_zero]
      exact hi
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sum_boole] at hu
    have hc : (S.card : ℝ) ≤ k - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast he
    exact hu.not_ge ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
      (sub_nonneg.mpr hs))).trans h)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card S by simpa using ha)
  exact ⟨e.trans (Function.Embedding.subtype _), fun j => (mem_filter.mp (e j).property).2⟩

private theorem column_bound {H : Matrix n n ℂ} {w : n → ℝ}
    (hh : Hᴴ * H = diagonal (fun i => (w i : ℂ))) (i : n) :
    (H i i).re ^ 2 ≤ w i := by
  have ht : ∑ j, Complex.normSq (H j i) = w i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← diagonal_apply_eq (fun j => (w j : ℂ)) i, ← hh, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by
      rw [conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj]
  refine le_trans ?_ ((single_le_sum (f := fun j => Complex.normSq (H j i))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)).trans_eq ht)
  rw [Complex.normSq_apply, sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- **Subspace filter.** The hypothesis is sharp for a diagonal
contraction with k−1 unit entries and all other entries equal to s. -/
theorem exists_subspace_filter {B : Matrix n n ℂ} (hB : Bᴴ * B ≤ 1)
    (hk : k ≤ Fintype.card n) (hs : 0 < s) (hs' : s ≤ 1)
    (htr : Fintype.card n * s + ((k : ℝ) - 1) * (1 - s) ≤ B.trace.re) :
    ∃ (E : Matrix n (Fin k) ℂ) (D : Matrix (Fin k) n ℂ),
      Eᴴ * E = 1 ∧ Dᴴ * D ≤ 1 ∧ D * (B * E) = (s : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  let h := (posSemidef_conjTranspose_mul_self B).isHermitian
  let U : Matrix n n ℂ := h.eigenvectorUnitary
  let w := h.eigenvalues
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have he : Uᴴ * (Bᴴ * B) * U = diagonal (fun i => (w i : ℂ)) := by
    have hdiag := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hdiag
    exact hdiag
  let H := Uᴴ * B * U
  have hh : Hᴴ * H = diagonal (fun i => (w i : ℂ)) := by
    unfold H
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← he]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hv, Matrix.one_mul]
  have hw (i : n) : w i ≤ 1 := by
    have hp := (le_iff.mp hB).conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, he, hu] at hp
    have h₀ := hp.diag_nonneg (i := i)
    have hh' : (w i : ℂ) ≤ 1 := by simpa using h₀
    exact_mod_cast hh'
  have hx (i : n) : (H i i).re ≤ 1 := by nlinarith [(column_bound hh i).trans (hw i)]
  have ht : ∑ i, (H i i).re = B.trace.re := by
    rw [← Complex.re_sum]
    change H.trace.re = _
    rw [show H = Uᴴ * B * U from rfl, trace_mul_cycle, hv, Matrix.one_mul]
  obtain ⟨e, hx'⟩ := many_large_entries (fun i => (H i i).re) hx hk hs' (htr.trans_eq ht.symm)
  let E := U.submatrix id e
  have hi : Eᴴ * E = 1 := by
    rw [show E = U.submatrix id e from rfl, conjTranspose_submatrix,
      ← submatrix_mul _ _ _ id _ Function.bijective_id, hu, submatrix_one_embedding]
  have hg : (B * E)ᴴ * (B * E) = diagonal (fun i => (w (e i) : ℂ)) := by
    have hh' : B * E = (B * U).submatrix id e := by
      rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    rw [hh', conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc, he,
      submatrix_diagonal _ _ e.injective]
    rfl
  obtain ⟨D, hd, hl⟩ := exists_diagonal_filter (w := w ∘ e) hg hs fun j =>
    (pow_le_pow_left₀ hs.le (hx' j) 2).trans (column_bound hh _)
  exact ⟨E, D, hi, hd, hl⟩

end Matrix
