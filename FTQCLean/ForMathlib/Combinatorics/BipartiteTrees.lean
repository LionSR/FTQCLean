/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MatrixTree

/-!
# Spanning trees of complete bipartite graphs

**Theorem** (`MatrixTree.card_spanning_bipartite`, Scoins 1962). The complete bipartite graph
`K_{m,n}` has `m^{n-1} n^{m-1}` spanning trees.

We orient each edge `(a, b) ∈ Fin m × Fin n` from `a` on the left to `b` on the right. We
count the edge sets of size `m + n - 1` that connect every vertex to a fixed left vertex `a₀`,
which are exactly the spanning trees. By Kirchhoff's matrix-tree theorem
(`MatrixTree.det_lap`) this count is the reduced Laplacian determinant. In block form the
reduced Laplacian is `[[n I_{m-1}, -J], [-J, m I_n]]`. Its Schur complement
`m I_n - ((m-1)/n) J_n` has determinant `m^{n-1}`, by the matrix determinant lemma.

## References

* H. I. Scoins, *The number of trees with nodes of alternate parity*, Proc. Cambridge Philos.
  Soc. 58 (1962).
-/

open Finset Matrix

namespace MatrixTree

variable {m n : ℕ}

/-- Left endpoint of an edge of `K_{m,n}`. -/
abbrev tlB : Fin m × Fin n → Fin m ⊕ Fin n := fun e => Sum.inl e.1
/-- Right endpoint of an edge of `K_{m,n}`. -/
abbrev hdB : Fin m × Fin n → Fin m ⊕ Fin n := fun e => Sum.inr e.2

theorem lap_ll (a a' : Fin m) :
    lap (tlB (n := n)) hdB (Sum.inl a) (Sum.inl a') = if a = a' then (n : ℤ) else 0 := by
  simp [lap, Matrix.mul_apply, inc, Fintype.sum_prod_type]
  split_ifs <;> simp_all
theorem lap_lr (a : Fin m) (b : Fin n) : lap (tlB (n := n)) hdB (Sum.inl a) (Sum.inr b) = -1 := by
  simp [lap, Matrix.mul_apply, inc, Fintype.sum_prod_type]
theorem lap_rl (a : Fin m) (b : Fin n) : lap (tlB (n := n)) hdB (Sum.inr b) (Sum.inl a) = -1 := by
  simp [lap, Matrix.mul_apply, inc, Fintype.sum_prod_type]
theorem lap_rr (b b' : Fin n) :
    lap (tlB (m := m)) hdB (Sum.inr b) (Sum.inr b') = if b = b' then (m : ℤ) else 0 := by
  simp [lap, Matrix.mul_apply, inc, Fintype.sum_prod_type]
  split_ifs <;> simp_all

/-- Splitting the non-root vertices into the two sides. -/
def splitB (a₀ : Fin m) :
    {a : Fin m // a ≠ a₀} ⊕ Fin n ≃ {v : Fin m ⊕ Fin n // v ≠ Sum.inl a₀} where
  toFun
    | Sum.inl a => ⟨Sum.inl a.val, fun h => a.property (Sum.inl_injective h)⟩
    | Sum.inr b => ⟨Sum.inr b, Sum.inr_ne_inl⟩
  invFun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, fun h' => h (by rw [h'])⟩
    | ⟨Sum.inr b, _⟩ => Sum.inr b
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> rfl

/-- The reduced Laplacian determinant of `K_{m,n}`. -/
theorem det_reduced_bipartite (a₀ : Fin m) (hn : 0 < n) :
    det ((lap (tlB (m := m) (n := n)) hdB).submatrix
      (Subtype.val : {v // v ≠ Sum.inl a₀} → Fin m ⊕ Fin n) Subtype.val) =
      (m : ℤ) ^ (n - 1) * (n : ℤ) ^ (m - 1) := by
  set M := (lap (tlB (m := m) (n := n)) hdB).submatrix
      (Subtype.val : {v // v ≠ Sum.inl a₀} → Fin m ⊕ Fin n) Subtype.val
  rw [← det_submatrix_equiv_self (splitB a₀) M]
  have hM : M.submatrix (splitB a₀) (splitB a₀) =
      fromBlocks (of fun a a' : {a : Fin m // a ≠ a₀} => if a = a' then (n : ℤ) else 0)
        (of fun _ _ => -1) (of fun _ _ => -1)
        (of fun b b' : Fin n => if b = b' then (m : ℤ) else 0) := by
    ext (a | b) (a' | b')
    · simp [M, splitB, lap_ll, Subtype.ext_iff]
    · simp [M, splitB, lap_lr]
    · simp [M, splitB, lap_rl]
    · simp [M, splitB, lap_rr]
  rw [hM]
  apply Int.cast_injective (α := ℚ)
  have hdet := (Int.castRingHom ℚ).map_det (fromBlocks
    (of fun a a' : {a : Fin m // a ≠ a₀} => if a = a' then (n : ℤ) else 0)
    (of fun _ _ => -1) (of fun _ _ => -1) (of fun b b' : Fin n => if b = b' then (m : ℤ) else 0))
  simp only [eq_intCast] at hdet
  rw [hdet, RingHom.mapMatrix_apply, fromBlocks_map]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  set Aq : Matrix {a : Fin m // a ≠ a₀} {a : Fin m // a ≠ a₀} ℚ := (n : ℚ) • 1
  have hA : (of fun a a' : {a : Fin m // a ≠ a₀} => if a = a' then (n : ℤ) else 0).map
      (Int.castRingHom ℚ) = Aq := by
    ext a a'
    by_cases h : a = a' <;> simp [Aq, h]
  rw [hA]
  let _ : Invertible Aq :=
    ⟨(1 / (n : ℚ)) • 1, by simp [Aq, smul_smul, hn'], by simp [Aq, smul_smul, hn']⟩
  rw [det_fromBlocks₁₁]
  have hinv : ⅟Aq = (1 / (n : ℚ)) • 1 := rfl
  rw [hinv]
  have hm : 0 < m := Fin.pos a₀
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcard : Fintype.card {a : Fin m // a ≠ a₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  set Dq := (of fun b b' : Fin n => if b = b' then (m : ℤ) else 0).map (Int.castRingHom ℚ)
  set Cq := ((of fun _ _ => (-1 : ℤ)) : Matrix (Fin n) {a : Fin m // a ≠ a₀} ℤ).map
    (Int.castRingHom ℚ)
  set Bq := ((of fun _ _ => (-1 : ℤ)) : Matrix {a : Fin m // a ≠ a₀} (Fin n) ℤ).map
    (Int.castRingHom ℚ)
  have hS : Dq - Cq * ((1 / (n : ℚ)) •
      (1 : Matrix {a : Fin m // a ≠ a₀} {a : Fin m // a ≠ a₀} ℚ)) * Bq =
      (m : ℚ) • (1 + replicateCol Unit (fun _ : Fin n => -(((m : ℚ) - 1) / (n * m))) *
        replicateRow Unit (fun _ : Fin n => (1 : ℚ))) := by
    ext b b'
    simp only [Dq, Cq, Bq, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.add_apply, replicateCol_apply, replicateRow_apply]
    simp only [Int.coe_castRingHom, map_apply, of_apply, Int.cast_ite, Int.cast_natCast,
      Int.cast_zero, ne_eq, Int.reduceNeg, Int.cast_neg, Int.cast_one, one_div, smul_eq_mul,
      mul_ite, mul_one, mul_zero, neg_mul, one_mul, sum_ite_eq', mem_univ, ↓reduceIte, mul_neg,
      neg_neg, sum_const, card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, nsmul_eq_mul, univ_unique, PUnit.default_eq_unit,
      card_singleton, one_smul]
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    split_ifs <;> field_simp <;> ring
  rw [hS, det_smul, det_smul, det_one, det_one_add_replicateCol_mul_replicateRow]
  simp only [hcard, dotProduct, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [add_tsub_cancel_right, pow_succ]
  push_cast
  field_simp
  ring

/-- **Scoins' formula**: `K_{m,n}` has `m^{n-1} n^{m-1}` spanning trees, counted as edge sets of
size `m + n - 1` connecting every vertex to a fixed vertex. -/
theorem card_spanning_bipartite (a₀ : Fin m) (hn : 0 < n) :
    Nat.card {S : Finset (Fin m × Fin n) //
      #S = m + n - 1 ∧ Spanning (tlB (m := m) (n := n)) hdB S (Sum.inl a₀)} =
      m ^ (n - 1) * n ^ (m - 1) := by
  have h := det_lap (tlB (m := m) (n := n)) hdB (Sum.inl a₀)
  rw [det_reduced_bipartite a₀ hn, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h.symm

end MatrixTree
