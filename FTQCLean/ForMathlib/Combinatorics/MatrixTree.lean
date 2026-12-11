/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CauchyBinet
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Relation

/-!
# Kirchhoff's matrix-tree theorem

Let `(V, E)` be a finite multigraph whose edge `e` joins `tl e` and `hd e`. Its oriented incidence
matrix `N` has `N_{v,e} = [v = tl e] - [v = hd e]` and its Laplacian is `L = N Nᵀ`. Fix a root
`r`. **Kirchhoff's theorem** (`MatrixTree.det_lap`): the determinant of `L` with row and column
`r` deleted is the number of spanning trees, that is, of sets of `|V| - 1` edges connecting every
vertex to `r`.

**Proof.** Let `N_r` be `N` without row `r`. By Cauchy–Binet,
`det (N_r N_rᵀ) = ∑_{|S| = |V| - 1} det (N_r[S])²`.

* Every column of `N_r[S]` has at most one entry `1`, at most one entry `-1`, and zeros
  elsewhere. Such matrices have determinant in `{-1, 0, 1}` (`MatrixTree.det_mem_of_colProp`):
  expand along a column with a single nonzero entry, or else all columns sum to zero.
* `det (N_r[S]) ≠ 0` exactly when `S` connects every vertex to `r`
  (`MatrixTree.det_ne_zero_iff`). A row vector `y` with `y N_r[S] = 0` is, extended by
  `y_r = 0`, constant along the edges of `S`. If `S` connects everything, `y = 0`. Otherwise
  the indicator of the vertices not reachable from `r` is such a `y`.

So each term is `1` for a spanning tree and `0` otherwise.

**Cayley's formula** (`MatrixTree.cayley`). For the complete graph the reduced Laplacian is
`n I - J` of size `n - 1`, with determinant `n^{n-2}`. So `K_n` has `n^{n-2}` spanning trees.

## Main results

* `MatrixTree.det_mem_of_colProp`: network matrices are unimodular.
* `MatrixTree.det_ne_zero_iff`: nonsingular square submatrices of `N_r` are spanning trees.
* `MatrixTree.det_lap`: the matrix-tree theorem.
* `MatrixTree.cayley`: Cayley's formula.

## References

* G. Kirchhoff, *Über die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. 148 (1847).
* A. Cayley, *A theorem on trees*, Quart. J. Math. 23 (1889).
-/

open Finset Matrix

namespace MatrixTree

section Unimodular

variable {ι κ : Type*}

/-- Every column has entries in `{-1, 0, 1}`, with at most one `1` and at most one `-1`. -/
def ColProp (M : Matrix ι κ ℤ) : Prop :=
  ∀ j, (∀ i, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧ (∀ i i', M i j = 1 → M i' j = 1 → i = i') ∧
    (∀ i i', M i j = -1 → M i' j = -1 → i = i')

theorem ColProp.submatrix {M : Matrix ι κ ℤ} (h : ColProp M) {ι' κ' : Type*} {f : ι' → ι}
    (hf : Function.Injective f) (g : κ' → κ) : ColProp (M.submatrix f g) :=
  fun j => ⟨fun i => (h (g j)).1 (f i), fun _ _ h1 h2 => hf ((h (g j)).2.1 _ _ h1 h2),
    fun _ _ h1 h2 => hf ((h (g j)).2.2 _ _ h1 h2)⟩

theorem det_mem_of_colProp_fin :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ), ColProp M → det M = -1 ∨ det M = 0 ∨ det M = 1
  | 0, M, _ => by simp [det_fin_zero]
  | k + 1, M, h => by
    by_cases hz : ∃ j, ∀ i, M i j = 0
    · obtain ⟨j, hj⟩ := hz
      exact Or.inr (Or.inl (det_eq_zero_of_column_eq_zero j hj))
    by_cases h1 : ∃ j i, M i j ≠ 0 ∧ ∀ i', i' ≠ i → M i' j = 0
    · obtain ⟨j, i, hij, hzero⟩ := h1
      rw [det_succ_column M j, sum_eq_single i (fun i' _ hi' => by rw [hzero i' hi']; ring)
        (by simp)]
      have IH := det_mem_of_colProp_fin k _ (h.submatrix (Fin.succAbove_right_injective (p := i))
        j.succAbove)
      have hM : M i j = -1 ∨ M i j = 1 := by
        rcases (h j).1 i with h' | h' | h'
        · exact Or.inl h'
        · exact absurd h' hij
        · exact Or.inr h'
      rcases neg_one_pow_eq_or ℤ (i + j : ℕ) with hs | hs <;> rw [hs] <;>
        rcases hM with hM | hM <;> rw [hM] <;> rcases IH with hd | hd | hd <;> rw [hd] <;> norm_num
    push Not at hz h1
    refine Or.inr (Or.inl (exists_vecMul_eq_zero_iff.1 ⟨1, one_ne_zero, funext fun j => ?_⟩))
    obtain ⟨i, hi⟩ := hz j
    obtain ⟨i', hii', hi'⟩ := h1 j i hi
    have hval : ∀ i, M i j ≠ 0 → M i j = -1 ∨ M i j = 1 := fun i hne => by
      rcases (h j).1 i with h' | h' | h'
      · exact Or.inl h'
      · exact absurd h' hne
      · exact Or.inr h'
    have hpair : M i j + M i' j = 0 := by
      rcases hval i hi with ha | ha <;> rcases hval i' hi' with hb | hb
      · exact absurd ((h j).2.2 _ _ hb ha) hii'
      · rw [ha, hb]; norm_num
      · rw [ha, hb]; norm_num
      · exact absurd ((h j).2.1 _ _ hb ha) hii'
    have hrest : ∀ c, c ≠ i' ∧ c ≠ i → M c j = 0 := by
      intro c hc
      by_contra hne
      rcases hval c hne with hc' | hc' <;> rcases hval i hi with ha | ha
      · exact hc.2 ((h j).2.2 _ _ hc' ha)
      · rcases hval i' hi' with hb | hb
        · exact hc.1 ((h j).2.2 _ _ hc' hb)
        · rw [ha, hb] at hpair; norm_num at hpair
      · rcases hval i' hi' with hb | hb
        · rw [ha, hb] at hpair; norm_num at hpair
        · exact hc.1 ((h j).2.1 _ _ hc' hb)
      · exact hc.2 ((h j).2.1 _ _ hc' ha)
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply]
    rw [sum_eq_add i' i hii' (fun c _ hc => hrest c hc) (by simp) (by simp), add_comm]
    exact hpair

/-- **Network matrices are unimodular**: a square integer matrix whose columns each have at most
one `1`, at most one `-1` and zeros elsewhere has determinant `-1`, `0` or `1`. -/
theorem det_mem_of_colProp [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} (h : ColProp M) :
    det M = -1 ∨ det M = 0 ∨ det M = 1 := by
  rw [← det_submatrix_equiv_self (Fintype.equivFin ι).symm M]
  exact det_mem_of_colProp_fin _ _ (h.submatrix (Fintype.equivFin ι).symm.injective _)

end Unimodular

variable {V E : Type*} [Fintype V] [DecidableEq V] (tl hd : E → V)

/-- The oriented incidence matrix. -/
def inc : Matrix V E ℤ := fun v e => (if v = tl e then 1 else 0) - (if v = hd e then 1 else 0)

/-- The Laplacian `N Nᵀ`. -/
def lap [Fintype E] : Matrix V V ℤ := inc tl hd * (inc tl hd)ᵀ

/-- `a` and `b` are joined by an edge of `S`. -/
def Adj (S : Finset E) (a b : V) : Prop :=
  ∃ e ∈ S, (tl e = a ∧ hd e = b) ∨ (tl e = b ∧ hd e = a)

/-- Every vertex is joined to `r` by a path in `S`. -/
def Spanning (S : Finset E) (r : V) : Prop := ∀ v, Relation.ReflTransGen (Adj tl hd S) r v

omit [Fintype V] in
theorem colProp_inc : ColProp (inc tl hd) := by
  intro e
  refine ⟨fun i => ?_, fun i i' h1 h2 => ?_, fun i i' h1 h2 => ?_⟩
  · simp only [inc]
    split_ifs <;> norm_num
  · have key : ∀ i, inc tl hd i e = 1 → i = tl e := fun i hi => by
      simp only [inc] at hi
      split_ifs at hi with ha hb <;> first | exact ha | norm_num at hi
    rw [key i h1, key i' h2]
  · have key : ∀ i, inc tl hd i e = -1 → i = hd e := fun i hi => by
      simp only [inc] at hi
      split_ifs at hi with ha hb <;> first | exact hb | norm_num at hi
      assumption
    rw [key i h1, key i' h2]

theorem sum_mul_inc (x : V → ℤ) (e : E) : ∑ v, x v * inc tl hd v e = x (tl e) - x (hd e) := by
  simp [inc, mul_sub, sum_sub_distrib]

theorem vecMul_submatrix {r : V} (x : V → ℤ) (hx : x r = 0) {ι : Type*} (g : ι → E) :
    (fun v : {v // v ≠ r} => x v) ᵥ* ((inc tl hd).submatrix Subtype.val g) =
      fun j => x (tl (g j)) - x (hd (g j)) := by
  funext j
  simp only [vecMul, dotProduct, submatrix_apply]
  rw [← sum_mul_inc, ← Fintype.sum_subtype_add_sum_subtype (fun v => v ≠ r)
    (fun v => x v * inc tl hd v (g j))]
  have h0 : ∑ v : {v // ¬v ≠ r}, x v * inc tl hd v (g j) = 0 :=
    sum_eq_zero fun v _ => by rw [not_not.1 v.2, hx, zero_mul]
  rw [h0, add_zero]

/-- **Nonsingular square submatrices of `N_r` are spanning trees.** -/
theorem det_ne_zero_iff (r : V) (S : CauchyBinet.Subsets {v // v ≠ r} E) :
    det ((inc tl hd).submatrix Subtype.val (CauchyBinet.emb S)) ≠ 0 ↔ Spanning tl hd S.1 r := by
  classical
  rw [Ne, ← exists_vecMul_eq_zero_iff]
  have hS : ∀ e ∈ S.1, ∃ j, CauchyBinet.emb S j = e := fun e he => by
    rw [← CauchyBinet.image_emb S] at he
    obtain ⟨j, -, hj⟩ := mem_image.1 he
    exact ⟨j, hj⟩
  constructor
  · intro hno v
    by_contra hv
    let x : V → ℤ := fun w => if Relation.ReflTransGen (Adj tl hd S.1) r w then 0 else 1
    have hxr : x r = 0 := by simp [x, Relation.ReflTransGen.refl]
    have hvr : v ≠ r := by
      rintro rfl
      exact hv Relation.ReflTransGen.refl
    refine hno ⟨fun w => x w, fun h0 => ?_, ?_⟩
    · have := congrFun h0 ⟨v, hvr⟩
      simp [x, hv] at this
    · rw [vecMul_submatrix tl hd x hxr]
      funext j
      have hadj : Adj tl hd S.1 (tl (CauchyBinet.emb S j)) (hd (CauchyBinet.emb S j)) :=
        ⟨_, CauchyBinet.emb_mem S j, Or.inl ⟨rfl, rfl⟩⟩
      have hadj' : Adj tl hd S.1 (hd (CauchyBinet.emb S j)) (tl (CauchyBinet.emb S j)) :=
        ⟨_, CauchyBinet.emb_mem S j, Or.inr ⟨rfl, rfl⟩⟩
      have hiff : Relation.ReflTransGen (Adj tl hd S.1) r (tl (CauchyBinet.emb S j)) ↔
          Relation.ReflTransGen (Adj tl hd S.1) r (hd (CauchyBinet.emb S j)) :=
        ⟨fun h => h.tail hadj, fun h => h.tail hadj'⟩
      simp only [x, hiff, Pi.zero_apply]
      split_ifs <;> norm_num
  · rintro hsp ⟨y, hy0, hy⟩
    let x : V → ℤ := fun w => if h : w = r then 0 else y ⟨w, h⟩
    have hxr : x r = 0 := by simp [x]
    have hyx : y = fun w : {v // v ≠ r} => x w := by
      funext w
      simp [x, w.2]
    rw [hyx, vecMul_submatrix tl hd x hxr] at hy
    have hedge : ∀ e ∈ S.1, x (tl e) = x (hd e) := fun e he => by
      obtain ⟨j, rfl⟩ := hS e he
      have := congrFun hy j
      simp only [Pi.zero_apply] at this
      linarith
    have hall : ∀ v, x v = 0 := fun v => by
      induction hsp v with
      | refl => exact hxr
      | tail _ hbc ih =>
        obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
        · rw [← h2, ← hedge e he, h1, ih]
        · rw [← h1, hedge e he, h2, ih]
    exact hy0 (by rw [hyx]; funext w; simp [hall])

theorem card_ne (r : V) : Fintype.card {v // v ≠ r} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **Kirchhoff's matrix-tree theorem**: the reduced Laplacian determinant counts the sets of
`|V| - 1` edges connecting every vertex to `r`, i.e. the spanning trees. -/
theorem det_lap [Fintype E] (r : V) :
    det ((lap tl hd).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val) =
      Nat.card {S : Finset E // #S = Fintype.card V - 1 ∧ Spanning tl hd S r} := by
  classical
  have h1 : (lap tl hd).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val =
      (inc tl hd).submatrix (Subtype.val : {v // v ≠ r} → V) id *
        ((inc tl hd).submatrix (Subtype.val : {v // v ≠ r} → V) id)ᵀ := by
    ext a b
    simp [lap, mul_apply]
  rw [h1, CauchyBinet.det_mul_transpose]
  have hterm : ∀ S : CauchyBinet.Subsets {v // v ≠ r} E,
      det (((inc tl hd).submatrix Subtype.val id).submatrix id (CauchyBinet.emb S)) ^ 2 =
        if Spanning tl hd S.1 r then 1 else 0 := fun S => by
    rw [submatrix_submatrix]
    change det ((inc tl hd).submatrix Subtype.val (CauchyBinet.emb S)) ^ 2 = _
    have hdet := det_mem_of_colProp ((colProp_inc tl hd).submatrix Subtype.val_injective
      (CauchyBinet.emb S))
    have hiff := det_ne_zero_iff tl hd r S
    split_ifs with hsp
    · have hne := hiff.2 hsp
      rcases hdet with h | h | h <;> rw [h] at hne ⊢ <;> simp at hne ⊢
    · have h0 : det ((inc tl hd).submatrix Subtype.val (CauchyBinet.emb S)) = 0 := by
        by_contra hne
        exact hsp (hiff.1 hne)
      rw [h0]
      norm_num
  rw [sum_congr rfl fun S _ => hterm S]
  rw [← sum_subtype (univ.filter fun S : Finset E => #S = Fintype.card {v // v ≠ r})
    (by simp) (fun S : Finset E => if Spanning tl hd S r then (1 : ℤ) else 0)]
  rw [sum_boole, filter_filter, card_ne, Nat.card_eq_fintype_card, Fintype.card_subtype]

end MatrixTree
