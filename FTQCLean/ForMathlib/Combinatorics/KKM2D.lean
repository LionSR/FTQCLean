/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Brouwer2D

/-!
# The Knaster–Kuratowski–Mazurkiewicz lemma for the triangle

Let `C₀, C₁, C₂` be closed subsets of the plane such that every point `p` of the triangle `T`
lies in some `C k` with `b p k > 0` (the face spanned by any set of vertices is covered by the
corresponding sets). Then `C₀ ∩ C₁ ∩ C₂` meets `T`.

* `KKM2D.isSperner_of_col`: any colouring of `T` that colours `p` by a positive barycentric
  coordinate induces a Sperner colouring of every grid.
* `KKM2D.approx`: hence at every scale some grid cell has, for every colour, a nearby vertex of
  that colour.
* `KKM2D.kkm`: the KKM lemma, by compactness and closedness.

## References

* B. Knaster, C. Kuratowski and S. Mazurkiewicz, *Ein Beweis des Fixpunktsatzes für
  n-dimensionale Simplexe*, Fund. Math. 14 (1929).
-/

open Set Filter Topology SpernerLemma Brouwer2D

namespace KKM2D

/-- A colouring by positive barycentric coordinates is Sperner on every grid. -/
theorem isSperner_of_col {col : ℝ × ℝ → Fin 3} (hcol : ∀ p ∈ T, 0 < b p (col p)) {N : ℕ}
    (hN : 0 < N) : IsSperner N fun ij => col ((ij.1 : ℝ) / N, (ij.2 : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have spec := fun {a c : ℕ} (h : a + c ≤ N) => hcol _ (grid_mem hN h)
  refine ⟨fun i hi h2 => ?_, fun j hj h1 => ?_, fun i j hij h0 => ?_, ?_, ?_⟩
  · have := spec (a := i) (c := 0) (by omega)
    rw [h2] at this; simp [b] at this
  · have := spec (a := 0) (c := j) (by omega)
    rw [h1] at this; simp [b] at this
  · have := spec (a := i) (c := j) hij.le
    rw [h0] at this
    simp only [b, Matrix.cons_val_zero] at this
    have e : (i : ℝ) / N + (j : ℝ) / N = 1 := by
      rw [← add_div, div_eq_one_iff_eq hN']; exact_mod_cast hij
    linarith
  · have := spec (a := 0) (c := 0) (by omega)
    generalize col (((0 : ℕ) : ℝ) / N, ((0 : ℕ) : ℝ) / N) = k at this ⊢
    fin_cases k <;> simp_all [b]
  · have := spec (a := N) (c := 0) (by omega)
    generalize col (((N : ℕ) : ℝ) / N, ((0 : ℕ) : ℝ) / N) = k at this ⊢
    fin_cases k <;> simp_all [b]

/-- Rainbow cells at every scale. -/
theorem approx {col : ℝ × ℝ → Fin 3} (hcol : ∀ p ∈ T, 0 < b p (col p)) (n : ℕ) :
    ∃ q ∈ T, ∀ k : Fin 3, ∃ v ∈ T, |v.1 - q.1| ≤ 1 / (n + 1) ∧ |v.2 - q.2| ≤ 1 / (n + 1) ∧
      col v = k := by
  set N := n + 1
  have hN : 0 < N := n.succ_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, j, hij, hk⟩ := exists_cell (exists_rainbow N _ (isSperner_of_col hcol hN))
  refine ⟨((i : ℝ) / N, (j : ℝ) / N), grid_mem hN hij, fun k => ?_⟩
  obtain ⟨a, e, hae, h1, h2, h3, h4, hc⟩ := hk k
  have hcast : ((N : ℕ) : ℝ) = (n : ℝ) + 1 := by simp [N]
  refine ⟨((a : ℝ) / N, (e : ℝ) / N), grid_mem hN hae, ?_, ?_, hc⟩
  · rw [← sub_div, abs_div, abs_of_pos hN', hcast, div_le_div_iff_of_pos_right (by positivity),
      abs_le]
    constructor
    · have := (Nat.cast_le (α := ℝ)).2 h1; linarith
    · have := (Nat.cast_le (α := ℝ)).2 h2; push_cast at this ⊢; linarith
  · rw [← sub_div, abs_div, abs_of_pos hN', hcast, div_le_div_iff_of_pos_right (by positivity),
      abs_le]
    constructor
    · have := (Nat.cast_le (α := ℝ)).2 h3; linarith
    · have := (Nat.cast_le (α := ℝ)).2 h4; push_cast at this ⊢; linarith

/-- **The KKM lemma** for the triangle. -/
theorem kkm {C : Fin 3 → Set (ℝ × ℝ)} (hC : ∀ k, IsClosed (C k))
    (hcov : ∀ p ∈ T, ∃ k, 0 < b p k ∧ p ∈ C k) : ∃ p ∈ T, ∀ k, p ∈ C k := by
  classical
  set col : ℝ × ℝ → Fin 3 := fun p => if h : ∃ k, 0 < b p k ∧ p ∈ C k then h.choose else 0
  have hspec : ∀ p ∈ T, 0 < b p (col p) ∧ p ∈ C (col p) := fun p hp => by
    have h := hcov p hp
    simp only [col, h, ↓reduceDIte]
    exact h.choose_spec
  choose q hqT v hvT hv1 hv2 hvk using approx (fun p hp => (hspec p hp).1)
  obtain ⟨a, haT, φ, hφ, hlim⟩ := isCompact_T.tendsto_subseq hqT
  have hε : Tendsto (fun n => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨a, haT, fun k => ?_⟩
  have hvlim : Tendsto (fun n => v (φ n) k) atTop (𝓝 a) := by
    rw [Prod.tendsto_iff] at hlim ⊢
    obtain ⟨l1, l2⟩ := hlim
    constructor
    · have hd : Tendsto (fun n => (v (φ n) k).1 - (q (φ n)).1) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hv1 (φ n) k) hε
      simpa using hd.add l1
    · have hd : Tendsto (fun n => (v (φ n) k).2 - (q (φ n)).2) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hv2 (φ n) k) hε
      simpa using hd.add l2
  refine (hC k).mem_of_tendsto hvlim (Eventually.of_forall fun n => ?_)
  have := (hspec _ (hvT (φ n) k)).2
  rwa [hvk] at this

end KKM2D
