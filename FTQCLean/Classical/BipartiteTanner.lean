/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ZemorDecoder
import Mathlib.Analysis.Real.Sqrt

/-!
# Tanner codes on bipartite expanders

The Tanner code of a bipartite graph `(f : E → X, g : E → Y)` with local codes `C_X x` and `C_Y y`
consists of the words on the edges whose local views at every vertex are local codewords; it is
the code Zémor's decoder (`Bipartite.zemor_correct`) decodes.

* `Bipartite.tannerCode`: the code, as a subspace of `K^E`.
* `Bipartite.le_hammingNorm_tanner`: if all local codes have distance at least `δ` and the graph
  is a `λ`-spectral expander, every nonzero codeword has weight at least
  `δ (δ - λ) |X| |Y| / |E|`. For a `d`-regular graph with `n` vertices on each side this is
  `n δ (δ - λ) / d`, a constant fraction of the `n d` edges.

The proof: a nonzero codeword touching `S ⊆ X` and `T ⊆ Y` has weight at least `δ |S|` and
`δ |T|`, hence at least `δ √(|S| |T|)`, and at most `e(S, T) ≤ D |S| |T| + λ √(|S| |T|)` by the
mixing lemma (`D = |E| / (|X| |Y|)`); so `√(|S| |T|) ≥ (δ - λ) / D`.

## References

* G. Zémor, *On expander codes*, IEEE Trans. Inf. Theory 47 (2001) 835–837.
* A. Barg and G. Zémor, *Error exponents of expander codes*, IEEE Trans. Inf. Theory 48 (2002).
-/

open Finset

namespace Bipartite

variable {E X Y : Type*} [Fintype E] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {K : Type*} [Field K]

omit [Fintype E] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The Tanner code: words whose local views are local codewords on both sides. -/
def tannerCode (f : E → X) (g : E → Y) (CX : ∀ x, LinearCode K {e // f e = x})
    (CY : ∀ y, LinearCode K {e // g e = y}) : LinearCode K E where
  carrier := {w | (∀ x, view f w x ∈ CX x) ∧ ∀ y, view g w y ∈ CY y}
  add_mem' hv hw :=
    ⟨fun x => (CX x).add_mem (hv.1 x) (hw.1 x), fun y => (CY y).add_mem (hv.2 y) (hw.2 y)⟩
  zero_mem' := ⟨fun x => (CX x).zero_mem, fun y => (CY y).zero_mem⟩
  smul_mem' a _ hw := ⟨fun x => (CX x).smul_mem a (hw.1 x), fun y => (CY y).smul_mem a (hw.2 y)⟩

variable [DecidableEq K]

omit [Fintype Y] [DecidableEq Y] in
/-- Every vertex whose local view is a nonzero local codeword contributes at least `δ` to the
weight: `δ |supp| ≤ |w|`. -/
theorem mul_card_supp_le {f : E → X} {C : ∀ x, LinearCode K {e // f e = x}} {δ : ℕ}
    (hC : ∀ x, ∀ y ∈ C x, y ≠ 0 → δ ≤ hammingNorm y) {w : E → K}
    (hw : ∀ x, view f w x ∈ C x) : δ * (supp f w).card ≤ hammingNorm w := by
  rw [← sum_hammingNorm_view f w]
  calc δ * (supp f w).card = ∑ _x ∈ supp f w, δ := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ supp f w, hammingNorm (view f w x) := Finset.sum_le_sum fun x hx => by
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hC x _ (hw x) hx
    _ ≤ ∑ x, hammingNorm (view f w x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- Every nonzero entry of `w` is an edge between the two supports. -/
theorem hammingNorm_le_edges (f : E → X) (g : E → Y) (w : E → K) :
    hammingNorm w ≤ #{e | f e ∈ supp f w ∧ g e ∈ supp g w} := by
  unfold hammingNorm
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact ⟨mem_supp_of_ne he, mem_supp_of_ne he⟩

/-- **Distance of bipartite Tanner codes** (Zémor): every nonzero codeword has weight at least
`δ (δ - λ) |X| |Y| / |E|`. -/
theorem le_hammingNorm_tanner [Nonempty X] [Nonempty Y] {f : E → X} {g : E → Y} {dX dY : ℕ}
    (hf : IsRegular f dX) (hg : IsRegular g dY) {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : IsSpectral f g lam) {δ : ℕ} {CX : ∀ x, LinearCode K {e // f e = x}}
    {CY : ∀ y, LinearCode K {e // g e = y}}
    (hCX : ∀ x, ∀ y ∈ CX x, y ≠ 0 → δ ≤ hammingNorm y)
    (hCY : ∀ y, ∀ z ∈ CY y, z ≠ 0 → δ ≤ hammingNorm z) {w : E → K}
    (hw : w ∈ tannerCode f g CX CY) (hw0 : w ≠ 0) :
    δ * (δ - lam) * (Fintype.card X * Fintype.card Y) / Fintype.card E ≤ hammingNorm w := by
  set S := supp f w
  set T := supp g w
  have hS0 : S.Nonempty := by
    obtain ⟨e, he⟩ := Function.ne_iff.1 hw0
    exact ⟨f e, mem_supp_of_ne he⟩
  have hT0 : T.Nonempty := by
    obtain ⟨e, he⟩ := Function.ne_iff.1 hw0
    exact ⟨g e, mem_supp_of_ne he⟩
  have h1 : (δ : ℝ) * S.card ≤ hammingNorm w := by exact_mod_cast mul_card_supp_le hCX hw.1
  have h2 : (δ : ℝ) * T.card ≤ hammingNorm w := by exact_mod_cast mul_card_supp_le hCY hw.2
  have h3 : (hammingNorm w : ℝ) ≤ #{e | f e ∈ S ∧ g e ∈ T} := by
    exact_mod_cast hammingNorm_le_edges f g w
  have hmix := mixing hf hg hG S T
  set W : ℝ := (hammingNorm w : ℝ)
  set s : ℝ := (S.card : ℝ)
  set t : ℝ := (T.card : ℝ)
  set m : ℝ := (#{e | f e ∈ S ∧ g e ∈ T} : ℝ)
  set nE : ℝ := ((Fintype.card E : ℕ) : ℝ)
  set N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y
  have hs : 1 ≤ s := by simp only [s]; exact_mod_cast hS0.card_pos
  have ht : 1 ≤ t := by simp only [t]; exact_mod_cast hT0.card_pos
  have hN : 0 < N := by
    have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    positivity
  have hnE : 0 < nE := by
    have := card_eq_of_isRegular hf
    obtain ⟨e, -⟩ := Function.ne_iff.1 hw0
    have : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e⟩
    simp only [nE]; exact_mod_cast this
  set D : ℝ := nE / N
  have hD : 0 < D := div_pos hnE hN
  -- `r = √(s t)`
  set r : ℝ := Real.sqrt (s * t)
  have hr2 : r ^ 2 = s * t := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  -- `m ≤ D r² + λ r`
  have hm : m - D * r ^ 2 ≤ lam * r := by
    have : (m - D * r ^ 2) ^ 2 ≤ (lam * r) ^ 2 := by
      calc (m - D * r ^ 2) ^ 2 = (m - nE * s * t / N) ^ 2 := by
            rw [hr2]; simp only [D]; ring
        _ ≤ lam ^ 2 * s * t := hmix
        _ = (lam * r) ^ 2 := by rw [mul_pow, hr2]; ring
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  -- `δ r ≤ W`
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hδr : δ * r ≤ W := by
    have : (δ * r) ^ 2 ≤ W ^ 2 := by
      rw [mul_pow, hr2]
      calc (δ : ℝ) ^ 2 * (s * t) = (δ * s) * (δ * t) := by ring
        _ ≤ W * W := mul_le_mul h1 h2 (by positivity) hW0
        _ = W ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' this hW0).2
  -- hence `δ - λ ≤ D r`
  have hkey : (δ : ℝ) - lam ≤ D * r := by
    have : δ * r ≤ D * r ^ 2 + lam * r := by linarith
    have : (δ - lam) * r ≤ (D * r) * r := by nlinarith
    exact le_of_mul_le_mul_right this hr0
  -- conclude
  have hgoal : δ * (δ - lam) * N / nE = δ * (δ - lam) / D := by
    simp only [D]; field_simp
  change δ * (δ - lam) * N / nE ≤ W
  rw [hgoal, div_le_iff₀ hD]
  calc (δ : ℝ) * (δ - lam) ≤ δ * (D * r) := mul_le_mul_of_nonneg_left hkey hδ0
    _ = (δ * r) * D := by ring
    _ ≤ W * D := mul_le_mul_of_nonneg_right hδr hD.le

end Bipartite
