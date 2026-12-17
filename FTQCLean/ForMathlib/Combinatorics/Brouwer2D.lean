/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SpernerLemma
import Mathlib.Topology.Sequences
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Brouwer's fixed point theorem for the triangle, via Sperner's lemma

Let `T = {(x, y) : x, y ≥ 0, x + y ≤ 1}` and `f : T → T` continuous. Then `f` has a fixed point.

*Proof.* Write `b p = (1 - x - y, x, y)` for the barycentric coordinates. Since both `b p` and
`b (f p)` sum to `1`, some coordinate `k` with `b p k > 0` satisfies `b (f p) k ≤ b p k`
(`Brouwer2D.exists_col`); colour `p` by such a `k`. On the grid of mesh `1 / N` this is a
Sperner colouring, so some small cell is rainbow (`SpernerLemma.exists_rainbow`): for every
colour `k` it has a vertex `v` with `b (f v) k ≤ b v k`. Extract a convergent subsequence of
cells by compactness; at the limit point `a`, continuity gives `b (f a) k ≤ b a k` for every
`k`, and equality of the sums forces `f a = a`.

* `Brouwer2D.brouwer`.

## References

* E. Sperner, *Neuer Beweis für die Invarianz der Dimensionszahl und des Gebietes* (1928).
* L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1911).
-/

open Set Filter Topology SpernerLemma

namespace Brouwer2D

/-- The triangle. -/
def T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- Barycentric coordinates. -/
def b (p : ℝ × ℝ) : Fin 3 → ℝ := ![1 - p.1 - p.2, p.1, p.2]

theorem isCompact_T : IsCompact T := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
  · have : T = {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ 1}) := rfl
    rw [this]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

theorem b_nonneg {p : ℝ × ℝ} (hp : p ∈ T) (k : Fin 3) : 0 ≤ b p k := by
  obtain ⟨h1, h2, h3⟩ := hp
  fin_cases k <;> simp [b] <;> linarith

theorem sum_b (p : ℝ × ℝ) : ∑ k, b p k = 1 := by
  simp [b, Fin.sum_univ_three]; ring

theorem continuous_b (k : Fin 3) : Continuous fun p : ℝ × ℝ => b p k := by
  fin_cases k <;> simp only [b] <;> fun_prop

variable {f : ℝ × ℝ → ℝ × ℝ}

/-- Some positive coordinate does not increase. -/
theorem exists_col (hmap : MapsTo f T T) {p : ℝ × ℝ} (hp : p ∈ T) :
    ∃ k, 0 < b p k ∧ b (f p) k ≤ b p k := by
  by_contra hcon
  push Not at hcon
  have hw : ∀ k, b p k ≤ b (f p) k := fun k => by
    rcases lt_or_ge 0 (b p k) with h | h
    · exact (hcon k h).le
    · exact h.trans (b_nonneg (hmap hp) k)
  obtain ⟨k, hk⟩ : ∃ k, 0 < b p k := by
    by_contra h
    push Not at h
    have := sum_b p
    rw [Fin.sum_univ_three] at this
    linarith [h 0, h 1, h 2]
  have := Finset.sum_lt_sum (fun k _ => hw k) ⟨k, Finset.mem_univ _, hcon k hk⟩
  rw [sum_b, sum_b] at this
  exact lt_irrefl _ this

open Classical in
/-- The colouring. -/
noncomputable def col (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Fin 3 :=
  if h : ∃ k, 0 < b p k ∧ b (f p) k ≤ b p k then h.choose else 0

theorem col_spec (hmap : MapsTo f T T) {p : ℝ × ℝ} (hp : p ∈ T) :
    0 < b p (col f p) ∧ b (f p) (col f p) ≤ b p (col f p) := by
  have h := exists_col hmap hp
  simp only [col, h, ↓reduceDIte]
  exact h.choose_spec

theorem grid_mem {N a c : ℕ} (hN : 0 < N) (h : a + c ≤ N) :
    ((a : ℝ) / N, (c : ℝ) / N) ∈ T := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by positivity, by positivity, ?_⟩
  rw [← add_div, div_le_one hN']
  exact_mod_cast h

theorem isSperner (hmap : MapsTo f T T) {N : ℕ} (hN : 0 < N) :
    IsSperner N fun ij => col f ((ij.1 : ℝ) / N, (ij.2 : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have spec := fun {a c : ℕ} (h : a + c ≤ N) => col_spec hmap (grid_mem hN h)
  refine ⟨fun i hi h2 => ?_, fun j hj h1 => ?_, fun i j hij h0 => ?_, ?_, ?_⟩
  · have := (spec (a := i) (c := 0) (by omega)).1
    rw [h2] at this; simp [b] at this
  · have := (spec (a := 0) (c := j) (by omega)).1
    rw [h1] at this; simp [b] at this
  · have := (spec (a := i) (c := j) hij.le).1
    rw [h0] at this
    simp only [b, Matrix.cons_val_zero] at this
    have e : (i : ℝ) / N + (j : ℝ) / N = 1 := by
      rw [← add_div, div_eq_one_iff_eq hN']; exact_mod_cast hij
    linarith
  · have := (spec (a := 0) (c := 0) (by omega)).1
    generalize col f (((0 : ℕ) : ℝ) / N, ((0 : ℕ) : ℝ) / N) = k at this ⊢
    fin_cases k <;> simp_all [b]
  · have := (spec (a := N) (c := 0) (by omega)).1
    generalize col f (((N : ℕ) : ℝ) / N, ((0 : ℕ) : ℝ) / N) = k at this ⊢
    fin_cases k <;> simp_all [b]

theorem rainbow_cover {x y z : Fin 3} (h : Rainbow x y z) (k : Fin 3) : k = x ∨ k = y ∨ k = z := by
  revert x y z k; unfold Rainbow; decide

/-- A rainbow cell provides, for every colour, a nearby vertex of that colour. -/
theorem exists_cell {n : ℕ} {c : ℕ × ℕ → Fin 3} (h : 0 < rainbowCount n c) :
    ∃ i j, i + j ≤ n ∧ ∀ k : Fin 3, ∃ a e, a + e ≤ n ∧ i ≤ a ∧ a ≤ i + 1 ∧ j ≤ e ∧ e ≤ j + 1 ∧
      c (a, e) = k := by
  unfold rainbowCount at h
  rcases Nat.eq_zero_or_pos (((P n).filter fun p =>
      Rainbow (c p) (c (p.1 + 1, p.2)) (c (p.1, p.2 + 1))).card) with h0 | h0
  · rw [h0, zero_add] at h
    obtain ⟨p, hp⟩ := Finset.card_pos.1 h
    rw [Finset.mem_filter, mem_Q] at hp
    refine ⟨p.1, p.2, by omega, fun k => ?_⟩
    rcases rainbow_cover hp.2 k with hk | hk | hk
    · exact ⟨p.1 + 1, p.2, by omega, by omega, le_rfl, le_rfl, by omega, hk.symm⟩
    · exact ⟨p.1, p.2 + 1, by omega, le_rfl, by omega, by omega, le_rfl, hk.symm⟩
    · exact ⟨p.1 + 1, p.2 + 1, by omega, by omega, le_rfl, by omega, le_rfl, hk.symm⟩
  · obtain ⟨p, hp⟩ := Finset.card_pos.1 h0
    rw [Finset.mem_filter, mem_P] at hp
    refine ⟨p.1, p.2, by omega, fun k => ?_⟩
    rcases rainbow_cover hp.2 k with hk | hk | hk
    · exact ⟨p.1, p.2, by omega, le_rfl, by omega, le_rfl, by omega, hk.symm⟩
    · exact ⟨p.1 + 1, p.2, by omega, by omega, le_rfl, le_rfl, by omega, hk.symm⟩
    · exact ⟨p.1, p.2 + 1, by omega, le_rfl, by omega, by omega, le_rfl, hk.symm⟩

/-- Approximate fixed points at every scale. -/
theorem approx (hmap : MapsTo f T T) (n : ℕ) :
    ∃ q ∈ T, ∀ k : Fin 3, ∃ v ∈ T, |v.1 - q.1| ≤ 1 / (n + 1) ∧ |v.2 - q.2| ≤ 1 / (n + 1) ∧
      b (f v) k ≤ b v k := by
  set N := n + 1
  have hN : 0 < N := n.succ_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, j, hij, hk⟩ := exists_cell (exists_rainbow N _ (isSperner hmap hN))
  refine ⟨((i : ℝ) / N, (j : ℝ) / N), grid_mem hN hij, fun k => ?_⟩
  obtain ⟨a, e, hae, h1, h2, h3, h4, hc⟩ := hk k
  have hcast : ((N : ℕ) : ℝ) = (n : ℝ) + 1 := by simp [N]
  refine ⟨((a : ℝ) / N, (e : ℝ) / N), grid_mem hN hae, ?_, ?_, ?_⟩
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
  · have := (col_spec hmap (grid_mem hN hae)).2
    rw [← hc]
    exact this

/-- **Brouwer's fixed point theorem** for the triangle. -/
theorem brouwer (hf : ContinuousOn f T) (hmap : MapsTo f T T) : ∃ p ∈ T, f p = p := by
  choose q hqT v hvT hv1 hv2 hvk using approx hmap
  obtain ⟨a, haT, φ, hφ, hlim⟩ := isCompact_T.tendsto_subseq hqT
  have hε : Tendsto (fun n => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hvlim : ∀ k, Tendsto (fun n => v (φ n) k) atTop (𝓝 a) := fun k => by
    rw [Prod.tendsto_iff] at hlim ⊢
    obtain ⟨l1, l2⟩ := hlim
    constructor
    · have hd : Tendsto (fun n => (v (φ n) k).1 - (q (φ n)).1) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hv1 (φ n) k) hε
      simpa using hd.add l1
    · have hd : Tendsto (fun n => (v (φ n) k).2 - (q (φ n)).2) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => hv2 (φ n) k) hε
      simpa using hd.add l2
  have hle : ∀ k, b (f a) k ≤ b a k := fun k => by
    have hfv : Tendsto (fun n => f (v (φ n) k)) atTop (𝓝 (f a)) :=
      (hf a haT).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hvlim k, Eventually.of_forall fun n => hvT _ _⟩)
    have h1 := ((continuous_b k).tendsto _).comp hfv
    have h2 := ((continuous_b k).tendsto _).comp (hvlim k)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hvk (φ n) k
  have e0 := hle 0
  have e1 := hle 1
  have e2 := hle 2
  simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2
  exact ⟨a, haT, Prod.ext (by linarith) (by linarith)⟩

end Brouwer2D
