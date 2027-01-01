/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Lift
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# A short piece of a walk with many noise points

A closed walk on the infinite lattice that visits many noise points may visit the same point of the
torus twice. A piece that is shorter than the torus does not have this problem.

* `Crowded`: there are a start on the torus and `m` steps such that at least `m / (2 α)` of the
  positions are different noise points.
* `crowded_of_walk`: **a closed walk with `n` different noise points, `length ≤ α (n - 1)` and
  `m ≤ α (n - 1)` has such a piece.**
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- A step in space-time: at most `1` in time and at most `2` in every coordinate. There are
`3 · 5^d` steps. -/
abbrev Stp (d : ℕ) := Fin 3 × (Fin d → Fin 5)

/-- The change of the time. -/
def Stp.time (s : Stp d) : ℤ := (s.1 : ℤ) - 1

/-- The change of the position. -/
def Stp.space (s : Stp d) (i : Fin d) : ℤ := (s.2 i : ℤ) - 2

/-- The position after `j` steps, on the torus. -/
def pos {m : ℕ} (z : ℕ × Vertex d L) (δ : Fin m → Stp d) (j : ℕ) : ℕ × Vertex d L :=
  ((z.1 + ∑ l ∈ range j, if h : l < m then (δ ⟨l, h⟩).time else 0).toNat,
    z.2 + proj L fun i => ∑ l ∈ range j, if h : l < m then (δ ⟨l, h⟩).space i else 0)

/-- A piece of a walk with `m` steps and at least `m / (2 α)` different noise points, that starts
  at a
noise point. -/
def Crowded (S : ℕ → Set (Vertex d L)) (α m : ℕ) : Prop :=
  ∃ (z : ℕ × Vertex d L) (δ : Fin m → Stp d) (J : Finset (Fin m)), z.2 ∈ S z.1 ∧ m ≤ 2 * α * #J ∧
    Set.InjOn (fun j : Fin m => pos z δ j) J ∧ ∀ j ∈ J, (pos z δ j).2 ∈ S (pos z δ j).1

theorem exists_stp {a b : ℕ × (Fin d → ℤ)} (h : a = b ∨ (nearGraph d).Adj a b) :
    ∃ s : Stp d, s.time = (b.1 : ℤ) - a.1 ∧ ∀ i, s.space i = b.2 i - a.2 i := by
  have h1 : (-1 ≤ (b.1 : ℤ) - a.1 ∧ (b.1 : ℤ) - a.1 ≤ 1) ∧
      ∀ i, -2 ≤ b.2 i - a.2 i ∧ b.2 i - a.2 i ≤ 2 := by
    rcases h with rfl | ⟨-, h2, h3⟩
    · simp
    · refine ⟨by omega, fun i => ?_⟩
      have := abs_le.1 (h3 i)
      omega
  refine ⟨(⟨((b.1 : ℤ) - a.1 + 1).toNat, by omega⟩,
    fun i => ⟨(b.2 i - a.2 i + 2).toNat, by have := h1.2 i; omega⟩), ?_, fun i => ?_⟩
  · simp only [Stp.time]
    omega
  · have := h1.2 i
    simp only [Stp.space]
    omega

theorem getVert_next {a b : ℕ × (Fin d → ℤ)} (w : (nearGraph d).Walk a b) (n : ℕ) :
    w.getVert n = w.getVert (n + 1) ∨ (nearGraph d).Adj (w.getVert n) (w.getVert (n + 1)) := by
  by_cases h : n < w.length
  · exact .inr (w.adj_getVert_succ h)
  · rw [w.getVert_of_length_le (by omega), w.getVert_of_length_le (by omega)]
    exact .inl rfl

theorem abs_getVert_sub_le {a b : ℕ × (Fin d → ℤ)} (w : (nearGraph d).Walk a b) (n k : ℕ)
    (i : Fin d) : |(w.getVert (n + k)).2 i - (w.getVert n).2 i| ≤ 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : |(w.getVert (n + (k + 1))).2 i - (w.getVert (n + k)).2 i| ≤ 2 := by
      rcases getVert_next w (n + k) with h | h
      · rw [← add_assoc, ← h]; simp
      · rw [abs_sub_comm]; exact h.2.2 i
    have := abs_sub_le ((w.getVert (n + (k + 1))).2 i) ((w.getVert (n + k)).2 i)
      ((w.getVert n).2 i)
    push_cast
    linarith

/-- **A piece with many noise points.** -/
theorem crowded_of_walk {S : ℕ → Set (Vertex d L)} {α m : ℕ} (hα : 0 < α) (hm : 0 < m) (hL : 2 *
  m ≤ L)
    {a : ℕ × (Fin d → ℤ)} (w : (nearGraph d).Walk a a) {F : Finset (ℕ × (Fin d → ℤ))}
    (hF : ∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ S p.1) (hmw : m + α ≤ α * #F)
    (hw : w.length + α ≤ α * #F) : Crowded S α m := by
  classical
  choose! f hf hfw using fun p (hp : p ∈ F) =>
    SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hF p hp).1
  -- a block with many noise points
  obtain ⟨q, hq⟩ : ∃ q, m ≤ 2 * α * #{p ∈ F | f p / m = q} := by
    by_contra! hc
    have h1 : #F = ∑ q ∈ range (w.length / m + 1), #{p ∈ F | f p / m = q} :=
      card_eq_sum_card_fiberwise fun p hp => by
        simpa using Nat.lt_succ_of_le (Nat.div_le_div_right (hfw p hp))
    have h2 : 2 * α * #F ≤ (w.length / m + 1) * m := by
      rw [h1, mul_sum]
      calc _ ≤ ∑ q ∈ range (w.length / m + 1), m := sum_le_sum fun q _ => (hc q).le
        _ = _ := by rw [sum_const, card_range, smul_eq_mul]
    have h3 := Nat.div_mul_le_self w.length m
    rw [add_mul, one_mul, mul_assoc] at h2
    omega
  set F' := {p ∈ F | f p / m = q} with hF'
  have hne : F'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, card_empty, mul_zero] at hq
    omega
  obtain ⟨p₀, hp₀, hmin⟩ := exists_min_image F' f hne
  have hmem : ∀ p ∈ F', p ∈ F ∧ f p / m = q := fun p hp => mem_filter.1 hp
  set n₀ := f p₀
  have hrange : ∀ p ∈ F', n₀ ≤ f p ∧ f p < n₀ + m := fun p hp => by
    refine ⟨hmin p hp, ?_⟩
    have h1 := Nat.div_add_mod (f p) m
    have h2 := Nat.div_add_mod n₀ m
    rw [(hmem p hp).2] at h1
    rw [(hmem p₀ hp₀).2] at h2
    have := Nat.mod_lt (f p) hm
    omega
  choose δ hd1 hd2 using fun n => exists_stp (getVert_next w (n₀ + n))
  let δ' : Fin m → Stp d := fun l => δ l
  let z : ℕ × Vertex d L := (p₀.1, proj L p₀.2)
  have hp0 : w.getVert n₀ = p₀ := hf p₀ (hmem p₀ hp₀).1
  have hpos : ∀ j ≤ m, pos z δ' j = ((w.getVert (n₀ + j)).1, proj L (w.getVert (n₀ + j)).2) := by
    intro j hj
    have h1 : ∑ l ∈ range j, (if h : l < m then (δ' ⟨l, h⟩).time else 0) =
        ((w.getVert (n₀ + j)).1 : ℤ) - p₀.1 := by
      have h0 : ∀ l ∈ range j, (if h : l < m then (δ' ⟨l, h⟩).time else 0) = (δ l).time :=
        fun l hl => dite_eq_left (show l < m by have := mem_range.1 hl; omega)
      rw [sum_congr rfl h0, sum_congr rfl fun l _ => hd1 l, ← hp0]
      exact sum_range_sub (fun l => ((w.getVert (n₀ + l)).1 : ℤ)) j
    have h2 : ∀ i, ∑ l ∈ range j, (if h : l < m then (δ' ⟨l, h⟩).space i else 0) =
        (w.getVert (n₀ + j)).2 i - p₀.2 i := by
      intro i
      have h0 : ∀ l ∈ range j, (if h : l < m then (δ' ⟨l, h⟩).space i else 0) = (δ l).space i :=
        fun l hl => dite_eq_left (show l < m by have := mem_range.1 hl; omega)
      rw [sum_congr rfl h0, sum_congr rfl fun l _ => hd2 l i, ← hp0]
      exact sum_range_sub (fun l => (w.getVert (n₀ + l)).2 i) j
    refine Prod.ext ?_ ?_
    · simp only [pos, h1, z]
      omega
    · funext i
      simp only [pos, h2, z, Pi.add_apply, proj]
      push_cast
      ring
  have hposF : ∀ p ∈ F', pos z δ' (f p - n₀) = (p.1, proj L p.2) := fun p hp => by
    have h := hrange p hp
    rw [hpos _ (by omega), show n₀ + (f p - n₀) = f p by omega, hf p (hmem p hp).1]
  let g : F' → Fin m := fun p => ⟨f p - n₀, by have := hrange p p.property; omega⟩
  have hg : Function.Injective g := fun p p' h => by
    have h1 := hrange p p.property
    have h2 := hrange p' p'.property
    have h3 : f p - n₀ = f p' - n₀ := congrArg Fin.val h
    have h4 : f p = f p' := by omega
    exact Subtype.ext ((hf p (hmem p p.property).1).symm.trans (h4 ▸ hf p' (hmem p' p'.property).1))
  refine ⟨z, δ', univ.image g, (hF p₀ (hmem p₀ hp₀).1).2, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]
    exact hq
  · intro j hj j' hj' h
    obtain ⟨p, -, rfl⟩ := mem_image.1 (mem_coe.1 hj)
    obtain ⟨p', -, rfl⟩ := mem_image.1 (mem_coe.1 hj')
    refine congrArg g (Subtype.ext ?_)
    change pos z δ' (f p - n₀) = pos z δ' (f p' - n₀) at h
    rw [hposF p p.property, hposF p' p'.property] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Prod.ext h1 (funext fun i => ?_)
    have h3 : ((p.val.2 i : ℤ) : ZMod L) = ((p'.val.2 i : ℤ) : ZMod L) := congrFun h2 i
    have h4 : (L : ℤ) ∣ p.val.2 i - p'.val.2 i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h3, sub_self]
    have h5 : |p.val.2 i - p'.val.2 i| < L := by
      have key : ∀ u v : F', f u ≤ f v → |u.val.2 i - v.val.2 i| < L := fun u v huv => by
        have e1 := hrange u u.property
        have e2 := hrange v v.property
        have e3 := abs_getVert_sub_le w (f u) (f v - f u) i
        rw [show f u + (f v - f u) = f v by omega, hf u (hmem u u.property).1,
          hf v (hmem v v.property).1] at e3
        rw [abs_sub_comm]
        refine lt_of_le_of_lt e3 ?_
        omega
      rcases le_total (f p) (f p') with h | h
      · exact key p p' h
      · rw [abs_sub_comm]; exact key p' p h
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h4 h5)
  · intro j hj
    obtain ⟨p, -, rfl⟩ := mem_image.1 hj
    change (pos z δ' (f p - n₀)).2 ∈ S (pos z δ' (f p - n₀)).1
    rw [hposF p p.property]
    exact (hF p (hmem p p.property).1).2

end SweepRule.Dim
