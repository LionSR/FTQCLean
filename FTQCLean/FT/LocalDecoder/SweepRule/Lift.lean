/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Excuses
import FTQCLean.FT.LocalDecoder.SweepRule.Explanation
import Mathlib.Data.Fintype.Option

/-!
# Explanations for the sweep rule, on the infinite lattice

The syndrome is lifted periodically to `ℤ³`, where the four functions `ω i * x i` and
`-∑ ω i * x i` are defined. Their sum is `0`. With the excuses of `exists_excuses` the system
satisfies the conditions of `System.reg_cluster`.

* `sweepSystem`: the vertices with a syndrome or near a fault, at every time.
* `explains`: the conditions, with the cost `2` for a link between two excuses.
-/

open Finset

namespace SweepRule

variable {L : ℕ}

/-- The projection of the infinite lattice to the torus. -/
def proj (L : ℕ) (x : Fin 3 → ℤ) : Vertex L := fun i => (x i : ZMod L)

/-- The displacement for a set of directions, on the infinite lattice. -/
def shiftZ (ω : Fin 3 → Bool) (I : Finset (Fin 3)) : Fin 3 → ℤ :=
  fun i => if i ∈ I then F2.boolSpin ℤ (ω i) else 0

theorem proj_sub_shiftZ (ω : Fin 3 → Bool) (I : Finset (Fin 3)) (x : Fin 3 → ℤ) :
    proj L (x - shiftZ ω I) = proj L x - shift ω I := by
  funext i
  have h : ∀ j, (st ω j : Vertex L) i = if j = i then ((F2.boolSpin ℤ (ω i) : ℤ) : ZMod L) else 0 :=
    by
    intro j
    unfold st e F2.boolSpin
    by_cases hj : j = i
    · subst hj
      cases ω j <;> simp
    · have : i ≠ j := fun h => hj h.symm
      cases ω j <;> simp [this, hj]
  have hs : (∑ j ∈ I, (st ω j : Vertex L)) i = ∑ j ∈ I, (st ω j : Vertex L) i :=
    map_sum (Pi.evalAddMonoidHom _ i) _ _
  simp only [proj, Pi.sub_apply, shift, hs, h, shiftZ, sum_ite_eq']
  split_ifs <;> simp

/-- The four functions: `none` is the direction in which the walls move. -/
def height (ω : Fin 3 → Bool) : Option (Fin 3) → (Fin 3 → ℤ) → ℤ
  | none, x => -∑ i, F2.boolSpin ℤ (ω i) * x i
  | some i, x => F2.boolSpin ℤ (ω i) * x i

theorem sum_height (ω : Fin 3 → Bool) (x : Fin 3 → ℤ) : ∑ k, height ω k x = 0 := by
  rw [Fintype.sum_option]
  simp [height]

theorem height_sub (ω : Fin 3 → Bool) (I : Finset (Fin 3)) (x : Fin 3 → ℤ) :
    height ω none (x - shiftZ ω I) = height ω none x + #I ∧
      ∀ i, height ω (some i) (x - shiftZ ω I) = height ω (some i) x - if i ∈ I then 1 else 0 := by
  have h : ∀ b, F2.boolSpin ℤ b * F2.boolSpin ℤ b = 1 := by decide
  have h1 : ∀ i, height ω (some i) (x - shiftZ ω I) =
      height ω (some i) x - if i ∈ I then 1 else 0 := fun i => by
    simp only [height, Pi.sub_apply, shiftZ, mul_sub, mul_ite, h, mul_zero]
  refine ⟨?_, h1⟩
  have h2 : ∀ y, height ω none y = -∑ i, height ω (some i) y := fun y => rfl
  rw [h2, h2, sum_congr rfl fun i _ => h1 i, sum_sub_distrib, sum_boole]
  simp
  ring

/-- Points of space-time with a distance of at most `2` in every coordinate and `1` in time. -/
def nearGraph : SimpleGraph (ℕ × (Fin 3 → ℤ)) where
  Adj p q := p ≠ q ∧ (p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1) ∧ ∀ i, |p.2 i - q.2 i| ≤ 2
  symm := ⟨fun p q h => ⟨h.1.symm, h.2.1.symm, fun i => by rw [abs_sub_comm]; exact h.2.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### The system -/

variable (ω : ℕ → Fin 3 → Bool) (φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2)
  (N M : ℕ → Cell L → F2)

/-- The vertices near a fault of the round before. -/
def noiseSet : ℕ → Set (Vertex L)
  | 0 => ∅
  | t + 1 => {w | noisy (ω t) (N t) (M t) w}

/-- The vertices with a syndrome or near a fault. -/
def occSet (t : ℕ) : Set (Vertex L) :=
  {w | Marked (syndrome (errors ω φ N M t)) w} ∪ noiseSet ω N M t

variable {ω φ N M}

/-- The excuses for the whole process. -/
theorem exists_excuse_set (hφ : ∀ t, IsSweep (ω t) (φ t)) (t : ℕ) (x : Fin 3 → ℤ)
    (k : Option (Fin 3)) : ∃ I : Finset (Fin 3), #I ≤ 2 ∧
      (proj L x ∈ occSet ω φ N M (t + 1) → proj L x ∉ noiseSet ω N M (t + 1) →
        proj L (x - shiftZ (ω t) I) ∈ occSet ω φ N M t ∧
          (k.elim (I ≠ ∅) fun i => i ∉ I)) := by
  by_cases h : proj L x ∈ occSet ω φ N M (t + 1) ∧ proj L x ∉ noiseSet ω N M (t + 1)
  · have hm := h.1.resolve_right h.2
    obtain ⟨h1, h2⟩ := exists_excuses (hφ t) (E := errors ω φ N M t) (N := N t) (M := M t) hm h.2
    cases k with
    | none =>
      obtain ⟨I, hI, hne, hI'⟩ := h2
      exact ⟨I, hI, fun _ _ => ⟨.inl (by rw [proj_sub_shiftZ]; exact hI'), hne⟩⟩
    | some i =>
      obtain ⟨I, hI, hne, hI'⟩ := h1 i
      exact ⟨I, hI, fun _ _ => ⟨.inl (by rw [proj_sub_shiftZ]; exact hI'), hne⟩⟩
  · exact ⟨∅, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- The directions of a chosen excuse. -/
noncomputable def excuseSet (hφ : ∀ t, IsSweep (ω t) (φ t)) (t : ℕ) (x : Fin 3 → ℤ)
    (k : Option (Fin 3)) : Finset (Fin 3) :=
  (exists_excuse_set (N := N) (M := M) hφ t x k).choose

variable (N M) in
/-- **The system of syndromes and faults on the infinite lattice.** -/
noncomputable def sweepSystem (hφ : ∀ t, IsSweep (ω t) (φ t)) :
    System (Fin 3 → ℤ) (Option (Fin 3)) where
  occ t := {x | proj L x ∈ occSet ω φ N M t}
  noise t := {x | proj L x ∈ noiseSet ω N M t}
  exc t x k := x - shiftZ (ω t) (excuseSet (N := N) (M := M) hφ t x k)
  occ_zero x hx := by
    refine hx.resolve_left ?_
    rintro ⟨i, hi⟩
    simp [errors, syndrome] at hi
  exc_mem t x k h h' :=
    ((exists_excuse_set (N := N) (M := M) hφ t x k).choose_spec.2 h h').1

theorem abs_shiftZ_le (o : Fin 3 → Bool) (I : Finset (Fin 3)) (i : Fin 3) :
    |shiftZ o I i| ≤ 1 := by
  unfold shiftZ F2.boolSpin
  split_ifs <;> simp

/-- **The conditions for explanations**, for the round `t` with its sweep direction. -/
theorem explains (hφ : ∀ t, IsSweep (ω t) (φ t)) (t : ℕ) :
    (sweepSystem N M hφ).Explains nearGraph (height (ω t)) 2 t where
  sum_nonpos x := (sum_height _ x).le
  arrow x k _ := by
    refine ⟨fun h => by simpa using congrArg Prod.fst h, ⟨by simp only; omega, le_rfl⟩, fun i => ?_⟩
    change |(x - shiftZ (ω t) _) i - x i| ≤ 2
    rw [Pi.sub_apply, sub_sub_cancel_left, abs_neg]
    exact (abs_shiftZ_le _ _ i).trans (by norm_num)
  fork x k k' _ h := by
    refine ⟨fun h' => h (congrArg Prod.snd h'), ⟨by simp, by simp⟩, fun i => ?_⟩
    change |(x - shiftZ (ω t) _) i - (x - shiftZ (ω t) _) i| ≤ 2
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left]
    exact (abs_sub _ _).trans (add_le_add (abs_shiftZ_le _ _ _)
      (abs_shiftZ_le _ _ _))
  cost x k k' _ := by
    intro P _
    have h0 := sum_height (ω t) x
    have hI := (exists_excuse_set (N := N) (M := M) hφ t x k).choose_spec.1
    have hJ := (exists_excuse_set (N := N) (M := M) hφ t x k').choose_spec.1
    change #(excuseSet hφ t x k) ≤ 2 at hI
    change #(excuseSet hφ t x k') ≤ 2 at hJ
    change -2 ≤ ∑ j, if P j then height (ω t) j (x - shiftZ (ω t) (excuseSet hφ t x k')) else
      height (ω t) j (x - shiftZ (ω t) (excuseSet hφ t x k))
    generalize excuseSet hφ t x k = I at hI ⊢
    generalize excuseSet hφ t x k' = J at hJ ⊢
    rw [Fintype.sum_option] at h0 ⊢
    rw [Fin.sum_univ_three] at h0 ⊢
    simp only [(height_sub _ _ _).1, (height_sub _ _ _).2]
    have key : ∀ I J : Finset (Fin 3), #I ≤ 2 → #J ≤ 2 → ∀ b : Option (Fin 3) → Bool,
        -2 ≤ (if b none then (#J : ℤ) else #I) -
          (if b (some 0) then (if 0 ∈ J then 1 else 0) else if 0 ∈ I then 1 else 0) -
          (if b (some 1) then (if 1 ∈ J then 1 else 0) else if 1 ∈ I then 1 else 0) -
          (if b (some 2) then (if 2 ∈ J then 1 else 0) else if 2 ∈ I then 1 else 0) := by
      decide +kernel
    have := key I J hI hJ fun j => decide (P j)
    simp only [decide_eq_true_eq] at this
    split_ifs at this ⊢ <;> linarith
  progress u hu := by
    have hs : ∀ k, (excuseSet (N := N) (M := M) hφ t (u k) k).card ≤ 2 ∧ _ := fun k =>
      ⟨(exists_excuse_set (N := N) (M := M) hφ t (u k) k).choose_spec.1,
        ((exists_excuse_set (N := N) (M := M) hφ t (u k) k).choose_spec.2 (hu k).1 (hu k).2).2⟩
    rw [Fintype.sum_option, Fintype.sum_option]
    have h1 : height (ω t) none (u none) + 1 ≤ height (ω t) none
        ((sweepSystem N M hφ).exc t (u none) none) := by
      change _ ≤ height (ω t) none (u none - shiftZ (ω t) _)
      rw [(height_sub _ _ _).1]
      have := card_pos.2 (ne_empty_iff_nonempty.1 (hs none).2)
      have : (1 : ℤ) ≤ #(excuseSet (N := N) (M := M) hφ t (u none) none) := by exact_mod_cast this
      linarith
    have h2 : ∀ i, height (ω t) (some i) (u (some i)) = height (ω t) (some i)
        ((sweepSystem N M hφ).exc t (u (some i)) (some i)) := fun i => by
      change _ = height (ω t) (some i) (u (some i) - shiftZ (ω t) _)
      rw [(height_sub _ _ _).2]
      have : i ∉ excuseSet (N := N) (M := M) hφ t (u (some i)) (some i) := (hs (some i)).2
      simp [this]
    rw [sum_congr rfl fun i _ => h2 i]
    linarith

end SweepRule
