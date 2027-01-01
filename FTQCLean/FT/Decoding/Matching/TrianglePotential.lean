/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.FirstPassage

/-!
# An exponential first-passage estimate excluding triangles

Give each oriented edge `u → v` a nonnegative mass `a u v ≤ 1/4`.
Let `e u v` adjust the potential for the incoming edge. A step of
tilted weight `w` must satisfy `w (1 - a v u - e v u) ≤ a u v`.
The reverse edge is forbidden. After arriving from `p` via `u`, a step
to `v` also forbids returning to `p` from `v`. Consequently, a sufficient
row test at `u` after `p` is the sum of `a u v (1 - 3/4 · a v p)`
over all neighbours `v`, plus `e u p`. A direction that excludes
more triangles may carry a larger `e`. The term for `v = p` pays for
the immediate reversal. Omitting any other neighbour frees at least
`4/5` of its mass, enough for the subtraction from the potential.

Multiplying the potential by `t ^ (height - distance)` prices the net
displacement towards the opposite boundary. This gives exponential
decay in the required crossing distance without summing over lengths.
-/

open Finset

namespace MatchingGraph.FirstPassage

variable {V : Type*} {N : V → Finset V} {a e : V → V → ℝ}

/-- Row contribution when the path entered `u` from `p`. -/
noncomputable def adjusted (a : V → V → ℝ) (p u v : V) := a u v * (1 - 3 / 4 * a v p)

/-- Local tests for the oriented masses. An outside neighbour or a
nonexistent edge can be assigned zero. -/
structure Rows (N : V → Finset V) (a e : V → V → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ a u v
  small : ∀ u v, a u v ≤ 1 / 4
  lower : ∀ u v, -(1 / 16) ≤ e u v
  upper : ∀ u v, a u v + e u v ≤ 1 / 4
  off : ∀ u v, v ∉ N u → a u v = 0
  diag : ∀ u, a u u = 0
  symm : ∀ u v, u ∈ N v → v ∈ N u
  start : ∀ u, ∑ v ∈ N u, a u v ≤ 5 / 4
  next : ∀ u p, p ∈ N u → ∑ v ∈ N u, adjusted a p u v ≤ 1 - e u p

/-- Subtract the immediate return and a fraction of a possible triangle.
The argument `seen` starts with the last visited vertex. -/
noncomputable def budget (a e : V → V → ℝ) (u : V) : List V → ℝ
  | [] => 5 / 4
  | [p] => 1 - a u p - e u p
  | p :: q :: _ => 1 - a u p - e u p - 4 / 5 * a u q

theorem Rows.half (h : Rows N a e) (u : V) (seen : List V) : 1 / 2 ≤ budget a e u seen := by
  rcases seen with _ | ⟨p,_ | ⟨q,tail⟩⟩
  · norm_num [budget]
  · simp only [budget]; linarith [h.upper u p]
  · simp only [budget]; linarith [h.upper u p, h.small u q]

theorem Rows.adjusted_ge (h : Rows N a e) (p u v : V) : 4 / 5 * a u v ≤ adjusted a p u v := by
  unfold adjusted
  rw [mul_comm (4 / 5) (a u v)]
  exact mul_le_mul_of_nonneg_left (by linarith [h.small v p]) (h.nonneg u v)

theorem Rows.adjusted_nonneg (h : Rows N a e) (p u v : V) : 0 ≤ adjusted a p u v :=
  (mul_nonneg (by norm_num) (h.nonneg u v)).trans (h.adjusted_ge p u v)

theorem Rows.adjusted_le (h : Rows N a e) (p u v : V) : adjusted a p u v ≤ a u v :=
  mul_le_of_le_one_right (h.nonneg u v) (sub_le_self _ (mul_nonneg (by norm_num) (h.nonneg v p)))

variable [DecidableEq V]

private theorem Rows.remainder (h : Rows N a e) (p u : V) (hp : p ∈ N u)
    (tail : List V) (hn : p ∉ tail) :
    ∑ v ∈ (N u).filter (fun v => v ∉ u :: p :: tail), adjusted a p u v ≤
      budget a e u (p :: tail) := by
  let F := (N u).filter fun v => v ∉ u :: p :: tail
  have hsub : insert p F ⊆ N u := insert_subset hp (filter_subset _ _)
  have hpF : p ∉ F := by simp [F]
  have hsum : a u p + ∑ v ∈ F, adjusted a p u v ≤ 1 - e u p := by
    have h1 := (sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => h.adjusted_nonneg p u v)).trans (h.next u p hp)
    rw [sum_insert hpF,show adjusted a p u p = a u p by simp [adjusted,h.diag]] at h1
    exact h1
  cases tail with
  | nil =>
    rw [budget]
    change ∑ v ∈ F, adjusted a p u v ≤ _
    linarith
  | cons q l =>
    rw [budget]
    by_cases hq : q ∈ N u
    · have hqp : q ≠ p := fun e => hn (List.mem_cons.mpr (.inl e.symm))
      have hqF : q ∉ insert p F := by simp [F,hqp]
      have h1 := (sum_le_sum_of_subset_of_nonneg (insert_subset hq hsub)
        (fun v _ _ => h.adjusted_nonneg p u v)).trans (h.next u p hp)
      rw [sum_insert hqF,sum_insert hpF,show adjusted a p u p = a u p by
        simp [adjusted,h.diag]] at h1
      change ∑ v ∈ F, adjusted a p u v ≤ _
      linarith [h.adjusted_ge p u q]
    · rw [h.off u q hq,mul_zero,sub_zero]
      change ∑ v ∈ F, adjusted a p u v ≤ _
      linarith

/-- **Exclusion of reversals and triangles.** Evaluate one row of the
potential on the actual unvisited neighbours. -/
theorem Rows.step (h : Rows N a e) {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (charge : ∀ u v, v ∈ N u → w u v * (1 - a v u - e v u) ≤ a u v)
    (u : V) (seen : List V) (ok : Valid N u seen) :
    ∑ v ∈ (N u).filter (fun v => v ∉ u :: seen), w u v * budget a e v (u :: seen) ≤
      budget a e u seen := by
  cases seen with
  | nil =>
    rw [budget]
    refine (sum_le_sum (g := a u) fun v hv => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => h.nonneg u v).trans
        (h.start u))
    rw [budget]
    exact charge _ _ (mem_filter.mp hv).1
  | cons p tail =>
    have hp := h.symm u p (ok.2 p tail rfl)
    refine (sum_le_sum fun v hv => ?_).trans (h.remainder p u hp tail
      (List.nodup_cons.mp (List.nodup_cons.mp ok.1).2).1)
    rw [budget, adjusted]
    have hpos : 0 ≤ 1 - 3 / 4 * a v p := by linarith [h.small v p]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (charge _ _ (mem_filter.mp hv).1) hpos)
    rw [mul_assoc]
    have ha : -(1 / 16) ≤ a v u + e v u := by linarith [h.nonneg v u,h.lower v u]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_right ha (h.nonneg v p),h.nonneg v p]) (hw u v)

variable {t : ℝ} {height : V → ℤ} {d : ℕ}

/-- The weight of a move towards the opposite boundary is multiplied by
`t`, and a step away from it is divided by `t`. -/
noncomputable def tilted (c : Sym2 V → ℝ) (height : V → ℤ) (t : ℝ) (u v : V) :=
  c s(u, v) * t ^ (height v - height u)

noncomputable def potential (a e : V → V → ℝ) (height : V → ℤ) (d : ℕ) (t : ℝ)
    (u : V) (seen : List V) := 2 * t ^ (height u - d) * budget a e u seen

omit [DecidableEq V] in
theorem potential_start (ht : 1 ≤ t) (u : V) (hu : height u ≤ 0) :
    potential a e height d t u [] ≤ 5 / 2 / t ^ d := by
  have ht0 : 0 < t := by linarith
  rw [potential,budget, zpow_sub₀ ht0.ne', zpow_natCast]
  have hh : t ^ height u ≤ 1 := by
    simpa using zpow_le_zpow_right₀ ht hu
  field_simp
  linarith

/-- **Tilted triangle bound.** The local tests give an initial
potential of at most `5 / (2 t^d)` at height zero. -/
theorem Rows.certificate (h : Rows N a e) {B : Set V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) (ht : 1 ≤ t) (hb : ∀ v ∈ B, (d : ℤ) ≤ height v)
    (charge : ∀ u v, v ∈ N u → tilted c height t u v * (1 - a v u - e v u) ≤ a u v) :
    Certificate N B c (potential a e height d t) where
  nonneg u seen _ := by
    have ht0 : 0 < t := by linarith
    exact mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (h.half u seen))
  terminal u seen _ hu := by
    have hv := one_le_zpow₀ ht (sub_nonneg.mpr (hb _ hu))
    rw [potential]
    nlinarith [h.half u seen]
  step u seen ok _ := by
    have ht0 : 0 < t := by linarith
    have hw (i j : V) : 0 ≤ tilted c height t i j :=
      mul_nonneg (hc _) (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.step hw charge u seen ok)
      (show 0 ≤ 2 * t ^ (height u - (d : ℤ)) by positivity))
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have he : t ^ (height v - d) = t ^ (height u - d) * t ^ (height v - height u) := by
      rw [← zpow_add₀ ht0.ne']
      congr 1
      omega
    unfold potential tilted
    rw [he]
    ring

end MatchingGraph.FirstPassage
