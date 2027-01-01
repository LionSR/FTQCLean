/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.LineKinds
import FTQCLean.FT.Decoding.Matching.TrianglePotential

/-!
# Directed line masses on Fowler's patch

Fourteen signed directions describe the seven kinds in `LineKinds`.
The inner rows, the two closed sides and the exterior have separate
estimates. Inside the patch a table of pairs of directions lower-bounds
the contribution of excluded triangles. This file reduces a test on the
whole patch, for arbitrary size and duration, to finite local tests.
-/

open Finset MatchingGraph.FirstPassage

namespace FowlerCircuit.Directed

abbrev Point := ℤ × ℤ × ℤ
abbrev Dir := LineKind × Bool
abbrev Table := Dir → Bool → ℝ

variable {b : CheckBasis} {m : ℕ} {A E : Table}

/-- Signed direction, positive for `true`. -/
def vec (b : CheckBasis) (d : Dir) : Point :=
  if d.2 then d.1.dir b else -d.1.dir b

def rev (d : Dir) : Dir := (d.1,!d.2)

@[simp] theorem vec_rev (b : CheckBasis) (d : Dir) : vec b (rev d) = -vec b d := by
  rcases d with ⟨k,_ | _⟩ <;> simp [vec, rev]

theorem vec_injective (b : CheckBasis) : Function.Injective (vec b) := by
  rintro ⟨k,_ | _⟩ ⟨j,_ | _⟩ h <;> simp only [vec, Bool.false_eq_true,ite_false,ite_true] at h
  · exact Prod.ext (LineKind.dir_injective (neg_injective h)) rfl
  · exact (LineKind.dir_ne_neg j k h.symm).elim
  · exact (LineKind.dir_ne_neg k j h).elim
  · exact Prod.ext (LineKind.dir_injective h) rfl

theorem vec_ne (b : CheckBasis) (d : Dir) : vec b d ≠ 0 := by
  rcases d with ⟨k,s⟩
  cases b <;> cases k <;> cases s <;> decide

theorem vec_row (b : CheckBasis) (d : Dir) : -1 ≤ (vec b d).2.2 ∧ (vec b d).2.2 ≤ 1 := by
  rcases d with ⟨k,s⟩
  cases b <;> cases k <;> cases s <;> decide

theorem vec_cases (b : CheckBasis) (d : Dir) :
    vec b d = d.1.dir b ∨ vec b d = -d.1.dir b := by
  unfold vec
  split <;> simp

/-- Two-step decompositions to test. The filter below checks every
entry geometrically, so omitting a triangle can only weaken the result. -/
private def decompositions (b : CheckBasis) (k : LineKind) : Finset (Dir × Dir) :=
  match k, b with
  | .h, .Z => {((.hs,true),(.s,false)), ((.vs,true),(.ds,false))}
  | .h, .X => {((.hs,true),(.s,false))}
  | .v, .Z => {((.vs,true),(.s,false))}
  | .v, .X => {((.hs,true),(.ds,false)), ((.vs,true),(.s,false))}
  | .s, _ => {((.hs,true),(.h,false)), ((.vs,true),(.v,false)), ((.long,true),(.s,false))}
  | .hs, .Z => {((.h,true),(.s,true))}
  | .hs, .X => {((.h,true),(.s,true)), ((.v,true),(.ds,true))}
  | .vs, .Z => {((.h,true),(.ds,true)), ((.v,true),(.s,true))}
  | .vs, .X => {((.v,true),(.s,true))}
  | .ds, .Z => {((.vs,true),(.h,false))}
  | .ds, .X => {((.hs,true),(.v,false))}
  | .long, _ => {((.s,true),(.s,true))}

def triangles (b : CheckBasis) (d : Dir) : Finset (Dir × Dir) :=
  let D := decompositions b d.1
  let S := if d.2 then D else D.image fun x => (rev x.1,rev x.2)
  (S ∪ S.image Prod.swap).filter fun x => vec b x.1 + vec b x.2 = vec b d

/-- Neighbours on the full lattice. Missing lines will have zero mass. -/
def around (b : CheckBasis) (u : Point) := univ.image fun d => u + vec b d

theorem mem_around {u v : Point} : v ∈ around b u ↔ v - u ∈ lineDirections b := by
  constructor
  · intro h
    obtain ⟨d,-,rfl⟩ := mem_image.mp h
    rw [add_sub_cancel_left]
    rcases vec_cases b d with e | e
    · rw [e]; exact dir_mem_lineDirections _
    · rw [e]; exact neg_mem_lineDirections _ (dir_mem_lineDirections _)
  · intro h
    rcases mem_union.mp h with hh | hh <;> obtain ⟨k,-,hk⟩ := mem_image.mp hh
    · exact mem_image.mpr ⟨(k,true),mem_univ _,by simp [vec,hk]⟩
    · exact mem_image.mpr ⟨(k,false),mem_univ _,by simpa [vec] using
        (show u + -k.dir b = v by rw [hk,add_sub_cancel])⟩

theorem around_symm (u v : Point) (h : u ∈ around b v) : v ∈ around b u := by
  rw [mem_around,← neg_sub]
  exact neg_mem_lineDirections _ (mem_around.mp h)

abbrev inside (m : ℕ) (u v : Point) := (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m

def atSide (m : ℕ) (u v : Point) : Bool :=
  decide (v.2.2 = u.2.2 ∧ (u.2.2 = 0 ∨ u.2.2 = m))

open Classical in
/-- Extend the masses by zero off the patch. This test ignores the
temporal and open boundaries, which can only increase the bound. -/
noncomputable def mass (b : CheckBasis) (m : ℕ) (A : Table) (u v : Point) : ℝ :=
  if inside m u v then ∑ d, if vec b d = v - u then A d (atSide m u v) else 0 else 0

theorem mass_eq (A : Table) {u v : Point} {d : Dir} (h : vec b d = v - u) :
    mass b m A u v = if inside m u v then A d (atSide m u v) else 0 := by
  unfold mass
  simp [← h,(vec_injective b).eq_iff]

theorem mass_off (A : Table) (u v : Point) (h : v ∉ around b u) : mass b m A u v = 0 := by
  have hn (d : Dir) : vec b d ≠ v - u := fun e =>
    h (mem_image.mpr ⟨d,mem_univ _,by rw [e,add_sub_cancel]⟩)
  simp [mass,hn]

theorem mass_diag (A : Table) (u : Point) : mass b m A u u = 0 := by
  simp [mass,vec_ne]

theorem mass_add (b : CheckBasis) (m : ℕ) (A : Table) (u : Point) (d : Dir) :
    mass b m A u (u + vec b d) =
      if inside m u (u + vec b d) then A d (atSide m u (u + vec b d)) else 0 :=
  mass_eq A (add_sub_cancel_left _ _).symm

/-- The three unadjusted row sums. -/
def bulk (A : Table) := ∑ d, A d false

def side (b : CheckBasis) (A : Table) (upper : Bool) :=
  ∑ d, if (if upper then (vec b d).2.2 ≤ 0 else 0 ≤ (vec b d).2.2)
    then A d (decide ((vec b d).2.2 = 0)) else 0

def overlap (b : CheckBasis) (A : Table) (d : Dir) :=
  ∑ x ∈ triangles b d, A x.1 false * min (A x.2 false) (A x.2 true)

/-- Tests for the finite table of masses. -/
structure Valid (b : CheckBasis) (A E : Table) : Prop where
  nonneg : ∀ d s, 0 ≤ A d s
  small : ∀ d s, A d s ≤ 1 / 4
  shift : ∀ d s, -(1 / 16) ≤ E d s ∧ E d s ≤ 1 / 16 ∧ A d s + E d s ≤ 1 / 4
  start : bulk A ≤ 5 / 4
  ends : ∀ s, side b A s ≤ 15 / 16
  inner : ∀ d, bulk A + E d false ≤ 1 + 3 / 4 * overlap b A d

private theorem sum_around (b : CheckBasis) (u : Point) (f : Point → ℝ) :
    ∑ v ∈ around b u, f v = ∑ d, f (u + vec b d) := by
  rw [around, sum_image (fun _ _ _ _ e => vec_injective b (add_left_cancel e))]

theorem Valid.mass_bounds (h : Valid b A E) (u v : Point) :
    0 ≤ mass b m A u v ∧ mass b m A u v ≤ 1 / 4 := by
  by_cases e : v ∈ around b u
  · obtain ⟨d,-,rfl⟩ := mem_image.mp e
    rw [mass_add]
    split
    · exact ⟨h.nonneg _ _,h.small _ _⟩
    · norm_num
  rw [mass_off A u v e]
  norm_num


theorem Valid.mass_shift (h : Valid b A E) (u v : Point) :
    -(1 / 16) ≤ mass b m E u v ∧ mass b m E u v ≤ 1 / 16 ∧
    mass b m A u v + mass b m E u v ≤ 1 / 4 := by
  by_cases e : v ∈ around b u
  · obtain ⟨d,-,rfl⟩ := mem_image.mp e
    rw [mass_add,mass_add]
    split
    · exact h.shift _ _
    · norm_num
  rw [mass_off A u v e,mass_off E u v e]
  norm_num

private theorem inner_mass {u : Point} (hu : 0 < u.2.2 ∧ u.2.2 < m) (d : Dir) :
    mass b m A u (u + vec b d) = A d false := by
  have h := vec_row b d
  rw [mass_add,ite_eq_left (by simp only [inside,Prod.snd_add]; omega)]
  simp only [atSide,show ¬ (u.2.2 = 0 ∨ u.2.2 = m) by omega,and_false,decide_false]

private theorem mass_side (h : Valid b A E) (u : Point) (hu : ¬ (0 < u.2.2 ∧ u.2.2 < m)) :
    ∑ v ∈ around b u, mass b m A u v ≤ 15 / 16 := by
  rw [sum_around]
  by_cases he : 0 ≤ u.2.2 ∧ u.2.2 ≤ m
  · have bound : u.2.2 = 0 ∨ u.2.2 = m := by omega
    refine le_trans (sum_le_sum fun d _ => ?_) (h.ends (decide (u.2.2 = m)))
    rw [mass_add]
    by_cases hi : inside m u (u + vec b d)
    · rw [ite_eq_left hi]
      have hb : (if decide (u.2.2 = m) then (vec b d).2.2 ≤ 0 else 0 ≤ (vec b d).2.2) := by
        simp only [inside,Prod.snd_add] at hi
        simp only [decide_eq_true_eq]
        split <;> omega
      rw [ite_eq_left hb]
      simp [atSide,bound]
    rw [ite_eq_right hi]
    split_ifs <;> first | exact h.nonneg _ _ | exact le_rfl
  · have hz (d : Dir) : ¬inside m u (u + vec b d) := fun t => he t.1
    norm_num [mass_add,hz]

private theorem mass_total (h : Valid b A E) (u : Point) :
    ∑ v ∈ around b u, mass b m A u v ≤ 5 / 4 := by
  by_cases hu : 0 < u.2.2 ∧ u.2.2 < m
  · rw [sum_around]
    simp_rw [inner_mass hu]
    exact h.start
  exact (mass_side h u hu).trans (by norm_num)

private theorem triangle_mass (h : Valid b A E) {u : Point} (hu : 0 < u.2.2 ∧ u.2.2 < m)
    (d : Dir) :
    overlap b A d ≤ ∑ v ∈ around b u, mass b m A u v * mass b m A v (u + vec b d) := by
  let f := fun x : Dir × Dir => u + vec b x.1
  have hinj : Set.InjOn f (triangles b d : Set (Dir × Dir)) := by
    intro x hx y hy e
    have h1 := vec_injective b (add_left_cancel e)
    have h2 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [h1] at h2
    exact Prod.ext h1 (vec_injective b (add_left_cancel h2))
  have sub : (triangles b d).image f ⊆ around b u := by
    rintro v hv
    obtain ⟨x,-,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (mem_univ x.1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
    mul_nonneg (h.mass_bounds _ _).1 (h.mass_bounds _ _).1)
  rw [sum_image hinj]
  refine sum_le_sum fun x hx => ?_
  have he : vec b x.2 = u + vec b d - (u + vec b x.1) := by
    rw [← (mem_filter.mp hx).2]
    abel
  dsimp only [f]
  rw [inner_mass hu, mass_eq A he]
  have h1 := vec_row b x.1
  have h2 := vec_row b d
  rw [ite_eq_left (by simp only [inside,Prod.snd_add]; omega)]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg _ _)
  cases atSide m (u + vec b x.1) (u + vec b d)
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- The fourteen direction tests imply the local search inequalities at
every point of every patch, including both boundaries and their neighbours. -/
theorem Valid.rows (h : Valid b A E) (m : ℕ) : Rows (around b) (mass b m A) (mass b m E) where
  nonneg u v := (h.mass_bounds u v).1
  small u v := (h.mass_bounds u v).2
  lower u v := (h.mass_shift _ _).1
  upper u v := (h.mass_shift _ _).2.2
  off := mass_off _
  diag := mass_diag _
  symm := around_symm
  start := mass_total h
  next u p hp := by
    by_cases hu : 0 < u.2.2 ∧ u.2.2 < m
    · obtain ⟨d,-,rfl⟩ := mem_image.mp hp
      have he : ∑ v ∈ around b u, mass b m A u v = bulk A := by
        rw [sum_around]; simp_rw [inner_mass hu]; rfl
      simp only [adjusted, mul_sub, mul_one, sum_sub_distrib,he]
      have hsum := triangle_mass h hu d
      have hx := h.inner d
      rw [inner_mass hu d]
      have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [mul_sum] at hmul
      refine le_trans (le_of_eq (congrArg (bulk A - ·) (sum_congr rfl
        (fun v _ => mul_left_comm _ _ _)))) ?_
      linarith
    · refine (sum_le_sum fun v _ => ?_).trans ((mass_side h u hu).trans
        (show 15 / 16 ≤ 1 - mass b m E u p by linarith [(h.mass_shift (m := m) u p).2.1]))
      exact mul_le_of_le_one_right (h.mass_bounds _ _).1
        (sub_le_self _ (mul_nonneg (by norm_num) (h.mass_bounds _ _).1))

end FowlerCircuit.Directed
