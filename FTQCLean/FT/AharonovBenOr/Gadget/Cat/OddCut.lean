/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.PreparationLedger

/-!
# An exact cut at any copy of an odd edge

The order distinguishes earlier from later copies of the shared edge.
After this cut no even edge is visited again.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

structure Split (j : Fin m) (k : Fin n) where
  pre : List (Cell n m)
  post : List (Cell n m)
  eqn : order n m = pre ++ (j, k) :: post
  before : ∀ i, (i, k) ∈ pre → i < j
  after : ∀ i, (i, k) ∈ post → j < i
  odd : ∀ c ∈ post, c.2.val % 2 ≠ 0

theorem split_exists (j : Fin m) (k : Fin n) (hk : k.val % 2 ≠ 0) : Nonempty (Split j k) := by
  let ev := (List.finRange n).filter fun e => e.val % 2 == 0
  let od := (List.finRange n).filter fun e => !(e.val % 2 == 0)
  have he : k ∈ od := by simp [od, hk]
  obtain ⟨p, q, ho⟩ := List.append_of_mem he
  obtain ⟨u, v, hj⟩ := List.append_of_mem (List.mem_finRange j)
  have ho' : edges n = (ev ++ p) ++ k :: q := by
    change ev ++ od = _
    rw [ho, List.append_assoc]
  have hn := (edges_perm n).nodup_iff.mpr (List.nodup_finRange n)
  rw [ho', List.nodup_append, List.nodup_cons] at hn
  have hr := List.pairwise_lt_finRange m
  rw [hj, List.pairwise_append, List.pairwise_cons] at hr
  let block (e : Fin n) := (List.finRange m).map (·, e)
  refine ⟨⟨(ev ++ p).flatMap block ++ u.map (·, k),
    v.map (·, k) ++ q.flatMap block, ?_, ?_, ?_, ?_⟩⟩
  · change (edges n).flatMap block = _
    rw [ho', List.flatMap_append, List.flatMap_cons, show block k =
      u.map (·, k) ++ (j, k) :: v.map (·, k) by simp [block, hj]]
    simp [List.append_assoc]
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hi
      obtain ⟨_, _, h⟩ := List.mem_map.mp hx
      exact False.elim (hn.2.2 _ he _ (List.mem_cons_self ..) (congrArg Prod.snd h))
    · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hi
      have hi' : a = i := congrArg Prod.fst heq
      exact hi' ▸ hr.2.2 _ ha j (List.mem_cons_self ..)
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hi
      have hi' : a = i := congrArg Prod.fst heq
      exact hi' ▸ hr.2.1.1 _ ha
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hi
      obtain ⟨_, _, h⟩ := List.mem_map.mp hx
      have he' : e = k := congrArg Prod.snd h
      exact False.elim (hn.2.1.1 (he' ▸ he))
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      exact hk
    · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hc
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      have hm : e ∈ od := ho.symm ▸ List.mem_append_right p (List.mem_cons_of_mem k he)
      simpa using (List.mem_filter.mp hm).2

namespace Split

variable {j : Fin m} {k : Fin n}

theorem pre_ne (s : Split j k) (c : Cell n m) (hc : c ∈ s.pre) : c ≠ (j, k) := by
  rintro rfl
  exact lt_irrefl j (s.before j hc)

theorem post_ne (s : Split j k) (c : Cell n m) (hc : c ∈ s.post) : c ≠ (j, k) := by
  rintro rfl
  exact lt_irrefl j (s.after j hc)

theorem observe (s : Split j k) (x y : Site n → Bool) (d : Hardware n m)
    (h : ∀ c, c ≠ (j, k) → ∀ a, d (.inr (c, a)) = zero)
    (ha : ∀ t : Bank n m, t.cat = x →
      (sample d t (j, k)).cat = y ∧ (sample d t (j, k)).tape (j, k) = true) :
    (scan d x).cat = y ∧ ∀ c : Cell n m, (scan d x).tape c =
      if c ∈ s.post then compareTarget (y c.2.castSucc) (y c.2.succ) false
      else if c = (j, k) then true
      else compareTarget (x c.2.castSucc) (x c.2.succ) false := by
  let z : Bank n m := ⟨x, fun _ => false⟩
  let t := s.pre.foldl (sample d) z
  let u := sample d t (j, k)
  have hb := quiet_block (d := d) z s.pre (fun c hc => h c (s.pre_ne c hc))
  have hm := ha t hb.1
  have he := quiet_block (d := d) u s.post (fun c hc => h c (s.post_ne c hc))
  have hex : scan d x = s.post.foldl (sample d) u := by
    unfold scan
    rw [s.eqn, List.foldl_append, List.foldl_cons]
  rw [hex]
  refine ⟨he.1.trans hm.1, fun c => ?_⟩
  have hcat : u.cat = y := hm.1
  rw [he.2, hcat]
  by_cases hp : c ∈ s.post
  · simp [hp]
  rw [ite_eq_right hp, ite_eq_right hp]
  by_cases hc : c = (j, k)
  · rw [ite_eq_left hc, hc]
    exact hm.2
  have hm' := mem_order c
  rw [s.eqn, List.mem_append, List.mem_cons] at hm'
  have hpre := hm'.resolve_right (not_or.mpr ⟨hc, hp⟩)
  have hut : u.tape c = t.tape c := by simp [u, sample, hc]
  rw [hut, ite_eq_right hc]
  exact (hb.2 c).trans (ite_eq_left hpre)

end Split

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
