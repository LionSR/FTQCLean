/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.AmbiguousReadouts
import FTQCLean.FT.Counting.Toric.VoteRecord
import FTQCLean.FT.Noise.Models.DisjointExperiments

/-!
# Paired toric histories with the same raw record

On one row, choose one time for each edge. One history applies errors on
a subset of columns, the other on its complement. The accumulated difference
at a check is nonzero precisely between the times on the incident edges.
Use complementary masks exactly on those intervals. The two histories agree
on every noisy reading and on the final perfect syndrome, yet their final
difference winds around the torus.
-/

open Finset BalancedMask IsLocalStochastic.DisjointExperiments

namespace Toric.Spacetime.Vote.Converse

variable {L T n : ℕ}

/-- A row and a complete temporal block. -/
abbrev Region (L T n : ℕ) := Fin L × Fin (T / (2 * n))

def stamp (b : Fin (T / (2 * n))) (t : Fin (2 * n)) : Fin T :=
  ⟨b.val * (2 * n) + t.val, by
    have h := (Nat.mul_le_mul_right (2 * n) b.isLt).trans (Nat.div_mul_le_self T (2 * n))
    rw [Nat.succ_mul] at h
    omega⟩

private theorem stamp_inj {b c : Fin (T / (2 * n))} {t u : Fin (2 * n)}
    (h : stamp b t = stamp c u) : b = c ∧ t = u := by
  have e : b.val * (2 * n) + t.val = c.val * (2 * n) + u.val := congrArg Fin.val h
  have hb : b = c := by
    rcases lt_trichotomy b.val c.val with lt | eq | gt
    · have hh := Nat.mul_le_mul_right (2 * n) lt
      rw [Nat.succ_mul] at hh
      omega
    · exact Fin.ext eq
    · have hh := Nat.mul_le_mul_right (2 * n) gt
      rw [Nat.succ_mul] at hh
      omega
  subst c
  exact ⟨rfl, Fin.ext (Nat.add_left_cancel e)⟩

def label : Region L T n × Slot (Fin L) n → Location L T
  | (b, .inl (i,t)) => .inl (stamp b.2 t, .inl (i,b.1))
  | (b, .inr (i,t)) => .inr (stamp b.2 t, (i,b.1))

theorem label_inj : Function.Injective (label (L := L) (T := T) (n := n)) := by
  rintro ⟨⟨j,b⟩, ⟨i,t⟩ | ⟨i,t⟩⟩ ⟨⟨k,c⟩, ⟨l,u⟩ | ⟨l,u⟩⟩ h <;>
    simp only [label, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
  all_goals
    obtain ⟨he,rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := stamp_inj he
    simp

/-- Placed history, still expressed in the physical location type. -/
def history (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n) :=
  placed label (faults (finRotate L) C) (b,a)

private theorem data_eq (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n) :
    (history b C a).toLeft =
      C.image (fun i => (stamp b.2 (a.1 i), (Sum.inl (i,b.1) : Edge L))) := by
  ext y
  simp only [history, mem_toLeft, placed, mem_image, faults, Sum.exists, Prod.exists,
    inl_mem_disjSum, inr_mem_disjSum, label, Sum.inl.injEq, reduceCtorEq, and_false,
    exists_false, or_false, mem_meetings]
  constructor
  · rintro ⟨i,t,⟨hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,_,⟨hi,rfl⟩,rfl⟩

private theorem readout_mem (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n)
    (t : Fin T) (i j : Fin L) :
    Sum.inr (t,(i,j)) ∈ history b C a ↔ j = b.1 ∧
      ∃ s, stamp b.2 s = t ∧ between s (a.1 i) (a.1 (finRotate L i)) ∧ s ∈ (a.2 i).val := by
  simp only [history, placed, mem_image, faults, Sum.exists, Prod.exists, inl_mem_disjSum,
    inr_mem_disjSum, label, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
    false_or, flips, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k,s,⟨h,g⟩,he,rfl,rfl⟩
    exact ⟨rfl,s,he,h,g⟩
  · rintro ⟨rfl,s,he,h,g⟩
    exact ⟨i,s,⟨h,g⟩,he,rfl,rfl⟩

/-- The partial logical row at a given time. -/
def wave (b : Region L T n) (x : Fin L → Fin (2 * n)) (k : ℕ) : Edge L → F2
  | .inl (i,j) => if j = b.1 ∧ (stamp b.2 (x i)).val < k then 1 else 0
  | .inr _ => 0

theorem prefix_add (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n) (k : ℕ) :
    prefixData (history b C a).toLeft k + prefixData (history b Cᶜ (opposite a)).toLeft k =
      wave b a.1 k := by
  let f (i : Fin L) := (stamp b.2 (a.1 i), (Sum.inl (i,b.1) : Edge L))
  have inj : Function.Injective f := by
    intro i j h
    exact congrArg Prod.fst (Sum.inl.inj (congrArg Prod.snd h))
  rw [data_eq, data_eq]
  change prefixData (C.image f) k + prefixData (Cᶜ.image f) k = _
  rw [prefixData, prefixData, sum_image inj.injOn, sum_image inj.injOn,
    ← sum_union disjoint_compl_right, union_compl]
  funext e
  rcases e with ⟨i,j⟩ | v
  · simp only [Finset.sum_apply, f, ite_apply, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq,
      Pi.zero_apply, wave]
    rw [sum_eq_single i]
    · split_ifs <;> first | rfl | tauto
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · simp [Finset.sum_apply, f, ite_apply, wave]

private theorem final_prefix (S : Finset (Location L T)) :
    prefixData S.toLeft T = project (ofSet S) := by
  rw [project_eq, prefixData]
  exact sum_congr rfl fun i _ => ite_eq_left i.1.isLt

theorem project_add (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n) :
    project (ofSet (history b C a)) + project (ofSet (history b Cᶜ (opposite a))) =
      loops (b.1,b.1) (1,0) := by
  rw [← final_prefix, ← final_prefix, prefix_add]
  funext e
  rcases e with ⟨i,j⟩ | v
  · simp [wave, loops, (stamp b.2 (a.1 i)).isLt]
  · simp [wave, loops]

private theorem readout_add (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n)
    (t : Fin T) (i j : Fin L) :
    (ofSet (history b C a)).readout t (i,j) +
      (ofSet (history b Cᶜ (opposite a))).readout t (i,j) =
      boundary (wave b a.1 (t.val + 1)) (i,j) := by
  simp only [ofSet, F2.indicator_apply, readout_mem, boundary, LinearMap.coe_mk, AddHom.coe_mk,
    wave, add_zero]
  by_cases h : ∃ s, stamp b.2 s = t
  · obtain ⟨s,rfl⟩ := h
    have he (u) : stamp b.2 u = stamp b.2 s ↔ u = s :=
      ⟨fun e => (stamp_inj e).2,fun e => e ▸ rfl⟩
    have ht (u) : (stamp b.2 u).val < (stamp b.2 s).val + 1 ↔ u ≤ s := by
      simp only [stamp, Fin.le_def]
      omega
    simp only [he, exists_eq_left, ht, opposite, Equiv.coe_fn_mk, BalancedMask.flip,
       mem_compl, between]
    by_cases hj : j = b.1
    · by_cases h₁ : a.1 i ≤ s <;> by_cases h₂ : a.1 (finRotate L i) ≤ s <;>
        by_cases h₃ : s ∈ (a.2 i).val <;> simp [-finRotate_apply, hj, h₁, h₂, h₃, F2.add_self]
    · simp [hj]
  have outside : t.val < b.2.val * (2 * n) ∨ b.2.val * (2 * n) + 2 * n ≤ t.val := by
    by_contra! he
    apply h
    refine ⟨⟨t.val - b.2.val * (2 * n), by omega⟩,Fin.ext ?_⟩
    simp only [stamp]
    omega
  have ht (u) : (stamp b.2 u).val < t.val + 1 ↔ b.2.val * (2 * n) ≤ t.val := by
    simp only [stamp]
    omega
  simp [not_exists.mp h, ht, F2.add_self]

/-- Equality includes the perfect last sample and all the noisy samples,
including those before and after the chosen block. -/
theorem record_eq (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n) :
    record (ofSet (history b C a)) = record (ofSet (history b Cᶜ (opposite a))) := by
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k =>
    cases k using Fin.lastCases with
    | last =>
      funext v
      rw [Fin.succ_last, record_final, record_final, ← CharTwo.add_eq_zero,
        ← Pi.add_apply, ← map_add, project_add, boundary_loops]
      rfl
    | cast t =>
      funext ⟨i,j⟩
      change record _ (sample t) _ = record _ (sample t) _
      rw [sample_eq, sample_eq, ← CharTwo.add_eq_zero, add_add_add_comm,
        ← Pi.add_apply, ← map_add, prefix_add, readout_add, F2.add_self]

/-- Every decoder that sees only the record fails on at least one arm. -/
theorem miss (hL : 2 ≤ L) (d : (Fin (T + 2) → Site L → F2) → Edge L → F2)
    (b : Region L T n) (C : Finset (Fin L)) (a : Draw (Fin L) n) :
    let bad := fun S : Finset (Location L T) =>
      project (ofSet S) + d (record (ofSet S)) ∉ (toricCode L hL).C_Z
    bad (history b C a) ∨ bad (history b Cᶜ (opposite a)) := by
  dsimp only
  by_contra! h
  rw [record_eq, correction_iff hL (b.1,b.1), correction_iff hL (b.1,b.1)] at h
  have he := congrArg (winding (b.1,b.1)) (project_add b C a)
  rw [map_add, h.1.2, h.2.2, winding_loops, CharTwo.add_self_eq_zero] at he
  exact zero_ne_one (congrArg Prod.fst he : (0 : F2) = 1)

end Toric.Spacetime.Vote.Converse
