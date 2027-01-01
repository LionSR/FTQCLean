/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.StreamingDecoder

/-!
# Spreading the recent syndrome with nearest-neighbour signals

Every site of `(ℤ/L)^D` keeps the inputs of the sites `x + k`, `|k i| ≤ r`, of the last rounds, each
with a delay equal to the length `∑ |k i|` of a path to it (`flood`). The new content is determined
by the new input at the site and the contents of the site and its neighbours (`flood_succ`), because
the entry for `k ≠ 0` was the entry of a neighbour nearer to `x + k` one round before.

So every function of the inputs in a window can be computed by a machine with nearest-neighbour
signals, with one bit for every position of the window (`eq_of_flood_eq`, `readFlood_flood`).
-/

open Finset

namespace LocalDecoder.Memory

open Torus

variable {D L T : ℕ}

/-- The displacement with the index `k`. -/
def disp {r : ℕ} (k : Fin D → Fin (2 * r + 1)) (i : Fin D) : ℤ := (k i : ℤ) - r

/-- The number of steps of a displacement. -/
def len1 (d : Fin D → ℤ) : ℕ := ∑ i, (d i).natAbs

/-- The site at the displacement `d`. -/
def moved (x : Site D L) (d : Fin D → ℤ) : Site D L := fun i => x i + (d i : ZMod L)

/-- The inputs known to the site `x` after `t` rounds. -/
def flood (r W : ℕ) (σ : Vert D L T → F2) (t : ℕ) (x : Site D L) (k : Fin D → Fin (2 * r + 1))
    (a : Fin W) : F2 :=
  if len1 (disp k) + a < t then input σ (t - 1 - (len1 (disp k) + a)) (moved x (disp k)) else 0

theorem flood_zero (r W : ℕ) (σ : Vert D L T → F2) (x : Site D L) : flood r W σ 0 x = 0 := by
  funext k a
  exact ite_eq_right (Nat.not_lt_zero _)

/-- One step towards zero. -/
def nearer (d : ℤ) : ℤ := if 0 < d then d - 1 else d + 1

/-- The direction of the step. -/
def stepSign (d : ℤ) : ℤ := if 0 < d then 1 else -1

theorem natAbs_nearer {d : ℤ} (hd : d ≠ 0) : (nearer d).natAbs + 1 = d.natAbs := by
  unfold nearer; split_ifs <;> omega

theorem stepSign_add_nearer (d : ℤ) : stepSign d + nearer d = d := by
  unfold nearer stepSign; split_ifs <;> ring

theorem len1_update {d : Fin D → ℤ} {i : Fin D} (hd : d i ≠ 0) :
    len1 (Function.update d i (nearer (d i))) + 1 = len1 d := by
  unfold len1
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun i => (d i).natAbs) (mem_univ i),
    Function.update_self, ← natAbs_nearer hd]
  have h : ∑ j ∈ univ.erase i, (Function.update d i (nearer (d i)) j).natAbs =
      ∑ j ∈ univ.erase i, (d j).natAbs := sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.1 hj).1]
  rw [h]
  ring

/-- The neighbour in the direction `i`. -/
def stepSite (x : Site D L) (i : Fin D) (s : ℤ) : Site D L := x + Pi.single i (s : ZMod L)

theorem siteAdj_stepSite (x : Site D L) (i : Fin D) (d : ℤ) :
    SiteAdj x (stepSite x i (stepSign d)) := by
  refine ⟨i, ?_⟩
  unfold stepSite stepSign
  split_ifs
  · left; simp
  · right
    rw [add_assoc, ← Pi.single_add]
    simp

theorem moved_stepSite (x : Site D L) (d : Fin D → ℤ) (i : Fin D) :
    moved (stepSite x i (stepSign (d i))) (Function.update d i (nearer (d i))) = moved x d := by
  funext j
  unfold moved stepSite
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Pi.add_apply, Pi.single_eq_same, add_assoc, ← Int.cast_add,
      stepSign_add_nearer]
  · rw [Function.update_of_ne hj, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]

/-- **The contents spread with nearest-neighbour signals.** -/
theorem flood_succ (r W : ℕ) {σ σ' : Vert D L T → F2} {t : ℕ} {x : Site D L}
    (hin : input σ t x = input σ' t x)
    (h : ∀ x', x' = x ∨ SiteAdj x x' → flood r W σ t x' = flood r W σ' t x') :
    flood r W σ (t + 1) x = flood r W σ' (t + 1) x := by
  funext k a
  by_cases hk : ∃ i, disp k i ≠ 0
  · -- the entry comes from a neighbour
    obtain ⟨i, hi⟩ := hk
    have hr : ((nearer (disp k i) + r).toNat) < 2 * r + 1 := by
      have := (k i).isLt
      unfold nearer disp at *
      split_ifs <;> omega
    set k' : Fin D → Fin (2 * r + 1) :=
      Function.update k i ⟨(nearer (disp k i) + r).toNat, hr⟩ with hk'
    have hdisp : disp k' = Function.update (disp k) i (nearer (disp k i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        unfold disp
        rw [hk', Function.update_self]
        have := (k j).isLt
        unfold disp at hi
        simp only [nearer, disp]
        split_ifs <;> omega
      · rw [Function.update_of_ne hj]
        unfold disp
        rw [hk', Function.update_of_ne hj]
    have hlen := len1_update hi
    rw [← hdisp] at hlen
    have key : ∀ ρ : Vert D L T → F2, flood r W ρ (t + 1) x k a =
        flood r W ρ t (stepSite x i (stepSign (disp k i))) k' a := fun ρ => by
      unfold flood
      rw [hdisp, moved_stepSite, ← hdisp, ← hlen]
      by_cases hc : len1 (disp k') + a < t
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hc, ite_eq_right (by omega)]
    rw [key σ, key σ', h _ (Or.inr (siteAdj_stepSite x i _))]
  · -- the inputs of the site itself
    push Not at hk
    have h0 : len1 (disp k) = 0 := sum_eq_zero fun i _ => by rw [hk i]; rfl
    have hx : moved x (disp k) = x := funext fun i => by simp [moved, hk i]
    by_cases ha : (a : ℕ) = 0
    · unfold flood
      rw [h0, ha, hx, ite_eq_left (by omega), ite_eq_left (by omega)]
      exact hin
    · have key : ∀ ρ : Vert D L T → F2, flood r W ρ (t + 1) x k a =
          flood r W ρ t x k ⟨a - 1, by omega⟩ := fun ρ => by
        unfold flood
        rw [h0, hx]
        by_cases hc : (a : ℕ) - 1 < t
        · rw [ite_eq_left (by omega), ite_eq_left (by simp only; omega)]
          congr 1
          simp only
          omega
        · rw [ite_eq_right (by omega), ite_eq_right (by simp only; omega)]
      rw [key σ, key σ', h x (Or.inl rfl)]

/-- The site `x` knows the input `v` after `t` rounds. -/
def Known (r W t : ℕ) (x : Site D L) (v : Vert D L T) : Prop :=
  ∃ (k : Fin D → Fin (2 * r + 1)) (a : Fin W), v.1 = moved x (disp k) ∧
    (v.2 : ℕ) + (len1 (disp k) + a) + 1 = t

theorem flood_apply {r W t : ℕ} (σ : Vert D L T → F2) {x : Site D L} {v : Vert D L T}
    {k : Fin D → Fin (2 * r + 1)} {a : Fin W} (h1 : v.1 = moved x (disp k))
    (h2 : (v.2 : ℕ) + (len1 (disp k) + a) + 1 = t) : flood r W σ t x k a = σ v := by
  have h3 := v.2.isLt
  unfold flood
  rw [ite_eq_left (by omega), show t - 1 - (len1 (disp k) + a) = v.2 by omega, ← h1]
  unfold input
  rw [dite_eq_left (by omega)]

/-- Equal contents mean equal inputs in the window. -/
theorem eq_of_flood_eq {r W t : ℕ} {σ σ' : Vert D L T → F2} {x : Site D L}
    (h : flood r W σ t x = flood r W σ' t x) {v : Vert D L T} (hv : Known r W t x v) :
    σ v = σ' v := by
  obtain ⟨k, a, h1, h2⟩ := hv
  rw [← flood_apply σ h1 h2, ← flood_apply σ' h1 h2, h]

open Classical in
/-- The inputs that can be read from a content. -/
noncomputable def readFlood {r W : ℕ} (T t : ℕ) (x : Site D L)
    (K : (Fin D → Fin (2 * r + 1)) → Fin W → F2) (v : Vert D L T) : F2 :=
  if h : Known r W t x v then K h.choose h.choose_spec.choose else 0

theorem readFlood_flood {r W t : ℕ} (σ : Vert D L T → F2) {x : Site D L} {v : Vert D L T}
    (hv : Known r W t x v) : readFlood T t x (flood r W σ t x) v = σ v := by
  unfold readFlood
  rw [dite_eq_left hv]
  exact flood_apply σ hv.choose_spec.choose_spec.1 hv.choose_spec.choose_spec.2

/-- All inputs within distance `ρ` that are neither too new nor too old are known. -/
theorem known_of_near {r W t ρ : ℕ} (hρ : ρ ≤ r) {x : Site D L} {v : Vert D L T}
    (h : Near ρ x v.1) (h1 : (v.2 : ℕ) + D * ρ + 1 ≤ t) (h2 : t ≤ v.2 + W) :
    Known r W t x v := by
  choose d hd hdx using h
  have hd' : ∀ i, -(ρ : ℤ) ≤ d i ∧ d i ≤ ρ := fun i => abs_le.1 (hd i)
  set k : Fin D → Fin (2 * r + 1) := fun i =>
    ⟨(d i + r).toNat, by have := hd' i; omega⟩ with hk
  have hdisp : disp k = d := funext fun i => by
    have := hd' i
    simp only [disp, hk]
    omega
  have hlen : len1 (disp k) ≤ D * ρ := by
    rw [hdisp]
    calc len1 d ≤ ∑ _i : Fin D, ρ := sum_le_sum fun i _ => by have := hd' i; omega
      _ = D * ρ := by simp
  refine ⟨k, ⟨t - 1 - v.2 - len1 (disp k), by omega⟩, ?_, by simp only; omega⟩
  rw [hdisp]
  exact funext hdx

end LocalDecoder.Memory
