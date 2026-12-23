/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.OddCut
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Negative controls for edge-major verification

One early X can hide a moving wall in an arbitrary input. In the actual
factory that input itself needs a preparation fault. A different example
below starts from the clean fanout and separates *private* check bits.
Neither example concerns the polynomial verifier of the SIAM version.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

open Finset

def flip (j : Fin m) (k : Fin n) (a : Pin) : Hardware n m :=
  packet {Sum.inr ((j, k), a)} (fun _ => ⟨true, false, false⟩)

theorem flip_elsewhere (j : Fin m) (k : Fin n) (a : Pin) (c : Cell n m)
    (hc : c ≠ (j, k)) (q : Pin) : flip j k a (.inr (c, q)) = zero := by
  simp [flip, packet, hc]

theorem flip_check (j : Fin m) (k : Fin n) (a : Pin)
    (hb : a ≠ .blank) (hc : a ≠ .conjunct) (x : Site n → Bool) (i : Fin m) :
    flag (flip j k a) x i = true ↔ ∀ e, (scan (flip j k a) x).tape (i, e) = true := by
  refine quiet_conjunction _ _ ?_ (fun _ => ?_) (fun _ => ?_) <;>
    simp [flip, packet, Ne.symm hb, Ne.symm hc]

def wall (n t : ℕ) (i : Site n) : Bool := decide (t ≤ i.val)

theorem wall_edge (t : ℕ) (e : Fin n) (h : e.val + 1 ≠ t) :
    compareTarget (wall n t e.castSucc) (wall n t e.succ) false = true := by
  simp only [compareTarget_eq, Bool.false_xor, beq_iff_eq, wall, Fin.val_castSucc, Fin.val_succ]
  exact decide_eq_decide.mpr (by omega)

theorem wait_flips (j : Fin m) (k : Fin n) (s : Bank n m)
    (h : s.cat = wall n (k.val + 1)) :
    (sample (flip j k .leftWait) s (j, k)).cat = wall n k.val ∧
      (sample (flip j k .leftWait) s (j, k)).tape (j, k) = true := by
  have hl : s.cat k.castSucc = false := by simp [h, wall]
  have hr : s.cat k.succ = true := by simp [h, wall]
  simp only [sample, hl, hr, ite_true]
  suffices (fun i => (decide (i = k.castSucc) || (decide (i = k.succ) || s.cat i))) =
      wall n k.val by
    simpa [gates, flip, packet, zero, NativeX.eval, translate, positive, invertLeft,
      invertRight, toffoliTarget] using this
  funext i
  by_cases hi : i = k.castSucc
  · subst i
    simp [wall]
  have hn : i.val ≠ k.val := fun h' => hi (Fin.ext h')
  by_cases he : i = k.succ
  · subst i
    simp [wall]
  simp only [hi, he, decide_false, Bool.false_or, h, wall]
  exact decide_eq_decide.mpr (by omega)

/-- A single pre-comparison wait on lane zero and the left endpoint
moves a wall at odd edge k onto the previously sampled even edge. -/
theorem moving_wall [NeZero m] (k : Fin n) (hk : k.val % 2 ≠ 0) :
    let d := flip (0 : Fin m) k .leftWait
    let x := wall n (k.val + 1)
    (scan d x).cat = wall n k.val ∧ ∀ j, flag d x j = true := by
  obtain ⟨s⟩ := split_exists (0 : Fin m) k hk
  let d := flip (0 : Fin m) k .leftWait
  let x := wall n (k.val + 1)
  have ho := s.observe x (wall n k.val) d (flip_elsewhere _ _ _) (wait_flips _ _)
  refine ⟨ho.1, fun j => (flip_check _ _ _ (by decide) (by decide) _ _).mpr (fun e => ?_)⟩
  rw [ho.2]
  split
  · rename_i hp
    have he : e.val % 2 ≠ 0 := s.odd _ hp
    exact wall_edge _ e (by omega)
  · split
    · rfl
    · rename_i hp hc
      have hne : e ≠ k := by
        rintro rfl
        have hm := mem_order (j, e)
        rw [s.eqn, List.mem_append, List.mem_cons] at hm
        have hpre := hm.resolve_right (not_or.mpr ⟨hc, hp⟩)
        exact (Nat.not_lt_zero _) (s.before j hpre)
      exact wall_edge _ e (by omega)

/-- Counting the two constant subintervals is enough to lower bound
distance from *either* constant, without choosing a decoding convention. -/
theorem distance_lower_bound (k : Fin n) (hs : 2 * k.val + 1 ≤ n) (x : Site n → Bool)
    (b : Bool) (hl : ∀ i, i.val < k.val → x i = b)
    (hr : ∀ i, k.val < i.val → x i = !b)
    (D : Finset (Site n)) (z : Bool) (hz : ∀ i ∉ D, x i = z) : k.val ≤ D.card := by
  let f (i : Fin k.val) : Site n :=
    if b = z then ⟨k.val + 1 + i.val, by omega⟩ else ⟨i.val, by omega⟩
  have hf (i : Fin k.val) : f i ∈ D := by
    by_contra ha
    have he := hz (f i) ha
    by_cases h : b = z
    · rw [hr (f i) (by simp [f, h]; omega)] at he
      simp [h] at he
    · exact h ((hl (f i) (by simp [f, h])).symm.trans he)
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_cases hb : b = z <;> simpa [f, hb] using congrArg Fin.val h
  have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin k.val)))
    (t := D) f (fun i _ => hf i) hinj.injOn
  simpa using hcard

/-- All m flags pass but the final control distance is at least h−1,
for every even h ≥ 4, with 2h controls. The input is external here. -/
theorem flags_insufficient (m h : ℕ) [NeZero m] (hh : 4 ≤ h) (he : h % 2 = 0) :
    let k : Fin (2 * h - 1) := ⟨h - 1, by omega⟩
    let d := flip (0 : Fin m) k .leftWait
    (∀ j, flag d (wall _ h) j = true) ∧
    ∀ (D : Finset (Site (2 * h - 1))) z, (∀ i ∉ D, (scan d (wall _ h)).cat i = z) →
      h - 1 ≤ D.card := by
  intro k d
  have hk : k.val + 1 = h := by simp [k]; omega
  have ho : (scan d (wall _ h)).cat = wall _ k.val ∧ ∀ j, flag d (wall _ h) j = true := by
    have hv := moving_wall (m := m) k (by omega)
    simp only [hk] at hv
    exact hv
  refine ⟨ho.2, fun D z hz => ?_⟩
  rw [ho.1] at hz
  refine distance_lower_bound k (by omega) (wall _ k.val) false ?_ ?_ D z hz
  · intro i hi
    simp [wall, not_le.mpr hi]
  · intro i hi
    simp [wall, hi.le]

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
