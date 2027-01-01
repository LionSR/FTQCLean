/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.SwitchSites
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A clock with independently programmable pair order

An embedding of the row numbers into ports times rounds gives
a pair clock by adding the two row numbers modulo `r`. Use two
consecutive ticks per round. Each port makes a shared gate and a
private gate, choosing their order by one binary variable. Every
assignment has the same load at every tick.
-/

open Finset

namespace PauliReadout

/-- The pair clock also books two private slots for `j = k`.
They simplify the capacity formula but are real interactions. -/
abbrev SwitchClock (r c b : ℕ) := Fin r ↪ Fin c × Fin b

namespace SwitchClock

variable {r c b T t : ℕ}
  (f : SwitchClock r c b) (x : Fin r → Fin r → F2)

theorem exists_clock (hr : r ≤ b * c) : Nonempty (SwitchClock r c b) := by
  apply Function.Embedding.nonempty_of_card_le
  rwa [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- A one in the upper triangle requests the common site first
for the lower numbered row. -/
def first (j k : Fin r) : Bool :=
  if j < k then decide (x j k = 1) else decide (x k j ≠ 1)

/-- The schedule for row `j`. Ordinary work on these sites ends
by `T`, and the switch clock starts at that time. -/
def time (T : ℕ) (j : Fin r) (u : Fin r × Bool) : ℕ :=
  T + 2 * (f (j + u.1)).2.val + if u.2 = first x j u.1 then 0 else 1

theorem bounds (j : Fin r) (u : Fin r × Bool) :
    T ≤ time f x T j u ∧ time f x T j u < T + 2 * b := by
  have := (f (j + u.1)).2.isLt
  unfold time
  split <;> omega

theorem order {j k : Fin r} (hj : j < k) :
    (time f x T j (k, true) < time f x T k (j, true) ↔ x j k = 1) ∧
      time f x T j (k, true) ≠ time f x T k (j, true) := by
  simp only [time, first, hj, hj.not_gt, ↓reduceIte, add_comm k j]
  by_cases hh : x j k = 1 <;> simp [hh]

/-- The reference assignment uses the Boolean directly. -/
def reference (T : ℕ) (j : Fin r) (u : Fin r × Bool) : ℕ :=
  T + 2 * (f (j + u.1)).2.val + if u.2 then 0 else 1

def load (T : ℕ) (j : Fin r) (t : ℕ) :=
  #(univ.filter fun u : Fin r × Bool => reference f T j u = t)

theorem load_eq (j : Fin r) :
    #(univ.filter fun u : Fin r × Bool => time f x T j u = t) = load f T j t := by
  let e : Fin r × Bool → Fin r × Bool := fun u => (u.1, decide (u.2 = first x j u.1))
  have hi : Function.Involutive e := by
    rintro ⟨k, a⟩
    dsimp only [e]
    cases a <;> cases first x j k <;> rfl
  have he (u : Fin r × Bool) : reference f T j (e u) = time f x T j u := by
    simp [reference, time, e]
  refine card_bij (fun u _ => e u) (fun u hu => mem_filter.mpr
    ⟨mem_univ _, (he u).trans (mem_filter.mp hu).2⟩) (fun _ _ _ _ hu => hi.injective hu) ?_
  intro u hu
  refine ⟨e u, mem_filter.mpr ⟨mem_univ _, ?_⟩, hi u⟩
  rw [← he, hi]
  exact (mem_filter.mp hu).2

theorem load_le (j : Fin r) : load f T j t ≤ c := by
  unfold load
  refine le_trans (b := #(univ : Finset (Fin c))) ?_ (by simp)
  refine card_le_card_of_injOn (fun u => (f (j + u.1)).1) (fun _ _ => mem_univ _) ?_
  rintro ⟨k, a⟩ hk ⟨l, d⟩ hl he
  have hh := (mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm
  dsimp only [reference] at hh
  have hu : (f (j + k)).2 = (f (j + l)).2 := by
    apply Fin.ext
    split_ifs at hh <;> omega
  have hkl := add_left_cancel (f.injective (Prod.ext he hu))
  change k = l at hkl
  subst l
  cases a <;> cases d <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
    true_and] <;> omega

theorem before (j : Fin r) (ht : t < T) : load f T j t = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u _ he => ?_)
  unfold reference at he
  omega

theorem total (T : ℕ) (j : Fin r) : ∑ t ∈ range (T + 2 * b), load f T j t = 2 * r := by
  have hh (u : Fin r × Bool) : reference f T j u < T + 2 * b := by
    have := (f (j + u.1)).2.isLt
    unfold reference
    split <;> omega
  simp only [load, card_filter]
  rw [sum_comm]
  simp [sum_ite_eq, hh, mul_comm r 2]

end SwitchClock
end PauliReadout
