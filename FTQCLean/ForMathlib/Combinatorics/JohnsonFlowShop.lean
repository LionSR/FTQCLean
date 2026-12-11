/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Sort
import Mathlib.Order.Basic

/-!
# Johnson's rule for the two-machine flow shop

Jobs (labelled by natural numbers) are processed first on machine 1 (time `a j`) and then on
machine 2 (time `b j`), in the same order on both machines. Processing the jobs in the order
`l` from the state `(c₁, c₂)` (the times at which the two machines become free) gives
`run l (c₁, c₂)`; the **makespan** of `l` is the finishing time of machine 2.

* `JohnsonFlowShop.swap_le`: if `min (a i) (b j) ≤ min (a j) (b i)` then doing `i` right
  before `j` is no worse than `j` right before `i`, from every state (Johnson's exchange
  inequality).
* `JohnsonFlowShop.run_insertionSort_le`: insertion sort with respect to Johnson's order never
  increases the finishing times.
* `JohnsonFlowShop.johnson_optimal` (Johnson 1954): a schedule which lists first the jobs with
  `a ≤ b` by nondecreasing `a`, then the remaining jobs by nonincreasing `b` (ties broken by
  label), has minimum makespan among all orderings of the same jobs.

## References

* S. M. Johnson, *Optimal two- and three-stage production schedules with setup times
  included*, Naval Res. Logist. Quart. 1 (1954).
-/

namespace JohnsonFlowShop

open List

variable (a b : ℕ → ℕ)

/-- Processing job `x` from the state `(c₁, c₂)`. -/
def T (x : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.1 + a x, max s.2 (s.1 + a x) + b x)

/-- Processing a list of jobs in order. -/
def run : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], s => s
  | x :: l, s => run l (T a b x s)

/-- The makespan of an ordering. -/
def makespan (l : List ℕ) : ℕ := (run a b l (0, 0)).2

theorem T_mono (x : ℕ) {s s' : ℕ × ℕ} (h : s ≤ s') : T a b x s ≤ T a b x s' := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [T] <;> omega

theorem run_mono : ∀ (l : List ℕ) {s s' : ℕ × ℕ}, s ≤ s' → run a b l s ≤ run a b l s'
  | [], _, _, h => h
  | x :: l, _, _, h => run_mono l (T_mono a b x h)

/-- **Johnson's exchange inequality.** -/
theorem swap_le {i j : ℕ} (h : min (a i) (b j) ≤ min (a j) (b i)) (s : ℕ × ℕ) :
    T a b j (T a b i s) ≤ T a b i (T a b j s) := by
  constructor <;> simp only [T] <;> omega

/-- Johnson's order: jobs with `a ≤ b` first by nondecreasing `a`, then the others by
nonincreasing `b`; ties broken by label. -/
def R (i j : ℕ) : Prop :=
  if a i ≤ b i then (a j ≤ b j → a i < a j ∨ (a i = a j ∧ i ≤ j))
  else b j < a j ∧ (b j < b i ∨ (b j = b i ∧ i ≤ j))

instance : DecidableRel (R a b) := fun i j => by unfold R; infer_instance

instance : Std.Total (R a b) where
  total i j := by unfold R; split_ifs <;> omega

instance : IsTrans ℕ (R a b) where
  trans i j k := by unfold R; split_ifs <;> omega

theorem R_antisymm {i j : ℕ} (h : R a b i j) (h' : R a b j i) : i = j := by
  unfold R at h h'; split_ifs at h h' <;> omega

theorem R_cond {i j : ℕ} (h : R a b i j) : min (a i) (b j) ≤ min (a j) (b i) := by
  unfold R at h; split_ifs at h <;> omega

theorem run_orderedInsert_le (x : ℕ) :
    ∀ (l : List ℕ) (s : ℕ × ℕ), run a b (orderedInsert (R a b) x l) s ≤ run a b (x :: l) s
  | [], _ => le_rfl
  | y :: l, s => by
    by_cases hxy : R a b x y
    · rw [orderedInsert_cons_of_le _ _ hxy]
    · rw [orderedInsert_of_not_le _ _ hxy]
      have hyx : R a b y x := (Std.Total.total x y).resolve_left hxy
      calc run a b (orderedInsert (R a b) x l) (T a b y s)
          ≤ run a b (x :: l) (T a b y s) := run_orderedInsert_le x l _
        _ = run a b l (T a b x (T a b y s)) := rfl
        _ ≤ run a b l (T a b y (T a b x s)) := run_mono a b l (swap_le a b (R_cond a b hyx) s)

/-- Insertion sort by Johnson's order never increases the finishing times. -/
theorem run_insertionSort_le :
    ∀ (l : List ℕ) (s : ℕ × ℕ), run a b (insertionSort (R a b) l) s ≤ run a b l s
  | [], _ => le_rfl
  | x :: l, s => by
    rw [insertionSort_cons]
    calc run a b (orderedInsert (R a b) x (insertionSort (R a b) l)) s
        ≤ run a b (x :: insertionSort (R a b) l) s := run_orderedInsert_le a b x _ s
      _ = run a b (insertionSort (R a b) l) (T a b x s) := rfl
      _ ≤ run a b l (T a b x s) := run_insertionSort_le l _

/-- The Johnson ordering of `l` is the unique `R`-sorted rearrangement of `l`. -/
theorem eq_insertionSort {L l : List ℕ} (hL : L.Pairwise (R a b)) (hp : L ~ l) :
    L = insertionSort (R a b) l :=
  Perm.eq_of_pairwise (fun _ _ _ _ h h' => R_antisymm a b h h') hL
    (pairwise_insertionSort (R a b) l) (hp.trans (perm_insertionSort (R a b) l).symm)

/-- **Johnson's theorem.** A rearrangement of the jobs sorted by Johnson's order finishes every
machine no later than any other rearrangement, from every starting state. -/
theorem johnson_run_le {L l : List ℕ} (hL : L.Pairwise (R a b)) (hp : L ~ l) (s : ℕ × ℕ) :
    run a b L s ≤ run a b l s := by
  rw [eq_insertionSort a b hL hp]
  exact run_insertionSort_le a b l s

/-- **Johnson's theorem** (makespan form). -/
theorem johnson_optimal {L l : List ℕ} (hL : L.Pairwise (R a b)) (hp : L ~ l) :
    makespan a b L ≤ makespan a b l :=
  (johnson_run_le a b hL hp (0, 0)).2

/-- A Johnson ordering of any job list exists. -/
theorem exists_johnson (l : List ℕ) : ∃ L, L.Pairwise (R a b) ∧ L ~ l ∧
    ∀ l', l' ~ l → makespan a b L ≤ makespan a b l' :=
  ⟨insertionSort (R a b) l, pairwise_insertionSort _ l, perm_insertionSort _ l,
    fun _ hl' => johnson_optimal a b (pairwise_insertionSort _ l)
      ((perm_insertionSort _ l).trans hl'.symm)⟩

end JohnsonFlowShop
