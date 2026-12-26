/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Pairing
import FTQCLean.ForMathlib.Computability.PolyTimeMachine

/-!
# Ranges, quantifiers over lists and pairing in polynomial time

More closure properties of the functions computable in polynomial time.

## Main statements

* `BitTime.Fast.range`: the list `0, …, n - 1`, for `n` in unary.
* `BitTime.Fast.list_all`, `BitTime.Fast.list_any`: tests of all elements, or of some element,
  of a list.
* `BitTime.Fast.fixed_flatMap`: the concatenation of a fixed number of computed lists.
* `BitTime.Fast₂.natPair`: the pairing function of Mathlib, in unary.
-/

namespace FTQCLean.BitTime

variable {α β γ ι : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}

theorem Fast.nil : Fast a (lists c) fun _ => ([] : List γ) :=
  Fast.const []

theorem Fast.singleton {f : α → γ} (hf : Fast a c f) : Fast a (lists c) fun x => [f x] :=
  Fast₂.cons.comp hf Fast.nil

/-- The list `n - 1, …, 0` is computed by counting up. -/
theorem Fast.range {n : α → ℕ} (hn : Fast a unary n) :
    Fast a (lists unary) fun x => List.range (n x) := by
  have h : Fast unary (lists unary) fun n => (List.range n).reverse := by
    refine Fast.snd.comp (Fast.iterate (f := fun p : ℕ × List ℕ => (p.1 + 1, p.1 :: p.2))
      (s := fun _ i => (i, (List.range i).reverse)) (b := both unary (lists unary))
      (r := fun n => 2 * n + 1 + ((2 * n + 2) * n + 1)) (Fast.identity unary) (Fast.const (0, []))
      ((Fast.succ.comp Fast.fst).pair (Fast₂.cons.comp Fast.fst Fast.snd)) (fun n i _ => ?_) ?_
      fun n i hi => ?_)
    · rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    · have h := (Fast.identity unary).unary_bound
      exact (((Bound.const _ 2).mul h).succ).add
        ((((Bound.const _ 2).mul h).add (Bound.const _ 2)).mul h).succ
    · rw [id_eq] at hi
      rw [both, pair_length, unary_length]
      refine Nat.add_le_add (by omega) ((lists_size_le (n := n) _ fun j hj => ?_).trans ?_)
      · rw [List.mem_reverse, List.mem_range] at hj
        rw [unary_length]
        omega
      · rw [List.length_reverse, List.length_range]
        exact Nat.succ_le_succ (Nat.mul_le_mul_left _ hi)
  exact ((Fast.reverse unary).comp (h.comp hn)).of_eq fun x => List.reverse_reverse _

/-- A test of all elements of a computed list. -/
theorem Fast.list_all {l : α → List β} {p : α → β → Bool} (hl : Fast a (lists b) l)
    (hp : Fast₂ a b flag p) : Fast a flag fun x => (l x).all (p x) := by
  have hf : Fast₂ a (both b flag) flag fun x q => p x q.1 && q.2 :=
    Fast₂.mk ((hp.comp Fast.fst (Fast.fst.comp Fast.snd)).and (Fast.snd.comp Fast.snd))
  refine (Fast.foldr hl (Fast.const true) hf (Bound.const _ 1) fun _ _ _ => le_rfl).of_eq
    fun x => ?_
  induction l x with
  | nil => rfl
  | cons y t ih => exact congrArg (p x y && ·) ih

/-- A test of some element of a computed list. -/
theorem Fast.list_any {l : α → List β} {p : α → β → Bool} (hl : Fast a (lists b) l)
    (hp : Fast₂ a b flag p) : Fast a flag fun x => (l x).any (p x) :=
  (Fast.list_all hl (Fast₂.mk (Fast.not hp))).not.of_eq fun x => by
    rw [List.any_eq_not_all_not]

/-- A concatenation of lists that are computed separately, one for each member of a fixed list. -/
theorem Fast.fixed_flatMap (l : List ι) {f : ι → α → List γ}
    (hf : ∀ i, Fast a (lists c) (f i)) : Fast a (lists c) fun x => l.flatMap fun i => f i x := by
  induction l with
  | nil => exact Fast.nil
  | cons i l ih => exact Fast₂.append.comp (hf i) ih

theorem Fast₂.natPair : Fast₂ unary unary unary Nat.pair := by
  have h1 : Fast (both unary unary) unary Prod.fst := Fast.fst
  have h2 : Fast (both unary unary) unary Prod.snd := Fast.snd
  refine Fast₂.mk (((Fast₂.lt.comp h1 h2).cond (Fast₂.add.comp (Fast₂.mul.comp h2 h2) h1)
    (Fast₂.add.comp (Fast₂.add.comp (Fast₂.mul.comp h1 h1) h1) h2)).of_eq fun p => ?_)
  simp only [decide_eq_true_eq]
  rfl

end FTQCLean.BitTime
