/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Values with an operation count

`Costed α` is a value of `α` together with the number of elementary operations spent computing
it. Its monad structure adds the counts along a computation, so a function written in `Costed`
carries its own running time under the cost model fixed by its docstring.

## Main definitions

* `Costed α`: a value with an operation count.
* `Costed.op`: one elementary operation (an array read or write, an arithmetic operation, a
  comparison).
* `Costed.pi`: computations indexed by `Fin n`, one after the other.
* Passes over a list, each element costing one operation besides the computation done on it:
  `Costed.foldlC` (a fold), `Costed.findC` (the first element passing a test), `Costed.filterC`,
  and `Costed.tab` (an array filled in one pass over its slots).
* `Costed.patch`: an array updated in place at the elements of a finite set.
* `Costed.memL`, `Costed.getD`, `Costed.lengthC`: a membership test in a list, the access to an
  entry of a list and the length of a list, by a walk along the list.
* `Costed.foldFilterC`: a pass over a finite set folding a commutative operation over the
  elements passing a test.
* Finite sets stored as membership arrays: `Costed.mem` (a membership test by a scan of the
  set), `Costed.union` and `Costed.sdiff` (one write for each element added or removed).
-/

universe u

/-- A value together with the number of elementary operations spent computing it. Composition
adds the counts. -/
structure Costed (α : Type u) where
  /-- The value computed. -/
  val : α
  /-- The number of elementary operations performed. -/
  cost : ℕ

namespace Costed

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

variable {α β : Type u}

@[simp] theorem pure_val (a : α) : (pure a : Costed α).val = a := rfl

@[simp] theorem pure_cost (a : α) : (pure a : Costed α).cost = 0 := rfl

@[simp] theorem bind_val (m : Costed α) (f : α → Costed β) : (m >>= f).val = (f m.val).val :=
  rfl

@[simp] theorem bind_cost (m : Costed α) (f : α → Costed β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl

/-- A family of computations indexed by `Fin n`, performed one after the other: the values are
collected and the costs add. -/
def pi {n : ℕ} (f : Fin n → Costed α) : Costed (Fin n → α) :=
  ⟨fun i => (f i).val, ∑ i, (f i).cost⟩

@[simp] theorem pi_val {n : ℕ} (f : Fin n → Costed α) (i : Fin n) : (pi f).val i = (f i).val :=
  rfl

@[simp] theorem pi_cost {n : ℕ} (f : Fin n → Costed α) : (pi f).cost = ∑ i, (f i).cost := rfl

theorem pi_cost_le {n : ℕ} (f : Fin n → Costed α) {k : ℕ} (h : ∀ i, (f i).cost ≤ k) :
    (pi f).cost ≤ n * k := by
  rw [pi_cost]
  calc ∑ i, (f i).cost ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => h i
    _ = n * k := by simp

@[simp] theorem map_val (f : α → β) (m : Costed α) : (f <$> m).val = f m.val := rfl

@[simp] theorem map_cost (f : α → β) (m : Costed α) : (f <$> m).cost = m.cost := by
  change m.cost + 0 = m.cost
  rfl

@[simp] theorem mk_val (a : α) (k : ℕ) : (⟨a, k⟩ : Costed α).val = a := rfl

@[simp] theorem mk_cost (a : α) (k : ℕ) : (⟨a, k⟩ : Costed α).cost = k := rfl

theorem ite_val (p : Prop) [Decidable p] (a b : Costed α) :
    (if p then a else b).val = if p then a.val else b.val := by
  split_ifs <;> rfl

theorem ite_cost (p : Prop) [Decidable p] (a b : Costed α) :
    (if p then a else b).cost = if p then a.cost else b.cost := by
  split_ifs <;> rfl

/-- One elementary operation with result `a`: an array read or write, an arithmetic operation, a
comparison. -/
def op (a : α) : Costed α := ⟨a, 1⟩

@[simp] theorem op_val (a : α) : (op a).val = a := rfl

@[simp] theorem op_cost (a : α) : (op a).cost = 1 := rfl

/-! ### Passes over a list -/

variable {ι : Type u}

/-- A pass over a list, folding each element into an accumulator by a computation; each element
costs one operation besides the computation. -/
def foldlC (f : β → ι → Costed β) : List ι → β → Costed β
  | [], b => ⟨b, 0⟩
  | a :: l, b => ⟨(foldlC f l (f b a).val).val, (f b a).cost + 1 + (foldlC f l (f b a).val).cost⟩

@[simp] theorem foldlC_val (f : β → ι → Costed β) (l : List ι) (b : β) :
    (foldlC f l b).val = l.foldl (fun b a => (f b a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _

theorem foldlC_cost_le (f : β → ι → Costed β) {l : List ι} {k : ℕ}
    (h : ∀ b, ∀ a ∈ l, (f b a).cost ≤ k) (b : β) : (foldlC f l b).cost ≤ l.length * (k + 1) := by
  induction l generalizing b with
  | nil => simp [foldlC]
  | cons a l ih =>
    have h1 := h b a List.mem_cons_self
    have h2 := ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) (f b a).val
    simp only [foldlC, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem foldlC_cost_le_sum (f : β → ι → Costed β) {l : List ι} {g : ι → ℕ}
    (h : ∀ b, ∀ a ∈ l, (f b a).cost ≤ g a) (b : β) :
    (foldlC f l b).cost ≤ (l.map fun a => g a + 1).sum := by
  induction l generalizing b with
  | nil => simp [foldlC]
  | cons a l ih =>
    have h1 := h b a List.mem_cons_self
    have h2 := ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) (f b a).val
    simp only [foldlC, List.map_cons, List.sum_cons]
    omega

theorem sum_map_range (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range g n,
      Finset.sum_range_succ]
    simp

/-- The first element of a list passing a computed test, scanning from the front; each element
scanned costs one operation besides the test. -/
def findC (p : ι → Costed Bool) : List ι → Costed (Option ι)
  | [] => ⟨none, 0⟩
  | a :: l => if (p a).val then ⟨some a, (p a).cost + 1⟩
    else ⟨(findC p l).val, (p a).cost + 1 + (findC p l).cost⟩

@[simp] theorem findC_val (p : ι → Costed Bool) (l : List ι) :
    (findC p l).val = l.find? fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : (p a).val
    · simp [findC, h]
    · simp [findC, h, ih]

theorem findC_cost_le (p : ι → Costed Bool) {l : List ι} {k : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ k) :
    (findC p l).cost ≤ l.length * (k + 1) := by
  induction l with
  | nil => simp [findC]
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have e : (findC p (a :: l)).cost ≤ (p a).cost + 1 + (findC p l).cost := by
      simp only [findC]; split <;> simp
    simp only [List.length_cons, add_mul, one_mul]
    omega

theorem findC_cost_le_sum (p : ι → Costed Bool) {l : List ι} {g : ι → ℕ}
    (h : ∀ a ∈ l, (p a).cost ≤ g a) : (findC p l).cost ≤ (l.map fun a => g a + 1).sum := by
  induction l with
  | nil => simp [findC]
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have e : (findC p (a :: l)).cost ≤ (p a).cost + 1 + (findC p l).cost := by
      simp only [findC]; split <;> simp
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The elements of a list passing a computed test, in one pass; each element costs one operation
besides the test. -/
def filterC (p : ι → Costed Bool) (l : List ι) : Costed (List ι) :=
  ⟨l.filter fun a => (p a).val, (l.map fun a => (p a).cost + 1).sum⟩

@[simp] theorem filterC_val (p : ι → Costed Bool) (l : List ι) :
    (filterC p l).val = l.filter fun a => (p a).val := rfl

theorem sum_map_le {l : List ι} {g : ι → ℕ} {k : ℕ} (h : ∀ a ∈ l, g a ≤ k) :
    (l.map g).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem filterC_cost_le (p : ι → Costed Bool) {l : List ι} {k : ℕ} (h : ∀ a ∈ l, (p a).cost ≤ k) :
    (filterC p l).cost ≤ l.length * (k + 1) :=
  sum_map_le fun a ha => Nat.add_le_add_right (h a ha) 1

/-- An array filled in one pass over its slots `l`: the entry of each slot is computed and
written, one operation besides the computation. The slots are the indices at which the array is
read. -/
def tab (l : List ι) (f : ι → Costed α) : Costed (ι → α) :=
  ⟨fun i => (f i).val, (l.map fun i => (f i).cost + 1).sum⟩

@[simp] theorem tab_val (l : List ι) (f : ι → Costed α) : (tab l f).val = fun i => (f i).val :=
  rfl

theorem tab_cost_le (l : List ι) (f : ι → Costed α) {k : ℕ} (h : ∀ i ∈ l, (f i).cost ≤ k) :
    (tab l f).cost ≤ l.length * (k + 1) :=
  sum_map_le fun a ha => Nat.add_le_add_right (h a ha) 1

/-- An array indexed by `ℕ` filled from a list in one pass, one write for each element; the
entries past the end of the list are `d`. -/
def ofListC (l : List α) (d : α) : Costed (ℕ → α) := ⟨fun t => l.getD t d, l.length⟩

@[simp] theorem ofListC_val (l : List α) (d : α) : (ofListC l d).val = fun t => l.getD t d := rfl

@[simp] theorem ofListC_cost (l : List α) (d : α) : (ofListC l d).cost = l.length := rfl

/-- An array updated in place at the elements of a finite set `s`: the entry of each element of
`s` is computed and written, one operation besides the computation; the other entries keep their
value. -/
def patch [DecidableEq ι] (s : Finset ι) (f : ι → Costed α) (g : ι → α) : Costed (ι → α) :=
  ⟨fun i => if i ∈ s then (f i).val else g i, ∑ i ∈ s, ((f i).cost + 1)⟩

@[simp] theorem patch_val [DecidableEq ι] (s : Finset ι) (f : ι → Costed α) (g : ι → α) :
    (patch s f g).val = fun i => if i ∈ s then (f i).val else g i := rfl

theorem patch_cost_le [DecidableEq ι] (s : Finset ι) (f : ι → Costed α) (g : ι → α) {k : ℕ}
    (h : ∀ i ∈ s, (f i).cost ≤ k) : (patch s f g).cost ≤ s.card * (k + 1) := by
  calc ∑ i ∈ s, ((f i).cost + 1) ≤ ∑ _i ∈ s, (k + 1) :=
        Finset.sum_le_sum fun i hi => Nat.add_le_add_right (h i hi) 1
    _ = s.card * (k + 1) := by simp

/-- Membership in a list by a scan of the list. -/
def memL [DecidableEq ι] (a : ι) (l : List ι) : Costed Bool := ⟨decide (a ∈ l), l.length + 1⟩

@[simp] theorem memL_val [DecidableEq ι] (a : ι) (l : List ι) :
    (memL a l).val = decide (a ∈ l) := rfl

@[simp] theorem memL_cost [DecidableEq ι] (a : ι) (l : List ι) :
    (memL a l).cost = l.length + 1 := rfl

/-- The entry at position `t` of a list, reached by a walk of `t + 1` steps along the list. -/
def getD (l : List ι) (t : ℕ) (d : ι) : Costed ι := ⟨l.getD t d, t + 1⟩

@[simp] theorem getD_val (l : List ι) (t : ℕ) (d : ι) : (getD l t d).val = l.getD t d := rfl

@[simp] theorem getD_cost (l : List ι) (t : ℕ) (d : ι) : (getD l t d).cost = t + 1 := rfl

/-- The length of a list, by a walk along the list. -/
def lengthC (l : List ι) : Costed ℕ := ⟨l.length, l.length⟩

@[simp] theorem lengthC_val (l : List ι) : (lengthC l).val = l.length := rfl

@[simp] theorem lengthC_cost (l : List ι) : (lengthC l).cost = l.length := rfl

/-- A pass over a finite set folding the commutative operation `g` over the values `f a` of the
elements `a` passing the test `p`: one operation for each element. -/
def foldFilterC (s : Finset ι) (p : ι → Prop) [DecidablePred p] (g : α → α → α)
    [Std.Commutative g] [Std.Associative g] (b : α) (f : ι → α) : Costed α :=
  ⟨(s.filter p).fold g b f, s.card⟩

@[simp] theorem foldFilterC_val (s : Finset ι) (p : ι → Prop) [DecidablePred p] (g : α → α → α)
    [Std.Commutative g] [Std.Associative g] (b : α) (f : ι → α) :
    (foldFilterC s p g b f).val = (s.filter p).fold g b f := rfl

@[simp] theorem foldFilterC_cost (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (g : α → α → α) [Std.Commutative g] [Std.Associative g] (b : α) (f : ι → α) :
    (foldFilterC s p g b f).cost = s.card := rfl

/-! ### Finite sets stored as membership arrays -/

/-- A membership test in a finite set by a scan of its elements. -/
def mem [DecidableEq ι] (a : ι) (s : Finset ι) : Costed Bool := ⟨decide (a ∈ s), s.card + 1⟩

@[simp] theorem mem_val [DecidableEq ι] (a : ι) (s : Finset ι) : (mem a s).val = decide (a ∈ s) :=
  rfl

@[simp] theorem mem_cost [DecidableEq ι] (a : ι) (s : Finset ι) : (mem a s).cost = s.card + 1 :=
  rfl

/-- The elements of `t` added to a finite set: one write for each. -/
def union [DecidableEq ι] (s t : Finset ι) : Costed (Finset ι) := ⟨s ∪ t, t.card⟩

@[simp] theorem union_val [DecidableEq ι] (s t : Finset ι) : (union s t).val = s ∪ t := rfl

@[simp] theorem union_cost [DecidableEq ι] (s t : Finset ι) : (union s t).cost = t.card := rfl

/-- The elements of `t` removed from a finite set: one write for each. -/
def sdiff [DecidableEq ι] (s t : Finset ι) : Costed (Finset ι) := ⟨s \ t, t.card⟩

@[simp] theorem sdiff_val [DecidableEq ι] (s t : Finset ι) : (sdiff s t).val = s \ t := rfl

@[simp] theorem sdiff_cost [DecidableEq ι] (s t : Finset ι) : (sdiff s t).cost = t.card := rfl

/-! ### Finite sets built in a pass over a list -/

theorem toFinset_range (n : ℕ) : (List.range n).toFinset = Finset.range n := by
  ext; simp

theorem foldl_union_eq [DecidableEq ι] [DecidableEq α] (g : ι → Finset α) :
    ∀ (l : List ι) (s : Finset α), l.foldl (fun s a => s ∪ g a) s = s ∪ l.toFinset.biUnion g
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldl_cons, foldl_union_eq g l, List.toFinset_cons, Finset.biUnion_insert,
      Finset.union_assoc]

theorem foldl_ite_union_eq [DecidableEq ι] [DecidableEq α] (p : ι → Prop) [DecidablePred p]
    (f : ι → α) : ∀ (l : List ι) (s : Finset α),
      l.foldl (fun s a => if p a then s ∪ {f a} else s) s = s ∪ (l.toFinset.filter p).image f
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldl_cons, foldl_ite_union_eq p f l, List.toFinset_cons]
    ext x
    by_cases h : p a <;> simp [h, Finset.filter_insert]

end Costed
