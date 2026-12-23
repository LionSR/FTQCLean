/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorNativeX
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# One cat, all repeated targets, and separate check outputs

This is the binary construction in quant-ph/9906129 §4.6. Zero-based
even edges come first. At each edge the same controls visit all m targets.
A primitive event may carry several flips on its own ports. Basis
histories describe X propagation and retain the full comparison tape.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

abbrev Site (n : ℕ) := Fin (n + 1)
abbrev Cell (n m : ℕ) := Fin m × Fin n

def edges (n : ℕ) : List (Fin n) :=
  ((List.finRange n).filter fun e => e.val % 2 == 0) ++
  ((List.finRange n).filter fun e => !(e.val % 2 == 0))

theorem edges_perm (n : ℕ) : (edges n).Perm (List.finRange n) :=
  List.filter_append_perm _ _

theorem mem_edges (e : Fin n) : e ∈ edges n :=
  (edges_perm n).mem_iff.mpr (List.mem_finRange e)

def order (n m : ℕ) : List (Cell n m) :=
  (edges n).flatMap fun e => (List.finRange m).map (·, e)

theorem mem_order (c : Cell n m) : c ∈ order n m :=
  List.mem_flatMap.mpr ⟨c.2, mem_edges _, List.mem_map.mpr ⟨c.1, List.mem_finRange _, rfl⟩⟩

theorem nodup_order (n m : ℕ) : (order n m).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩
  · exact (List.nodup_finRange _).map (fun _ _ h => congrArg Prod.fst h)
  · apply ((edges_perm n).nodup_iff.mpr (List.nodup_finRange n)).imp
    intro a b hab z ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.snd he).symm

/-- Two individual pre-comparison waits, a scratch birth, the six
native gates, and a fresh output and Toffoli for the private conjunction. -/
inductive Pin
  | leftWait | rightWait | scratch
  | first | leftBefore | rightBefore | second | leftAfter | rightAfter
  | blank | conjunct
  deriving DecidableEq, Fintype

abbrev Test (n m : ℕ) := Fin m ⊕ Cell n m × Pin

def zero : Wires := ⟨false, false, false⟩

/-- Only marked gates can receive a nonzero packet. Fields outside a
gate's physical footprint are ignored. -/
def packet {A : Type} [DecidableEq A] (F : Finset A) (p : A → Wires) (a : A) :=
  if a ∈ F then p a else zero

structure Bank (n m : ℕ) where
  cat : Site n → Bool
  tape : Cell n m → Bool

abbrev Hardware (n m : ℕ) := Test n m → Wires

def gates (d : Hardware n m) (c : Cell n m) : NativeX :=
  ⟨d (.inr (c, .first)), (d (.inr (c, .leftBefore))).left,
    (d (.inr (c, .rightBefore))).right, d (.inr (c, .second)),
    (d (.inr (c, .leftAfter))).left, (d (.inr (c, .rightAfter))).right⟩

def sample (d : Hardware n m) (s : Bank n m) (c : Cell n m) : Bank n m :=
  let v := (gates d c).eval
    ⟨s.cat c.2.castSucc ^^ (d (.inr (c, .leftWait))).left,
      s.cat c.2.succ ^^ (d (.inr (c, .rightWait))).right,
      (d (.inr (c, .scratch))).tape⟩
  ⟨fun i => if i = c.2.castSucc then v.left else if i = c.2.succ then v.right else s.cat i,
    fun a => if a = c then v.tape else s.tape a⟩

def scan (d : Hardware n m) (x : Site n → Bool) : Bank n m :=
  (order n m).foldl (sample d) ⟨x, fun _ => false⟩

/-- Retain the target of each new Toffoli as the next running conjunction.
Neither control is used again, so their post-gate shifts cannot affect it. -/
def checkStep (d : Hardware n m) (s : Bank n m) (j : Fin m) (b : Bool) (e : Fin n) :=
  toffoliTarget b (s.tape (j, e)) (d (.inr ((j, e), .blank))).tape ^^
    (d (.inr ((j, e), .conjunct))).tape

def flag (d : Hardware n m) (x : Site n → Bool) (j : Fin m) : Bool :=
  (edges n).foldl (checkStep d (scan d x) j) (!(d (.inl j)).tape)

theorem quiet_sample {d : Hardware n m} (s : Bank n m) (c : Cell n m)
    (h : ∀ a, d (.inr (c, a)) = zero) :
    sample d s c =
      ⟨s.cat, fun a => if a = c then
        compareTarget (s.cat c.2.castSucc) (s.cat c.2.succ) false else s.tape a⟩ := by
  have he (l r : Bool) :
      NativeX.eval ⟨zero, false, false, zero, false, false⟩ ⟨l, r, false⟩ =
        ⟨l, r, compareTarget l r false⟩ := by
    cases l <;> cases r <;> rfl
  simp only [sample, gates, h, zero, Bool.xor_false]
  unfold zero at he
  rw [he]
  congr 1
  funext i
  split
  · rename_i h
    rw [h]
  · split
    · rename_i h
      rw [h]
    · rfl

theorem quiet_block {d : Hardware n m} (s : Bank n m) (l : List (Cell n m))
    (h : ∀ c ∈ l, ∀ a, d (.inr (c, a)) = zero) :
    (l.foldl (sample d) s).cat = s.cat ∧ ∀ c : Cell n m,
      (l.foldl (sample d) s).tape c =
        if c ∈ l then compareTarget (s.cat c.2.castSucc) (s.cat c.2.succ) false
        else s.tape c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, quiet_sample s a (h a (List.mem_cons_self ..))]
    have ih' := fun t => ih t (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨(ih' _).1, fun c => ?_⟩
    rw [(ih' _).2]
    simp only [List.mem_cons]
    by_cases hc : c = a
    · subst c
      simp
    · simp [hc]

theorem quiet_scan {d : Hardware n m} (x : Site n → Bool) (h : ∀ a, d a = zero) :
    (scan d x).cat = x ∧ ∀ c : Cell n m, (scan d x).tape c =
      compareTarget (x c.2.castSucc) (x c.2.succ) false := by
  let r := quiet_block (d := d) ⟨x, fun _ => false⟩ (order n m) (fun _ _ _ => h _)
  exact ⟨r.1, fun c => (r.2 c).trans (ite_eq_left (mem_order c))⟩

theorem all_equal (x : Site n → Bool) :
    (edges n).all (fun e => compareTarget (x e.castSucc) (x e.succ) false) = true ↔
      ∀ i, x i = x 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : x i.castSucc = x i.succ := by
        simpa [compareTarget_eq] using h i (mem_edges i)
      exact he.symm.trans ih
  · intro h i _
    simp [compareTarget_eq, h i.castSucc, h i.succ]

theorem quiet_conjunction {d : Hardware n m} (x : Site n → Bool) (j : Fin m)
    (hj : d (.inl j) = zero) (hb : ∀ e, d (.inr ((j, e), .blank)) = zero)
    (hc : ∀ e, d (.inr ((j, e), .conjunct)) = zero) :
    flag d x j = true ↔ ∀ e, (scan d x).tape (j, e) = true := by
  have aux (l : List (Fin n)) (b : Bool) :
      l.foldl (checkStep d (scan d x) j) b =
        (b && l.all fun e => (scan d x).tape (j, e)) := by
    induction l generalizing b with
    | nil => simp
    | cons e l ih =>
      simp only [List.foldl_cons, ih, checkStep, hb, hc, zero, toffoliTarget,
        List.all_cons, Bool.false_xor, Bool.xor_false, Bool.and_assoc]
  unfold flag
  rw [aux, hj]
  simp [zero, List.all_eq_true, mem_edges]

theorem quiet_flag {d : Hardware n m} (x : Site n → Bool) (j : Fin m)
    (h : ∀ a, d a = zero) :
    flag d x j = true ↔ ∀ i, x i = x 0 := by
  rw [quiet_conjunction _ _ (h _) (fun _ => h _) (fun _ => h _), ← all_equal x]
  simp [List.all_eq_true, mem_edges, (quiet_scan x h).2]

/-- Only a comparator using this very cat site can change its bit. -/
theorem scan_outside {d : Hardware n m} (x : Site n → Bool) (i : Site n)
    (h : ∀ c : Cell n m, i = c.2.castSucc ∨ i = c.2.succ →
      ∀ a, d (.inr (c, a)) = zero) : (scan d x).cat i = x i := by
  have aux (s : Bank n m) (l : List (Cell n m)) : (l.foldl (sample d) s).cat i = s.cat i := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons, ih]
      by_cases ha : i = a.2.castSucc ∨ i = a.2.succ
      · rw [quiet_sample s a (h a ha)]
      · simp [sample, not_or.mp ha |>.1, not_or.mp ha |>.2]
  exact aux _ _

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper
