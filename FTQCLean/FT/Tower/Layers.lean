/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PaddedFactory

/-!
# The operator of a time step, and products over time steps

In Gottesman's basic model a circuit proceeds in time steps; every location takes one time step,
and the gates of one time step act in parallel, no qubit being involved in more than one gate at
a time (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`, l.95 and l.111). This file
gives the order-free meaning of one time step in any monoid, and compares it with a sequential
reading.

Let `g : α → M` assign an element of a monoid `M` to every location, `time : α → ℕ` a time step,
and `s` a finite set of locations such that distinct locations of `s` at one time step have
commuting elements. The operator of the time step `u` (`FTQCLean.Tower.layerProd`) is the
product of `g` over the locations of `s` at `u`, taken as a product over a finite set
(`Finset.noncommProd`): no order of the locations enters its definition, and it equals the
product along every listing of these locations without repetition
(`FTQCLean.Tower.layerProd_eq_prod`).

The sequential reading of a list `L` of the locations is the product of its factors, the first
rightmost, `(L.map g).reverse.prod`. If `L` lists every location of `s` once and is sorted by
time step, this product is the product of the operators of the time steps `0, 1, …, n - 1`, the
first rightmost, as soon as every time step is below `n`
(`FTQCLean.Tower.prod_reverse_map_eq_layerProd`). For a monoid of maps of a set, a left fold of
steps along `L` is the composition of the operators of the time steps
(`FTQCLean.Tower.foldl_eq_layerProd`).

What this gives: the product of a sorted sequential reading is a product over time steps of
operators defined without an order. What it does not give: commutation inside a time step is a
hypothesis here, to be discharged by every instance from disjointness of the qubits.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (the basic model: every
location takes one time step) and l.111 (gates in parallel, no qubit in more than one gate at a
time).

## Main definitions

* `FTQCLean.Tower.layerProd`: the operator of a time step, a product over a finite set.

## Main statements

* `FTQCLean.Tower.layerProd_eq_prod`: the operator of a time step is the product along every
  listing of its locations without repetition.
* `FTQCLean.Tower.prod_reverse_map_eq_layerProd`: the sequential product along a list sorted by
  time step is the product of the operators of the time steps in time order.
* `FTQCLean.Tower.foldl_eq_layerProd`: the same for a fold of maps of a set.
-/

open Finset

namespace FTQCLean.Tower

variable {α : Type} {M : Type*} [Monoid M]

/-- **The operator of a time step** (Gottesman, `arXiv:1310.2984v3`, l.95 and l.111): the
product of `g` over the locations of the finite set `s` at the time step `u`, as a product over a
finite set, which needs the elements of distinct locations of one time step to commute (`hc`).
No order of the locations enters the definition. -/
def layerProd (s : Finset α) (time : α → ℕ) (g : α → M)
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → time a = time b → Commute (g a) (g b)) (u : ℕ) : M :=
  (s.filter fun a => time a = u).noncommProd g fun a ha b hb hab => by
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
    exact hc a ha.1 b hb.1 hab (ha.2.trans hb.2.symm)

variable {s : Finset α} {time : α → ℕ} {g : α → M}
  {hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → time a = time b → Commute (g a) (g b)}

/-- **The operator of a time step is the product along every listing of its locations**: for a
list `l` without repetition of the locations of `s` at the time step `u`, in any order, the
operator of the time step is the product of the factors along `l`. -/
theorem layerProd_eq_prod {u : ℕ} {l : List α} (hl : l.Nodup)
    (hm : ∀ a, a ∈ l ↔ a ∈ s ∧ time a = u) : layerProd s time g hc u = (l.map g).prod := by
  classical
  have e : (s.filter fun a => time a = u) = l.toFinset := by
    ext a
    simp [hm]
  exact (noncommProd_congr e (fun _ _ => rfl) _).trans (noncommProd_toFinset _ _ _ hl)

/-- The sequential product along a concatenation of blocks is the product of the sequential
products of the blocks, the first rightmost. -/
theorem prod_reverse_map_flatMap {β : Type*} (F : β → List α) (us : List β) :
    ((us.flatMap F).map g).reverse.prod =
      (us.map fun u => ((F u).map g).reverse.prod).reverse.prod := by
  induction us with
  | nil => simp
  | cons u us ih => simp [List.flatMap_cons, ih]

/-- **The sequential product of a sorted list is the product over time steps** (Gottesman,
`arXiv:1310.2984v3`, l.95 and l.111): if the list `L` lists every location of `s` exactly once,
sorted by nondecreasing time step, and every time step is below `n`, then the product of the
factors along `L`, the first rightmost, is the product of the operators of the time steps
`0, 1, …, n - 1`, the first rightmost. -/
theorem prod_reverse_map_eq_layerProd {L : List α} (hn : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s)
    (hL : L.Pairwise fun a b => time a ≤ time b) {n : ℕ} (ht : ∀ a ∈ L, time a < n) :
    (L.map g).reverse.prod = ((List.range n).map (layerProd s time g hc)).reverse.prod := by
  classical
  have e : L = (List.range n).flatMap fun u => L.filter fun a => time a = u := by
    rw [DRec.flatMap_range_filter time hL n]
    exact ((List.filter_eq_self (p := fun a => decide (time a < n))).mpr
      fun a ha => decide_eq_true (ht a ha)).symm
  calc (L.map g).reverse.prod
      = (((List.range n).flatMap fun u => L.filter fun a => time a = u).map g).reverse.prod := by
        rw [← e]
    _ = _ := by
        rw [prod_reverse_map_flatMap]
        congr 2
        refine List.map_congr_left fun u _ => ?_
        rw [layerProd_eq_prod (l := (L.filter fun a => time a = u).reverse)
          (List.nodup_reverse.2 (hn.filter _)) fun a => by simp [hs], List.map_reverse]

/-- A left fold of steps along a list, as the sequential product of the steps in the monoid of
maps of a set, the first rightmost. -/
theorem foldl_eq_prod_reverse_map {β : Type*} (f : α → Function.End β) (L : List α) (x : β) :
    L.foldl (fun x a => f a x) x = (L.map f).reverse.prod x := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    rfl

/-- **A fold of steps along a sorted list is the composition of its time steps** (Gottesman,
`arXiv:1310.2984v3`, l.95 and l.111): for steps `f a` acting on a set, commuting at distinct
locations of one time step, the fold of the steps along a list `L` that lists every location of
`s` exactly once, sorted by time step, all time steps below `n`, is the composition of the
operators of the time steps `0, 1, …, n - 1`, the first applied first. -/
theorem foldl_eq_layerProd {β : Type*} {f : α → Function.End β}
    {hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → time a = time b → Commute (f a) (f b)} {L : List α}
    (hn : L.Nodup) (hs : ∀ a, a ∈ L ↔ a ∈ s) (hL : L.Pairwise fun a b => time a ≤ time b)
    {n : ℕ} (ht : ∀ a ∈ L, time a < n) (x : β) :
    L.foldl (fun x a => f a x) x =
      ((List.range n).map (layerProd s time f hc)).reverse.prod x := by
  rw [foldl_eq_prod_reverse_map, prod_reverse_map_eq_layerProd hn hs hL ht]

end FTQCLean.Tower
