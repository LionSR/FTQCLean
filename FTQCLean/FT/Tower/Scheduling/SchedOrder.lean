/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.Sched
import FTQCLean.FT.Tower.Post.RecordMarginal
import FTQCLean.FT.Tower.Gadgets.Transversal

/-!
# Reading a fragment in the order of its schedule

The semantics of a fragment (`Frag`) is sequential: its flips, final error and record law are
computed along its order. In Gottesman's basic model a circuit proceeds in time steps, and every
qubit is in at most one location per time step (`arXiv:1310.2984v3`, l.95). A schedule of a
fragment (`Frag.Sched`) gives every location a time step, compatibly with the order on every
qubit. This file shows that the sequential semantics does not depend on how locations on disjoint
qubits are ordered among themselves, and in particular that it is the same for the order of the
locations sorted by their time steps.

Let `o` be a second order of the locations of a fragment `P` such that every pair of locations
that `o` puts in the opposite order of `P` acts on disjoint qubits (`Frag.Reorders`). Then the
fragment `P.withOrder o`, with the same locations and operations read in the order `o`, has the
same ideal record law and the same branch operators of records. For faults `F` such that the
fault of every location acts on the qubits of that location, it also has the same flips of the
record and the same final error, and a circuit read in the order `o` has the same classical
output law. The support hypothesis on the faults is needed: a fault at one location on a qubit of
another location exchanged with it would pass through that other location in one order and not
in the other, and the flips and the final error would differ in general. The record law needs no
hypothesis on faults.

The order of a schedule `σ` (`Frag.Sched.layeredOrder`) lists the locations by nondecreasing time
step, ties in the order of the fragment (insertion sort is stable). It reorders only pairs of
locations at different time steps on disjoint qubits, since of two locations on a common qubit
the earlier one has the earlier time step; so the fragment read in that order
(`Frag.Sched.layered`) has the semantics of the original fragment.

The layered fragment is read sequentially, one location after the other. The operator of one
time step, the commuting product of the branch operators of its locations defined without an
order, and the branch operator of the fragment as the product of these over its time steps are in
`FTQCLean/FT/Tower/Scheduling/SchedLayers.lean` (`FTQCLean.Tower.Frag.Sched.layerOp`,
`FTQCLean.Tower.Frag.Sched.locOp_eq_prod_layerOp`). What is not covered: the faults
are fixed Pauli operators, not chosen adaptively from earlier outcomes, whose meaning would depend
on the order. The output states and the towers built on these fragments are in
`FTQCLean/FT/Tower/Scheduling/SchedOrderLaw.lean`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, `arXiv:1310.2984v3`,
l.95 (the basic model: time steps, every qubit in at most one location per step);
Delfosse–Paetznick, `arXiv:2304.05943`, Proposition 1 (propagation of Pauli faults).

## Main definitions

* `FTQCLean.Tower.Frag.withOrder`: a fragment with its locations read in another order.
* `FTQCLean.Tower.Frag.Reorders`: every pair of locations in opposite orders acts on disjoint
  qubits.
* `FTQCLean.Tower.Circ.withOrder`: a circuit with its locations read in another order.
* `FTQCLean.Tower.Frag.Sched.layeredOrder`, `FTQCLean.Tower.Frag.Sched.layered`,
  `FTQCLean.Tower.Frag.Sched.layeredSched`: the locations sorted by time step, the fragment read
  in that order, and its schedule with the same time steps.
* `FTQCLean.Tower.Frag.Sched.withOrder`: a schedule of a fragment is one of the reordered
  fragment.

## Main statements

* `List.Perm.foldl_eq_of_inversions`: a fold is invariant under a permutation whose inverted
  pairs commute.
* `List.prod_reverse_map_eq_foldl`, `List.foldl_eq_prod_reverse_map`: a product of factors, the
  first rightmost, as a fold, and a fold of steps as a product of maps.
* `List.flatMap_range_filter`: a list sorted by time step is the concatenation of its time
  steps.
* `FTQCLean.Tower.Op.act_comm_of_disjoint`, `FTQCLean.Tower.Op.commute_locMat_of_disjoint`:
  operations on disjoint qubits commute on Pauli errors and as branch operators.
* `FTQCLean.Tower.Frag.outFrame_withOrder`, `FTQCLean.Tower.Frag.flipIn_withOrder`,
  `FTQCLean.Tower.Frag.flip_withOrder`: the final error and the flips, for faults on the qubits of
  their locations.
* `FTQCLean.Tower.Frag.locOp_withOrder`, `FTQCLean.Tower.Frag.recLaw_withOrder`: the branch
  operators and the ideal record law.
* `FTQCLean.Tower.Circ.out_withOrder`: the classical output law, for faults on the qubits of their
  locations.
* `FTQCLean.Tower.Frag.Sched.pairwise_layeredOrder`,
  `FTQCLean.Tower.Frag.Sched.sublist_layeredOrder`, `FTQCLean.Tower.Frag.Sched.reorders_layered`:
  the order of a schedule is sorted by time step, keeps the order of the fragment on ties, and
  reorders only locations on disjoint qubits.
-/

open Finset Matrix

open scoped List

namespace List

/-- **A fold under a permutation whose inversions commute**: if every pair of entries that `l₂`
lists in the opposite order of `l₁` commutes under `f`, folding `f` along `l₁` and along `l₂`
gives the same result. -/
theorem Perm.foldl_eq_of_inversions {α β : Type*} {f : β → α → β} {l₁ l₂ : List α}
    (hp : l₁ ~ l₂) (h : ∀ a b, [a, b] <+ l₁ → [b, a] <+ l₂ → ∀ z, f (f z a) b = f (f z b) a)
    (z : β) : l₁.foldl f z = l₂.foldl f z := by
  induction l₁ generalizing l₂ z with
  | nil => rw [nil_perm.1 hp]
  | cons a t ih =>
    obtain ⟨A, B, rfl⟩ := append_of_mem (hp.subset mem_cons_self)
    -- `a` commutes with every entry before it in `l₂`
    have hA : ∀ b ∈ A, ∀ z, f (f z b) a = f (f z a) b := fun b hb z => by
      by_cases hba : b = a
      · rw [hba]
      · have hbt : b ∈ t :=
          (mem_cons.1 (hp.symm.subset (mem_append_left _ hb))).resolve_left hba
        exact (h a b ((singleton_sublist.2 hbt).cons_cons a)
          ((singleton_sublist.2 hb).append (singleton_sublist.2 mem_cons_self)) z).symm
    have hmove : ∀ (A : List α), (∀ b ∈ A, ∀ z, f (f z b) a = f (f z a) b) → ∀ z,
        (A ++ [a]).foldl f z = A.foldl f (f z a) := by
      intro A
      induction A with
      | nil => intro _ z; rfl
      | cons b A ihA =>
        intro hb z
        rw [cons_append, foldl_cons, foldl_cons, ihA (fun c hc => hb c (mem_cons_of_mem _ hc)),
          hb b mem_cons_self]
    have hp' : t ~ A ++ B := (perm_middle.symm.trans hp.symm).symm.cons_inv
    rw [foldl_cons, ih hp' (fun c d hcd hdc => h c d (hcd.cons a)
      (hdc.trans ((sublist_cons_self a B).append_left A))), foldl_append,
      ← hmove A hA z, ← foldl_append, append_assoc, singleton_append]

/-- The product of a list of factors, the first rightmost, as a fold of left multiplications. -/
theorem prod_reverse_map_eq_foldl {α M : Type*} [Monoid M] (g : α → M) (L : List α) :
    (L.map g).reverse.prod = L.foldl (fun x a => g a * x) 1 := by
  suffices h : ∀ x, L.foldl (fun x a => g a * x) x = (L.map g).reverse.prod * x by
    rw [h, mul_one]
  induction L with
  | nil => intro x; simp
  | cons a L ih => intro x; simp [ih, mul_assoc]

/-- A left fold of steps along a list, as the sequential product of the steps in the monoid of
maps of a set, the first rightmost. -/
theorem foldl_eq_prod_reverse_map {α β : Type*} (f : α → Function.End β) (L : List α) (x : β) :
    L.foldl (fun x a => f a x) x = (L.map f).reverse.prod x := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    rfl

/-- **Splitting the entries below a time step of a sorted list**: for a list `P` sorted by
nondecreasing `g`, the entries with `g < D + 1` are those with `g < D` followed by those with
`g = D`. -/
theorem filter_lt_succ {α : Type*} (g : α → ℕ) {P : List α}
    (hP : P.Pairwise fun x y => g x ≤ g y) (D : ℕ) :
    P.filter (fun x => g x < D + 1) =
      P.filter (fun x => g x < D) ++ P.filter (fun x => g x = D) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨hx, hP⟩ := List.pairwise_cons.mp hP
    have ih := ih hP
    have e1 := List.filter_cons (x := x) (xs := P) (p := fun y => decide (g y < D + 1))
    have e2 := List.filter_cons (x := x) (xs := P) (p := fun y => decide (g y < D))
    have e3 := List.filter_cons (x := x) (xs := P) (p := fun y => decide (g y = D))
    rw [e1, e2, e3]
    rcases lt_trichotomy (g x) D with h | h | h
    · have a1 : g x < D + 1 := by omega
      have a3 : g x ≠ D := by omega
      simp only [a1, h, a3, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append, ih]
    · have h0 : P.filter (fun x => g x < D) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := hx y hy; simp; omega
      rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega),
        ite_eq_left (by simp; omega), h0, List.nil_append, ih, h0, List.nil_append]
    · have a1 : ¬ g x < D + 1 := by omega
      have a2 : ¬ g x < D := by omega
      have a3 : g x ≠ D := by omega
      simp only [a1, a2, a3, decide_false, ↓reduceIte, Bool.false_eq_true, ih]

/-- **A sorted list regrouped by time steps**: for a list `P` sorted by nondecreasing `g`, the
concatenation of its entries with `g = 0, 1, …, D - 1` is the list of its entries with
`g < D`. -/
theorem flatMap_range_filter {α : Type*} (g : α → ℕ) {P : List α}
    (hP : P.Pairwise fun x y => g x ≤ g y) :
    ∀ D, (List.range D).flatMap (fun t => P.filter (fun x => g x = t)) =
      P.filter (fun x => g x < D)
  | 0 => by simp
  | D + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_filter g hP D, filter_lt_succ g hP]
    simp

end List

namespace FTQCLean.Tower

/-! ### Operations on disjoint qubits commute -/

namespace Op

variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
/-- The bit recorded by an operation depends only on the error on its qubits. -/
theorem bit_congr (o : Op Q) {v w : Symp Q F2}
    (h : Symp.comap o.qubit v = Symp.comap o.qubit w) : o.bit v = o.bit w :=
  (bit_map ⟨o.kind, .refl _⟩ o.qubit v).trans ((congrArg _ h).trans (bit_map _ o.qubit w).symm)

/-- **Operations on disjoint qubits commute on Pauli errors** (Gottesman, Table 6.1). -/
theorem act_comm_of_disjoint (o o' : Op Q) (h : Disjoint o.support o'.support)
    (v : Symp Q F2) : o.act (o'.act v) = o'.act (o.act v) := by
  have away : ∀ (o : Op Q) (w : Symp Q F2) (s : Q ⊕ Q), Sum.elim id id s ∉ o.support →
      o.act w s = w s := fun o w s hs => by
    rcases s with y | y
    · exact (o.act_apply_of_notMem hs w).1
    · exact (o.act_apply_of_notMem hs w).2
  have near : ∀ (o o' : Op Q), Disjoint o.support o'.support → ∀ s : Q ⊕ Q,
      Sum.elim id id s ∈ o.support → o.act (o'.act v) s = o.act v s := by
    intro o o' h s hs
    have hn : ∀ i, o.qubit i ∉ o'.support := fun i =>
      disjoint_left.1 h (mem_map_of_mem _ (mem_univ i))
    have c : ∀ w, Symp.comap o.qubit (o.act w) =
        (⟨o.kind, .refl _⟩ : Op _).act (Symp.comap o.qubit w) :=
      comap_act_map (⟨o.kind, .refl _⟩ : Op _) o.qubit
    have e : Symp.comap o.qubit (o.act (o'.act v)) = Symp.comap o.qubit (o.act v) := by
      rw [c, c, comap_act_of_notMem o' hn]
    obtain ⟨i, -, hi⟩ := mem_map.1 hs
    rcases s with y | y <;> subst hi
    · simpa using congrFun e (.inl i)
    · simpa using congrFun e (.inr i)
  funext s
  by_cases hs : Sum.elim id id s ∈ o.support
  · rw [near o o' h s hs, away o' _ s (disjoint_left.1 h hs)]
  · by_cases hs' : Sum.elim id id s ∈ o'.support
    · rw [near o' o h.symm s hs', away o _ s hs]
    · rw [away o _ s hs, away o' _ s hs', away o' _ s hs', away o _ s hs]

variable [Fintype Q]

/-- **Operations on disjoint qubits commute as branch operators.** -/
theorem commute_locMat_of_disjoint (o o' : Op Q) (h : Disjoint o.support o'.support)
    (b b' : F2) : Commute (o.locMat b) (o'.locMat b') := by
  have c := o.commute_locMat_placeAlong b o'.qubit h ((⟨o'.kind, .refl _⟩ : Op _).locMat b')
  rwa [← locMat_map] at c

end Op

/-! ### Reordered fragments -/

namespace Frag

section Order

variable {Q : Type} [DecidableEq Q] (P : Frag Q)

/-- **A fragment read in another order**: the same locations and operations, in the order `o`,
a list of all locations without repetition. -/
abbrev withOrder (o : List P.Loc) (hn : o.Nodup) (hm : ∀ l, l ∈ o) : Frag Q where
  Loc := P.Loc
  op := P.op
  order := o
  nodup := hn
  mem_order := hm

/-- **The order `o` reorders the fragment on disjoint qubits only**: every pair of locations
that `o` lists in the opposite order of the fragment acts on disjoint qubits. -/
def Reorders (o : List P.Loc) : Prop :=
  ∀ l l', [l, l'] <+ P.order → [l', l] <+ o → Disjoint (P.op l).support (P.op l').support

variable {P} {o : List P.Loc}

/-- A fold along the order of the fragment is a fold along `o`, if the steps of locations on
disjoint qubits commute. -/
theorem foldl_eq_of_reorders {β : Type*} {f : β → P.Loc → β} (h : P.Reorders o)
    (hn : o.Nodup) (hm : ∀ l, l ∈ o)
    (hf : ∀ l l', l ≠ l' → Disjoint (P.op l).support (P.op l').support → ∀ z,
      f (f z l) l' = f (f z l') l) (z : β) :
    P.order.foldl f z = o.foldl f z :=
  ((List.perm_ext_iff_of_nodup P.nodup hn).2 fun l => iff_of_true (P.mem_order l) (hm l)
    ).foldl_eq_of_inversions (fun a b hab hba z => if e : a = b then by rw [e] else
      hf a b e (h a b hab hba) z) z

end Order

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- **One location of joint propagation**: the error passes the location and its fault is added
(`errStep`), and the flip at the location is the bit its operation records on the error before
it plus its fault. -/
def recStep (F : P.Loc → Symp Q F2) (x : Symp Q F2 × (P.Loc → F2)) (l : P.Loc) :
    Symp Q F2 × (P.Loc → F2) :=
  (errStep P.op F x.1 l, Function.update x.2 l ((P.op l).bit (x.1 + F l)))

omit [Fintype Q] in
theorem fst_foldl_recStep (F : P.Loc → Symp Q F2) (L : List P.Loc)
    (x : Symp Q F2 × (P.Loc → F2)) :
    (L.foldl (P.recStep F) x).1 = L.foldl (errStep P.op F) x.1 := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih => exact ih _

/-- **The final error and the flips as one fold** along the order of the fragment. -/
theorem foldl_recStep (v : Symp Q F2) (F : P.Loc → Symp Q F2) :
    P.order.foldl (P.recStep F) (v, 0) = (P.outFrame v F, P.flipIn v F) := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [fst_foldl_recStep, outFrame_eq]
  · obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P.mem_order l)
    have hnd : (P.order.takeWhile (fun x => decide (x ≠ l)) ++ l :: B).Nodup := by
      rw [← hB]
      exact P.nodup
    have h := List.foldl_update_apply (P.recStep F) Prod.snd
      (fun x l => (P.op l).bit (x.1 + F l)) (fun _ _ => rfl) hnd (v, 0)
    rw [← hB, fst_foldl_recStep] at h
    rw [h]
    exact (P.flipIn_eq v F l).symm

/-- **Joint propagation steps at locations on disjoint qubits commute**, for faults on the
qubits of their locations. -/
theorem recStep_comm {F : P.Loc → Symp Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) {l l' : P.Loc} (hne : l ≠ l')
    (h : Disjoint (P.op l).support (P.op l').support) (x : Symp Q F2 × (P.Loc → F2)) :
    P.recStep F (P.recStep F x l) l' = P.recStep F (P.recStep F x l') l := by
  have hv : ∀ {a b : P.Loc}, Disjoint (P.op a).support (P.op b).support →
      ∀ q ∈ (P.op b).support, F a (.inl q) = 0 ∧ F a (.inr q) = 0 := fun hab q hq =>
    Symp.notMem_support.1 fun hq' => disjoint_left.1 hab (hF _ hq') hq
  have hn : ∀ {a b : P.Loc}, Disjoint (P.op a).support (P.op b).support →
      ∀ i, (P.op b).qubit i ∉ (P.op a).support := fun hab i hi =>
    disjoint_left.1 hab hi (mem_map_of_mem _ (mem_univ i))
  have hc : ∀ {a b : P.Loc}, Disjoint (P.op a).support (P.op b).support →
      Symp.comap (P.op b).qubit (F a) = 0 := fun hab => by
    funext s
    rcases s with i | i
    · exact (hv hab _ (mem_map_of_mem _ (mem_univ i))).1
    · exact (hv hab _ (mem_map_of_mem _ (mem_univ i))).2
  have hb : ∀ {a b : P.Loc}, Disjoint (P.op a).support (P.op b).support → ∀ e : Symp Q F2,
      (P.op b).bit ((P.op a).act e + F a + F b) = (P.op b).bit (e + F b) := fun hab e =>
    Op.bit_congr _ (by
      rw [map_add, map_add, map_add, Op.comap_act_of_notMem _ (hn hab), hc hab, add_zero])
  have ha : ∀ {a b : P.Loc}, Disjoint (P.op a).support (P.op b).support →
      (P.op b).act (F a) = F a := fun hab => Op.act_eq_self_of_vanish _ _ (hv hab)
  simp only [recStep, errStep, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [Op.act_add, Op.act_add, ha h, ha h.symm, Op.act_comm_of_disjoint _ _ h]
    abel
  · rw [hb h, hb h.symm]
    exact Function.update_comm hne _ _ _

variable {P} {o : List P.Loc} {hn : o.Nodup} {hm : ∀ l, l ∈ o}

/-- The final error and the flips of the reordered fragment, for faults on the qubits of their
locations. -/
theorem outFrame_flipIn_withOrder (h : P.Reorders o) {F : P.Loc → Symp Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) (v : Symp Q F2) :
    ((P.withOrder o hn hm).outFrame v F, (P.withOrder o hn hm).flipIn v F) =
      (P.outFrame v F, P.flipIn v F) :=
  ((P.withOrder o hn hm).foldl_recStep v F).symm.trans
    (((foldl_eq_of_reorders h hn hm fun _ _ hne hd x => P.recStep_comm hF hne hd x) _).symm.trans
      (P.foldl_recStep v F))

/-- **The final error of the reordered fragment** is that of the fragment, for faults on the
qubits of their locations. -/
theorem outFrame_withOrder (h : P.Reorders o) {F : P.Loc → Symp Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) (v : Symp Q F2) :
    (P.withOrder o hn hm).outFrame v F = P.outFrame v F :=
  congrArg Prod.fst (outFrame_flipIn_withOrder h hF v)

/-- **The flips of the reordered fragment** with an input error are those of the fragment, for
faults on the qubits of their locations. -/
theorem flipIn_withOrder (h : P.Reorders o) {F : P.Loc → Symp Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) (v : Symp Q F2) :
    (P.withOrder o hn hm).flipIn v F = P.flipIn v F :=
  congrArg Prod.snd (outFrame_flipIn_withOrder h hF v)

/-- **The flip of the record of the reordered fragment** is that of the fragment, for faults on
the qubits of their locations. -/
theorem flip_withOrder (h : P.Reorders o) {F : P.Loc → Symp Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (P.op l).support) :
    (P.withOrder o hn hm).flip F = P.flip F := by
  rw [← flipIn_zero, ← flipIn_zero, flipIn_withOrder h hF]

/-- **The branch operators of the reordered fragment** are those of the fragment. -/
theorem locOp_withOrder (h : P.Reorders o) (s : P.Loc → F2) :
    (P.withOrder o hn hm).locOp s = P.locOp s := by
  have e := foldl_eq_of_reorders h hn hm
    (f := fun M l => Noiseless.instrMat (P.op l).instr (s l) * M) (fun l l' _ hd M => by
      have c : Commute (Noiseless.instrMat (P.op l').instr (s l'))
          (Noiseless.instrMat (P.op l).instr (s l)) :=
        (P.op l').commute_locMat_of_disjoint (P.op l) hd.symm (s l') (s l)
      simp only [← mul_assoc, c.eq]) 1
  simp only [locOp, List.prod_reverse_map_eq_foldl]
  exact e.symm

/-- **The ideal record law of the reordered fragment** is that of the fragment. -/
theorem recLaw_withOrder (h : P.Reorders o) : (P.withOrder o hn hm).recLaw = P.recLaw := by
  funext s
  rw [recLaw_eq_vecNormSq, recLaw_eq_vecNormSq, locOp_withOrder h]

end Frag

/-! ### Reordered circuits -/

namespace Circ

variable {Out : Type} [Fintype Out] [DecidableEq Out] (C : Circ Out)

/-- **A circuit read in another order**: the same qubits, locations and classical output, the
locations in the order `o`. -/
abbrev withOrder (o : List C.Loc) (hn : o.Nodup) (hm : ∀ l, l ∈ o) : Circ Out where
  Q := C.Q
  frag := C.frag.withOrder o hn hm
  post := C.post

variable {C} {o : List C.Loc} {hn : o.Nodup} {hm : ∀ l, l ∈ o}

omit [Fintype Out] in
/-- **The classical output law of the reordered circuit** is that of the circuit, for faults on
the qubits of their locations: the circuit read in the order `o` has the same outcome
distribution (through `Circ.out_eq`, the ideal record law shifted by the flip). -/
theorem out_withOrder (h : C.frag.Reorders o) {F : C.Loc → Symp C.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (C.frag.op l).support) :
    (C.withOrder o hn hm).out F = C.out F := by
  funext x
  rw [out_eq, out_eq, Frag.recLaw_withOrder h, Frag.flip_withOrder h hF]

end Circ

/-! ### The order of a schedule -/

namespace Frag.Sched

variable {Q : Type} [DecidableEq Q] {P : Frag Q}

/-- **A schedule of a fragment is a schedule of the reordered fragment**, with the same time
steps: two locations on a common qubit are in the same order in both. -/
def withOrder (σ : P.Sched) {o : List P.Loc} (hn : o.Nodup) (hm : ∀ l, l ∈ o)
    (h : P.Reorders o) : (P.withOrder o hn hm).Sched where
  time := σ.time
  compat := List.pairwise_iff_forall_sublist.2 fun {a b} hab q hqa hqb => by
    have hne : a ≠ b := by
      rintro rfl
      exact List.nodup_iff_sublist.1 hn a hab
    rcases List.pair_sublist_or (P.mem_order a) (P.mem_order b) hne with h' | h'
    · exact List.pairwise_iff_forall_sublist.1 σ.compat h' q hqa hqb
    · exact absurd hqa (disjoint_left.1 (h b a h' hab) hqb)

variable (σ : P.Sched)

/-- **The order of a schedule** (Gottesman, `arXiv:1310.2984v3`, l.95: the circuit proceeds in
time steps): the locations sorted by time step, ties in the order of the fragment. -/
def layeredOrder : List P.Loc := P.order.insertionSort fun l l' => σ.time l ≤ σ.time l'

theorem nodup_layeredOrder : σ.layeredOrder.Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.2 P.nodup

theorem mem_layeredOrder (l : P.Loc) : l ∈ σ.layeredOrder :=
  (List.perm_insertionSort _ _).mem_iff.2 (P.mem_order l)

/-- **The order of a schedule is sorted by time step.** -/
theorem pairwise_layeredOrder : σ.layeredOrder.Pairwise fun l l' => σ.time l ≤ σ.time l' := by
  have : Std.Total fun l l' : P.Loc => σ.time l ≤ σ.time l' := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans P.Loc fun l l' => σ.time l ≤ σ.time l' := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ _

/-- **The order of a schedule keeps the order of the fragment on ties**: of two locations in the
order of the fragment, the earlier one comes first if its time step is not later. -/
theorem sublist_layeredOrder {l l' : P.Loc} (h : [l, l'] <+ P.order)
    (ht : σ.time l ≤ σ.time l') : [l, l'] <+ σ.layeredOrder :=
  List.pair_sublist_insertionSort ht h

/-- **The order of a schedule reorders only locations on disjoint qubits**: of two locations on
a common qubit, the earlier one in the order of the fragment has the earlier time step. -/
theorem reorders_layered : P.Reorders σ.layeredOrder := fun l l' h h' => by
  rw [Finset.disjoint_left]
  intro q hq hq'
  have h1 := List.pairwise_iff_forall_sublist.1 σ.compat h q hq hq'
  have h2 := List.pairwise_iff_forall_sublist.1 σ.pairwise_layeredOrder h'
  omega

/-- **The layered fragment of a schedule**: the locations read in order of time step, ties in
the order of the fragment. It is still read sequentially, one location after the other. -/
abbrev layered : Frag Q := P.withOrder σ.layeredOrder σ.nodup_layeredOrder σ.mem_layeredOrder

/-- **The schedule of the layered fragment**: the same time steps. -/
abbrev layeredSched : σ.layered.Sched :=
  σ.withOrder σ.nodup_layeredOrder σ.mem_layeredOrder σ.reorders_layered

end Frag.Sched

end FTQCLean.Tower
