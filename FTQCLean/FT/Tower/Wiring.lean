/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlock
import FTQCLean.FT.Tower.LinkGadgets

/-!
# The wiring of a program of locations

A circuit is a list of locations with pairwise distinct labels, and each location acts on a list
of bits (its support). The *links* of the circuit (`BitTower.Link`) are the pieces of wire of a bit
between a location and the next location acting on that bit (`BitTower.nextUse`); a bit that is not
used again has no outgoing link. `BitTower.wiring` is the circuit graph as a `DagExRec.Wiring`, so
that the extended rectangles, Procedure 14.1 and the disjoint witnesses of
`FTQCLean.FT.ExRec.MultiBlock` apply. Only the supports of the locations matter here, so the type
`I` of the locations is arbitrary with a support map (`BitTower.HasSupp`): the bit circuits of
`FTQCLean.FT.Tower.Circuit` and the measurement-free circuits of
`FTQCLean.FT.MeasurementFree.CoherentTower` are instances.

## Main definitions

* `BitTower.HasSupp`: a type of locations with supports.
* `BitTower.firstUse`, `BitTower.nextUse`, `BitTower.outs`, `BitTower.Link`, `BitTower.wiring`.

## Main statements

* `BitTower.lpos_lt_of_nextUse`: links go forward in time.
* `BitTower.link_eq_of_cons_eq`: a location has at most one incoming link per bit.
* `BitTower.deg_wiring_le_of`: a location on at most `n` bits has at most `2 n` links.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1 (the model of locations), Definitions 10.2, 10.6 and 14.2.
-/

open Finset

namespace BitTower

/-- **A type of locations with supports**: the location `ins` acts on the bits `supp ins`. -/
class HasSupp (I : Type) (Q : outParam Type) where
  /-- The bits a location acts on. -/
  supp : I → List Q

open HasSupp

section Uses

variable {I Q L : Type} [HasSupp I Q] [DecidableEq Q] [DecidableEq L]

/-- The first location of `P` acting on the bit `q`. -/
def firstUse : List (L × I) → Q → Option L
  | [], _ => none
  | (l, ins) :: P, q => if q ∈ supp ins then some l else firstUse P q

/-- The next location acting on `q` after the location labelled `l`. -/
def nextUse : List (L × I) → L → Q → Option L
  | [], _, _ => none
  | (l', _) :: P, l, q => if l' = l then firstUse P q else nextUse P l q

/-- The bits the location labelled `l` acts on (empty if there is no such location). -/
def outs : List (L × I) → L → List Q
  | [], _ => []
  | (l', ins) :: P, l => if l' = l then supp ins else outs P l

/-- The position of the label `l` in the circuit (its time step). -/
def lpos : List (L × I) → L → ℕ
  | [], _ => 0
  | (l', _) :: P, l => if l' = l then 0 else lpos P l + 1

omit [DecidableEq L] in
@[simp]
theorem firstUse_cons (l : L) (ins : I) (P : List (L × I)) (q : Q) :
    firstUse ((l, ins) :: P) q = if q ∈ supp ins then some l else firstUse P q := rfl

omit [DecidableEq Q] in
theorem lpos_le_length (P : List (L × I)) (l : L) : lpos P l ≤ P.length := by
  induction P with
  | nil => simp [lpos]
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [lpos, List.length_cons]
    split_ifs <;> omega

omit [DecidableEq L] in
theorem mem_of_firstUse {P : List (L × I)} {q : Q} {j : L} (h : firstUse P q = some j) :
    j ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · simp [← Option.some_inj.mp h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_nextUse {P : List (L × I)} {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : j ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [nextUse] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_of_firstUse h)
    · exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq Q] in
theorem exists_of_mem_outs {P : List (L × I)} {l : L} {q : Q} (h : q ∈ outs P l) :
    ∃ ins, (l, ins) ∈ P ∧ q ∈ supp ins := by
  induction P with
  | nil => simp [outs] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [outs] at h
    split_ifs at h with hl
    · exact ⟨ins, by simp [hl], h⟩
    · obtain ⟨ins', h1, h2⟩ := ih h
      exact ⟨ins', List.mem_cons_of_mem _ h1, h2⟩

omit [DecidableEq Q] in
theorem mem_of_mem_outs {P : List (L × I)} {l : L} {q : Q} (h : q ∈ outs P l) :
    l ∈ P.map Prod.fst := by
  obtain ⟨ins, h1, -⟩ := exists_of_mem_outs h
  exact List.mem_map.mpr ⟨_, h1, rfl⟩

omit [DecidableEq Q] in
theorem length_outs_le_of {n : ℕ} (hn : ∀ ins : I, (supp ins).length ≤ n) (P : List (L × I))
    (l : L) : (outs P l).length ≤ n := by
  induction P with
  | nil => simp [outs]
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [outs]
    split_ifs
    · exact hn ins
    · exact ih

theorem nextUse_append {pre P : List (L × I)} {l : L} (ins : I)
    (hl : l ∉ pre.map Prod.fst) (q : Q) : nextUse (pre ++ (l, ins) :: P) l q = firstUse P q := by
  induction pre with
  | nil => simp [nextUse]
  | cons x pre ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, nextUse, ite_eq_right (Ne.symm hl.1)]
    exact ih hl.2

omit [DecidableEq Q] in
theorem outs_append {pre P : List (L × I)} {l : L} (ins : I)
    (hl : l ∉ pre.map Prod.fst) : outs (pre ++ (l, ins) :: P) l = supp ins := by
  induction pre with
  | nil => simp [outs]
  | cons x pre ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, outs, ite_eq_right (Ne.symm hl.1)]
    exact ih hl.2

variable {P : List (L × I)}

theorem mem_outs_of_firstUse (hP : (P.map Prod.fst).Nodup) {q : Q} {j : L}
    (h : firstUse P q = some j) : q ∈ outs P j := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · cases h
      simpa [outs] using hq
    · have hj := mem_of_firstUse h
      have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
      simp only [outs, ite_eq_right hne]
      exact ih hP.2 h

theorem mem_outs_of_nextUse (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : q ∈ outs P j := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
    simp only [outs, ite_eq_right hne]
    split_ifs at h
    · exact mem_outs_of_firstUse hP.2 h
    · exact ih hP.2 h

/-- **Links go forward in time**: the next use of a bit comes after the location. -/
theorem lpos_lt_of_nextUse (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : lpos P l < lpos P j := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
    simp only [lpos, ite_eq_right hne]
    split_ifs at h ⊢ with hl
    · omega
    · exact Nat.succ_lt_succ (ih hP.2 h)

/-- The first use of a bit comes no later than any use of it. -/
theorem lpos_firstUse_le (hP : (P.map Prod.fst).Nodup) {q : Q} {j l' : L}
    (h : firstUse P q = some j) (hl' : q ∈ outs P l') : lpos P j ≤ lpos P l' := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · cases h
      simp [lpos]
    · have hj := mem_of_firstUse h
      have hne : l₀ ≠ j := fun he => hP.1 (he ▸ hj)
      simp only [outs] at hl'
      split_ifs at hl' with h0
      · exact absurd hl' hq
      · simp only [lpos, ite_eq_right hne, ite_eq_right h0]
        exact Nat.succ_le_succ (ih hP.2 h hl')

/-- The next use of a bit after `l` comes no later than any later use of it. -/
theorem lpos_nextUse_le (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j l' : L}
    (h : nextUse P l q = some j) (hl' : q ∈ outs P l') (hlt : lpos P l < lpos P l') :
    lpos P j ≤ lpos P l' := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l₀ ≠ j := fun he => hP.1 (he ▸ hj)
    by_cases h0 : l₀ = l'
    · simp only [lpos, ite_eq_left h0] at hlt
      omega
    simp only [outs, ite_eq_right h0] at hl'
    simp only [lpos, ite_eq_right hne, ite_eq_right h0] at hlt ⊢
    split_ifs at h hlt with hl
    · exact Nat.succ_le_succ (lpos_firstUse_le hP.2 h hl')
    · exact Nat.succ_le_succ (ih hP.2 h hl' (by omega))

omit [DecidableEq Q] in
theorem lpos_injOn {l l' : L} (hl : l ∈ P.map Prod.fst) (hl' : l' ∈ P.map Prod.fst)
    (h : lpos P l = lpos P l') : l = l' := by
  induction P with
  | nil => simp at hl
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.mem_cons] at hl hl'
    simp only [lpos] at h
    split_ifs at h with h1 h2 h2
    · exact h1.symm.trans h2
    · rcases hl with hl | hl
      · exact absurd hl.symm h1
      rcases hl' with hl' | hl'
      · exact absurd hl'.symm h2
      exact ih hl hl' (by omega)

end Uses

/-! ### Links and the wiring of a circuit -/

section Wiring

variable {I Q L : Type} [HasSupp I Q] [DecidableEq Q] [DecidableEq L]

/-- The pair `(l, q)` is a link: `q` is a bit of the location `l` and is used again later. -/
def IsLink (P : List (L × I)) (p : L × Q) : Prop :=
  p.2 ∈ outs P p.1 ∧ (nextUse P p.1 p.2).isSome = true

instance (P : List (L × I)) : DecidablePred (IsLink P) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- A link leaves a location of the circuit acting on its bit. -/
theorem IsLink.exists_mem {P : List (L × I)} {p : L × Q} (h : IsLink P p) :
    ∃ x ∈ P, x.1 = p.1 ∧ p.2 ∈ supp x.2 := by
  obtain ⟨ins, hm, hq⟩ := exists_of_mem_outs h.1
  exact ⟨_, hm, rfl, hq⟩

/-- **The links of a circuit**: the wire of the bit `q` from the location `l` to the next
location acting on `q`. In the fault-tolerant simulation an EC gadget sits on every link. -/
abbrev Link (P : List (L × I)) : Type :=
  {p : L × Q // IsLink P p}

variable {P : List (L × I)}

/-- The location consuming a link: the next use of its bit. -/
def Link.cons (k : Link P) : L :=
  (nextUse P k.val.1 k.val.2).get k.property.2

theorem Link.nextUse_eq (k : Link P) : nextUse P k.val.1 k.val.2 = some k.cons :=
  (Option.some_get _).symm

/-- **The wiring of a circuit** (`DagExRec.Wiring`): a link leaves the location `l` and enters
the next use of its bit; the time step of a location is its position. -/
def wiring (P : List (L × I)) (hP : (P.map Prod.fst).Nodup) :
    DagExRec.Wiring L (Link P) where
  prod k := k.val.1
  cons k := k.cons
  rk := lpos P
  rk_lt k := lpos_lt_of_nextUse hP k.nextUse_eq
  depth := P.length + 1
  rk_lt_depth j := Nat.lt_succ_of_le (lpos_le_length P j)

@[simp]
theorem wiring_prod (hP : (P.map Prod.fst).Nodup) (k : Link P) : (wiring P hP).prod k = k.val.1 :=
  rfl

@[simp]
theorem wiring_cons (hP : (P.map Prod.fst).Nodup) (k : Link P) : (wiring P hP).cons k = k.cons :=
  rfl

/-- **A location has at most one incoming link per bit**: two links on the same bit entering the
same location are equal. -/
theorem link_eq_of_cons_eq (hP : (P.map Prod.fst).Nodup) {k k' : Link P}
    (hq : k.val.2 = k'.val.2) (hc : k.cons = k'.cons) : k = k' := by
  obtain ⟨⟨l, q⟩, hk⟩ := k
  obtain ⟨⟨l', q'⟩, hk'⟩ := k'
  simp only at hq
  subst hq
  set j := Link.cons ⟨(l', q), hk'⟩
  have h1 : nextUse P l q = some j := hc ▸ Link.nextUse_eq (P := P) ⟨(l, q), hk⟩
  have h2 : nextUse P l' q = some j := Link.nextUse_eq (P := P) ⟨(l', q), hk'⟩
  have ho : q ∈ outs P l := hk.1
  have ho' : q ∈ outs P l' := hk'.1
  have hll' : l = l' := by
    rcases lt_trichotomy (lpos P l) (lpos P l') with hlt | heq | hlt
    · have h3 : lpos P j ≤ lpos P l' := lpos_nextUse_le hP h1 ho' hlt
      have h4 : lpos P l' < lpos P j := lpos_lt_of_nextUse hP h2
      omega
    · exact lpos_injOn (mem_of_mem_outs ho) (mem_of_mem_outs ho') heq
    · have h3 : lpos P j ≤ lpos P l := lpos_nextUse_le hP h2 ho hlt
      have h4 : lpos P l < lpos P j := lpos_lt_of_nextUse hP h1
      omega
  subst hll'
  rfl

variable [Fintype Q] [Fintype L]

/-- **A location on at most `n` bits has at most `2 n` links**: at most `n` incoming (one per bit)
and `n` outgoing. -/
theorem deg_wiring_le_of {n : ℕ} (hn : ∀ ins : I, (supp ins).length ≤ n)
    (hP : (P.map Prod.fst).Nodup) (j : L) : (wiring P hP).deg j ≤ 2 * n := by
  classical
  unfold DagExRec.Wiring.deg
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have hc : (univ.filter fun k : Link P => (wiring P hP).cons k = j).card ≤ n := by
    refine (card_le_card_of_injOn (fun k : Link P => k.val.2) (t := (outs P j).toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
        ((List.toFinset_card_le _).trans (length_outs_le_of hn P j))
    · have hk := (mem_filter.mp hk).2
      rw [wiring_cons] at hk
      rw [List.coe_toFinset]
      exact mem_outs_of_nextUse hP (hk ▸ k.nextUse_eq)
    · have hk := (mem_filter.mp hk).2
      have hk' := (mem_filter.mp hk').2
      rw [wiring_cons] at hk hk'
      exact link_eq_of_cons_eq hP h (hk.trans hk'.symm)
  have hp : (univ.filter fun k : Link P => (wiring P hP).prod k = j).card ≤ n := by
    refine (card_le_card_of_injOn (fun k : Link P => k.val.2) (t := (outs P j).toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
        ((List.toFinset_card_le _).trans (length_outs_le_of hn P j))
    · have hk := (mem_filter.mp hk).2
      rw [wiring_prod] at hk
      rw [List.coe_toFinset]
      exact hk ▸ k.property.1
    · have hk := (mem_filter.mp hk).2
      have hk' := (mem_filter.mp hk').2
      rw [wiring_prod] at hk hk'
      exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)
  omega

end Wiring

end BitTower
