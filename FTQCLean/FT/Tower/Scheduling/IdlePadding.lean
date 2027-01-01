/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.Region

/-!
# Waits added to a Clifford circuit

A program is a list of locations, and only listed locations have faults. To count the faults of the
qubits that wait while others act, the waits are added to the list. This file adds waits after the
locations of a Clifford circuit and proves that this changes nothing but the noise: a fault of an
added wait is a fault of the location before it.

## Main statements

* `STower.Circuit.pad`: the circuit with `n l q` waits on `q` after the location `l`, for every
  qubit `q` of `l`.
* `STower.Circuit.fold`, `STower.Circuit.fold_eq_zero`: the fault of a location together with the
  faults of the waits after it. It is zero if none of them has a fault.
* `STower.Circuit.sum_outVal_pad`: for all Pauli faults, the output of the padded circuit is that
  of the circuit with the folded faults.
* `STower.OutRegions.pad`, `STower.Circuit.prepFirstH_pad`: regions of the outputs and preparations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Chapter 10, where the waits of a circuit are locations.
-/

open Finset Matrix CSSTower HTower

namespace STower

section Fold

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The fault of a location with the `X` flips `X` and the `Z` flips `Z` of its qubits. -/
def qFault (X Z : Q → Bool) : Op Q → Fault
  | .cnot a b _ => (((X a, X b), false), ((Z a, Z b), false))
  | .prep q => (((X q, false), false), ((Z q, false), false))
  | .meas q => (((X q, false), false), ((Z q, false), false))
  | .wait q => (((X q, false), false), ((Z q, false), false))

/-- The sign of the flips `X`, `Z` of the qubit `q` on an operator. -/
def qSign (X Z : Q → Bool) (w : PV Q) (q : Q) : Bool := (Z q && w.2.1 q) + (w.2.2 q && X q)

theorem fsgn_add_qFault (β c : Bool) (op : Op Q) (f : Fault) (X Z : Q → Bool) (w : PV Q) :
    fsgn β c op (f + qFault X Z op) (false, w.2.1, w.2.2) =
      fsgn β c op f (false, w.2.1, w.2.2) + (op.supp.map (qSign X Z w)).sum := by
  rw [fsgn_add]
  congr 1
  have h : measFlip β op (qFault X Z op) = false := by cases op <;> cases β <;> rfl
  rw [fsgn, h, Bool.and_false, Bool.add_false]
  cases op with
  | cnot a b h =>
    simp only [faultX, faultZ, qFault, qSign, Op.supp, add_dotProduct, dotProduct_add,
      single_dotProduct, dotProduct_single, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Bool.mul_eq_and]
    exact (add_add_add_comm _ _ _ _).trans (congrArg _ (Bool.add_false _).symm)
  | _ =>
    simp only [faultX, faultZ, qFault, qSign, Op.supp, single_dotProduct, dotProduct_single,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.mul_eq_and]
    exact (Bool.add_false _).symm

theorem sstep_add_qFault (β h p d c : Bool) (op : Op Q) (f : Fault) (X Z : Q → Bool) (w : PV Q) :
    sstep β h p d c op (f + qFault X Z op) w =
      addPh (sgn4 (op.supp.map (qSign X Z w)).sum) (sstep β h p d c op f w) := by
  rw [sstep_fault, sstep_fault β h p d c op f, fsgn_add_qFault, sgn4_add, addPh_addPh]

variable {L : Type}

/-- **Plain waits on one qubit** add the sign of their faults. -/
theorem sback_waits {K : Type} (β had ph dg a : L → Bool) (F : L → Fault) (g : K → L) (q : Q)
    (h1 : ∀ i, had (g i) = false) (h2 : ∀ i, ph (g i) = false) (h3 : ∀ i, a (g i) = false)
    (is : List K) (w : PV Q) :
    sback β had ph dg a F (is.map fun i => (g i, .wait q)) (some w) =
      addPh (sgn4 (qSign (fun _ => (is.map fun i => (F (g i)).1.1.1).sum)
        (fun _ => (is.map fun i => (F (g i)).2.1.1).sum) w q)) (some w) := by
  induction is with
  | nil =>
    have h : qSign (fun _ => (([] : List K).map fun i => (F (g i)).1.1.1).sum)
        (fun _ => (([] : List K).map fun i => (F (g i)).2.1.1).sum) w q = false := by
      cases h1 : w.2.1 q <;> cases h2 : w.2.2 q <;> simp only [qSign, h1, h2] <;> rfl
    rw [h]
    exact (addPh_zero _).symm
  | cons i is ih =>
    rw [List.map_cons, sback_cons, ih]
    have h := sstep_addPh (β (g i)) false false (dg (g i)) false (.wait q) (F (g i)) w
    rw [h1, h2, h3]
    refine (h _).trans ?_
    rw [sstep_fault]
    have h0 : sstep (β (g i)) false false (dg (g i)) false (.wait q) 0 w = some w := by
      simp [sstep, hstep, hbase, fsgn_zero, liftW, sgn4]
    rw [h0, addPh_addPh, ← sgn4_add]
    congr 2
    simp only [fsgn, faultX, faultZ, single_dotProduct, dotProduct_single, List.map_cons,
      List.sum_cons, qSign, Bool.false_and, Bool.add_false, Bool.mul_eq_and]
    generalize (is.map fun i => (F (g i)).1.1.1).sum = A
    generalize (is.map fun i => (F (g i)).2.1.1).sum = B
    revert A B
    cases w.2.1 q <;> cases w.2.2 q <;> cases (F (g i)).1.1.1 <;> cases (F (g i)).2.1.1 <;> decide

end Fold

section Pad

variable {Q L : Type}

/-- The labels of a padded program: those of the program, and the waits on `q` after `l`. -/
abbrev PadLab (n : L → Q → ℕ) : Type := L ⊕ Σ x : L × Q, Fin (n x.1 x.2)

/-- The waits after a location: `n l q` waits on each of its qubits `q`. -/
def waitsAt (n : L → Q → ℕ) (x : L × Op Q) : List (PadLab n × Op Q) :=
  x.2.supp.flatMap fun q => (List.finRange (n x.1 q)).map fun i => (Sum.inr ⟨(x.1, q), i⟩, .wait q)

/-- **A program with waits added** after its locations. -/
def padP (n : L → Q → ℕ) (P : List (L × Op Q)) : List (PadLab n × Op Q) :=
  P.flatMap fun x => (Sum.inl x.1, x.2) :: waitsAt n x

theorem mem_waitsAt {n : L → Q → ℕ} {x : L × Op Q} {y : PadLab n × Op Q} :
    y ∈ waitsAt n x ↔ ∃ q ∈ x.2.supp, ∃ i, y = (Sum.inr ⟨(x.1, q), i⟩, .wait q) := by
  simp only [waitsAt, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, eq_comm]

/-- The location before a location of the padded program: itself, or the one that it follows. -/
def padBase {n : L → Q → ℕ} : PadLab n → L := Sum.elim id fun x => x.1.1

/-- The locations of a padded program. -/
theorem exists_of_mem_padP {n : L → Q → ℕ} {P : List (L × Op Q)} {y : PadLab n × Op Q}
    (hy : y ∈ padP n P) : ∃ x ∈ P, y ∈ (Sum.inl x.1, x.2) :: waitsAt n x ∧ padBase y.1 = x.1 ∧
      y.2.supp ⊆ x.2.supp := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  refine ⟨x, hx, hy, ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨rfl, fun _ h => h⟩
  · obtain ⟨q, hq, i, rfl⟩ := mem_waitsAt.1 hy
    exact ⟨rfl, fun z hz => List.mem_singleton.1 hz ▸ hq⟩

theorem nodup_waitsAt (n : L → Q → ℕ) (x : L × Op Q) :
    ((waitsAt n x).map Prod.fst).Nodup := by
  have h : ∀ l : List Q, l.Nodup → ((l.flatMap fun q => (List.finRange (n x.1 q)).map fun i =>
      ((Sum.inr ⟨(x.1, q), i⟩ : PadLab n), Op.wait q)).map Prod.fst).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ => List.nodup_nil
    | cons q l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.map_append, List.map_map]
      refine List.Nodup.append ((List.nodup_finRange _).map fun i j h => by simpa using h)
        (ih hl.2) fun z h1 h2 => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨y, hy, he⟩ := List.mem_map.1 h2
      obtain ⟨q', hq', hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      have h3 : q' = q := by
        have := congrArg (Sum.elim (fun _ => none) fun z : (Σ x : L × Q, Fin (n x.1 x.2)) =>
          some z.1.2) he
        simpa using this
      exact hl.1 (h3 ▸ hq')
  exact h _ x.2.supp_nodup

theorem nodup_padP (n : L → Q → ℕ) {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) :
    ((padP n P).map Prod.fst).Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons x P ih =>
    rw [List.map_cons, List.nodup_cons] at hP
    rw [padP, List.flatMap_cons, List.map_append, List.map_cons]
    refine List.Nodup.append (List.nodup_cons.2 ⟨fun h => ?_, nodup_waitsAt n x⟩) (ih hP.2)
      fun z h1 h2 => ?_
    · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
      obtain ⟨q, -, i, rfl⟩ := mem_waitsAt.1 hy
      cases he
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h2
      obtain ⟨x', hx', -, h3, -⟩ := exists_of_mem_padP hy
      have h4 : padBase y.1 = x.1 := by
        rcases List.mem_cons.1 h1 with h1 | h1
        · rw [h1]; rfl
        · obtain ⟨y', hy', he⟩ := List.mem_map.1 h1
          obtain ⟨q, -, i, rfl⟩ := mem_waitsAt.1 hy'
          rw [← he]; rfl
      exact hP.1 (h4 ▸ h3 ▸ List.mem_map_of_mem hx')

variable [Fintype Q] [DecidableEq Q]

/-- The `X` flips on `q` of the waits after `l`, added up. -/
def foldX {n : L → Q → ℕ} (F : PadLab n → Fault) (l : L) (q : Q) : Bool :=
  ((List.finRange (n l q)).map fun i => (F (Sum.inr ⟨(l, q), i⟩)).1.1.1).sum

/-- The `Z` flips on `q` of the waits after `l`, added up. -/
def foldZ {n : L → Q → ℕ} (F : PadLab n → Fault) (l : L) (q : Q) : Bool :=
  ((List.finRange (n l q)).map fun i => (F (Sum.inr ⟨(l, q), i⟩)).2.1.1).sum

/-- **The fault of a location with the faults of the waits after it.** -/
def foldF {n : L → Q → ℕ} (F : PadLab n → Fault) (l : L) (op : Op Q) : Fault :=
  F (Sum.inl l) + qFault (foldX F l) (foldZ F l) op

omit [Fintype Q] [DecidableEq Q] in
theorem foldF_eq_zero {n : L → Q → ℕ} {F : PadLab n → Fault} {l : L} (op : Op Q)
    (h : ∀ s, padBase s = l → F s = 0) : foldF F l op = 0 := by
  have hs : ∀ {K : Type} (is : List K), (is.map fun _ => (0 : Bool)).sum = false := fun is => by
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.map_cons, List.sum_cons, ih]; rfl
  have h1 : foldX F l = fun _ => false := funext fun q => by
    simp only [foldX, h (Sum.inr ⟨(l, q), _⟩) rfl]
    exact hs _
  have h2 : foldZ F l = fun _ => false := funext fun q => by
    simp only [foldZ, h (Sum.inr ⟨(l, q), _⟩) rfl]
    exact hs _
  rw [foldF, h1, h2, h _ rfl]
  cases op <;> rfl

theorem sback_waitsAt {n : L → Q → ℕ} (β had ph dg a : L → Bool) (F : PadLab n → Fault)
    (x : L × Op Q) (w : PV Q) :
    sback (Sum.elim β fun _ => false) (Sum.elim had fun _ => false) (Sum.elim ph fun _ => false)
      (Sum.elim dg fun _ => false) (Sum.elim a fun _ => false) F (waitsAt n x) (some w) =
      addPh (sgn4 (x.2.supp.map (qSign (foldX F x.1) (foldZ F x.1) w)).sum) (some w) := by
  have h : ∀ l : List Q, sback (Sum.elim β fun _ => false) (Sum.elim had fun _ => false)
      (Sum.elim ph fun _ => false) (Sum.elim dg fun _ => false) (Sum.elim a fun _ => false) F
      (l.flatMap fun q => (List.finRange (n x.1 q)).map fun i =>
        ((Sum.inr ⟨(x.1, q), i⟩ : PadLab n), Op.wait q)) (some w) =
      addPh (sgn4 (l.map (qSign (foldX F x.1) (foldZ F x.1) w)).sum) (some w) := by
    intro l
    induction l with
    | nil => exact (addPh_zero _).symm
    | cons q l ih =>
      rw [List.flatMap_cons, sback_append, ih, sback_addPh,
        sback_waits _ _ _ _ _ F (fun i => (Sum.inr ⟨(x.1, q), i⟩ : PadLab n)) q (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl), addPh_addPh, List.map_cons, List.sum_cons, sgn4_add]
      rfl
  exact h _

/-- **The evolution of a padded program** is that of the program with the folded faults. -/
theorem sback_padP {n : L → Q → ℕ} (β had ph dg a : L → Bool) (F : PadLab n → Fault)
    (G : L → Fault) (P : List (L × Op Q)) (hG : ∀ x ∈ P, G x.1 = foldF F x.1 x.2) (W : PW Q) :
    sback (Sum.elim β fun _ => false) (Sum.elim had fun _ => false) (Sum.elim ph fun _ => false)
      (Sum.elim dg fun _ => false) (Sum.elim a fun _ => false) F (padP n P) W =
      sback β had ph dg a G P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [padP, List.flatMap_cons, sback_append, ← padP,
      ih fun y hy => hG y (List.mem_cons_of_mem _ hy), sback_cons, sback_cons]
    cases sback β had ph dg a G P W with
    | none => rw [sback_none]; rfl
    | some w =>
      rw [sback_waitsAt, hG x List.mem_cons_self]
      exact (sstep_addPh _ _ _ _ _ _ _ w _).trans (sstep_add_qFault _ _ _ _ _ _ _ _ _ w).symm

end Pad

namespace Circuit

variable {Out : Type} (C : Circuit Out)

theorem exists_op (l : C.L) : ∃ op, (l, op) ∈ C.prog := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (C.complete l)
  exact ⟨x.2, hx⟩

/-- The operation of a location. -/
noncomputable def opAt (l : C.L) : Op C.Q := (C.exists_op l).choose

theorem opAt_mem (l : C.L) : (l, C.opAt l) ∈ C.prog := (C.exists_op l).choose_spec

theorem opAt_eq {x : C.L × Op C.Q} (hx : x ∈ C.prog) : C.opAt x.1 = x.2 :=
  congrArg Prod.snd (List.inj_on_of_nodup_map C.nodup (C.opAt_mem x.1) hx rfl)

variable (n : C.L → C.Q → ℕ) (hn : ∀ l q, q ∉ (C.opAt l).supp → n l q = 0)

/-- **The circuit with waits added**: `n l q` plain waits on `q` after the location `l`. -/
def pad : Circuit Out where
  Q := C.Q
  L := PadLab n
  prog := padP n C.prog
  nodup := nodup_padP n C.nodup
  complete := by
    rintro (l | ⟨⟨l, q⟩, i⟩)
    · exact List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨_, C.opAt_mem l, List.mem_cons_self⟩, rfl⟩
    · refine List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨_, C.opAt_mem l, List.mem_cons_of_mem _
        (mem_waitsAt.2 ⟨q, ?_, i, rfl⟩)⟩, rfl⟩
      by_contra h
      exact (Nat.pos_iff_ne_zero.1 i.pos) (hn l q h)
  basis := Sum.elim C.basis fun _ => false
  readout r := C.readout (r ∘ Sum.inl)
  had := Sum.elim C.had fun _ => false
  ph := Sum.elim C.ph fun _ => false
  dg := Sum.elim C.dg fun _ => false

/-- **The folded faults**: the fault of every location with those of the waits after it. -/
noncomputable def fold {n : C.L → C.Q → ℕ} (F : PadLab n → Fault) (l : C.L) : Fault :=
  foldF F l (C.opAt l)

theorem fold_eq_zero {n : C.L → C.Q → ℕ} {F : PadLab n → Fault} {l : C.L}
    (h : ∀ s, padBase s = l → F s = 0) : C.fold F l = 0 :=
  foldF_eq_zero _ h

/-- **The waits change only the noise.** For all Pauli faults `F`, the output of the padded circuit
on the records of `C` is the output of `C` with the folded faults. -/
theorem sum_outVal_pad (F : PadLab n → Fault) (w : PV C.Q) (r : C.L → Bool) :
    ∑ r' : PadLab n → Bool, (if r' ∘ Sum.inl = r then (C.pad n hn).outVal F w r' else 0) =
      C.outVal (C.fold F) w r := by
  refine congrFun (eq_of_sum_chiR_eq (μ := fun r => ∑ r' : PadLab n → Bool,
    (if r' ∘ Sum.inl = r then (C.pad n hn).outVal F w r' else 0)) fun a => ?_) r
  have h1 := (C.pad n hn).fourier_outVal F w (Sum.elim a fun _ => false)
  have h2 := sback_padP C.basis C.had C.ph C.dg a F (C.fold F) C.prog
    (fun x hx => by rw [fold, C.opAt_eq hx]) (some w)
  rw [C.fourier_outVal, ← h2]
  refine Eq.trans ?_ h1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => ?_
  have h3 : chiR (Sum.elim a fun _ => false) r' = chiR a (r' ∘ Sum.inl) := by
    refine (Fintype.prod_sum_type _).trans ((congrArg (_ * ·) (prod_eq_one fun x _ => ?_)).trans
      (mul_one _))
    simp
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact congrArg (fun x : ℝ => (x : ℂ) * _) h3.symm

theorem _root_.STower.prepFirstH_padP {Q L : Type} {n : L → Q → ℕ} (had : L → Bool) :
    ∀ {S : Set Q} {P : List (L × Op Q)}, PrepFirstH had S P →
      PrepFirstH (Sum.elim had fun _ => false : PadLab n → Bool) S (padP n P)
  | _, [], _ => trivial
  | S, (l, op) :: P, h => by
    have h1 : ∀ (S : Set Q) (A B : List (PadLab n × Op Q)), (∀ y ∈ A, ∃ q, y.2 = .wait q ∧
        (Sum.elim had fun _ => false : PadLab n → Bool) y.1 = false) →
        PrepFirstH (Sum.elim had fun _ => false) S B →
        PrepFirstH (Sum.elim had fun _ => false) S (A ++ B) := by
      intro S A B hA hB
      induction A with
      | nil => exact hB
      | cons y A ih =>
        obtain ⟨l, op⟩ := y
        obtain ⟨q, hq, hh⟩ := hA _ List.mem_cons_self
        obtain rfl : op = .wait q := hq
        exact ⟨fun h => absurd (hh.symm.trans h) (by decide),
          ih fun y hy => hA y (List.mem_cons_of_mem _ hy)⟩
    have h2 : ∀ y ∈ waitsAt n (l, op), ∃ q, y.2 = .wait q ∧
        (Sum.elim had fun _ => false : PadLab n → Bool) y.1 = false := fun y hy => by
      obtain ⟨q, -, i, rfl⟩ := mem_waitsAt.1 hy
      exact ⟨q, rfl, rfl⟩
    cases op with
    | prep q => exact h1 (insert q S) _ _ h2 (prepFirstH_padP had (S := insert q S) (P := P) h)
    | cnot a b _ => exact ⟨h.1, h.2.1, h1 _ _ _ h2 (prepFirstH_padP had h.2.2)⟩
    | meas q => exact ⟨h.1, h1 _ _ _ h2 (prepFirstH_padP had h.2)⟩
    | wait q => exact ⟨h.1, h1 _ _ _ h2 (prepFirstH_padP had h.2)⟩

theorem prepFirstH_pad (h : PrepFirstH C.gates ∅ C.prog) :
    PrepFirstH (C.pad n hn).gates ∅ (C.pad n hn).prog := by
  have e : (C.pad n hn).gates = Sum.elim C.gates fun _ => false :=
    funext fun s => by cases s <;> rfl
  rw [e]
  exact prepFirstH_padP C.gates h

end Circuit

theorem Closed.padP {Q L : Type} (n : L → Q → ℕ) {P : List (L × Op Q)} {S : Set L}
    (h : Closed P S) : Closed (padP n P) {s | padBase s ∈ S} := by
  have hb : ∀ (x : L × Op Q), ∀ y ∈ (Sum.inl x.1, x.2) :: waitsAt n x,
      padBase y.1 = x.1 ∧ y.2.supp ⊆ x.2.supp := fun x y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨rfl, fun _ h => h⟩
    · obtain ⟨q, hq, i, rfl⟩ := mem_waitsAt.1 hy
      exact ⟨rfl, fun z hz => List.mem_singleton.1 hz ▸ hq⟩
  refine List.pairwise_flatMap.2 ⟨fun x _ => ?_, h.imp fun {x x'} hx y hy y' hy' h1 h2 => ?_⟩
  · refine List.pairwise_of_forall_mem_list fun y hy y' hy' h1 _ => ?_
    exact (((hb x y' hy').1.trans (hb x y hy).1.symm) ▸ h1 : padBase y'.1 ∈ S)
  · obtain ⟨z, hz, hz'⟩ := h2
    have h3 : x.1 ∈ S := (hb x y hy).1 ▸ h1
    exact ((hb x' y' hy').1 ▸ hx h3 ⟨z, (hb x y hy).2 hz, (hb x' y' hy').2 hz'⟩ :
      padBase y'.1 ∈ S)

/-- **The regions of the outputs of a padded circuit**: a wait is in the region of the location that
it follows. There are no waits on an output after its last location. -/
def OutRegions.pad {Out I : Type} {C : Circuit Out} {o : I → C.Q} (R : OutRegions C o)
    (n : C.L → C.Q → ℕ) (hn : ∀ l q, q ∉ (C.opAt l).supp → n l q = 0)
    (hl : ∀ i, n (R.last i) (o i) = 0) : OutRegions (C.pad n hn) o where
  reg i := {s | padBase s ∈ R.reg i}
  closed i := (R.closed i).padP n
  disjoint i j hij := Set.disjoint_left.2 fun _ h h' =>
    Set.disjoint_left.1 (R.disjoint i j hij) h h'
  only i j y hy hr ho := by
    obtain ⟨x, hx, -, h1, h2⟩ := exists_of_mem_padP hy
    exact R.only i j x hx (h1 ▸ hr) (h2 ho)
  last i := Sum.inl (R.last i)
  last_mem i := R.last_mem i
  last_spec i := by
    obtain ⟨A, B, h1, h2, l, h3⟩ := R.last_spec i
    refine ⟨STower.padP n A, STower.padP n B, ?_, fun y hy h => ?_, Sum.inl l, ?_⟩
    · change _ = STower.padP n C.prog
      have h4 : waitsAt n (R.last i, Op.wait (o i)) = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun y hy => by
          obtain ⟨q, hq, k, -⟩ := mem_waitsAt.1 hy
          obtain rfl : q = o i := List.mem_singleton.1 hq
          exact (Nat.pos_iff_ne_zero.1 k.pos) (hl i)
      rw [← h1, STower.padP, STower.padP, STower.padP, List.flatMap_append, List.flatMap_cons, h4]
      rfl
    · obtain ⟨x, hx, -, -, h4⟩ := exists_of_mem_padP hy
      exact h2 x hx (h4 h)
    · exact List.mem_flatMap.2 ⟨_, h3, List.mem_cons_self⟩
  plain i := R.plain i

end STower
