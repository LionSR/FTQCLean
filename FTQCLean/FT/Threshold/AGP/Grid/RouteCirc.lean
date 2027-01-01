/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Route
import FTQCLean.FT.Threshold.AGP.Grid.UnivChain

/-!
# The routed circuit of a universal circuit

A universal circuit in the sense of `BS5Tower.UCirc` (CSS operations with bases chosen on earlier
outcomes, on an arbitrary input) is carried out on two adjacent rows of the grid by the routed
program `AGP.Grid.route`. The result is a placed circuit with arriving states
(`AGP.Grid.placed_routeC`), to which the simulation with the `[[7, 1, 3]]` code applies. The
measurements read the bases of the operations that they carry out from the outcomes of the
measurements before them.

## Main definitions

* `AGP.Grid.Plain`: the condition on the circuit: every qubit is prepared at most at its first
  location and measured at most at its last one, and only bases of measurements are chosen on
  outcomes.
* `AGP.Grid.routeC`, `AGP.Grid.routeS`: **the routed circuit and its schedule.**
* `AGP.Grid.routeB`, `AGP.Grid.routeK`: its bases on a record, and the order of its locations.

## Main statements

* `AGP.Grid.placed_routeC`: **the routed circuit is placed on the grid and on two lines.**
* `AGP.Grid.causalB_route`: its bases are chosen on earlier outcomes.
* `AGP.Grid.card_routeC_le`: it has at most `(|L| + 1) (2 |Q| + 1) |Q|` locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.2 and 15.2.2; K. M. Svore, D. P. DiVincenzo and
B. M. Terhal, arXiv:quant-ph/0604090, Section 2; A. M. Stephens, A. G. Fowler and
L. C. L. Hollenberg, arXiv:quant-ph/0702201.
-/

open Finset

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk)

/-! ### The operations that the entries carry out -/

section Carry

variable {Q L : Type} [DecidableEq Q]

/-- **The operation of the program that an entry carries out**, if any, in the physical circuit. -/
def carry (x : REnt Q L) : Option (L × CSSTower.Op Q) := x.2.2.1.map fun l => (l, unp x.1.1 x.2.1)

/-- **The entries of one operation** `op` of the program with the label `l`: they have its rank,
and each is a rest or a move, or carries out `op` at a time at which no state arrives. -/
def EntOf (k : ℕ) (l : L) (op : CSSTower.Op Q) (x : REnt Q L) : Prop :=
  x.2.2.2 = k ∧ ((x.2.2.1 = none ∧ ∃ q, x.2.1 = .wait q) ∨
    (x.2.2.1 = some l ∧ x.2.1 = op ∧ arrives x.1.1 op = false))

variable {e : Q → ℕ} {U : List Q} {τ : ℕ}

omit [DecidableEq Q] in
theorem ent_restR {k t : ℕ} {R : List Q} (l : L) (op : CSSTower.Op Q) :
    (∀ x ∈ restR (L := L) k e t R, EntOf k l op x) ∧
      (restR (L := L) k e t R).filterMap carry = [] :=
  ⟨fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, .inl ⟨rfl, q, rfl⟩⟩, List.filterMap_eq_nil_iff.mpr fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    rfl⟩

omit [DecidableEq Q] in
theorem ent_idle {k : ℕ} {B : Q → Bool} (l : L) (op : CSSTower.Op Q) : ∀ n t : ℕ,
    (∀ x ∈ idle (L := L) k e U B t n, EntOf k l op x) ∧
      (idle (L := L) k e U B t n).filterMap carry = []
  | 0, _ => ⟨by simp [idle], rfl⟩
  | n + 1, t => by
    obtain ⟨h1, h2⟩ := ent_restR (L := L) (k := k) (e := e) (t := t) (R := U.filter B) l op
    obtain ⟨h3, h4⟩ := ent_idle (k := k) (B := B) l op n (t + 1)
    refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1 x) (h3 x), ?_⟩
    rw [idle, List.filterMap_append, h2, h4, List.append_nil]

omit [DecidableEq Q] in
theorem ent_trip {k : ℕ} {B : Q → Bool} {a : Q} (l : L) (op : CSSTower.Op Q) :
    ∀ (ds : List (Option (Fin 4))) (t : ℕ) (p : ℤ × ℤ),
      (∀ x ∈ trip (L := L) k e U B a t p ds, EntOf k l op x) ∧
        (trip (L := L) k e U B a t p ds).filterMap carry = []
  | [], _, _ => ⟨by simp [trip], rfl⟩
  | d :: ds, t, p => by
    obtain ⟨h1, h2⟩ := ent_restR (L := L) (k := k) (e := e) (t := t) (R := U.filter B) l op
    obtain ⟨h3, h4⟩ := ent_trip (k := k) (B := B) (a := a) l op ds (t + 1) (p + unit d)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨rfl, .inl ⟨rfl, a, rfl⟩⟩
        · exact h1 x hx
      · exact h3 x hx
    · rw [trip, List.filterMap_append, h4, List.append_nil]
      exact h2

theorem ent_rblk (k T : ℕ) (A : Q → Bool) (l : L) (op : CSSTower.Op Q) :
    (∀ x ∈ rblk e U τ k T A l op, EntOf k l op x) ∧
      (rblk e U τ k T A l op).filterMap carry = [(l, op)] := by
  have key : ∀ (q : Q), (∀ a c h, op ≠ .cnot a c h) →
      (∀ x ∈ one e U τ k T A l op q, EntOf k l op x) ∧
        (one e U τ k T A l op q).filterMap carry = [(l, op)] := fun q hop => by
    have h0 : arrives none op = false := by cases op <;> rfl
    have h0' : unp none op = op := by cases op <;> rfl
    obtain ⟨h1, h2⟩ := ent_restR (L := L) (k := k) (e := e) (t := T) (R := U.filter (off A q)) l op
    obtain ⟨h3, h4⟩ := ent_idle (L := L) (k := k) (e := e) (U := U) (B := regAfter A op) l op
      (τ - 1) (T + 1)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨rfl, .inr ⟨rfl, rfl, h0⟩⟩
        · exact h1 x hx
      · exact h3 x hx
    · rw [one, List.filterMap_append, h4, List.append_nil, List.filterMap_cons, h2]
      simp [carry, h0']
  cases op with
  | prep q | meas q | wait q => exact key q (by simp)
  | cnot a c hac =>
    obtain ⟨h1, h2⟩ := ent_trip (L := L) (k := k) (e := e) (U := U) (B := off A a) (a := a) l
      (.cnot a c hac) (goPath e a c) T (home e a)
    obtain ⟨h3, h4⟩ := ent_restR (L := L) (k := k) (e := e) (t := T + (gap e a c + 1))
      (R := U.filter (off (off A a) c)) l (.cnot a c hac)
    obtain ⟨h5, h6⟩ := ent_trip (L := L) (k := k) (e := e) (U := U) (B := off A a) (a := a) l
      (.cnot a c hac) (backPath e a c) (T + (gap e a c + 1) + 1) ((e c : ℤ), 1)
    obtain ⟨h7, h8⟩ := ent_idle (L := L) (k := k) (e := e) (U := U) (B := A) l (.cnot a c hac)
      (τ - (2 * gap e a c + 3)) (T + (gap e a c + 1) + 1 + (gap e a c + 1))
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact h1 x hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩
            · exact h3 x hx
          · exact h5 x hx
      · exact h7 x hx
    · rw [rblk, two, List.filterMap_append, h8, List.append_nil, List.filterMap_append, h2,
        List.nil_append, List.filterMap_append, h6, List.append_nil, List.filterMap_cons, h4]
      rfl

/-- **The entries of the routed program** carry out the program, and every entry belongs to an
operation of the program. -/
theorem ent_route (rk : L → ℕ) : ∀ (P : List (L × CSSTower.Op Q)) (T : ℕ) (A : Q → Bool),
    (∀ x ∈ route e U τ rk T A P, ∃ y ∈ P, EntOf (rk y.1 + 1) y.1 y.2 x) ∧
      (route e U τ rk T A P).filterMap carry = P
  | [], _, _ => ⟨by simp [route], rfl⟩
  | (l, op) :: P, T, A => by
    obtain ⟨h1, h2⟩ := ent_rblk (e := e) (U := U) (τ := τ) (rk l + 1) T A l op
    obtain ⟨h3, h4⟩ := ent_route rk P (T + τ) (regAfter A op)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact ⟨_, List.mem_cons_self, h1 x hx⟩
      · obtain ⟨y, hy, h⟩ := h3 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rw [route, List.filterMap_append, h2, h4]
      rfl

theorem sorted_route {rk : L → ℕ} : ∀ (P : List (L × CSSTower.Op Q)) (T : ℕ) (A : Q → Bool),
    (P.Pairwise fun x y => rk x.1 ≤ rk y.1) →
      (route e U τ rk T A P).Pairwise fun x y => x.2.2.2 ≤ y.2.2.2
  | [], _, _, _ => List.Pairwise.nil
  | (l, op) :: P, T, A, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine List.pairwise_append.mpr ⟨?_, sorted_route P _ _ h2, fun x hx y hy => ?_⟩
    · exact (List.pairwise_of_forall_mem_list fun x hx y hy =>
        (((ent_rblk _ T A l op).1 x hx).1.trans ((ent_rblk _ T A l op).1 y hy).1.symm).le)
    · obtain ⟨z, hz, h3⟩ := (ent_route rk P _ _).1 y hy
      rw [((ent_rblk _ T A l op).1 x hx).1, h3.1]
      exact Nat.succ_le_succ (h1 z hz)

/-! ### The number of the entries -/

omit [DecidableEq Q] in
theorem length_slice_le (x : REnt Q L) (k t : ℕ) {B : Q → Bool} {a : Q} (ha : a ∈ U)
    (hB : B a = false) : (x :: restR k e t (U.filter B)).length ≤ U.length := by
  rw [List.length_cons, restR, List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp [hB]⟩

omit [DecidableEq Q] in
theorem length_idle (k : ℕ) (B : Q → Bool) : ∀ n t : ℕ,
    (idle (L := L) k e U B t n).length = n * (U.filter B).length
  | 0, _ => by simp [idle]
  | n + 1, t => by
    rw [idle, List.length_append, length_idle k B n, restR, List.length_map]
    ring

omit [DecidableEq Q] in
theorem length_trip_le (k : ℕ) {B : Q → Bool} {a : Q} (ha : a ∈ U) (hB : B a = false) :
    ∀ (ds : List (Option (Fin 4))) (t : ℕ) (p : ℤ × ℤ),
      (trip (L := L) k e U B a t p ds).length ≤ ds.length * U.length
  | [], _, _ => by simp [trip]
  | d :: ds, t, p => by
    have h1 := length_slice_le (L := L) (e := e) ((d, t, p), .wait a, none, k) k t ha hB
    have h2 := length_trip_le k ha hB ds (t + 1) (p + unit d)
    rw [trip, List.length_append, List.length_cons (as := ds), Nat.succ_mul, add_comm]
    exact Nat.add_le_add h2 h1

theorem length_rblk_le (hall : ∀ q, q ∈ U) (hτ : ∀ a c, 2 * gap e a c + 3 ≤ τ) (k T : ℕ)
    (A : Q → Bool) (l : L) (op : CSSTower.Op Q) :
    (rblk e U τ k T A l op).length ≤ τ * U.length := by
  have hf : ∀ B : Q → Bool, (U.filter B).length ≤ U.length := fun B => List.length_filter_le ..
  have key : ∀ q : Q, (one e U τ k T A l op q).length ≤ τ * U.length := fun q => by
    have h1 := length_slice_le (L := L) (e := e) ((none, T, home e q), op, some l, k) k T (hall q)
      (B := off A q) (by simp [off])
    have h2 := Nat.mul_le_mul_left (τ - 1) (hf (regAfter A op))
    have h3 := hτ q q
    rw [one, List.length_append, length_idle]
    calc _ ≤ U.length + (τ - 1) * U.length := Nat.add_le_add h1 h2
      _ = (1 + (τ - 1)) * U.length := by ring
      _ = τ * U.length := by rw [show 1 + (τ - 1) = τ by omega]
  cases op with
  | prep q | meas q | wait q => exact key q
  | cnot a c hac =>
    have hB : off A a a = false := by simp [off]
    have h1 := length_trip_le (L := L) (e := e) k (hall a) hB (goPath e a c) T (home e a)
    have h2 := length_slice_le (L := L) (e := e)
      ((some 3, T + (gap e a c + 1), ((e c : ℤ), 1)), .cnot a c hac, some l, k) k
      (T + (gap e a c + 1)) (hall c) (B := off (off A a) c) (by simp [off])
    have h3 := length_trip_le (L := L) (e := e) k (hall a) hB (backPath e a c)
      (T + (gap e a c + 1) + 1) ((e c : ℤ), 1)
    have h4 := Nat.mul_le_mul_left (τ - (2 * gap e a c + 3)) (hf A)
    have h5 := hτ a c
    rw [show (goPath e a c).length = gap e a c + 1 by simp [goPath]] at h1
    rw [show (backPath e a c).length = gap e a c + 1 by simp [backPath]] at h3
    rw [rblk, two, List.length_append, length_idle, List.length_append, List.length_append]
    calc _ ≤ (gap e a c + 1) * U.length + (U.length + (gap e a c + 1) * U.length) +
          (τ - (2 * gap e a c + 3)) * U.length :=
          Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add h2 h3)) h4
      _ = ((2 * gap e a c + 3) + (τ - (2 * gap e a c + 3))) * U.length := by ring
      _ = τ * U.length := by rw [show 2 * gap e a c + 3 + (τ - (2 * gap e a c + 3)) = τ by omega]

/-- **The routed program has at most `τ |Q|` locations for one operation of the program.** -/
theorem length_route_le (hall : ∀ q, q ∈ U) (hτ : ∀ a c, 2 * gap e a c + 3 ≤ τ) (rk : L → ℕ) :
    ∀ (P : List (L × CSSTower.Op Q)) (T : ℕ) (A : Q → Bool),
      (route e U τ rk T A P).length ≤ P.length * (τ * U.length)
  | [], _, _ => by simp [route]
  | (l, op) :: P, T, A => by
    have h1 := length_rblk_le hall hτ (rk l + 1) T A l op
    have h2 := length_route_le hall hτ rk P (T + τ) (regAfter A op)
    rw [route, List.length_append, List.length_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add h2 h1

end Carry

/-! ### The routed circuit -/

section Circ

variable {Out : Type} (V : BS5Tower.UCirc Out)

/-- **The condition on a universal circuit**: every qubit is prepared at most at its first location
and measured at most at its last one, and only bases of measurements are chosen on outcomes; the
basis bit of a `CNOT` is `false` (its direction). -/
def Plain : Prop :=
  OneUse V.C.prog ∧ (∀ κ κ' l op, (l, op) ∈ V.C.prog → (∀ q, op ≠ .meas q) →
    V.bas κ l = V.bas κ' l) ∧ ∀ κ l a c h, (l, CSSTower.Op.cnot a c h) ∈ V.C.prog →
      V.bas κ l = false

/-- The column of a qubit. -/
noncomputable def col (q : V.C.Q) : ℕ := (Fintype.equivFin V.C.Q q).val

/-- The qubits of the circuit. -/
noncomputable def qbs : List V.C.Q := (Finset.univ : Finset V.C.Q).toList

/-- The time of one operation. -/
def clock : ℕ := 2 * Fintype.card V.C.Q + 1

open Classical in
/-- **The input qubits**: the circuit never prepares them. -/
noncomputable def isIn (q : V.C.Q) : Bool := decide (∀ x ∈ V.C.prog, x.2 ≠ .prep q)

/-- **The entries of the routed circuit**: the input qubits arrive, and the operations of the
circuit are carried out one after the other. -/
noncomputable def ents : List (REnt V.C.Q V.C.L) :=
  births (col V) ((qbs V).filter (isIn V)) ++
    route (col V) (qbs V) (clock V) V.rk 1 (isIn V) V.C.prog

theorem col_injective : Function.Injective (col V) := fun _ _ h =>
  (Fintype.equivFin V.C.Q).injective (Fin.val_injective h)

theorem nodup_qbs : (qbs V).Nodup := nodup_toList _

theorem mem_qbs (q : V.C.Q) : q ∈ qbs V := mem_toList.mpr (Finset.mem_univ q)

theorem length_qbs : (qbs V).length = Fintype.card V.C.Q := length_toList _

theorem gap_le (a c : V.C.Q) : 2 * gap (col V) a c + 3 ≤ clock V := by
  have h1 : col V a < Fintype.card V.C.Q := (Fintype.equivFin V.C.Q a).isLt
  have h2 : col V c < Fintype.card V.C.Q := (Fintype.equivFin V.C.Q c).isLt
  unfold gap clock
  omega

/-- **The routed circuit is a walk of the qubits on two lines, on disjoint sites.** -/
theorem seg_ents (h : OneUse V.C.prog) :
    ∃ b s', Seg 0 b (fun _ => none) s' (ents V) := by
  have h1 := seg_births (L := V.C.L) (col_injective V) ((qbs V).filter (isIn V)) (fun _ => none)
    ((nodup_qbs V).filter _) fun _ _ => rfl
  have h2 : (fun q => if q ∈ (qbs V).filter (isIn V) then live 1 (home (col V) q) else none) =
      hst (col V) 1 (isIn V) fun _ => none := by
    funext q
    simp [hst, List.mem_filter, mem_qbs]
  rw [h2] at h1
  have hfit : Fit (isIn V) (fun _ => none) V.C.prog := fun q => by
    refine ⟨fun h => by simpa [isIn] using h, fun h1 => ⟨?_, .inl rfl⟩⟩
    have h2 : ∃ x ∈ V.C.prog, x.2 = .prep q := by
      simpa [isIn] using h1
    revert h h2
    generalize V.C.prog = P
    clear h1
    induction P with
    | nil => simp
    | cons x P ih =>
      intro ho hx
      by_cases hq : q ∈ x.2.supp
      · rw [BS5Inj.FirstPrep, ite_eq_left hq]
        obtain ⟨y, hy, h3⟩ := hx
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h3
        · exact absurd h3 ((List.pairwise_cons.mp ho).1 y hy q hq
            (by simp [h3, CSSTower.Op.supp])).1
      · rw [BS5Inj.firstPrep_cons_of_notMem hq]
        obtain ⟨y, hy, h3⟩ := hx
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (by simp [h3, CSSTower.Op.supp]) hq
        · exact ih (List.pairwise_cons.mp ho).2 ⟨y, hy, h3⟩
  obtain ⟨s', h3⟩ := seg_route (col_injective V) (nodup_qbs V) (mem_qbs V) (gap_le V) V.rk
    V.C.prog 1 (isIn V) (fun _ => none) h hfit
  exact ⟨_, s', h1.append h3 zero_le_one (Nat.le_add_right _ _)⟩

/-- The operation of the program that a location of the routed circuit carries out. -/
noncomputable def mainL (i : Fin (ents V).length) : Option V.C.L := ((ents V).get i).2.2.1

/-- **The record of the program** in a record of the routed circuit. -/
noncomputable def readL (r : Fin (ents V).length → Bool) (l : V.C.L) : Bool :=
  decide (∃ i, mainL V i = some l ∧ r i = true)

/-- **The free locations of the routed circuit**: its measurements and the arrivals. -/
noncomputable def freeR (i : Fin (ents V).length) : Bool :=
  ((ents V).get i).2.1.isMeas || arrives ((ents V).get i).1.1 ((ents V).get i).2.1

/-- **The routed circuit**: one location per entry; an operation has the basis of the program. -/
noncomputable abbrev routeC : CSSTower.Circuit Out where
  Q := V.C.Q
  L := Fin (ents V).length
  prog := (List.finRange _).map fun i => (i, ((ents V).get i).2.1)
  nodup := by
    rw [List.map_map]
    exact (List.map_id _).symm ▸ List.nodup_finRange _
  complete i := by
    rw [List.map_map]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  basis i := if freeR V i then false else (mainL V i).elim false (V.bas fun _ => false)
  readout r := V.C.readout (readL V r)

/-- **The schedule of the routed circuit.** -/
noncomputable def routeS (i : (routeC V).L) : Sch := ((ents V).get i).1

/-- **The routed circuit with its schedule.** -/
noncomputable abbrev routeX : (C : CSSTower.Circuit Out) × (C.L → Sch) := ⟨routeC V, routeS V⟩

/-- **The bases of the routed circuit** on a record. -/
noncomputable def routeB (κ : (routeX V).1.L → Bool) (i : (routeX V).1.L) : Bool :=
  (mainL V i).elim false (V.bas (readL V κ))

/-- **The time order** of the locations of the routed circuit. -/
noncomputable def routeK (i : (routeX V).1.L) : ℕ := ((ents V).get i).2.2.2

variable {V}

theorem mem_routeC {i : (routeC V).L} {op : CSSTower.Op V.C.Q}
    (h : (i, op) ∈ (routeC V).prog) : op = ((ents V).get i).2.1 := by
  obtain ⟨j, -, h⟩ := List.mem_map.mp h
  cases h
  rfl

theorem map_get_prog :
    ((routeC V).prog.map fun x => ((ents V).get x.1, x.2)) = prg (ents V) := by
  exact (List.map_map ..).trans (map_get_finRange (ents V) fun x => (x, x.2.1))

theorem walk_map {Q L L' : Type} [DecidableEq Q] (f : L → L') (σ : L' → Sch) :
    ∀ (P : List (L × CSSTower.Op Q)) (s : Q → QSt),
      Walk σ s (P.map fun x => (f x.1, x.2)) → Walk (σ ∘ f) s P
  | [], _, _ => trivial
  | _ :: P, _, h => ⟨h.1, walk_map f σ P _ h.2⟩

/-- **An entry of the routed circuit is an arrival or belongs to an operation of the circuit.** -/
theorem ent_get (i : Fin (ents V).length) :
    (∃ q, (ents V).get i = ((some 2, 0, home (col V) q), .prep q, none, 0) ∧ isIn V q = true) ∨
      ∃ y ∈ V.C.prog, EntOf (V.rk y.1 + 1) y.1 y.2 ((ents V).get i) := by
  rcases List.mem_append.mp (List.get_mem (ents V) i) with h | h
  · obtain ⟨q, hq, h⟩ := List.mem_map.mp h
    exact .inl ⟨q, h.symm, (List.mem_filter.mp hq).2⟩
  · exact .inr ((ent_route V.rk V.C.prog 1 (isIn V)).1 _ h)

theorem ent_main {i : Fin (ents V).length} {l : V.C.L} (h : mainL V i = some l) :
    (l, ((ents V).get i).2.1) ∈ V.C.prog ∧ routeK V i = V.rk l + 1 ∧
      arrives ((ents V).get i).1.1 ((ents V).get i).2.1 = false := by
  rcases ent_get i with ⟨q, h1, -⟩ | ⟨⟨l', op⟩, hy, h1, h2⟩
  · rw [mainL, h1] at h
    exact absurd h (by simp)
  · rcases h2 with ⟨h2, -⟩ | ⟨h2, h3, h4⟩
    · exact absurd (h.symm.trans h2) (by simp)
    · obtain rfl : l = l' := Option.some_injective _ (h.symm.trans h2)
      exact ⟨h3 ▸ hy, h1, h3 ▸ h4⟩

/-- **The routed circuit is placed on the grid and on two lines.** -/
theorem placed_routeC (h : Plain V) (tw : Bool) : PlacedA tw (routeX V).1 (routeX V).2 := by
  obtain ⟨b, s', ⟨h1, -⟩, -, h2, h3⟩ := seg_ents V h.1
  refine ⟨fun i a c hac hi => ?_, ?_, fun i j hij => ?_, fun _ i p hp =>
    h3 _ (List.get_mem (ents V) i) p hp⟩
  · have h4 := mem_routeC hi
    change (if freeR V i then false else (mainL V i).elim false (V.bas fun _ => false)) = false
    split_ifs
    · rfl
    · cases hm : mainL V i with
      | none => rfl
      | some l => exact h.2.2 _ l a c hac (by have := (ent_main hm).1; rwa [← h4] at this)
  · refine walk_map (fun i => (ents V).get i) (fun x : REnt V.C.Q V.C.L => x.1) _ _ ?_
    have h5 := map_get_prog (V := V)
    exact h5.symm ▸ h1
  · rcases lt_or_gt_of_ne (α := Fin (ents V).length) hij with hlt | hlt
    · exact List.pairwise_iff_get.mp h2 i j hlt
    · exact (List.pairwise_iff_get.mp h2 j i hlt).symm

/-- **The free locations of the routed circuit** are its measurements and its arrivals. -/
theorem free_routeC : Free (routeX V).1.prog (routeX V).1.basis (tags (routeX V).2) (freeR V) := by
  intro i op hi
  have h1 := mem_routeC hi
  have h2 : freeR V i = (op.isMeas || arrives ((ents V).get i).1.1 op) := by rw [h1]; rfl
  refine ⟨fun hfr => ⟨ite_eq_left hfr, ?_⟩, fun ha => ?_⟩
  · rw [h2, Bool.or_eq_true] at hfr
    refine hfr.imp (fun h => ?_) id
    cases op with
    | meas q => exact ⟨q, rfl⟩
    | _ => simp [CSSTower.Op.isMeas] at h
  · rw [h2, Bool.or_eq_true]
    exact .inr ha

/-- Only bases of free locations are chosen on outcomes. -/
theorem routeB_eq (h : Plain V) (κ : (routeX V).1.L → Bool) (i : (routeX V).1.L)
    (hi : freeR V i = false) : routeB V κ i = (routeX V).1.basis i := by
  change _ = if freeR V i then false else (mainL V i).elim false (V.bas fun _ => false)
  rw [hi]
  simp only [Bool.false_eq_true, ↓reduceIte, routeB]
  cases hm : mainL V i with
  | none => rfl
  | some l =>
    refine h.2.1 _ _ l _ (ent_main hm).1 fun q hq => ?_
    have hi' : (((ents V).get i).2.1.isMeas ||
        arrives ((ents V).get i).1.1 ((ents V).get i).2.1) = false := hi
    rw [hq] at hi'
    simp [CSSTower.Op.isMeas] at hi'

/-- **The bases of the routed circuit are chosen on earlier outcomes.** -/
theorem causalB_route (V : BS5Tower.UCirc Out) :
    CSSInput.CausalB (arrC (routeX V).1 (routeX V).2) (routeB V) (routeK V) where
  sorted := by
    refine List.pairwise_map.mpr (List.pairwise_map.mpr
      ((List.pairwise_lt_finRange (ents V).length).imp fun {i j} hij => ?_))
    have h1 : (ents V).Pairwise fun x y => x.2.2.2 ≤ y.2.2.2 := by
      refine List.pairwise_append.mpr ⟨?_, sorted_route _ _ _ V.causal.sorted, fun x hx y _ => ?_⟩
      · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
        exact Nat.zero_le _
    exact List.pairwise_iff_get.mp h1 i j hij
  bas κ κ' i h := by
    unfold routeB
    cases hm : mainL V i with
    | none => rfl
    | some l =>
      refine V.causal.bas _ _ l fun j hj => ?_
      unfold readL
      refine decide_eq_decide.mpr (exists_congr fun i' => and_congr_right fun hi' => ?_)
      rw [h i' (by rw [(ent_main hi').2.1, (ent_main hm).2.1]; omega)]

/-- **The number of locations of the routed circuit** is polynomial in the size of the circuit. -/
theorem card_routeC_le (V : BS5Tower.UCirc Out) : Fintype.card (routeX V).1.L ≤
    (Fintype.card V.C.L + 1) * ((2 * Fintype.card V.C.Q + 1) * Fintype.card V.C.Q) := by
  have h0 : Fintype.card (routeX V).1.L = (ents V).length := Fintype.card_fin _
  have h1 := length_route_le (mem_qbs V) (gap_le V) V.rk V.C.prog 1 (isIn V)
  have h2 : ((qbs V).filter (isIn V)).length ≤ Fintype.card V.C.Q :=
    (List.length_filter_le _ _).trans_eq (length_qbs V)
  rw [length_qbs, CSSTower.Circuit.length_prog] at h1
  rw [h0, ents, List.length_append, births, List.length_map]
  calc _ ≤ Fintype.card V.C.Q + Fintype.card V.C.L * (clock V * Fintype.card V.C.Q) :=
        Nat.add_le_add h2 h1
    _ ≤ clock V * Fintype.card V.C.Q + Fintype.card V.C.L * (clock V * Fintype.card V.C.Q) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
    _ = _ := by unfold clock; ring

end Circ

end Grid

end AGP
