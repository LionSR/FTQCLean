/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Architecture.LocalArchitecture
import FTQCLean.FT.NearestNeighbor.SafeSwap.View

/-!
# Fault-tolerant gadgets with nearest-neighbour gates, by safe SWAPs

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2: with safe SWAP gates, any set of fault-tolerant gadgets is converted into
fault-tolerant gadgets whose gates act on nearest neighbours, the size of a gadget growing by a
factor polynomial in the number of its qubits.

A gadget on `m` qubits is a list of one- and two-qubit locations (`NearestNeighbor.Gate2`; a
location on one qubit has `a = b`, and the matrices are arbitrary, so that they include the Kraus
operators of preparations and measurements with a given record). The qubits sit on the bottom line
of two lines of `m` columns, with one ancilla above each. To run a gate on two columns, the second
qubit is exchanged with its neighbours, one after another, until it is next to the first one, and
the exchanges are undone after the gate (`routed`). An exchange of two neighbouring columns is

* on two lines offset by half a site (triangles, Figure 15.1a) the safe SWAP of Figure 11.2 through
  one ancilla (`triangle`),
* on the square lattice the four SWAPs of Figure 15.1b through two ancillas
  (`LocalFrame.SquareSafeSwap.swapsOf`).

The result is seen from the data as the original gadget with some wait locations inserted
(`routed_spec`), one for each SWAP that moves a data qubit. So, by `Views.eval_mem`, if the
gadget with wait locations is fault tolerant (`IsFTWithWaits`), the nearest-neighbour gadget is,
under arbitrary faults, with ancillas in an arbitrary state, and also with a persistent environment
shared by all the wires.

## Main definitions

* `Step`, `Seen`, `gadget`, `seenGadget`: locations that move qubits or act on them, locations seen
  from the data, and the gadget circuits (`PersistentEnv.SeqGadget`) they form.
* `IsSafe`, `SafeFrom`: every SWAP touches at most one data qubit.
* `dropWaits`: a circuit without its wait locations.
* `IsSwapRule`: a rule for the exchange of neighbouring columns, by safe SWAPs between neighbours,
  for lines of any length.
* `triangle`, `routed`: an exchange, and the nearest-neighbour gadget.
* `IsFTWithWaits`, `Tolerates`: a gadget that is fault tolerant with wait locations, and a gadget
  circuit that is fault tolerant for arbitrary faults, also with a persistent environment.

## Main statements

* `tolerates_of_safeFrom`: **circuits of safe SWAPs and gates are fault tolerant**.
* `tolerates_routed`: **safe SWAPs convert fault-tolerant gadgets into fault-tolerant gadgets with
  nearest-neighbour gates**.
* `isSwapRule_triangle`, `isSwapRule_square`: the exchanges through the triangles of two offset
  lines, and through the squares of two rows of the square lattice.
* `IsSwapRule.gadget`: **the nearest-neighbour gadget** for a rule of exchange: its locations act on
  neighbours, their number, and its fault tolerance.
-/

open Finset Matrix NearestNeighbor PersistentEnv SwapCircuit
open scoped Kronecker

namespace SafeSwap

variable {Q D A : Type*} [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D] [Fintype A]
  [DecidableEq A]

/-! ### Locations that move qubits -/

/-- **A location of a circuit with moving qubits**: a SWAP gate that exchanges the contents of two
wires, or a gate on two wires. The SWAP of a wire with itself is the identity: a wait location. -/
abbrev Step (Q : Type*) : Type _ := (Q × Q) ⊕ Gate2 Q

/-- **A location seen from the data**: a wait location of one qubit (or of none, when only ancillas
move), or a gate on data qubits. -/
abbrev Seen (D : Type*) : Type _ := Option D ⊕ Gate2 D

/-- The wires of a location. -/
def stepSupp : Step Q → Finset Q
  | Sum.inl g => {g.1, g.2}
  | Sum.inr g => {g.a, g.b}

/-- The ideal action of a location. -/
def stepGate : Step Q → Matrix (Q → F2) (Q → F2) ℂ
  | Sum.inl g => Clifford.swap g.1 g.2
  | Sum.inr g => g.toMatrix

/-- The qubits of a location seen from the data. -/
def seenSupp : Seen D → Finset D
  | Sum.inl o => o.toFinset
  | Sum.inr g => {g.a, g.b}

/-- The ideal action of a location seen from the data. -/
def seenGate : Seen D → Matrix (D → F2) (D → F2) ℂ
  | Sum.inl _ => 1
  | Sum.inr g => g.toMatrix

/-- The contents of the wires after a location. -/
def after (e : Q ≃ D ⊕ A) : Step Q → (Q ≃ D ⊕ A)
  | Sum.inl g => (Equiv.swap g.1 g.2).trans e
  | Sum.inr _ => e

/-- **What the data see of a location**: a SWAP is a wait location of the data qubit it moves, a
gate acts on the data qubits on its wires. -/
def seen (e : Q ≃ D ⊕ A) : Step Q → Seen D
  | Sum.inl g => Sum.inl ((e g.1).getLeft?.or (e g.2).getLeft?)
  | Sum.inr g =>
    match e g.a, e g.b with
    | Sum.inl a, Sum.inl b => Sum.inr ⟨a, b, g.G⟩
    | _, _ => Sum.inl none

/-- **A safe location** (Section 15.2.1): a SWAP touches at most one data qubit, one of its wires
holding an ancilla (or it is a wait location, on one wire), and the gates act on data qubits. -/
def IsSafe (e : Q ≃ D ⊕ A) : Step Q → Prop
  | Sum.inl g => g.1 = g.2 ∨ (e g.1).isRight ∨ (e g.2).isRight
  | Sum.inr g => (e g.a).isLeft ∧ (e g.b).isLeft

/-- A safe location acts on the contents as the location seen from the data. -/
theorem relabel_mul_stepGate {e : Q ≃ D ⊕ A} : ∀ {s : Step Q}, IsSafe e s →
    relabel (after e s) * stepGate s =
      (seenGate (seen e s) ⊗ₖ (1 : Matrix (A → F2) (A → F2) ℂ)) * relabel e
  | Sum.inl g, _ => by
    rw [show seenGate (seen e (Sum.inl g)) = 1 from rfl, one_kronecker_one, Matrix.one_mul]
    exact relabel_swap_mul e g.1 g.2
  | Sum.inr g, h => by
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp h.1
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp h.2
    rw [show seen e (Sum.inr g) = Sum.inr ⟨a, b, g.G⟩ by simp only [seen, ha, hb]]
    exact relabel_mul_twoSite e ha hb g.G

omit [Fintype Q] [Fintype D] [Fintype A] [DecidableEq A] in
/-- **A fault in a safe location damages only the qubits of the location seen from the data**: one
data qubit at most for a SWAP. -/
theorem mem_seenSupp {e : Q ≃ D ⊕ A} {d : D} : ∀ {s : Step Q}, IsSafe e s →
    (after e s).symm (Sum.inl d) ∈ stepSupp s → d ∈ seenSupp (seen e s)
  | Sum.inl g, h, hd => by
    have hd' : e.symm (Sum.inl d) = g.1 ∨ e.symm (Sum.inl d) = g.2 := by
      have h1 : Equiv.swap g.1 g.2 (e.symm (Sum.inl d)) ∈ ({g.1, g.2} : Finset Q) := hd
      rw [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact Or.inr (by rw [Equiv.swap_apply_eq_iff.mp h1, Equiv.swap_apply_left])
      · exact Or.inl (by rw [Equiv.swap_apply_eq_iff.mp h1, Equiv.swap_apply_right])
    change d ∈ ((e g.1).getLeft?.or (e g.2).getLeft?).toFinset
    rcases hd' with h1 | h1
    · rw [show e g.1 = Sum.inl d by rw [← h1, Equiv.apply_symm_apply]]
      simp
    · have h2 : e g.2 = Sum.inl d := by rw [← h1, Equiv.apply_symm_apply]
      rcases h with h | h | h
      · rw [h, h2]
        simp
      · obtain ⟨a, ha⟩ := Sum.isRight_iff.mp h
        rw [ha, h2]
        simp
      · rw [h2] at h
        simp at h
  | Sum.inr g, h, hd => by
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp h.1
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp h.2
    rw [show seen e (Sum.inr g) = Sum.inr ⟨a, b, g.G⟩ by simp only [seen, ha, hb]]
    have h1 : e.symm (Sum.inl d) ∈ ({g.a, g.b} : Finset Q) := hd
    change d ∈ ({a, b} : Finset D)
    rw [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq, Equiv.symm_apply_eq, ha, hb,
      Sum.inl.injEq, Sum.inl.injEq] at h1
    rwa [Finset.mem_insert, Finset.mem_singleton]

/-! ### Circuits -/

variable {X Y : Type*} {n : ℕ}

/-- **The gadget circuit of a sequence of locations on the wires.** -/
def gadget (s : Fin n → Step Q) (J : Matrix (Q → F2) X ℂ) (O : Matrix Y (Q → F2) ℂ) :
    SeqGadget Q n X Y :=
  ⟨fun i => stepSupp (s i), fun i => stepGate (s i), J, O⟩

/-- **The gadget circuit of a sequence of locations seen from the data.** -/
def seenGadget (s : Fin n → Seen D) (J : Matrix (D → F2) X ℂ) (O : Matrix Y (D → F2) ℂ) :
    SeqGadget D n X Y :=
  ⟨fun i => seenSupp (s i), fun i => seenGate (s i), J, O⟩

/-- The contents of the wires after a list of locations. -/
def final (e : Q ≃ D ⊕ A) (l : List (Step Q)) : Q ≃ D ⊕ A := l.foldl after e

/-- **A safe circuit**: every location is safe for the contents it meets. -/
def SafeFrom : (Q ≃ D ⊕ A) → List (Step Q) → Prop
  | _, [] => True
  | e, s :: l => IsSafe e s ∧ SafeFrom (after e s) l

/-- The locations of a circuit seen from the data. -/
def seenList : (Q ≃ D ⊕ A) → List (Step Q) → List (Seen D)
  | _, [] => []
  | e, s :: l => seen e s :: seenList (after e s) l

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem final_append (e : Q ≃ D ⊕ A) (l l' : List (Step Q)) :
    final e (l ++ l') = final (final e l) l' :=
  List.foldl_append

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem safeFrom_append : ∀ {e : Q ≃ D ⊕ A} {l l' : List (Step Q)}, SafeFrom e l →
    SafeFrom (final e l) l' → SafeFrom e (l ++ l')
  | _, [], _, _, h' => h'
  | _, _ :: _, _, h, h' => ⟨h.1, safeFrom_append h.2 h'⟩

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem seenList_append : ∀ (e : Q ≃ D ⊕ A) (l l' : List (Step Q)),
    seenList e (l ++ l') = seenList e l ++ seenList (final e l) l'
  | _, [], _ => rfl
  | e, s :: l, l' => congrArg (seen e s :: ·) (seenList_append (after e s) l l')

/-- The location number `i` of a circuit seen from the data. -/
def seenAt (e : Q ≃ D ⊕ A) (l : List (Step Q)) (i : Fin l.length) : Seen D :=
  seen (final e (l.take i.val)) (l.get i)

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem ofFn_seenAt : ∀ (e : Q ≃ D ⊕ A) (l : List (Step Q)),
    List.ofFn (seenAt e l) = seenList e l
  | _, [] => rfl
  | e, s :: l => by
    rw [seenList, ← ofFn_seenAt (after e s) l]
    exact List.ofFn_succ

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem SafeFrom.isSafe : ∀ {e : Q ≃ D ⊕ A} {l : List (Step Q)}, SafeFrom e l →
    ∀ i : Fin l.length, IsSafe (final e (l.take i.val)) (l.get i)
  | _, [], _, i => i.elim0
  | _, _ :: _, h, ⟨0, _⟩ => h.1
  | _, _ :: _, h, ⟨i + 1, hi⟩ => h.2.isSafe ⟨i, Nat.lt_of_succ_lt_succ hi⟩

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem final_take_succ (e : Q ≃ D ⊕ A) (l : List (Step Q)) (i : Fin l.length) :
    final e (l.take (i.val + 1)) = after (final e (l.take i.val)) (l.get i) := by
  rw [List.take_succ_eq_append_getElem i.isLt, final_append]
  rfl

/-- **A safe circuit is a circuit on the data with its ancillas as an environment.** -/
theorem views_of_safeFrom {e : Q ≃ D ⊕ A} {l : List (Step Q)} (h : SafeFrom e l)
    (J : Matrix (D → F2) X ℂ) (O : Matrix Y (D → F2) ℂ) (φ χ : (A → F2) → ℂ) :
    Views (gadget l.get (withAnc e J φ) (readAnc (final e l) O χ)) (seenGadget (seenAt e l) J O)
      (fun k => final e (l.take k.val)) φ χ := by
  refine ⟨fun i => ?_, fun i d hd => ?_, rfl, ?_⟩
  · have h1 := relabel_mul_stepGate (h.isSafe i)
    rw [← final_take_succ] at h1
    exact h1
  · refine mem_seenSupp (h.isSafe i) ?_
    rw [← final_take_succ]
    exact hd
  · change readAnc (final e l) O χ = readAnc (final e (l.take l.length)) O χ
    rw [List.take_length]

/-- **A gadget that is fault tolerant with wait locations**: the property `Sp s` (a subspace of
operators, as the properties of Definitions 10.13–10.18 for `s` faults) holds for every Pauli
branch with `s` faults of the circuit `c` with any wait locations inserted. In the circuit model of
Definition 10.1 every idle qubit is at a wait location, which may be faulty, so this is the fault
tolerance of a gadget whatever the time its gates take. -/
def IsFTWithWaits (c : List (Gate2 D)) (J : Matrix (D → F2) X ℂ) (O : Matrix Y (D → F2) ℂ)
    (Sp : ℕ → Submodule ℂ (Matrix Y X ℂ)) : Prop :=
  ∀ (n : ℕ) (s : Fin n → Seen D), (List.ofFn s).filterMap Sum.getRight? = c →
    ∀ (Φ : Finset (Fin n)) (P : Fin n → Pauli D), (seenGadget s J O).toLocGadget.IsPauliFault Φ P →
      (seenGadget s J O).toLocGadget.pauliBranch P ∈ Sp #Φ

/-- **A gadget circuit has the property `Sp s` with `s` faults, for arbitrary faults**: for every
fault path `Φ`, with arbitrary operators on the wires of its locations (the Kraus operators of
arbitrary CP maps, `LocGadget.IsKrausFault`), and also when these locations interact arbitrarily
with an environment `E` that is shared by all of them, persists through the circuit and may be
entangled with the input (Theorem 10.3). -/
def Tolerates (C : SeqGadget Q n X Y) (Sp : ℕ → Submodule ℂ (Matrix Y X ℂ)) : Prop :=
  ∀ Φ : Finset (Fin n), (∀ N, C.toLocGadget.IsFaultFamily Φ N → C.eval N ∈ Sp #Φ) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E]
      (U : Fin n → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ),
      (∀ i, U i ∈ C.interactions Φ i) → ∀ a b, envBlock (C.envEval U) a b ∈ Sp #Φ

omit [Fintype A] [DecidableEq A] in
/-- **Circuits of safe SWAPs and gates are fault tolerant** (Section 15.2.1): if the gates of the
safe circuit `l`, seen from the data, form a gadget that is fault tolerant with wait locations, then
`l` is fault tolerant, with the same number of faults, for arbitrary faults on its wires and every
state of the ancillas. -/
theorem tolerates_of_safeFrom [Finite A] {e : Q ≃ D ⊕ A} {l : List (Step Q)} (h : SafeFrom e l)
    {J : Matrix (D → F2) X ℂ} {O : Matrix Y (D → F2) ℂ} {Sp : ℕ → Submodule ℂ (Matrix Y X ℂ)}
    (hc : IsFTWithWaits ((seenList e l).filterMap Sum.getRight?) J O Sp)
    (φ χ : (A → F2) → ℂ) :
    Tolerates (gadget l.get (withAnc e J φ) (readAnc (final e l) O χ)) Sp := by
  classical
  have := Fintype.ofFinite A
  intro Φ
  have hP := fun P hP => hc _ (seenAt e l) (by rw [ofFn_seenAt]) Φ P hP
  exact ⟨fun N hN => (views_of_safeFrom h J O φ χ).eval_mem hP hN,
    fun E _ _ U hU => (views_of_safeFrom h J O φ χ).envBlock_mem hP hU⟩

/-! ### Wait locations -/

/-- **A circuit without its wait locations**, the SWAPs of a wire with itself. -/
def dropWaits (l : List (Step Q)) : List (Step Q) :=
  l.filter fun s => s.elim (fun g => decide (g.1 ≠ g.2)) fun _ => true

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
/-- **Wait locations change neither the contents nor the safety of a circuit, and the data see them
as wait locations**: any number of them may be inserted anywhere, in particular one on every idle
wire at every time step (Definition 10.1). -/
theorem dropWaits_spec : ∀ (e : Q ≃ D ⊕ A) (l : List (Step Q)), SafeFrom e (dropWaits l) →
    SafeFrom e l ∧ final e l = final e (dropWaits l) ∧
      (seenList e l).filterMap Sum.getRight? = (seenList e (dropWaits l)).filterMap Sum.getRight?
  | _, [], _ => ⟨trivial, rfl, rfl⟩
  | e, Sum.inr g :: l, h => by
    rw [show dropWaits (Sum.inr g :: l) = Sum.inr g :: dropWaits l from
      List.filter_cons_of_pos rfl] at h ⊢
    obtain ⟨h1, h2, h3⟩ := dropWaits_spec e l h.2
    refine ⟨⟨h.1, h1⟩, h2, ?_⟩
    rw [seenList, seenList, show after e (Sum.inr g) = e from rfl, List.filterMap_cons,
      List.filterMap_cons, h3]
  | e, Sum.inl g :: l, h => by
    by_cases hg : g.1 = g.2
    · rw [show dropWaits (Sum.inl g :: l) = dropWaits l from
        List.filter_cons_of_neg (by simp [hg])] at h ⊢
      obtain ⟨h1, h2, h3⟩ := dropWaits_spec e l h
      have he : after e (Sum.inl g) = e := by
        change (Equiv.swap g.1 g.2).trans e = e
        rw [hg, Equiv.swap_self, Equiv.refl_trans]
      refine ⟨⟨Or.inl hg, by rwa [he]⟩, ?_, ?_⟩
      · change final (after e (Sum.inl g)) l = _
        rw [he, h2]
      · change (seenList (after e (Sum.inl g)) l).filterMap Sum.getRight? = _
        rw [he, h3]
    · rw [show dropWaits (Sum.inl g :: l) = Sum.inl g :: dropWaits l from
        List.filter_cons_of_pos (by simp [hg])] at h ⊢
      obtain ⟨h1, h2, h3⟩ := dropWaits_spec (after e (Sum.inl g)) l h.2
      exact ⟨⟨h.1, h1⟩, h2, h3⟩

/-! ### Exchanges of neighbouring columns -/

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
/-- A circuit of SWAPs moves the contents by its permutation `SwapCircuit.netPerm`. -/
theorem final_map_inl : ∀ (e : Q ≃ D ⊕ A) (r : List (Q × Q)),
    final e (r.map Sum.inl) = (netPerm r).symm.trans e
  | _, [] => rfl
  | e, g :: r => by
    rw [List.map_cons]
    change final ((Equiv.swap g.1 g.2).trans e) (r.map Sum.inl) = _
    rw [final_map_inl _ r]
    ext x
    change _ = e ((Equiv.swap g.1 g.2).symm ((netPerm r).symm x))
    rw [Equiv.symm_swap]
    rfl

omit [Fintype Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
/-- The data see only wait locations in a circuit of SWAPs. -/
theorem filterMap_seenList_map_inl : ∀ (e : Q ≃ D ⊕ A) (r : List (Q × Q)),
    (seenList e (r.map Sum.inl)).filterMap Sum.getRight? = []
  | _, [] => rfl
  | e, g :: r => filterMap_seenList_map_inl ((Equiv.swap g.1 g.2).trans e) r

/-- **Two lines**: the data qubits `σ x` at the columns `x` of the bottom line `(x, false)`, the
ancillas `τ x` at the columns of the top line `(x, true)`. -/
def lines (σ τ : Equiv.Perm D) : D × Bool ≃ D ⊕ D where
  toFun x := if x.2 then Sum.inr (τ x.1) else Sum.inl (σ x.1)
  invFun := Sum.elim (fun d => (σ.symm d, false)) fun a => (τ.symm a, true)
  left_inv := by rintro ⟨x, _ | _⟩ <;> simp
  right_inv := by rintro (d | a) <;> simp

omit [Fintype D] [DecidableEq D] in
@[simp]
theorem lines_false (σ τ : Equiv.Perm D) (x : D) : lines σ τ (x, false) = Sum.inl (σ x) := rfl

omit [Fintype D] [DecidableEq D] in
@[simp]
theorem lines_true (σ τ : Equiv.Perm D) (x : D) : lines σ τ (x, true) = Sum.inr (τ x) := rfl

omit [Fintype D] in
/-- Exchanging two columns of the bottom line. -/
theorem swap_trans_lines (σ τ : Equiv.Perm D) (x y : D) :
    (Equiv.swap (x, false) (y, false)).trans (lines σ τ) =
      lines ((Equiv.swap x y).trans σ) τ := by
  ext ⟨z, b⟩
  rcases b with _ | _
  · rw [Equiv.trans_apply, lines_false, Equiv.trans_apply, ← lines_false σ τ]
    congr 1
    simp only [Equiv.swap_apply_def, Prod.mk.injEq, and_true]
    split_ifs <;> rfl
  · rw [Equiv.trans_apply, lines_true, ← lines_true σ τ]
    congr 1
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

omit [Fintype D] in
/-- Exchanging two columns of the top line. -/
theorem swap_true_trans_lines (σ τ : Equiv.Perm D) (x y : D) :
    (Equiv.swap (x, true) (y, true)).trans (lines σ τ) =
      lines σ ((Equiv.swap x y).trans τ) := by
  ext ⟨z, b⟩
  rcases b with _ | _
  · rw [Equiv.trans_apply, lines_false, ← lines_false σ τ]
    congr 1
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · rw [Equiv.trans_apply, lines_true, Equiv.trans_apply, ← lines_true σ τ]
    congr 1
    simp only [Equiv.swap_apply_def, Prod.mk.injEq, and_true]
    split_ifs <;> rfl

/-- **The safe SWAP through a triangle** (Figures 11.2 and 15.1a): the three SWAPs that exchange the
data qubits at the columns `x` and `y` through the ancilla at the column `z`. -/
def triangle (x y z : D) : List ((D × Bool) × (D × Bool)) :=
  [((x, false), (z, true)), ((x, false), (y, false)), ((y, false), (z, true))]

/-- **An exchange of neighbouring columns**, `r x y` for two columns at distance one: the SWAPs act
on neighbours for `adj`, they are safe, they exchange the data qubits at `x` and `y`, and doing them
twice restores the ancillas. -/
def IsExchange {m : ℕ} (adj : Fin m × Bool → Fin m × Bool → Prop)
    (r : Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool))) : Prop :=
  ∀ x y : Fin m, Geometry.LineAdj x.val y.val → (∀ g ∈ r x y, adj g.1 g.2) ∧
    ∃ T : Equiv.Perm (Fin m), T.trans T = Equiv.refl _ ∧ ∀ σ τ,
      SafeFrom (lines σ τ) ((r x y).map Sum.inl) ∧
      final (lines σ τ) ((r x y).map Sum.inl) = lines ((Equiv.swap x y).trans σ) (T.trans τ)

/-- **The site of a wire**: its column and its line. -/
def wireSite {m : ℕ} (u : Fin m × Bool) : ℕ × Bool := (u.1.val, u.2)

theorem wireSite_injective {m : ℕ} : Function.Injective (wireSite (m := m)) := fun u v h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext h1) h2

/-- The number of a site in the enumeration of two lines column by column. -/
def sitePos (u : ℕ × Bool) : ℕ := 2 * u.1 + u.2.toNat

/-- Neighbours on two lines offset by half a site (`Geometry.StripAdj`, Figure 15.1a). -/
def StripNbr (u v : ℕ × Bool) : Prop := Geometry.StripAdj (sitePos u) (sitePos v)

/-- Neighbours on two rows of the square lattice (`Geometry.GridAdj`, Figure 15.1b). -/
def RowsNbr (u v : ℕ × Bool) : Prop := Geometry.GridAdj (u.1, u.2.toNat) (v.1, v.2.toNat)

/-- A rule that gives SWAPs for two columns of lines of any length. -/
abbrev SwapRule : Type :=
  ∀ m : ℕ, Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool))

/-- **A rule for the exchange of neighbouring columns** by at most `K` safe SWAPs between
neighbours for `Adj` in the two columns (`IsExchange`), for a relation `Adj` between sites
at most two apart in the enumeration column by column, in which neighbouring sites of the bottom
line are neighbours. -/
def IsSwapRule (Adj : ℕ × Bool → ℕ × Bool → Prop) (r : SwapRule) (K : ℕ) : Prop :=
  (∀ m, IsExchange (m := m) (fun u v => Adj (wireSite u) (wireSite v)) (r m)) ∧
    (∀ m (x y : Fin m), Geometry.LineAdj x.val y.val → (r m x y).length ≤ K ∧
      ∀ g ∈ r m x y, g.1 ≠ g.2 ∧ (g.1.1 = x ∨ g.1.1 = y) ∧ (g.2.1 = x ∨ g.2.1 = y)) ∧
    (∀ x y, Geometry.LineAdj x y → Adj (x, false) (y, false)) ∧ (∀ u v, Adj u v → Adj v u) ∧
      ∀ u v, Adj u v → sitePos u ≤ sitePos v + 2

/-- **The triangles of two offset lines give a safe exchange** (Figure 15.1a), the ancilla the one
between the two columns. -/
theorem isExchange_triangle {m : ℕ} :
    IsExchange (m := m) (fun u v => StripNbr (wireSite u) (wireSite v))
      fun x y => triangle x y (min x y) := by
  intro x y hxy
  have hne : x ≠ y := by
    rintro rfl
    unfold Geometry.LineAdj at hxy
    omega
  refine ⟨?_, 1, rfl, fun σ τ => ⟨?_, ?_⟩⟩
  · intro g hg
    unfold StripNbr sitePos wireSite Geometry.StripAdj Geometry.LineAdj at *
    have hz : (min x y).val = min x.val y.val := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (by exact h)]
      · rw [min_eq_right h, min_eq_right (by exact h)]
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [hz, Bool.toNat_false, Bool.toNat_true] <;> omega
  · refine ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl ?_), Or.inr (Or.inl ?_), trivial⟩
    · simp [after]
    · simp [after]
  · rw [final_map_inl, ← swap_trans_lines]
    have h := safeSwap_perm (i := (x, false)) (j := (y, false)) (A := (min x y, true))
      (by simpa using hne) (by simp) (by simp)
    have h' : netPerm (triangle x y (min x y)) = Equiv.swap (x, false) (y, false) := h
    rw [h', Equiv.symm_swap]
    rfl

/-- **The four SWAPs of Figure 15.1b give a safe exchange on the square lattice.** -/
theorem isExchange_square {m : ℕ} :
    IsExchange (m := m) (fun u v => RowsNbr (wireSite u) (wireSite v)) fun x y =>
      LocalFrame.SquareSafeSwap.swapsOf (x, false) (y, false) (x, true) (y, true) := by
  intro x y hxy
  have hne : x ≠ y := by
    rintro rfl
    unfold Geometry.LineAdj at hxy
    omega
  refine ⟨?_, Equiv.swap x y, by ext; simp, fun σ τ => ⟨?_, ?_⟩⟩
  · intro g hg
    unfold RowsNbr wireSite Geometry.GridAdj
    unfold Geometry.LineAdj at hxy
    simp only [LocalFrame.SquareSafeSwap.swapsOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp <;> omega
  · refine ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl ?_), Or.inr (Or.inr ?_), Or.inr (Or.inr ?_),
      trivial⟩
    · simp [after]
    · simp [after, Equiv.swap_apply_def, hne.symm]
    · simp [after, Equiv.swap_apply_def, hne.symm]
  · rw [final_map_inl, LocalFrame.SquareSafeSwap.netPerm_swapsOf (by simpa using hne) (by simp)
      (by simp) (by simp) (by simp) (by simpa using hne), ← swap_trans_lines,
      ← swap_true_trans_lines]
    ext w
    rfl

/-- **The safe exchange through the triangles of two offset lines** (Figures 11.2 and 15.1a), three
SWAPs. -/
theorem isSwapRule_triangle :
    IsSwapRule StripNbr (fun _ x y => triangle x y (min x y)) 3 := by
  refine ⟨fun m => isExchange_triangle, fun m x y h => ⟨le_rfl, fun g hg => ?_⟩, fun x y h => ?_,
    fun u v h => ?_, fun u v h => ?_⟩
  · have hne : x ≠ y := by
      rintro rfl
      unfold Geometry.LineAdj at h
      omega
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨by simp, Or.inl rfl, min_choice x y⟩
    · exact ⟨by simpa using hne, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨by simp, Or.inr rfl, min_choice x y⟩
  all_goals
    unfold StripNbr Geometry.StripAdj Geometry.LineAdj at *
    simp only [sitePos] at *
    omega

/-- **The safe exchange through the squares of two rows of the square lattice** (Figure 15.1b),
four SWAPs. -/
theorem isSwapRule_square : IsSwapRule RowsNbr (fun _ x y =>
    LocalFrame.SquareSafeSwap.swapsOf (x, false) (y, false) (x, true) (y, true)) 4 := by
  refine ⟨fun m => isExchange_square, fun m x y h => ⟨le_rfl, fun g hg => ?_⟩, fun x y h => ?_,
    fun u v h => ?_, fun u v h => ?_⟩
  · have hne : x ≠ y := by
      rintro rfl
      unfold Geometry.LineAdj at h
      omega
    simp only [LocalFrame.SquareSafeSwap.swapsOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨by simp, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨by simpa using hne, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨by simpa using hne, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨by simp, Or.inr rfl, Or.inr rfl⟩
  · exact Or.inr ⟨rfl, h⟩
  · unfold RowsNbr Geometry.GridAdj at *
    omega
  · unfold RowsNbr Geometry.GridAdj sitePos at *
    have h1 := Bool.toNat_le u.2
    simp only at h
    omega

/-! ### The nearest-neighbour gadget -/

section Route

variable {m : ℕ} (r : Fin m → Fin m → List ((Fin m × Bool) × (Fin m × Bool)))

/-- The column next to `b` on the way to `a`. -/
def towards (a b : Fin m) : Fin m :=
  if h : b.val < a.val then ⟨b.val + 1, by omega⟩ else ⟨b.val - 1, by omega⟩

/-- The distance of two columns. -/
def colDist (a b : Fin m) : ℕ := (a.val - b.val) + (b.val - a.val)

/-- **A gate on the columns `a` and `b`**: `k` exchanges bring the second qubit towards the first
one, the gate is applied, and the exchanges are undone. -/
def route : ℕ → Fin m → Fin m → Matrix (F2 × F2) (F2 × F2) ℂ → List (Step (Fin m × Bool))
  | 0, a, b, G => [Sum.inr ⟨(a, false), (b, false), G⟩]
  | k + 1, a, b, G => (r b (towards a b)).map Sum.inl ++
      (route k a (towards a b) G ++ (r b (towards a b)).map Sum.inl)

/-- **The gadget `c` with nearest-neighbour gates**, its qubits on the bottom line of two lines. -/
def routed (c : List (Gate2 (Fin m))) : List (Step (Fin m × Bool)) :=
  c.flatMap fun g => route r (colDist g.a g.b - 1) g.a g.b g.G

/-- A location acts on one wire or on neighbours. -/
def StepAdj (adj : Fin m × Bool → Fin m × Bool → Prop) : Step (Fin m × Bool) → Prop
  | Sum.inl g => adj g.1 g.2
  | Sum.inr g => g.a = g.b ∨ adj g.a g.b

theorem towards_spec {a b : Fin m} (h : 2 ≤ colDist a b) :
    Geometry.LineAdj b.val (towards a b).val ∧ colDist a (towards a b) + 1 = colDist a b ∧
      a ≠ b ∧ a ≠ towards a b := by
  unfold colDist at *
  unfold towards Geometry.LineAdj
  split_ifs with hb
  · refine ⟨Or.inl rfl, ?_, fun h' => ?_, fun h' => ?_⟩
    · change a.val - (b.val + 1) + (b.val + 1 - a.val) + 1 = _
      omega
    · subst h'
      omega
    · have := congrArg Fin.val h'
      change a.val = b.val + 1 at this
      omega
  · refine ⟨Or.inr ?_, ?_, fun h' => ?_, fun h' => ?_⟩
    · change b.val - 1 + 1 = b.val
      omega
    · change a.val - (b.val - 1) + (b.val - 1 - a.val) + 1 = _
      omega
    · subst h'
      omega
    · have := congrArg Fin.val h'
      change a.val = b.val - 1 at this
      omega

variable {r} {adj : Fin m × Bool → Fin m × Bool → Prop}

/-- **The nearest-neighbour version of a gate is safe, returns every qubit to its place, and is seen
from the data as the gate with wait locations.** -/
theorem route_spec (hr : IsExchange adj r) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    ∀ (k : ℕ) (a b : Fin m) (σ τ : Equiv.Perm (Fin m)), k + 1 ≤ colDist a b ∨ k = 0 →
      SafeFrom (lines σ τ) (route r k a b G) ∧ final (lines σ τ) (route r k a b G) = lines σ τ ∧
        (seenList (lines σ τ) (route r k a b G)).filterMap Sum.getRight? = [⟨σ a, σ b, G⟩]
  | 0, _, _, _, _, _ => ⟨⟨⟨rfl, rfl⟩, trivial⟩, rfl, rfl⟩
  | k + 1, a, b, σ, τ, h => by
    obtain ⟨h1, h2, h3, h4⟩ := towards_spec (a := a) (b := b) (by omega)
    obtain ⟨-, T, hT, hrT⟩ := hr b (towards a b) h1
    obtain ⟨s1, f1⟩ := hrT σ τ
    obtain ⟨s2, f2, v2⟩ := route_spec hr G k a (towards a b)
      ((Equiv.swap b (towards a b)).trans σ) (T.trans τ) (by omega)
    obtain ⟨s3, f3⟩ := hrT ((Equiv.swap b (towards a b)).trans σ) (T.trans τ)
    have hσ : (Equiv.swap b (towards a b)).trans ((Equiv.swap b (towards a b)).trans σ) = σ := by
      ext
      simp
    have hτ : T.trans (T.trans τ) = τ := by rw [← Equiv.trans_assoc, hT, Equiv.refl_trans]
    rw [hσ, hτ] at f3
    refine ⟨safeFrom_append s1 ?_, ?_, ?_⟩
    · rw [f1]
      exact safeFrom_append s2 (by rw [f2]; exact s3)
    · rw [route, final_append, final_append, f1, f2, f3]
    · rw [route, seenList_append, seenList_append, f1, f2, List.filterMap_append,
        List.filterMap_append, filterMap_seenList_map_inl, filterMap_seenList_map_inl, v2,
        List.nil_append, List.append_nil, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right]

/-- **The nearest-neighbour version of a gate acts on neighbours.** -/
theorem stepAdj_route (hr : IsExchange adj r)
    (hadj : ∀ x y : Fin m, Geometry.LineAdj x.val y.val → adj (x, false) (y, false))
    (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    ∀ (k : ℕ) (a b : Fin m), colDist a b = k + 1 ∨ a = b ∧ k = 0 →
      ∀ s ∈ route r k a b G, StepAdj adj s
  | 0, a, b, h, s, hs => by
    rw [route, List.mem_singleton] at hs
    subst hs
    rcases h with h | h
    · refine Or.inr (hadj a b ?_)
      unfold colDist at h
      unfold Geometry.LineAdj
      omega
    · exact Or.inl (congrArg (·, false) h.1)
  | k + 1, a, b, h, s, hs => by
    obtain ⟨h1, h2, -, -⟩ := towards_spec (a := a) (b := b) (by omega)
    obtain ⟨hn, -⟩ := hr b (towards a b) h1
    rw [route, List.mem_append, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨g, hg, rfl⟩ | hs | ⟨g, hg, rfl⟩
    · exact hn g hg
    · exact stepAdj_route hr hadj G k a (towards a b) (Or.inl (by omega)) s hs
    · exact hn g hg

theorem length_route_le {L : ℕ}
    (hL : ∀ x y : Fin m, Geometry.LineAdj x.val y.val → (r x y).length ≤ L)
    (G : Matrix (F2 × F2) (F2 × F2) ℂ) : ∀ (k : ℕ) (a b : Fin m),
      colDist a b = k + 1 ∨ a = b ∧ k = 0 → (route r k a b G).length ≤ 2 * L * k + 1
  | 0, _, _, _ => le_rfl
  | k + 1, a, b, h => by
    obtain ⟨h1, h2, -, -⟩ := towards_spec (a := a) (b := b) (by omega)
    have h3 := hL b (towards a b) h1
    have h4 := length_route_le hL G k a (towards a b) (Or.inl (by omega))
    rw [route, List.length_append, List.length_append, List.length_map, Nat.mul_succ]
    omega

/-- **The nearest-neighbour gadget is safe, returns every qubit to its place, and is seen from the
data as the gadget with wait locations.** -/
theorem routed_spec (hr : IsExchange adj r) : ∀ c : List (Gate2 (Fin m)),
    SafeFrom (lines 1 1) (routed r c) ∧ final (lines 1 1) (routed r c) = lines 1 1 ∧
      (seenList (lines 1 1) (routed r c)).filterMap Sum.getRight? = c
  | [] => ⟨trivial, rfl, rfl⟩
  | g :: c => by
    obtain ⟨s1, f1, v1⟩ := route_spec hr g.G (colDist g.a g.b - 1) g.a g.b 1 1 (by omega)
    obtain ⟨s2, f2, v2⟩ := routed_spec hr c
    rw [routed, List.flatMap_cons, ← routed]
    refine ⟨safeFrom_append s1 (by rw [f1]; exact s2), by rw [final_append, f1, f2], ?_⟩
    rw [seenList_append, List.filterMap_append, f1, v1, v2]
    rfl

theorem colDist_cases (a b : Fin m) :
    colDist a b = colDist a b - 1 + 1 ∨ a = b ∧ colDist a b - 1 = 0 := by
  by_cases h : colDist a b = 0
  · refine Or.inr ⟨Fin.ext ?_, by omega⟩
    unfold colDist at h
    omega
  · exact Or.inl (by omega)

theorem stepAdj_routed (hr : IsExchange adj r)
    (hadj : ∀ x y : Fin m, Geometry.LineAdj x.val y.val → adj (x, false) (y, false))
    (c : List (Gate2 (Fin m))) : ∀ s ∈ routed r c, StepAdj adj s := by
  intro s hs
  obtain ⟨g, -, hs⟩ := List.mem_flatMap.mp hs
  exact stepAdj_route hr hadj g.G _ g.a g.b (colDist_cases g.a g.b) s hs

/-- **The size of the nearest-neighbour gadget**: at most `2 L m` locations per location of a gadget
on `m` qubits, for exchanges of at most `L ≥ 1` SWAPs. -/
theorem length_routed_le {L : ℕ}
    (hL : ∀ x y : Fin m, Geometry.LineAdj x.val y.val → (r x y).length ≤ L) (hL1 : 1 ≤ L) :
    ∀ c : List (Gate2 (Fin m)), (routed r c).length ≤ 2 * L * m * c.length
  | [] => by simp [routed]
  | g :: c => by
    rw [routed, List.flatMap_cons, List.length_append, ← routed, List.length_cons, Nat.mul_succ,
      Nat.add_comm]
    refine Nat.add_le_add (length_routed_le hL hL1 c)
      ((length_route_le hL g.G _ g.a g.b (colDist_cases g.a g.b)).trans ?_)
    have ha := g.a.isLt
    have hb := g.b.isLt
    have hk : colDist g.a g.b - 1 + 1 ≤ m := by
      unfold colDist
      omega
    calc 2 * L * (colDist g.a g.b - 1) + 1 ≤ 2 * L * (colDist g.a g.b - 1) + 2 * L := by omega
      _ = 2 * L * (colDist g.a g.b - 1 + 1) := by ring
      _ ≤ 2 * L * m := Nat.mul_le_mul_left _ hk

/-- **A circuit on two lines as a gadget circuit**: the data prepared by `J` on the bottom line and
read there by `O`, the ancillas of the top line starting in the state `φ` and ending in the
functional `χ`. -/
def onLines (l : List (Step (Fin m × Bool))) (J : Matrix (Fin m → F2) X ℂ)
    (O : Matrix Y (Fin m → F2) ℂ) (φ χ : (Fin m → F2) → ℂ) :
    SeqGadget (Fin m × Bool) l.length X Y :=
  gadget l.get (withAnc (lines 1 1) J φ) (readAnc (lines 1 1) O χ)

/-- **Safe SWAPs convert fault-tolerant gadgets into fault-tolerant gadgets with nearest-neighbour
gates** (Section 15.2.2), with any wait locations inserted, for arbitrary faults and every state of
the ancillas. -/
theorem tolerates_routed (hr : IsExchange adj r) {c : List (Gate2 (Fin m))}
    {J : Matrix (Fin m → F2) X ℂ} {O : Matrix Y (Fin m → F2) ℂ}
    {Sp : ℕ → Submodule ℂ (Matrix Y X ℂ)} (hc : IsFTWithWaits c J O Sp)
    {l : List (Step (Fin m × Bool))} (hl : dropWaits l = routed r c) (φ χ : (Fin m → F2) → ℂ) :
    Tolerates (onLines l J O φ χ) Sp := by
  obtain ⟨hs, hf, hv⟩ := routed_spec hr c
  obtain ⟨hs', hf', hv'⟩ := dropWaits_spec (lines 1 1) l (by rw [hl]; exact hs)
  rw [hl, hf] at hf'
  rw [hl, hv] at hv'
  have h := tolerates_of_safeFrom hs' (J := J) (O := O) (Sp := Sp) (by rw [hv']; exact hc) φ χ
  rw [hf'] at h
  exact h

/-- **Fault-tolerant gadgets on two lines of qubits with nearest-neighbour gates, by safe SWAPs**
(Section 15.2.2). Let `r` be a rule that exchanges neighbouring columns by at most `K` safe SWAPs
between neighbours for `Adj`: through the triangles of two lines offset by half a site
(`isSwapRule_triangle`, `K = 3`, Figures 11.2 and 15.1a), or through the squares of two rows of the
square lattice (`isSwapRule_square`, `K = 4`, Figure 15.1b). Let `c` be a gadget on `m` qubits, a
list of one- and two-qubit locations, that has the property `Sp s` with `s` faults, wait locations
included. On two lines of `m` columns, the qubits on the bottom line, the circuit `routed` runs it
with these SWAPs: every location acts on one wire or on neighbours, there are at most `2 K m`
locations for each location of `c`, and with any wait locations inserted (for instance one on every
idle wire at every time step) the circuit has the property `Sp s` with `s` faults, for arbitrary
faults, also with a persistent environment, and for every state of the ancillas. -/
theorem IsSwapRule.gadget {Adj : ℕ × Bool → ℕ × Bool → Prop} {r : SwapRule} {K : ℕ}
    (hr : IsSwapRule Adj r K) (hK : 1 ≤ K) {c : List (Gate2 (Fin m))}
    {J : Matrix (Fin m → F2) X ℂ} {O : Matrix Y (Fin m → F2) ℂ}
    {Sp : ℕ → Submodule ℂ (Matrix Y X ℂ)} (hc : IsFTWithWaits c J O Sp) :
    (∀ s ∈ routed (r m) c, StepAdj (fun u v => Adj (wireSite u) (wireSite v)) s) ∧
      (routed (r m) c).length ≤ 2 * K * m * c.length ∧
      ∀ l : List (Step (Fin m × Bool)), dropWaits l = routed (r m) c →
        ∀ φ χ, Tolerates (onLines l J O φ χ) Sp :=
  ⟨stepAdj_routed (hr.1 m) (fun _ _ h => hr.2.2.1 _ _ h) c,
    length_routed_le (fun x y h => (hr.2.1 m x y h).1) hK c,
    fun _ hl φ χ => tolerates_routed (hr.1 m) hc hl φ χ⟩

end Route

end SafeSwap
