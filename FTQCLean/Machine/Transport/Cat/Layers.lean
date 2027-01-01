/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Cells

/-!
# Explicit matching layers of the syndrome circuit

This source representation is independent of the transport scheme.
Every Hadamard bank and every CZ matching carries a disjointness proof.
Two weights suffice to evaluate arbitrary additive resource costs.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Cat

noncomputable section

inductive GateLayer (A : Type) where
  | h (qs : List A) (hd : qs.Nodup)
  | cz (ps : List (A × A)) (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup)

abbrev Source (A : Type) := List (GateLayer A)

namespace GateLayer

variable {A : Type}

def gates [DecidableEq A] : GateLayer A → FlatCircuit A
  | .h qs _ => hadamards qs
  | .cz ps _ => emitRydberg ps

def cost (h z : ℕ) : GateLayer A → ℕ
  | .h .. => h
  | .cz .. => z

theorem targets {ps : List (A × A)} (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    (ps.map Prod.snd).Nodup := by
  classical
  rw [List.Nodup, List.pairwise_map]
  refine (flatMap_pairs_nodup_props hd).2.imp fun {e f} h he => ?_
  exact disjoint_left.mp h (show e.2 ∈ ({e.1, e.2} : Finset A) by simp) (by rw [he]; simp)

end GateLayer

namespace Source

variable {A : Type} {ps : List (A × A)} {n : ℕ} (h z : ℕ)

def gates [DecidableEq A] (l : Source A) := l.flatMap GateLayer.gates

def cost (l : Source A) := (l.map (GateLayer.cost h z)).sum

theorem gates_append [DecidableEq A] (l m : Source A) :
    (l ++ m).gates = l.gates ++ m.gates := List.flatMap_append

theorem cost_append (l m : Source A) :
    cost h z (l ++ m) = cost h z l + cost h z m := by simp [cost]

def cnot (ps : List (A × A)) (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup) : Source A :=
  [.h _ (GateLayer.targets hd), .cz ps hd, .h _ (GateLayer.targets hd)]

theorem gates_cnot [DecidableEq A] (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    (cnot ps hd).gates = controlled ps := by
  simp [gates, cnot, GateLayer.gates, controlled]

theorem cost_cnot (hd : (ps.flatMap fun e => [e.1, e.2]).Nodup) :
    cost h z (cnot ps hd) = 2 * h + z := by
  simp [cost, cnot, GateLayer.cost]
  omega

def concat (l : Fin n → Source A) : Source A := (List.ofFn l).flatten

theorem gates_concat [DecidableEq A] (l : Fin n → Source A) :
    (concat l).gates = layers fun i => (l i).gates := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layers_succ, show concat l = l 0 ++ concat (fun i => l i.succ) by
      simp [concat, List.ofFn_succ], gates_append, ih]

theorem cost_concat (l : Fin n → Source A) :
    cost h z (concat l) = ∑ i, cost h z (l i) := by
  induction n with
  | zero => simp [cost, concat]
  | succ n ih =>
    rw [Fin.sum_univ_succ, show concat l = l 0 ++ concat (fun i => l i.succ) by
      simp [concat, List.ofFn_succ], cost_append, ih]

open Contacts

variable {J K Q U V R : Type} [Fintype J] [Fintype K] [Fintype Q] [Fintype U]
  [Fintype V] [Fintype R] [DecidableEq J] [DecidableEq K] [DecidableEq Q]
  [DecidableEq U] [DecidableEq V] [DecidableEq R]
  {X : Matrix J Q F2}

def bank (a : Ports X V) (c : Ports Xᵀ (Fin n)) (e : J × V ↪ U) (b : Bool) (R : Type) :
    Source (Wire Q U R) :=
  concat fun i => if b then [.cz _ (matching a c e i)] else cnot _ (matching a c e i)

omit [DecidableEq J] [DecidableEq V] [Fintype V] [Fintype U] [Fintype R] in
theorem gates_bank (a : Ports X V) (c : Ports Xᵀ (Fin n)) (e : J × V ↪ U) (b : Bool) :
    (bank a c e b R).gates = schedule a c e b R := by
  rw [bank, gates_concat, schedule]
  apply congrArg layers
  funext i
  cases b
  · simp [Contacts.pulse, gates_cnot]
  · simp [Contacts.pulse, gates, GateLayer.gates]

omit [DecidableEq J] [DecidableEq V] [Fintype V] [Fintype U] [Fintype R]
  [DecidableEq Q] [DecidableEq U] [DecidableEq R] in
theorem cost_bank (a : Ports X V) (c : Ports Xᵀ (Fin n)) (e : J × V ↪ U) (b : Bool) :
    cost h z (bank a c e b R) = n * (if b then z else 2 * h + z) := by
  cases b
  · simp [bank, cost_concat, cost_cnot]
  · rw [bank, cost_concat]
    simp [cost, GateLayer.cost]

variable {C : CSSCode Q} {s nx nz : ℕ} (D : Quantum.Design C J K V (s + 1))
  (τ : Perm (Fin s)) (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))
  (hτ : ∀ i, τ i ≠ i)

set_option synthInstance.maxSize 1024

/-- All stages in physical wire order. -/
def phase (hτ : ∀ i, τ i ≠ i) : Fin (s + 3) → Source (Register J K Q V s) :=
  let P := Batch.parallel (J ⊕ K) D.p
  let U := Tips J K V
  let R := Record U s
  Fin.snoc (Fin.cons
    ([.h _ ((xSites_nodup (Q := U) (X := U) (Z := Fin s × U)).map Sum.inr_injective)] ++
      cnot _ (Cat.Array.liftPairs_matching (Q := Q) (bell_matching (V := U) (s := s))))
    (fun j => cnot _ (Cat.Array.liftPairs_matching (Cat.Array.disjoint P τ hτ j))))
    (bank D.a cx xArm false R ++ bank D.b cz zArm true R ++
      [.h _ (xSites_nodup (Q := Q) (X := U) (Z := R))])

theorem gates_single [DecidableEq A] (a : GateLayer A) : gates [a] = a.gates :=
  List.append_nil _

theorem cost_single (a : GateLayer A) : cost h z [a] = a.cost h z :=
  Nat.add_zero _

theorem phase_gates (i : Fin (s + 3)) :
    (phase D τ cx cz hτ i).gates = Cells.gates D τ cx cz i := by
  cases i using Fin.lastCases with
  | cast i =>
    rw [phase, Cells.gates, Fin.snoc_castSucc, Fin.snoc_castSucc]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, gates_append, gates_single, gates_cnot]
      rfl
    | succ j =>
      rw [Fin.cons_succ, gates_cnot]
      rfl
  | last =>
    rw [phase, Cells.gates, Fin.snoc_last, Fin.snoc_last, gates_append, gates_append,
      gates_bank, gates_bank, gates_single]
    rfl

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
/-- Two extra Hadamard banks and two per CNOT matching. All other
resource costs are assigned to the visit implementing the CZ. -/
theorem phase_cost :
    (∑ i, cost h z (phase D τ cx cz hτ i)) =
      (2 * (s + 2 + nx) + 2) * h + (s + 2 + nx + nz) * z := by
  rw [Fin.sum_univ_castSucc]
  simp only [phase, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, cost_append, cost_single, GateLayer.cost, cost_cnot,
    cost_bank, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ite_true, Bool.false_eq_true,
    ite_false]
  ring

end Source

end

end AtomArray.Transport.Cat
