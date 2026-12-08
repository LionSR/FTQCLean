/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Circuit
import FTQCLean.Clifford.Matrix.Stabilizer

/-!
# An efficient tableau simulator for stabilizer circuits

The library's stabilizer simulation `StabCircuit.sim` works on subgroups of the Pauli group and
is noncomputable. This file gives a computable simulator on generator lists, proves that it
computes exactly what `StabCircuit.sim` computes, and proves the running time bounds of the
book under an explicit cost model.

**The data.** The state of an `n`-qubit register in a stabilizer state is stored as a
`SimTableau n`: `n` stabilizer generators `stab j` and `n` *destabilizers* `destab j`, Pauli
operators such that `destab j ↦ X_j`, `stab j ↦ Z_j` is the tableau of a Clifford operation
(`SimTableau.IsValid`). This is the extra information alluded to on p. 100 of the book ("by
keeping track of slightly more information, this can be reduced to `O(n^2 m)`"); it is the
tableau of Aaronson and Gottesman. With it, a measurement needs no Gaussian elimination: a
Pauli operator `P` commuting with every `stab j` equals, up to sign, the product of the `stab i`
over the `i` with `destab i` anticommuting with `P` (`SimTableau.detProduct_spec`).

**The cost model.** A Pauli operator on `n` qubits is a row of `2n` bits and a phase. The
elementary operations, and their costs, are: deciding whether two rows commute (`n`), multiplying
two rows (`n`), comparing two rows (`n`), and applying an elementary gate to one row (the number
of qubits the gate acts on: `1` for `H` and `S`, `2` for `CNOT` and `CZ`, `n` for a Pauli gate).
Every function of the simulator returns a `Costed` value, its result together with the sum of
the costs of the elementary operations it performed; the bounds are proved about these sums.

**The results.**

* A Clifford gate costs `2n` times its number of qubits, `O(n)` (`SimTableau.gateStep_cost`); a
  circuit of `m` one- and two-qubit gates costs at most `4nm` (`SimTableau.runCircuit_cost_le`,
  Procedure 6.2: `O(nm)`).
* A measurement costs at most `6 n^2` (`SimTableau.measStep_cost_le`).
* A branch of an adaptive circuit with `m` operations costs at most `6 n^2 m`
  (`SimTableau.tabSim_cost_le`, the `O(n^2 m)` of p. 100).
* The result is that of `StabCircuit.sim` (`SimTableau.sim_eq_tabSim`), hence (by
  `StabCircuit.sim_spec`) the probability of the outcomes and a stabilizer of the final state
  (`SimTableau.gottesman_knill`, Theorem 6.7 with "efficient").

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section
6.2: Procedure 6.2 and its cost `O(nm)` (p. 94), Procedure 6.4 and Theorem 6.7 (pp. 98-99), and
the running time `O(n^3 m)`, reducible to `O(n^2 m)` (p. 100).

## Main definitions

* `Costed α`: a value with an operation count.
* `SimTableau n`, `SimTableau.IsValid`, `SimTableau.stabilizer`.
* `SimTableau.gateStep`, `SimTableau.measStep`, `SimTableau.tabSim`: the simulator.
* `SimTableau.runCircuit`: Procedure 6.2 on a tableau.

## Main statements

* `SimTableau.sim_eq_tabSim`: the simulator agrees with `StabCircuit.sim`.
* `SimTableau.tabSim_cost_le`, `SimTableau.measStep_cost_le`, `SimTableau.gateStep_cost`,
  `SimTableau.runCircuit_cost_le`: the cost bounds.
* `SimTableau.gottesman_knill`: Theorem 6.7, with the cost bound.
-/

open Matrix Pauli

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

end Costed

namespace CliffordGate

variable {ι : Type*} [Fintype ι]

/-- The cost of applying an elementary gate to one row of a tableau: the number of qubits whose
bits it reads and writes. A Pauli gate changes only the sign, but deciding the sign reads the
whole row. -/
def cost : CliffordGate ι → ℕ
  | H _ => 1
  | S _ => 1
  | CNOT _ _ _ => 2
  | CZ _ _ _ => 2
  | pauli _ => Fintype.card ι

/-- A gate is local when it acts on one or two qubits, that is, when it is not a Pauli gate. -/
def IsLocal : CliffordGate ι → Prop
  | pauli _ => False
  | _ => True

theorem cost_le_two {g : CliffordGate ι} (hg : g.IsLocal) : g.cost ≤ 2 := by
  cases g <;> simp_all [cost, IsLocal]

theorem cost_le (g : CliffordGate ι) : g.cost ≤ max 2 (Fintype.card ι) := by
  cases g <;> simp [cost]

end CliffordGate

/-- The tableau of a stabilizer state of `n` qubits in the form used by the simulator: the
stabilizer generators `stab j` and the destabilizers `destab j`. -/
structure SimTableau (n : ℕ) where
  /-- The destabilizers, the images of the `X_j`. -/
  destab : Fin n → Pauli (Fin n)
  /-- The stabilizer generators, the images of the `Z_j`. -/
  stab : Fin n → Pauli (Fin n)

namespace SimTableau

variable {n : ℕ}

/-! ### The elementary operations and their costs -/

/-- Deciding whether two rows commute: one pass over the qubits. -/
def commuteOp (P Q : Pauli (Fin n)) : Costed Bool := ⟨decide (Commute P Q), n⟩

/-- Multiplying two rows: one pass over the qubits. -/
def mulOp (P Q : Pauli (Fin n)) : Costed (Pauli (Fin n)) := ⟨P * Q, n⟩

/-- Comparing two rows: one pass over the qubits. -/
def eqOp (P Q : Pauli (Fin n)) : Costed Bool := ⟨decide (P = Q), n⟩

/-- Applying an elementary gate to one row. -/
def gateOp (g : CliffordGate (Fin n)) (P : Pauli (Fin n)) : Costed (Pauli (Fin n)) :=
  ⟨g.apply P, g.cost⟩

/-! ### The tableau and its invariant -/

/-- The tableau of the state `|0…0⟩`: destabilizers `X_j`, stabilizer generators `Z_j`. -/
def zero (n : ℕ) : SimTableau n := ⟨X, Z⟩

/-- The stabilizer described by a tableau: the subgroup generated by its generators. -/
def stabilizer (T : SimTableau n) : Subgroup (Pauli (Fin n)) := Subgroup.closure (Set.range T.stab)

/-- A tableau is valid when it is the tableau of a Clifford operation `φ`: `destab j = φ X_j`
and `stab j = φ Z_j`. It then describes the stabilizer state `U |0…0⟩`, where `U` is a unitary
inducing `φ`. -/
def IsValid (T : SimTableau n) : Prop :=
  ∃ φ : PauliAut (Fin n), ∀ j, φ (X j) = T.destab j ∧ φ (Z j) = T.stab j

theorem isValid_zero (n : ℕ) : (zero n).IsValid := ⟨1, fun _ => ⟨rfl, rfl⟩⟩

theorem stabilizer_zero (n : ℕ) :
    (zero n).stabilizer = Subgroup.closure (Set.range (Z : Fin n → Pauli (Fin n))) := rfl

/-- Every stabilizer state has a valid tableau: for a valid frame of `n` independent generators
on `n` qubits there are destabilizers completing it. -/
theorem exists_isValid_of_frame {F : StabFrame (Fin n) (Fin n) Empty} (hF : F.IsValid) :
    ∃ T : SimTableau n, T.IsValid ∧ T.stab = F.gen := by
  obtain ⟨φ, hgen, -, -⟩ := hF.exists_pauliAut (Equiv.sumEmpty (Fin n) Empty)
  exact ⟨⟨fun j => φ (X j), fun j => φ (Z j)⟩, ⟨φ, fun _ => ⟨rfl, rfl⟩⟩,
    funext fun i => by simpa using hgen i⟩

section Valid

variable {T : SimTableau n}

theorem IsValid.isHermitian_destab (hT : T.IsValid) (j : Fin n) : (T.destab j).IsHermitian := by
  obtain ⟨φ, hφ⟩ := hT
  rw [← (hφ j).1, φ.isHermitian_apply]
  exact isHermitian_X j

theorem IsValid.isHermitian_stab (hT : T.IsValid) (j : Fin n) : (T.stab j).IsHermitian := by
  obtain ⟨φ, hφ⟩ := hT
  rw [← (hφ j).2, φ.isHermitian_apply]
  exact isHermitian_Z j

/-- The rows of a valid tableau have the commutation relations of the `X_j` and `Z_j`. -/
theorem IsValid.isSymplecticFamily (hT : T.IsValid) :
    (Symp.form (ι := Fin n) (K := F2)).IsSymplecticFamily (fun j => (T.destab j).toSymp)
      (fun j => (T.stab j).toSymp) := by
  obtain ⟨φ, hφ⟩ := hT
  have h := φ.tableau.isSymplecticFamily
  simp only [PauliAut.tableau_xImg, PauliAut.tableau_zImg, (hφ _).1, (hφ _).2] at h
  exact h

theorem IsValid.form_stab_stab (hT : T.IsValid) (i j : Fin n) :
    Symp.form (T.stab i).toSymp (T.stab j).toSymp = 0 :=
  hT.isSymplecticFamily.apply_z_z i j

theorem IsValid.form_destab_destab (hT : T.IsValid) (i j : Fin n) :
    Symp.form (T.destab i).toSymp (T.destab j).toSymp = 0 :=
  hT.isSymplecticFamily.apply_x_x i j

theorem IsValid.form_stab_destab (hT : T.IsValid) (i j : Fin n) :
    Symp.form (T.stab i).toSymp (T.destab j).toSymp = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact hT.isSymplecticFamily.apply_z_x_self i
  · exact hT.isSymplecticFamily.apply_z_x_of_ne i j h

theorem IsValid.form_destab_stab (hT : T.IsValid) (i j : Fin n) :
    Symp.form (T.destab i).toSymp (T.stab j).toSymp = if j = i then 1 else 0 := by
  rw [Symp.form_comm, hT.form_stab_destab]

/-- A family of Hermitian Pauli operators with the commutation relations of the `X_j` and
`Z_j` is a valid tableau. -/
theorem isValid_of_isSymplecticFamily (hd : ∀ j, (T.destab j).IsHermitian)
    (hs : ∀ j, (T.stab j).IsHermitian)
    (h : (Symp.form (ι := Fin n) (K := F2)).IsSymplecticFamily (fun j => (T.destab j).toSymp)
      (fun j => (T.stab j).toSymp)) : T.IsValid :=
  let T' : Tableau (Fin n) := ⟨T.destab, T.stab, hd, hs, h⟩
  ⟨T'.toPauliAut, fun j => ⟨T'.toPauliAut_X j, T'.toPauliAut_Z j⟩⟩

/-- The stabilizer generators of a valid tableau, as a stabilizer frame with no logical
qubits. -/
def frame (T : SimTableau n) : StabFrame (Fin n) (Fin n) Empty := ⟨T.stab, Empty.elim, Empty.elim⟩

theorem IsValid.frame (hT : T.IsValid) : T.frame.IsValid where
  isHermitian_gen := hT.isHermitian_stab
  isHermitian_logX := fun j => j.elim
  isHermitian_logZ := fun j => j.elim
  commute_gen_gen i j := Pauli.commute_iff.2 (hT.form_stab_stab i j)
  commute_gen_logX := fun _ j => j.elim
  commute_gen_logZ := fun _ j => j.elim
  isSymplecticFamily_log := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  linearIndependent_gen :=
    (hT.isSymplecticFamily.linearIndependent Symp.form_isAlt).comp Sum.inr Sum.inr_injective

theorem stabilizer_frame (T : SimTableau n) : T.frame.stabilizer = T.stabilizer := rfl

theorem IsValid.neg_one_notMem (hT : T.IsValid) : (-1 : Pauli (Fin n)) ∉ T.stabilizer :=
  hT.frame.neg_one_notMem_stabilizer

theorem stab_mem (T : SimTableau n) (i : Fin n) : T.stab i ∈ T.stabilizer :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-- Every element of the stabilizer of a valid tableau commutes with every generator. -/
theorem IsValid.commute_stab (hT : T.IsValid) {A : Pauli (Fin n)} (hA : A ∈ T.stabilizer)
    (i : Fin n) : Commute A (T.stab i) := by
  induction hA using Subgroup.closure_induction with
  | mem A hA =>
    obtain ⟨j, rfl⟩ := hA
    exact Pauli.commute_iff.2 (hT.form_stab_stab j i)
  | one => exact Commute.one_left _
  | mul A B _ _ hA hB => exact hA.mul_left hB
  | inv A _ hA => exact hA.inv_left

/-- Every element of the stabilizer of a valid tableau is Hermitian. -/
theorem IsValid.isHermitian_of_mem (hT : T.IsValid) {A : Pauli (Fin n)}
    (hA : A ∈ T.stabilizer) : A.IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self]
  exact (Pauli.mul_self_eq_one_or A).resolve_right fun h =>
    hT.neg_one_notMem (h ▸ T.stabilizer.mul_mem hA hA)

end Valid

end SimTableau

namespace SimTableau

variable {n : ℕ}

/-! ### Gates -/

/-- The tableau after a Clifford gate: every row is replaced by its image (Gottesman, Procedure
6.4, step 2(a), with the destabilizers updated in the same way). -/
def gateStep (g : CliffordGate (Fin n)) (T : SimTableau n) : Costed (SimTableau n) :=
  Costed.pi (fun i => gateOp g (T.destab i)) >>= fun d =>
    Costed.pi (fun i => gateOp g (T.stab i)) >>= fun s => pure ⟨d, s⟩

@[simp] theorem gateStep_val_destab (g : CliffordGate (Fin n)) (T : SimTableau n) (i : Fin n) :
    (gateStep g T).val.destab i = g.apply (T.destab i) := rfl

@[simp] theorem gateStep_val_stab (g : CliffordGate (Fin n)) (T : SimTableau n) (i : Fin n) :
    (gateStep g T).val.stab i = g.apply (T.stab i) := rfl

/-- **A gate costs `O(n)`**: `2n` rows, each updated in time the number of qubits of the gate
(Gottesman, p. 94). -/
theorem gateStep_cost (g : CliffordGate (Fin n)) (T : SimTableau n) :
    (gateStep g T).cost = 2 * n * g.cost := by
  simp [gateStep, gateOp]
  ring

theorem gateStep_cost_le_of_isLocal {g : CliffordGate (Fin n)} (hg : g.IsLocal)
    (T : SimTableau n) : (gateStep g T).cost ≤ 4 * n := by
  rw [gateStep_cost]
  have := CliffordGate.cost_le_two hg
  nlinarith

theorem IsValid.gateStep {T : SimTableau n} (hT : T.IsValid) (g : CliffordGate (Fin n)) :
    (gateStep g T).val.IsValid := by
  obtain ⟨φ, hφ⟩ := hT
  refine ⟨g.toPauliAut * φ, fun j => ?_⟩
  simp [(hφ j).1, (hφ j).2]

theorem stabilizer_gateStep (g : CliffordGate (Fin n)) (T : SimTableau n) :
    (gateStep g T).val.stabilizer =
      T.stabilizer.map ((PauliAut.toMulAut g.toPauliAut : Pauli (Fin n) ≃* Pauli (Fin n)) :
        Pauli (Fin n) →* Pauli (Fin n)) := by
  unfold stabilizer
  rw [MonoidHom.map_closure, ← Set.range_comp]
  congr 1
  ext P
  simp

/-- The tableau after a circuit of gates (Gottesman, Procedure 6.2, on a tableau). -/
def runCircuit : CliffordCircuit (Fin n) → SimTableau n → Costed (SimTableau n)
  | [], T => pure T
  | g :: C, T => gateStep g T >>= runCircuit C

theorem runCircuit_val_destab (C : CliffordCircuit (Fin n)) (T : SimTableau n) (i : Fin n) :
    (runCircuit C T).val.destab i = C.apply (T.destab i) := by
  induction C generalizing T with
  | nil => rfl
  | cons g C ih => exact ih _

theorem runCircuit_val_stab (C : CliffordCircuit (Fin n)) (T : SimTableau n) (i : Fin n) :
    (runCircuit C T).val.stab i = C.apply (T.stab i) := by
  induction C generalizing T with
  | nil => rfl
  | cons g C ih => exact ih _

/-- **Procedure 6.2.** Run on the tableau `X_j, Z_j` of the identity, the simulator computes the
action of the circuit on the generators of the Pauli group: the tableau of the Clifford
operation of the circuit (Gottesman, Procedure 6.2, p. 94). -/
theorem runCircuit_zero (C : CliffordCircuit (Fin n)) (j : Fin n) :
    (runCircuit C (zero n)).val.destab j = CliffordCircuit.toPauliAut C (X j) ∧
      (runCircuit C (zero n)).val.stab j = CliffordCircuit.toPauliAut C (Z j) := by
  rw [runCircuit_val_destab, runCircuit_val_stab, CliffordCircuit.toPauliAut_apply,
    CliffordCircuit.toPauliAut_apply]
  exact ⟨rfl, rfl⟩

theorem runCircuit_cost (C : CliffordCircuit (Fin n)) (T : SimTableau n) :
    (runCircuit C T).cost = 2 * n * (C.map CliffordGate.cost).sum := by
  induction C generalizing T with
  | nil => rfl
  | cons g C ih =>
    simp only [runCircuit, Costed.bind_cost, ih, gateStep_cost, List.map_cons, List.sum_cons]
    ring

/-- **The cost of Procedure 6.2 is `O(nm)`**: a circuit of `m` one- and two-qubit gates costs at
most `4nm` (Gottesman, p. 94). -/
theorem runCircuit_cost_le (C : CliffordCircuit (Fin n)) (hC : ∀ g ∈ C, g.IsLocal)
    (T : SimTableau n) : (runCircuit C T).cost ≤ 4 * n * C.length := by
  rw [runCircuit_cost]
  have hsum : (C.map CliffordGate.cost).sum ≤ 2 * C.length := by
    induction C with
    | nil => simp
    | cons g C ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := CliffordGate.cost_le_two (hC g List.mem_cons_self)
      have h2 := ih fun g hg => hC g (List.mem_cons_of_mem _ hg)
      omega
  nlinarith

/-! ### Measurements -/

/-- The first generator, in the list `l`, that does not commute with `P`. -/
def findAntiAux (T : SimTableau n) (P : Pauli (Fin n)) : List (Fin n) → Costed (Option (Fin n))
  | [] => pure none
  | i :: l => commuteOp (T.stab i) P >>= fun c => if c then findAntiAux T P l else pure (some i)

/-- The first generator that does not commute with `P` (Gottesman, Procedure 6.4, step
2(b)i). -/
def findAnti (T : SimTableau n) (P : Pauli (Fin n)) : Costed (Option (Fin n)) :=
  findAntiAux T P (List.finRange n)

theorem findAntiAux_val_some {T : SimTableau n} {P : Pauli (Fin n)} {l : List (Fin n)}
    {p : Fin n} (h : (findAntiAux T P l).val = some p) : ¬ Commute (T.stab p) P := by
  induction l with
  | nil => simp [findAntiAux] at h
  | cons i l ih =>
    simp only [findAntiAux, Costed.bind_val, commuteOp] at h
    by_cases hc : Commute (T.stab i) P
    · simp only [hc, decide_true, ↓reduceIte] at h
      exact ih h
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Costed.pure_val,
        Option.some.injEq] at h
      exact h ▸ hc

theorem findAntiAux_val_none {T : SimTableau n} {P : Pauli (Fin n)} {l : List (Fin n)}
    (h : (findAntiAux T P l).val = none) : ∀ i ∈ l, Commute (T.stab i) P := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [findAntiAux, Costed.bind_val, commuteOp] at h
    by_cases hc : Commute (T.stab i) P
    · simp only [hc, decide_true, ↓reduceIte] at h
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hc
      · exact ih h j hj
    · simp [hc] at h

theorem findAntiAux_cost_le (T : SimTableau n) (P : Pauli (Fin n)) (l : List (Fin n)) :
    (findAntiAux T P l).cost ≤ n * l.length := by
  induction l with
  | nil => simp [findAntiAux]
  | cons i l ih =>
    simp only [findAntiAux, Costed.bind_cost, commuteOp, List.length_cons]
    split_ifs
    · nlinarith
    · simp only [Costed.pure_cost]; nlinarith

theorem findAnti_val_some {T : SimTableau n} {P : Pauli (Fin n)} {p : Fin n}
    (h : (findAnti T P).val = some p) : ¬ Commute (T.stab p) P :=
  findAntiAux_val_some h

theorem findAnti_val_none {T : SimTableau n} {P : Pauli (Fin n)}
    (h : (findAnti T P).val = none) (i : Fin n) : Commute (T.stab i) P :=
  findAntiAux_val_none h i (List.mem_finRange i)

theorem findAnti_cost_le (T : SimTableau n) (P : Pauli (Fin n)) :
    (findAnti T P).cost ≤ n * n := by
  have h := findAntiAux_cost_le T P (List.finRange n)
  rwa [List.length_finRange] at h

/-- The product of the generators `stab i`, over the `i` in `l` with `destab i` not commuting
with `P`, multiplied onto `acc`. -/
def detProductAux (T : SimTableau n) (P : Pauli (Fin n)) :
    List (Fin n) → Pauli (Fin n) → Costed (Pauli (Fin n))
  | [], acc => pure acc
  | i :: l, acc => commuteOp (T.destab i) P >>= fun c =>
      if c then detProductAux T P l acc else mulOp acc (T.stab i) >>= detProductAux T P l

/-- The product of the generators `stab i` over the `i` with `destab i` not commuting with
`P`: when `P` commutes with the stabilizer, this is `±P` (`SimTableau.detProduct_spec`). It
replaces the linear algebra of Procedure 6.4, step 2(c)i. -/
def detProduct (T : SimTableau n) (P : Pauli (Fin n)) : Costed (Pauli (Fin n)) :=
  detProductAux T P (List.finRange n) 1

theorem detProductAux_cost_le (T : SimTableau n) (P : Pauli (Fin n)) (l : List (Fin n))
    (acc : Pauli (Fin n)) : (detProductAux T P l acc).cost ≤ 2 * n * l.length := by
  induction l generalizing acc with
  | nil => simp [detProductAux]
  | cons i l ih =>
    simp only [detProductAux, Costed.bind_cost, commuteOp, List.length_cons]
    split_ifs
    · have := ih acc; nlinarith
    · simp only [Costed.bind_cost, mulOp]
      have := ih (acc * T.stab i); nlinarith

theorem detProduct_cost_le (T : SimTableau n) (P : Pauli (Fin n)) :
    (detProduct T P).cost ≤ 2 * n * n := by
  have h := detProductAux_cost_le T P (List.finRange n) 1
  rwa [List.length_finRange] at h

theorem detProductAux_mem (T : SimTableau n) (P : Pauli (Fin n)) (l : List (Fin n))
    {acc : Pauli (Fin n)} (hacc : acc ∈ T.stabilizer) :
    (detProductAux T P l acc).val ∈ T.stabilizer := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons i l ih =>
    simp only [detProductAux, Costed.bind_val, commuteOp]
    split_ifs
    · exact ih hacc
    · exact ih (T.stabilizer.mul_mem hacc (T.stab_mem i))

theorem detProductAux_toSymp (T : SimTableau n) (P : Pauli (Fin n)) (l : List (Fin n))
    (acc : Pauli (Fin n)) :
    (detProductAux T P l acc).val.toSymp = acc.toSymp +
      (l.map fun i => if Commute (T.destab i) P then 0 else (T.stab i).toSymp).sum := by
  induction l generalizing acc with
  | nil => simp [detProductAux]
  | cons i l ih =>
    simp only [detProductAux, Costed.bind_val, commuteOp, List.map_cons, List.sum_cons]
    by_cases hc : Commute (T.destab i) P
    · simp [hc, ih]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Costed.bind_val, mulOp, ih,
        GenPauli.toSymp_mul]
      abel

/-- **The deterministic case of a measurement without linear algebra.** If `P` is Hermitian and
commutes with every generator of a valid tableau, the product of the generators `stab i` over the
`i` with `destab i` anticommuting with `P` is an element of the stabilizer equal to `P` or `-P`. -/
theorem detProduct_spec {T : SimTableau n} (hT : T.IsValid) {P : Pauli (Fin n)}
    (hP : P.IsHermitian) (hc : ∀ i, Commute (T.stab i) P) :
    (detProduct T P).val ∈ T.stabilizer ∧
      ((detProduct T P).val = P ∨ (detProduct T P).val = -P) := by
  have hmem : (detProduct T P).val ∈ T.stabilizer :=
    detProductAux_mem T P (List.finRange n) T.stabilizer.one_mem
  refine ⟨hmem, ?_⟩
  have hherm := hT.isHermitian_of_mem hmem
  obtain ⟨φ, hφ⟩ := hT
  set R := φ⁻¹ P with hR
  have hPR : P = φ R := by simp [R]
  have hRx : ∀ i, R.x i = 0 := by
    intro i
    have h0 : Commute (φ (Z i)) (φ R) := by rw [(hφ i).2, ← hPR]; exact hc i
    have h := Pauli.commute_iff.1 ((φ.commute_apply).1 h0)
    simpa [Symp.form_apply, GenPauli.toSymp] using h
  have hcomm : ∀ i, Commute (T.destab i) P ↔ R.z i = 0 := by
    intro i
    rw [← (hφ i).1, hPR, φ.commute_apply, Pauli.commute_iff]
    simp [Symp.form_apply, GenPauli.toSymp]
  have hsymp : (detProduct T P).val.toSymp = P.toSymp := by
    rw [detProduct, detProductAux_toSymp, GenPauli.toSymp_one, zero_add, ← Fin.sum_univ_def]
    have hterm : ∀ i, (if Commute (T.destab i) P then 0 else (T.stab i).toSymp) =
        R.z i • (φ.symplecticMatrix *ᵥ (Z i : Pauli (Fin n)).toSymp) := by
      intro i
      rw [← PauliAut.toSymp_apply, (hφ i).2]
      by_cases h : R.z i = 0
      · simp [(hcomm i).2 h, h]
      · have hnc : ¬ Commute (T.destab i) P := fun hc' => h ((hcomm i).1 hc')
        simp [hnc, F2.eq_one_of_ne_zero h]
    simp only [hterm, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    rw [hPR, PauliAut.toSymp_apply]
    congr 1
    funext k
    rcases k with k | k
    · simp [GenPauli.toSymp, hRx k]
    · simp [GenPauli.toSymp, Pi.single_apply]
  have h1 := Pauli.isHermitian_iff_eq_herm.1 hherm
  have h2 := Pauli.isHermitian_iff_eq_herm.1 hP
  rw [hsymp] at h1
  generalize herm P.toSymp = H at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (by rw [h1, h2, neg_neg])
  · exact Or.inr (by rw [h1, h2])
  · exact Or.inl (h1.trans h2.symm)

end SimTableau

namespace SimTableau

variable {n : ℕ}

/-! ### The random case of a measurement -/

/-- The update of a row in the random case of a measurement of `P`: a row that does not commute
with `P` is multiplied by the chosen generator `M` (Gottesman, Theorem 6.6, steps 1 to 6). -/
def adj (M P R : Pauli (Fin n)) : Pauli (Fin n) := if Commute R P then R else R * M

/-- The tableau after the measurement of `P` with outcome `(-1)^b`, when the generator `stab p`
does not commute with `P`: the destabilizer `destab p` is replaced by `stab p`, the generator
`stab p` by `(-1)^b P`, and every other row that does not commute with `P` is multiplied by
`stab p`. On the generators this is the rule of Theorem 6.6 (`StabFrame.measure`).

**Book erratum (typo):** Procedure 6.4, step 2(e)iii, reads "If `{N_j, P_0} = 0`, replace `N_j`
by `N_j M`"; `P_0` should be `P_i`, the measured operator. -/
def measured (T : SimTableau n) (P : Pauli (Fin n)) (p : Fin n) (b : F2) : SimTableau n where
  destab i := if i = p then T.stab p else adj (T.stab p) P (T.destab i)
  stab i := if i = p then signed b P else adj (T.stab p) P (T.stab i)

/-- The row update, with its cost. -/
def fixRow (M P R : Pauli (Fin n)) : Costed (Pauli (Fin n)) :=
  commuteOp R P >>= fun c => if c then pure R else mulOp R M

theorem fixRow_val (M P R : Pauli (Fin n)) : (fixRow M P R).val = adj M P R := by
  by_cases h : Commute R P <;> simp [fixRow, commuteOp, mulOp, adj, h]

theorem fixRow_cost_le (M P R : Pauli (Fin n)) : (fixRow M P R).cost ≤ 2 * n := by
  by_cases h : Commute R P <;> simp [fixRow, commuteOp, mulOp, h] <;> omega

/-- The random case of a measurement (Gottesman, Procedure 6.4, step 2(e)). -/
def randUpdate (T : SimTableau n) (P : Pauli (Fin n)) (p : Fin n) (b : F2) :
    Costed (SimTableau n) :=
  Costed.pi (fun i => if i = p then pure (T.stab p) else fixRow (T.stab p) P (T.destab i))
    >>= fun d =>
  Costed.pi (fun i => if i = p then pure (signed b P) else fixRow (T.stab p) P (T.stab i))
    >>= fun s => pure ⟨d, s⟩

theorem randUpdate_val (T : SimTableau n) (P : Pauli (Fin n)) (p : Fin n) (b : F2) :
    (randUpdate T P p b).val = T.measured P p b := by
  simp only [randUpdate, Costed.bind_val, Costed.pure_val, measured, mk.injEq]
  constructor <;> funext i <;> by_cases hi : i = p <;> simp [hi, fixRow_val]

theorem randUpdate_cost_le (T : SimTableau n) (P : Pauli (Fin n)) (p : Fin n) (b : F2) :
    (randUpdate T P p b).cost ≤ 4 * n * n := by
  have h : ∀ (R : Fin n → Pauli (Fin n)) (Q : Pauli (Fin n)) (i : Fin n),
      (if i = p then pure Q else fixRow (T.stab p) P (R i)).cost ≤ 2 * n := by
    intro R Q i
    split_ifs
    · simp
    · exact fixRow_cost_le _ _ _
  simp only [randUpdate, Costed.bind_cost, Costed.pure_cost, add_zero]
  have h1 := Costed.pi_cost_le _ (h T.destab (T.stab p))
  have h2 := Costed.pi_cost_le _ (h T.stab (signed b P))
  nlinarith

private theorem isHermitian_signed {b : F2} {P : Pauli (Fin n)} (hP : P.IsHermitian) :
    (signed b P).IsHermitian := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simpa using hP
  · rw [signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
    exact GenPauli.isHermitian_iff_mul_self.1 hP

theorem toSymp_adj (M P R : Pauli (Fin n)) :
    (adj M P R).toSymp = R.toSymp + Symp.form R.toSymp P.toSymp • M.toSymp := by
  unfold adj
  split_ifs with h
  · simp [Pauli.commute_iff.1 h]
  · rw [F2.eq_one_of_ne_zero fun h0 => h (Pauli.commute_iff.2 h0), one_smul,
      GenPauli.toSymp_mul]

/-- The random update keeps the tableau valid (Gottesman, Theorem 6.6, with the destabilizers
of Aaronson and Gottesman). -/
theorem IsValid.measured {T : SimTableau n} (hT : T.IsValid) {P : Pauli (Fin n)}
    (hP : P.IsHermitian) {p : Fin n} (hp : ¬ Commute (T.stab p) P) (b : F2) :
    (T.measured P p b).IsValid := by
  have hMP : Symp.form (T.stab p).toSymp P.toSymp = 1 :=
    F2.eq_one_of_ne_zero fun h0 => hp (Pauli.commute_iff.2 h0)
  have hPM : Symp.form P.toSymp (T.stab p).toSymp = 1 := by rw [Symp.form_comm, hMP]
  have hherm : ∀ R, R.IsHermitian → Commute R (T.stab p) → (adj (T.stab p) P R).IsHermitian := by
    intro R hR hc
    unfold adj
    split_ifs
    · exact hR
    · exact hR.mul (hT.isHermitian_stab p) hc
  have hfP : ∀ R, Symp.form P.toSymp (adj (T.stab p) P R).toSymp = 0 := by
    intro R
    rw [toSymp_adj, map_add, map_smul, hPM, smul_eq_mul, mul_one, Symp.form_comm,
      CharTwo.add_self_eq_zero]
  have hf : ∀ R R', Symp.form (adj (T.stab p) P R).toSymp (adj (T.stab p) P R').toSymp =
      Symp.form R.toSymp R'.toSymp +
        Symp.form R'.toSymp P.toSymp * Symp.form R.toSymp (T.stab p).toSymp +
        Symp.form R.toSymp P.toSymp * Symp.form (T.stab p).toSymp R'.toSymp := by
    intro R R'
    simp only [toSymp_adj, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Symp.form_self, mul_zero, add_zero]
    ring
  have hfM : ∀ R, Symp.form (adj (T.stab p) P R).toSymp (T.stab p).toSymp =
      Symp.form R.toSymp (T.stab p).toSymp := by
    intro R
    simp only [toSymp_adj, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Symp.form_self, mul_zero, add_zero]
  have hMf : ∀ R, Symp.form (T.stab p).toSymp (adj (T.stab p) P R).toSymp =
      Symp.form (T.stab p).toSymp R.toSymp := by
    intro R
    rw [Symp.form_comm, hfM, Symp.form_comm]
  have hfP' : ∀ R, Symp.form (adj (T.stab p) P R).toSymp P.toSymp = 0 := fun R => by
    rw [Symp.form_comm, hfP]
  refine isValid_of_isSymplecticFamily (fun i => ?_) (fun i => ?_) ⟨fun i j => ?_, fun i j => ?_,
    fun i => ?_, fun i j hij => ?_⟩
  · simp only [SimTableau.measured]
    split_ifs with hi
    · exact hT.isHermitian_stab p
    · exact hherm _ (hT.isHermitian_destab i)
        (Pauli.commute_iff.2 (by simp [hT.form_destab_stab, Ne.symm hi]))
  · simp only [SimTableau.measured]
    split_ifs
    · exact isHermitian_signed hP
    · exact hherm _ (hT.isHermitian_stab i) (Pauli.commute_iff.2 (hT.form_stab_stab i p))
  · simp only [SimTableau.measured]
    split_ifs with hi hj hj
    · exact Symp.form_self _
    · simp [hMf, hT.form_stab_destab, Ne.symm hj]
    · simp [hfM, hT.form_destab_stab, Ne.symm hi]
    · simp [hf, hT.form_destab_destab, hT.form_destab_stab, hT.form_stab_destab, Ne.symm hi,
        Ne.symm hj]
  · simp only [SimTableau.measured]
    split_ifs with hi hj hj
    · exact Symp.form_self _
    · rw [toSymp_signed, hfP]
    · rw [toSymp_signed, hfP']
    · simp [hf, hT.form_stab_stab]
  · simp only [SimTableau.measured]
    split_ifs with hi
    · rw [toSymp_signed, hPM]
    · simp [hf, hT.form_stab_destab, hT.form_stab_stab, Ne.symm hi]
  · simp only [SimTableau.measured]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · rw [toSymp_signed, hfP]
    · rw [hfM, hT.form_stab_stab]
    · simp [hf, hT.form_stab_destab, hT.form_stab_stab, hij, Ne.symm hj]

/-- On the generators, the random update is the rule of Theorem 6.6, so the new stabilizer is
generated by `(-1)^b P` and the elements of the old one commuting with `P`. -/
theorem IsValid.stabilizer_measured {T : SimTableau n} (hT : T.IsValid) (P : Pauli (Fin n))
    {p : Fin n} (hp : ¬ Commute (T.stab p) P) (b : F2) :
    (T.measured P p b).stabilizer = measureSubgroup T.stabilizer P b := by
  have h := hT.frame.stabilizer_measure P hp b
  rw [stabilizer_frame] at h
  rw [← h]
  rfl

/-! ### One measurement -/

/-- The three cases of the measurement of a Pauli operator on a stabilizer state, with the
given outcome: certain (the state is unchanged), impossible, or of probability `1/2` with the
new tableau. -/
inductive MeasOutcome (n : ℕ) where
  /-- The outcome is certain; the state is unchanged. -/
  | certain : MeasOutcome n
  /-- The outcome is impossible. -/
  | impossible : MeasOutcome n
  /-- The outcome has probability `1/2`; the new tableau. -/
  | random (T : SimTableau n) : MeasOutcome n

/-- The measurement of `P` with outcome `(-1)^b` (Gottesman, Procedure 6.4, steps 2(b), 2(c),
2(e)): if some generator anticommutes with `P`, the random update; otherwise the product
`detProduct` is `±P`, and its sign decides the outcome. -/
def measStep (T : SimTableau n) (P : Pauli (Fin n)) (b : F2) : Costed (MeasOutcome n) :=
  findAnti T P >>= fun r =>
    match r with
    | some p => randUpdate T P p b >>= fun T' => pure (.random T')
    | none => detProduct T P >>= fun Q => eqOp Q (signed b P) >>= fun ok =>
        pure (if ok then .certain else .impossible)

theorem measStep_val_of_some {T : SimTableau n} {P : Pauli (Fin n)} {p : Fin n}
    (h : (findAnti T P).val = some p) (b : F2) :
    (measStep T P b).val = .random (T.measured P p b) := by
  simp only [measStep, Costed.bind_val, h, Costed.pure_val, randUpdate_val]

theorem measStep_val_of_none {T : SimTableau n} {P : Pauli (Fin n)}
    (h : (findAnti T P).val = none) (b : F2) :
    (measStep T P b).val =
      if (detProduct T P).val = signed b P then .certain else .impossible := by
  simp only [measStep, Costed.bind_val, h, eqOp, Costed.pure_val, decide_eq_true_eq]

/-- **A measurement costs `O(n^2)`**: at most `6 n^2` elementary operations, with no Gaussian
elimination (Gottesman, p. 100: `O(n^2)` per measurement when more information is kept). -/
theorem measStep_cost_le (T : SimTableau n) (P : Pauli (Fin n)) (b : F2) :
    (measStep T P b).cost ≤ 6 * n ^ 2 := by
  have h1 := findAnti_cost_le T P
  rcases h : (findAnti T P).val with _ | p
  · have h2 := detProduct_cost_le T P
    simp only [measStep, Costed.bind_cost, h, eqOp, Costed.pure_cost, add_zero]
    nlinarith
  · have h2 := randUpdate_cost_le T P p b
    simp only [measStep, Costed.bind_cost, h, Costed.pure_cost, add_zero]
    nlinarith

/-! ### The simulator -/

/-- **The tableau simulator** of one branch of an adaptive stabilizer circuit (Gottesman,
Procedure 6.4 with destabilizers): the probability of the list of outcomes `bs` and the tableau
of the final state. As in `StabCircuit.sim`, a list of outcomes that is too short or too long
gets probability `0`, and an impossible outcome stops the simulation with probability `0`. -/
def tabSim : StabCircuit (Fin n) → SimTableau n → List F2 → Costed (ℚ × SimTableau n)
  | .done, T, [] => pure (1, T)
  | .done, T, _ :: _ => pure (0, T)
  | .gate g next, T, bs => gateStep g T >>= fun T' => tabSim next T' bs
  | .measure _ _, T, [] => pure (0, T)
  | .measure P next, T, b :: bs => measStep T P b >>= fun r =>
      match r with
      | .certain => tabSim (next b) T bs
      | .impossible => pure (0, T)
      | .random T' => tabSim (next b) T' bs >>= fun w => pure (w.1 / 2, w.2)

end SimTableau

namespace StabCircuit

variable {ι : Type*}

/-- The number of operations performed along the branch of an adaptive circuit selected by the
list of outcomes `bs`. -/
def branchLength : StabCircuit ι → List F2 → ℕ
  | done, _ => 0
  | gate _ next, bs => next.branchLength bs + 1
  | measure _ _, [] => 0
  | measure _ next, b :: bs => (next b).branchLength bs + 1

end StabCircuit

namespace SimTableau

variable {n : ℕ}

/-- **The simulator costs `O(n^2 m)`**: a branch of `m` operations of an adaptive circuit on
`n` qubits costs at most `6 n^2 m` (Gottesman, p. 100). -/
theorem tabSim_cost_le (C : StabCircuit (Fin n)) (T : SimTableau n) (bs : List F2) :
    (tabSim C T bs).cost ≤ 6 * n ^ 2 * C.branchLength bs := by
  induction C generalizing T bs with
  | done => cases bs <;> simp [tabSim]
  | gate g next ih =>
    simp only [tabSim, Costed.bind_cost, StabCircuit.branchLength, gateStep_cost]
    have h1 := ih (gateStep g T).val bs
    have h2 : 2 * n * g.cost ≤ 6 * n ^ 2 := by
      rcases n with _ | m
      · simp
      · have h3 := CliffordGate.cost_le g
        rw [Fintype.card_fin] at h3
        have h4 : g.cost ≤ 2 * (m + 1) := h3.trans (max_le (by omega) (by omega))
        nlinarith
    nlinarith
  | measure P next ih =>
    cases bs with
    | nil => simp [tabSim]
    | cons b bs =>
      simp only [tabSim, Costed.bind_cost, StabCircuit.branchLength]
      have h1 := measStep_cost_le T P b
      rcases (measStep T P b).val with _ | _ | T'
      · have := ih b T bs; dsimp only; nlinarith
      · simp only [Costed.pure_cost]; nlinarith
      · have := ih b T' bs
        simp only [Costed.bind_cost, Costed.pure_cost, add_zero]
        nlinarith

end SimTableau

namespace SimTableau

variable {n : ℕ}

/-! ### Agreement with the stabilizer simulation -/

/-- **The tableau simulator computes the stabilizer simulation.** For a valid tableau and a
circuit whose measured operators are Hermitian, `StabCircuit.sim` on the stabilizer of the
tableau returns the probability computed by `tabSim` and the stabilizer of the tableau computed
by `tabSim`, which is again valid. -/
theorem sim_eq_tabSim (C : StabCircuit (Fin n)) (hC : C.MeasHermitian) {T : SimTableau n}
    (hT : T.IsValid) (bs : List F2) :
    C.sim T.stabilizer bs = some ((tabSim C T bs).val.1, (tabSim C T bs).val.2.stabilizer) ∧
      (tabSim C T bs).val.2.IsValid := by
  induction C generalizing T bs with
  | done => cases bs <;> exact ⟨rfl, hT⟩
  | gate g next ih =>
    simp only [StabCircuit.sim, tabSim, Costed.bind_val]
    rw [← stabilizer_gateStep]
    exact ih hC (hT.gateStep g) bs
  | measure P next ih =>
    cases bs with
    | nil => exact ⟨rfl, hT⟩
    | cons b bs =>
      obtain ⟨hP, hnext⟩ := hC
      have hherm_b : ∀ c : F2, (signed c P).IsHermitian := fun c => isHermitian_signed hP
      -- an element `±P` of the stabilizer and its negative cannot both lie in it
      have hexcl : ∀ c : F2, signed c P ∈ T.stabilizer → signed (c + 1) P ∉ T.stabilizer := by
        intro c h1 h2
        have h3 := T.stabilizer.mul_mem h1 h2
        rw [signed_add_one, mul_neg,
          GenPauli.isHermitian_iff_mul_self.1 (hherm_b c)] at h3
        exact hT.neg_one_notMem h3
      simp only [StabCircuit.sim, tabSim, Costed.bind_val]
      rcases hfa : (findAnti T P).val with _ | p
      · -- the deterministic case
        have hc := findAnti_val_none hfa
        obtain ⟨hmem, hsign⟩ := detProduct_spec hT hP hc
        rw [measStep_val_of_none hfa]
        have hQ : (detProduct T P).val = signed b P ∨
            (detProduct T P).val = signed (b + 1) P := by
          rcases F2.eq_zero_or_eq_one b with rfl | rfl
          · simpa [signed_add_one] using hsign
          · rcases hsign with h | h
            · right; simp [h, show (1 : F2) + 1 = 0 by decide]
            · left; simp [h]
        by_cases hb : (detProduct T P).val = signed b P
        · have h1 : signed b P ∈ T.stabilizer := hb ▸ hmem
          simp only [h1, hb, ↓reduceIte]
          exact ih b (hnext b) hT bs
        · have h1 : signed (b + 1) P ∈ T.stabilizer := hQ.resolve_left hb ▸ hmem
          have h0 : signed b P ∉ T.stabilizer := fun h => hexcl b h h1
          simp only [h0, h1, hb, ↓reduceIte]
          exact ⟨rfl, hT⟩
      · -- the random case
        have hp := findAnti_val_some hfa
        rw [measStep_val_of_some hfa]
        have hnot : ∀ c : F2, signed c P ∉ T.stabilizer := by
          intro c h
          exact hp ((GenPauli.commute_congr rfl (toSymp_signed c P)).1
            (hT.commute_stab h p).symm)
        have hex : ∃ M ∈ T.stabilizer, ¬ Commute M P := ⟨T.stab p, T.stab_mem p, hp⟩
        simp only [hnot, hex, ↓reduceIte, Costed.bind_val, Costed.pure_val]
        rw [← hT.stabilizer_measured P hp b]
        obtain ⟨h1, h2⟩ := ih b (hnext b) (hT.measured hP hp b) bs
        exact ⟨by rw [h1]; rfl, h2⟩

end SimTableau

namespace SimTableau

open StabCircuit

variable {n : ℕ}

/-- **The Gottesman-Knill theorem with its cost** (Gottesman, Theorem 6.7, p. 99, and the
running time of p. 100). Let `C` be an adaptive circuit of Clifford gates and measurements of
Hermitian Pauli operators on `n` qubits, started in the stabilizer state with a valid tableau
`T`, and `bs` a list of outcomes along a branch of `m` operations. The tableau simulator, which
performs at most `6 n^2 m` elementary operations on rows of bits, returns the probability `w`
of the outcomes and a valid tableau whose stabilizer fixes the final state: for every vector
`ψ` fixed by the stabilizer of `T`, the unnormalized final state `branchOp C bs ψ` has squared
norm `w ⟨ψ, ψ⟩`. -/
theorem gottesman_knill (C : StabCircuit (Fin n)) (hC : C.MeasHermitian) {T : SimTableau n}
    (hT : T.IsValid) (bs : List F2) {ψ : (Fin n → F2) → ℂ}
    (hψ : ψ ∈ fixedSpace (T.stabilizer : Set (Pauli (Fin n)))) :
    star (branchOp C bs *ᵥ ψ) ⬝ᵥ (branchOp C bs *ᵥ ψ) =
        ((tabSim C T bs).val.1 : ℂ) * (star ψ ⬝ᵥ ψ) ∧
      branchOp C bs *ᵥ ψ ∈ fixedSpace ((tabSim C T bs).val.2.stabilizer : Set (Pauli (Fin n))) ∧
      (tabSim C T bs).val.2.IsValid ∧
      (tabSim C T bs).cost ≤ 6 * n ^ 2 * C.branchLength bs := by
  obtain ⟨hsim, hvalid⟩ := sim_eq_tabSim C hC hT bs
  obtain ⟨h1, h2⟩ := sim_spec C hC T.stabilizer bs hsim hψ
  exact ⟨h1, h2, hvalid, tabSim_cost_le C T bs⟩

/-- The same, from the state `|0…0⟩`: every stabilizer state is reached from it by a Clifford
circuit, so this is no restriction. -/
theorem gottesman_knill_zero (C : StabCircuit (Fin n)) (hC : C.MeasHermitian) (bs : List F2)
    {ψ : (Fin n → F2) → ℂ}
    (hψ : ψ ∈ fixedSpace (Set.range (Z : Fin n → Pauli (Fin n)))) :
    star (branchOp C bs *ᵥ ψ) ⬝ᵥ (branchOp C bs *ᵥ ψ) =
        ((tabSim C (zero n) bs).val.1 : ℂ) * (star ψ ⬝ᵥ ψ) ∧
      branchOp C bs *ᵥ ψ ∈
        fixedSpace ((tabSim C (zero n) bs).val.2.stabilizer : Set (Pauli (Fin n))) ∧
      (tabSim C (zero n) bs).cost ≤ 6 * n ^ 2 * C.branchLength bs := by
  have hψ' : ψ ∈ fixedSpace ((zero n).stabilizer : Set (Pauli (Fin n))) := by
    rw [stabilizer_zero, fixedSpace_closure]
    exact hψ
  obtain ⟨h1, h2, -, h4⟩ := gottesman_knill C hC (isValid_zero n) bs hψ'
  exact ⟨h1, h2, h4⟩

/-- Whether a measurement outcome is certain. -/
def MeasOutcome.isCertain : MeasOutcome n → Bool
  | .certain => true
  | _ => false

/-- Whether a measurement outcome is impossible. -/
def MeasOutcome.isImpossible : MeasOutcome n → Bool
  | .impossible => true
  | _ => false

/-- The Bell state `(|00⟩ + |11⟩)/√2`, prepared from `|00⟩` by a Hadamard gate and a
controlled-NOT. -/
def bellTableau : SimTableau 2 :=
  (gateStep (.CNOT 0 1 (by decide)) (gateStep (.H 0) (zero 2)).val).val

/-- A check of the simulator, computed by the kernel: on the Bell state the measurement of
`Z ⊗ I` is random, and after the outcome `-1` the measurement of `I ⊗ Z` gives `-1` with
certainty and `+1` never. -/
example : (findAnti bellTableau (Z 0)).val.isSome = true ∧
    (measStep (bellTableau.measured (Z 0) 0 1) (Z 1) 1).val.isCertain = true ∧
    (measStep (bellTableau.measured (Z 0) 0 1) (Z 1) 0).val.isImpossible = true := by
  decide

end SimTableau
