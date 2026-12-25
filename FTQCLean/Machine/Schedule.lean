/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.Circuit.Loss
import FTQCLean.Machine.AtomArray
import FTQCLean.Semantics.CircuitBridge

/-!
# Neutral-Atom Machine, Schedules, Compilation Checker, and `QICLean.Circuit` Soundness

This file formalizes Roadmap A2 (compilation soundness for neutral-atom schedules against
`QICLean`'s `QuantumCircuit.Circuit` semantics) following `docs/definitions.md` §3.8 and
`docs/roadmap.md` Phase 3 / A2:

1. **Part 1 — Moment Circuits, Disjoint-Support Commutation, and `MomentEquiv`**:
   defines `CircuitInstr.support`, moments `Moment Q`, conflict-free moments `Moment.IsDisjoint`,
   layered moment circuits `MomentCircuit Q`, within-moment permutation equivalence `MomentEquiv`,
   and a kernel-computable checker `momentEquivB` with soundness theorem `momentEquivB_sound`.
   Using register operator support (`Matrix.IsSupportedOn`), we prove that disjoint-support
   elementary Clifford gates and Pauli measurement projectors commute
   (`cliffordGate_commute_of_disjoint`, `cliffordGate_measProj_commute_of_disjoint`,
   `measProj_commute_of_disjoint`), and deduce exact `QICLean.Circuit` channel equality
   (`moment_perm_qicCircuit_map_eq`, `momentEquiv_qicCircuit_map_eq`) and outcome-probability
   preservation up to within-moment measurement permutation
   (`moment_perm_qicCircuit_outcomeProb_eq`, `momentEquiv_qicCircuit_outcomeProb_eq`).
2. **Part 2 — Abstract `Machine`, `Schedule`, `Trace`, `Compiles`, and `compilesB_sound`**:
   defines the platform-neutral `Machine` interface, `Schedule`, `Trace`, deterministic execution
   `Schedule.run`, additive total duration (`Schedule.run_totalDur_eq_sum`), step-wise legality
   (`Schedule.run_all_valid`), conflict time-separation (`Schedule.conflict_time_separation`),
   qubit placement `CircuitInstr.map` / `Moment.map` / `MomentCircuit.map`, compilation relation
   `Compiles`, executable checker `compilesB` with `compilesB_sound`, and abstract `QICLean`
   compilation soundness (`Compiles.qicCircuit_map_eq`, `Compiles.qicCircuit_outcomeProb_eq`).
3. **Part 3 — Concrete Neutral-Atom Machine (`AtomArray.Machine`) & Rydberg Bridge**:
   instantiates `Machine` for a zoned neutral-atom processor (`AtomArray.Zone`, `AtomArray.Params`,
   `AtomArray.Conf`, `AtomArray.Op`, `AtomArray.Machine`) with non-crossing AOD moves
   (`AtomArray.valid_move_nonCrossing`), global Rydberg CZ pulses, parallel single-qubit Raman
   gates, fluorescence readout, and wait steps. Proves conflict separation
   (`AtomArray.Machine.emit_isDisjoint`), Hermitian readout
   (`AtomArray.Machine.emit_measHermitian`), and bridges valid Rydberg pulses directly to
   `AtomArray.RydbergConfig` and `AtomArray.RydbergConfig.toQICLayer`
   (`AtomArray.valid_rydberg_yields_config`).
4. **Part 4 — Kernel-Certified 4-Atom Neutral-Atom Schedule**:
   constructs an explicit 4-atom zoned neutral-atom schedule preparing and measuring two parallel
   Bell pairs (with genuine AOD shuttling across `storage` → `entangle` → `readout`, global
   Rydberg blockade/safety separation, and reversed within-moment gate/readout ordering), certified
   by kernel reduction via `compilesB_sound ... rfl` (`bellSchedule_compiles`) and proved
   semantically identical to the ideal circuit in `QICLean.Circuit`
   (`bellSchedule_qicCircuit_map_eq`, `bellSchedule_qicCircuit_outcomeProb_eq`).

Sources:
* D. B. Tan, W.-H. Lin, and J. Cong, *Compilation for Dynamically Field-Programmable Qubit Arrays
  with Efficient and Provably Near-Optimal Scheduling*, arXiv:2306.03487v5 (Impl. 1–10).
* D. Bluvstein et al., *Logical quantum processor based on reconfigurable atom arrays*, Nature
  626 (2024), arXiv:2312.03982v1; *Fault-tolerant quantum computation with neutral atoms*,
  arXiv:2506.20661v1.
* `docs/definitions.md` §3.8 and `docs/roadmap.md` Phase 3 / A2.

## Main definitions

* `CircuitInstr.support`, `Moment`, `Moment.IsDisjoint`, `MomentCircuit`, `MomentCircuit.flatten`,
  `MomentCircuit.eraseEmpty`, `MomentEquiv`, `momentEquivB`.
* `Machine`, `Schedule`, `Trace`, `Schedule.run`, `Schedule.confAt`, `Schedule.stepDurs`,
  `Schedule.startTime`, `Schedule.endTime`.
* `Pauli.mapEmbedding`, `CliffordGate.map`, `CircuitInstr.map`, `Moment.map`, `MomentCircuit.map`.
* `Compiles`, `compilesB`.
* `AtomArray.Zone`, `AtomArray.Params`, `AtomArray.Conf`, `AtomArray.Op`, `AtomArray.Machine`.
* `bellParams`, `bellInitConf`, `bellMachine`, `bellCircuit`, `bellSchedule`.

## Main statements

* `momentEquivB_sound`: soundness of the executable moment-equivalence checker.
* `cliffordGate_commute_of_disjoint`, `cliffordGate_measProj_commute_of_disjoint`,
  `measProj_commute_of_disjoint`: disjoint-support operator commutation.
* `moment_perm_qicCircuit_map_eq`, `moment_perm_qicCircuit_outcomeProb_eq`,
  `momentEquiv_qicCircuit_map_eq`, `momentEquiv_qicCircuit_outcomeProb_eq`: `QICLean.Circuit`
  channel and outcome-probability invariance under `MomentEquiv`.
* `Schedule.run_totalDur_eq_sum`, `Schedule.run_all_valid`, `Schedule.conflict_time_separation`.
* `compilesB_sound`, `Compiles.qicCircuit_map_eq`, `Compiles.qicCircuit_outcomeProb_eq`.
* `AtomArray.valid_move_nonCrossing`, `AtomArray.gridMove_valid`,
  `AtomArray.valid_rydberg_yields_entangleConfig`, `AtomArray.valid_rydberg_yields_config`,
  `AtomArray.Machine.emit_isDisjoint`.
* `bellSchedule_compiles`, `bellSchedule_totalDur`, `bellSchedule_qicCircuit_map_eq`,
  `bellSchedule_qicCircuit_outcomeProb_eq`, `bellSchedule_rydberg_config`.
-/

open Finset Matrix ManyBody QuantumCircuit FTQCLean.Semantics

/-! ## Part 1: Moment Circuits, Disjoint-Support Commutation, and `MomentEquiv` -/

section DecidableInstances

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Computable decidable equality on elementary Clifford gates over a finite qubit type. -/
instance CliffordGate.instDecidableEq : DecidableEq (CliffordGate Q) := fun g₁ g₂ =>
  match g₁, g₂ with
  | .H j₁, .H j₂ => decidable_of_iff (j₁ = j₂) (by simp)
  | .S j₁, .S j₂ => decidable_of_iff (j₁ = j₂) (by simp)
  | .CNOT c₁ t₁ _, .CNOT c₂ t₂ _ => decidable_of_iff (c₁ = c₂ ∧ t₁ = t₂) (by simp)
  | .CZ a₁ b₁ _, .CZ a₂ b₂ _ => decidable_of_iff (a₁ = a₂ ∧ b₁ = b₂) (by simp)
  | .pauli P₁, .pauli P₂ => decidable_of_iff (P₁ = P₂) (by simp)
  | .H _, .S _ | .H _, .CNOT _ _ _ | .H _, .CZ _ _ _ | .H _, .pauli _
  | .S _, .H _ | .S _, .CNOT _ _ _ | .S _, .CZ _ _ _ | .S _, .pauli _
  | .CNOT _ _ _, .H _ | .CNOT _ _ _, .S _ | .CNOT _ _ _, .CZ _ _ _ | .CNOT _ _ _, .pauli _
  | .CZ _ _ _, .H _ | .CZ _ _ _, .S _ | .CZ _ _ _, .CNOT _ _ _ | .CZ _ _ _, .pauli _
  | .pauli _, .H _ | .pauli _, .S _ | .pauli _, .CNOT _ _ _ | .pauli _, .CZ _ _ _ =>
      isFalse fun h => by cases h

/-- Computable decidable equality on flat circuit instructions over a finite qubit type. -/
instance CircuitInstr.instDecidableEq : DecidableEq (CircuitInstr Q) := fun i₁ i₂ =>
  match i₁, i₂ with
  | .gate g₁, .gate g₂ => decidable_of_iff (g₁ = g₂) (by simp)
  | .mpp P₁, .mpp P₂ => decidable_of_iff (P₁ = P₂) (by simp)
  | .gate _, .mpp _ | .mpp _, .gate _ => isFalse fun h => by cases h

end DecidableInstances

namespace CircuitInstr

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The finite set of qubits touched by a circuit instruction (`CliffordGate.support` for gates,
`P.support` for Pauli product measurements). -/
def support : CircuitInstr Q → Finset Q
  | .gate g => g.support
  | .mpp P => P.support

@[simp] theorem support_gate (g : CliffordGate Q) :
    (CircuitInstr.gate g).support = g.support := rfl

@[simp] theorem support_mpp (P : Pauli Q) :
    (CircuitInstr.mpp P).support = P.support := rfl

/-- Computable membership test for whether instruction `instr` touches qubit `q`. -/
def touchesB (instr : CircuitInstr Q) (q : Q) : Bool :=
  match instr with
  | .gate (.H j) => decide (q = j)
  | .gate (.S j) => decide (q = j)
  | .gate (.CNOT c t _) => decide (q = c) || decide (q = t)
  | .gate (.CZ a b _) => decide (q = a) || decide (q = b)
  | .gate (.pauli P) => decide (P.x q ≠ 0) || decide (P.z q ≠ 0)
  | .mpp P => decide (P.x q ≠ 0) || decide (P.z q ≠ 0)

theorem touchesB_eq_true (instr : CircuitInstr Q) (q : Q) :
    instr.touchesB q = true ↔ q ∈ instr.support := by
  cases instr with
  | gate g =>
    cases g with
    | H j => simp [touchesB]
    | S j => simp [touchesB]
    | CNOT c t h => simp [touchesB]
    | CZ a b h => simp [touchesB]
    | pauli P => simp [touchesB, GenPauli.mem_support]
  | mpp P => simp [touchesB, GenPauli.mem_support]

end CircuitInstr

/-- A parallel execution moment: a list of instructions intended to execute simultaneously on
pairwise disjoint qubits. -/
abbrev Moment (Q : Type*) := List (CircuitInstr Q)

/-- A layered moment circuit: a sequence of parallel moments executed from head to tail. -/
abbrev MomentCircuit (Q : Type*) := List (Moment Q)

namespace Moment

/-- Number of Pauli product measurements in a moment (alias of `FlatCircuit.numMeas`). -/
abbrev numMeas {Q : Type*} (m : Moment Q) : ℕ := FlatCircuit.numMeas m

/-- Compile a single moment into a `QICLean` `QuantumCircuit.Circuit`. -/
abbrev toQICCircuit {Q : Type} [Fintype Q] [DecidableEq Q] (m : Moment Q) :
    Circuit (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q) :=
  FlatCircuit.toQICCircuit m

/-- Measurement readout of a compiled moment (alias of `FlatCircuit.readout`). -/
abbrev readout {Q : Type} [Fintype Q] [DecidableEq Q] (m : Moment Q) :
    (m.toQICCircuit).Index → (Fin m.numMeas → F2) :=
  FlatCircuit.readout m

/-- Branch Kraus operator of a moment (alias of `FlatCircuit.branchOp`). -/
noncomputable abbrev branchOp {Q : Type} [Fintype Q] [DecidableEq Q] (m : Moment Q) :
    (Fin m.numMeas → F2) → Matrix (Q → F2) (Q → F2) ℂ :=
  FlatCircuit.branchOp m

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- A moment is conflict-free (`IsDisjoint`) when every pair of distinct instruction occurrences in
the moment has disjoint qubit supports. -/
def IsDisjoint (m : Moment Q) : Prop :=
  m.Pairwise fun a b => Disjoint a.support b.support

theorem isDisjoint_nil : IsDisjoint ([] : Moment Q) := List.Pairwise.nil

theorem isDisjoint_cons {a : CircuitInstr Q} {m : Moment Q} :
    IsDisjoint (a :: m) ↔ (∀ b ∈ m, Disjoint a.support b.support) ∧ IsDisjoint m :=
  List.pairwise_cons

/-- Conflict-freedom is preserved under arbitrary permutations of a moment. -/
theorem IsDisjoint.perm {m₁ m₂ : Moment Q} (h₁ : m₁.IsDisjoint) (hp : m₁.Perm m₂) :
    m₂.IsDisjoint :=
  (List.Perm.pairwise_iff (fun {_ _} h => h.symm) hp).1 h₁

end Moment

namespace MomentCircuit

/-- Flatten a layered moment circuit into a `FlatCircuit` by concatenating its moments. -/
def flatten {Q : Type*} (M : MomentCircuit Q) : FlatCircuit Q :=
  List.flatten M

@[simp] theorem flatten_nil {Q : Type*} :
    flatten ([] : MomentCircuit Q) = [] := rfl

@[simp] theorem flatten_cons {Q : Type*} (m : Moment Q) (M : MomentCircuit Q) :
    flatten (m :: M) = m ++ M.flatten := rfl

/-- Drop empty (idle / shuttling) moments from a moment circuit. -/
def eraseEmpty {Q : Type*} (M : MomentCircuit Q) : MomentCircuit Q :=
  M.filter fun m => !m.isEmpty

@[simp] theorem eraseEmpty_nil {Q : Type*} :
    eraseEmpty ([] : MomentCircuit Q) = [] := rfl

theorem eraseEmpty_cons {Q : Type*} (m : Moment Q) (M : MomentCircuit Q) :
    eraseEmpty (m :: M) = if m.isEmpty then M.eraseEmpty else m :: M.eraseEmpty := by
  unfold eraseEmpty
  cases m <;> simp

end MomentCircuit

/-- Two moment circuits are equivalent (`MomentEquiv`) when they have the same number of moments
and at every moment index `k` both moments are conflict-free (`IsDisjoint`) and permutations of
each other (`List.Perm`). -/
def MomentEquiv {Q : Type*} [Fintype Q] [DecidableEq Q] (M₁ M₂ : MomentCircuit Q) : Prop :=
  M₁.length = M₂.length ∧
    ∀ (k : ℕ) (h₁ : k < M₁.length) (h₂ : k < M₂.length),
      (M₁[k]'h₁).IsDisjoint ∧ (M₂[k]'h₂).IsDisjoint ∧ (M₁[k]'h₁).Perm (M₂[k]'h₂)

section MomentEquivProps

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- `MomentEquiv` in `List.Forall₂` form for convenient structural induction. -/
theorem momentEquiv_iff_forall₂ {M₁ M₂ : MomentCircuit Q} :
    MomentEquiv M₁ M₂ ↔
      List.Forall₂ (fun m₁ m₂ => m₁.IsDisjoint ∧ m₂.IsDisjoint ∧ m₁.Perm m₂) M₁ M₂ := by
  induction M₁ generalizing M₂ with
  | nil =>
    cases M₂ with
    | nil => simp [MomentEquiv]
    | cons _ _ => simp [MomentEquiv]
  | cons m₁ M₁ ih =>
    cases M₂ with
    | nil => simp [MomentEquiv]
    | cons m₂ M₂ =>
      simp only [List.forall₂_cons, ← ih]
      constructor
      · rintro ⟨hlen, hget⟩
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen, fun k h₁ h₂ => ?_⟩
        exact hget (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
      · rintro ⟨h0, hlen, hget⟩
        refine ⟨by simp [hlen], fun k h₁ h₂ => ?_⟩
        cases k with
        | zero => exact h0
        | succ k => exact hget k (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem MomentEquiv.symm {M₁ M₂ : MomentCircuit Q} (h : MomentEquiv M₁ M₂) :
    MomentEquiv M₂ M₁ := by
  rw [momentEquiv_iff_forall₂] at h ⊢
  exact h.flip.imp fun _ _ ⟨h₁, h₂, hp⟩ => ⟨h₂, h₁, hp.symm⟩

theorem MomentEquiv.trans {M₁ M₂ M₃ : MomentCircuit Q}
    (h₁₂ : MomentEquiv M₁ M₂) (h₂₃ : MomentEquiv M₂ M₃) :
    MomentEquiv M₁ M₃ := by
  rw [momentEquiv_iff_forall₂] at h₁₂ h₂₃ ⊢
  induction h₁₂ generalizing M₃ with
  | nil =>
    cases h₂₃
    exact List.Forall₂.nil
  | cons h₁ _ ih =>
    cases h₂₃ with
    | cons h₂ hrest =>
      exact List.Forall₂.cons ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩ (ih hrest)

end MomentEquivProps

/-! ### Executable Boolean Checkers and `momentEquivB_sound` -/

section ComputableCheckers

/-- Computable `List.Pairwise` check for a boolean relation `r`. -/
def pairwiseB {α : Type*} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (r a) && pairwiseB r l

theorem pairwiseB_sound {α : Type*} {r : α → α → Bool} {l : List α}
    (h : pairwiseB r l = true) : l.Pairwise (fun a b => r a b = true) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, ih h.2⟩

/-- Computable duplicate-free (`List.Nodup`) check. -/
def nodupB {α : Type*} [DecidableEq α] (l : List α) : Bool :=
  pairwiseB (fun a b => decide (a ≠ b)) l

theorem nodupB_sound {α : Type*} [DecidableEq α] {l : List α} (h : nodupB l = true) :
    l.Nodup := by
  have hp := pairwiseB_sound h
  exact hp.imp fun hab => of_decide_eq_true hab

/-- Remove the first occurrence of `a` from `l`, returning `none` if `a` is absent. -/
def eraseFirst {α : Type*} [DecidableEq α] (a : α) : List α → Option (List α)
  | [] => none
  | b :: l => if a = b then some l else (eraseFirst a l).map (b :: ·)

theorem eraseFirst_perm {α : Type*} [DecidableEq α] {a : α} {l l' : List α}
    (h : eraseFirst a l = some l') : l.Perm (a :: l') := by
  induction l generalizing l' with
  | nil => simp [eraseFirst] at h
  | cons b l ih =>
    unfold eraseFirst at h
    split_ifs at h with hab
    · subst hab
      injection h with h'
      subst h'
      exact List.Perm.refl _
    · cases he : eraseFirst a l with
      | none => simp [he] at h
      | some l'' =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst h
        exact (List.Perm.cons b (ih he)).trans (List.Perm.swap a b l'')

/-- Computable list permutation check via successive `eraseFirst`. -/
def permB {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], l₂ => l₂.isEmpty
  | a :: l₁, l₂ =>
      match eraseFirst a l₂ with
      | none => false
      | some l₂' => permB l₁ l₂'

theorem permB_sound {α : Type*} [DecidableEq α] {l₁ l₂ : List α} (h : permB l₁ l₂ = true) :
    l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    simp only [permB, List.isEmpty_iff] at h
    subst h
    exact List.Perm.nil
  | cons a l₁ ih =>
    unfold permB at h
    cases he : eraseFirst a l₂ with
    | none => simp [he] at h
    | some l₂' =>
      simp only [he] at h
      exact (List.Perm.cons a (ih h)).trans (eraseFirst_perm he).symm

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Computable disjoint-support check between two circuit instructions. -/
def disjointSupportB (a b : CircuitInstr Q) : Bool :=
  decide (∀ q : Q, !(a.touchesB q && b.touchesB q))

theorem disjointSupportB_sound {a b : CircuitInstr Q} (h : disjointSupportB a b = true) :
    Disjoint a.support b.support := by
  have hall : ∀ q : Q, !(a.touchesB q && b.touchesB q) = true := of_decide_eq_true h
  rw [Finset.disjoint_left]
  intro q ha hb
  have hq := hall q
  rw [(a.touchesB_eq_true q).2 ha, (b.touchesB_eq_true q).2 hb] at hq
  simp at hq

/-- Computable conflict-freedom check (`Moment.IsDisjoint`) for a moment. -/
def isDisjointB (m : Moment Q) : Bool :=
  pairwiseB disjointSupportB m

theorem isDisjointB_sound {m : Moment Q} (h : isDisjointB m = true) : m.IsDisjoint :=
  (pairwiseB_sound h).imp fun hab => disjointSupportB_sound hab

/-- Computable moment-equivalence check for two layered moment circuits. -/
def momentEquivB : MomentCircuit Q → MomentCircuit Q → Bool
  | [], [] => true
  | m₁ :: M₁, m₂ :: M₂ =>
      isDisjointB m₁ && isDisjointB m₂ && permB m₁ m₂ && momentEquivB M₁ M₂
  | _, _ => false

/-- Soundness of `momentEquivB`: returning `true` guarantees `MomentEquiv M₁ M₂`. -/
theorem momentEquivB_sound {M₁ M₂ : MomentCircuit Q} (h : momentEquivB M₁ M₂ = true) :
    MomentEquiv M₁ M₂ := by
  rw [momentEquiv_iff_forall₂]
  induction M₁ generalizing M₂ with
  | nil =>
    cases M₂ with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp [momentEquivB] at h
  | cons m₁ M₁ ih =>
    cases M₂ with
    | nil => simp [momentEquivB] at h
    | cons m₂ M₂ =>
      simp only [momentEquivB, Bool.and_eq_true] at h
      exact List.Forall₂.cons
        ⟨isDisjointB_sound h.1.1.1, isDisjointB_sound h.1.1.2, permB_sound h.1.2⟩
        (ih h.2)

end ComputableCheckers

/-! ### Disjoint-Support Operator Commutation -/

section DisjointSupportCommutation

/-- **General register commutation**: two operators supported on disjoint sets of sites commute. -/
theorem Matrix.IsSupportedOn.commute_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {A B : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S T : Finset ι} (hA : A.IsSupportedOn S) (hB : B.IsSupportedOn T) (hST : Disjoint S T) :
    A * B = B * A := by
  ext σ τ
  by_cases hagree : ∀ v ∉ S ∪ T, σ v = τ v
  · let ρ₁ : ∀ i, X i := fun v => if v ∈ S then τ v else σ v
    let ρ₂ : ∀ i, X i := fun v => if v ∈ T then τ v else σ v
    have hAB : (A * B) σ τ = A σ ρ₁ * B ρ₁ τ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single ρ₁ (fun ρ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have ⟨v, hv⟩ : ∃ v, ρ v ≠ ρ₁ v := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      by_cases hvS : v ∈ S
      · have hvT : v ∉ T := Finset.disjoint_left.1 hST hvS
        have hρτ : ρ v ≠ τ v := by simpa [ρ₁, hvS] using hv
        rw [hB.apply_eq_zero hvT hρτ, mul_zero]
      · have hσρ : σ v ≠ ρ v := by
          intro heq
          apply hv
          simpa [ρ₁, hvS] using heq.symm
        rw [hA.apply_eq_zero hvS hσρ, zero_mul]
    have hBA : (B * A) σ τ = B σ ρ₂ * A ρ₂ τ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single ρ₂ (fun ρ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have ⟨v, hv⟩ : ∃ v, ρ v ≠ ρ₂ v := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      by_cases hvT : v ∈ T
      · have hvS : v ∉ S := Finset.disjoint_right.1 hST hvT
        have hρτ : ρ v ≠ τ v := by simpa [ρ₂, hvT] using hv
        rw [hA.apply_eq_zero hvS hρτ, mul_zero]
      · have hσρ : σ v ≠ ρ v := by
          intro heq
          apply hv
          simpa [ρ₂, hvT] using heq.symm
        rw [hB.apply_eq_zero hvT hσρ, zero_mul]
    have hA_eq : A σ ρ₁ = A ρ₂ τ := by
      refine hA.2 σ ρ₁ ρ₂ τ (fun v hvS => ?_) (fun v hvS => ?_)
        (fun v hvS => ?_) (fun v hvS => ?_)
      · have hvT : v ∉ T := Finset.disjoint_left.1 hST hvS
        simp [ρ₂, hvT]
      · simp [ρ₁, hvS]
      · simp [ρ₁, hvS]
      · by_cases hvT : v ∈ T
        · simp [ρ₂, hvT]
        · simp [ρ₂, hvT, hagree v (by simp [hvS, hvT])]
    have hB_eq : B ρ₁ τ = B σ ρ₂ := by
      refine hB.2 ρ₁ τ σ ρ₂ (fun v hvT => ?_) (fun v hvT => ?_)
        (fun v hvT => ?_) (fun v hvT => ?_)
      · have hvS : v ∉ S := Finset.disjoint_right.1 hST hvT
        simp [ρ₁, hvS]
      · simp [ρ₂, hvT]
      · by_cases hvS : v ∈ S
        · simp [ρ₁, hvS]
        · simp [ρ₁, hvS, hagree v (by simp [hvS, hvT])]
      · simp [ρ₂, hvT]
    rw [hAB, hBA, hA_eq, hB_eq, mul_comm]
  · push Not at hagree
    obtain ⟨v, hv, hne⟩ := hagree
    have hAB_supp : (A * B).IsSupportedOn (S ∪ T) :=
      (hA.mono Finset.subset_union_left).mul (hB.mono Finset.subset_union_right)
    have hBA_supp : (B * A).IsSupportedOn (S ∪ T) :=
      (hB.mono Finset.subset_union_right).mul (hA.mono Finset.subset_union_left)
    rw [hAB_supp.apply_eq_zero hv hne, hBA_supp.apply_eq_zero hv hne]

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

private theorem isSupportedOn_onSite (j : Q) (K : Matrix F2 F2 ℂ) :
    (Qubit.onSite j K).IsSupportedOn {j} := by
  have heq : Qubit.onSite j K = Matrix.piKron fun i => if i ∈ ({j} : Finset Q) then K else 1 := by
    unfold Qubit.onSite
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [heq]
  exact Matrix.isSupportedOn_piKron_ite {j} fun _ => K

private theorem isSupportedOn_cnot (c t : Q) :
    (Clifford.cnot c t).IsSupportedOn {c, t} := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · have hvt : v ≠ t := fun h => hv (by simp [h])
    simp only [Clifford.cnot, Matrix.of_apply]
    refine ite_eq_right fun heq => hne ?_
    have hv' := congrFun heq v
    simpa [Function.update_of_ne hvt] using hv'
  · simp only [Clifford.cnot, Matrix.of_apply]
    have hiff : σ = Function.update τ t (τ t + τ c) ↔
        σ' = Function.update τ' t (τ' t + τ' c) := by
      simp only [funext_iff]
      refine forall_congr' fun v => ?_
      by_cases hvt : v = t
      · subst hvt
        simp [h1 v (by simp), h2 v (by simp), h2 c (by simp)]
      · by_cases hvc : v = c
        · subst hvc
          simp [Function.update_of_ne hvt, h1 v (by simp), h2 v (by simp)]
        · have hvout : v ∉ ({c, t} : Finset Q) := by simp [hvc, hvt]
          simp [Function.update_of_ne hvt, h3 v hvout, h4 v hvout]
    simp only [hiff]

private theorem isSupportedOn_cz (a b : Q) :
    (Clifford.cz a b).IsSupportedOn {a, b} := by
  refine ⟨fun σ τ ⟨v, _, hne⟩ => Matrix.diagonal_apply_ne _ (fun h => hne (congrFun h v)),
    fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  have hiff : σ = τ ↔ σ' = τ' := by
    refine ⟨fun h => funext fun v => ?_, fun h => funext fun v => ?_⟩
    · by_cases hv : v ∈ ({a, b} : Finset Q)
      · rw [← h1 v hv, ← h2 v hv, h]
      · exact h4 v hv
    · by_cases hv : v ∈ ({a, b} : Finset Q)
      · rw [h1 v hv, h2 v hv, h]
      · exact h3 v hv
  by_cases hst : σ = τ
  · have hst' : σ' = τ' := hiff.1 hst
    rw [hst, hst', Clifford.cz, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      h2 a (by simp), h2 b (by simp)]
  · have hst' : σ' ≠ τ' := mt hiff.2 hst
    rw [Clifford.cz, Matrix.diagonal_apply_ne _ hst, Matrix.diagonal_apply_ne _ hst']

/-- Every Pauli measurement projector `Pauli.measProj P b` is supported on `P.support`. -/
theorem Pauli.isSupportedOn_measProj (P : Pauli Q) (b : F2) :
    (Pauli.measProj P b).IsSupportedOn P.support := by
  have hsupp : (Pauli.signed b P).support = P.support := by
    simp [GenPauli.support_def, Pauli.toSymp_signed]
  have hP : (Pauli.toMatrix (Pauli.signed b P)).IsSupportedOn P.support :=
    hsupp ▸ Pauli.isSupportedOn_toMatrix (Pauli.signed b P)
  exact ((Matrix.isSupportedOn_one P.support).add hP).smul _

/-- Every elementary Clifford gate matrix `g.toMatrix` is supported on `g.support`. -/
theorem CliffordGate.isSupportedOn_toMatrix (g : CliffordGate Q) :
    g.toMatrix.IsSupportedOn g.support := by
  cases g with
  | H j => exact isSupportedOn_onSite j Qubit.hadamard
  | S j => exact isSupportedOn_onSite j (Qubit.rot (Real.pi / 4))
  | CNOT c t h => exact isSupportedOn_cnot c t
  | CZ a b h => exact isSupportedOn_cz a b
  | pauli P => exact Pauli.isSupportedOn_toMatrix P

/-- Elementary Clifford gates with disjoint supports have commuting matrices. -/
theorem cliffordGate_commute_of_disjoint {g₁ g₂ : CliffordGate Q}
    (h : Disjoint g₁.support g₂.support) :
    g₁.toMatrix * g₂.toMatrix = g₂.toMatrix * g₁.toMatrix :=
  g₁.isSupportedOn_toMatrix.commute_of_disjoint g₂.isSupportedOn_toMatrix h

/-- An elementary Clifford gate and a Pauli measurement projector with disjoint supports commute. -/
theorem cliffordGate_measProj_commute_of_disjoint {g : CliffordGate Q} {P : Pauli Q}
    (h : Disjoint g.support P.support) (b : F2) :
    g.toMatrix * Pauli.measProj P b = Pauli.measProj P b * g.toMatrix :=
  g.isSupportedOn_toMatrix.commute_of_disjoint (Pauli.isSupportedOn_measProj P b) h

/-- Two Pauli measurement projectors with disjoint supports commute. -/
theorem measProj_commute_of_disjoint {P₁ P₂ : Pauli Q}
    (h : Disjoint P₁.support P₂.support) (b₁ b₂ : F2) :
    Pauli.measProj P₁ b₁ * Pauli.measProj P₂ b₂ =
      Pauli.measProj P₂ b₂ * Pauli.measProj P₁ b₁ :=
  (Pauli.isSupportedOn_measProj P₁ b₁).commute_of_disjoint
    (Pauli.isSupportedOn_measProj P₂ b₂) h

end DisjointSupportCommutation

/-! ### `List.Perm` and `MomentEquiv` Invariance of `QICLean.Circuit` Semantics -/

section MomentQICSemantics

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Extend an equivalence `Fin m ≃ Fin n` by fixing `0` and shifting positive indices by `1`. -/
private def finSuccCongr {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 fun k => (e k).succ
  invFun := Fin.cases 0 fun k => (e.symm k).succ
  left_inv k := by
    refine Fin.cases rfl (fun k' => ?_) k
    simp
  right_inv k := by
    refine Fin.cases rfl (fun k' => ?_) k
    simp

/-- The `QICLean.Circuit` quantum channel of a flat circuit expressed directly as the sum of
`branchOp` conjugations over all measurement records. -/
theorem FlatCircuit.toQICCircuit_map_eq_sum_branchOp (c : FlatCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (c.toQICCircuit).map StabGate.ev ρ =
      ∑ r : Fin c.numMeas → F2, c.branchOp r * ρ * (c.branchOp r)ᴴ := by
  simp only [Circuit.map, Circuit.krausFamily, KrausFamily.map_apply]
  refine Fintype.sum_equiv c.readoutEquiv _ _ fun p => ?_
  rw [c.toQICCircuit_kraus_eq_branchOp p, c.readoutEquiv_apply p]

/-- Factorization of `FlatCircuit.branchOp` over circuit concatenation `c₁ ++ c₂`. -/
theorem FlatCircuit.branchOp_append (c₁ c₂ : FlatCircuit Q)
    (r : Fin (FlatCircuit.numMeas (c₁ ++ c₂)) → F2) :
    FlatCircuit.branchOp (c₁ ++ c₂) r =
      FlatCircuit.branchOp c₂
          (fun j : Fin c₂.numMeas =>
            r (Fin.cast (FlatCircuit.numMeas_append c₁ c₂).symm (Fin.natAdd c₁.numMeas j))) *
        FlatCircuit.branchOp c₁
          (fun i : Fin c₁.numMeas =>
            r (Fin.cast (FlatCircuit.numMeas_append c₁ c₂).symm (Fin.castAdd c₂.numMeas i))) := by
  induction c₁ with
  | nil =>
    simp only [List.nil_append, FlatCircuit.branchOp, Matrix.mul_one]
    congr 1
    funext j
    congr 1
    ext
    change j.val = 0 + j.val
    exact (Nat.zero_add _).symm
  | cons instr c₁ ih =>
    cases instr with
    | gate g =>
      change FlatCircuit.branchOp (c₁ ++ c₂) r * g.toMatrix = _
      rw [ih r, Matrix.mul_assoc]
      rfl
    | mpp P =>
      let r' : Fin (FlatCircuit.numMeas (c₁ ++ c₂)) → F2 := fun k => r k.succ
      change FlatCircuit.branchOp (c₁ ++ c₂) r' *
          Pauli.measProj P (r (0 : Fin (FlatCircuit.numMeas (c₁ ++ c₂) + 1))) = _
      rw [ih r', Matrix.mul_assoc]
      congr 1
      congr 1
      funext j
      change r (Fin.cast (FlatCircuit.numMeas_append c₁ c₂).symm
          (Fin.natAdd (FlatCircuit.numMeas c₁) j)).succ =
        r (Fin.cast (FlatCircuit.numMeas_append (.mpp P :: c₁) c₂).symm
          (Fin.natAdd (FlatCircuit.numMeas c₁ + 1) j))
      congr 1
      ext
      change FlatCircuit.numMeas c₁ + j.val + 1 = (FlatCircuit.numMeas c₁ + 1) + j.val
      omega

/-- **Core permutation branch-operator theorem**: permuting a conflict-free moment `m₁` into `m₂`
preserves every Kraus operator `branchOp` up to an explicit measurement-index bijection `σ`. -/
theorem moment_perm_exists_branchOp_eq {m₁ m₂ : Moment Q}
    (hdisj : m₁.IsDisjoint) (hperm : m₁.Perm m₂) :
    ∃ σ : Fin (FlatCircuit.numMeas m₁) ≃ Fin (FlatCircuit.numMeas m₂),
      ∀ r : Fin (FlatCircuit.numMeas m₁) → F2,
        FlatCircuit.branchOp m₁ r = FlatCircuit.branchOp m₂ (r ∘ σ.symm) := by
  induction hperm with
  | nil =>
    exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons a l₁ l₂ h ih =>
    have hl₁ : Moment.IsDisjoint l₁ := (Moment.isDisjoint_cons.1 hdisj).2
    obtain ⟨σ', hσ'⟩ := ih hl₁
    cases a with
    | gate g =>
      refine ⟨σ', fun r => ?_⟩
      change FlatCircuit.branchOp l₁ r * g.toMatrix =
        FlatCircuit.branchOp l₂ (r ∘ σ'.symm) * g.toMatrix
      rw [hσ' r]
      rfl
    | mpp P =>
      refine ⟨finSuccCongr σ', fun r => ?_⟩
      change FlatCircuit.branchOp l₁ (fun m => r m.succ) *
          Pauli.measProj P (r (0 : Fin (FlatCircuit.numMeas l₁ + 1))) =
        FlatCircuit.branchOp l₂ (fun m => (r ∘ (finSuccCongr σ').symm) m.succ) *
          Pauli.measProj P ((r ∘ (finSuccCongr σ').symm) (0 : Fin (FlatCircuit.numMeas l₂ + 1)))
      rw [hσ' (fun m => r m.succ)]
      rfl
  | @swap a b l =>
    have hba : Disjoint b.support a.support :=
      (Moment.isDisjoint_cons.1 hdisj).1 a List.mem_cons_self
    cases b with
    | gate g₁ =>
      cases a with
      | gate g₂ =>
        refine ⟨Equiv.refl _, fun r => ?_⟩
        change FlatCircuit.branchOp l r * g₂.toMatrix * g₁.toMatrix =
          FlatCircuit.branchOp l r * g₁.toMatrix * g₂.toMatrix
        rw [Matrix.mul_assoc, cliffordGate_commute_of_disjoint hba.symm, Matrix.mul_assoc]
      | mpp P =>
        refine ⟨Equiv.refl _, fun r => ?_⟩
        change FlatCircuit.branchOp l (fun m => r m.succ) *
            Pauli.measProj P (r (0 : Fin (FlatCircuit.numMeas l + 1))) * g₁.toMatrix =
          FlatCircuit.branchOp l (fun m => r m.succ) * g₁.toMatrix *
            Pauli.measProj P (r (0 : Fin (FlatCircuit.numMeas l + 1)))
        rw [Matrix.mul_assoc, ← cliffordGate_measProj_commute_of_disjoint hba _,
          Matrix.mul_assoc]
    | mpp P₁ =>
      cases a with
      | gate g₂ =>
        refine ⟨Equiv.refl _, fun r => ?_⟩
        change FlatCircuit.branchOp l (fun m => r m.succ) * g₂.toMatrix *
            Pauli.measProj P₁ (r (0 : Fin (FlatCircuit.numMeas l + 1))) =
          FlatCircuit.branchOp l (fun m => r m.succ) *
            Pauli.measProj P₁ (r (0 : Fin (FlatCircuit.numMeas l + 1))) * g₂.toMatrix
        rw [Matrix.mul_assoc, cliffordGate_measProj_commute_of_disjoint hba.symm _,
          Matrix.mul_assoc]
      | mpp P₂ =>
        let z0 : Fin (FlatCircuit.numMeas l + 1 + 1) := 0
        let z1 : Fin (FlatCircuit.numMeas l + 1 + 1) :=
          Fin.succ (0 : Fin (FlatCircuit.numMeas l + 1))
        let σ : Fin (FlatCircuit.numMeas l + 1 + 1) ≃ Fin (FlatCircuit.numMeas l + 1 + 1) :=
          Equiv.swap z0 z1
        refine ⟨σ, fun r => ?_⟩
        have hσ0 : σ.symm z0 = z1 := by
          change Equiv.swap z0 z1 z0 = z1
          exact Equiv.swap_apply_left z0 z1
        have hσ1 : σ.symm z1 = z0 := by
          change Equiv.swap z0 z1 z1 = z0
          exact Equiv.swap_apply_right z0 z1
        have hσss : ∀ m : Fin (FlatCircuit.numMeas l), σ.symm m.succ.succ = m.succ.succ := by
          intro m
          have hne0 : m.succ.succ ≠ z0 := by
            intro h; have hv := congrArg Fin.val h; simp [z0] at hv
          have hne1 : m.succ.succ ≠ z1 := by
            intro h; have hv := congrArg Fin.val h; simp [z1] at hv
          change Equiv.swap z0 z1 m.succ.succ = m.succ.succ
          exact Equiv.swap_apply_of_ne_of_ne hne0 hne1
        change FlatCircuit.branchOp l (fun m => r m.succ.succ) * Pauli.measProj P₂ (r z1) *
            Pauli.measProj P₁ (r z0) =
          FlatCircuit.branchOp l (fun m => r (σ.symm m.succ.succ)) *
            Pauli.measProj P₁ (r (σ.symm z1)) * Pauli.measProj P₂ (r (σ.symm z0))
        simp_rw [hσss, hσ0, hσ1]
        rw [Matrix.mul_assoc, measProj_commute_of_disjoint hba.symm (r z1) (r z0),
          Matrix.mul_assoc]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    have hl₂ : Moment.IsDisjoint l₂ := Moment.IsDisjoint.perm hdisj h₁₂
    obtain ⟨σ₁, hσ₁⟩ := ih₁ hdisj
    obtain ⟨σ₂, hσ₂⟩ := ih₂ hl₂
    refine ⟨σ₁.trans σ₂, fun r => ?_⟩
    rw [hσ₁ r, hσ₂ (r ∘ σ₁.symm)]
    rfl

/-- **Exact `List.Perm` invariance of `QICLean.Circuit` quantum channel**: permuting instructions
within a conflict-free moment leaves the compiled `QICLean.Circuit` channel identical. -/
theorem moment_perm_qicCircuit_map_eq {m₁ m₂ : Moment Q}
    (hdisj : m₁.IsDisjoint) (hperm : m₁.Perm m₂) :
    (m₁.toQICCircuit).map StabGate.ev = (m₂.toQICCircuit).map StabGate.ev := by
  obtain ⟨σ, hσ⟩ := moment_perm_exists_branchOp_eq hdisj hperm
  ext1 ρ
  rw [FlatCircuit.toQICCircuit_map_eq_sum_branchOp, FlatCircuit.toQICCircuit_map_eq_sum_branchOp]
  let e : (Fin (FlatCircuit.numMeas m₁) → F2) ≃ (Fin (FlatCircuit.numMeas m₂) → F2) :=
    Equiv.arrowCongr σ (Equiv.refl F2)
  refine Fintype.sum_equiv e _ _ fun r => ?_
  have he : e r = r ∘ σ.symm := rfl
  rw [he, hσ r]

/-- **Exact `List.Perm` invariance of `QICLean.Circuit` outcome probabilities**: permuting a
conflict-free moment preserves every measurement outcome probability up to a bijection `σ` of the
measurement indices. -/
theorem moment_perm_qicCircuit_outcomeProb_eq {m₁ m₂ : Moment Q}
    (hdisj : m₁.IsDisjoint) (hperm : m₁.Perm m₂) :
    ∃ σ : Fin m₁.numMeas ≃ Fin m₂.numMeas,
      ∀ (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Fin m₁.numMeas → F2),
        (m₁.toQICCircuit).outcomeProb StabGate.ev m₁.readout ρ r =
          (m₂.toQICCircuit).outcomeProb StabGate.ev m₂.readout ρ (r ∘ σ.symm) := by
  obtain ⟨σ, hσ⟩ := moment_perm_exists_branchOp_eq hdisj hperm
  refine ⟨σ, fun ρ r => ?_⟩
  rw [FlatCircuit.toQICCircuit_outcomeProb_eq_branchOp,
    FlatCircuit.toQICCircuit_outcomeProb_eq_branchOp, hσ r]

/-- Combine two index bijections across concatenated flat circuits. -/
private def finAppendEquiv {a₁ a₂ b₁ b₂ : ℕ} (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂) :
    Fin (a₁ + b₁) ≃ Fin (a₂ + b₂) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)

private theorem finAppendEquiv_symm_castAdd {a₁ a₂ b₁ b₂ : ℕ}
    (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂) (i : Fin a₂) :
    (finAppendEquiv e₁ e₂).symm (Fin.castAdd b₂ i) = Fin.castAdd b₁ (e₁.symm i) := by
  simp [finAppendEquiv, ← finSumFinEquiv_apply_left]

private theorem finAppendEquiv_symm_natAdd {a₁ a₂ b₁ b₂ : ℕ}
    (e₁ : Fin a₁ ≃ Fin a₂) (e₂ : Fin b₁ ≃ Fin b₂) (j : Fin b₂) :
    (finAppendEquiv e₁ e₂).symm (Fin.natAdd a₂ j) = Fin.natAdd a₁ (e₂.symm j) := by
  simp [finAppendEquiv, ← finSumFinEquiv_apply_right]

/-- Lifting `moment_perm_exists_branchOp_eq` to full `MomentCircuit`s under `MomentEquiv`. -/
theorem momentEquiv_exists_branchOp_eq {M₁ M₂ : MomentCircuit Q} (h : MomentEquiv M₁ M₂) :
    ∃ σ : Fin M₁.flatten.numMeas ≃ Fin M₂.flatten.numMeas,
      ∀ r : Fin M₁.flatten.numMeas → F2,
        M₁.flatten.branchOp r = M₂.flatten.branchOp (r ∘ σ.symm) := by
  rw [momentEquiv_iff_forall₂] at h
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons m₁ m₂ M₁ M₂ hm hM ih =>
    obtain ⟨σ₁, hσ₁⟩ := moment_perm_exists_branchOp_eq hm.1 hm.2.2
    obtain ⟨σ₂, hσ₂⟩ := ih
    let σ : Fin (FlatCircuit.numMeas (m₁ ++ MomentCircuit.flatten M₁)) ≃
        Fin (FlatCircuit.numMeas (m₂ ++ MomentCircuit.flatten M₂)) :=
      (finCongr (FlatCircuit.numMeas_append m₁ (MomentCircuit.flatten M₁))).trans
        ((finAppendEquiv σ₁ σ₂).trans
          (finCongr (FlatCircuit.numMeas_append m₂ (MomentCircuit.flatten M₂))).symm)
    refine ⟨σ, ?_⟩
    change ∀ r : Fin (FlatCircuit.numMeas (m₁ ++ MomentCircuit.flatten M₁)) → F2,
      FlatCircuit.branchOp (m₁ ++ MomentCircuit.flatten M₁) r =
        FlatCircuit.branchOp (m₂ ++ MomentCircuit.flatten M₂) (r ∘ σ.symm)
    intro r
    rw [FlatCircuit.branchOp_append m₁ (MomentCircuit.flatten M₁) r,
      FlatCircuit.branchOp_append m₂ (MomentCircuit.flatten M₂) (r ∘ σ.symm), hσ₁, hσ₂]
    congr 1
    · congr 1
      funext j
      change r (Fin.cast (FlatCircuit.numMeas_append m₁ (MomentCircuit.flatten M₁)).symm
          (Fin.natAdd (FlatCircuit.numMeas m₁) (σ₂.symm j))) =
        r (σ.symm (Fin.cast (FlatCircuit.numMeas_append m₂ (MomentCircuit.flatten M₂)).symm
          (Fin.natAdd (FlatCircuit.numMeas m₂) j)))
      congr 1
      have hsymm : σ.symm (Fin.cast (FlatCircuit.numMeas_append m₂ (MomentCircuit.flatten M₂)).symm
          (Fin.natAdd (FlatCircuit.numMeas m₂) j)) =
          Fin.cast (FlatCircuit.numMeas_append m₁ (MomentCircuit.flatten M₁)).symm
            ((finAppendEquiv σ₁ σ₂).symm (Fin.natAdd (FlatCircuit.numMeas m₂) j)) := by
        simp [σ]
      rw [hsymm, finAppendEquiv_symm_natAdd]
    · congr 1
      funext i
      change r (Fin.cast (FlatCircuit.numMeas_append m₁ (MomentCircuit.flatten M₁)).symm
          (Fin.castAdd (MomentCircuit.flatten M₁).numMeas (σ₁.symm i))) =
        r (σ.symm (Fin.cast (FlatCircuit.numMeas_append m₂ (MomentCircuit.flatten M₂)).symm
          (Fin.castAdd (MomentCircuit.flatten M₂).numMeas i)))
      congr 1
      have hsymm : σ.symm (Fin.cast (FlatCircuit.numMeas_append m₂ (MomentCircuit.flatten M₂)).symm
          (Fin.castAdd (MomentCircuit.flatten M₂).numMeas i)) =
          Fin.cast (FlatCircuit.numMeas_append m₁ (MomentCircuit.flatten M₁)).symm
            ((finAppendEquiv σ₁ σ₂).symm (Fin.castAdd (MomentCircuit.flatten M₂).numMeas i)) := by
        simp [σ]
      rw [hsymm, finAppendEquiv_symm_castAdd]

/-- **Moment-circuit `QICLean.Circuit` channel soundness**: moment-equivalent circuits have
identical `QICLean.Circuit` quantum channels. -/
theorem momentEquiv_qicCircuit_map_eq {M₁ M₂ : MomentCircuit Q} (h : MomentEquiv M₁ M₂) :
    (M₁.flatten.toQICCircuit).map StabGate.ev = (M₂.flatten.toQICCircuit).map StabGate.ev := by
  obtain ⟨σ, hσ⟩ := momentEquiv_exists_branchOp_eq h
  ext1 ρ
  rw [FlatCircuit.toQICCircuit_map_eq_sum_branchOp, FlatCircuit.toQICCircuit_map_eq_sum_branchOp]
  let e : (Fin M₁.flatten.numMeas → F2) ≃ (Fin M₂.flatten.numMeas → F2) :=
    Equiv.arrowCongr σ (Equiv.refl F2)
  refine Fintype.sum_equiv e _ _ fun r => ?_
  have he : e r = r ∘ σ.symm := rfl
  rw [he, hσ r]

/-- **Moment-circuit `QICLean.Circuit` outcome-probability soundness**: moment-equivalent circuits
have identical measurement outcome probabilities up to a within-moment measurement permutation. -/
theorem momentEquiv_qicCircuit_outcomeProb_eq {M₁ M₂ : MomentCircuit Q} (h : MomentEquiv M₁ M₂) :
    ∃ σ : Fin M₁.flatten.numMeas ≃ Fin M₂.flatten.numMeas,
      ∀ (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Fin M₁.flatten.numMeas → F2),
        (M₁.flatten.toQICCircuit).outcomeProb StabGate.ev M₁.flatten.readout ρ r =
          (M₂.flatten.toQICCircuit).outcomeProb StabGate.ev M₂.flatten.readout ρ (r ∘ σ.symm) := by
  obtain ⟨σ, hσ⟩ := momentEquiv_exists_branchOp_eq h
  refine ⟨σ, fun ρ r => ?_⟩
  rw [FlatCircuit.toQICCircuit_outcomeProb_eq_branchOp,
    FlatCircuit.toQICCircuit_outcomeProb_eq_branchOp, hσ r]

omit [DecidableEq Q] in
/-- `FlatCircuit.MeasHermitian` characterized as every `mpp` instruction being Hermitian. -/
theorem FlatCircuit.measHermitian_iff_forall_mem (c : FlatCircuit Q) :
    c.MeasHermitian ↔ ∀ P : Pauli Q, CircuitInstr.mpp P ∈ c → P.IsHermitian := by
  induction c with
  | nil => simp [FlatCircuit.MeasHermitian]
  | cons instr c ih =>
    cases instr with
    | gate g =>
      simp [FlatCircuit.MeasHermitian, ih]
    | mpp P₀ =>
      simp only [FlatCircuit.MeasHermitian, ih, List.mem_cons, CircuitInstr.mpp.injEq]
      constructor
      · rintro ⟨hP₀, hc⟩ P (rfl | hmem)
        · exact hP₀
        · exact hc P hmem
      · intro h
        exact ⟨h P₀ (Or.inl rfl), fun P hmem => h P (Or.inr hmem)⟩

omit [DecidableEq Q] in
theorem FlatCircuit.measHermitian_append_iff (c₁ c₂ : FlatCircuit Q) :
    FlatCircuit.MeasHermitian (c₁ ++ c₂) ↔ c₁.MeasHermitian ∧ c₂.MeasHermitian := by
  simp only [FlatCircuit.measHermitian_iff_forall_mem, List.mem_append]
  constructor
  · intro h
    exact ⟨fun P hP => h P (Or.inl hP), fun P hP => h P (Or.inr hP)⟩
  · rintro ⟨h₁, h₂⟩ P (hP | hP)
    · exact h₁ P hP
    · exact h₂ P hP

/-- Moment equivalence preserves the Hermitian-measurement property. -/
theorem momentEquiv_measHermitian_iff {M₁ M₂ : MomentCircuit Q} (h : MomentEquiv M₁ M₂) :
    M₁.flatten.MeasHermitian ↔ M₂.flatten.MeasHermitian := by
  rw [momentEquiv_iff_forall₂] at h
  induction h with
  | nil => rfl
  | @cons m₁ m₂ M₁ M₂ hm hM ih =>
    rw [MomentCircuit.flatten_cons, MomentCircuit.flatten_cons,
      FlatCircuit.measHermitian_append_iff, FlatCircuit.measHermitian_append_iff, ih]
    have hmem : FlatCircuit.MeasHermitian m₁ ↔ FlatCircuit.MeasHermitian m₂ := by
      simp only [FlatCircuit.measHermitian_iff_forall_mem]
      exact ⟨fun hP P hmem => hP P (hm.2.2.mem_iff.2 hmem),
        fun hP P hmem => hP P (hm.2.2.mem_iff.1 hmem)⟩
    rw [hmem]

/-- Moment-equivalent circuits with Hermitian measurements both compile to CPTP channels. -/
theorem momentEquiv_isKrausCPTP {M₁ M₂ : MomentCircuit Q} (h : MomentEquiv M₁ M₂)
    (hH : M₂.flatten.MeasHermitian) :
    IsKrausCPTP ((M₁.flatten.toQICCircuit).map StabGate.ev) :=
  FlatCircuit.toQICCircuit_isKrausCPTP M₁.flatten ((momentEquiv_measHermitian_iff h).2 hH)

end MomentQICSemantics

/-! ## Part 2: Abstract `Machine`, `Schedule`, `Trace`, `Compiles`, and `compilesB_sound` -/

/-- An abstract quantum hardware machine specification (`docs/definitions.md` §3.8):
physical qubit carriers `Q`, configurations `Conf`, primitive operations `Op`, decidable legality
`valid`, state transition `next`, emitted logical moment `emit`, and operation duration `dur`
(in nanoseconds). -/
structure Machine where
  /-- The finite type of physical qubit carriers. -/
  Q : Type
  /-- Fintype instance on physical qubits. -/
  [fintypeQ : Fintype Q]
  /-- Decidable equality on physical qubits. -/
  [decEqQ : DecidableEq Q]
  /-- Hardware configuration (e.g., trap coordinates and zones). -/
  Conf : Type
  /-- Primitive hardware control operation. -/
  Op : Type
  /-- Computable legality predicate for executing `op` in configuration `c`. -/
  valid : Conf → Op → Bool
  /-- Configuration transition function. -/
  next : Conf → Op → Conf
  /-- Logical circuit moment emitted by executing `op` in configuration `c`. -/
  emit : Conf → Op → Moment Q
  /-- Execution duration (in nanoseconds) of `op` in configuration `c`. -/
  dur : Conf → Op → ℕ

attribute [instance] Machine.fintypeQ Machine.decEqQ

/-- A hardware schedule on machine `M`: a finite list of primitive control operations. -/
abbrev Schedule (M : Machine) := List M.Op

/-- The execution trace produced by running a valid schedule on machine `M`. -/
structure Trace (M : Machine) where
  /-- Non-empty emitted circuit moments, in execution order. -/
  moments : MomentCircuit M.Q
  /-- Total elapsed execution time (in nanoseconds). -/
  totalDur : ℕ
  /-- Final machine configuration. -/
  finalConf : M.Conf

namespace Schedule

/-- Execute a schedule `σ` on machine `M` starting from configuration `c₀`. Returns `none` at the
first invalid operation; otherwise accumulates non-empty emitted moments (via `eraseEmpty`),
sums operation durations, and returns the final configuration. -/
def run (M : Machine) (c₀ : M.Conf) : Schedule M → Option (Trace M)
  | [] => some ⟨[], 0, c₀⟩
  | op :: ops =>
      if M.valid c₀ op then
        match run M (M.next c₀ op) ops with
        | none => none
        | some tr =>
            let m := M.emit c₀ op
            let ms := if m.isEmpty then tr.moments else m :: tr.moments
            some ⟨ms, M.dur c₀ op + tr.totalDur, tr.finalConf⟩
      else none

/-- Configuration reached immediately before step `k` along schedule `σ` from `c₀`. -/
def confAt (M : Machine) (c₀ : M.Conf) : Schedule M → ℕ → M.Conf
  | [], _ => c₀
  | _, 0 => c₀
  | op :: ops, k + 1 => confAt M (M.next c₀ op) ops k

/-- Raw list of all emitted moments (including empty ones) along schedule `σ`. -/
def rawMoments (M : Machine) (c₀ : M.Conf) : Schedule M → MomentCircuit M.Q
  | [] => []
  | op :: ops => M.emit c₀ op :: rawMoments M (M.next c₀ op) ops

/-- List of step durations (in nanoseconds) along schedule `σ`. -/
def stepDurs (M : Machine) (c₀ : M.Conf) : Schedule M → List ℕ
  | [] => []
  | op :: ops => M.dur c₀ op :: stepDurs M (M.next c₀ op) ops

@[simp] theorem length_stepDurs (M : Machine) (c₀ : M.Conf) (σ : Schedule M) :
    (stepDurs M c₀ σ).length = σ.length := by
  induction σ generalizing c₀ with
  | nil => rfl
  | cons op ops ih => simp [stepDurs, ih]

theorem getElem_stepDurs (M : Machine) (c₀ : M.Conf) (σ : Schedule M) (k : ℕ)
    (hk : k < σ.length) :
    (stepDurs M c₀ σ)[k]'(by rw [length_stepDurs]; exact hk) =
      M.dur (confAt M c₀ σ k) (σ[k]'hk) := by
  induction σ generalizing c₀ k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons op ops ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (M.next c₀ op) k (Nat.lt_of_succ_lt_succ hk)

/-- The non-empty moments recorded in a trace equal `(rawMoments M c₀ σ).eraseEmpty`. -/
theorem run_moments_eq_eraseEmpty (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hrun : σ.run M c₀ = some tr) :
    tr.moments = (rawMoments M c₀ σ).eraseEmpty := by
  induction σ generalizing c₀ tr with
  | nil =>
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    rfl
  | cons op ops ih =>
    unfold run at hrun
    cases hv : M.valid c₀ op with
    | false => simp [hv] at hrun
    | true =>
      simp only [hv, ↓reduceIte] at hrun
      cases hr : run M (M.next c₀ op) ops with
      | none => simp [hr] at hrun
      | some tr' =>
        simp only [hr, Option.some.injEq] at hrun
        subst hrun
        rw [rawMoments, MomentCircuit.eraseEmpty_cons, ih (M.next c₀ op) hr]

/-- **Total-time additive theorem**: the trace duration `tr.totalDur` equals the exact sum of the
operation durations along the schedule trajectory. -/
theorem run_totalDur_eq_sum (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hrun : σ.run M c₀ = some tr) :
    tr.totalDur = (stepDurs M c₀ σ).sum := by
  induction σ generalizing c₀ tr with
  | nil =>
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    rfl
  | cons op ops ih =>
    unfold run at hrun
    cases hv : M.valid c₀ op with
    | false => simp [hv] at hrun
    | true =>
      simp only [hv, ↓reduceIte] at hrun
      cases hr : run M (M.next c₀ op) ops with
      | none => simp [hr] at hrun
      | some tr' =>
        simp only [hr, Option.some.injEq] at hrun
        subst hrun
        simp only [stepDurs, List.sum_cons, ih (M.next c₀ op) hr]

/-- Total-time sum written as a `Fin σ.length` sum over step indices. -/
theorem run_totalDur_eq_fin_sum (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hrun : σ.run M c₀ = some tr) :
    tr.totalDur = ∑ k : Fin σ.length, M.dur (confAt M c₀ σ k.val) σ[k.val] := by
  rw [run_totalDur_eq_sum M c₀ σ hrun, List.sum_eq_foldl]
  have hfin : ∀ (l : List ℕ), l.foldl (· + ·) 0 = ∑ k : Fin l.length, l[k.val] := by
    intro l
    rw [← List.sum_eq_foldl, Fin.sum_univ_getElem]
  rw [hfin]
  refine Fintype.sum_equiv (finCongr (length_stepDurs M c₀ σ)) _ _ fun k => ?_
  simpa using getElem_stepDurs M c₀ σ k.val (by rw [← length_stepDurs M c₀ σ]; exact k.isLt)

/-- Total-time additive upper bound (`tr.totalDur ≤ ∑ dur`). -/
theorem run_totalDur_le_sum (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hrun : σ.run M c₀ = some tr) :
    tr.totalDur ≤ ∑ k : Fin σ.length, M.dur (confAt M c₀ σ k.val) σ[k.val] :=
  le_of_eq (run_totalDur_eq_fin_sum M c₀ σ hrun)

/-- **Step-wise legality theorem**: if `σ.run M c₀ = some tr`, then every step along the trajectory
satisfies `M.valid c op = true`. -/
theorem run_all_valid (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hrun : σ.run M c₀ = some tr) (k : Fin σ.length) :
    M.valid (confAt M c₀ σ k.val) σ[k.val] = true := by
  induction σ generalizing c₀ tr with
  | nil => exact Fin.elim0 k
  | cons op ops ih =>
    unfold run at hrun
    cases hv : M.valid c₀ op with
    | false => simp [hv] at hrun
    | true =>
      simp only [hv, ↓reduceIte] at hrun
      cases hr : run M (M.next c₀ op) ops with
      | none => simp [hr] at hrun
      | some tr' =>
        refine Fin.cases ?_ (fun k' => ?_) k
        · exact hv
        · exact ih (M.next c₀ op) hr k'

/-- If every valid operation of `M` emits a conflict-free moment, then every moment in any valid
execution trace is conflict-free. -/
theorem run_moments_isDisjoint (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hM : ∀ c op, M.valid c op = true → (M.emit c op).IsDisjoint)
    (hrun : σ.run M c₀ = some tr) :
    ∀ m ∈ tr.moments, m.IsDisjoint := by
  induction σ generalizing c₀ tr with
  | nil =>
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    intro m hm
    simp at hm
  | cons op ops ih =>
    unfold run at hrun
    cases hv : M.valid c₀ op with
    | false => simp [hv] at hrun
    | true =>
      simp only [hv, ↓reduceIte] at hrun
      cases hr : run M (M.next c₀ op) ops with
      | none => simp [hr] at hrun
      | some tr' =>
        simp only [hr, Option.some.injEq] at hrun
        subst hrun
        intro m hm
        dsimp only at hm
        split_ifs at hm with hempty
        · exact ih (M.next c₀ op) hr m hm
        · rcases List.mem_cons.1 hm with rfl | hm'
          · exact hM c₀ op hv
          · exact ih (M.next c₀ op) hr m hm'

/-- Start time (in ns) of step `k` along schedule `σ` from `c₀`. -/
def startTime (M : Machine) (c₀ : M.Conf) (σ : Schedule M) (k : ℕ) : ℕ :=
  ((stepDurs M c₀ σ).take k).sum

/-- End time (in ns) of step `k : Fin σ.length` along schedule `σ` from `c₀`. -/
def endTime (M : Machine) (c₀ : M.Conf) (σ : Schedule M) (k : Fin σ.length) : ℕ :=
  startTime M c₀ σ k.val + M.dur (confAt M c₀ σ k.val) σ[k.val]

theorem endTime_le_startTime_of_lt (M : Machine) (c₀ : M.Conf) (σ : Schedule M)
    {k₁ k₂ : Fin σ.length} (hlt : k₁ < k₂) :
    endTime M c₀ σ k₁ ≤ startTime M c₀ σ k₂.val := by
  have hk₁ : k₁.val < (stepDurs M c₀ σ).length := by
    rw [length_stepDurs]; exact k₁.isLt
  have h1 : endTime M c₀ σ k₁ = ((stepDurs M c₀ σ).take (k₁.val + 1)).sum := by
    unfold endTime startTime
    rw [List.take_add_one, List.getElem?_eq_getElem hk₁, Option.toList_some, List.sum_append,
      List.sum_singleton, getElem_stepDurs M c₀ σ k₁.val k₁.isLt]
  rw [h1]
  unfold startTime
  have hle : k₁.val + 1 ≤ k₂.val := hlt
  have hsplit : (stepDurs M c₀ σ).take k₂.val =
      (stepDurs M c₀ σ).take (k₁.val + 1) ++
        ((stepDurs M c₀ σ).take k₂.val).drop (k₁.val + 1) := by
    conv_lhs => rw [← List.take_append_drop (k₁.val + 1) ((stepDurs M c₀ σ).take k₂.val)]
    rw [List.take_take, Nat.min_eq_left hle]
  rw [hsplit, List.sum_append]
  exact Nat.le_add_right _ _

theorem endTime_le_totalDur (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hrun : σ.run M c₀ = some tr) (k : Fin σ.length) :
    endTime M c₀ σ k ≤ tr.totalDur := by
  rw [run_totalDur_eq_sum M c₀ σ hrun]
  have hk : k.val < (stepDurs M c₀ σ).length := by
    rw [length_stepDurs]; exact k.isLt
  have h1 : endTime M c₀ σ k = ((stepDurs M c₀ σ).take (k.val + 1)).sum := by
    unfold endTime startTime
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
      List.sum_singleton, getElem_stepDurs M c₀ σ k.val k.isLt]
  rw [h1]
  conv_rhs => rw [← List.take_append_drop (k.val + 1) (stepDurs M c₀ σ), List.sum_append]
  exact Nat.le_add_right _ _

/-- **Conflict time-separation theorem** (`docs/roadmap.md` Phase 3.2): on a machine whose valid
operations emit conflict-free moments, any two distinct emitted instructions whose supports overlap
execute in strictly separated time intervals (`endTime k₁ ≤ startTime k₂` or
`endTime k₂ ≤ startTime k₁`). -/
theorem conflict_time_separation (M : Machine) (c₀ : M.Conf) (σ : Schedule M) {tr : Trace M}
    (hM : ∀ c op, M.valid c op = true → (M.emit c op).IsDisjoint)
    (hrun : σ.run M c₀ = some tr)
    {k₁ k₂ : Fin σ.length}
    {i₁ : Fin (M.emit (confAt M c₀ σ k₁.val) σ[k₁.val]).length}
    {j₂ : Fin (M.emit (confAt M c₀ σ k₂.val) σ[k₂.val]).length}
    (hconf : ¬ Disjoint
      ((M.emit (confAt M c₀ σ k₁.val) σ[k₁.val])[i₁.val]).support
      ((M.emit (confAt M c₀ σ k₂.val) σ[k₂.val])[j₂.val]).support)
    (hne : k₁ ≠ k₂ ∨ (k₁ = k₂ ∧ i₁.val ≠ j₂.val)) :
    endTime M c₀ σ k₁ ≤ startTime M c₀ σ k₂.val ∨
      endTime M c₀ σ k₂ ≤ startTime M c₀ σ k₁.val := by
  have hk : k₁ ≠ k₂ := by
    rcases hne with hne | ⟨rfl, hij⟩
    · exact hne
    · exfalso
      have hdisj : (M.emit (confAt M c₀ σ k₁.val) σ[k₁.val]).IsDisjoint :=
        hM _ _ (run_all_valid M c₀ σ hrun k₁)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hconf (List.pairwise_iff_getElem.1 hdisj i₁.val j₂.val i₁.isLt j₂.isLt hlt)
      · exact hconf
          (List.pairwise_iff_getElem.1 hdisj j₂.val i₁.val j₂.isLt i₁.isLt hlt).symm
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · exact Or.inl (endTime_le_startTime_of_lt M c₀ σ hlt)
  · exact Or.inr (endTime_le_startTime_of_lt M c₀ σ hlt)

end Schedule

/-! ### Qubit Placement Maps (`mapEmbedding`, `CircuitInstr.map`, `Moment.map`) -/

section PlacementMap

/-- Embed a Pauli operator on logical qubits `L` into physical qubits `Q` along an injection
`e : L ↪ Q`, acting trivially outside the range of `e`. Computable for kernel evaluation. -/
def Pauli.mapEmbedding {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) (P : Pauli L) : Pauli Q where
  x q := ∑ l : L, if e l = q then P.x l else 0
  z q := ∑ l : L, if e l = q then P.z l else 0
  phase := P.phase

@[simp] theorem Pauli.mapEmbedding_x_apply {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) (P : Pauli L) (l : L) :
    (Pauli.mapEmbedding e P).x (e l) = P.x l := by
  change (∑ l' : L, if e l' = e l then P.x l' else 0) = P.x l
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hne
    simp [e.injective.ne hne]
  · intro h
    exact absurd (Finset.mem_univ l) h

@[simp] theorem Pauli.mapEmbedding_z_apply {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) (P : Pauli L) (l : L) :
    (Pauli.mapEmbedding e P).z (e l) = P.z l := by
  change (∑ l' : L, if e l' = e l then P.z l' else 0) = P.z l
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hne
    simp [e.injective.ne hne]
  · intro h
    exact absurd (Finset.mem_univ l) h

@[simp] theorem Pauli.mapEmbedding_refl {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Pauli Q) :
    Pauli.mapEmbedding (Function.Embedding.refl Q) P = P := by
  ext q
  · exact Pauli.mapEmbedding_x_apply (Function.Embedding.refl Q) P q
  · exact Pauli.mapEmbedding_z_apply (Function.Embedding.refl Q) P q
  · rfl

@[simp] theorem Pauli.mapEmbedding_X {L Q : Type*} [Fintype L] [DecidableEq L] [DecidableEq Q]
    (e : L ↪ Q) (l : L) :
    Pauli.mapEmbedding e (Pauli.X l) = Pauli.X (e l) := by
  ext q
  · simp only [Pauli.mapEmbedding, GenPauli.X_x]
    rw [Finset.sum_eq_single l]
    · by_cases hq : e l = q
      · subst hq; simp
      · simp [hq, Ne.symm hq]
    · intro l' _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ l) h
  · simp [Pauli.mapEmbedding]
  · rfl

@[simp] theorem Pauli.mapEmbedding_Z {L Q : Type*} [Fintype L] [DecidableEq L] [DecidableEq Q]
    (e : L ↪ Q) (l : L) :
    Pauli.mapEmbedding e (Pauli.Z l) = Pauli.Z (e l) := by
  ext q
  · simp [Pauli.mapEmbedding]
  · simp only [Pauli.mapEmbedding, GenPauli.Z_z]
    rw [Finset.sum_eq_single l]
    · by_cases hq : e l = q
      · subst hq; simp
      · simp [hq, Ne.symm hq]
    · intro l' _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ l) h
  · rfl

/-- Relabel the qubits of an elementary Clifford gate along an embedding `e : L ↪ Q`. -/
def CliffordGate.map {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) : CliffordGate L → CliffordGate Q
  | .H j => .H (e j)
  | .S j => .S (e j)
  | .CNOT c t h => .CNOT (e c) (e t) (e.injective.ne h)
  | .CZ a b h => .CZ (e a) (e b) (e.injective.ne h)
  | .pauli P => .pauli (Pauli.mapEmbedding e P)

@[simp] theorem CliffordGate.map_refl {Q : Type*} [Fintype Q] [DecidableEq Q]
    (g : CliffordGate Q) :
    g.map (Function.Embedding.refl Q) = g := by
  cases g <;> simp [CliffordGate.map]

/-- Relabel the qubits of a circuit instruction along an embedding `e : L ↪ Q`. -/
def CircuitInstr.map {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) : CircuitInstr L → CircuitInstr Q
  | .gate g => .gate (g.map e)
  | .mpp P => .mpp (Pauli.mapEmbedding e P)

@[simp] theorem CircuitInstr.map_refl {Q : Type*} [Fintype Q] [DecidableEq Q]
    (instr : CircuitInstr Q) :
    instr.map (Function.Embedding.refl Q) = instr := by
  cases instr <;> simp [CircuitInstr.map]

/-- Relabel all instructions in a moment along an embedding `e : L ↪ Q`. -/
def Moment.map {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) (m : Moment L) : Moment Q :=
  List.map (CircuitInstr.map e) m

@[simp] theorem Moment.map_refl {Q : Type*} [Fintype Q] [DecidableEq Q] (m : Moment Q) :
    Moment.map (Function.Embedding.refl Q) m = m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    simp only [Moment.map, List.map_cons, CircuitInstr.map_refl]
    exact congrArg (List.cons a) ih

/-- Relabel all moments in a moment circuit along an embedding `e : L ↪ Q`. -/
def MomentCircuit.map {L Q : Type*} [Fintype L] [DecidableEq Q]
    (e : L ↪ Q) (C : MomentCircuit L) : MomentCircuit Q :=
  List.map (Moment.map e) C

@[simp] theorem MomentCircuit.map_refl {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C : MomentCircuit Q) :
    MomentCircuit.map (Function.Embedding.refl Q) C = C := by
  induction C with
  | nil => rfl
  | cons m C ih =>
    simp only [MomentCircuit.map, List.map_cons, Moment.map_refl]
    exact congrArg (List.cons m) ih

end PlacementMap

/-! ### `Compiles`, `compilesB`, `compilesB_sound`, and Roadmap A2 Compilation Soundness -/

/-- **Compilation relation** (`docs/definitions.md` §3.8): schedule `σ` compiles logical moment
circuit `C` on machine `M` from initial configuration `c₀` under qubit placement `place : L ↪ M.Q`
if running `σ` succeeds with trace `tr` whose non-empty emitted moments are `MomentEquiv` to
`C.map place`. -/
def Compiles {L : Type*} [Fintype L] (M : Machine) (c₀ : M.Conf) (σ : Schedule M)
    (C : MomentCircuit L) (place : L ↪ M.Q) : Prop :=
  ∃ tr, σ.run M c₀ = some tr ∧ MomentEquiv tr.moments (MomentCircuit.map place C)

/-- Computable compilation checker: runs `σ` on `M` from `c₀` and verifies `momentEquivB` against
`C.map place`. -/
def compilesB {L : Type*} [Fintype L] (M : Machine) (c₀ : M.Conf) (σ : Schedule M)
    (C : MomentCircuit L) (place : L ↪ M.Q) : Bool :=
  match σ.run M c₀ with
  | none => false
  | some tr => momentEquivB tr.moments (MomentCircuit.map place C)

/-- **Soundness of the compilation checker**: if `compilesB` returns `true`, then `σ` legally
compiles `C` on `M` from `c₀` under placement `place`. -/
theorem compilesB_sound {L : Type*} [Fintype L] (M : Machine) (c₀ : M.Conf) (σ : Schedule M)
    (C : MomentCircuit L) (place : L ↪ M.Q)
    (h : compilesB M c₀ σ C place = true) :
    Compiles M c₀ σ C place := by
  unfold compilesB at h
  cases hrun : σ.run M c₀ with
  | none => simp [hrun] at h
  | some tr =>
    simp only [hrun] at h
    exact ⟨tr, hrun, momentEquivB_sound h⟩

namespace Compiles

/-- **Roadmap A2 Compilation Soundness (`Circuit.map`)**: if `Compiles M c₀ σ C place`, then
the `QICLean.Circuit` quantum channel of the compiled machine trace is identical to the
`QICLean.Circuit` quantum channel of `(C.map place).flatten`. -/
theorem qicCircuit_map_eq {L : Type*} [Fintype L]
    {M : Machine} {c₀ : M.Conf} {σ : Schedule M}
    {C : MomentCircuit L} {place : L ↪ M.Q}
    (h : Compiles M c₀ σ C place) :
    ∃ tr, σ.run M c₀ = some tr ∧
      (tr.moments.flatten.toQICCircuit).map StabGate.ev =
        ((MomentCircuit.map place C).flatten.toQICCircuit).map StabGate.ev := by
  obtain ⟨tr, hrun, heq⟩ := h
  exact ⟨tr, hrun, momentEquiv_qicCircuit_map_eq heq⟩

/-- Trace-explicit form of `Compiles.qicCircuit_map_eq`. -/
theorem qicCircuit_map_eq_of_run {L : Type*} [Fintype L]
    {M : Machine} {c₀ : M.Conf} {σ : Schedule M}
    {C : MomentCircuit L} {place : L ↪ M.Q}
    (h : Compiles M c₀ σ C place) {tr : Trace M} (hrun : σ.run M c₀ = some tr) :
    (tr.moments.flatten.toQICCircuit).map StabGate.ev =
      ((MomentCircuit.map place C).flatten.toQICCircuit).map StabGate.ev := by
  obtain ⟨tr', hrun', heq⟩ := h
  have htr : tr' = tr := Option.some.inj (hrun'.symm.trans hrun)
  subst htr
  exact momentEquiv_qicCircuit_map_eq heq

/-- **Roadmap A2 Compilation Soundness (`Circuit.outcomeProb`)**: if `Compiles M c₀ σ C place`,
then the `QICLean.Circuit` measurement outcome probabilities of the compiled machine trace match
those of `(C.map place).flatten` identically up to a within-moment measurement permutation. -/
theorem qicCircuit_outcomeProb_eq {L : Type*} [Fintype L]
    {M : Machine} {c₀ : M.Conf} {σ : Schedule M}
    {C : MomentCircuit L} {place : L ↪ M.Q}
    (h : Compiles M c₀ σ C place) :
    ∃ tr, σ.run M c₀ = some tr ∧
      ∃ π : Fin tr.moments.flatten.numMeas ≃ Fin (MomentCircuit.map place C).flatten.numMeas,
        ∀ (ρ : Matrix (M.Q → F2) (M.Q → F2) ℂ) (r : Fin tr.moments.flatten.numMeas → F2),
          (tr.moments.flatten.toQICCircuit).outcomeProb StabGate.ev
            tr.moments.flatten.readout ρ r =
          ((MomentCircuit.map place C).flatten.toQICCircuit).outcomeProb StabGate.ev
            (MomentCircuit.map place C).flatten.readout ρ (r ∘ π.symm) := by
  obtain ⟨tr, hrun, heq⟩ := h
  exact ⟨tr, hrun, momentEquiv_qicCircuit_outcomeProb_eq heq⟩

/-- Trace-explicit form of `Compiles.qicCircuit_outcomeProb_eq`. -/
theorem qicCircuit_outcomeProb_eq_of_run {L : Type*} [Fintype L]
    {M : Machine} {c₀ : M.Conf} {σ : Schedule M}
    {C : MomentCircuit L} {place : L ↪ M.Q}
    (h : Compiles M c₀ σ C place) {tr : Trace M} (hrun : σ.run M c₀ = some tr) :
    ∃ π : Fin tr.moments.flatten.numMeas ≃ Fin (MomentCircuit.map place C).flatten.numMeas,
      ∀ (ρ : Matrix (M.Q → F2) (M.Q → F2) ℂ) (r : Fin tr.moments.flatten.numMeas → F2),
        (tr.moments.flatten.toQICCircuit).outcomeProb StabGate.ev
          tr.moments.flatten.readout ρ r =
        ((MomentCircuit.map place C).flatten.toQICCircuit).outcomeProb StabGate.ev
          (MomentCircuit.map place C).flatten.readout ρ (r ∘ π.symm) := by
  obtain ⟨tr', hrun', heq⟩ := h
  have htr : tr' = tr := Option.some.inj (hrun'.symm.trans hrun)
  subst htr
  exact momentEquiv_qicCircuit_outcomeProb_eq heq

end Compiles

/-! ## Part 3: Concrete Neutral-Atom Machine (`AtomArray.Machine`) & Rydberg Bridge -/

namespace AtomArray

/-- Functional spatial zones of a zoned neutral-atom quantum processor
(Bluvstein et al., `2506.20661v1`). -/
inductive Zone where
  /-- Coherent long-term storage zone (shielded from Rydberg and readout beams). -/
  | storage
  /-- Global Rydberg entangling zone. -/
  | entangle
  /-- Fluorescence measurement / readout zone. -/
  | readout
  deriving DecidableEq, Repr

/-- Hardware geometry, zone assignment, and timing parameters (in nanoseconds) of a neutral-atom
array processor. -/
structure Params where
  /-- Squared Rydberg blockade gate radius `r_b^2`. -/
  rGate2 : ℤ
  /-- Squared safety separation radius `r_safe^2` for non-interacting pairs. -/
  rSafe2 : ℤ
  /-- Safety radius is at least blockade gate radius. -/
  hRad : rGate2 ≤ rSafe2 := by omega
  /-- Minimum separation `minSep` enforced during non-crossing AOD moves. -/
  minSep : ℤ
  /-- Spatial assignment of 2D coordinates to functional zones. -/
  zoneOf : Point → Zone :=
    fun p => if p.2 < 0 then .storage else if p.2 < 100 then .entangle else .readout
  /-- Minimum duration (in ns) of an AOD atom-shuttling move. -/
  tMove : ℕ
  /-- Duration (in ns) of a global Rydberg CZ pulse. -/
  tRydberg : ℕ
  /-- Duration (in ns) of a parallel targeted Raman single-qubit gate pulse. -/
  tRaman : ℕ
  /-- Duration (in ns) of a parallel fluorescence readout step. -/
  tMeasure : ℕ

/-- Physical configuration of a neutral-atom array on atoms `Q`: 2D trap positions and zones. -/
structure Conf (Q : Type) where
  /-- Current 2D integer trap coordinate of each atom. -/
  pos : Q → Point
  /-- Current functional zone of each atom. -/
  zone : Q → Zone

/-- Primitive control operations of the neutral-atom array machine. -/
inductive Op (Q : Type) where
  /-- Non-crossing AOD shuttling move updating atom coordinates to `newPos` over `ns` ns. -/
  | move (newPos : Q → Point) (ns : ℕ)
  /-- Global Rydberg entangling pulse executing parallel `CZ` gates on `pairs`. -/
  | rydberg (pairs : List (Q × Q))
  /-- Parallel targeted Raman single-qubit Clifford gates (`H`, `S`, or single-qubit Pauli). -/
  | raman (gates : List (CliffordGate Q))
  /-- Parallel Z-basis fluorescence readout on atoms `qs` in the readout zone. -/
  | measure (qs : List Q)
  /-- Idle wait of `ns` nanoseconds. -/
  | wait (ns : ℕ)

/-- Computable non-crossing order-preservation check for two moving atoms `(p₁ → p₂)` and
`(q₁ → q₂)` with minimum separation `minSep`: at least one coordinate axis preserves strict
separation `minSep` at both endpoints. -/
def nonCrossingPairB (minSep : ℤ) (p₁ p₂ q₁ q₂ : Point) : Bool :=
  (decide (p₁.1 + minSep ≤ q₁.1) && decide (p₂.1 + minSep ≤ q₂.1)) ||
  (decide (q₁.1 + minSep ≤ p₁.1) && decide (q₂.1 + minSep ≤ p₂.1)) ||
  (decide (p₁.2 + minSep ≤ q₁.2) && decide (p₂.2 + minSep ≤ q₂.2)) ||
  (decide (q₁.2 + minSep ≤ p₁.2) && decide (q₂.2 + minSep ≤ p₂.2))

/-- Computable check whether unordered pair `s(a, b)` occurs in `pairs`. -/
def inPairsB {Q : Type*} [DecidableEq Q] (pairs : List (Q × Q)) (a b : Q) : Bool :=
  pairs.any fun p =>
    (decide (p.1 = a) && decide (p.2 = b)) || (decide (p.1 = b) && decide (p.2 = a))

theorem inPairsB_eq_true {Q : Type*} [DecidableEq Q] (pairs : List (Q × Q)) (a b : Q) :
    inPairsB pairs a b = true ↔ s(a, b) ∈ (pairs.map fun p => s(p.1, p.2)).toFinset := by
  simp only [inPairsB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_toFinset, List.mem_map, Prod.exists, Sym2.eq_iff]

theorem inPairsB_eq_false {Q : Type*} [DecidableEq Q] (pairs : List (Q × Q)) (a b : Q) :
    inPairsB pairs a b = false ↔ s(a, b) ∉ (pairs.map fun p => s(p.1, p.2)).toFinset := by
  rw [← Bool.not_eq_true, inPairsB_eq_true]

/-- Computable single-qubit Raman gate filter (`H`, `S`, or weight-`≤ 1` Pauli). -/
def isSingleQubitRaman {Q : Type*} [Fintype Q] [DecidableEq Q] : CliffordGate Q → Bool
  | .H _ => true
  | .S _ => true
  | .pauli P => decide (P.weight ≤ 1)
  | .CNOT _ _ _ => false
  | .CZ _ _ _ => false

/-- Emit the parallel `CZ` moment for a Rydberg pair list (filtering out any degenerate diagonal
pair). -/
def emitRydberg {Q : Type*} [DecidableEq Q] (pairs : List (Q × Q)) : Moment Q :=
  pairs.filterMap fun p =>
    if h : p.1 ≠ p.2 then some (.gate (.CZ p.1 p.2 h)) else none

/-- Computable validity predicate for a global Rydberg pulse on `pairs` in configuration `c`:
all endpoints are distinct (pairwise disjoint non-diagonal pairs), all paired atoms lie in
`Zone.entangle` within `rGate2`, and every non-paired pair of distinct atoms in `Zone.entangle`
lies strictly outside `rSafe2`. -/
def validRydbergB {Q : Type} [Fintype Q] [DecidableEq Q]
    (params : Params) (c : Conf Q) (pairs : List (Q × Q)) : Bool :=
  nodupB (pairs.flatMap fun p => [p.1, p.2]) &&
  pairs.all (fun p =>
    decide (c.zone p.1 = .entangle) &&
    decide (c.zone p.2 = .entangle) &&
    decide (distSq (c.pos p.1) (c.pos p.2) ≤ params.rGate2)) &&
  decide (∀ a b : Q,
    a ≠ b → c.zone a = .entangle → c.zone b = .entangle →
    inPairsB pairs a b = false → params.rSafe2 < distSq (c.pos a) (c.pos b))

/-- The concrete zoned **Neutral-Atom Array Machine** (`AtomArray.Machine`). -/
def Machine (params : Params) (Q : Type) [Fintype Q] [DecidableEq Q] : _root_.Machine where
  Q := Q
  Conf := Conf Q
  Op := Op Q
  valid c op :=
    match op with
    | .move newPos ns =>
        decide (params.tMove ≤ ns) &&
        decide (∀ a b : Q, a ≠ b →
          nonCrossingPairB params.minSep (c.pos a) (newPos a) (c.pos b) (newPos b) = true)
    | .rydberg pairs => validRydbergB params c pairs
    | .raman gates =>
        gates.all isSingleQubitRaman && isDisjointB (gates.map CircuitInstr.gate)
    | .measure qs =>
        nodupB qs && qs.all fun q => decide (c.zone q = .readout)
    | .wait _ => true
  next c op :=
    match op with
    | .move newPos _ => ⟨newPos, fun q => params.zoneOf (newPos q)⟩
    | .rydberg _ => c
    | .raman _ => c
    | .measure _ => c
    | .wait _ => c
  emit _ op :=
    match op with
    | .move _ _ => []
    | .rydberg pairs => emitRydberg pairs
    | .raman gates => gates.map CircuitInstr.gate
    | .measure qs => qs.map fun q => CircuitInstr.mpp (Pauli.Z q)
    | .wait _ => []
  dur _ op :=
    match op with
    | .move _ ns => ns
    | .rydberg _ => params.tRydberg
    | .raman _ => params.tRaman
    | .measure _ => params.tMeasure
    | .wait ns => ns

section MachineTheorems

variable {params : Params} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Continuous AOD non-crossing theorem for valid moves**: if `AtomArray.Machine.valid c
(.move newPos ns) = true` with `0 ≤ params.minSep`, then during linear interpolation between
`c.pos` and `newPos` at every instant `t ∈ [0, 1]`, distinct atoms stay at squared Euclidean
distance at least `params.minSep ^ 2` (derived from `AtomArray.nonCrossing_linearInterp`). -/
theorem valid_move_nonCrossing {c : Conf Q} {newPos : Q → Point} {ns : ℕ}
    (hmin : 0 ≤ params.minSep)
    (hval : (Machine params Q).valid c (.move newPos ns) = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {a b : Q} (hab : a ≠ b) :
    (params.minSep : ℝ) ^ 2 ≤
      (((1 - t) * ((c.pos a).1 : ℝ) + t * ((newPos a).1 : ℝ)) -
        ((1 - t) * ((c.pos b).1 : ℝ) + t * ((newPos b).1 : ℝ))) ^ 2 +
      (((1 - t) * ((c.pos a).2 : ℝ) + t * ((newPos a).2 : ℝ)) -
        ((1 - t) * ((c.pos b).2 : ℝ) + t * ((newPos b).2 : ℝ))) ^ 2 := by
  simp only [Machine, Bool.and_eq_true, decide_eq_true_eq] at hval
  have hpair := hval.2 a b hab
  simp only [nonCrossingPairB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpair
  have hminR : (0 : ℝ) ≤ (params.minSep : ℝ) := by exact_mod_cast hmin
  have h1d : ∀ (u₁ u₂ v₁ v₂ : ℤ),
      u₁ + params.minSep ≤ v₁ → u₂ + params.minSep ≤ v₂ →
      (params.minSep : ℝ) ≤
        ((1 - t) * (v₁ : ℝ) + t * (v₂ : ℝ)) - ((1 - t) * (u₁ : ℝ) + t * (u₂ : ℝ)) := by
    intro u₁ u₂ v₁ v₂ hu hv
    let xs : Fin 2 → ℤ := fun i => if i = 0 then u₁ else v₁
    let xs' : Fin 2 → ℤ := fun i => if i = 0 then u₂ else v₂
    have hxs : HasMinSep params.minSep xs := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [xs]
    have hxs' : HasMinSep params.minSep xs' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [xs']
    have hstep := nonCrossing_linearInterp hxs hxs' ht0 ht1 (show (0 : Fin 2) < 1 by decide)
    have h0 : xs 0 = u₁ := rfl
    have h1 : xs 1 = v₁ := rfl
    have h0' : xs' 0 = u₂ := rfl
    have h1' : xs' 1 = v₂ := rfl
    rw [h0, h1, h0', h1'] at hstep
    linarith
  rcases hpair with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · have h := h1d _ _ _ _ h1 h2; nlinarith
  · have h := h1d _ _ _ _ h1 h2; nlinarith
  · have h := h1d _ _ _ _ h1 h2; nlinarith
  · have h := h1d _ _ _ _ h1 h2; nlinarith

/-- **2D crossed-AOD comb move validity**: any move of an `r × c` atom grid between row/column
combs satisfying `HasMinSep params.minSep` with duration `ns ≥ params.tMove` is valid on
`AtomArray.Machine` (Tan et al., `2306.03487v5`, Impl. 3 & 6). -/
theorem gridMove_valid {r c : ℕ} {xs xs' : Fin r → ℤ} {ys ys' : Fin c → ℤ}
    {z : Fin r × Fin c → Zone} {ns : ℕ} (hns : params.tMove ≤ ns)
    (hxs : HasMinSep params.minSep xs) (hxs' : HasMinSep params.minSep xs')
    (hys : HasMinSep params.minSep ys) (hys' : HasMinSep params.minSep ys') :
    (Machine params (Fin r × Fin c)).valid ⟨fun p => (xs p.1, ys p.2), z⟩
      (.move (fun p => (xs' p.1, ys' p.2)) ns) = true := by
  simp only [Machine, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hns, fun p q hpq => ?_⟩
  simp only [nonCrossingPairB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    rcases lt_or_gt_of_ne h2 with hlt | hlt
    · exact Or.inl (Or.inr ⟨hys p.2 q.2 hlt, hys' p.2 q.2 hlt⟩)
    · exact Or.inr ⟨hys q.2 p.2 hlt, hys' q.2 p.2 hlt⟩
  · rcases lt_or_gt_of_ne h1 with hlt | hlt
    · exact Or.inl (Or.inl (Or.inl ⟨hxs p.1 q.1 hlt, hxs' p.1 q.1 hlt⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hxs q.1 p.1 hlt, hxs' q.1 p.1 hlt⟩))

omit [Fintype Q] in
private theorem flatMap_pairs_nodup_props {pairs : List (Q × Q)}
    (hnodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup) :
    (∀ p ∈ pairs, p.1 ≠ p.2) ∧
    pairs.Pairwise (fun p₁ p₂ => Disjoint ({p₁.1, p₁.2} : Finset Q) ({p₂.1, p₂.2} : Finset Q)) := by
  induction pairs with
  | nil => exact ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap, Prod.exists, not_or, not_exists] at hnodup
    obtain ⟨⟨hpne, hp1⟩, hp2, hrest⟩ := hnodup
    obtain ⟨ihne, ihpw⟩ := ih hrest
    refine ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨fun q hq => ?_, ihpw⟩⟩
    · rcases List.mem_cons.1 hq with rfl | hq'
      · exact hpne
      · exact ihne q hq'
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
      · exact hp1 q.1 q.2 ⟨hq, Or.inl (h1.symm.trans h2)⟩
      · exact hp1 q.1 q.2 ⟨hq, Or.inr (Or.inl (h1.symm.trans h2))⟩
      · exact hp2 q.1 q.2 ⟨hq, Or.inl (h1.symm.trans h2)⟩
      · exact hp2 q.1 q.2 ⟨hq, Or.inr (Or.inl (h1.symm.trans h2))⟩

private theorem emitRydberg_isDisjoint {pairs : List (Q × Q)}
    (hnodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup) :
    (emitRydberg pairs).IsDisjoint := by
  induction pairs with
  | nil => exact Moment.isDisjoint_nil
  | cons p rest ih =>
    obtain ⟨hne, hpw⟩ := flatMap_pairs_nodup_props hnodup
    have hpne : p.1 ≠ p.2 := hne p List.mem_cons_self
    have hrest_nodup : (rest.flatMap fun q => [q.1, q.2]).Nodup := by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnodup
      exact hnodup.2.2
    have hemit : emitRydberg (p :: rest) =
        CircuitInstr.gate (CliffordGate.CZ p.1 p.2 hpne) :: emitRydberg rest := by
      unfold emitRydberg
      simp [hpne]
    rw [hemit, Moment.isDisjoint_cons]
    refine ⟨fun b hb => ?_, ih hrest_nodup⟩
    simp only [emitRydberg, List.mem_filterMap] at hb
    obtain ⟨q, hq, hbq⟩ := hb
    split_ifs at hbq with hqne
    injection hbq with hbq'
    subst hbq'
    exact (List.pairwise_cons.1 hpw).1 q hq

/-- **Conflict-separation theorem for `AtomArray.Machine`** (`docs/roadmap.md` Phase 3.2):
every valid primitive operation of `AtomArray.Machine` emits a conflict-free (`Moment.IsDisjoint`)
moment. -/
theorem Machine.emit_isDisjoint {c : Conf Q} {op : Op Q}
    (hval : (Machine params Q).valid c op = true) :
    ((Machine params Q).emit c op).IsDisjoint := by
  cases op with
  | move _ _ => exact Moment.isDisjoint_nil
  | rydberg pairs =>
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hval
    exact emitRydberg_isDisjoint (nodupB_sound hval.1.1)
  | raman gates =>
    simp only [Machine, Bool.and_eq_true] at hval
    exact isDisjointB_sound hval.2
  | measure qs =>
    simp only [Machine, Bool.and_eq_true] at hval
    have hnodup : qs.Nodup := nodupB_sound hval.1
    change Moment.IsDisjoint (qs.map fun q => CircuitInstr.mpp (Pauli.Z q))
    rw [Moment.IsDisjoint, List.pairwise_map]
    exact hnodup.imp fun {a b} hab => by
      simp [GenPauli.support_Z, hab]
  | wait _ => exact Moment.isDisjoint_nil

/-- Every operation of `AtomArray.Machine` emits only Hermitian Pauli measurements (so every valid
neutral-atom schedule compiles to a CPTP quantum channel in `QICLean`). -/
theorem Machine.emit_measHermitian (c : Conf Q) (op : Op Q) :
    FlatCircuit.MeasHermitian ((Machine params Q).emit c op) := by
  cases op with
  | move _ _ => trivial
  | rydberg pairs =>
    change FlatCircuit.MeasHermitian (emitRydberg pairs)
    rw [FlatCircuit.measHermitian_iff_forall_mem]
    intro P hP
    simp only [emitRydberg, List.mem_filterMap] at hP
    obtain ⟨q, _, hq⟩ := hP
    split_ifs at hq
    simp at hq
  | raman gates =>
    change FlatCircuit.MeasHermitian (gates.map CircuitInstr.gate)
    rw [FlatCircuit.measHermitian_iff_forall_mem]
    intro P hP
    simp at hP
  | measure qs =>
    change FlatCircuit.MeasHermitian (qs.map fun q => CircuitInstr.mpp (Pauli.Z q))
    rw [FlatCircuit.measHermitian_iff_forall_mem]
    intro P hP
    simp only [List.mem_map, CircuitInstr.mpp.injEq] at hP
    obtain ⟨q, _, rfl⟩ := hP
    exact Pauli.isHermitian_Z q
  | wait _ => trivial

/-- **Neutral-atom conflict time-separation**: along any valid schedule of `AtomArray.Machine`,
conflicting instructions execute in strictly separated time intervals. -/
theorem Machine.conflict_time_separation (c₀ : Conf Q) (σ : Schedule (Machine params Q))
    {tr : Trace (Machine params Q)} (hrun : σ.run (Machine params Q) c₀ = some tr)
    {k₁ k₂ : Fin σ.length}
    {i₁ : Fin ((Machine params Q).emit
        (Schedule.confAt (Machine params Q) c₀ σ k₁.val) σ[k₁.val]).length}
    {j₂ : Fin ((Machine params Q).emit
        (Schedule.confAt (Machine params Q) c₀ σ k₂.val) σ[k₂.val]).length}
    (hconf : ¬ Disjoint
      (((Machine params Q).emit
        (Schedule.confAt (Machine params Q) c₀ σ k₁.val) σ[k₁.val])[i₁.val]).support
      (((Machine params Q).emit
        (Schedule.confAt (Machine params Q) c₀ σ k₂.val) σ[k₂.val])[j₂.val]).support)
    (hne : k₁ ≠ k₂ ∨ (k₁ = k₂ ∧ i₁.val ≠ j₂.val)) :
    Schedule.endTime (Machine params Q) c₀ σ k₁ ≤
        Schedule.startTime (Machine params Q) c₀ σ k₂.val ∨
      Schedule.endTime (Machine params Q) c₀ σ k₂ ≤
        Schedule.startTime (Machine params Q) c₀ σ k₁.val :=
  Schedule.conflict_time_separation (Machine params Q) c₀ σ
    (fun _ _ hv => Machine.emit_isDisjoint hv) hrun hconf hne

/-! ### Bridging Valid `AtomArray.Machine` Rydberg Pulses to `RydbergConfig` and `toQICLayer` -/

omit [Fintype Q] in
private theorem pairs_nodup_sym2_props {pairs : List (Q × Q)}
    (hnodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup) :
    (∀ e ∈ (pairs.map fun p => s(p.1, p.2)).toFinset, ¬ e.IsDiag) ∧
    (∀ e₁ ∈ (pairs.map fun p => s(p.1, p.2)).toFinset,
      ∀ e₂ ∈ (pairs.map fun p => s(p.1, p.2)).toFinset,
        e₁ ≠ e₂ → ∀ q, ¬ (q ∈ e₁ ∧ q ∈ e₂)) := by
  obtain ⟨hne, hpw⟩ := flatMap_pairs_nodup_props hnodup
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne₁₂ q ⟨hq₁, hq₂⟩ => ?_⟩
  · simp only [List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact fun hd => hne p hp (Sym2.mk_isDiag_iff.1 hd)
  · simp only [List.mem_toFinset, List.mem_map] at he₁ he₂
    obtain ⟨p₁, hp₁, rfl⟩ := he₁
    obtain ⟨p₂, hp₂, rfl⟩ := he₂
    have hdisj : Disjoint ({p₁.1, p₁.2} : Finset Q) ({p₂.1, p₂.2} : Finset Q) := by
      have hp12 : p₁ ≠ p₂ := fun h => hne₁₂ (by rw [h])
      have hpw_mem : ∀ {l : List (Q × Q)},
          l.Pairwise (fun a b => Disjoint ({a.1, a.2} : Finset Q) ({b.1, b.2} : Finset Q)) →
          ∀ a ∈ l, ∀ b ∈ l, a ≠ b →
            Disjoint ({a.1, a.2} : Finset Q) ({b.1, b.2} : Finset Q) := by
        intro l hl
        induction hl with
        | nil => intro _ h; simp at h
        | cons h1 _ ih =>
          intro a ha b hb hab
          rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
          · exact absurd rfl hab
          · exact h1 b hb'
          · exact (h1 a ha').symm
          · exact ih a ha' b hb' hab
      exact hpw_mem hpw p₁ hp₁ p₂ hp₂ hp12
    have hq₁' : q ∈ ({p₁.1, p₁.2} : Finset Q) := by
      simpa [Sym2.mem_iff] using hq₁
    have hq₂' : q ∈ ({p₂.1, p₂.2} : Finset Q) := by
      simpa [Sym2.mem_iff] using hq₂
    exact Finset.disjoint_left.1 hdisj hq₁' hq₂'

omit [Fintype Q] in
private theorem emitRydberg_numMeas (pairs : List (Q × Q)) :
    FlatCircuit.numMeas (emitRydberg pairs) = 0 := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    unfold emitRydberg
    simp only [List.filterMap_cons]
    split_ifs
    · exact ih
    · exact ih

private theorem emitRydberg_branchOp_eq_noncommProd {pairs : List (Q × Q)}
    (hnodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (r : Fin (FlatCircuit.numMeas (emitRydberg pairs)) → F2) :
    FlatCircuit.branchOp (emitRydberg pairs) r =
      (pairs.map fun p => s(p.1, p.2)).toFinset.noncommProd czOfSym2
        (pairwise_commute_czOfSym2 _) := by
  induction pairs with
  | nil =>
    rfl
  | cons p rest ih =>
    obtain ⟨hne, hpw⟩ := flatMap_pairs_nodup_props hnodup
    have hpne : p.1 ≠ p.2 := hne p List.mem_cons_self
    have hrest_nodup : (rest.flatMap fun q => [q.1, q.2]).Nodup := by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnodup
      exact hnodup.2.2
    have hnotmem : s(p.1, p.2) ∉ (rest.map fun q => s(q.1, q.2)).toFinset := by
      simp only [List.mem_toFinset, List.mem_map]
      rintro ⟨q, hq, hqp⟩
      have hdisj := (List.pairwise_cons.1 hpw).1 q hq
      have hp1in : p.1 ∈ s(q.1, q.2) := hqp ▸ Sym2.mem_mk_left p.1 p.2
      have hp1q : p.1 ∈ ({q.1, q.2} : Finset Q) := by simpa [Sym2.mem_iff] using hp1in
      exact Finset.disjoint_left.1 hdisj (by simp) hp1q
    have hemit : emitRydberg (p :: rest) =
        CircuitInstr.gate (CliffordGate.CZ p.1 p.2 hpne) :: emitRydberg rest := by
      unfold emitRydberg
      simp [hpne]
    have hbranch : FlatCircuit.branchOp (emitRydberg (p :: rest)) r =
        FlatCircuit.branchOp (emitRydberg rest)
          (fun m => r (Fin.cast (by rw [hemit]; rfl) m)) * Clifford.cz p.1 p.2 := by
      have hcast : ∀ (m₁ m₂ : FlatCircuit Q) (h : m₁ = m₂) (r₁ : Fin m₁.numMeas → F2),
          FlatCircuit.branchOp m₁ r₁ =
            FlatCircuit.branchOp m₂ (fun m => r₁ (Fin.cast (by rw [h]) m)) := by
        rintro m _ rfl r₁; rfl
      rw [hcast _ _ hemit r]
      rfl
    rw [hbranch, ih hrest_nodup]
    have hset : ((p :: rest).map fun q => s(q.1, q.2)).toFinset =
        insert s(p.1, p.2) (rest.map fun q => s(q.1, q.2)).toFinset := by
      simp
    have hprod :
        ((p :: rest).map fun q => s(q.1, q.2)).toFinset.noncommProd czOfSym2
            (pairwise_commute_czOfSym2 _) =
          (insert s(p.1, p.2) (rest.map fun q => s(q.1, q.2)).toFinset).noncommProd czOfSym2
            (pairwise_commute_czOfSym2 _) :=
      Finset.noncommProd_congr hset (fun _ _ => rfl) _
    rw [hprod, Finset.noncommProd_insert_of_notMem _ _ _ _ hnotmem, czOfSym2_mk]
    have hcomm : Commute (czOfSym2 s(p.1, p.2))
        ((rest.map fun q => s(q.1, q.2)).toFinset.noncommProd czOfSym2
          (pairwise_commute_czOfSym2 _)) := by
      refine Finset.noncommProd_induction (p := fun M => Commute (czOfSym2 s(p.1, p.2)) M)
        _ _ _ (fun _ _ h₁ h₂ => h₁.mul_right h₂) (Commute.one_right _)
        (fun e _ => commute_czOfSym2 _ _)
    exact hcomm.eq.symm

/-- **Entangling-zone `RydbergConfig` extraction**: for ANY zoned configuration `c` in which
`(.rydberg pairs)` is valid on `AtomArray.Machine`, the atoms currently in `Zone.entangle` form a
genuine `AtomArray.RydbergConfig {q : Q // c.zone q = .entangle}`. -/
def valid_rydberg_yields_entangleConfig {c : Conf Q} {pairs : List (Q × Q)}
    (hval : (Machine params Q).valid c (.rydberg pairs) = true) :
    RydbergConfig {q : Q // c.zone q = .entangle} :=
  have hval' : nodupB (pairs.flatMap fun p => [p.1, p.2]) = true ∧
      (∀ p ∈ pairs, c.zone p.1 = .entangle ∧ c.zone p.2 = .entangle ∧
        distSq (c.pos p.1) (c.pos p.2) ≤ params.rGate2) ∧
      (∀ a b : Q, a ≠ b → c.zone a = .entangle → c.zone b = .entangle →
        inPairsB pairs a b = false → params.rSafe2 < distSq (c.pos a) (c.pos b)) := by
    simp only [Machine, validRydbergB, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hval
    exact ⟨hval.1.1, fun p hp => ⟨(hval.1.2 p hp).1.1, (hval.1.2 p hp).1.2, (hval.1.2 p hp).2⟩,
      hval.2⟩
  let pairSet : Finset (Sym2 {q : Q // c.zone q = .entangle}) :=
    (pairs.attach.map fun ⟨p, hp⟩ =>
      s(⟨p.1, (hval'.2.1 p hp).1⟩, ⟨p.2, (hval'.2.1 p hp).2.1⟩)).toFinset
  have hmem_iff : ∀ (a b : {q : Q // c.zone q = .entangle}),
      s(a, b) ∈ pairSet ↔ s(a.val, b.val) ∈ (pairs.map fun p => s(p.1, p.2)).toFinset := by
    intro a b
    simp only [pairSet, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Sym2.eq_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, h⟩
      exact ⟨(x, y), hxy, h⟩
    · rintro ⟨⟨x, y⟩, hxy, h⟩
      exact ⟨⟨(x, y), hxy⟩, h⟩
  have hsym := pairs_nodup_sym2_props (nodupB_sound hval'.1)
  { pos := fun q => c.pos q.val
    rGate2 := params.rGate2
    rSafe2 := params.rSafe2
    hRad := params.hRad
    pairs := pairSet
    no_diag := fun e he => by
      induction e using Sym2.ind with
      | _ a b =>
        intro hd
        have hab : a.val = b.val := congrArg Subtype.val (Sym2.mk_isDiag_iff.1 hd)
        exact hsym.1 s(a.val, b.val) ((hmem_iff a b).1 he) (Sym2.mk_isDiag_iff.2 hab)
    disjoint_pairs := fun e₁ he₁ e₂ he₂ hne q ⟨hq₁, hq₂⟩ => by
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hne' : s(a₁.val, b₁.val) ≠ s(a₂.val, b₂.val) := by
            intro heq
            apply hne
            rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.2 (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
            · exact Sym2.eq_iff.2 (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
          have hq₁' : q.val ∈ s(a₁.val, b₁.val) := by
            rcases Sym2.mem_iff.1 hq₁ with rfl | rfl <;> simp
          have hq₂' : q.val ∈ s(a₂.val, b₂.val) := by
            rcases Sym2.mem_iff.1 hq₂ with rfl | rfl <;> simp
          exact hsym.2 _ ((hmem_iff a₁ b₁).1 he₁) _ ((hmem_iff a₂ b₂).1 he₂) hne' q.val ⟨hq₁', hq₂'⟩
    gate_dist := fun a b hab => by
      have hab' := (hmem_iff a b).1 hab
      simp only [List.mem_toFinset, List.mem_map, Prod.exists, Sym2.eq_iff] at hab'
      obtain ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab'
      · exact (hval'.2.1 (a.val, b.val) hxy).2.2
      · rw [distSq_comm]
        exact (hval'.2.1 (b.val, a.val) hxy).2.2
    safe_dist := fun a b hab hnot => by
      have hnot' : inPairsB pairs a.val b.val = false :=
        (inPairsB_eq_false pairs a.val b.val).2 (mt (hmem_iff a b).2 hnot)
      exact hval'.2.2 a.val b.val (fun h => hab (Subtype.ext h)) a.property b.property hnot' }

/-- **Full-array Rydberg-to-`QICLean.Circuit` compilation bridge**: whenever `(.rydberg pairs)` is
valid on `AtomArray.Machine` in a configuration where all atoms lie in `Zone.entangle`, the pairs
form a genuine `cfg : AtomArray.RydbergConfig Q` whose parallel `QICLean` layer `cfg.toQICLayer`
has the exact same Kraus operator (`cfg.toMatrix`) and exact same `QICLean.Circuit` quantum channel
as the emitted moment `((Machine params Q).emit c (.rydberg pairs)).toQICCircuit`! -/
theorem valid_rydberg_yields_config {c : Conf Q} {pairs : List (Q × Q)}
    (hval : (Machine params Q).valid c (.rydberg pairs) = true)
    (hEnt : ∀ q : Q, c.zone q = .entangle) :
    ∃ cfg : RydbergConfig Q,
      cfg.pos = c.pos ∧
      cfg.pairs = (pairs.map fun p => s(p.1, p.2)).toFinset ∧
      (∀ (p : (FlatCircuit.toQICCircuit ((Machine params Q).emit c (.rydberg pairs))).Index)
         (i : cfg.toQICLayer.Index),
        (FlatCircuit.toQICCircuit ((Machine params Q).emit c (.rydberg pairs))).kraus
            StabGate.ev p =
          cfg.toQICLayer.kraus KrausGate.ev i) ∧
      ((FlatCircuit.toQICCircuit ((Machine params Q).emit c (.rydberg pairs))).map StabGate.ev =
        (Circuit.ofLayer cfg.toQICLayer).map KrausGate.ev) := by
  have hval' : nodupB (pairs.flatMap fun p => [p.1, p.2]) = true ∧
      (∀ p ∈ pairs, c.zone p.1 = .entangle ∧ c.zone p.2 = .entangle ∧
        distSq (c.pos p.1) (c.pos p.2) ≤ params.rGate2) ∧
      (∀ a b : Q, a ≠ b → c.zone a = .entangle → c.zone b = .entangle →
        inPairsB pairs a b = false → params.rSafe2 < distSq (c.pos a) (c.pos b)) := by
    simp only [Machine, validRydbergB, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hval
    exact ⟨hval.1.1, fun p hp => ⟨(hval.1.2 p hp).1.1, (hval.1.2 p hp).1.2, (hval.1.2 p hp).2⟩,
      hval.2⟩
  have hnodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup := nodupB_sound hval'.1
  have hsym := pairs_nodup_sym2_props hnodup
  let cfg : RydbergConfig Q :=
    { pos := c.pos
      rGate2 := params.rGate2
      rSafe2 := params.rSafe2
      hRad := params.hRad
      pairs := (pairs.map fun p => s(p.1, p.2)).toFinset
      no_diag := hsym.1
      disjoint_pairs := hsym.2
      gate_dist := fun a b hab => by
        simp only [List.mem_toFinset, List.mem_map, Prod.exists, Sym2.eq_iff] at hab
        obtain ⟨x, y, hxy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab
        · subst h1; subst h2
          exact (hval'.2.1 (x, y) hxy).2.2
        · subst h1; subst h2
          rw [distSq_comm]
          exact (hval'.2.1 (x, y) hxy).2.2
      safe_dist := fun a b hab hnot =>
        hval'.2.2 a b hab (hEnt a) (hEnt b) ((inPairsB_eq_false pairs a b).2 hnot) }
  have hkraus : ∀ p,
      (FlatCircuit.toQICCircuit ((Machine params Q).emit c (.rydberg pairs))).kraus StabGate.ev p =
        cfg.toMatrix := fun p => by
    rw [FlatCircuit.toQICCircuit_kraus_eq_branchOp]
    exact emitRydberg_branchOp_eq_noncommProd hnodup _
  refine ⟨cfg, rfl, rfl, fun p i => ?_, ?_⟩
  · rw [hkraus p, cfg.toQICLayer_kraus_eq_toMatrix i]
  · change (FlatCircuit.toQICCircuit (emitRydberg pairs)).map StabGate.ev =
      (Circuit.ofLayer cfg.toQICLayer).map KrausGate.ev
    ext1 ρ
    rw [FlatCircuit.toQICCircuit_map_eq_sum_branchOp, cfg.ofLayer_toQICLayer_map_eq]
    have hcard : FlatCircuit.numMeas (emitRydberg pairs) = 0 := emitRydberg_numMeas pairs
    have huniq : Unique (Fin (FlatCircuit.numMeas (emitRydberg pairs)) → F2) :=
      { default := fun m => Fin.elim0 (Fin.cast hcard m)
        uniq := fun r => funext fun m => Fin.elim0 (Fin.cast hcard m) }
    rw [Fintype.sum_unique]
    change FlatCircuit.branchOp (emitRydberg pairs) _ * ρ *
      (FlatCircuit.branchOp (emitRydberg pairs) _)ᴴ = _
    rw [emitRydberg_branchOp_eq_noncommProd hnodup]
    rfl

end MachineTheorems

end AtomArray

/-! ## Part 4: Certified 4-Atom Neutral-Atom Bell-Pair / Transversal CZ Schedule -/

section CertifiedBellSchedule

/-- Concrete hardware parameters for our 4-atom zoned neutral-atom demonstration:
blockade radius `r_b = 3` (`rGate2 = 9`), safety radius `r_safe = 8` (`rSafe2 = 64`),
minimum AOD separation `minSep = 2`, and realistic nanosecond gate/shuttling durations. -/
def bellParams : AtomArray.Params where
  rGate2 := 9
  rSafe2 := 64
  hRad := by omega
  minSep := 2
  zoneOf p := if p.2 < 0 then .storage else if p.2 < 100 then .entangle else .readout
  tMove := 200
  tRydberg := 100
  tRaman := 50
  tMeasure := 500

/-- Storage-zone atom coordinates (`y = -20`, wide spacing `≥ 10`). -/
def bellStoragePos : Fin 4 → AtomArray.Point
  | ⟨0, _⟩ => (0, -20)
  | ⟨1, _⟩ => (10, -20)
  | ⟨2, _⟩ => (30, -20)
  | ⟨3, _⟩ => (40, -20)

/-- Entangling-zone atom coordinates (`y = 0`): pairs `(0, 1)` and `(2, 3)` sit at distance `2`
(`distSq = 4 ≤ 9 = rGate2`), while inter-pair distances are `≥ 18` (`distSq ≥ 324 > 64 = rSafe2`).
-/
def bellEntanglePos : Fin 4 → AtomArray.Point
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (2, 0)
  | ⟨2, _⟩ => (20, 0)
  | ⟨3, _⟩ => (22, 0)

/-- Readout-zone atom coordinates (`y = 120`, wide spacing `≥ 10`). -/
def bellReadoutPos : Fin 4 → AtomArray.Point
  | ⟨0, _⟩ => (0, 120)
  | ⟨1, _⟩ => (10, 120)
  | ⟨2, _⟩ => (30, 120)
  | ⟨3, _⟩ => (40, 120)

/-- Initial 4-atom configuration in the storage zone. -/
def bellInitConf : AtomArray.Conf (Fin 4) where
  pos := bellStoragePos
  zone q := bellParams.zoneOf (bellStoragePos q)

/-- The 4-atom zoned neutral-atom machine instance. -/
abbrev bellMachine : Machine := AtomArray.Machine bellParams (Fin 4)

/-- Ideal 4-qubit layered moment circuit preparing two parallel Bell pairs `(0, 1)` and `(2, 3)`
via Hadamards + transversal `CZ` + target Hadamards, followed by parallel `Z`-basis readout. -/
def bellCircuit : MomentCircuit (Fin 4) :=
  [ [.gate (.H 0), .gate (.H 1), .gate (.H 2), .gate (.H 3)],
    [.gate (.CZ 0 1 (by decide)), .gate (.CZ 2 3 (by decide))],
    [.gate (.H 1), .gate (.H 3)],
    [.mpp (Pauli.Z 0), .mpp (Pauli.Z 1), .mpp (Pauli.Z 2), .mpp (Pauli.Z 3)] ]

/-- Concrete neutral-atom schedule compiling `bellCircuit` on `bellMachine`:
1. non-crossing AOD move from `storage` into `entangle`,
2. parallel Raman Hadamards (in reversed order `[3, 2, 1, 0]`!),
3. global Rydberg CZ pulse on pairs `[(2, 3), (0, 1)]` (reversed pair order!),
4. parallel target Raman Hadamards `[3, 1]` (reversed order!),
5. non-crossing AOD move from `entangle` into `readout`,
6. parallel Z-basis fluorescence readout `[3, 2, 1, 0]` (reversed order!). -/
def bellSchedule : Schedule bellMachine :=
  [ .move bellEntanglePos 200,
    .raman [.H 3, .H 2, .H 1, .H 0],
    .rydberg [(2, 3), (0, 1)],
    .raman [.H 3, .H 1],
    .move bellReadoutPos 200,
    .measure [3, 2, 1, 0] ]

/-- **Kernel-certified neutral-atom compilation**: `bellSchedule` legally compiles `bellCircuit`
on `bellMachine` from `bellInitConf`, proved purely by kernel reduction via `compilesB_sound`. -/
theorem bellSchedule_compiles :
    Compiles bellMachine bellInitConf bellSchedule bellCircuit (Function.Embedding.refl (Fin 4)) :=
  compilesB_sound bellMachine bellInitConf bellSchedule bellCircuit
    (Function.Embedding.refl (Fin 4)) rfl

/-- The compiled trace of `bellSchedule` runs cleanly and has exact total duration `1100` ns. -/
theorem bellSchedule_totalDur :
    ∃ tr, bellSchedule.run bellMachine bellInitConf = some tr ∧ tr.totalDur = 1100 := by
  obtain ⟨tr, hrun, _⟩ := bellSchedule_compiles
  refine ⟨tr, hrun, ?_⟩
  rw [Schedule.run_totalDur_eq_sum bellMachine bellInitConf bellSchedule hrun]
  rfl

/-- **Kernel-certified `QICLean.Circuit` channel soundness for `bellSchedule`**: the quantum
channel of the compiled neutral-atom schedule trace equals the ideal `bellCircuit` channel
identically, despite within-moment gate/readout reordering and interspersed AOD shuttling. -/
theorem bellSchedule_qicCircuit_map_eq :
    ∃ tr, bellSchedule.run bellMachine bellInitConf = some tr ∧
      (tr.moments.flatten.toQICCircuit).map StabGate.ev =
        (bellCircuit.flatten.toQICCircuit).map StabGate.ev := by
  obtain ⟨tr, hrun, hmap⟩ := bellSchedule_compiles.qicCircuit_map_eq
  have hmap' :
      (tr.moments.flatten.toQICCircuit).map StabGate.ev =
        ((MomentCircuit.map (Function.Embedding.refl (Fin 4)) bellCircuit).flatten.toQICCircuit).map
          StabGate.ev := hmap
  rw [MomentCircuit.map_refl] at hmap'
  exact ⟨tr, hrun, hmap'⟩

/-- **Kernel-certified `QICLean.Circuit` outcome-probability soundness for `bellSchedule`**:
every input density matrix `ρ` yields the exact same joint readout distribution on the compiled
neutral-atom schedule trace as on `bellCircuit`, up to a within-moment measurement permutation. -/
theorem bellSchedule_qicCircuit_outcomeProb_eq :
    ∃ tr, bellSchedule.run bellMachine bellInitConf = some tr ∧
      ∃ π : Fin tr.moments.flatten.numMeas ≃ Fin bellCircuit.flatten.numMeas,
        ∀ (ρ : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ) (r : Fin tr.moments.flatten.numMeas → F2),
          (tr.moments.flatten.toQICCircuit).outcomeProb StabGate.ev
            tr.moments.flatten.readout ρ r =
          (bellCircuit.flatten.toQICCircuit).outcomeProb StabGate.ev
            bellCircuit.flatten.readout ρ (r ∘ π.symm) := by
  obtain ⟨tr, hrun, hprob⟩ := bellSchedule_compiles.qicCircuit_outcomeProb_eq
  have hprob' :
      let C' := MomentCircuit.map (Function.Embedding.refl (Fin 4)) bellCircuit
      ∃ π : Fin tr.moments.flatten.numMeas ≃ Fin C'.flatten.numMeas,
        ∀ (ρ : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ) (r : Fin tr.moments.flatten.numMeas → F2),
          (tr.moments.flatten.toQICCircuit).outcomeProb StabGate.ev
            tr.moments.flatten.readout ρ r =
          (C'.flatten.toQICCircuit).outcomeProb StabGate.ev
            C'.flatten.readout ρ (r ∘ π.symm) := hprob
  dsimp only at hprob'
  rw [MomentCircuit.map_refl] at hprob'
  exact ⟨tr, hrun, hprob'⟩

/-- The compiled 4-atom neutral-atom Bell schedule defines a CPTP `QICLean` quantum channel. -/
theorem bellSchedule_isKrausCPTP :
    ∃ tr, bellSchedule.run bellMachine bellInitConf = some tr ∧
      IsKrausCPTP ((tr.moments.flatten.toQICCircuit).map StabGate.ev) := by
  obtain ⟨tr, hrun, heq⟩ := bellSchedule_compiles
  let ms : MomentCircuit (Fin 4) := tr.moments
  have heq' : MomentEquiv ms
      (MomentCircuit.map (Function.Embedding.refl (Fin 4)) bellCircuit) := heq
  rw [MomentCircuit.map_refl] at heq'
  have hH : bellCircuit.flatten.MeasHermitian :=
    ⟨Pauli.isHermitian_Z (0 : Fin 4), Pauli.isHermitian_Z (1 : Fin 4),
      Pauli.isHermitian_Z (2 : Fin 4), Pauli.isHermitian_Z (3 : Fin 4), trivial⟩
  exact ⟨tr, hrun, momentEquiv_isKrausCPTP heq' hH⟩

/-- The global Rydberg step of `bellSchedule` (step index `2`) yields a genuine
`AtomArray.RydbergConfig (Fin 4)` whose parallel `QICLean` layer `cfg.toQICLayer` matches the
emitted `CZ` moment identically. -/
theorem bellSchedule_rydberg_config :
    let c₂ := Schedule.confAt bellMachine bellInitConf bellSchedule 2
    ∃ cfg : AtomArray.RydbergConfig (Fin 4),
      cfg.pos = bellEntanglePos ∧
      cfg.pairs = {s((2 : Fin 4), 3), s((0 : Fin 4), 1)} ∧
      (FlatCircuit.toQICCircuit (bellMachine.emit c₂ (.rydberg [(2, 3), (0, 1)]))).map
          StabGate.ev =
        (Circuit.ofLayer cfg.toQICLayer).map KrausGate.ev := by
  obtain ⟨tr, hrun, _⟩ := bellSchedule_compiles
  have hval : bellMachine.valid (Schedule.confAt bellMachine bellInitConf bellSchedule 2)
      (.rydberg [(2, 3), (0, 1)]) = true :=
    Schedule.run_all_valid bellMachine bellInitConf bellSchedule hrun ⟨2, by decide⟩
  have hEnt : ∀ q : Fin 4,
      (Schedule.confAt bellMachine bellInitConf bellSchedule 2).zone q = .entangle := by
    decide
  obtain ⟨cfg, hpos, hpairs, _, hmap⟩ := AtomArray.valid_rydberg_yields_config hval hEnt
  refine ⟨cfg, ?_, ?_, hmap⟩
  · exact hpos
  · simpa [List.map, List.toFinset_cons] using hpairs

end CertifiedBellSchedule
