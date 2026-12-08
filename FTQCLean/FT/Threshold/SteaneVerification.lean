/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneZeroEncoder
import Mathlib.Tactic.DeriveFintype

/-!
# Verified Steane zero ancilla preparation

Gottesman, *Surviving as a Quantum Computer in a Classical World* (March 2026),
§13.1.2, Fig. 13.3, pp. 227–228.

Two independent physical encoders feed a candidate-control, verifier-target transversal
CNOT. The verifier is measured in Z. Perfect classical processing accepts a raw record in
the dual Hamming code. Branches are unnormalized. For two parallel attempts, classical
selection returns the wire label of the first accepted candidate.

The first two clocks prepare the wires and apply H or idle. Nine encoder CNOT clocks run in
parallel across the two blocks. Seven verification CNOTs run in sequence, followed by one
clock of verifier readout and candidate waits. An error matrix is inserted after the ideal
gate, after preparation or immediately before destructive measurement. Registers are qubits.
The native QICLean implementation is `Steane713.Ancilla.QIC.factory` in
`SteaneFactoryCircuit`. Its `factory_kraus` theorem identifies every circuit branch
with the unnormalized ket computed here.
-/

open Matrix Finset

namespace Steane713.Ancilla

abbrev Cell := F2 × F2
abbrev Joint := Wire → Cell
abbrev JointKet := Joint → ℂ

def config (x m : Word) : Joint := fun j => (x j, m j)

def product (a v : Ket) : JointKet := fun p => a (fun j => (p j).1) * v (fun j => (p j).2)

/-- A computational-basis slice retains the full candidate ket and the record amplitude. -/
def read (m : Word) (v : JointKet) : Ket := fun x => v (config x m)

/-- Basis action of one physical verifier CNOT. -/
def cx (p : Cell) : Cell := (p.1, p.2 + p.1)

@[simp] theorem cx_cx (p : Cell) : cx (cx p) = p := by
  rcases p with ⟨a,b⟩
  simp [cx, add_assoc, F2.add_self]

def flipAt (s : Finset Wire) (j : Wire) : Cell ≃ Cell :=
  if j ∈ s then ⟨cx, cx, cx_cx, cx_cx⟩ else Equiv.refl _

/-- Pull back a ket through the physical CNOTs on the listed, disjoint pairs. -/
def couple (s : Finset Wire) (v : JointKet) : JointKet := fun p => v (fun j => flipAt s j (p j))

private theorem couple_all (s : Finset Wire) (v : JointKet) :
    couple s (couple sᶜ v) = couple univ v := by
  funext p
  apply congrArg v
  funext j
  by_cases hj : j ∈ s <;> simp [flipAt, hj]

private theorem product_add (x m : Word) : zeroKet x * zeroKet (m + x) = zeroKet x * zeroKet m := by
  classical
  by_cases hx : x ∈ S
  · have hm : m + x ∈ S ↔ m ∈ S := S.add_mem_iff_left hx
    simp [zeroKet_apply, hx, hm]
  · simp [zeroKet_apply, hx]

theorem couple_ideal : couple univ (product zeroKet zeroKet) = product zeroKet zeroKet := by
  funext p
  simpa [couple, flipAt, product, cx, Pi.add_def] using
    product_add (fun j => (p j).1) (fun j => (p j).2)

private theorem read_product (a v : Ket) (m x : Word) :
    read m (couple univ (product a v)) x = a x * v (m + x) := by
  simp [read, couple, product, flipAt, cx, config, Pi.add_def]

/-- Acceptance still certifies the candidate if its encoder produced an arbitrary state. -/
theorem candidate_mem (v : Ket) {m : Word} (hm : m ∈ S) :
    read m (couple univ (product v zeroKet)) ∈ oneError := by
  apply mem_of_supported
  intro x hx
  rw [read_product]
  have h : m + x ∉ S := fun hh => hx ((S.add_mem_iff_right hm).mp hh)
  simp [zeroKet_apply, h]

/-- With a good candidate, even an arbitrary verifier input only reweights its support. -/
theorem verifier_mem (v : Ket) (m : Word) :
    read m (couple univ (product zeroKet v)) ∈ oneError := by
  apply mem_of_supported
  intro x hx
  rw [read_product]
  simp [zeroKet_apply, hx]

/-- An arbitrary two-qubit matrix acting on one candidate-verifier wire pair. -/
def pairAt (i : Wire) (F : Matrix Cell Cell ℂ) (v : JointKet) : JointKet :=
  fun p => ∑ u : Cell, F (p i) u * v (Function.update p i u)

private theorem couple_pairAt (s : Finset Wire) (i : Wire) (F : Matrix Cell Cell ℂ) (v : JointKet) :
    couple s (pairAt i F v) = pairAt i (F.submatrix (flipAt s i) (flipAt s i)) (couple s v) := by
  funext p
  change (∑ u : Cell, F (flipAt s i (p i)) u * v _) = _
  rw [pairAt, ← (flipAt s i).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Matrix.submatrix_apply, couple]
  congr 2
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

private def replaceBit (i : Wire) (a : F2) (f : F2 → ℂ) : Matrix Word Word ℂ :=
  of fun x y => if y = Function.update x i a then f (x i) else 0

private theorem replaceBit_local (i : Wire) (a : F2) (f : F2 → ℂ) :
    ManyBody.IsSupportedOn (replaceBit i a f) {i} := by
  constructor
  · rintro x y ⟨j, hj, hne⟩
    have hji : j ≠ i := by simpa using hj
    have h : y ≠ Function.update x i a := by
      intro hy
      exact hne (by simp [hy, Function.update_of_ne hji])
    simp [replaceBit, h]
  · intro x y x' y' hx hy hxy hxy'
    have test (u w : Word) (hw : ∀ j ∉ ({i} : Finset Wire), u j = w j) :
        w = Function.update u i a ↔ w i = a := by
      constructor
      · intro h; simp [h]
      · intro h; funext j
        by_cases hj : j = i
        · subst j; simpa using h
        · simp [Function.update_of_ne hj, hw j (by simpa using hj)]
    simp only [replaceBit, Matrix.of_apply, test _ _ hxy, test _ _ hxy',
      hx i (mem_singleton_self i), hy i (mem_singleton_self i)]

private theorem replaceBit_apply (i : Wire) (a : F2) (f : F2 → ℂ) (v : Ket) (x : Word) :
    (replaceBit i a f *ᵥ v) x = f (x i) * v (Function.update x i a) := by
  simp [replaceBit, Matrix.mulVec, dotProduct, ite_mul]

private theorem update_fst (x m : Word) (i : Wire) (u : Cell) :
    (fun j => (Function.update (config x m) i u j).1) = Function.update x i u.1 := by
  funext j
  by_cases h : j = i <;> simp [h, config, Function.update_of_ne]

private theorem update_snd (x m : Word) (i : Wire) (u : Cell) :
    (fun j => (Function.update (config x m) i u j).2) = Function.update m i u.2 := by
  funext j
  by_cases h : j = i <;> simp [h, config, Function.update_of_ne]

/-- Slicing an arbitrary two-wire fault on a product state induces one matrix on the
corresponding data wire. Its coefficients depend only on the fault, ancilla and record. -/
theorem read_pair_product (v : Ket) (i : Wire) (F : Matrix Cell Cell ℂ) (m : Word) :
    ∃ K : Matrix Word Word ℂ, ManyBody.IsSupportedOn K {i} ∧
      ∀ d : Ket, read m (pairAt i F (product d v)) = K *ᵥ d := by
  let A (u : Cell) := replaceBit i u.1 fun a => F (a, m i) u * v (Function.update m i u.2)
  refine ⟨∑ u, A u, ?_, ?_⟩
  · exact (ManyBody.supportedOperators (fun _ : Wire => F2) {i}).sum_mem fun u _ =>
      replaceBit_local i u.1 _
  · intro d
    rw [Matrix.sum_mulVec]
    funext x
    simp only [read, pairAt, product, Finset.sum_apply, update_fst, update_snd, A, replaceBit_apply]
    apply Finset.sum_congr rfl
    intro u _
    simp only [config]
    ring

/-- A sliced arbitrary pair fault on the ideal product is a sum of one-wire errors on
the candidate. This proof retains the actual complex entries of the faulty gate. -/
theorem pair_mem (i : Wire) (F : Matrix Cell Cell ℂ) (m : Word) :
    read m (pairAt i F (product zeroKet zeroKet)) ∈ oneError := by
  obtain ⟨K, hK, h⟩ := read_pair_product zeroKet i F m
  rw [h]
  exact local_mem hK

/-- In a CNOT clock the target is omitted from the six slot labels. The control labels the
two-wire gate, and the other five labels denote one-wire waits. -/
inductive EncoderLoc
  | prep (i : Wire)
  | hadamardOrWait (i : Wire)
  | cnotOrWait (step : Fin 9) (slot : Fin 6)
  deriving DecidableEq, Fintype

private def gate (n : Fin 9) : Wire × Wire := encoderGates[n.val]'n.isLt

def EncoderLoc.sites : EncoderLoc → Finset Wire
  | .prep i | .hadamardOrWait i => {i}
  | .cnotOrWait n k =>
    let (c,t) := gate n
    let j := t.succAbove k
    if j = c then {c,t} else {j}

/-- The full seven-wire matrix of a fault is restricted to its one or two physical wires. -/
def EncoderLoc.Error (l : EncoderLoc) := {M : Matrix Word Word ℂ // ManyBody.IsSupportedOn M
    l.sites}

/-- Insert the local deviation at its actual clock, retaining the ideal prefix and suffix. -/
noncomputable def damagedEncoder (l : EncoderLoc) (F : l.Error) : Ket :=
  match l with
  | .prep _ => cnotLayer encoderGates (hadamards *ᵥ (F.val.col 0))
  | .hadamardOrWait _ => cnotLayer encoderGates (F.val *ᵥ hadamards.col 0)
  | .cnotOrWait n _ =>
    let k := n.val + 1
    cnotLayer (encoderGates.drop k) (F.val *ᵥ cnotLayer (encoderGates.take k) (hadamards.col 0))

/-- Each verification clock has one CNOT and twelve idle wires. At the final clock the
candidate waits while the verifier is measured in Z. `true` denotes the verifier. -/
inductive CheckLoc
  | gate (step : Wire)
  | wait (step : Wire) (other : Fin 6) (verifier : Bool)
  | readOrWait (i : Wire) (verifier : Bool)
  deriving DecidableEq, Fintype

def CheckLoc.wire : CheckLoc → Wire
  | .gate i | .readOrWait i _ => i
  | .wait step other _ => step.succAbove other

/-- CNOTs strictly later than the error insertion. -/
def CheckLoc.later : CheckLoc → Finset Wire
  | .gate step | .wait step _ _ => univ.filter (step < ·)
  | .readOrWait _ _ => ∅

def CheckLoc.Error : CheckLoc → Type
  | .gate _ => Matrix Cell Cell ℂ
  | .wait .. | .readOrWait .. => Matrix F2 F2 ℂ

open Kronecker in
def CheckLoc.pairOp : (l : CheckLoc) → l.Error → Matrix Cell Cell ℂ
  | .gate _, F => F
  | .wait _ _ true, F | .readOrWait _ true, F => (1 : Matrix F2 F2 ℂ) ⊗ₖ F
  | .wait _ _ false, F | .readOrWait _ false, F => F ⊗ₖ (1 : Matrix F2 F2 ℂ)

inductive Location
  | encode (verifier : Bool) (l : EncoderLoc)
  | check (l : CheckLoc)
  deriving DecidableEq, Fintype

def Location.Error : Location → Type
  | .encode _ l => l.Error
  | .check l => l.Error

set_option maxRecDepth 100000 in
/-- The exact physical budget, counting unused-wire waits as locations. -/
theorem location_count : Fintype.card Location = 241 := by decide

def Location.arity : Location → ℕ
  | .encode _ l => l.sites.card
  | .check (.gate _) => 2
  | .check _ => 1

set_option maxRecDepth 100000 in
theorem arity_counts :
    (univ.filter (fun l : Location => l.arity = 2)).card = 25 ∧
    (univ.filter (fun l : Location => l.arity = 1)).card = 216 := by decide

/-- Perfect classical acceptance checks the four nonpivot bits of the inverse-encoded raw word. -/
def accepts (m : Word) : Bool := decide (∀ j ∉ pivots, before encoderGates m j = 0)

theorem accepts_iff (m : Word) : accepts m = true ↔ m ∈ S := by
  simp only [accepts, decide_eq_true_eq, before_mem]

/-- The raw candidate branch of an attempt with both physical encoders and all CNOTs ideal. -/
noncomputable def idealBranch (m : Word) : Ket :=
  let e := cnotLayer encoderGates (hadamards.col 0)
  read m (couple univ (product e e))

/-- Before any conditioning, the ideal record amplitude multiplies the normalized candidate.
In particular every record outside the dual code has zero amplitude. -/
theorem idealBranch_eq (m : Word) : idealBranch m = zeroKet m • zeroKet := by
  simp only [idealBranch, encoder_ideal, couple_ideal]
  funext x
  change zeroKet x * zeroKet m = zeroKet m * zeroKet x
  exact mul_comm ..

/-- The physical amplitudes before postselection: eight accepted records give the same
scaled candidate, and every rejected record has the zero ket. -/
theorem ideal_records (m : Word) :
    idealBranch m = if accepts m then scale • zeroKet else 0 := by
  classical
  rw [idealBranch_eq, zeroKet_apply]
  by_cases hm : m ∈ S <;> simp [accepts_iff, hm]

/-- Exactly one specified location can carry an arbitrary local branch operator, including
identity. The full raw measurement record is kept and all branch scalars are retained. -/
noncomputable def faultBranch (m : Word) : (l : Location) → l.Error → Ket
  | .encode false l, F => read m (couple univ
      (product (damagedEncoder l F) (cnotLayer encoderGates (hadamards.col 0))))
  | .encode true l, F => read m (couple univ
      (product (cnotLayer encoderGates (hadamards.col 0)) (damagedEncoder l F)))
  | .check l, F =>
    let e := cnotLayer encoderGates (hadamards.col 0)
    read m (couple l.later (pairAt l.wire (l.pairOp F) (couple l.laterᶜ (product e e))))

/-- Fixed accepted-record correctness for arbitrary one- or two-wire operators at all 241
locations. Acceptance is a test on the raw verifier measurement. No normalization by its
success probability is used. -/
theorem accepted_one_fault {m : Word} (hm : accepts m = true) (l : Location) (F : l.Error) :
    faultBranch m l F ∈ oneError := by
  cases l with
  | encode b l =>
    cases b
    · simpa only [faultBranch, encoder_ideal] using
        candidate_mem (damagedEncoder l F) ((accepts_iff m).mp hm)
    · simpa only [faultBranch, encoder_ideal] using verifier_mem (damagedEncoder l F) m
  | check l =>
    simp only [faultBranch, encoder_ideal, couple_pairAt, couple_all, couple_ideal]
    apply pair_mem

open Kronecker in
/-- The raw branch after an arbitrary one-qubit deviation on the measured register. -/
theorem read_target_op (i : Wire) (F : Matrix F2 F2 ℂ) (d v : Ket) (m : Word) :
    read m (pairAt i (1 ⊗ₖ F) (product d v)) =
      (∑ a, F (m i) a * v (Function.update m i a)) • d := by
  funext x
  simp only [read, pairAt, product, update_fst, update_snd,
    kroneckerMap_apply, config, Fintype.sum_prod_type, Matrix.one_apply, Pi.smul_apply,
    smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_mul]
  simp [mul_left_comm, mul_comm]

/-- A faulty final verifier readout changes the raw record amplitude and leaves the
candidate proportional to the intended zero ancilla, even on a rejected record. -/
theorem readout_amplitude (i : Wire) (F : Matrix F2 F2 ℂ) (m : Word) :
    faultBranch m (.check (.readOrWait i true)) F =
      (∑ a, F (m i) a * zeroKet (Function.update m i a)) • zeroKet := by
  have empty_couple (v : JointKet) : couple ∅ v = v := by funext p; simp [couple, flipAt]
  simp only [faultBranch, encoder_ideal, CheckLoc.later, compl_empty, couple_ideal, empty_couple]
  exact read_target_op i F zeroKet zeroKet m

/-- Allow the local error to act jointly with an environment. For a fixed output environment
index, each input index selects a local matrix block at the same physical location. Contracting
those blocks against the input amplitudes retains the candidate in the known-state error span. -/
theorem accepted_with_environment {I O : Type*} [Fintype I] {m : Word} (hm : accepts m = true)
    (l : Location) (F : O → I → l.Error) (η : I → ℂ) (o : O) :
    (∑ t, η t • faultBranch m l (F o t)) ∈ oneError :=
  oneError.sum_mem fun t _ => oneError.smul_mem _ (accepted_one_fault hm l (F o t))

/-- An attempt is ideal or has a branch operator at one specified location. -/
inductive Attempt
  | ideal
  | faulty (l : Location) (F : l.Error)

noncomputable def Attempt.output : Attempt → Word → Ket
  | .ideal, m => idealBranch m
  | .faulty l F, m => faultBranch m l F

private theorem Attempt.mem_of_accept (a : Attempt) {m : Word} (h : accepts m = true) :
    a.output m ∈ oneError := by
  cases a with
  | ideal => simpa [Attempt.output, ideal_records, h] using oneError.smul_mem scale zeroKet_mem
  | faulty l F => exact accepted_one_fault h l F

/-- The classical output wire label of two parallel attempts, with priority for the first.
Both physical candidates stay on the blocks on which they were prepared. -/
def firstAccepted (m₀ m₁ : Word) : Option Bool :=
  if accepts m₀ then some false else if accepts m₁ then some true else none

/-- On every nonzero joint branch of two disjoint simultaneous attempts with at most one
total fault, the first-success label selects a physical candidate in the one-error span.
The other block can be discarded. No data movement is part of this contract. -/
theorem two_attempts_first_success (a₀ a₁ : Attempt) (m₀ m₁ : Word)
    (hbudget : a₀ = .ideal ∨ a₁ = .ideal)
    (hne : product (a₀.output m₀) (a₁.output m₁) ≠ 0) :
    (firstAccepted m₀ m₁ = some false ∧ a₀.output m₀ ∈ oneError) ∨
    (firstAccepted m₀ m₁ = some true ∧ a₁.output m₁ ∈ oneError) := by
  by_cases h₀ : accepts m₀ = true
  · exact Or.inl ⟨by simp [firstAccepted, h₀], a₀.mem_of_accept h₀⟩
  by_cases h₁ : accepts m₁ = true
  · exact Or.inr ⟨by simp [firstAccepted, h₀, h₁], a₁.mem_of_accept h₁⟩
  exfalso
  apply hne
  rcases hbudget with rfl | rfl <;> funext p <;>
    simp [product, Attempt.output, ideal_records, h₀, h₁]

end Steane713.Ancilla
