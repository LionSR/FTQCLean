/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatContacts

/-!
# Arbitrary faults during the atom-array data contacts

Since each arm has a unique data partner, the contact circuit is block
diagonal in the sense of *support*. All gates either stay inside or stay
outside the union of the marked data wires and their incident tips. An
arbitrary joint matrix on that union may be inserted between every pair
of elementary gates. We collect all such matrices into a single supported
matrix at the output. This permits faults at sublayers of a routed CNOT.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat
  PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Contacts

noncomputable section

section Stability

variable {W : Type} [Fintype W] [DecidableEq W] {S : Finset W} {m l : FlatCircuit W}

/-- No elementary gate crosses the two parts. -/
def Closed (S : Finset W) (m : FlatCircuit W) : Prop :=
  ∀ i ∈ m, ∃ g : CliffordGate W, i = .gate g ∧
    (g.support ⊆ S ∨ Disjoint g.support S)

theorem Closed.append (h : Closed S m) (h' : Closed S l) : Closed S (m ++ l) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (h i) (h' i)

theorem Closed.layers {n : ℕ} {L : Fin n → FlatCircuit W} (h : ∀ i, Closed S (L i)) :
    Closed S (Cat.layers L) := by
  induction n with
  | zero => simp [Closed, Cat.layers]
  | succ n ih =>
    rw [layers_succ]
    exact (h 0).append (ih fun i => h i.succ)

theorem closed_hadamards (S : Finset W) (qs : List W) : Closed S (hadamards qs) := by
  intro i hi
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hi
  refine ⟨.H q, rfl, ?_⟩
  by_cases hq : q ∈ S <;> simp [CliffordGate.support, hq]

theorem closed_rydberg {ps : List (W × W)} (h : ∀ g ∈ ps, g.1 ∈ S ↔ g.2 ∈ S) :
    Closed S (emitRydberg ps) := by
  intro i hi
  obtain ⟨⟨a, b⟩, he, hi⟩ := List.mem_filterMap.mp hi
  by_cases hab : a = b
  · simp [hab] at hi
  have hs : a ∈ S ↔ b ∈ S := h _ he
  refine ⟨.CZ a b hab, ?_, ?_⟩
  · simpa [hab, eq_comm] using hi
  · by_cases hb : b ∈ S
    · left
      exact insert_subset (hs.mpr hb) (singleton_subset_iff.mpr hb)
    · right
      simp [CliffordGate.support, hb, hs]

theorem closed_controlled {ps : List (W × W)} (h : ∀ g ∈ ps, g.1 ∈ S ↔ g.2 ∈ S) :
    Closed S (controlled ps) :=
  ((closed_hadamards _ _).append (closed_rydberg h)).append (closed_hadamards _ _)

/-- An arbitrary operator at every cut, including the two endpoints.
No independence, unitarity, or Pauli restriction on these operators. -/
inductive Interleaved (S : Finset W) : FlatCircuit W → Quantum.Op W → Prop where
  | nil {N : Quantum.Op W} (hN : N.IsSupportedOn S) : Interleaved S [] N
  | gate {g : CliffordGate W} {m : FlatCircuit W} {U N : Quantum.Op W}
      (hN : N.IsSupportedOn S) (h : Interleaved S m U) :
      Interleaved S (.gate g :: m) (U * (g.toMatrix * N))

theorem Closed.ideal (h : Closed S m) : Interleaved S m (zeroOp m) := by
  induction m with
  | nil => exact .nil (Matrix.isSupportedOn_one S)
  | cons i m ih =>
    obtain ⟨g, rfl, _⟩ := h i List.mem_cons_self
    rw [zeroOp_gate]
    simpa only [Matrix.mul_one] using Interleaved.gate (g := g) (Matrix.isSupportedOn_one S)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem propagate {g : CliffordGate W} {N : Quantum.Op W}
    (h : g.support ⊆ S ∨ Disjoint g.support S) (hN : N.IsSupportedOn S) :
    ∃ M : Quantum.Op W, M.IsSupportedOn S ∧ g.toMatrix * N = M * g.toMatrix := by
  rcases h with hs | hd
  · have hg := g.isSupportedOn_toMatrix.mono hs
    refine ⟨_, (hg.mul hN).mul hg.conjTranspose, ?_⟩
    have hunit : g.toMatrixᴴ * g.toMatrix = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp g.toMatrix_mem_unitaryGroup
    rw [Matrix.mul_assoc, hunit, Matrix.mul_one]
  · exact ⟨N, hN, g.isSupportedOn_toMatrix.commute_of_disjoint hN hd⟩

/-- Pull out the faulty operator on the same set at the end of the circuit. -/
theorem Interleaved.collect {U : Quantum.Op W} (h : Interleaved S m U) (hm : Closed S m) :
    ∃ N : Quantum.Op W, N.IsSupportedOn S ∧ U = N * zeroOp m := by
  suffices aux : ∀ D : Quantum.Op W, D.IsSupportedOn S →
      ∃ N : Quantum.Op W, N.IsSupportedOn S ∧ U * D = N * zeroOp m by
    simpa using aux _ (Matrix.isSupportedOn_one S)
  induction h with
  | @nil N hN => exact fun D hD => ⟨_, hN.mul hD, (Matrix.mul_one _).symm⟩
  | @gate g m U N hN _ ih =>
    intro D hD
    obtain ⟨g', he, hg⟩ := hm _ List.mem_cons_self
    obtain rfl : g = g' := CircuitInstr.gate.inj he
    obtain ⟨N', hN', he⟩ := propagate hg (hN.mul hD)
    obtain ⟨M, hM, hpush⟩ := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi)) N' hN'
    exact ⟨M, hM, by rw [zeroOp_gate, Matrix.mul_assoc U, Matrix.mul_assoc _ N, he,
      ← Matrix.mul_assoc, hpush, Matrix.mul_assoc]⟩

end Stability

section Marking

variable {J K Q U V R : Type} {n nx nz : ℕ} {A : Matrix J Q F2} {B : Matrix K Q F2}
  {a : Ports A V} {b : Ports B V} {ok : Q → Prop}

/-- A tip is exposed precisely when it contacts a marked data wire. -/
def Affected (a : Ports A V) (ok : Q → Prop) (j : J) (i : V) : Prop :=
  ∃ q, A j q ≠ 0 ∧ a.arm j q = i ∧ ¬ ok q

theorem affected_arm (a : Ports A V) (ok : Q → Prop) {j : J} {q : Q} (h : A j q ≠ 0) :
    Affected a ok j (a.arm j q) ↔ ¬ ok q := by
  constructor
  · rintro ⟨q', hq', he, hf⟩
    exact a.inj j q' q hq' h he ▸ hf
  · exact fun hf => ⟨q, h, rfl, hf⟩

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype U] [Fintype V] [Fintype R]

/-- The union of the marked data wires with exactly their partner tips.
Flag and reference atoms are spectators during contacts. -/
def region (a : Ports A V) (b : Ports B V) (ok : Q → Prop) (R : Type) [Fintype R] :
    Finset (Wire Q (Tips J K V) R) :=
  open Classical in univ.filter fun w => match w with
    | .inl q => ¬ ok q
    | .inr (.inl (.inl j, i)) => Affected a ok j i
    | .inr (.inl (.inr k, i)) => Affected b ok k i
    | .inr (.inr _) => False

omit [Fintype U] in
@[simp] theorem mem_data (q : Q) :
    Sum.inl q ∈ region a b ok R ↔ ¬ ok q := by
  classical
  rw [region, mem_filter]
  exact and_iff_right (mem_univ _)

omit [Fintype U] in
@[simp] theorem mem_x (j : J) (v : V) :
    Sum.inr (Sum.inl (.inl j, v)) ∈ region a b ok R ↔ Affected a ok j v := by
  classical
  rw [region, mem_filter]
  exact and_iff_right (mem_univ _)

omit [Fintype U] in
@[simp] theorem mem_z (k : K) (v : V) :
    Sum.inr (Sum.inl (.inr k, v)) ∈ region a b ok R ↔ Affected b ok k v := by
  classical
  rw [region, mem_filter]
  exact and_iff_right (mem_univ _)

omit [Fintype U] in
@[simp] theorem flag_notMem (i : R) :
    Sum.inr (Sum.inr i) ∉ region a b ok R := by
  classical
  rw [region, mem_filter]
  exact fun h => h.2

variable [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq U]
  [DecidableEq V] [DecidableEq R]

omit [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq V] in
theorem closed_schedule (c : Ports Aᵀ (Fin n)) {e : J × V ↪ U} {S : Finset (Wire Q U R)}
    (h : ∀ j q, A j q ≠ 0 →
      (Sum.inr (Sum.inl (e (j, a.arm j q))) ∈ S ↔ Sum.inl q ∈ S)) (z : Bool) :
    Closed S (schedule a c e z R) := by
  refine Closed.layers (fun t => ?_)
  have hl : ∀ g ∈ links a c e R t, g.1 ∈ S ↔ g.2 ∈ S := by
    intro g hg
    obtain ⟨⟨⟨j,q⟩, hh, _⟩, _, rfl⟩ := List.mem_map.mp hg
    exact h j q hh
  cases z
  · exact closed_controlled hl
  · exact closed_rydberg hl

omit [Fintype U] [DecidableEq U] in
theorem closed_circuit (a : Ports A V) (b : Ports B V)
    (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz)) (ok : Q → Prop) :
    Closed (region a b ok R) (circuit a b cx cz R) := by
  refine Closed.append (closed_schedule cx (fun j q h => ?_) _)
    (closed_schedule cz (fun k q h => ?_) _)
  · change Sum.inr (Sum.inl (.inl j, a.arm j q)) ∈ region a b ok R ↔ _
    rw [mem_x, mem_data, affected_arm _ _ h]
  · change Sum.inr (Sum.inl (.inr k, b.arm k q)) ∈ region a b ok R ↔ _
    rw [mem_z, mem_data, affected_arm _ _ h]

end Marking

end

end AtomArray.Transport.Cat.Contacts
