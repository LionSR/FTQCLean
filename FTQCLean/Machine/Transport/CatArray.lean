/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatReadout
import FTQCLean.Machine.Transport.Scaling

/-!
# The complete atom-array round

Data atoms are present and count against capacity throughout preparation
of the joint check ancillas. We then contact all X checks, all Z checks,
apply the final Hadamards on all tips, and measure all ancillary atoms in a
single readout layer. All matchings include routing and return, with their
clock cost.

The matrix of every branch of this flat circuit is identified, including
the final ancillary state. Inserting supported faults in its preparation
and contact stages gives the branch analyzed in `CatReadout`.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Array

noncomputable section

section Spectators

variable {Q U : Type}

/-- Place an ancilla gate bank alongside the (Q)-register of idle data. -/
def liftPairs (Q : Type) (l : List (U × U)) : List ((Q ⊕ U) × (Q ⊕ U)) :=
  l.map fun e => (.inr e.1, .inr e.2)

theorem liftPairs_matching {l : List (U × U)}
    (h : (l.flatMap fun e => [e.1, e.2]).Nodup) :
    ((liftPairs Q l).flatMap fun e => [e.1, e.2]).Nodup := by
  have he : (liftPairs Q l).flatMap (fun e => [e.1, e.2]) =
      (l.flatMap fun e => [e.1, e.2]).map Sum.inr := by
    simp [liftPairs, List.flatMap_map, List.map_flatMap]
  rw [he]
  exact h.map Sum.inr_injective

/-- Freeze the data bits and look at the state of the factory. -/
def window (ψ : (Q ⊕ U → F2) → ℂ) (d : Q → F2) (u : U → F2) : ℂ :=
  ψ (Sum.elim d u)

variable [DecidableEq U] [DecidableEq Q]

theorem liftPairs_apply (l : List (U × U)) (d : Q → F2) (u : U → F2) :
    (liftPairs Q l).foldr cxMap (Sum.elim d u) = Sum.elim d (l.foldr cxMap u) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [liftPairs, List.map_cons, List.foldr_cons, ← liftPairs, ih, List.foldr_cons]
    funext q
    cases q <;> simp [cxMap]

variable [Fintype U] [Fintype Q]

theorem window_controlled {l : List (U × U)} (h : (l.flatMap fun e => [e.1, e.2]).Nodup)
    (ψ : (Q ⊕ U → F2) → ℂ) (d : Q → F2) :
    window (zeroOp (controlled (liftPairs Q l)) *ᵥ ψ) d =
      zeroOp (controlled l) *ᵥ window ψ d := by
  funext u
  rw [window, zeroOp_controlled (liftPairs_matching h), liftPairs_apply,
    zeroOp_controlled h, window]

private theorem hadamards_entry {l : List U} (h : l.Nodup) (d d' : Q → F2) (u u' : U → F2) :
    zeroOp (hadamards (l.map Sum.inr)) (Sum.elim d u) (Sum.elim d' u') =
      if d = d' then zeroOp (hadamards l) u u' else 0 := by
  rw [zeroOp_hadamards (h.map Sum.inr_injective), zeroOp_hadamards h, piKron_apply,
    piKron_apply, Fintype.prod_sum_type]
  have he : (∏ i, (1 : Matrix F2 F2 ℂ) (d i) (d' i)) = if d = d' then (1 : ℂ) else 0 := by
    change (piKron (fun _ : Q => (1 : Matrix F2 F2 ℂ))) d d' = _
    rw [piKron_one, Matrix.one_apply]
  simp only [List.mem_map, reduceCtorEq, and_false, exists_false, ↓reduceIte, Sum.inr.injEq,
    exists_eq_right, Sum.elim_inr]
  erw [he, ite_mul, one_mul, zero_mul]

theorem window_hadamards {l : List U} (h : l.Nodup)
    (ψ : (Q ⊕ U → F2) → ℂ) (d : Q → F2) :
    window (zeroOp (hadamards (l.map Sum.inr)) *ᵥ ψ) d =
      zeroOp (hadamards l) *ᵥ window ψ d := by
  funext u
  symm
  refine Fintype.sum_of_injective (Sum.elim d) (fun _ _ h =>
    funext fun i => congrFun h (.inr i)) _ _ ?_ ?_
  · intro y hy
    obtain ⟨d', u', rfl⟩ : ∃ d' u', y = Sum.elim d' u' :=
      ⟨fun q => y (.inl q), fun i => y (.inr i), by funext i; cases i <;> rfl⟩
    have hd : d ≠ d' := fun hd => hy ⟨u', by rw [hd]⟩
    simp only [hadamards_entry h, hd, ite_false, zero_mul]
  · intro v
    simp only [hadamards_entry h, ite_true, window]

theorem window_vacuum {s : ℕ} (ψ : (Q → F2) → ℂ) (d : Q → F2) :
    window ((initAncilla .inl 0 : Matrix (Q ⊕ W U s → F2) (Q → F2) ℂ) *ᵥ ψ) d =
      ψ d • (vacuum (V := U) (s := s)) := by
  funext x
  obtain ⟨u, z, rfl⟩ : ∃ u z, x = Sum.elim u z :=
    ⟨fun q => x (.inl q), fun i => x (.inr i), by funext i; cases i <;> rfl⟩
  rw [window, zero_wires Q U (Record U s), init_data, Pi.smul_apply, vacuum_apply]
  have h0 : (0 : W U s → F2) = Sum.elim (0 : U → F2) (0 : Record U s → F2) := by
    funext i; cases i <;> rfl
  rw [h0]
  have he : Sum.elim u z = Sum.elim (0 : U → F2) (0 : Record U s → F2) ↔ u = 0 ∧ z = 0 := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [he, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

/-- An arbitrary factory error acting as the identity on the added data. -/
def liftMatrix (Q : Type) [Fintype Q] [DecidableEq Q] (E : Quantum.Op U) :
    Quantum.Op (Q ⊕ U) :=
  Matrix.of fun x y => if (fun i => x (.inl i)) = (fun i => y (.inl i))
    then E (fun i => x (.inr i)) (fun i => y (.inr i)) else 0

theorem window_liftMatrix (E : Quantum.Op U) (ψ : (Q ⊕ U → F2) → ℂ) (d : Q → F2) :
    window (liftMatrix Q E *ᵥ ψ) d = E *ᵥ window ψ d := by
  funext u
  symm
  refine Fintype.sum_of_injective (Sum.elim d) (fun _ _ h =>
    funext fun i => congrFun h (.inr i)) _ _ ?_ ?_
  · intro y hy
    obtain ⟨d', u', rfl⟩ : ∃ d' u', y = Sum.elim d' u' :=
      ⟨fun q => y (.inl q), fun i => y (.inr i), by funext i; cases i <;> rfl⟩
    have hd : d ≠ d' := fun hd => hy ⟨u', by rw [hd]⟩
    simp [liftMatrix, hd]
  · intro v
    simp [liftMatrix, window]

omit [DecidableEq U] in
theorem liftMatrix_one :
    liftMatrix Q (1 : Quantum.Op U) = 1 := by
  classical
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  funext x
  obtain ⟨d, u, rfl⟩ : ∃ d u, x = Sum.elim d u :=
    ⟨fun q => x (.inl q), fun i => x (.inr i), by funext i; cases i <;> rfl⟩
  rw [Matrix.one_mulVec]
  change window (liftMatrix Q (1 : Quantum.Op U) *ᵥ ψ) d u = _
  rw [window_liftMatrix, Matrix.one_mulVec, window]

theorem window_cascade {n : ℕ} (L : Fin n → FlatCircuit U)
    (L' : Fin n → FlatCircuit (Q ⊕ U)) (E : Fin n → Quantum.Op U)
    (d : Q → F2) (ψ : (Q ⊕ U → F2) → ℂ) (φ : (U → F2) → ℂ) (c : ℂ)
    (h : ∀ j v, window (zeroOp (L' j) *ᵥ v) d = zeroOp (L j) *ᵥ window v d)
    (hψ : window ψ d = c • φ) :
    window (cascade L' (fun j => liftMatrix Q (E j)) ψ) d =
      c • cascade L E φ := by
  unfold cascade
  generalize List.ofFn (fun j : Fin n => j) = l
  induction l generalizing ψ φ with
  | nil => exact hψ
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    rw [window_liftMatrix, h, hψ, Matrix.mulVec_smul, Matrix.mulVec_smul]

end Spectators

section Factory

variable {Q U : Type} {s : ℕ} [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U]
  (p : Fin (s + 1) → Perm U) (τ : Perm (Fin s))

def bellLayer (Q U : Type) [Fintype U] [DecidableEq Q] [DecidableEq U] (s : ℕ) :
    FlatCircuit (Q ⊕ W U s) :=
  hadamards ((xSites U U (Fin s × U)).map Sum.inr) ++ controlled (liftPairs Q bell)

def matching : Fin (s + 1) → List (W U s × W U s) :=
  Fin.snoc (α := fun _ => List (W U s × W U s))
    (comparePairs p τ) (closePairs p)

def compare (Q : Type) [DecidableEq Q] (j : Fin (s + 1)) : FlatCircuit (Q ⊕ W U s) :=
  controlled (liftPairs Q (matching p τ j))

def prepare (Q : Type) [DecidableEq Q] : FlatCircuit (Q ⊕ W U s) :=
  bellLayer Q U s ++ layers (compare p τ Q)

omit [Fintype Q] [DecidableEq Q] [DecidableEq U] in
theorem disjoint (hτ : ∀ j, τ j ≠ j) (j : Fin (s + 1)) :
    ((matching p τ j).flatMap fun e => [e.1,e.2]).Nodup := by
  cases j using Fin.lastCases with
  | cast j => rw [matching, Fin.snoc_castSucc]; exact compare_matching p τ hτ j
  | last => rw [matching, Fin.snoc_last]; exact close_matching p

omit [Fintype Q] [DecidableEq Q] in
theorem pulse_eq (j : Fin (s + 1)) : pulse p τ j = controlled (matching p τ j) := by
  cases j using Fin.lastCases <;> simp [pulse, matching]

omit [Fintype Q] in
theorem numMeas_prepare : (prepare p τ Q).numMeas = 0 := by
  rw [prepare, FlatCircuit.numMeas_append, bellLayer, FlatCircuit.numMeas_append,
    numMeas_hadamards, numMeas_controlled,
    numMeas_layers (compare p τ Q) (fun _ => numMeas_controlled _)]

/-- Initialization on the larger array and a supported matrix at every
factory cut, without any operation on the idle data register. -/
def prepareNoisy (E : Faults U s) (ψ : (Q → F2) → ℂ) :=
  cascade (compare p τ Q) (fun j => liftMatrix Q (E.step j))
    (liftMatrix Q E.init *ᵥ (zeroOp (bellLayer Q U s) *ᵥ (initAncilla .inl 0 *ᵥ ψ)))

theorem prepareNoisy_id (ψ : (Q → F2) → ℂ) :
    prepareNoisy p τ ⟨1, fun _ => 1⟩ ψ =
      zeroOp (prepare p τ Q) *ᵥ (initAncilla .inl 0 *ᵥ ψ) := by
  simp only [prepareNoisy, liftMatrix_one, Matrix.one_mulVec, cascade_id, prepare,
    zeroOp_append, ← Matrix.mulVec_mulVec]

theorem prepareNoisy_eq (hτ : ∀ j, τ j ≠ j) (E : Faults U s) (ψ : (Q → F2) → ℂ) :
    prepareNoisy p τ E ψ = Contacts.input (noisy p τ E) ψ := by
  funext x
  obtain ⟨d, u, z, rfl⟩ := wires_cases x
  have h0 : window (liftMatrix Q E.init *ᵥ (zeroOp (bellLayer Q U s) *ᵥ
      (initAncilla .inl 0 *ᵥ ψ))) d = ψ d • (E.init *ᵥ (zeroOp start *ᵥ vacuum)) := by
    rw [window_liftMatrix, bellLayer, zeroOp_append, ← Matrix.mulVec_mulVec,
      window_controlled bell_matching, window_hadamards xSites_nodup, window_vacuum,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, start, zeroOp_append,
      ← Matrix.mulVec_mulVec]
  have he := window_cascade (pulse p τ) (compare p τ Q) E.step d _ _ _ (fun j v => by
    rw [compare, window_controlled (disjoint p τ hτ j), pulse_eq]) h0
  have hh := congrFun he (Sum.elim u z)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm] at hh
  exact hh

theorem implements_prepare {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : GridSpec params t u F ticks) (layout : Q ⊕ W U s ↪ Slot (t + 1))
    (hN : Fintype.card (Q ⊕ W U s) ≤ 4 ^ t) (hτ : ∀ j, τ j ≠ j) :
    Implements params u F (footprint t) (centre layout) (centre layout) (prepare p τ Q)
      ((s + 2) * (48 * (t + 1) + 5) + 1)
      ((s + 2) * layerTime params t ticks + params.tRaman) := by
  have hc := fun i => square_subset_footprint t (centre_mem layout i)
  have hh := Implements.hadamards (params := params) (F := F) (u := u) hc
    ((xSites_nodup (Q := U) (X := U) (Z := Fin s × U)).map Sum.inr_injective)
  have hb := h.controlled (square_subset_footprint t) layout hN
    (liftPairs_matching (Q := Q) (bell_matching (V := U) (s := s)))
  have hm := implements_layers hc (compare p τ Q) (fun j =>
    h.controlled (square_subset_footprint t) layout hN
      (liftPairs_matching (disjoint p τ hτ j)))
  exact ((hh.append hb).append hm).mono (le_of_eq (by ring)) (le_of_eq (by ring))

end Factory

section Measurement

variable {Q U R : Type} [Fintype Q] [Fintype U] [Fintype R]
  [DecidableEq Q] [DecidableEq U] [DecidableEq R]

/-- A single simultaneous round of physical measurements. -/
def finish (y : U → F2) (z : R → F2) (ψ : (Wire Q U R → F2) → ℂ) :=
  let qs := auxiliary Q (U ⊕ R)
  (readoutLayer qs).branchOp (bits qs (wires 0 y z)) *ᵥ
    (zeroOp (hadamards (xSites Q U R)) *ᵥ ψ)

theorem finish_eq (y : U → F2) (z : R → F2) (ψ : (Wire Q U R → F2) → ℂ) :
    finish y z ψ = initAncilla .inl (wires 0 y z) *ᵥ ConstantOverheadCSS.measure y z ψ := by
  funext x
  obtain ⟨d, u, v, rfl⟩ := wires_cases x
  have he : (∀ i ∈ auxiliary Q (U ⊕ R), wires d u v i = wires 0 y z i) ↔ u = y ∧ v = z := by
    rw [forall_auxiliary]
    constructor
    · intro h
      exact ⟨funext fun i => h (.inl i), funext fun i => h (.inr i)⟩
    · rintro ⟨rfl, rfl⟩ i
      rfl
  unfold finish
  rw [readoutLayer_mulVec, xSites_measure, init_data]
  simp only [he, Sum.elim_inr, Sum.elim_inl]
  by_cases hh : u = y ∧ v = z
  · obtain ⟨rfl,rfl⟩ := hh
    rfl
  · simp [hh]

end Measurement

section Complete

open Contacts

-- The wire type repeats the sums and products of the two check banks.
set_option synthInstance.maxSize 1024

variable {J K Q V : Type} {nx nz s : ℕ} [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {A : Matrix J Q F2} {B : Matrix K Q F2} (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s))
  (a : Ports A V) (b : Ports B V) (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))

def unitaryPart : FlatCircuit (Contacts.Register J K Q V s) :=
  prepare (Batch.parallel (J ⊕ K) p) τ Q ++ Contacts.circuit a b cx cz _ ++
    hadamards (xSites Q (Tips J K V) (Record (Tips J K V) s))

/-- Bell preparation, simultaneous flag writing, controlled X and Z,
Raman pulse on the tips and a single destructive ancilla readout. -/
def program : FlatCircuit (Contacts.Register J K Q V s) :=
  unitaryPart p τ a b cx cz ++ readoutLayer (auxiliary Q (W (Tips J K V) s))

theorem numMeas_unitaryPart : (unitaryPart p τ a b cx cz).numMeas = 0 := by
  simp [unitaryPart, FlatCircuit.numMeas_append, numMeas_prepare,
    Contacts.numMeas_circuit, numMeas_hadamards]

def outcomes : (W (Tips J K V) s → F2) ≃
    (Fin (program p τ a b cx cz).numMeas → F2) :=
  record _ (numMeas_unitaryPart p τ a b cx cz)

/-- Physical branch, defined column by column by inserting the supported
factory matrices into the full register, executing the contact matrix
and resolving the final measurement. -/
def run (E : Faults (Tips J K V) s) (M : Quantum.Op (Contacts.Register J K Q V s))
    (y : Tips J K V → F2) (z : Record (Tips J K V) s → F2) :
    Matrix (Contacts.Register J K Q V s → F2) (Q → F2) ℂ :=
  Matrix.of fun x d => finish y z
    (M *ᵥ prepareNoisy (Batch.parallel (J ⊕ K) p) τ E (Pi.single d 1)) x

/-- The final ancilla state is the observed computational string.
This identity allows arbitrary joint errors at every designated cut. -/
theorem resolved (hτ : ∀ j, τ j ≠ j) (E : Faults (Tips J K V) s)
    (M : Quantum.Op (Contacts.Register J K Q V s))
    (y : Tips J K V → F2) (z : Record (Tips J K V) s → F2) :
    run p τ E M y z =
      initAncilla .inl (wires 0 y z) * Contacts.branch p τ E M y z := by
  ext x d
  rw [run, Matrix.of_apply, prepareNoisy_eq _ _ hτ, finish_eq, Matrix.mul_apply]
  rfl

private theorem apply_single {I D : Type} [Fintype D] [DecidableEq D]
    (M : Matrix I D ℂ) (i : I) (j : D) : M i j = (M *ᵥ Pi.single j 1) i := by
  rw [Matrix.mulVec_single_one]
  rfl

/-- With identity insertions, we recover the branch of the actual
compiled circuit including its own ordering of the readout bits. -/
theorem run_id (y : Tips J K V → F2) (z : Record (Tips J K V) s → F2) :
    run p τ ⟨1, fun _ => 1⟩ (zeroOp (Contacts.circuit a b cx cz _)) y z =
      (program p τ a b cx cz).branchOp (outcomes p τ a b cx cz (Sum.elim y z)) *
        initAncilla .inl 0 := by
  let qs := auxiliary Q (W (Tips J K V) s)
  let L := unitaryPart p τ a b cx cz
  change _ = FlatCircuit.branchOp (L ++ readoutLayer qs)
    ((FlatCircuit.splitRecord L (readoutLayer qs)).symm (0, bits qs (wires 0 y z))) *
    initAncilla .inl 0
  rw [FlatCircuit.branchOp_splitRecord_symm]
  ext x d
  rw [run, Matrix.of_apply, prepareNoisy_id]
  rw [apply_single (_ * initAncilla .inl 0) x d, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  unfold finish
  change _ = ((readoutLayer qs).branchOp (bits qs (wires 0 y z)) *ᵥ (zeroOp L *ᵥ
    (initAncilla .inl 0 *ᵥ Pi.single d 1))) x
  unfold L
  rw [unitaryPart, zeroOp_append, zeroOp_append,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Identifies the unnormalized data Kraus operator of each positional
branch, with no discarded comparison outcomes. -/
theorem branch_eq (hτ : ∀ j, τ j ≠ j)
    (y : Tips J K V → F2) (z : Record (Tips J K V) s → F2) :
    (program p τ a b cx cz).branchOp (outcomes p τ a b cx cz (Sum.elim y z)) *
      initAncilla .inl 0 =
      initAncilla .inl (wires 0 y z) * Contacts.branch p τ ⟨1, fun _ => 1⟩
        (zeroOp (Contacts.circuit a b cx cz _)) y z := by
  rw [← run_id, resolved _ _ hτ]

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
theorem card_register :
    Fintype.card (Contacts.Register J K Q V s) = Fintype.card Q +
      (s + 2) * ((Fintype.card J + Fintype.card K) * Fintype.card V) := by
  change Fintype.card (Q ⊕ W (Tips J K V) s) = _
  rw [Fintype.card_sum, Cat.card_wires]
  simp [Tips]

/-- End-to-end schedule on the larger register. The row weight does not
enter the number of matchings. All the measured atoms are returned. -/
theorem implements_program {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : ArraySpec params t u F ticks) (layout : Contacts.Register J K Q V s ↪ Slot (t + 1))
    (hN : Fintype.card (Contacts.Register J K Q V s) ≤ 4 ^ t) (hτ : ∀ j, τ j ≠ j) :
    Implements params u F (footprint t) (centre layout) (centre layout)
      (program p τ a b cx cz) ((s + 2 + nx + nz) * (48 * (t + 1) + 5) + 7)
      (roundTime params t (s + 2 + nx + nz) ticks) := by
  have hp := implements_prepare (Batch.parallel (J ⊕ K) p) τ h.toGridSpec layout hN hτ
  have hc := Contacts.implements_circuit a b cx cz h.toGridSpec layout hN
  have hh := Implements.hadamards (params := params) (F := F) (u := u)
    (fun i => square_subset_footprint t (centre_mem layout i))
    (xSites_nodup (Q := Q) (X := Tips J K V) (Z := Record (Tips J K V) s))
  have hm := h.readoutLayer layout (auxiliary_nodup (Q := Q) (B := W (Tips J K V) s))
  exact (((hp.append hc).append hh).append hm).mono (le_of_eq (by ring))
    (le_of_eq (by unfold roundTime; ring))

/-- Finite bound for a power-law translation budget. The program is fixed
before choosing the layout. -/
theorem realize {u v e h : ℕ} {params : Params} (hz : Zoned params) (he : 0 < e)
    (hs : params.tMove ≤ h) (hr : 6 * u * 2 ^ (e - 1) ≤ v * h ^ e)
    (hN : 0 < Fintype.card (Contacts.Register J K Q V s)) (hτ : ∀ j, τ j ≠ j) :
    let N := Fintype.card (Contacts.Register J K Q V s)
    let t := bitsPerSide e N
    let S := s + 2 + nx + nz
    ∃ (pos : Contacts.Register J K Q V s → Point) (Z : Finset Point) (T : ℕ),
      Function.Injective pos ∧ Z.card ≤ 72 * (4 ^ e * N) ∧
      Implements params u (fun x => v * x ^ e) Z pos pos (program p τ a b cx cz)
        (S * (48 * (t + 1) + 5) + 7) T ∧
      T ^ (2 * e) ≤ roundScale params e h S ^ (2 * e) * (4 ^ e * N) := by
  let t := bitsPerSide e (Fintype.card (Contacts.Register J K Q V s))
  obtain ⟨hn,hc⟩ := cells_bound he hN
  have hslot : Fintype.card (Contacts.Register J K Q V s) ≤ Fintype.card (Slot (t + 1)) := by
    rw [show Fintype.card (Slot (t + 1)) = 4 ^ (t + 1) by simp [Slot, ← mul_pow]]
    exact hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
  obtain ⟨layout⟩ := Function.Embedding.nonempty_of_card_le hslot
  exact ⟨centre layout, footprint t, _, centre_injective layout,
    (card_footprint t).trans (Nat.mul_le_mul_left _ hc),
    implements_program p τ a b cx cz (hz.array he hs hr t) layout hn hτ,
    roundTime_pow_le he hN _ _ _⟩

/-- The clean branch acting on the data alone. Its argument is the string
of all ancilla outcomes in wire order. -/
def data (r : W (Tips J K V) s → F2) : Quantum.Op Q :=
  Contacts.branch p τ ⟨1, fun _ => 1⟩ (zeroOp (Contacts.circuit a b cx cz _))
    (fun x => r (.inl x)) (fun x => r (.inr x))

theorem branch_data (hτ : ∀ j, τ j ≠ j) (r : W (Tips J K V) s → F2) :
    (program p τ a b cx cz).branchOp (outcomes p τ a b cx cz r) * initAncilla .inl 0 =
      initAncilla .inl (Sum.elim 0 r) * data p τ a b cx cz r := by
  obtain ⟨y, z, rfl⟩ : ∃ y z, r = Sum.elim y z :=
    ⟨fun q => r (.inl q), fun i => r (.inr i), by funext i; cases i <;> rfl⟩
  exact branch_eq p τ a b cx cz hτ y z

/-- Discarding the measured ancillary register gives exactly the data
map on any selected set of records, without a normalization assumption. -/
theorem data_map (hτ : ∀ j, τ j ≠ j) (S : Finset (W (Tips J K V) s → F2)) (ρ : Quantum.Op Q) :
    (dataFamily (program p τ a b cx cz) .inl .inl 0
      (S.map (outcomes p τ a b cx cz).toEmbedding)).map ρ =
      ∑ r ∈ S, data p τ a b cx cz r * ρ * (data p τ a b cx cz r)ᴴ := by
  let o := outcomes p τ a b cx cz
  rw [dataFamily_map_resolved _ _ _ _
    (fun r => Sum.elim 0 (o.symm r)) (fun r => data p τ a b cx cz (o.symm r)) (by
      intro r
      obtain ⟨x, rfl⟩ := o.surjective r
      simp only [Equiv.symm_apply_apply]
      exact branch_data p τ a b cx cz hτ x), sum_map]
  simp only [Equiv.coe_toEmbedding, o, Equiv.symm_apply_apply]

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
/-- A covered width and two column bounds suffice to construct all
assignments, including the seven verification matchings. -/
theorem exists_plan [Nonempty V] {C : CSSCode Q}
    (hA : LinearCode.ofGenerator A = C.C_X) (hB : LinearCode.ofGenerator B = C.C_Z)
    (hw : ∀ j, hammingNorm (A j) ≤ Fintype.card V)
    (hw' : ∀ k, hammingNorm (B k) ≤ Fintype.card V)
    (hx : 0 < nx) (hz : 0 < nz)
    (hcx : ∀ q, hammingNorm (A.col q) ≤ nx) (hcz : ∀ q, hammingNorm (B.col q) ≤ nz) :
    ∃ D : Quantum.Design C J K V 7, D.A = A ∧ D.B = B ∧
      Nonempty (Ports D.Aᵀ (Fin nx)) ∧ Nonempty (Ports D.Bᵀ (Fin nz)) := by
  let := Fin.pos_iff_nonempty.mp hx
  let := Fin.pos_iff_nonempty.mp hz
  obtain ⟨D, h, h'⟩ := Quantum.exists_design hA hB hw hw'
  refine ⟨D, h, h', ?_, ?_⟩
  · rw [h]
    exact exists_ports (fun q => by rw [Fintype.card_fin]; exact hcx q)
  · rw [h']
    exact exists_ports (fun q => by rw [Fintype.card_fin]; exact hcz q)

end Complete

end

end AtomArray.Transport.Cat.Array
