/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Batch

/-!
# Contacting the data in column-degree depth

Each active control arm has a single data partner. Thus each data wire
can order its contacts independently. No edge coloring between different
data wires is needed. Within a bank, the matching depth is the maximum
column weight. The X bank uses CNOT and the Z bank uses CZ.

We calculate the action of the physical flat circuit on each slice of
the wave function indexed by the control bits. The phase in the CZ layer
is retained, including on superpositions.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat.Quantum
  PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Contacts

noncomputable section

section CZ

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem cz_apply (a b : W) (ψ : (W → F2) → ℂ) (x : W → F2) :
    (Clifford.cz a b *ᵥ ψ) x = (-1 : ℂ) ^ (x a * x b).val * ψ x := by
  rw [Clifford.cz, Matrix.mulVec_diagonal]
  rcases F2.eq_zero_or_eq_one (x a) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

theorem rydberg_apply (l : List (W × W)) (h : ∀ e ∈ l, e.1 ≠ e.2)
    (ψ : (W → F2) → ℂ) (x : W → F2) :
    (zeroOp (emitRydberg l) *ᵥ ψ) x =
      (-1 : ℂ) ^ (l.map fun e => x e.1 * x e.2).sum.val * ψ x := by
  induction l generalizing ψ with
  | nil =>
    change ((1 : Matrix _ _ ℂ) *ᵥ ψ) _ = _
    simp
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    have hab : a ≠ b := h _ List.mem_cons_self
    have he : emitRydberg ((a,b) :: l) = .gate (.CZ a b hab) :: emitRydberg l := by
      simp [emitRydberg, hab]
    rw [he, zeroOp_gate, ← Matrix.mulVec_mulVec, ih (fun e he => h e (List.mem_cons_of_mem _ he)),
      CliffordGate.toMatrix, cz_apply, List.map_cons, List.sum_cons, F2.neg_one_pow_val_add]
    ring

omit [Fintype W] in
theorem numMeas_rydberg (l : List (W × W)) : (emitRydberg l).numMeas = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [emitRydberg, List.filterMap_cons] at *
    split_ifs <;> exact ih

end CZ

section SingleBank

variable {J K Q V U R : Type} {n : ℕ} {A : Matrix J Q F2}
  (a : Ports A V) (c : Ports Aᵀ (Fin n)) (e : J × V ↪ U)

/-- The active check-data pairs of one slot. -/
abbrev Edge (c : Ports Aᵀ (Fin n)) (t : Fin n) :=
  {g : J × Q // A g.1 g.2 ≠ 0 ∧ c.arm g.2 g.1 = t}

def tip (g : J × Q) : U := e (g.1, a.arm g.1 g.2)

variable [Fintype J] [Fintype Q]

def links (R : Type) (t : Fin n) : List (Wire Q U R × Wire Q U R) :=
  pairs (fun g : Edge c t => .inr (.inl (tip a e g.val))) (fun g => .inl g.val.2)

theorem matching (t : Fin n) :
    ((links a c e R t).flatMap fun g => [g.1, g.2]).Nodup := by
  apply pairs_matching
  · rintro ⟨⟨j,q⟩, h, _⟩ ⟨⟨j',q'⟩, h', _⟩ hx
    obtain ⟨rfl, hh⟩ := Prod.mk.inj (e.injective (Sum.inl.inj (Sum.inr.inj hx)))
    obtain rfl := a.inj _ _ _ h h' hh
    rfl
  · rintro ⟨⟨j,q⟩, h, ht⟩ ⟨⟨j',q'⟩, h', ht'⟩ hx
    obtain rfl : q = q' := Sum.inl.inj hx
    obtain rfl := c.inj q j j' h h' (ht.trans ht'.symm)
    rfl
  · simp

theorem edge_sum (f : J × Q → F2) :
    (∑ t, ∑ g : Edge c t, f g.val) = ∑ g : J × Q, A g.1 g.2 * f g := by
  have he (t : Fin n) : (∑ g : Edge c t, f g.val) =
      ∑ g : J × Q with A g.1 g.2 ≠ 0 ∧ c.arm g.2 g.1 = t, f g :=
    (sum_subtype _ (fun _ => by simp) f).symm
  simp_rw [he, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : A g.1 g.2 = 0
  · simp [h]
  · simp [F2.eq_one_of_ne_zero h]

variable [DecidableEq Q]

def shift (t : Fin n) (u : U → F2) (q : Q) : F2 :=
  ∑ g : Edge c t, if q = g.val.2 then u (tip a e g.val) else 0

theorem total_shift (u : U → F2) :
    (∑ t, shift a c e t u) = push a (fun j v => u (e (j, v))) := by
  funext q
  rw [Finset.sum_apply]
  refine (edge_sum c (fun g => if q = g.2 then u (tip a e g) else 0)).trans ?_
  rw [Fintype.sum_prod_type, push, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_ite, spread, tip]

/-- Data amplitudes conditional on *all* other bits. -/
def slice (ψ : (Wire Q U R → F2) → ℂ) (u : U → F2) (z : R → F2) (d : Q → F2) : ℂ :=
  ψ (wires d u z)

variable [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]

theorem cnot_slice (t : Fin n) (ψ : (Wire Q U R → F2) → ℂ) (u : U → F2) (z : R → F2) :
    slice (zeroOp (controlled (links a c e R t)) *ᵥ ψ) u z =
      Pauli.toMatrix (Pauli.ofX (shift a c e t u)) *ᵥ slice ψ u z := by
  funext d
  rw [slice, zeroOp_controlled (matching _ _ _ _), Pauli.toMatrix_ofX_mulVec_apply, slice]
  congr 1
  funext w
  rw [links, pairs_apply _ _ (by simp)]
  rcases w with q | i | k <;> simp [wires, shift]

theorem cz_slice (t : Fin n) (ψ : (Wire Q U R → F2) → ℂ) (u : U → F2) (z : R → F2) :
    slice (zeroOp (emitRydberg (links a c e R t)) *ᵥ ψ) u z =
      Pauli.toMatrix (Pauli.ofZ (shift a c e t u)) *ᵥ slice ψ u z := by
  classical
  funext d
  have hh := (flatMap_pairs_nodup_props (matching (R := R) a c e t)).1
  rw [slice, rydberg_apply _ hh, Pauli.toMatrix_ofZ_mulVec_apply, slice]
  suffices he : ((links a c e R t).map fun g =>
      wires d u z g.1 * wires d u z g.2).sum = shift a c e t u ⬝ᵥ d by rw [he]
  rw [links, pairs, List.map_map, ← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset, dotProduct]
  simp only [shift, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  simp [ite_mul, wires]

/-- `false` for X contacts, `true` for Z contacts. -/
def pulse (z : Bool) (R : Type) [DecidableEq R] (t : Fin n) : FlatCircuit (Wire Q U R) :=
  if z then emitRydberg (links a c e R t) else controlled (links a c e R t)

def schedule (z : Bool) (R : Type) [DecidableEq R] : FlatCircuit (Wire Q U R) :=
  layers (pulse a c e z R)

omit [Fintype U] [Fintype R] in
theorem numMeas_schedule (z : Bool) : (schedule a c e z R).numMeas = 0 := by
  refine numMeas_layers _ fun t => ?_
  cases z <;> simp [pulse, numMeas_rydberg, numMeas_controlled]

def axis (z : Bool) (x : Q → F2) : Pauli Q := if z then Pauli.ofZ x else Pauli.ofX x

omit [Fintype J] [Fintype U] [Fintype R] [DecidableEq Q] [DecidableEq U] [DecidableEq R] in
theorem axis_add (z : Bool) (x y : Q → F2) : axis z (x + y) = axis z x * axis z y := by
  cases z
  · exact GenPauli.ofX_add _ _
  · exact GenPauli.ofZ_add _ _

omit [Fintype J] in
private theorem layers_slice (z : Bool) (u : U → F2) (v : R → F2)
    (L : Fin n → FlatCircuit (Wire Q U R)) (δ : Fin n → Q → F2)
    (h : ∀ t (ψ : (Wire Q U R → F2) → ℂ), slice (zeroOp (L t) *ᵥ ψ) u v =
      Pauli.toMatrix (axis z (δ t)) *ᵥ slice ψ u v)
    (ψ : (Wire Q U R → F2) → ℂ) :
    slice (zeroOp (layers L) *ᵥ ψ) u v =
      Pauli.toMatrix (axis z (∑ t, δ t)) *ᵥ slice ψ u v := by
  induction n generalizing ψ with
  | zero =>
    rw [show layers L = [] from rfl, zeroOp_nil, Matrix.one_mulVec]
    cases z <;> simp [axis]
  | succ n ih =>
    rw [layers_succ, zeroOp_append, ← Matrix.mulVec_mulVec, ih _ (fun t => δ t.succ)
      (fun t => h t.succ), h, Matrix.mulVec_mulVec, ← map_mul,
      ← axis_add, Fin.sum_univ_succ, add_comm (δ 0)]

/-- Exact action of all the contacts in a bank on any state of all wires. -/
theorem schedule_slice (z : Bool) (ψ : (Wire Q U R → F2) → ℂ) (u : U → F2) (v : R → F2) :
    slice (zeroOp (schedule a c e z R) *ᵥ ψ) u v =
      Pauli.toMatrix (axis z (push a (fun j i => u (e (j,i))))) *ᵥ slice ψ u v := by
  rw [← total_shift a c e u]
  refine layers_slice z u v _ _ (fun t ψ => ?_) _
  cases z
  · exact cnot_slice a c e t ψ u v
  · exact cz_slice a c e t ψ u v

theorem pulsed_layers {I : Type} [Fintype I] [DecidableEq I]
    {params : Params} {u D T B : ℕ} {F : ℕ → ℕ} {R : Finset Point} {q : I → Point}
    (hq : ∀ i, q i ∈ R) (L : Fin n → FlatCircuit I)
    (h : ∀ j, Pulsed params u F R q q (L j) D T B) :
    Pulsed params u F R q q (layers L) (n * D) (n * T) (n * B) := by
  induction n with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul]
    exact (Implements.nil hq).silent
  | succ n ih =>
    rw [layers_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, add_comm _ D, add_comm _ T,
      add_comm _ B]
    exact (h 0).append (ih _ (fun j => h j.succ))

/-- Each X matching uses at most three nonempty moments, each Z
matching only one. The elapsed time bound charges both for three. -/
theorem pulsed {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : GridSpec params t u F ticks) (layout : Wire Q U R ↪ Slot (t + 1))
    (hN : Fintype.card (Wire Q U R) ≤ 4 ^ t) (z : Bool) :
    Pulsed params u F (footprint t) (centre layout) (centre layout) (schedule a c e z R)
      (n * (48 * (t + 1) + 5)) (n * layerTime params t ticks) (n * if z then 1 else 3) := by
  refine pulsed_layers (fun i => square_subset_footprint t (centre_mem layout i))
    _ (fun i => ?_)
  cases z
  · exact h.pulsed_controlled (square_subset_footprint t) layout hN (matching a c e i)
  · exact (h.pulsed_matching (square_subset_footprint t) layout hN (matching a c e i)).mono
      (by omega) (by unfold layerTime; omega) le_rfl

theorem implements {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : GridSpec params t u F ticks) (layout : Wire Q U R ↪ Slot (t + 1))
    (hN : Fintype.card (Wire Q U R) ≤ 4 ^ t) (z : Bool) :
    Implements params u F (footprint t) (centre layout) (centre layout) (schedule a c e z R)
      (n * (48 * (t + 1) + 5)) (n * layerTime params t ticks) :=
  (pulsed a c e h layout hN z).implements

end SingleBank

section Both

open PauliFrame.ECCircuit

variable {J K Q V R : Type} {nx nz : ℕ} {A : Matrix J Q F2} {B : Matrix K Q F2}

abbrev Tips (J K V : Type) := (J ⊕ K) × V

def xArm : J × V ↪ Tips J K V :=
  ⟨fun x => (.inl x.1, x.2), by intro x y h; simpa [Prod.ext_iff] using h⟩

def zArm : K × V ↪ Tips J K V :=
  ⟨fun x => (.inr x.1, x.2), by intro x y h; simpa [Prod.ext_iff] using h⟩

def combine : Arms J V × Arms K V ≃ (Tips J K V → F2) where
  toFun w := Batch.pack w.1 w.2
  invFun d := (fun j v => d (.inl j, v), fun k v => d (.inr k, v))
  left_inv _ := rfl
  right_inv d := by funext x; rcases x with ⟨j | k, v⟩ <;> rfl

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype R]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq R]
  (a : Ports A V) (b : Ports B V) (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))

/-- All controlled operations. Each cat arm has at most one data partner
and hence occurs in at most one matching. -/
def circuit (R : Type) [DecidableEq R] : FlatCircuit (Wire Q (Tips J K V) R) :=
  schedule a cx xArm false R ++ schedule b cz zArm true R

omit [Fintype R] [Fintype V] in
theorem numMeas_circuit : (circuit a b cx cz R).numMeas = 0 := by
  simp [circuit, FlatCircuit.numMeas_append, numMeas_schedule]

theorem circuit_slice (ψ : (Wire Q (Tips J K V) R → F2) → ℂ)
    (u : Arms J V) (v : Arms K V) (z : R → F2) :
    slice (zeroOp (circuit a b cx cz R) *ᵥ ψ) (Batch.pack u v) z =
      Pauli.toMatrix (Pauli.ofZ (push b v)) *ᵥ
        (Pauli.toMatrix (Pauli.ofX (push a u)) *ᵥ slice ψ (Batch.pack u v) z) := by
  rw [circuit, zeroOp_append, ← Matrix.mulVec_mulVec, schedule_slice, schedule_slice]
  rfl

/-- Matrix conditioned on the X readout of the tips, for any joint
input amplitudes on the tips, with the flags held fixed. -/
def kernel (χ : (Tips J K V → F2) → ℂ) (y : Tips J K V → F2) :=
  joint a b (fun u v => hadRow y (Batch.pack u v) * χ (Batch.pack u v))

/-- Exact coherent matrix, including the interference between complementary
controls, for the flat circuit followed by tip readout. -/
theorem measure_circuit {Ψ : (Wire Q (Tips J K V) R → F2) → ℂ} {ψ : (Q → F2) → ℂ}
    {χ : (Tips J K V → F2) → ℂ} {z : R → F2} (h : ∀ u, slice Ψ u z = χ u • ψ)
    (y : Tips J K V → F2) :
    measure y z (zeroOp (circuit a b cx cz R) *ᵥ Ψ) = kernel a b χ y *ᵥ ψ := by
  funext d
  rw [ConstantOverheadCSS.measure, ← Equiv.sum_comp combine, Fintype.sum_prod_type]
  simp only [kernel, joint, couple, Matrix.sum_mul, Matrix.sum_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change hadRow y (Batch.pack u v) * slice (zeroOp (circuit a b cx cz R) *ᵥ Ψ)
    (Batch.pack u v) z d = _
  rw [circuit_slice, h, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mul,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem pulsed_circuit {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : GridSpec params t u F ticks) (layout : Wire Q (Tips J K V) R ↪ Slot (t + 1))
    (hN : Fintype.card (Wire Q (Tips J K V) R) ≤ 4 ^ t) :
    Pulsed params u F (footprint t) (centre layout) (centre layout) (circuit a b cx cz R)
      ((nx + nz) * (48 * (t + 1) + 5)) ((nx + nz) * layerTime params t ticks)
      (nx * 3 + nz) := by
  rw [Nat.add_mul, Nat.add_mul]
  simpa [circuit] using (pulsed a cx xArm h layout hN false).append
    (pulsed b cz zArm h layout hN true)

theorem implements_circuit {t u : ℕ} {F ticks : ℕ → ℕ} {params : Params}
    (h : GridSpec params t u F ticks) (layout : Wire Q (Tips J K V) R ↪ Slot (t + 1))
    (hN : Fintype.card (Wire Q (Tips J K V) R) ≤ 4 ^ t) :
    Implements params u F (footprint t) (centre layout) (centre layout) (circuit a b cx cz R)
      ((nx + nz) * (48 * (t + 1) + 5)) ((nx + nz) * layerTime params t ticks) :=
  (pulsed_circuit a b cx cz h layout hN).implements

end Both

end

end AtomArray.Transport.Cat.Contacts
