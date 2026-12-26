/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.MeasProg
import FTQCLean.Stabilizer.Hilbert.PauliBridge
/-!
# States of data qubits and ancillas in basis states (Sections 12.2 and 15.3.1)

The gadgets of Sections 12.2 and 13.3 of Gottesman act on data qubits and on ancilla qubits.
Between the measurements, and up to linear combinations, the ancilla qubits are in basis states.
`ket d z T` is the state `T` of the data qubits `d x`, with the other qubits `v` in the basis
states `z v`. This file computes the action of the locations of a program on these states.

## Main statements

* `ket`: the states; `on1_mul_ket_off`, `on1_mul_ket_on`, `cnot_mul_ket_off`,
  `cnot_mul_ket_on`: the action of gates on them.
* `mul_ket_mem_span`: an arbitrary operator on some qubits changes the basis states of the
  ancillas among them, and applies Pauli operators to the data qubits among them.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2 and 15.3.1.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

variable {D V J : Type} (d : D ↪ V)

/-- **The state `T` of the data qubits `d x`, with every other qubit `v` in the basis state
`z v`**, for a family `T` of vectors with the labels `J`. -/
noncomputable def ket (z : V → F2) (T : Matrix (D → F2) J ℂ) : Matrix (V → F2) J ℂ :=
  open Classical in
  Matrix.of fun σ j => if ∀ v, v ∉ Set.range d → σ v = z v then T (fun x => σ (d x)) j else 0

/-- The entries of `ket`. -/
theorem ket_apply (z : V → F2) (T : Matrix (D → F2) J ℂ) (σ : V → F2) (j : J)
    [Decidable (∀ v, v ∉ Set.range d → σ v = z v)] :
    ket d z T σ j = if ∀ v, v ∉ Set.range d → σ v = z v then T (fun x => σ (d x)) j else 0 := by
  rw [ket, of_apply]
  congr

variable {d}

/-- Sums of states of the data. -/
theorem ket_add (z : V → F2) (T T' : Matrix (D → F2) J ℂ) :
    ket d z (T + T') = ket d z T + ket d z T' := by
  classical
  ext σ j
  rw [Matrix.add_apply, ket_apply, ket_apply, ket_apply]
  split_ifs <;> simp

/-- Multiples of states of the data. -/
theorem ket_smul (z : V → F2) (c : ℂ) (T : Matrix (D → F2) J ℂ) :
    ket d z (c • T) = c • ket d z T := by
  classical
  ext σ j
  rw [Matrix.smul_apply, ket_apply, ket_apply]
  split_ifs <;> simp

/-- The zero state of the data. -/
theorem ket_zero (z : V → F2) : ket d z (0 : Matrix (D → F2) J ℂ) = 0 := by
  classical
  ext σ j
  rw [ket_apply]
  split_ifs <;> rfl

/-- The state depends on the values of the ancillas only. -/
theorem ket_congr {z z' : V → F2} (h : ∀ v, v ∉ Set.range d → z v = z' v)
    (T : Matrix (D → F2) J ℂ) : ket d z T = ket d z' T := by
  classical
  ext σ j
  rw [ket_apply, ket_apply]
  exact ite_congr (propext ⟨fun h' v hv => (h' v hv).trans (h v hv),
    fun h' v hv => (h' v hv).trans (h v hv).symm⟩) (fun _ => rfl) fun _ => rfl

/-- An operator on the labels acts on the state of the data. -/
theorem ket_mul {J' : Type} [Fintype J] (z : V → F2) (T : Matrix (D → F2) J ℂ)
    (K : Matrix J J' ℂ) : ket d z T * K = ket d z (T * K) := by
  classical
  ext σ j
  rw [Matrix.mul_apply, ket_apply]
  simp only [ket_apply]
  split_ifs
  · rw [Matrix.mul_apply]
  · simp

section Gates

variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The entries of an operator on one qubit times a matrix. -/
theorem on1_mul_apply {W : Type} [Fintype W] [DecidableEq W] (a : W) (N : Matrix F2 F2 ℂ)
    (M : Matrix (W → F2) J ℂ) (σ : W → F2) (j : J) :
    (on1 a N * M) σ j = ∑ y, N (σ a) y * M (Function.update σ a y) j := by
  classical
  rw [Matrix.mul_apply]
  symm
  refine sum_of_injOn (fun y => Function.update σ a y) (fun y _ y' _ h => ?_) (fun _ _ =>
    mem_coe.2 (mem_univ _)) (fun τ _ hτ => ?_) fun y _ => ?_
  · simpa using congrFun h a
  · rw [on1, of_apply, ite_eq_right, zero_mul]
    intro h
    refine hτ ⟨τ a, mem_coe.2 (mem_univ _), ?_⟩
    funext w
    change Function.update σ a (τ a) w = τ w
    by_cases hw : w = a
    · rw [hw, Function.update_self]
    · rw [Function.update_of_ne hw, h w hw]
  · rw [on1, of_apply, ite_eq_left fun w hw => (Function.update_of_ne hw _ _).symm,
      Function.update_self]

omit [Fintype D] [DecidableEq D] in
/-- **An operator on an ancilla.** -/
theorem on1_mul_ket_off {a : V} (ha : a ∉ Set.range d) (N : Matrix F2 F2 ℂ) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    on1 a N * ket d z T = ∑ y, N y (z a) • ket d (Function.update z a y) T := by
  classical
  ext σ j
  have hd : ∀ (y : F2) (x : D), Function.update σ a y (d x) = σ (d x) := fun y x =>
    Function.update_of_ne (fun h => ha ⟨x, h⟩) _ _
  rw [on1_mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, ket_apply, smul_eq_mul, hd]
  by_cases h : ∀ v, v ∉ Set.range d → v ≠ a → σ v = z v
  · have h1 : ∀ y, (∀ v, v ∉ Set.range d → Function.update σ a y v = z v) ↔ y = z a := fun y => by
      refine ⟨fun h' => ?_, fun h' v hv => ?_⟩
      · have := h' a ha
        rwa [Function.update_self] at this
      · by_cases hva : v = a
        · rw [hva, Function.update_self, h']
        · rw [Function.update_of_ne hva, h v hv hva]
    have h2 : ∀ y, (∀ v, v ∉ Set.range d → σ v = Function.update z a y v) ↔ y = σ a := fun y => by
      refine ⟨fun h' => ?_, fun h' v hv => ?_⟩
      · have := h' a ha
        rw [Function.update_self] at this
        exact this.symm
      · by_cases hva : v = a
        · rw [hva, Function.update_self, h']
        · rw [Function.update_of_ne hva, h v hv hva]
    simp only [h1, h2, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  · have h1 : ∀ y, ¬ ∀ v, v ∉ Set.range d → Function.update σ a y v = z v := fun y h' =>
      h fun v hv hva => by
        have := h' v hv
        rwa [Function.update_of_ne hva] at this
    have h2 : ∀ y, ¬ ∀ v, v ∉ Set.range d → σ v = Function.update z a y v := fun y h' =>
      h fun v hv hva => by
        have := h' v hv
        rwa [Function.update_of_ne hva] at this
    simp only [h1, h2, ite_false, mul_zero, sum_const_zero]

/-- **An operator on a data qubit.** -/
theorem on1_mul_ket_on (x : D) (N : Matrix F2 F2 ℂ) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    on1 (d x) N * ket d z T = ket d z (on1 x N * T) := by
  classical
  ext σ j
  have h1 : ∀ y, (∀ v, v ∉ Set.range d → Function.update σ (d x) y v = z v) ↔
      ∀ v, v ∉ Set.range d → σ v = z v := fun y =>
    forall₂_congr fun v hv => by rw [Function.update_of_ne fun h => hv ⟨x, h.symm⟩]
  have h2 : ∀ y, (fun x' => Function.update σ (d x) y (d x')) =
      Function.update (fun x' => σ (d x')) x y := fun y => by
    funext x'
    by_cases hx : x' = x
    · rw [hx, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hx, Function.update_of_ne fun h => hx (d.injective h)]
  rw [on1_mul_apply, ket_apply]
  simp only [ket_apply, h1, h2]
  split_ifs
  · rw [on1_mul_apply]
  · simp

/-- The matrix of an involution of the basis states times a matrix. -/
theorem permM_mul_apply {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) (M : Matrix α J ℂ) (σ : α) (j : J) :
    (DepthOne.permM f * M) σ j = M (f σ) j := by
  rw [Matrix.mul_apply, sum_eq_single (f σ)]
  · rw [DepthOne.permM_apply, ite_eq_left (hf σ).symm, one_mul]
  · intro τ _ hτ
    rw [DepthOne.permM_apply, ite_eq_right fun h => hτ (by rw [h, hf]), zero_mul]
  · exact fun h => absurd (mem_univ _) h

omit [Fintype V] in
/-- A `CNOT` is an involution. -/
theorem cnotMap_involutive {a b : V} (hab : a ≠ b) : Function.Involutive (cnotMap a b) := by
  intro σ
  funext w
  by_cases hw : w = b
  · rw [hw, cnotMap, Function.update_self, cnotMap, Function.update_self,
      Function.update_of_ne hab, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [cnotMap, Function.update_of_ne hw, cnotMap, Function.update_of_ne hw]

omit [Fintype D] [DecidableEq D] in
/-- **A `CNOT` between two ancillas.** -/
theorem cnot_mul_ket_off {a b : V} (hab : a ≠ b) (ha : a ∉ Set.range d) (hb : b ∉ Set.range d)
    (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    DepthOne.permM (cnotMap a b) * ket d z T = ket d (cnotMap a b z) T := by
  classical
  ext σ j
  rw [permM_mul_apply (cnotMap_involutive hab), ket_apply, ket_apply]
  have h1 : (∀ v, v ∉ Set.range d → cnotMap a b σ v = z v) ↔
      ∀ v, v ∉ Set.range d → σ v = cnotMap a b z v := by
    refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
    · have hba := h a ha
      rw [cnotMap, Function.update_of_ne hab] at hba
      have hv' := h v hv
      by_cases hvb : v = b
      · subst hvb
        rw [cnotMap, Function.update_self] at hv'
        rw [cnotMap, Function.update_self, ← hv', ← hba, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
      · rw [cnotMap, Function.update_of_ne hvb] at hv' ⊢
        exact hv'
    · have hba := h a ha
      rw [cnotMap, Function.update_of_ne hab] at hba
      have hv' := h v hv
      by_cases hvb : v = b
      · subst hvb
        rw [cnotMap, Function.update_self] at hv'
        rw [cnotMap, Function.update_self, hv', hba, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
      · rw [cnotMap, Function.update_of_ne hvb] at hv' ⊢
        exact hv'
  have h2 : (fun x => cnotMap a b σ (d x)) = fun x => σ (d x) := funext fun x => by
    rw [cnotMap, Function.update_of_ne fun h => hb ⟨x, h⟩]
  rw [h2]
  exact ite_congr (propext h1) (fun _ => rfl) fun _ => rfl

omit [Fintype D] [DecidableEq D] in
/-- Adding a configuration twice changes nothing. -/
theorem add_add_self (σ x : D → F2) : σ + x + x = σ := by
  funext i
  rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The entries of a Pauli operator times a matrix. -/
theorem toMatrix_mul_apply (P : Pauli D) (T : Matrix (D → F2) J ℂ) (σ : D → F2) (j : J) :
    (toMatrix P * T) σ j =
      Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (σ + P.x)).val * T (σ + P.x) j := by
  rw [Matrix.mul_apply, sum_eq_single (σ + P.x)]
  · rw [Pauli.toMatrix_apply, add_add_self, ite_eq_left rfl]
  · intro τ _ hτ
    rw [Pauli.toMatrix_apply, ite_eq_right, zero_mul]
    intro h
    exact hτ (by rw [h, add_add_self])
  · exact fun h => absurd (mem_univ _) h

/-- **A `CNOT` from an ancilla to a data qubit** applies `X` if the ancilla is in the state
`1`. -/
theorem cnot_mul_ket_on {a : V} (ha : a ∉ Set.range d) (x : D) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    DepthOne.permM (cnotMap a (d x)) * ket d z T =
      ket d z (toMatrix (GenPauli.ofX (Pi.single x (z a)) : Pauli D) * T) := by
  classical
  have hab : a ≠ d x := fun h => ha ⟨x, h.symm⟩
  ext σ j
  rw [permM_mul_apply (cnotMap_involutive hab), ket_apply, ket_apply]
  have h1 : (∀ v, v ∉ Set.range d → cnotMap a (d x) σ v = z v) ↔
      ∀ v, v ∉ Set.range d → σ v = z v :=
    forall₂_congr fun v hv => by
      rw [cnotMap, Function.update_of_ne fun h => hv ⟨x, h.symm⟩]
  refine ite_congr (propext h1) (fun h => ?_) fun _ => rfl
  rw [toMatrix_mul_apply]
  simp only [GenPauli.ofX_phase, GenPauli.ofX_z, GenPauli.ofX_x, zero_dotProduct, ZMod.val_zero,
    pow_zero, one_mul]
  congr 1
  funext x'
  rw [Pi.add_apply, cnotMap]
  by_cases hx : x' = x
  · rw [hx, Function.update_self, Pi.single_eq_same, h a ha]
  · rw [Function.update_of_ne fun h => hx (d.injective h), Pi.single_eq_of_ne hx, add_zero]

/-! ### Faults -/

/-- The restriction of a Pauli operator to the data qubits, without its phase. -/
def res (d : D ↪ V) (P : Pauli V) : Pauli D :=
  ⟨fun x => P.x (d x), fun x => P.z (d x), 0⟩

/-- **A Pauli operator** acts on the data by its restriction, and flips the ancillas. -/
theorem toMatrix_mul_ket (P : Pauli V) (z : V → F2) (T : Matrix (D → F2) J ℂ) :
    ∃ c : ℂ, toMatrix P * ket d z T = c • ket d (z + P.x) (toMatrix (res d P) * T) := by
  classical
  refine ⟨Complex.I ^ P.phase.val *
    (-1) ^ (∑ v ∈ univ.filter (fun v => v ∉ Set.range d), P.z v * z v).val, ?_⟩
  ext σ j
  rw [toMatrix_mul_apply, Matrix.smul_apply, ket_apply, ket_apply, smul_eq_mul]
  have h1 : (∀ v, v ∉ Set.range d → (σ + P.x) v = z v) ↔
      ∀ v, v ∉ Set.range d → σ v = (z + P.x) v := by
    refine forall₂_congr fun v _ => ⟨fun h => ?_, fun h => ?_⟩
    · rw [Pi.add_apply, ← h, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [Pi.add_apply, h, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  by_cases h : ∀ v, v ∉ Set.range d → (σ + P.x) v = z v
  · rw [ite_eq_left h, ite_eq_left (h1.1 h), toMatrix_mul_apply]
    have h3 : P.z ⬝ᵥ (σ + P.x) =
        (∑ v ∈ univ.filter (fun v => v ∉ Set.range d), P.z v * z v) +
          (res d P).z ⬝ᵥ ((fun x => σ (d x)) + (res d P).x) := by
      rw [dotProduct, ← sum_filter_not_add_sum_filter univ fun v => v ∈ Set.range d]
      congr 1
      · exact sum_congr rfl fun v hv => by rw [h v (mem_filter.1 hv).2]
      · rw [show (univ.filter fun v => v ∈ Set.range d) = univ.map d by
          ext v
          simp, sum_map]
        rfl
    have h4 : ∀ a b : F2, ((-1 : ℂ)) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
      intro a b
      rw [← pow_add, neg_one_pow_eq_pow_mod_two, ZMod.val_add,
        neg_one_pow_eq_pow_mod_two (R := ℂ) (n := a.val + b.val), Nat.mod_mod]
    rw [h3, h4, show (res d P).phase = 0 from rfl, ZMod.val_zero, pow_zero, one_mul]
    simp only [mul_assoc]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h1.2 h'), mul_zero, mul_zero]

/-- **A fault**: an arbitrary operator on the qubits `S` changes the basis states of the ancillas
in `S` and applies Pauli operators to the data qubits in `S`. -/
theorem mul_ket_mem_span {B : Matrix (V → F2) (V → F2) ℂ} {S : Finset V}
    (hB : Matrix.IsSupportedOn (X := fun _ : V => F2) B S) (z : V → F2)
    (T : Matrix (D → F2) J ℂ) :
    B * ket d z T ∈ Submodule.span ℂ {N | ∃ (z' : V → F2) (E : Pauli D),
      (∀ v, v ∉ S → z' v = z v) ∧ (∀ x, d x ∉ S → E.x x = 0 ∧ E.z x = 0) ∧
        N = ket d z' (toMatrix E * T)} := by
  have h : B ∈ Submodule.span ℂ (toMatrix '' {P : Pauli V | P.support ⊆ S}) := by
    rw [GenPauli.span_toMatrix_support_subset phaseChar isPrimitive_phaseChar_toPhase]
    exact hB
  clear hB
  induction h using Submodule.span_induction with
  | mem B hB' =>
    obtain ⟨P, hP, rfl⟩ := hB'
    have h0 : ∀ v, v ∉ S → P.x v = 0 ∧ P.z v = 0 := fun v hv => by
      have h1 := mt (fun h => hP (GenPauli.mem_support.2 h)) hv
      push Not at h1
      exact h1
    obtain ⟨c, hc⟩ := toMatrix_mul_ket (d := d) P z T
    rw [hc]
    refine Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, _, fun v hv => ?_, fun x hx => ?_, rfl⟩)
    · rw [Pi.add_apply, (h0 v hv).1, add_zero]
    · exact h0 _ hx
  | zero =>
    rw [Matrix.zero_mul]
    exact zero_mem _
  | add B B' _ _ h h' =>
    rw [Matrix.add_mul]
    exact add_mem h h'
  | smul c B _ h =>
    rw [Matrix.smul_mul]
    exact Submodule.smul_mem _ _ h

end Gates

end StabKit

end HilbertMB
