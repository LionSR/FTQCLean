/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.LabelledGates

/-!
# Changing the fault locations of a labelled stabilizer circuit

Zhou et al., arXiv:2406.17653v2, SI §"Logical Qubit Initialization and Frame Variables", describe
the outcome law of a noisy stabilizer circuit by its fault-free law and the record flips of the
faults. Two consequences let one change the noise model of a labelled circuit (`AFT.LOp`) without
redoing the analysis of its fault-free law:

* `AFT.LOp.SameSkel`: two labelled circuits with the same gates and measurements, in the same
  order, and arbitrary fault locations (of arbitrary mechanism types) in between. Their fault-free
  outcome laws agree and the records are read through the labels in the same way
  (`AFT.LOp.SameSkel.exists_eq`); hence deterministic detectors of one circuit are deterministic
  detectors of the other (`AFT.LOp.SameSkel.lmat_mulVec_eq_zero`), and Hermiticity of the
  measured operators transfers (`AFT.LOp.SameSkel.measHerm`).
* `AFT.LOp.SimEq`: two circuits whose forward Pauli-frame propagations agree for every input
  frame, for given fault configurations. This is closed under concatenation
  (`AFT.LOp.SimEq.append`, `AFT.LOp.SimEq.flatMap`) and holds for a circuit and its copy with
  relabelled mechanisms (`AFT.LOp.simEq_map`).
-/

open Matrix Pauli

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace LOp

variable {ι M M' Lbl : Type*}

/-- Relabelling the fault mechanisms of an operation. -/
def mapMech (φ : M → M') : LOp ι M Lbl → LOp ι M' Lbl
  | gate g => gate g
  | meas ℓ P => meas ℓ P
  | fault μ E => fault (φ μ) E

/-- **Two circuits with the same skeleton**: the same gates and measurements in the same order;
the fault locations, of arbitrary mechanism types, may differ. -/
inductive SameSkel : List (LOp ι M Lbl) → List (LOp ι M' Lbl) → Prop
  /-- The empty circuits. -/
  | nil : SameSkel [] []
  /-- A common gate. -/
  | gate (g : CliffordGate ι) {A : List (LOp ι M Lbl)} {B : List (LOp ι M' Lbl)} :
      SameSkel A B → SameSkel (LOp.gate g :: A) (LOp.gate g :: B)
  /-- A common measurement. -/
  | meas (ℓ : Lbl) (P : Pauli ι) {A : List (LOp ι M Lbl)} {B : List (LOp ι M' Lbl)} :
      SameSkel A B → SameSkel (LOp.meas ℓ P :: A) (LOp.meas ℓ P :: B)
  /-- A fault location of the first circuit. -/
  | faultL (μ : M) (E : Pauli ι) {A : List (LOp ι M Lbl)} {B : List (LOp ι M' Lbl)} :
      SameSkel A B → SameSkel (LOp.fault μ E :: A) B
  /-- A fault location of the second circuit. -/
  | faultR (μ : M') (E : Pauli ι) {A : List (LOp ι M Lbl)} {B : List (LOp ι M' Lbl)} :
      SameSkel A B → SameSkel A (LOp.fault μ E :: B)

namespace SameSkel

/-- Concatenation of circuits with the same skeleton. -/
theorem append {A A' : List (LOp ι M Lbl)} {B B' : List (LOp ι M' Lbl)} (h : SameSkel A B)
    (h' : SameSkel A' B') : SameSkel (A ++ A') (B ++ B') := by
  induction h with
  | nil => exact h'
  | gate g _ ih => exact .gate g ih
  | meas ℓ P _ ih => exact .meas ℓ P ih
  | faultL μ E _ ih => exact .faultL μ E ih
  | faultR μ E _ ih => exact .faultR μ E ih

/-- Fault locations added in front of the second circuit. -/
theorem faultsR {α : Type*} {A : List (LOp ι M Lbl)} {B : List (LOp ι M' Lbl)} (h : SameSkel A B)
    (L : List α) (f : α → M' × Pauli ι) : SameSkel A (faults L f ++ B) := by
  induction L with
  | nil => exact h
  | cons a L ih => exact .faultR _ _ ih

/-- Concatenation along a list of indices. -/
theorem flatMap {α : Type*} (l : List α) {f : α → List (LOp ι M Lbl)}
    {g : α → List (LOp ι M' Lbl)} (h : ∀ a ∈ l, SameSkel (f a) (g a)) :
    SameSkel (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end SameSkel

/-- A circuit and its copy with relabelled mechanisms have the same skeleton. -/
theorem sameSkel_map (φ : M → M') (A : List (LOp ι M Lbl)) :
    SameSkel A (A.map (mapMech φ)) := by
  induction A with
  | nil => exact .nil
  | cons op A ih =>
    cases op with
    | gate g => exact .gate g ih
    | meas ℓ P => exact .meas ℓ P ih
    | fault μ E => exact .faultR _ E (.faultL μ E ih)

/-- Hermiticity of the measured operators depends on the skeleton only. -/
theorem SameSkel.measHerm [Fintype ι] [DecidableEq ι] {A : List (LOp ι M Lbl)}
    {B : List (LOp ι M' Lbl)} (h : SameSkel A B) (hA : FOp.MeasHerm (circ A)) :
    FOp.MeasHerm (circ B) := by
  induction h with
  | nil => trivial
  | gate g _ ih => exact ih hA
  | meas ℓ P _ ih => exact ⟨hA.1, ih hA.2⟩
  | faultL μ E _ ih => exact ih hA
  | faultR μ E _ ih => exact ih hA

variable [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] [Fintype Lbl]

/-- **Circuits with the same skeleton have the same fault-free outcome law, read through the
labels.** For every record `v` of the second circuit there is a record `u` of the first with the
same labelled reading and the same fault-free stabilizer-simulation probability for every input
stabilizer group. -/
theorem SameSkel.exists_eq {A : List (LOp ι M Lbl)} {B : List (LOp ι M' Lbl)} (h : SameSkel A B) :
    ∀ v : Fin (FOp.nMeas (circ B)) → F2, ∃ u : Fin (FOp.nMeas (circ A)) → F2,
      push A u = push B v ∧ ∀ S, FOp.simP 0 (circ A) S u = FOp.simP 0 (circ B) S v := by
  induction h with
  | nil =>
    intro v
    refine ⟨v, rfl, fun S => ?_⟩
    rfl
  | gate g _ ih =>
    intro v
    obtain ⟨u, h1, h2⟩ := ih v
    exact ⟨u, h1, fun S => h2 _⟩
  | @meas ℓ P A B _ ih =>
    intro (v : Fin (FOp.nMeas (circ B) + 1) → F2)
    obtain ⟨u, h1, h2⟩ := ih (Fin.tail v)
    refine ⟨(Fin.cons (v 0) u : Fin (FOp.nMeas (circ A) + 1) → F2), ?_, fun S => ?_⟩
    · change Pi.single ℓ ((Fin.cons (v 0) u : Fin (FOp.nMeas (circ A) + 1) → F2) 0) +
          push A (Fin.tail (Fin.cons (v 0) u : Fin (FOp.nMeas (circ A) + 1) → F2)) =
        Pi.single ℓ (v 0) + push B (Fin.tail v)
      rw [Fin.cons_zero, Fin.tail_cons, h1]
    · change FOp.simP 0 (FOp.meas P :: circ A) S (Fin.cons (v 0) u) =
        FOp.simP 0 (FOp.meas P :: circ B) S v
      rw [FOp.simP_meas, FOp.simP_meas]
      have h0 : (Fin.cons (v 0) u : Fin (FOp.nMeas (circ A) + 1) → F2) 0 = v 0 := rfl
      have ht : Fin.tail (Fin.cons (v 0) u : Fin (FOp.nMeas (circ A) + 1) → F2) = u := rfl
      erw [h0, ht, h2, h2]
  | @faultL μ E A B _ ih =>
    intro v
    obtain ⟨u, h1, h2⟩ := ih v
    refine ⟨u, h1, fun S => ?_⟩
    exact (FOp.simP_fault_of_ne_one (e := 0) (μ := μ) (by simp) E (circ A) S u).trans (h2 S)
  | @faultR μ E A B _ ih =>
    intro v
    obtain ⟨u, h1, h2⟩ := ih v
    refine ⟨u, h1, fun S => ?_⟩
    exact (h2 S).trans (FOp.simP_fault_of_ne_one (e := 0) (μ := μ) (by simp) E (circ B) S v).symm

/-- **Deterministic detectors depend on the skeleton only.** If the parities `D` of the labels
vanish on every fault-free record of positive probability of one circuit, they do so for every
circuit with the same skeleton. -/
theorem SameSkel.lmat_mulVec_eq_zero {Det : Type*} {A : List (LOp ι M Lbl)}
    {B : List (LOp ι M' Lbl)} (h : SameSkel A B) (D : Det → Lbl → F2) {S : Subgroup (Pauli ι)}
    (hA : ∀ u, FOp.probR 0 (circ A) S u ≠ 0 → lmat A D *ᵥ u = 0) :
    ∀ v, FOp.probR 0 (circ B) S v ≠ 0 → lmat B D *ᵥ v = 0 := by
  intro v hv
  obtain ⟨u, hpush, hsim⟩ := h.exists_eq v
  have hu := hA u (by unfold FOp.probR; rw [hsim]; exact hv)
  funext d
  have hd := congrFun hu d
  rw [lmat_mulVec] at hd
  rw [lmat_mulVec, ← hpush]
  exact hd

/-! ### Equal forward propagation -/

/-- Forward propagation through a circuit with relabelled mechanisms. -/
theorem fwdS_lflip_map (φ : M → M') (e : M' → F2) (A : List (LOp ι M Lbl)) (s : Symp ι F2) :
    fwdS e (A.map (mapMech φ)) s = fwdS (e ∘ φ) A s ∧
      lflip e (A.map (mapMech φ)) s = lflip (e ∘ φ) A s := by
  induction A generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op A ih =>
    cases op with
    | gate g => exact ih _
    | fault μ E => exact ih _
    | meas ℓ P =>
      refine ⟨(ih s).1, ?_⟩
      change Pi.single ℓ _ + _ = Pi.single ℓ _ + _
      rw [(ih s).2]

/-- **Equal forward propagation**: the circuit `A` with the faults `e` and the circuit `A'` with the
faults `e'` carry every input frame to the same output frame and flip the same labelled records. -/
def SimEq (e : M → F2) (A : List (LOp ι M Lbl)) (e' : M' → F2) (A' : List (LOp ι M' Lbl)) :
    Prop :=
  ∀ s, fwdS e A s = fwdS e' A' s ∧ lflip e A s = lflip e' A' s

namespace SimEq

variable {e : M → F2} {e' : M' → F2}

/-- Concatenation. -/
theorem append {A B : List (LOp ι M Lbl)} {A' B' : List (LOp ι M' Lbl)} (h : SimEq e A e' A')
    (h' : SimEq e B e' B') : SimEq e (A ++ B) e' (A' ++ B') := by
  intro s
  rw [fwdS_append, fwdS_append, lflip_append, lflip_append, (h s).1, (h s).2,
    (h' _).1, (h' _).2]
  exact ⟨rfl, rfl⟩

/-- Concatenation along a list of indices. -/
theorem flatMap {α : Type*} (l : List α) {f : α → List (LOp ι M Lbl)}
    {g : α → List (LOp ι M' Lbl)} (h : ∀ a ∈ l, SimEq e (f a) e' (g a)) :
    SimEq e (l.flatMap f) e' (l.flatMap g) := by
  induction l with
  | nil => exact fun s => ⟨rfl, rfl⟩
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end SimEq

/-- **A circuit and its copy with relabelled mechanisms** propagate frames equally when the
configurations agree on the mechanisms of the circuit. -/
theorem simEq_map (φ : M' → M) {e : M → F2} {e' : M' → F2} (A : List (LOp ι M' Lbl))
    (h : ∀ μ E, fault μ E ∈ A → e (φ μ) = e' μ) : SimEq e (A.map (mapMech φ)) e' A := by
  intro s
  rw [(fwdS_lflip_map φ e A s).1, (fwdS_lflip_map φ e A s).2]
  obtain ⟨h1, h2⟩ := lflip_congr (e := e ∘ φ) (e' := e') A h s
  exact ⟨h2, h1⟩

end LOp

end AFT
