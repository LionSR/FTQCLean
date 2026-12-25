/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Determinism

/-!
# Hadamard duality of flat stabilizer circuits

Conjugating a circuit by a Hadamard gate on every qubit exchanges `X` and `Z`: a `CNOT` with
control `c` and target `t` becomes the `CNOT` with control `t` and target `c`, a measurement of `P`
becomes a measurement of the dual `P^H` (`X ↔ Z`), and a Pauli fault `E` becomes `E^H`. On the
level of symplectic classes this is the swap `Symp.hswap` of the `x` and `z` parts, which
preserves the symplectic form.

This file defines the Hadamard dual `hc c` of a circuit built from `CNOT`s, Pauli gates and Pauli
product measurements (`IsZInstr`), and shows that it has the same measurement record structure,
dual measured operators, dual Clifford propagation, the same fault flip vectors for dual faults,
dual back-propagated checks (`backPropSymp_hc`), the same commuting checks and the same detector
error model. Every statement about the decoding of `c` therefore transfers to `hc c`, with the
initial stabilizer code replaced by its dual.

## Main definitions

* `Symp.hswap`, `Pauli.hdual`: the Hadamard dual of symplectic vectors and Pauli operators.
* `FlatCircuit.hInstr`, `FlatCircuit.hc`: the Hadamard dual of instructions and circuits.
* `FlatCircuit.hMeas`: the identification of the measurements of `hc c` with those of `c`.

## Main results

* `FlatCircuit.measPauli_hc`, `FlatCircuit.measStep_hc`: measurements of the dual circuit.
* `FlatCircuit.hrel_cliffordBetween`: Clifford propagation in the dual circuit is dual.
* `FlatCircuit.pauliFlipVec_hc`: a dual fault flips the same measurements.
* `FlatCircuit.backPropSymp_hc`: dual back-propagated checks.
* `FlatCircuit.isCommutingCheck_hc`: commuting checks transfer.
-/

open Matrix

namespace Symp

variable {ι : Type*}

/-- The **Hadamard swap** of a symplectic vector: the `x` and `z` parts are exchanged. -/
def hswap (v : Symp ι F2) : Symp ι F2 := fun i => v i.swap

@[simp] theorem x_hswap (v : Symp ι F2) : x (hswap v) = z v := rfl

@[simp] theorem z_hswap (v : Symp ι F2) : z (hswap v) = x v := rfl

@[simp] theorem hswap_hswap (v : Symp ι F2) : hswap (hswap v) = v :=
  funext fun i => by simp [hswap]

@[simp] theorem hswap_add (v w : Symp ι F2) : hswap (v + w) = hswap v + hswap w := rfl

@[simp] theorem hswap_smul (a : F2) (v : Symp ι F2) : hswap (a • v) = a • hswap v := rfl

@[simp] theorem hswap_zero : hswap (0 : Symp ι F2) = 0 := rfl

/-- The Hadamard swap as a linear map. -/
def hswapL : Symp ι F2 →ₗ[F2] Symp ι F2 where
  toFun := hswap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem hswapL_apply (v : Symp ι F2) : hswapL v = hswap v := rfl

theorem hswap_sum {α : Type*} (s : Finset α) (f : α → Symp ι F2) :
    hswap (∑ a ∈ s, f a) = ∑ a ∈ s, hswap (f a) :=
  map_sum hswapL f s

theorem hswap_injective : Function.Injective (hswap : Symp ι F2 → Symp ι F2) :=
  fun v w h => by rw [← hswap_hswap v, h, hswap_hswap]

/-- The Hadamard swap preserves the symplectic form. -/
theorem form_hswap [Fintype ι] (v w : Symp ι F2) : form (hswap v) (hswap w) = form v w := by
  rw [form_apply, form_apply, x_hswap, z_hswap, x_hswap, z_hswap]
  have key : ∀ a b : F2, a - b = b - a := by decide
  rw [key, dotProduct_comm (x v), dotProduct_comm (z v)]

end Symp

open Symp

namespace Pauli

variable {ι : Type*}

/-- The **Hadamard dual** of a Pauli operator, as the phase-free operator of the swapped
symplectic class. -/
def hdual (P : Pauli ι) : Pauli ι := Pauli.ofSymp (hswap P.toSymp)

@[simp] theorem toSymp_hdual (P : Pauli ι) : (hdual P).toSymp = hswap P.toSymp :=
  GenPauli.toSymp_ofSymp _

end Pauli

open Pauli

namespace FlatCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hadamard dual of an instruction: `CNOT`s are reversed, Pauli gates and measured operators
are dualized. -/
def hInstr : CircuitInstr ι → CircuitInstr ι
  | .gate (.CNOT c t h) => .gate (.CNOT t c h.symm)
  | .gate (.pauli Q) => .gate (.pauli (hdual Q))
  | .gate g => .gate g
  | .mpp P => .mpp (hdual P)

/-- The **Hadamard dual** of a flat circuit. -/
def hc (c : FlatCircuit ι) : FlatCircuit ι := c.map hInstr

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem hc_nil : hc ([] : FlatCircuit ι) = [] := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem hc_cons (i : CircuitInstr ι) (c : FlatCircuit ι) :
    hc (i :: c) = hInstr i :: hc c := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem length_hc (c : FlatCircuit ι) : (hc c).length = c.length := List.length_map _

/-- `ψ` acts on symplectic classes as the Hadamard dual of `φ`. -/
def HRel (φ ψ : PauliAut ι) : Prop :=
  ∀ P Q : Pauli ι, Q.toSymp = hswap P.toSymp → (ψ Q).toSymp = hswap (φ P).toSymp

omit [DecidableEq ι] in
theorem toSymp_congr (φ : PauliAut ι) {R R' : Pauli ι} (h : R.toSymp = R'.toSymp) :
    (φ R).toSymp = (φ R').toSymp := by
  classical
  rw [PauliAut.toSymp_apply, PauliAut.toSymp_apply, h]

omit [DecidableEq ι] in
theorem HRel.one : HRel (1 : PauliAut ι) 1 := fun _ _ h => h

omit [DecidableEq ι] in
theorem HRel.mul {φ ψ φ' ψ' : PauliAut ι} (h : HRel φ ψ) (h' : HRel φ' ψ') :
    HRel (φ * φ') (ψ * ψ') := fun P Q hQ => h _ _ (h' P Q hQ)

omit [DecidableEq ι] in
theorem HRel.inv {φ ψ : PauliAut ι} (h : HRel φ ψ) : HRel φ⁻¹ ψ⁻¹ := by
  intro P Q hQ
  have key := h (φ⁻¹ P) (Pauli.ofSymp (hswap (φ⁻¹ P).toSymp)) (GenPauli.toSymp_ofSymp _)
  rw [PauliAut.apply_inv_apply, ← hQ] at key
  have := toSymp_congr ψ⁻¹ key
  rw [PauliAut.inv_apply_apply, GenPauli.toSymp_ofSymp] at this
  exact this.symm

omit [Fintype ι] in
theorem cnotFun_toSymp (c t : ι) (P : Pauli ι) :
    (Pauli.cnotFun c t P).toSymp =
      Symp.mk (Function.update (Symp.x P.toSymp) t (Symp.x P.toSymp t + Symp.x P.toSymp c))
        (Function.update (Symp.z P.toSymp) c (Symp.z P.toSymp c + Symp.z P.toSymp t)) := by
  simp [Pauli.cnotFun, GenPauli.toSymp]

/-- Every `IsZInstr` instruction is Hadamard dual to its dual. -/
theorem hrel_hInstr {i : CircuitInstr ι} (hi : i.IsZInstr) :
    HRel i.toPauliAut (hInstr i).toPauliAut := by
  intro P Q hQ
  rcases i with g | R
  · rcases g with j | j | ⟨c, t, h⟩ | ⟨a, b, h⟩ | R
    · exact hi.elim
    · exact hi.elim
    · simp only [hInstr, CircuitInstr.toPauliAut_gate, CliffordGate.toPauliAut_apply,
        CliffordGate.apply]
      rw [cnotFun_toSymp, cnotFun_toSymp, hQ]
      refine Symp.ext_xz ?_ ?_ <;> simp only [x_mk, z_mk, x_hswap, z_hswap]
    · exact hi.elim
    · simp only [hInstr, CircuitInstr.toPauliAut_gate, CliffordGate.toPauliAut_apply,
        CliffordGate.apply, GenPauli.toSymp_mul, GenPauli.toSymp_inv, hQ]
      ext k
      simp only [Pi.add_apply, Pi.neg_apply, hswap, toSymp_hdual]
  · simpa [hInstr] using hQ

theorem hrel_cliffordAut (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr) :
    HRel c.cliffordAut (hc c).cliffordAut := by
  induction c with
  | nil => exact HRel.one
  | cons i c ih =>
    simp only [cliffordAut_cons, hc_cons]
    exact (ih fun j hj => hc' j (List.mem_cons_of_mem _ hj)).mul
      (hrel_hInstr (hc' i List.mem_cons_self))

theorem hrel_cliffordPrefix (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr) (t : ℕ) :
    HRel (c.cliffordPrefix t) ((hc c).cliffordPrefix t) := by
  unfold cliffordPrefix
  rw [hc, ← List.map_take]
  exact hrel_cliffordAut _ fun i hi => hc' i (List.mem_of_mem_take hi)

/-- **Clifford propagation in the dual circuit is dual.** -/
theorem hrel_cliffordBetween (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr) (t₁ t₂ : ℕ) :
    HRel (c.cliffordBetween t₁ t₂) ((hc c).cliffordBetween t₁ t₂) :=
  (hrel_cliffordPrefix c hc' t₂).mul (hrel_cliffordPrefix c hc' t₁).inv

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem numMeas_hc (c : FlatCircuit ι) : numMeas (hc c) = numMeas c := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rcases i with g | P
    · rcases g with j | j | ⟨a, b, h⟩ | ⟨a, b, h⟩ | R <;> exact ih
    · exact congrArg (· + 1) ih

/-- The measurements of the dual circuit are those of the circuit. -/
def hMeas (c : FlatCircuit ι) : Fin (numMeas (hc c)) ≃ Fin (numMeas c) := finCongr (numMeas_hc c)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem hMeas_val (c : FlatCircuit ι) (m : Fin (numMeas (hc c))) :
    (hMeas c m).val = m.val := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **The measured operators of the dual circuit are dual.** -/
theorem measPauli_hc (c : FlatCircuit ι) (m : Fin (numMeas (hc c))) :
    measPauli (hc c) m = hdual (measPauli c (hMeas c m)) := by
  induction c with
  | nil => exact Fin.elim0 m
  | cons i c ih =>
    rcases i with g | P
    · rcases g with j | j | ⟨a, b, h⟩ | ⟨a, b, h⟩ | R <;> exact ih m
    · refine Fin.cases ?_ (fun m' => ?_) m
      · rfl
      · exact ih m'

omit [Fintype ι] [DecidableEq ι] in
/-- **The measurement steps of the dual circuit are those of the circuit.** -/
theorem measStep_hc (c : FlatCircuit ι) (m : Fin (numMeas (hc c))) :
    (measStep (hc c) m).val = (measStep c (hMeas c m)).val := by
  induction c with
  | nil => exact Fin.elim0 m
  | cons i c ih =>
    rcases i with g | P
    · rcases g with j | j | ⟨a, b, h⟩ | ⟨a, b, h⟩ | R <;>
        exact congrArg (· + 1) (ih m)
    · refine Fin.cases ?_ (fun m' => ?_) m
      · rfl
      · exact congrArg (· + 1) (ih m')

/-- **A dual fault flips the same measurements** in the dual circuit. -/
theorem pauliFlipVec_hc (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr)
    (t : Fin ((hc c).length + 1)) (E : Pauli ι) (m : Fin (numMeas (hc c))) :
    pauliFlipVec (hc c) t (hdual E) m =
      pauliFlipVec c ⟨t.val, by simpa using t.isLt⟩ E (hMeas c m) := by
  simp only [pauliFlipVec, measStep_hc]
  split_ifs
  · rw [hrel_cliffordBetween c hc' _ _ E (hdual E) (toSymp_hdual E), measPauli_hc, toSymp_hdual,
      form_hswap]
  · rfl

/-- The Hadamard dual of a fault model: the same mechanisms at the same steps, with dual Pauli
faults and the same readout flips. -/
def hFault {c : FlatCircuit ι} (Λ : FaultModel c) : FaultModel (hc c) where
  Mech := Λ.Mech
  step μ := ⟨(Λ.step μ).val, by have := (Λ.step μ).isLt; simp only [length_hc]; omega⟩
  pauli μ := hdual (Λ.pauli μ)
  roFlip μ m := Λ.roFlip μ (hMeas c m)

theorem flipVec_hFault {c : FlatCircuit ι} (hc' : ∀ i ∈ c, i.IsZInstr) (Λ : FaultModel c)
    (μ : Λ.Mech) : (hFault Λ).flipVec μ = fun m => Λ.flipVec μ (hMeas c m) := by
  funext m
  simp only [FaultModel.flipVec, Pi.add_apply]
  rw [show (hFault Λ).pauli μ = hdual (Λ.pauli μ) from rfl, pauliFlipVec_hc c hc']
  rfl

/-- The Hadamard dual of detector data: the same parities of the same measurements. -/
def hDet {c : FlatCircuit ι} {D O : Type*} [Fintype D] [Fintype O] (δ : DetectorData c D O) :
    DetectorData (hc c) D O where
  det d m := δ.det d (hMeas c m)
  obs o m := δ.obs o (hMeas c m)

/-- **The dual circuit has the same detector error model.** -/
theorem dem_hc {c : FlatCircuit ι} (hc' : ∀ i ∈ c, i.IsZInstr) {D O : Type*} [Fintype D]
    [Fintype O] (δ : DetectorData c D O) (Λ : FaultModel c) :
    dem (hc c) (hDet δ) (hFault Λ) = dem c δ Λ := by
  unfold dem
  congr 1
  · ext d μ
    change ∑ m, δ.det d (hMeas c m) * (hFault Λ).flipVec μ m = ∑ m, δ.det d m * Λ.flipVec μ m
    exact Fintype.sum_equiv (hMeas c) _ _ fun m => by
      rw [show (hFault Λ).flipVec μ m = _ from congrFun (flipVec_hFault hc' Λ μ) m]
  · ext o μ
    change ∑ m, δ.obs o (hMeas c m) * (hFault Λ).flipVec μ m = ∑ m, δ.obs o m * Λ.flipVec μ m
    exact Fintype.sum_equiv (hMeas c) _ _ fun m => by
      rw [show (hFault Λ).flipVec μ m = _ from congrFun (flipVec_hFault hc' Λ μ) m]

/-- **Back-propagated checks of the dual circuit are dual.** -/
theorem backPropSymp_hc (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr)
    (w : Fin (numMeas c) → F2) :
    backPropSymp (hc c) (fun m => w (hMeas c m)) = hswap (backPropSymp c w) := by
  simp only [backPropSymp, hswap_sum, hswap_smul]
  refine (Fintype.sum_equiv (hMeas c) _ _ fun m => ?_)
  rw [measStep_hc, (hrel_cliffordPrefix c hc' _).inv (measPauli c (hMeas c m))
    (measPauli (hc c) m) (by rw [measPauli_hc, toSymp_hdual])]

/-- Deterministic checks transfer to the dual circuit, with the dual initial code. -/
theorem deterministicCheck_hc (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr)
    {S S' : StabCode ι} (hS : ∀ v, v ∈ S'.hat ↔ hswap v ∈ S.hat) (w : Fin (numMeas c) → F2) :
    DeterministicCheck (hc c) S' (fun m => w (hMeas c m)) ↔ DeterministicCheck c S w := by
  unfold DeterministicCheck
  rw [backPropSymp_hc c hc', hS, hswap_hswap]

/-- **State-deterministic detector data transfer to the dual circuit.** -/
theorem isStateDeterministic_hc {c : FlatCircuit ι} (hc' : ∀ i ∈ c, i.IsZInstr) {D O : Type*}
    [Fintype D] [Fintype O] (δ : DetectorData c D O) {S S' : StabCode ι}
    (hS : ∀ v, v ∈ S'.hat ↔ hswap v ∈ S.hat) (h : δ.IsStateDeterministic S) :
    (hDet δ).IsStateDeterministic S' :=
  ⟨fun d => (deterministicCheck_hc c hc' hS (δ.det.row d)).2 (h.1 d),
    fun o => (deterministicCheck_hc c hc' hS (δ.obs.row o)).2 (h.2 o)⟩

end FlatCircuit

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Commuting checks transfer to the dual circuit.** -/
theorem isCommutingCheck_hc (c : FlatCircuit ι) (hc' : ∀ i ∈ c, i.IsZInstr)
    (w : Fin (numMeas c) → F2) :
    IsCommutingCheck (hc c) (fun m => w (hMeas c m)) ↔ IsCommutingCheck c w := by
  induction c with
  | nil => exact Iff.rfl
  | cons i c ih =>
    have hc'' : ∀ j ∈ c, j.IsZInstr := fun j hj => hc' j (List.mem_cons_of_mem _ hj)
    rcases i with g | P
    · rcases g with j | j | ⟨a, b, h⟩ | ⟨a, b, h⟩ | R <;> exact ih hc'' w
    · have h1 : backPropSymp (hc c) (fun m => w (hMeas c m).succ) =
          hswap (backPropSymp c fun k => w k.succ) := backPropSymp_hc c hc'' (fun k => w k.succ)
      refine and_congr ?_ (ih hc'' (fun k => w k.succ))
      change form (backPropSymp (hc c) fun m => w (hMeas c m).succ) (hdual P).toSymp = 0 ↔ _
      rw [h1, toSymp_hdual, form_hswap]

omit [DecidableEq ι] in
/-- Measurement hermiticity of the dual circuit. -/
theorem measHermitian_hc (c : FlatCircuit ι)
    (h : ∀ m, (hdual (measPauli c m)).IsHermitian) : MeasHermitian (hc c) :=
  (measHermitian_iff _).2 fun m => by rw [measPauli_hc]; exact h _

end FlatCircuit
