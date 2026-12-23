/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagPropagation
import FTQCLean.FT.HilbertShorEC
import FTQCLean.FT.HilbertCatMeasurement

/-!
# The flagged measurement circuit in Hilbert space

`FTQCLean.FT.LocationFlagCircuit` describes the flagged measurement circuit of Chao and Reichardt by
the effects of its single location faults, and `FTQCLean.FT.FlagPropagation` derives these effects
from its gates in the Pauli-frame model. This file builds the circuit as a concrete Hilbert-space
circuit with locations and proves that its Pauli branches realize the frame gadget
`LocationFlagCircuit.gadget`, so that its fault-tolerance properties hold under arbitrary faults at
the locations of a fault path (Theorem 10.1, Corollary 10.2 of Gottesman,
`LocGadget.krausOp_mem_of_forall_pauli`).

## The model

* **Register.** The data qubits `ι`, the ancilla `a = inr 0` and the flag `f = inr 1`:
  `ι ⊕ Fin 2`.
* **Gates.** The controlled gate `k` is the controlled Pauli with control observable `Z_a` and
  target the Hermitian data operator `op k` of a layer of controlled operators
  (`AncCircuit.CtrlLayer`) whose vectors are the controlled Paulis of the frame circuit; the flag
  gate is `CNOT(a → f)`, the controlled gate with control `Z_a` and target `X_f`
  (`CatMeasCircuit.ctrlMat`). Both are Clifford gates up to a phase
  (`CatMeasCircuit.ctrlMat_pushes`), with the symplectic actions of the frame model
  (`FlagHilbert.emb_act`).
* **The circuit** (`FlagHilbert.flagMeasCircuit`): `a` prepared in `|+⟩` and `f` in `|0⟩`
  (unnormalized, `FlagHilbert.inState`), the locations of the schedule `FLoc.events` in order,
  each gate followed by its fault operator and each measurement preceded by its fault operator,
  then the `X` measurement of `a` with the record `o` and the `Z` measurement of `f` with the
  record `r` (`FlagHilbert.read`). The value is the Kraus operator for the records, from the data
  block to the data block; it is multilinear in the fault operators because every location occurs
  exactly once in the schedule.

The proof pushes all Pauli operators of a Pauli branch through the gates to the measurements
(`FlagHilbert.opProd_mul_sympMat`): the resulting frame is the noisy run of the frame model
(`FlagHilbert.foldV_emb`), whose data error, outcome flip and flag are those of
`LocationFlagCircuit.gadget` (`LocationFlagCircuit.noisyRun_eq_gadget`). The ideal circuit maps
`χ ⊗ |+⟩ ⊗ |0⟩` to `χ ⊗ |00⟩ + M χ ⊗ |10⟩` with `M` the measured operator, the product of the
controlled operators (`FlagHilbert.idealProd_mulVec_inState`), and the measurements return the
projection of `χ` onto an eigenspace of `M`.

## Main statements

* `PauliFrame.FlagHilbert.flagMeas_chain`: a Pauli branch of the circuit on `E χ`.
* `PauliFrame.FlagHilbert.flagMeasCircuit_realizes`: on states fixed by the measured operator
  (the codewords, when it is a stabilizer), the Pauli branches on a fault path `Φ` realize the
  frame transition `C.gadget.out` with `#Φ` faults, consistently with the records: a nonzero
  branch reports the outcome `C.gadget.bit` and the flag `C.gadget.flag`.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329, Figure 1; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Theorem 10.1, Corollary 10.2.
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### The gates -/

section Gates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The `Z` operator of the ancilla, the control observable of every gate. -/
def zA : Symp (ι ⊕ Fin 2) F2 := Symp.mk 0 (Pi.single (Sum.inr 0) 1)

/-- The `X` operator of the flag, the target of the flag gates. -/
def xF : Symp (ι ⊕ Fin 2) F2 := Symp.mk (Pi.single (Sum.inr 1) 1) 0

/-- A data Pauli operator on the register. -/
def liftD (P : Pauli ι) : Pauli (ι ⊕ Fin 2) := glueP (Equiv.refl _) P 1

omit [DecidableEq ι] in
theorem liftD_isHermitian {P : Pauli ι} (hP : P.IsHermitian) : (liftD P).IsHermitian := by
  rw [Pauli.isHermitian_iff_phase] at hP ⊢
  have hdot : (liftD P).z ⬝ᵥ (liftD P).x = P.z ⬝ᵥ P.x := by
    simp [liftD, glueP, dotProduct, Fintype.sum_sum_type]
  rw [hdot]
  exact hP

omit [Fintype ι] [DecidableEq ι] in
theorem toSymp_liftD (P : Pauli ι) :
    (liftD P).toSymp = Symp.mk (Sum.elim (Symp.x P.toSymp) 0) (Sum.elim (Symp.z P.toSymp) 0) := by
  apply Symp.ext_xz <;> funext q <;> rcases q with i | k <;>
    simp [liftD, glueP, GenPauli.toSymp]

/-- The frame of the register as a symplectic vector: the data part, then the ancilla and the
flag. -/
def emb (F : FFrame ι) : Symp (ι ⊕ Fin 2) F2 :=
  Symp.mk (Sum.elim (Symp.x F.data) ![F.xa, F.xf]) (Sum.elim (Symp.z F.data) ![F.za, F.zf])

omit [DecidableEq ι] in
theorem emb_add (F G : FFrame ι) : emb (F + G) = emb F + emb G := by
  apply Symp.ext_xz <;> funext q <;> rcases q with i | k
  · simp [emb]
  · fin_cases k <;> simp [emb]
  · simp [emb]
  · fin_cases k <;> simp [emb]

theorem form_zA (v : Symp (ι ⊕ Fin 2) F2) : Symp.form v zA = Symp.x v (Sum.inr 0) := by
  rw [Symp.form_eq_add]
  simp [zA, dotProduct_single]

theorem form_xF (v : Symp (ι ⊕ Fin 2) F2) : Symp.form v xF = Symp.z v (Sum.inr 1) := by
  rw [Symp.form_eq_add]
  simp [xF, single_dotProduct]

omit [DecidableEq ι] in
theorem form_liftD (v : Symp (ι ⊕ Fin 2) F2) (P : Pauli ι) :
    Symp.form v (liftD P).toSymp =
      Symp.form (Symp.mk (fun i => Symp.x v (Sum.inl i)) fun i => Symp.z v (Sum.inl i))
        P.toSymp := by
  rw [Symp.form_eq_add, Symp.form_eq_add, toSymp_liftD]
  simp [dotProduct, Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
theorem emb_x_inr_zero (F : FFrame ι) : Symp.x (emb F) (Sum.inr 0) = F.xa := rfl
omit [DecidableEq ι] in
theorem emb_z_inr_zero (F : FFrame ι) : Symp.z (emb F) (Sum.inr 0) = F.za := rfl
omit [DecidableEq ι] in
theorem emb_x_inr_one (F : FFrame ι) : Symp.x (emb F) (Sum.inr 1) = F.xf := rfl
omit [DecidableEq ι] in
theorem emb_z_inr_one (F : FFrame ι) : Symp.z (emb F) (Sum.inr 1) = F.zf := rfl

omit [DecidableEq ι] in
theorem emb_data (F : FFrame ι) :
    Symp.mk (fun i => Symp.x (emb F) (Sum.inl i)) (fun i => Symp.z (emb F) (Sum.inl i)) =
      F.data := by
  apply Symp.ext_xz <;> funext i <;> rfl

/-- **A circuit with its controlled operators**: the frame circuit `C` and a layer of Hermitian
controlled operators whose vectors are its controlled Paulis. -/
structure FlagHCircuit (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) where
  /-- The frame circuit. -/
  C : LocationFlagCircuit ι w
  /-- The controlled operators. -/
  L : CtrlLayer ι (Fin w)
  /-- The controlled operator of gate `k` has the vector of the controlled Pauli of gate `k`. -/
  toSymp_op : ∀ k, (L.op k).toSymp = C.gateOp k

namespace FlagHCircuit

variable (H : FlagHCircuit ι w)

/-- The matrix of a gate: the controlled operator `op k` or `X_f`, controlled by `Z_a`. -/
noncomputable def gateMat : FGate w → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ
  | .ctrl k => ctrlMat (Pauli.toMatrix (Pauli.herm zA)) (Pauli.toMatrix (liftD (H.L.op k)))
  | .flag => ctrlMat (Pauli.toMatrix (Pauli.herm zA)) (Pauli.toMatrix (Pauli.herm xF))

/-- The symplectic action of a gate. -/
noncomputable def gateH : FGate w → Symp (ι ⊕ Fin 2) F2 →ₗ[F2] Symp (ι ⊕ Fin 2) F2
  | .ctrl k => ctrlH zA (liftD (H.L.op k)).toSymp
  | .flag => ctrlH zA xF

theorem form_zA_liftD (P : Pauli ι) :
    Symp.form (zA : Symp (ι ⊕ Fin 2) F2) (liftD P).toSymp = 0 := by
  rw [Symp.form_comm, form_zA, toSymp_liftD]
  rfl

theorem form_zA_xF : Symp.form (zA : Symp (ι ⊕ Fin 2) F2) xF = 0 := by
  rw [form_xF]
  simp [zA]

/-- **The gates are Clifford gates up to a phase.** -/
theorem gateMat_pushes (g : FGate w) : Pushes (H.gateMat g) (H.gateH g) := by
  cases g with
  | ctrl k =>
    have := ctrlMat_pushes (Pauli.isHermitian_herm (zA : Symp (ι ⊕ Fin 2) F2))
      (liftD_isHermitian (H.L.isHermitian k))
      (by rw [Pauli.toSymp_herm]; exact form_zA_liftD _)
    rwa [Pauli.toSymp_herm] at this
  | flag =>
    have := ctrlMat_pushes (Pauli.isHermitian_herm (zA : Symp (ι ⊕ Fin 2) F2))
      (Pauli.isHermitian_herm (xF : Symp (ι ⊕ Fin 2) F2))
      (by rw [Pauli.toSymp_herm, Pauli.toSymp_herm]; exact form_zA_xF)
    rwa [Pauli.toSymp_herm, Pauli.toSymp_herm] at this

theorem gateOp_eq (k : Fin w) :
    H.C.gateOp k = Symp.mk (Pi.single (H.C.pos k) (Symp.x H.C.ctrl k))
      (Pi.single (H.C.pos k) (Symp.z H.C.ctrl k)) := by
  apply Symp.ext_xz <;> funext i
  · rw [LocationFlagCircuit.gateOp, x_push]
    by_cases hi : ∃ k', H.C.pos k' = i
    · obtain ⟨k', rfl⟩ := hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = H.C.pos k') = {k'} by
        ext k''; simp [H.C.pos_injective.eq_iff], sum_singleton]
      by_cases hk : k' = k
      · subst hk
        simp [mask]
      · simp [mask, hk, H.C.pos_injective.ne hk]
    · simp only [not_exists] at hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = i) = ∅ by
        ext k''; simp [hi k''], sum_empty]
      rw [Symp.x_mk, Pi.single_eq_of_ne fun h => hi k h.symm]
  · rw [LocationFlagCircuit.gateOp, z_push]
    by_cases hi : ∃ k', H.C.pos k' = i
    · obtain ⟨k', rfl⟩ := hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = H.C.pos k') = {k'} by
        ext k''; simp [H.C.pos_injective.eq_iff], sum_singleton]
      by_cases hk : k' = k
      · subst hk
        simp [mask]
      · simp [mask, hk, H.C.pos_injective.ne hk]
    · simp only [not_exists] at hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = i) = ∅ by
        ext k''; simp [hi k''], sum_empty]
      rw [Symp.z_mk, Pi.single_eq_of_ne fun h => hi k h.symm]

/-- **The gates act on the register frame as in the frame model.** -/
theorem emb_act (g : FGate w) (F : FFrame ι) :
    emb (H.C.act g F) = emb F + H.gateH g (emb F) := by
  cases g with
  | ctrl k =>
    rw [gateH, ctrlH_apply, form_zA, emb_x_inr_zero, form_liftD, emb_data, H.toSymp_op]
    apply Symp.ext_xz <;> funext q <;> rcases q with i | j
    · simp [emb, LocationFlagCircuit.act, toSymp_liftD, H.toSymp_op, zA]
    · fin_cases j <;> simp [emb, LocationFlagCircuit.act, toSymp_liftD, H.toSymp_op, zA]
    · simp [emb, LocationFlagCircuit.act, toSymp_liftD, H.toSymp_op, zA]
    · fin_cases j <;> simp [emb, LocationFlagCircuit.act, toSymp_liftD, H.toSymp_op, zA, add_comm]
  | flag =>
    rw [gateH, ctrlH_apply, form_zA, form_xF, emb_x_inr_zero, emb_z_inr_one]
    apply Symp.ext_xz <;> funext q <;> rcases q with i | j
    · simp [emb, LocationFlagCircuit.act, zA, xF]
    · fin_cases j <;> simp [emb, LocationFlagCircuit.act, zA, xF]
    · simp [emb, LocationFlagCircuit.act, zA, xF]
    · fin_cases j <;> simp [emb, LocationFlagCircuit.act, zA, xF, add_comm]

end FlagHCircuit

end Gates

/-! ### The schedule as a product of gates and faults -/

section Schedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

namespace FlagHCircuit

variable (H : FlagHCircuit ι w)

/-- The matrix of a location: its gate, if any. -/
noncomputable def locMat (L : FLoc w) : Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ :=
  match L.gate? with
  | some g => H.gateMat g
  | none => 1

/-- The symplectic action of a location. -/
noncomputable def locH (L : FLoc w) : Symp (ι ⊕ Fin 2) F2 →ₗ[F2] Symp (ι ⊕ Fin 2) F2 :=
  match L.gate? with
  | some g => H.gateH g
  | none => 0

theorem locMat_pushes (L : FLoc w) : Pushes (H.locMat L) (H.locH L) := by
  unfold locMat locH
  rcases L.gate? with _ | g
  · intro v
    exact ⟨1, by simp⟩
  · exact H.gateMat_pushes g

/-- The frame model's step of a location acts on the register frame as the location, followed
by its fault. -/
theorem emb_stepLoc (φ : FLoc w → LocFault) (F : FFrame ι) (L : FLoc w) :
    emb (H.C.stepLoc φ F L) = emb F + H.locH L (emb F) + emb (H.C.faultFrame L (φ L)) := by
  cases L <;> rw [LocationFlagCircuit.stepLoc, emb_add] <;>
    simp only [FLoc.gate?, locH, H.emb_act, LinearMap.zero_apply, add_zero]

/-- **The operator of a list of locations** with the fault operators `N`: each location's
matrix followed by its fault operator, the first location acting first. -/
noncomputable def opProd (N : FLoc w → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ) :
    List (FLoc w) → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ
  | [] => 1
  | L :: Ls => opProd N Ls * (N L * H.locMat L)

/-- The register frame after a list of locations with the Pauli faults `p`. -/
noncomputable def foldV (p : FLoc w → Symp (ι ⊕ Fin 2) F2) :
    List (FLoc w) → Symp (ι ⊕ Fin 2) F2 → Symp (ι ⊕ Fin 2) F2
  | [], v => v
  | L :: Ls, v => foldV p Ls (v + H.locH L v + p L)

/-- **Pushing the Pauli operators to the end.** A Pauli branch of the operator of a list of
locations, after the Pauli operator `v`, is a multiple of the Pauli operator of the final frame
followed by the ideal operator of the locations. -/
theorem opProd_mul_sympMat (P : FLoc w → Pauli (ι ⊕ Fin 2)) (Ls : List (FLoc w))
    (v : Symp (ι ⊕ Fin 2) F2) :
    ∃ c : ℂ, H.opProd (fun L => Pauli.toMatrix (P L)) Ls * sympMat v =
      c • (sympMat (H.foldV (fun L => (P L).toSymp) Ls v) * H.opProd (fun _ => 1) Ls) := by
  induction Ls generalizing v with
  | nil => exact ⟨1, by simp [opProd, foldV]⟩
  | cons L Ls ih =>
    obtain ⟨c₁, hc₁⟩ := H.locMat_pushes L v
    obtain ⟨c₂, hc₂⟩ := toMatrix_eq_smul_ofSymp (P L)
    obtain ⟨c₃, hc₃⟩ := toMatrix_ofSymp_mul (P L).toSymp (v + H.locH L v)
    obtain ⟨c₄, hc₄⟩ := ih ((P L).toSymp + (v + H.locH L v))
    refine ⟨c₁ * c₂ * c₃ * c₄, ?_⟩
    have hf : H.foldV (fun L => (P L).toSymp) (L :: Ls) v =
        H.foldV (fun L => (P L).toSymp) Ls ((P L).toSymp + (v + H.locH L v)) := by
      change H.foldV _ Ls _ = _
      rw [add_comm (v + H.locH L v)]
    rw [hf]
    calc H.opProd (fun L => Pauli.toMatrix (P L)) (L :: Ls) * sympMat v
        = H.opProd (fun L => Pauli.toMatrix (P L)) Ls *
            (Pauli.toMatrix (P L) * (H.locMat L * sympMat v)) := by
          simp only [opProd, Matrix.mul_assoc]
      _ = (c₁ * c₂) • (H.opProd (fun L => Pauli.toMatrix (P L)) Ls *
            (sympMat (P L).toSymp * sympMat (v + H.locH L v) * H.locMat L)) := by
          rw [hc₁, hc₂]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (c₁ * c₂ * c₃) • (H.opProd (fun L => Pauli.toMatrix (P L)) Ls *
            sympMat ((P L).toSymp + (v + H.locH L v)) * H.locMat L) := by
          rw [hc₃]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = _ := by
          rw [hc₄]
          simp only [opProd, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, Matrix.one_mul]

/-- **The register frame follows the noisy run of the frame model** when the Pauli fault of
every location is the frame of its local fault. -/
theorem foldV_emb {p : FLoc w → Symp (ι ⊕ Fin 2) F2} {φ : FLoc w → LocFault}
    (Ls : List (FLoc w)) (hp : ∀ L ∈ Ls, emb (H.C.faultFrame L (φ L)) = p L) (F : FFrame ι) :
    H.foldV p Ls (emb F) = emb (H.C.noisy φ Ls F) := by
  induction Ls generalizing F with
  | nil => rfl
  | cons L Ls ih =>
    change H.foldV p Ls _ = emb (H.C.noisy φ Ls (H.C.stepLoc φ F L))
    rw [← ih (fun L' hL' => hp L' (List.mem_cons_of_mem L hL')), H.emb_stepLoc,
      hp L List.mem_cons_self]

theorem opProd_update_notMem {N : FLoc w → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    [DecidableEq (FLoc w)] {L : FLoc w} {Ls : List (FLoc w)} (h : L ∉ Ls) (x) :
    H.opProd (Function.update N L x) Ls = H.opProd N Ls := by
  induction Ls with
  | nil => rfl
  | cons L' Ls ih =>
    rw [List.mem_cons, not_or] at h
    simp only [opProd]
    rw [ih h.2, Function.update_of_ne (Ne.symm h.1)]

theorem opProd_update_add {N : FLoc w → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    [DecidableEq (FLoc w)] {L : FLoc w} {Ls : List (FLoc w)} (hn : Ls.Nodup) (h : L ∈ Ls)
    (x y) : H.opProd (Function.update N L (x + y)) Ls =
      H.opProd (Function.update N L x) Ls + H.opProd (Function.update N L y) Ls := by
  induction Ls with
  | nil => exact absurd h List.not_mem_nil
  | cons L' Ls ih =>
    rw [List.nodup_cons] at hn
    simp only [opProd]
    by_cases hL : L' = L
    · subst hL
      rw [H.opProd_update_notMem hn.1, H.opProd_update_notMem hn.1,
        H.opProd_update_notMem hn.1, Function.update_self, Function.update_self,
        Function.update_self, Matrix.add_mul, Matrix.mul_add]
    · rw [Function.update_of_ne hL, Function.update_of_ne hL, Function.update_of_ne hL,
        ih hn.2 ((List.mem_cons.1 h).resolve_left (Ne.symm hL)), Matrix.add_mul]

theorem opProd_update_smul {N : FLoc w → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    [DecidableEq (FLoc w)] {L : FLoc w} {Ls : List (FLoc w)} (hn : Ls.Nodup) (h : L ∈ Ls)
    (c : ℂ) (x) : H.opProd (Function.update N L (c • x)) Ls =
      c • H.opProd (Function.update N L x) Ls := by
  induction Ls with
  | nil => exact absurd h List.not_mem_nil
  | cons L' Ls ih =>
    rw [List.nodup_cons] at hn
    simp only [opProd]
    by_cases hL : L' = L
    · subst hL
      rw [H.opProd_update_notMem hn.1, H.opProd_update_notMem hn.1, Function.update_self,
        Function.update_self, Matrix.smul_mul, Matrix.mul_smul]
    · rw [Function.update_of_ne hL, Function.update_of_ne hL,
        ih hn.2 ((List.mem_cons.1 h).resolve_left (Ne.symm hL)), Matrix.smul_mul]

/-- **The circuit body as a multilinear map** of the fault operators: every location occurs
exactly once in the schedule. -/
noncomputable def bodyML (hS : ScheduleOK w) :
    MultilinearMap (RingHom.id ℂ) (fun _ : FLoc w => Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ)
      (Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ) where
  toFun N := H.opProd N (FLoc.events w)
  map_update_add' _ L x y := H.opProd_update_add hS.nodup (hS.mem L) x y
  map_update_smul' _ L c x := H.opProd_update_smul hS.nodup (hS.mem L) c x

end FlagHCircuit

end Schedule

/-! ### The ideal circuit -/

section Ideal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- A product state of the data and of the ancilla and flag. -/
noncomputable abbrev tens (φ : (ι → F2) → ℂ) (γ : (Fin 2 → F2) → ℂ) : (ι ⊕ Fin 2 → F2) → ℂ :=
  tensor (Equiv.refl (ι ⊕ Fin 2)) φ γ

omit [Fintype ι] [DecidableEq ι] in
theorem tens_add_right (φ : (ι → F2) → ℂ) (γ γ' : (Fin 2 → F2) → ℂ) :
    tens φ (γ + γ') = tens φ γ + tens φ γ' := by
  funext t
  simp [tensor, mul_add]

theorem toMatrix_zA_mulVec (φ : (ι → F2) → ℂ) (c : Fin 2 → F2) :
    Pauli.toMatrix (Pauli.herm (zA : Symp (ι ⊕ Fin 2) F2)) *ᵥ tens φ (Pi.single c 1) =
      sgn (c 0) • tens φ (Pi.single c 1) :=
  toMatrix_herm_ctlVec_mulVec (ι := ι) (κ := Fin 2) 0 φ c

theorem toMatrix_liftD_mulVec (P : Pauli ι) (φ : (ι → F2) → ℂ) (γ : (Fin 2 → F2) → ℂ) :
    Pauli.toMatrix (liftD P) *ᵥ tens φ γ = tens (Pauli.toMatrix P *ᵥ φ) γ := by
  have h := toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ Fin 2)) P
    (P₂ := (1 : Pauli (Fin 2))) rfl φ γ
  rw [map_one, Matrix.one_mulVec] at h
  exact h.symm

omit [Fintype ι] [DecidableEq ι] in
theorem toMatrix_mulVec_single_of_z {Q : Type*} [Fintype Q] [DecidableEq Q] {P : Pauli Q}
    (hz : P.z = 0) (hp : P.phase = 0) (c : Q → F2) :
    Pauli.toMatrix P *ᵥ (Pi.single c 1 : (Q → F2) → ℂ) = Pi.single (c + P.x) 1 := by
  funext t
  rw [toMatrix_mulVec_apply, hz, hp]
  simp only [zero_dotProduct, sgn_zero, AddChar.map_zero_eq_one, one_mul, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h
    rw [← h, add_assoc, f2_add_self, add_zero]
  · intro h
    rw [h, add_assoc, f2_add_self, add_zero]

theorem toMatrix_xF_mulVec (φ : (ι → F2) → ℂ) (c : Fin 2 → F2) :
    Pauli.toMatrix (Pauli.herm (xF : Symp (ι ⊕ Fin 2) F2)) *ᵥ tens φ (Pi.single c 1) =
      tens φ (Pi.single (c + Pi.single 1 1) 1) := by
  rw [toMatrix_mulVec_tensor]
  have h1 : pullP (⇑(Equiv.refl (ι ⊕ Fin 2)) ∘ Sum.inl) (Pauli.herm (xF : Symp (ι ⊕ Fin 2) F2))
      = 1 := by
    ext i
    · simp [pullP, xF]
    · simp [pullP, xF]
    · change ((Pauli.numY (xF : Symp (ι ⊕ Fin 2) F2) : ℕ) : ZMod 4) = 0
      rw [Pauli.numY, Finset.card_eq_zero.2]
      · rfl
      · rw [Finset.filter_eq_empty_iff]
        intro q _ h
        simp [xF] at h
  rw [h1, map_one, Matrix.one_mulVec, toMatrix_mulVec_single_of_z]
  · congr 2
    funext b
    simp [pullP0, xF, Pi.single_apply]
  · funext b
    simp [pullP0, xF]
  · rfl

namespace FlagHCircuit

variable (H : FlagHCircuit ι w)

theorem gateMat_ctrl_mulVec (k : Fin w) (φ : (ι → F2) → ℂ) (c : Fin 2 → F2) :
    H.gateMat (.ctrl k) *ᵥ tens φ (Pi.single c 1) =
      tens (if c 0 = 1 then Pauli.toMatrix (H.L.op k) *ᵥ φ else φ) (Pi.single c 1) := by
  rw [gateMat, ctrlMat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, toMatrix_liftD_mulVec,
    toMatrix_zA_mulVec, toMatrix_zA_mulVec]
  funext t
  rcases F2.eq_zero_or_eq_one (c 0) with h | h <;>
    simp only [h, sgn_zero, sgn_one, one_smul, neg_one_smul, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul, zero_ne_one, ↓reduceIte] <;> ring

theorem gateMat_flag_mulVec (φ : (ι → F2) → ℂ) (c : Fin 2 → F2) :
    H.gateMat .flag *ᵥ tens φ (Pi.single c 1) =
      tens φ (Pi.single (if c 0 = 1 then c + Pi.single 1 1 else c) 1) := by
  rw [gateMat, ctrlMat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, toMatrix_xF_mulVec,
    toMatrix_zA_mulVec, toMatrix_zA_mulVec]
  have hc : (c + (Pi.single 1 1 : Fin 2 → F2)) 0 = c 0 := by simp
  rw [hc]
  funext t
  rcases F2.eq_zero_or_eq_one (c 0) with h | h <;>
    simp only [h, sgn_zero, sgn_one, one_smul, neg_one_smul, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul, zero_ne_one, ↓reduceIte] <;> ring

theorem word_single (k : Fin w) : H.L.word (Pi.single k 1) = H.L.op k := by
  unfold CtrlLayer.word
  refine Eq.trans (Finset.noncommProd_erase_mul univ (mem_univ k) _
    (fun a _ b _ _ => H.L.factor_commute _ _ a b)).symm ?_
  have h1 : ∀ hc, (univ.erase k).noncommProd (fun a => H.L.factor (Pi.single k 1) a) hc = 1 :=
    fun hc => (Finset.noncommProd_eq_pow_card _ _ _ 1 fun k' hk' => by
      simp [CtrlLayer.factor, Finset.ne_of_mem_erase hk']).trans (one_pow _)
  refine (congrArg (· * H.L.factor (Pi.single k 1) k) (h1 _)).trans ?_
  simp [CtrlLayer.factor]

/-- The gates of a location leave the data alone when the ancilla is in `|0⟩`. -/
theorem opProd_one_mulVec_zero (Ls : List (FLoc w)) (φ : (ι → F2) → ℂ) {c : Fin 2 → F2}
    (hc : c 0 = 0) : H.opProd (fun _ => 1) Ls *ᵥ tens φ (Pi.single c 1) =
      tens φ (Pi.single c 1) := by
  induction Ls with
  | nil => simp [opProd]
  | cons L Ls ih =>
    simp only [opProd, Matrix.one_mul]
    rw [← Matrix.mulVec_mulVec]
    have hL : H.locMat L *ᵥ tens φ (Pi.single c 1) = tens φ (Pi.single c 1) := by
      rcases L with _ | _ | k | i | _ | _ <;>
        simp [locMat, FLoc.gate?, gateMat_ctrl_mulVec, gateMat_flag_mulVec, hc]
    rw [hL, ih]

/-- **The gates of a list of locations when the ancilla is in `|1⟩`**: the data picks up the
controlled operators (each counted modulo two) and the flag is flipped once per flag gate. -/
theorem opProd_one_mulVec_one (Ls : List (FLoc w)) (φ : (ι → F2) → ℂ) {c : Fin 2 → F2}
    (hc : c 0 = 1) : H.opProd (fun _ => 1) Ls *ᵥ tens φ (Pi.single c 1) =
      tens (Pauli.toMatrix (H.L.word (FGate.ind (FLoc.gates Ls))) *ᵥ φ)
        (Pi.single (c + FGate.nflag (FLoc.gates Ls) • Pi.single 1 1) 1) := by
  induction Ls generalizing φ c with
  | nil => simp [opProd, FLoc.gates, FGate.ind_nil, FGate.nflag, CtrlLayer.word_zero]
  | cons L Ls ih =>
    simp only [opProd, Matrix.one_mul]
    rw [← Matrix.mulVec_mulVec]
    rcases L with _ | _ | k | i | _ | _
    · simp only [locMat, FLoc.gate?, Matrix.one_mulVec]
      exact ih φ hc
    · simp only [locMat, FLoc.gate?, Matrix.one_mulVec]
      exact ih φ hc
    · simp only [locMat, FLoc.gate?]
      rw [gateMat_ctrl_mulVec]
      simp only [hc, ↓reduceIte]
      rw [ih _ hc, Matrix.mulVec_mulVec, ← map_mul]
      have hg : FLoc.gates (FLoc.gate k :: Ls) = FGate.ctrl k :: FLoc.gates Ls := rfl
      rw [hg, FGate.ind_cons_ctrl, FGate.nflag_cons_ctrl, add_comm (Pi.single k 1),
        CtrlLayer.word_add, word_single]
    · simp only [locMat, FLoc.gate?]
      have hc' : (c + (Pi.single 1 1 : Fin 2 → F2)) 0 = 1 := by simp [hc]
      rw [gateMat_flag_mulVec]
      simp only [hc, ↓reduceIte]
      rw [ih _ hc']
      have hg : FLoc.gates (FLoc.cnot i :: Ls) = FGate.flag :: FLoc.gates Ls := rfl
      rw [hg, FGate.ind_cons_flag, FGate.nflag_cons_flag, add_smul, one_smul, add_assoc]
    · simp only [locMat, FLoc.gate?, Matrix.one_mulVec]
      exact ih φ hc
    · simp only [locMat, FLoc.gate?, Matrix.one_mulVec]
      exact ih φ hc

/-- The measured operator: the product of the controlled operators. -/
noncomputable def measOp : Pauli ι := H.L.word 1

theorem measOp_isHermitian : H.measOp.IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, measOp, ← CtrlLayer.word_add]
  have : (1 : Fin w → F2) + 1 = 0 := by
    funext k
    exact f2_add_self 1
  rw [this, CtrlLayer.word_zero]

theorem toSymp_measOp : H.measOp.toSymp = H.C.pauli := by
  rw [measOp, CtrlLayer.toSymp_word]
  simp only [Pi.one_apply, one_smul, H.toSymp_op, LocationFlagCircuit.gateOp, ← map_sum]
  rw [LocationFlagCircuit.pauli]
  congr 1
  apply Symp.ext_xz <;> funext j <;> simp [mask, Finset.sum_apply, Pi.single_apply]

/-- The input state of the ancilla and the flag: `a` in `|0⟩ + |1⟩`, `f` in `|0⟩`
(unnormalized). -/
noncomputable def inState : (Fin 2 → F2) → ℂ := Pi.single ![0, 0] 1 + Pi.single ![1, 0] 1

/-- **The ideal circuit** maps `χ ⊗ (|0⟩ + |1⟩) ⊗ |0⟩` to `χ ⊗ |00⟩ + M χ ⊗ |10⟩`. -/
theorem idealProd_mulVec_inState (hS : ScheduleOK w) (χ : (ι → F2) → ℂ) :
    H.opProd (fun _ => 1) (FLoc.events w) *ᵥ tens χ inState =
      tens χ (Pi.single ![0, 0] 1) + tens (Pauli.toMatrix H.measOp *ᵥ χ) (Pi.single ![1, 0] 1) := by
  rw [inState, tens_add_right, Matrix.mulVec_add, H.opProd_one_mulVec_zero _ _ rfl,
    H.opProd_one_mulVec_one _ _ rfl, hS.ind_all, hS.nflag_all, zero_smul, add_zero]
  rfl

end FlagHCircuit

/-! ### The measurements of the ancilla and the flag -/

/-- The amplitude `⟨o| H |a⟩` of the `X` measurement of the ancilla. -/
noncomputable def hadA (o a : F2) : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (o * a)

/-- The `X` measurement of the ancilla with the record `o` and the `Z` measurement of the flag
with the record `r`, keeping the data, as a linear map. -/
noncomputable def readLin (o r : F2) : ((ι ⊕ Fin 2 → F2) → ℂ) →ₗ[ℂ] ((ι → F2) → ℂ) where
  toFun Ψ d := ∑ a : F2, hadA o a * Ψ (Sum.elim d ![a, r])
  map_add' Ψ Ψ' := by
    funext d
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Ψ := by
    funext d
    simp [Finset.mul_sum, mul_left_comm]

/-- The Kraus operator of the measurements of the ancilla and the flag. -/
noncomputable def read (o r : F2) : Matrix (ι → F2) (ι ⊕ Fin 2 → F2) ℂ :=
  LinearMap.toMatrix' (readLin o r)

theorem read_mulVec (o r : F2) (Ψ : (ι ⊕ Fin 2 → F2) → ℂ) (d : ι → F2) :
    (read o r *ᵥ Ψ) d = ∑ a : F2, hadA o a * Ψ (Sum.elim d ![a, r]) := by
  rw [read, LinearMap.toMatrix'_mulVec]
  rfl

end Ideal

/-! ### Evaluating the measurements -/

section Read

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem sum_F2 (f : F2 → ℂ) : ∑ a : F2, f a = f 0 + f 1 := Fin.sum_univ_two f

omit [Fintype ι] [DecidableEq ι] in
theorem single_vec2 (c : Fin 2 → F2) (a r : F2) :
    (Pi.single c (1 : ℂ) : (Fin 2 → F2) → ℂ) ![a, r] = if a = c 0 ∧ r = c 1 then 1 else 0 := by
  rw [Pi.single_apply]
  congr 1
  apply propext
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext j
    fin_cases j <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vec2_add (a r : F2) (v : Fin 2 → F2) : ![a, r] + v = ![a + v 0, r + v 1] := by
  funext j
  fin_cases j <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem dotProduct_vec2 (v : Fin 2 → F2) (a r : F2) : v ⬝ᵥ ![a, r] = v 0 * a + v 1 * r := by
  simp [dotProduct, Fin.sum_univ_two]

/-- **The measurements on the output of the ideal circuit**, for a state fixed by the measured
operator: the ancilla reports `0` and the flag `0`. -/
theorem read_ideal (b f : F2) {M : Pauli ι} {χ : (ι → F2) → ℂ}
    (hχ : Pauli.toMatrix M *ᵥ χ = χ) :
    read b f *ᵥ (tens χ (Pi.single ![0, 0] 1) + tens (Pauli.toMatrix M *ᵥ χ) (Pi.single ![1, 0] 1))
      = (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if f = 0 then 1 else 0) * (if b = 0 then 1 else 0)) •
        χ := by
  rw [hχ]
  funext d
  rw [read_mulVec, sum_F2, Pi.smul_apply, smul_eq_mul]
  change hadA b 0 * (χ d * (Pi.single ![0, 0] (1 : ℂ) : (Fin 2 → F2) → ℂ) ![0, f] +
      χ d * (Pi.single ![1, 0] (1 : ℂ) : (Fin 2 → F2) → ℂ) ![0, f]) +
    hadA b 1 * (χ d * (Pi.single ![0, 0] (1 : ℂ) : (Fin 2 → F2) → ℂ) ![1, f] +
      χ d * (Pi.single ![1, 0] (1 : ℂ) : (Fin 2 → F2) → ℂ) ![1, f]) = _
  simp only [single_vec2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hadA]
  rcases F2.eq_zero_or_eq_one f with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sgn_one, two_mul, add_mul]

/-- **A Pauli operator before the measurements** shifts the outcome of the ancilla by its `Z`
part there and the outcome of the flag by its `X` part there, multiplies by a sign independent
of the state and acts on the data by its part there. -/
theorem read_mulVec_toMatrix (o r : F2) (P : Pauli (ι ⊕ Fin 2)) (Ψ : (ι ⊕ Fin 2 → F2) → ℂ) :
    read o r *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn (o * P.x (Sum.inr 0)) *
          sgn (P.z (Sum.inr 1) * (r + P.x (Sum.inr 1)))) •
        (Pauli.toMatrix (pullP0 Sum.inl P) *ᵥ
          (read (o + P.z (Sum.inr 0)) (r + P.x (Sum.inr 1)) *ᵥ Ψ)) := by
  funext d
  rw [read_mulVec, Pi.smul_apply, toMatrix_mulVec_apply, read_mulVec, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (P.x (Sum.inr 0)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addRight, toMatrix_mulVec_apply, elim_add, dotProduct_elim, vec2_add,
    dotProduct_vec2, sgn_add, pullP0_phase, pullP0_x, pullP0_z, AddChar.map_zero_eq_one, one_mul,
    Function.comp_def, hadA, add_assoc, f2_add_self, add_zero, mul_add, add_mul]
  ring

end Read

/-! ### The circuit -/

section Circuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

namespace FlagHCircuit

variable (H : FlagHCircuit ι w)

/-- The qubits of the locations: the ancilla, the flag, and the data qubit of each controlled
gate. -/
def locSupp : FLoc w → Finset (ι ⊕ Fin 2)
  | .prepA => {Sum.inr 0}
  | .prepF => {Sum.inr 1}
  | .gate k => {Sum.inr 0, Sum.inl (H.C.pos k)}
  | .cnot _ => {Sum.inr 0, Sum.inr 1}
  | .measA => {Sum.inr 0}
  | .measF => {Sum.inr 1}

/-- The local fault of the frame model read off a Pauli operator at a location. -/
def locFault : FLoc w → Pauli (ι ⊕ Fin 2) → LocFault
  | .prepA, P => ![P.x (Sum.inr 0), P.z (Sum.inr 0), 0, 0]
  | .prepF, P => ![0, 0, P.x (Sum.inr 1), P.z (Sum.inr 1)]
  | .gate k, P => ![P.x (Sum.inr 0), P.z (Sum.inr 0), P.x (Sum.inl (H.C.pos k)),
      P.z (Sum.inl (H.C.pos k))]
  | .cnot _, P => ![P.x (Sum.inr 0), P.z (Sum.inr 0), P.x (Sum.inr 1), P.z (Sum.inr 1)]
  | .measA, P => ![P.z (Sum.inr 0), P.x (Sum.inr 0), 0, 0]
  | .measF, P => ![P.x (Sum.inr 1), P.z (Sum.inr 1), 0, 0]

theorem locFault_one (L : FLoc w) : H.locFault L 1 = 0 := by
  funext j
  cases L <;> fin_cases j <;> rfl

theorem push_single1 (k : Fin w) (u v : F2) :
    push H.C.pos (single1 k u v) = Symp.mk (Pi.single (H.C.pos k) u) (Pi.single (H.C.pos k) v) := by
  apply Symp.ext_xz <;> funext i
  · rw [x_push]
    by_cases hi : ∃ k', H.C.pos k' = i
    · obtain ⟨k', rfl⟩ := hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = H.C.pos k') = {k'} by
        ext k''; simp [H.C.pos_injective.eq_iff], sum_singleton]
      by_cases hk : k' = k
      · subst hk
        simp [single1]
      · simp [single1, hk, H.C.pos_injective.ne hk]
    · simp only [not_exists] at hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = i) = ∅ by
        ext k''; simp [hi k''], sum_empty]
      rw [Symp.x_mk, Pi.single_eq_of_ne fun h => hi k h.symm]
  · rw [z_push]
    by_cases hi : ∃ k', H.C.pos k' = i
    · obtain ⟨k', rfl⟩ := hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = H.C.pos k') = {k'} by
        ext k''; simp [H.C.pos_injective.eq_iff], sum_singleton]
      by_cases hk : k' = k
      · subst hk
        simp [single1]
      · simp [single1, hk, H.C.pos_injective.ne hk]
    · simp only [not_exists] at hi
      rw [show (univ.filter fun k'' => H.C.pos k'' = i) = ∅ by
        ext k''; simp [hi k''], sum_empty]
      rw [Symp.z_mk, Pi.single_eq_of_ne fun h => hi k h.symm]

/-- **The frame of the local fault read off a Pauli operator on the qubits of a location is the
vector of the operator.** -/
theorem emb_faultFrame_locFault (L : FLoc w) {P : Pauli (ι ⊕ Fin 2)}
    (hP : P.support ⊆ H.locSupp L) : emb (H.C.faultFrame L (H.locFault L P)) = P.toSymp := by
  have hx : ∀ q, q ∉ H.locSupp L → 0 = P.x q := fun q hq =>
    (pauli_eq_zero_of_support fun h => hq (hP h)).1.symm
  have hz : ∀ q, q ∉ H.locSupp L → 0 = P.z q := fun q hq =>
    (pauli_eq_zero_of_support fun h => hq (hP h)).2.symm
  apply Symp.ext_xz <;> funext q <;> rcases q with i | j
  · rcases L with _ | _ | k | i' | _ | _ <;>
      simp only [emb, LocationFlagCircuit.faultFrame, locFault, Symp.x_mk, Sum.elim_inl, map_zero,
        Pi.zero_apply, GenPauli.x_toSymp]
    all_goals try (apply hx; simp [locSupp])
    rw [push_single1, Symp.x_mk]
    by_cases hi : i = H.C.pos k
    · subst hi
      simp
    · rw [Pi.single_eq_of_ne hi]
      exact hx _ (by simp [locSupp, hi])
  · rcases L with _ | _ | k | i' | _ | _ <;> fin_cases j <;>
      first | rfl | (apply hx; simp [locSupp])
  · rcases L with _ | _ | k | i' | _ | _ <;>
      simp only [emb, LocationFlagCircuit.faultFrame, locFault, Symp.z_mk, Sum.elim_inl, map_zero,
        Pi.zero_apply, GenPauli.z_toSymp]
    all_goals try (apply hz; simp [locSupp])
    rw [push_single1, Symp.z_mk]
    by_cases hi : i = H.C.pos k
    · subst hi
      simp
    · rw [Pi.single_eq_of_ne hi]
      exact hz _ (by simp [locSupp, hi])
  · rcases L with _ | _ | k | i' | _ | _ <;> fin_cases j <;>
      first | rfl | (apply hz; simp [locSupp])

/-- The bilinear readout `M ↦ (⟨o|_X ⊗ ⟨r|_Z) M (· ⊗ |+⟩ ⊗ |0⟩)`. -/
noncomputable def readout (o r : F2) :
    Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun M := read o r * M * embed2 inState
  map_add' M M' := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- **The flagged measurement circuit in Hilbert space** for the records `o` of the ancilla and
`r` of the flag (Chao and Reichardt, Figure 1): the ancilla in `|+⟩` and the flag in `|0⟩`, the
controlled operators controlled by the ancilla with the two flag gates after gates `0` and
`w - 2`, the `X` measurement of the ancilla and the `Z` measurement of the flag. Every
preparation, gate and measurement is a location with an arbitrary fault operator. The value is
the Kraus operator for the records, from the data block to the data block. -/
noncomputable def flagMeasCircuit (hS : ScheduleOK w) (o r : F2) :
    LocGadget (ι ⊕ Fin 2) (FLoc w) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := H.locSupp
  eval := (readout o r).compMultilinearMap (H.bodyML hS)

theorem flagMeasCircuit_pauliBranch (hS : ScheduleOK w) (o r : F2)
    (P : FLoc w → Pauli (ι ⊕ Fin 2)) :
    (H.flagMeasCircuit hS o r).pauliBranch P =
      read o r * H.opProd (fun L => Pauli.toMatrix (P L)) (FLoc.events w) * embed2 inState :=
  rfl

end FlagHCircuit

end Circuit

/-! ### Realization of the frame gadget -/

section Realize

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem f2_eq_of_add_eq_zero : ∀ a b : F2, a + b = 0 → b = a := by decide

namespace FlagHCircuit

variable (H : FlagHCircuit ι w)

omit [DecidableEq ι] in
/-- The input frame on the register is the data frame. -/
theorem toSymp_liftD_ofSymp (e : Symp ι F2) :
    (liftD (GenPauli.ofSymp e : Pauli ι)).toSymp = emb (LocationFlagCircuit.input e) := by
  rw [toSymp_liftD, GenPauli.toSymp_ofSymp]
  apply Symp.ext_xz <;> funext q <;> rcases q with i | j
  · rfl
  · fin_cases j <;> rfl
  · rfl
  · fin_cases j <;> rfl

/-- **A Pauli branch of the flagged measurement circuit on `E χ`**: an amplitude independent of
`χ`, times the indicators that the records are the outcome and the flag of the frame branch, times
the frame state of the data error of the branch, for every state `χ` fixed by the measured
operator. -/
theorem flagMeas_chain (hS : ScheduleOK w) (o r : F2) {Φ : Finset (FLoc w)}
    {P : FLoc w → Pauli (ι ⊕ Fin 2)} (hP : (H.flagMeasCircuit hS o r).IsPauliFault Φ P)
    (e : Symp ι F2) : ∃ c : ℂ, ∀ χ : (ι → F2) → ℂ, Pauli.toMatrix H.measOp *ᵥ χ = χ →
      (H.flagMeasCircuit hS o r).pauliBranch P *ᵥ frameState e χ =
        (c * (if r + H.C.gadget.flag (fun L => H.locFault L (P L)) = 0 then 1 else 0) *
            (if o + H.C.gadget.bit e (fun L => H.locFault L (P L)) = 0 then 1 else 0)) •
          frameState (H.C.gadget.out e fun L => H.locFault L (P L)) χ := by
  set φ : FLoc w → LocFault := fun L => H.locFault L (P L) with hφ
  set Vf := H.C.noisy φ (FLoc.events w) (LocationFlagCircuit.input e) with hVf
  have hrun := H.C.noisyRun_eq_gadget hS e φ
  have hp : ∀ L ∈ FLoc.events w, emb (H.C.faultFrame L (φ L)) = (P L).toSymp := by
    intro L _
    by_cases hL : L ∈ Φ
    · exact H.emb_faultFrame_locFault L (hP.1 L hL)
    · refine H.emb_faultFrame_locFault L ?_
      rw [hP.2 L hL]
      intro q hq
      rw [GenPauli.mem_support] at hq
      simp at hq
  have hfold := H.foldV_emb (FLoc.events w) hp (LocationFlagCircuit.input e)
  obtain ⟨c₀, hc₀⟩ := toMatrix_eq_smul_ofSymp (liftD (GenPauli.ofSymp e : Pauli ι))
  obtain ⟨c₁, hc₁⟩ := H.opProd_mul_sympMat P (FLoc.events w) (emb (LocationFlagCircuit.input e))
  set Q : Pauli (ι ⊕ Fin 2) := GenPauli.ofSymp (emb Vf) with hQ
  refine ⟨c₀ * c₁ * (Pauli.phaseChar Q.phase * sgn (o * Q.x (Sum.inr 0)) *
    sgn (Q.z (Sum.inr 1) * (r + Q.x (Sum.inr 1)))) * (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹),
    fun χ hχ => ?_⟩
  have hin : embed2 inState *ᵥ frameState e χ =
      c₀ • (sympMat (emb (LocationFlagCircuit.input e)) *ᵥ tens χ inState) := by
    have h := toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ Fin 2)) (GenPauli.ofSymp e : Pauli ι)
      (P₂ := (1 : Pauli (Fin 2))) rfl χ inState
    rw [map_one, Matrix.one_mulVec] at h
    rw [embed2_mulVec, frameState, h]
    change Pauli.toMatrix (liftD (GenPauli.ofSymp e : Pauli ι)) *ᵥ _ = _
    rw [hc₀, Matrix.smul_mulVec, toSymp_liftD_ofSymp]
  have hpull : pullP0 Sum.inl Q = GenPauli.ofSymp Vf.data := by
    ext i <;> rfl
  rw [flagMeasCircuit_pauliBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hin,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hc₁, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    H.idealProd_mulVec_inState hS, hfold, Matrix.mulVec_smul, Matrix.mulVec_smul]
  change c₀ • c₁ • (read o r *ᵥ (Pauli.toMatrix Q *ᵥ _)) = _
  rw [read_mulVec_toMatrix, hpull, read_ideal _ _ hχ]
  change c₀ • c₁ • (_ • (Pauli.toMatrix (GenPauli.ofSymp Vf.data) *ᵥ
    ((2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if r + Vf.xf = 0 then 1 else 0) *
      (if o + Vf.za = 0 then 1 else 0)) • χ))) = _
  rw [hrun.1, hrun.2.1, hrun.2.2, Matrix.mulVec_smul, smul_smul, smul_smul, smul_smul, frameState]
  refine congrArg (fun z : ℂ => z • _) ?_
  ring

/-- **The flagged measurement circuit realizes the frame gadget.** On states fixed by the
measured operator (for instance the codewords, when it is a stabilizer), every Pauli branch of the
circuit on a fault path `Φ` realizes the frame transition `C.gadget.out` with `#Φ` faults, and a
nonzero branch reports the outcome `C.gadget.bit` and the flag `C.gadget.flag` of its frame
branch. -/
theorem flagMeasCircuit_realizes (hS : ScheduleOK w) (o r : F2) {X : Set ((ι → F2) → ℂ)}
    (hX : ∀ χ ∈ X, Pauli.toMatrix H.measOp *ᵥ χ = χ) {Φ : Finset (FLoc w)}
    {P : FLoc w → Pauli (ι ⊕ Fin 2)} (hP : (H.flagMeasCircuit hS o r).IsPauliFault Φ P) :
    RealizesTr X H.C.gadget.out (fun e φ => H.C.gadget.bit e φ = o ∧ H.C.gadget.flag φ = r)
      H.C.gadget.faults Φ.card ((H.flagMeasCircuit hS o r).pauliBranch P) := by
  intro e
  obtain ⟨c, hc⟩ := H.flagMeas_chain hS o r hP e
  refine ⟨fun L => H.locFault L (P L), ?_, _, fun hne => ?_, fun χ hχ => hc χ (hX χ hχ)⟩
  · change (univ.filter fun L => H.locFault L (P L) ≠ 0).card ≤ Φ.card
    refine Finset.card_le_card fun L hL => ?_
    by_contra hΦ
    rw [Finset.mem_filter] at hL
    exact hL.2 (by rw [hP.2 L hΦ, locFault_one])
  · constructor
    · by_contra hb
      have hb' : ¬ (o + H.C.gadget.bit e (fun L => H.locFault L (P L)) = 0) := fun h =>
        hb (f2_eq_of_add_eq_zero _ _ h)
      exact hne (by simp [hb'])
    · by_contra hf
      have hf' : ¬ (r + H.C.gadget.flag (fun L => H.locFault L (P L)) = 0) := fun h =>
        hf (f2_eq_of_add_eq_zero _ _ h)
      exact hne (by simp [hf'])

end FlagHCircuit

end Realize

end FlagHilbert

end PauliFrame
