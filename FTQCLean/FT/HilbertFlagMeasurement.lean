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

`FTQCLean.FT.FlagCircuit` describes the flagged measurement circuit of Chao and Reichardt by the
effects of its single location faults, and `FTQCLean.FT.FlagPropagation` derives these effects
from its gates in the Pauli-frame model. This file builds the circuit as a concrete Hilbert-space
circuit with locations and proves that its Pauli branches realize the frame gadget
`FlagCircuit.gadget`, so that its fault-tolerance properties hold under arbitrary faults at the
locations of a fault path (Theorem 10.1, Corollary 10.2 of Gottesman,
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
`FlagCircuit.gadget` (`FlagCircuit.noisyRun_eq_gadget`). The ideal circuit maps `χ ⊗ |+⟩ ⊗ |0⟩`
to `χ ⊗ |00⟩ + M χ ⊗ |10⟩` with `M` the measured operator, the product of the controlled
operators (`FlagHilbert.idealProd_mulVec_inState`), and the measurements return the projection of
`χ` onto an eigenspace of `M`.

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
  C : FlagCircuit ι w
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
  · rw [FlagCircuit.gateOp, x_push]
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
  · rw [FlagCircuit.gateOp, z_push]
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
    · simp [emb, FlagCircuit.act, toSymp_liftD, H.toSymp_op, zA]
    · fin_cases j <;> simp [emb, FlagCircuit.act, toSymp_liftD, H.toSymp_op, zA]
    · simp [emb, FlagCircuit.act, toSymp_liftD, H.toSymp_op, zA]
    · fin_cases j <;> simp [emb, FlagCircuit.act, toSymp_liftD, H.toSymp_op, zA, add_comm]
  | flag =>
    rw [gateH, ctrlH_apply, form_zA, form_xF, emb_x_inr_zero, emb_z_inr_one]
    apply Symp.ext_xz <;> funext q <;> rcases q with i | j
    · simp [emb, FlagCircuit.act, zA, xF]
    · fin_cases j <;> simp [emb, FlagCircuit.act, zA, xF]
    · simp [emb, FlagCircuit.act, zA, xF]
    · fin_cases j <;> simp [emb, FlagCircuit.act, zA, xF, add_comm]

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
  cases L <;> rw [FlagCircuit.stepLoc, emb_add] <;>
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
    MultilinearMap ℂ (fun _ : FLoc w => Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ)
      (Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ) where
  toFun N := H.opProd N (FLoc.events w)
  map_update_add' _ L x y := H.opProd_update_add hS.nodup (hS.mem L) x y
  map_update_smul' _ L c x := H.opProd_update_smul hS.nodup (hS.mem L) c x

end FlagHCircuit

end Schedule

end FlagHilbert

end PauliFrame
