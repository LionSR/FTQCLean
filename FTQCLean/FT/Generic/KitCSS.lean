/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NearestNeighborAdaptive
import FTQCLean.FT.Generic.KitBase
import FTQCLean.FT.Tower.DistillLift

/-!
# The gate alphabet of the CSS circuits, with an exchange of two qubits

The locations of the CSS circuits (`CSSTower.Op`) as shapes of a gate alphabet (`Kit.Alphabet`):
preparation and measurement in the `Z` and in the `X` basis, `CNOT` and wait, with the Kraus
operators `CSSTower.baseKraus` of these circuits, and the exchange of two qubits, by which a qubit
moves to a neighbouring site. A program over this alphabet acts on a register in which the qubits
of a CSS circuit have places `κ`, the other systems in `|0⟩`: its locations act on the state of the
register as the locations of the circuit on the state of its qubits (`Kit.lift_baseKraus_mul_isoM`),
and an exchange with an empty place moves a qubit (`Kit.lift_swap_mul_isoM`).

## Main definitions

* `Kit.CSSSh`: the shapes of the CSS locations and the exchange.
* `Kit.cssAlphabet`: **the gate alphabet.**

## Main statements

* `Kit.lift_baseKraus_mul_isoM`, `Kit.lift_swap_mul_isoM`: the locations on the places of the
  qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 12.3 and 15.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip CSSTower MInj

namespace Kit

/-! ### The alphabet -/

/-- **The shapes of the CSS locations**: preparation of `|0⟩` or `|+⟩`, `CNOT`, measurement of `Z`
or `X`, wait, and the exchange of two qubits. -/
inductive CSSSh : Type
  /-- The preparation of `|0⟩` (`false`) or of `|+⟩` (`true`). -/
  | prep (β : Bool)
  /-- The `CNOT` from the first qubit to the second one. -/
  | cx
  /-- The measurement of `Z` (`false`) or of `X` (`true`). -/
  | meas (β : Bool)
  /-- The wait location. -/
  | wait
  /-- The exchange of two qubits. -/
  | swap

namespace CSSSh

/-- The number of qubits of a location. -/
def ar : CSSSh → ℕ
  | cx | swap => 2
  | prep _ | meas _ | wait => 1

/-- The outcomes: the bit found by a preparation, the measured bit. -/
def O : CSSSh → Type
  | prep _ | meas _ => Bool
  | cx | wait | swap => Unit

instance instFintypeO : ∀ σ : CSSSh, Fintype σ.O
  | prep _ | meas _ => inferInstanceAs (Fintype Bool)
  | cx | wait | swap => inferInstanceAs (Fintype Unit)

instance instDecEqO : ∀ σ : CSSSh, DecidableEq σ.O
  | prep _ | meas _ => inferInstanceAs (DecidableEq Bool)
  | cx | wait | swap => inferInstanceAs (DecidableEq Unit)

/-- The outcome of a location as a bit. -/
def bit : ∀ σ : CSSSh, σ.O → Bool
  | prep _, m | meas _, m => m
  | cx, _ | wait, _ | swap, _ => false

/-- The visible outcomes: the measured bit. -/
def Ov : CSSSh → Type
  | meas _ => Bool
  | prep _ | cx | wait | swap => Unit

/-- The visible part of an outcome. -/
def vis : ∀ σ : CSSSh, σ.O → σ.Ov
  | meas _, m => m
  | prep _, _ | cx, _ | wait, _ | swap, _ => ()

/-- An outcome with a given visible part. -/
def rep : ∀ σ : CSSSh, σ.Ov → σ.O
  | meas _, m => m
  | prep _, _ => false
  | cx, _ | wait, _ | swap, _ => ()

/-- **The Kraus operator of an outcome**: those of the CSS circuits, and the exchange. -/
noncomputable def gate : ∀ σ : CSSSh, σ.O → Matrix (Fin σ.ar → F2) (Fin σ.ar → F2) ℂ
  | prep β, m => baseKraus β (.prep (0 : Fin 1)) m
  | cx, _ => Clifford.cnot (0 : Fin 2) (1 : Fin 2)
  | meas β, m => baseKraus β (.meas (0 : Fin 1)) m
  | wait, _ => (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)
  | swap, _ => Clifford.swap (0 : Fin 2) (1 : Fin 2)

end CSSSh

/-- The operators with the two effects `(1 ± P) / 2` of a Pauli operator form a projective
instrument. -/
theorem isProj_of_measProj {n : ℕ} {P : Pauli (Fin n)} (hP : P.IsHermitian)
    (h0 : ∀ b, Pauli.measProj P b ≠ 0) {K : Bool → Matrix (Fin n → F2) (Fin n → F2) ℂ}
    (h : ∀ m, (K m)ᴴ * K m = Pauli.measProj P (F2.ofBool m)) : (KFam.mk Bool K).IsProj := by
  have h1 := AncillaMeas.measProj_zero_add_measProj_one P
  refine ⟨?_, fun m hm => h0 (F2.ofBool m) ?_, fun a b hab => ?_⟩
  · change ∑ m, (K m)ᴴ * K m = 1
    rw [Fintype.sum_bool, h, h, add_comm]
    exact h1
  · rw [← h, show K m = 0 from hm, Matrix.mul_zero]
  · change (K a)ᴴ * K a * ((K b)ᴴ * K b) = 0
    rw [h, h]
    have h2 := Pauli.measProj_mul_self hP
    cases a <;> cases b
    · exact absurd rfl hab
    · change Pauli.measProj P 0 * Pauli.measProj P 1 = 0
      rw [eq_sub_of_add_eq h1, Matrix.sub_mul, Matrix.one_mul, h2, sub_self]
    · change Pauli.measProj P 1 * Pauli.measProj P 0 = 0
      rw [eq_sub_of_add_eq' h1, Matrix.sub_mul, Matrix.one_mul, h2, sub_self]
    · exact absurd rfl hab

theorem measProj_Z_ne_zero (b : F2) : Pauli.measProj (Pauli.Z (0 : Fin 1)) b ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h fun _ => b) fun _ => b
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    · rw [measProj_Z] at h1
      norm_num [pmat_apply, funext_iff] at h1

theorem measProj_X_ne_zero (b : F2) : Pauli.measProj (Pauli.X (0 : Fin 1)) b ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h fun _ => 0) fun _ => 0
  rw [measProj_X] at h1
  norm_num [pmat_apply, funext_iff] at h1

theorem isProj_baseKraus_meas (β : Bool) :
    (KFam.mk Bool (baseKraus β (.meas (0 : Fin 1)))).IsProj := by
  cases β
  · exact isProj_of_measProj (Pauli.isHermitian_Z 0) measProj_Z_ne_zero fun m =>
      AncillaMeas.conjTranspose_measProj_mul_self (Pauli.isHermitian_Z 0) _
  · exact isProj_of_measProj (Pauli.isHermitian_X 0) measProj_X_ne_zero fun m =>
      AncillaMeas.conjTranspose_measProj_mul_self (Pauli.isHermitian_X 0) _

theorem isProj_baseKraus_prep (β : Bool) :
    (KFam.mk Bool (baseKraus β (.prep (0 : Fin 1)))).IsProj := by
  have h : ∀ (a b : Fin 1 → F2) (M : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ),
      (pmat a b * M)ᴴ * (pmat a b * M) = Mᴴ * M := fun a b M => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pmat _ _)ᴴ,
      pmat_conjTranspose_mul_self, Matrix.one_mul]
  cases β
  · exact isProj_of_measProj (Pauli.isHermitian_Z 0) measProj_Z_ne_zero fun m => (h _ _ _).trans
      (AncillaMeas.conjTranspose_measProj_mul_self (Pauli.isHermitian_Z 0) _)
  · exact isProj_of_measProj (Pauli.isHermitian_X 0) measProj_X_ne_zero fun m => (h _ _ _).trans
      (AncillaMeas.conjTranspose_measProj_mul_self (Pauli.isHermitian_X 0) _)

theorem CSSSh.gate_proj : ∀ σ : CSSSh, (KFam.mk σ.O σ.gate).IsProj
  | prep β => isProj_baseKraus_prep β
  | cx => KFam.isProj_unitFam (Matrix.mem_unitaryGroup_iff'.mp
      (Clifford.cnot_mem_unitaryGroup (by decide : (0 : Fin 2) ≠ 1)))
  | meas β => isProj_baseKraus_meas β
  | wait => KFam.isProj_unitFam (Matrix.mem_unitaryGroup_iff'.mp
      (one_mem (Matrix.unitaryGroup (Fin 1 → F2) ℂ)))
  | swap => KFam.isProj_unitFam (Matrix.mem_unitaryGroup_iff'.mp
      (CRec.swap_mem_unitaryGroup (by decide : (0 : Fin 2) ≠ 1)))

/-- **The gate alphabet of the CSS circuits with an exchange** (Gottesman, Definition 10.1): the
results of a circuit are the outcomes of its measurements, kept in the classical memory. -/
noncomputable def cssAlphabet : Alphabet F2 where
  Sh := CSSSh
  ar := CSSSh.ar
  O := CSSSh.O
  P _ := Unit
  gate σ _ := σ.gate
  gate_proj σ _ := σ.gate_proj
  gate_inj _ _ _ _ := rfl
  Ov := CSSSh.Ov
  vis := CSSSh.vis
  rep := CSSSh.rep
  vis_rep σ v := by cases σ <;> rfl
  Rd := Unit
  rdL _ := ()

/-! ### The locations on the places of the qubits -/

section Place

variable {α Q B : Type} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype B]
  [DecidableEq B]

omit [DecidableEq α] in
/-- An operator placed along an embedding is the operator moved along it. -/
theorem lift_eq_liftM (ι : α ↪ B) (N : Matrix (α → F2) (α → F2) ℂ) :
    lift ι N = DistillTower.liftM ι N := by
  ext x y
  rw [lift_apply]
  exact if_congr Iff.rfl rfl rfl

/-- **A moved operator acts on the register placed on the image.** -/
theorem liftM_mul_isoM {κ : Q → B} (hκ : Function.Injective κ) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    DistillTower.liftM κ M * isoM κ = isoM κ * M := by
  ext x t
  have h1 : (DistillTower.liftM κ M * isoM κ) x t = DistillTower.liftM κ M x (ext κ t) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (ext κ t) (fun y _ hy => by simp [isoM, hy])
      fun h => absurd (mem_univ _) h]
    simp [isoM]
  have h2 : (isoM κ * M) x t = if x = ext κ (x ∘ κ) then M (x ∘ κ) t else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ κ) (fun s _ hs => ?_)
      fun h => absurd (mem_univ _) h]
    · simp [isoM]
    · rw [isoM, ite_eq_right, zero_mul]
      rintro rfl
      exact hs (ext_comp hκ s).symm
  rw [h1, h2, DistillTower.liftM, of_apply, ext_comp hκ]
  refine if_congr ⟨fun h => ?_, fun h i hi => ?_⟩ rfl rfl
  · funext z
    by_cases hz : z ∈ Set.range κ
    · obtain ⟨q, rfl⟩ := hz
      exact (congrFun (ext_comp hκ (x ∘ κ)) q).symm
    · rw [h z fun q hq => hz ⟨q, hq⟩, ext_off _ hz, ext_off _ hz]
  · have hz : i ∉ Set.range κ := fun ⟨q, hq⟩ => hi q hq
    rw [h, ext_off _ hz, ext_off _ hz]

/-- **A Pauli operator on the places of the qubits.** -/
theorem pmat_places_mul_isoM {κ : Q → B} (hκ : Function.Injective κ) (a b : Q → F2) :
    pmat (ext κ a) (ext κ b) * isoM κ = isoM κ * pmat a b := by
  rw [← liftM_mul_isoM hκ, DistillTower.liftM_pmat hκ]
  rfl

omit [Fintype B] [DecidableEq B] in
/-- The operator of a CSS location without fault, as a location of the Clifford class. -/
theorem skraus_plain (β : Bool) (op : Op Q) (m : Bool) :
    STower.skraus β false false false op 0 m = baseKraus β op m := by
  cases op <;> simp only [STower.skraus, HTower.hkraus, HTower.baseH, Bool.false_eq_true,
    ↓reduceIte, DistillCircuit.pmat_fault_noPauli _ DistillCircuit.noPauli_zero, Matrix.one_mul]

theorem liftM_baseKraus {κ : Q → B} (hκ : Function.Injective κ) (β : Bool) (op : Op Q)
    (m : Bool) : DistillTower.liftM κ (baseKraus β op m) = baseKraus β (op.map κ hκ) m := by
  rw [← skraus_plain, ← skraus_plain, DistillTower.liftM_skraus hκ]

/-- **A location on the places of the qubits**: the operator of `op'`, whose qubits are numbered
by `α`, placed on the places of the qubits of `op`, acts as `op`. -/
theorem lift_baseKraus_mul_isoM {κ : Q → B} (hκ : Function.Injective κ) (ι : α ↪ B) (β : Bool)
    {op : Op Q} {op' : Op α} (h : op'.map ι ι.injective = op.map κ hκ) (m : Bool) :
    lift ι (baseKraus β op' m) * isoM κ = isoM κ * baseKraus β op m := by
  rw [lift_eq_liftM, liftM_baseKraus ι.injective, h, ← liftM_baseKraus hκ, liftM_mul_isoM hκ]

theorem lift_swap (ι : Fin 2 ↪ B) :
    lift ι (Clifford.swap (0 : Fin 2) 1) = Clifford.swap (ι 0) (ι 1) := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  rw [Clifford.swap_eq _ _ h, Clifford.swap_eq _ _ (ι.injective.ne h), lift_mul, lift_mul]
  simp only [lift_eq_liftM, DistillTower.liftM_cnot ι.injective h,
    DistillTower.liftM_cnot ι.injective h.symm]

omit [Fintype Q] [DecidableEq Q] in
/-- **An exchange moves the qubits of the register.** -/
theorem lift_swap_mul_isoM {κ : Q → B} (hκ : Function.Injective κ) (ι : Fin 2 ↪ B) :
    lift ι (Clifford.swap (0 : Fin 2) 1) * isoM κ = isoM (Equiv.swap (ι 0) (ι 1) ∘ κ) := by
  rw [lift_swap]
  ext x t
  have he : ext (Equiv.swap (ι 0) (ι 1) ∘ κ) t = ext κ t ∘ Equiv.swap (ι 0) (ι 1) := by
    funext z
    by_cases hz : z ∈ Set.range (Equiv.swap (ι 0) (ι 1) ∘ κ)
    · obtain ⟨q, rfl⟩ := hz
      have h1 := congrFun (ext_comp ((Equiv.swap (ι 0) (ι 1)).injective.comp hκ) t) q
      have h2 := congrFun (ext_comp hκ t) q
      simp only [Function.comp_apply, Equiv.swap_apply_self] at h1 h2 ⊢
      exact h1.trans h2.symm
    · rw [ext_off _ hz, Function.comp_apply, ext_off]
      rintro ⟨q, hq⟩
      exact hz ⟨q, by simp [hq]⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (ext κ t) (fun y _ hy => by simp [isoM, hy])
    fun h => absurd (mem_univ _) h]
  simp [isoM, he, Clifford.swap]

end Place

end Kit

end HilbertMB
