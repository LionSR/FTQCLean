/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.BulkRead

/-!
# Fresh-target implementation of the merged Z row readout

The ancillary wire is one-dimensional at both external interfaces. A
QICLean onsite preparation introduces a |0⟩ target, the serial CNOTs
collect the row parity, and an onsite destructive Z read returns a bit.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace LatticeSurgery.Seam.Bulk

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def Idle (Q : Type) : Option Q → Type
  | none => Unit
  | some _ => F2

instance (w : Option Q) : Fintype (Idle Q w) := by cases w <;> dsimp [Idle] <;> infer_instance
instance (w : Option Q) : DecidableEq (Idle Q w) := by cases w <;> dsimp [Idle] <;> infer_instance

def label (x : Q → F2) : Config (Idle Q)
  | none => ()
  | some q => x q

private def startSite : (w : Option Q) → KrausFamily (Idle Q w) F2
  | none => .single fun a _ => if a = 0 then 1 else 0
  | some _ => .single (1 : Matrix F2 F2 ℂ)

private def endSite : (w : Option Q) → KrausFamily F2 (Idle Q w)
  | none => ⟨F2,fun b _ a => if b=a then 1 else 0⟩
  | some _ => .single (1 : Matrix F2 F2 ℂ)

private def startLayer (Q : Type) [DecidableEq Q] :
    Layer (geometry Q) KrausGate (Idle Q) (System Q) := .ofOnsite startSite
private def endLayer (Q : Type) [DecidableEq Q] :
    Layer (geometry Q) KrausGate (System Q) (Idle Q) := .ofOnsite endSite

private def readBit (i : (endLayer Q).Index) : F2 :=
  i.2 ⟨none,by simp [endLayer,Layer.ofOnsite]⟩

omit [Fintype Q] [DecidableEq Q] in
private theorem pack_eq (a : F2) (x : Q → F2) (w : Option Q → F2) :
    pack a x = w ↔ a=w none ∧ ∀ q, x q = w (some q) := by
  constructor
  · intro h
    exact ⟨congrFun h none,fun q => congrFun h (some q)⟩
  · rintro ⟨ha,hx⟩
    funext v
    cases v <;> solve | exact ha | apply hx

private theorem prepare_apply (i : (startLayer Q).Index) (x : Q → F2) (w : Option Q → F2) :
    (startLayer Q).kraus KrausGate.ev i w (label x) = if w=pack 0 x then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := geometry Q) (G := KrausGate) KrausGate.ev startSite,
    piKronecker_apply,Fintype.prod_option]
  change (if w none = 0 then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (w (some q)) (x q)) = _
  simp only [Matrix.one_apply,Fintype.prod_boole]
  have h : w = pack 0 x ↔ w none = 0 ∧ ∀ q, w (some q) = x q := by
    rw [eq_comm,pack_eq]
    exact and_congr eq_comm (forall_congr' fun _ => eq_comm)
  simp only [h,ite_and]
  split_ifs <;> simp

private theorem read_apply (i : (endLayer Q).Index) (x : Q → F2) (w : Option Q → F2) :
    (endLayer Q).kraus KrausGate.ev i (label x) w = if pack (readBit i) x=w then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := geometry Q) (G := KrausGate) KrausGate.ev endSite,
    piKronecker_apply,Fintype.prod_option]
  change (if readBit i = w none then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (x q) (w (some q))) = _
  simp only [Matrix.one_apply,Fintype.prod_boole,pack_eq]
  split_ifs <;> simp_all

noncomputable def instrument (u : Q → F2) :
    Circuit (geometry Q) KrausGate (Idle Q) (Idle Q) :=
  .step (startLayer Q) fun _ => (couplings (supportOrder u)).comp (.ofLayer (endLayer Q))

private noncomputable def parts {u : Q → F2} (i : (instrument u).Index) :=
  (couplings (supportOrder u)).compIndexEquiv (.ofLayer (endLayer Q)) i.2

noncomputable def outcome {u : Q → F2} (i : (instrument u).Index) := readBit (parts i).2.1

/-- Every native fixed branch, including its explicit prep and Z bra. -/
theorem instrument_branch (u : Q → F2) (i : (instrument u).Index) :
    ((instrument u).kraus KrausGate.ev i).submatrix label label = read u (outcome i) := by
  ext y x
  let tail := (couplings (supportOrder u)).comp (.ofLayer (endLayer Q))
  change (tail.kraus KrausGate.ev i.2 * (startLayer Q).kraus KrausGate.ev i.1)
    (label y) (label x) = _
  rw [Matrix.mul_apply]
  simp only [prepare_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  erw [Circuit.kraus_comp KrausGate.ev (couplings (supportOrder u)) (.ofLayer (endLayer Q)) i.2,
    Circuit.kraus_ofLayer KrausGate.ev (endLayer Q),Matrix.mul_apply]
  change ∑ w, (endLayer Q).kraus KrausGate.ev (parts i).2.1 (label y) w *
    (couplings (supportOrder u)).kraus KrausGate.ev (parts i).1 w (pack 0 x) = _
  simp only [read_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [read,Matrix.submatrix_apply,couplings_apply,couplings_apply]
  rfl

private def ready (Q : Type) [DecidableEq Q] : (startLayer Q).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property),fun w => by rcases w with ⟨_|_,_⟩ <;> exact ()⟩

private def atRead (b : F2) : (endLayer Q).Index :=
  ⟨fun c => False.elim (notMem_empty _ c.property),fun w => by
    rcases w with ⟨_|_,_⟩
    · exact b
    · exact ()⟩

/-- Contract a possibly faulty coupling matrix with the instrument's actual
onsite preparation and destructive readout branches. -/
noncomputable def capped (b : F2)
    (K : Matrix (Option Q → F2) (Option Q → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  ((endLayer Q).kraus KrausGate.ev (atRead b) *
    (K * (startLayer Q).kraus KrausGate.ev (ready Q))).submatrix label label

theorem capped_eq (b : F2) (K : Matrix (Option Q → F2) (Option Q → F2) ℂ) :
    capped b K = K.submatrix (pack b) (pack 0) := by
  ext y x
  rw [capped,Matrix.submatrix_apply,Matrix.mul_apply]
  simp only [read_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,Matrix.mul_apply,
    prepare_apply,mul_ite,mul_one,mul_zero,sum_ite_eq']
  rfl

/-- Exactly one native branch for each ancilla bit. -/
noncomputable def outcomeEquiv (u : Q → F2) : (instrument u).Index ≃ F2 where
  toFun := outcome
  invFun b := ⟨ready Q,((couplings (supportOrder u)).compIndexEquiv (.ofLayer (endLayer Q))).symm
    (couplingIndex _,⟨atRead b,()⟩)⟩
  left_inv i := by
    obtain ⟨j,k⟩ := i
    have hj : ready Q = j := by
      apply Prod.ext
      · exact funext fun b => False.elim (notMem_empty _ b.property)
      · funext ⟨w,hw⟩
        cases w <;> rfl
    apply Sigma.ext hj
    apply heq_of_eq
    apply ((couplings (supportOrder u)).compIndexEquiv (.ofLayer (endLayer Q))).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · apply unique_couplings
    · apply Sigma.ext
      · apply Prod.ext
        · exact funext fun b => False.elim (notMem_empty _ b.property)
        · funext ⟨w,hw⟩
          cases w <;> rfl
      · exact heq_of_eq rfl
  right_inv b := by simp only [outcome,parts,Equiv.apply_symm_apply]; rfl

end LatticeSurgery.Seam.Bulk
