/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.SplitChannel

/-!
# After-location Pauli propagation on the open ZZ seam

Data controls and check targets have distinct registers. Each phase uses
the labelled links of the physical seam, including its shorter end rows.
The phase of a Pauli is retained throughout.
-/

open Finset Matrix QuantumCircuit
open Toric.Extraction (sign_add mul_pauli pauli_mul)

namespace LatticeSurgery.Seam.Noise

variable {m : ℕ}

abbrev Bits (m : ℕ) := Wire m → F2
abbrev DataBits (m : ℕ) := Data m → F2
abbrev Rows (m : ℕ) := Row m → F2

/-- The transpose of the occupied CNOT incidence in one phase. -/
def back (d : Phase) (a : Rows m) : DataBits m :=
  ∑ b ∈ active d, Pi.single (control b) (a (target b))

theorem back_dot (d : Phase) (a : Rows m) (x : DataBits m) :
    back d a ⬝ᵥ x = a ⬝ᵥ increment d x := by
  simp [back,increment,sum_dotProduct,dotProduct_sum,single_dotProduct,dotProduct_single]

theorem step_add (d : Phase) (u v : Bits m) : step d (u+v) = step d u + step d v := by
  have inc (x y : DataBits m) : increment d (x+y) = increment d x + increment d y := by
    simp [increment,Pi.single_add,sum_add_distrib]
  funext w
  cases w with
  | inr => rfl
  | inl r =>
    change (u (.inl r) + v (.inl r)) + increment d ((u ∘ Sum.inr) + (v ∘ Sum.inr)) r = _
    rw [inc,Pi.add_apply]
    change _ = (u (.inl r) + increment d (u ∘ Sum.inr) r) +
      (v (.inl r) + increment d (v ∘ Sum.inr) r)
    abel

def propagate (d : Phase) (P : Pauli (Wire m)) : Pauli (Wire m) :=
  ⟨step d P.x, Sum.elim (P.z ∘ Sum.inl) ((P.z ∘ Sum.inr) + back d (P.z ∘ Sum.inl)), P.phase⟩

private theorem etaBits (x : Bits m) : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
  funext w
  cases w <;> rfl

private theorem dot_step (d : Phase) (P : Pauli (Wire m)) (u : Bits m) :
    (propagate d P).z ⬝ᵥ step d u = P.z ⬝ᵥ u := by
  change Sum.elim _ _ ⬝ᵥ Sum.elim ((u ∘ Sum.inl) + increment d (u ∘ Sum.inr)) _ = _
  conv_rhs => rw [← etaBits P.z,← etaBits u]
  rw [sumElim_dotProduct_sumElim,sumElim_dotProduct_sumElim,dotProduct_add,add_dotProduct,back_dot]
  abel_nf
  simp [show ∀ a : F2, (2 : ℤ) • a = 0 by decide]

noncomputable abbrev gateK (m : ℕ) (d : Phase) :=
  (layer m d).kraus KrausGate.ev (layerIndex d)

theorem gate_pauli (d : Phase) (P : Pauli (Wire m)) :
    gateK m d * Pauli.toMatrix P = Pauli.toMatrix (propagate d P) * gateK m d := by
  ext y u
  simp only [gateK,Matrix.mul_apply,layer_kraus,Pauli.toMatrix_apply,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,ite_mul,one_mul,zero_mul,mul_one,step_add,dot_step]
  rfl

noncomputable abbrev prepK (m : ℕ) : Matrix (Bits m) (Patches m → F2) ℂ :=
  ((prepare m).kraus KrausGate.ev prepIndex).submatrix id input

noncomputable abbrev readK (s : Rows m) : Matrix (DataBits m) (Bits m) ℂ :=
  ((readout m).kraus KrausGate.ev (readIndex s)).submatrix output id

noncomputable abbrev ideal (s : Rows m) := branch ((recordEquiv m).symm s)

theorem ideal_record (s : Rows m) : record ((recordEquiv m).symm s) = s :=
  (recordEquiv m).apply_symm_apply s

theorem ideal_factors (s : Rows m) : ideal s =
    readK s * (gateK m .lower * (gateK m .upper *
      (gateK m .right * (gateK m .left * prepK m)))) := by
  unfold ideal branch
  let p := (recordEquiv m).symm s
  erw [Circuit.kraus_comp KrausGate.ev (Circuit.ofLayer (prepare m)) _ p,
    Circuit.kraus_comp KrausGate.ev (interactions m) (Circuit.ofLayer (readout m)) _,
    Circuit.kraus_ofLayer KrausGate.ev (readout m),Circuit.kraus_ofLayer KrausGate.ev (prepare m)]
  change (((readout m).kraus KrausGate.ev (readIndex s) *
    ((((1 * gateK m .lower) * gateK m .upper) * gateK m .right) * gateK m .left)) *
    (prepare m).kraus KrausGate.ev prepIndex).submatrix output input = _
  rw [Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  ext y x
  simp only [readK,prepK,Matrix.submatrix_apply,Matrix.mul_apply,id_eq]

theorem readK_apply (s a : Rows m) (y x : DataBits m) :
    readK s y (Sum.elim a x) = (if a = s then 1 else 0) * (if y = x then 1 else 0) :=
  read_apply (readIndex s) a x y

def remaining (P : Pauli (Wire m)) : Pauli (Data m) := ⟨P.x ∘ Sum.inr,P.z ∘ Sum.inr,P.phase⟩

/-- A readout-target X changes the Z record. Its Z component supplies a sign
on the unflipped outcome. The surviving data Pauli keeps its global phase. -/
theorem read_pauli (s : Rows m) (P : Pauli (Wire m)) :
    readK s * Pauli.toMatrix P = F2.sign ℂ ((P.z ∘ Sum.inl) ⬝ᵥ (s + P.x ∘ Sum.inl)) •
      (Pauli.toMatrix (remaining P) * readK (s + P.x ∘ Sum.inl)) := by
  ext y u
  let a := u ∘ Sum.inl
  let x := u ∘ Sum.inr
  have hu : u = Sum.elim a x := (etaBits u).symm
  have pack : u + P.x = Sum.elim (a + P.x ∘ Sum.inl) (x + P.x ∘ Sum.inr) := (etaBits _).symm
  have dot : P.z ⬝ᵥ u = (P.z ∘ Sum.inl) ⬝ᵥ a + (P.z ∘ Sum.inr) ⬝ᵥ x := by
    rw [← etaBits P.z,hu,sumElim_dotProduct_sumElim]
    rfl
  rw [mul_pauli,pack,readK_apply s _ _ _,dot,sign_add,Matrix.smul_apply,pauli_mul,hu,
    readK_apply _ a _ x]
  change _ = _ * ((Complex.I ^ P.phase.val * F2.sign ℂ ((P.z ∘ Sum.inr) ⬝ᵥ (y + P.x ∘ Sum.inr))) *
    _)
  have toggle {ι : Type} (v f w : ι → F2) : v+f=w ↔ v=w+f := by
    constructor <;> intro h
    · rw [← h,add_assoc,F2.vec_add_self,add_zero]
    · rw [h,add_assoc,F2.vec_add_self,add_zero]
  simp only [remaining,toggle a (P.x ∘ Sum.inl) s,← toggle y (P.x ∘ Sum.inr) x]
  by_cases h : a = s + P.x ∘ Sum.inl <;> by_cases k : y + P.x ∘ Sum.inr = x <;>
    simp only [h,k,ite_true,ite_false,one_mul,mul_one,zero_mul,mul_zero]
  ring

end LatticeSurgery.Seam.Noise
