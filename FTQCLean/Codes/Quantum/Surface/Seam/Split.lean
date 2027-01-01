/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.Frame
import FTQCLean.Codes.Quantum.Toric.Circuit.Propagation

/-!
# Physical X readout of the bridges and its patch Pauli frame

After the merge, the target wires are already one-dimensional. Onsite
Hadamard bras read only the live bridges. A subsequent deterministic
onsite layer uses that record to apply the Z frame to the two patches.
-/

open Finset Matrix ManyBody QuantumCircuit
open Toric.Extraction (sign_add prod_character)

namespace LatticeSurgery.Seam.Split

variable {m : ℕ}

private noncomputable def site : (w : Wire m) → KrausFamily (OutSystem m w) (InSystem m w)
  | .inl _ => .single fun _ _ => 1
  | .inr (.inl _) => .single (1 : Matrix F2 F2 ℂ)
  | .inr (.inr _) => ⟨F2, fun t _ g => Qubit.hadamard t g⟩

noncomputable def measure (m : ℕ) : Layer (geometry m) KrausGate (OutSystem m) (InSystem m) :=
  .ofOnsite site

def word (p : (measure m).Index) (i : Fin m) : F2 :=
  p.2 ⟨.inr (.inr i), by simp [measure,Layer.ofOnsite]⟩

private def wordIndex (t : Fin m → F2) : (measure m).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property),fun w => by
    rcases w with ⟨r|(q|i),h⟩
    · exact ()
    · exact ()
    · exact t i⟩

def wordEquiv (m : ℕ) : (measure m).Index ≃ (Fin m → F2) where
  toFun := word
  invFun := wordIndex
  left_inv p := by
    apply Prod.ext
    · exact funext fun b => False.elim (notMem_empty _ b.property)
    · funext ⟨w,h⟩
      rcases w with r|(q|i) <;> rfl
  right_inv _ := rfl

/-- Destructive X readout in coordinates on all the surviving patch
qubits, for an arbitrary merged-state input. -/
noncomputable def readOp (p : (measure m).Index) : Matrix (Patches m → F2) (Data m → F2) ℂ :=
  ((measure m).kraus KrausGate.ev p).submatrix input output

theorem readOp_apply (p : (measure m).Index) (x : Patches m → F2) (y : Data m → F2) :
    readOp p x y = if x = y ∘ Sum.inl then plusAmp ^ m * F2.sign ℂ (word p ⬝ᵥ (y ∘ Sum.inr))
      else 0 := by
  unfold readOp
  rw [Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := geometry m) (G := KrausGate) KrausGate.ev site p,
    piKronecker_apply,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏ _ : Row m, (1 : ℂ)) * ((∏ q, (1 : Matrix F2 F2 ℂ) (x q) ((y ∘ Sum.inl) q)) *
    ∏ i, Qubit.hadamard (word p i) ((y ∘ Sum.inr) i)) = _
  simp only [prod_const_one,one_mul,Matrix.one_apply,Fintype.prod_boole,← funext_iff]
  simp [Qubit.hadamard,prod_mul_distrib,prod_character,plusAmp,ite_mul]
  rfl

/-- The chosen physical frame is a product of one-qubit diagonal Z
gates at precisely the two facing columns specified by `frame_geometry`. -/
private noncomputable def frameSite (t : Fin m → F2) :
    (w : Wire m) → KrausFamily (InSystem m w) (InSystem m w)
  | .inl _ | .inr (.inr _) => .single 1
  | .inr (.inl q) => .single (diagonal fun b : F2 => (-1 : ℂ) ^ ((frameMask t q).val * b.val))

noncomputable def frameLayer (t : Fin m → F2) :
    Layer (geometry m) KrausGate (InSystem m) (InSystem m) := .ofOnsite (frameSite t)

theorem frame_diagonal (t : Fin m → F2) :
    Pauli.toMatrix (frame t) = diagonal (fun x => F2.sign ℂ (frameMask t ⬝ᵥ x)) := by
  ext x y
  by_cases h : x=y <;> simp [frame,Pauli.toMatrix_apply,F2.sign,h]

theorem frameLayer_kraus (t : Fin m → F2) (k : (frameLayer t).Index) :
    ((frameLayer t).kraus KrausGate.ev k).submatrix input input = Pauli.toMatrix (frame t) := by
  ext x y
  rw [Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := geometry m) (G := KrausGate) KrausGate.ev (frameSite t) k,
    piKronecker_apply,Fintype.prod_sum_type,Fintype.prod_sum_type]
  change (∏ _ : Row m, (1 : ℂ)) * ((∏ q : Patches m,
    (diagonal fun b : F2 => (-1 : ℂ) ^ ((frameMask t q).val * b.val)) (x q) (y q)) *
    ∏ _ : Fin m, (1 : ℂ)) = _
  rw [frame_diagonal]
  simp only [prod_const_one,one_mul,mul_one,diagonal_apply,Fintype.prod_ite_zero,← funext_iff,
    prod_character]

/-- A genuine outcome-dependent QICLean continuation, with no further
readout in its patch frame layer. -/
noncomputable def splitCircuit (m : ℕ) :
    Circuit (geometry m) KrausGate (OutSystem m) (InSystem m) :=
  .step (measure m) fun p => .ofLayer (frameLayer (word p))

noncomputable def protocol (m : ℕ) := (Seam.round m).comp (splitCircuit m)

noncomputable def parts (j : (protocol m).Index) :=
  (Seam.round m).compIndexEquiv (splitCircuit m) j

noncomputable def seamBits (j : (protocol m).Index) := record (parts j).1
noncomputable def bridgeBits (j : (protocol m).Index) := word (parts j).2.1

noncomputable def protocolBranch (j : (protocol m).Index) :=
  ((protocol m).kraus KrausGate.ev j).submatrix input input

theorem protocol_components (j : (protocol m).Index) :
    protocolBranch j = Pauli.toMatrix (frame (bridgeBits j)) *
      (readOp (parts j).2.1 * branch (parts j).1) := by
  unfold protocolBranch protocol
  erw [Circuit.kraus_comp KrausGate.ev (Seam.round m) (splitCircuit m) j]
  let z := parts j
  let q := z.2.1
  change ((((Circuit.ofLayer (frameLayer (word q))).kraus KrausGate.ev z.2.2 *
    (measure m).kraus KrausGate.ev q) * (Seam.round m).kraus KrausGate.ev z.1)).submatrix
    input input = _
  erw [Circuit.kraus_ofLayer KrausGate.ev (frameLayer (word q)),Matrix.mul_assoc]
  calc
    _ = (((frameLayer (word q)).kraus KrausGate.ev z.2.2.1).submatrix input input) *
        (((measure m).kraus KrausGate.ev q * (Seam.round m).kraus KrausGate.ev z.1).submatrix
          input input) := (submatrix_mul_equiv _ _ input (inputEquiv m) input).symm
    _ = _ := by
      rw [frameLayer_kraus]
      exact congrArg (_ * ·) (submatrix_mul_equiv _ _ input (outputEquiv m) input).symm

private def frameIndex (t : Fin m → F2) : (frameLayer t).Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property),fun w => by
    rcases w with ⟨r|(q|i),h⟩ <;> exact ()⟩

private def splitEquiv (m : ℕ) : (splitCircuit m).Index ≃ (Fin m → F2) where
  toFun j := word j.1
  invFun t := ⟨wordIndex t,frameIndex t,()⟩
  left_inv j := by
    obtain ⟨q,k,u⟩ := j
    have hq : wordIndex (word q) = q := (wordEquiv m).left_inv q
    apply Sigma.ext hq
    have unique {a b : (measure m).Index} (h : a = b)
        (i : (Circuit.ofLayer (frameLayer (word a))).Index)
        (j : (Circuit.ofLayer (frameLayer (word b))).Index) : HEq i j := by
      subst b
      apply heq_of_eq
      apply Sigma.ext
      · apply Prod.ext
        · exact funext fun z => False.elim (notMem_empty _ z.property)
        · funext ⟨w,hw⟩
          rcases w with r|(v|k) <;> rfl
      · exact heq_of_eq rfl
    exact unique hq _ _
  right_inv _ := rfl

/-- The actual protocol branches are exactly the detailed merge records
paired with all bridge read words. Feedback introduces no new outcome. -/
noncomputable def recordsEquiv (m : ℕ) :
    (protocol m).Index ≃ (Row m → F2) × (Fin m → F2) :=
  ((Seam.round m).compIndexEquiv (splitCircuit m)).trans
    ((recordEquiv m).prodCongr (splitEquiv m))

end LatticeSurgery.Seam.Split
