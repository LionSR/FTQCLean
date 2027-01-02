/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Pad
import FTQCLean.FT.ExRec.Hilbert.Memory.Trunc
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliFrame

/-!
# Pauli frames of padded and truncated circuits

A circuit with memory on qubits whose ideal instruments are Pauli covariant
(`HilbertStrip.CMCircuit.PauliCovariant`, Gottesman, Section 6.4) stays Pauli covariant when it
is padded by idle systems (`HilbertStrip.CMCircuit.pad`) or truncated to its first locations
(`HilbertStrip.CMCircuit.trunc`). A Pauli operator of the padded register is the Kronecker
product of its part along the embedding and its part on the padding systems
(`HilbertStrip.Pad.toMatrix_pauliJoin`); the part on the padding systems commutes with every
placed operator. So every Pauli branch of a padded and truncated circuit is a Pauli frame times
an ideal operator (`HilbertStrip.CMCircuit.pauliBranch_eq_frame`), and the ideal operator of the
padded circuit is the placed ideal operator (`HilbertStrip.CMCircuit.gatePath_pad`).

## Main definitions

* `HilbertStrip.Pad.pauliFst`, `HilbertStrip.Pad.pauliSnd`, `HilbertStrip.Pad.pauliJoin`: the
  parts of a Pauli operator of the padded register, and the Pauli operator of two parts.

## Main statements

* `HilbertStrip.Pad.toMatrix_pauliJoin`: the matrix of a Pauli operator of the padded register is
  the Kronecker product of the matrices of its parts.
* `HilbertStrip.CMCircuit.PauliCovariant.pad`, `HilbertStrip.CMCircuit.PauliCovariant.trunc`:
  **padding and truncation keep Pauli covariance.**
* `HilbertStrip.CMCircuit.gatePath_pad`: the ideal operator of a list of locations of the padded
  circuit is the placed ideal operator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.1, 6.4 and 14.3.3, Definitions 10.1, 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace Pad

variable {B B₂ : Type} (ι : B ↪ B₂) [Fintype B] [DecidableEq B] [Fintype B₂] [DecidableEq B₂]

/-! ### Pauli operators of the padded register -/

/-- **The part of a Pauli operator along `ι`**, with its phase. -/
def pauliFst (P : Pauli B₂) : Pauli B :=
  ⟨P.x ∘ ι, P.z ∘ ι, P.phase⟩

/-- **The part of a Pauli operator on the padding systems**, without phase. -/
def pauliSnd (P : Pauli B₂) : Pauli (Sys ι) :=
  ⟨fun p => P.x p.val, fun p => P.z p.val, 0⟩

/-- **The Pauli operator of the padded register with the parts `P` and `Q`.** -/
def pauliJoin (P : Pauli B) (Q : Pauli (Sys ι)) : Pauli B₂ :=
  ⟨(cfg ι F2).symm (P.x, Q.x), (cfg ι F2).symm (P.z, Q.z), P.phase + Q.phase⟩

omit [DecidableEq B] [Fintype B₂] in
/-- A Pauli operator is the Pauli operator of its two parts. -/
theorem pauliJoin_fst_snd (P : Pauli B₂) : pauliJoin ι (pauliFst ι P) (pauliSnd ι P) = P := by
  refine GenPauli.ext ?_ ?_ ?_
  · exact (cfg ι F2).symm_apply_apply P.x
  · exact (cfg ι F2).symm_apply_apply P.z
  · change P.phase + 0 = P.phase
    rw [add_zero]

omit [DecidableEq B] in
/-- A sum over the systems of the padded register is the sum over `B` along `ι` and the sum over
the padding systems. -/
theorem sum_eq_sum_add_sum {β : Type} [AddCommMonoid β] (f : B₂ → β) :
    ∑ b, f b = ∑ i, f (ι i) + ∑ p : Sys ι, f p.val := by
  rw [← Finset.sum_add_sum_compl (univ.map ι), Finset.sum_map]
  congr 1
  refine Finset.sum_subtype _ (fun b => ?_) f
  simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]

omit [DecidableEq B] in
/-- A dot product on the padded register is the sum of the dot products of the two parts. -/
theorem dotProduct_cfg (u s : B₂ → F2) :
    u ⬝ᵥ s = (u ∘ ι) ⬝ᵥ (s ∘ ι) + (fun p : Sys ι => u p.val) ⬝ᵥ (fun p => s p.val) := by
  simp only [dotProduct]
  exact sum_eq_sum_add_sum ι _

omit [DecidableEq B] [Fintype B₂] in
/-- A configuration is a shift of another when both parts are. -/
theorem eq_add_cfg_symm_iff (t s : B₂ → F2) (a : B → F2) (y : Sys ι → F2) :
    t = s + (cfg ι F2).symm (a, y) ↔
      t ∘ ι = s ∘ ι + a ∧ (fun p : Sys ι => t p.val) = (fun p => s p.val) + y := by
  rw [← (cfg ι F2).injective.eq_iff, Prod.ext_iff]
  refine and_congr ?_ ?_
  · refine Eq.congr_right (funext fun i => ?_)
    simp
  · refine Eq.congr_right (funext fun p => ?_)
    simp

/-- **The matrix of a Pauli operator of the padded register is the Kronecker product of the
matrices of its parts** (Gottesman, Section 3.1). -/
theorem toMatrix_pauliJoin (P : Pauli B) (Q : Pauli (Sys ι)) :
    Pauli.toMatrix (pauliJoin ι P Q) =
      (Pauli.toMatrix P ⊗ₖ Pauli.toMatrix Q).submatrix (cfg ι F2) (cfg ι F2) := by
  ext t s
  change Pauli.toMatrix (pauliJoin ι P Q) t s =
    Pauli.toMatrix P (t ∘ ι) (s ∘ ι) * Pauli.toMatrix Q (fun p => t p.val) (fun p => s p.val)
  have he := eq_add_cfg_symm_iff ι t s P.x Q.x
  have hd := dotProduct_cfg ι ((cfg ι F2).symm (P.z, Q.z)) s
  simp only [cfg_symm_comp, cfg_symm_sys] at hd
  simp only [GenPauli.toMatrix_apply, pauliJoin, he, hd, map_add, AddChar.map_add_eq_mul]
  split_ifs <;> first | (simp_all; done) | ring

/-- **A Pauli operator of the padded register moves past a placed operator as its part along
`ι` does.** -/
theorem op_mul_toMatrix (G : Matrix (B → F2) (B → F2) ℂ) (P : Pauli B₂) :
    op ι G * Pauli.toMatrix P =
      ((G * Pauli.toMatrix (pauliFst ι P)) ⊗ₖ Pauli.toMatrix (pauliSnd ι P)).submatrix
        (cfg ι F2) (cfg ι F2) := by
  conv_lhs => rw [← pauliJoin_fst_snd ι P, toMatrix_pauliJoin]
  rw [op, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- **A placed operator moves past a Pauli operator of the padded register as past its part
along `ι`.** -/
theorem toMatrix_mul_op (G : Matrix (B → F2) (B → F2) ℂ) (P : Pauli B₂) :
    Pauli.toMatrix P * op ι G =
      ((Pauli.toMatrix (pauliFst ι P) * G) ⊗ₖ Pauli.toMatrix (pauliSnd ι P)).submatrix
        (cfg ι F2) (cfg ι F2) := by
  conv_lhs => rw [← pauliJoin_fst_snd ι P, toMatrix_pauliJoin]
  rw [op, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

end Pad

namespace CMCircuit

open Pad

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] {C : CMCircuit n (B → F2) M Out}

/-- **Truncation keeps Pauli covariance.** -/
theorem PauliCovariant.trunc (hC : C.PauliCovariant) {n' : ℕ} (h : n' ≤ n) :
    (C.trunc n' h).PauliCovariant :=
  fun j m P q => hC (truncEmb h j) m P q

variable {B₂ : Type} [Fintype B₂] [DecidableEq B₂] (ι : B ↪ B₂)

/-- **Padding keeps Pauli covariance**: the part of a Pauli operator on the padding systems
commutes with the placed instruments. -/
theorem PauliCovariant.pad (hC : C.PauliCovariant) : (C.pad ι).PauliCovariant := by
  intro j m P q
  obtain ⟨P', q', hP⟩ := hC j m (pauliFst ι P) q
  refine ⟨pauliJoin ι P' (pauliSnd ι P), q', ?_⟩
  rw [pad_gate, pad_gate, op_mul_toMatrix, hP, toMatrix_pauliJoin, op, submatrix_mul_equiv,
    ← mul_kronecker_mul, Matrix.mul_one]

variable (C)

/-- The outcomes along a list of locations of the padded circuit, as outcomes of the circuit. -/
def opathPad : ∀ l : List (Fin (n + 2)), (C.pad ι).OPath l → C.OPath l
  | [], _ => ()
  | _ :: l, o => (o.1, opathPad l o.2)

/-- **The ideal operator of a list of locations of the padded circuit is the placed ideal
operator.** -/
theorem gatePath_pad : ∀ (l : List (Fin (n + 2))) (m : M) (o q : (C.pad ι).OPath l),
    (C.pad ι).gatePath l m o q = op ι (C.gatePath l m (C.opathPad ι l o) (C.opathPad ι l q))
  | [], _, _, _ => (op_one (ι := ι)).symm
  | x :: l, m, o, q => by
    change (C.pad ι).gatePath l (C.upd x m o.1) o.2 q.2 * op ι (C.gate x m q.1) =
      op ι (C.gatePath l (C.upd x m o.1) (C.opathPad ι l o.2) (C.opathPad ι l q.2) *
        C.gate x m q.1)
    rw [gatePath_pad l, op_mul]

end CMCircuit

end HilbertStrip
