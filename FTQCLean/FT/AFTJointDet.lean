/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTJoint
import FTQCLean.FT.AFTCNOTDet

/-!
# Deterministic detectors of joint-frame transversal Clifford circuits

Zhou et al., arXiv:2406.17653v2, SI Section *Algorithmic fault tolerance*: the detectors of a
transversal Clifford circuit with one syndrome round per gate layer compare each check outcome
with the outcomes of the previous round transported through the layer. They are deterministic
because a transversal logical Clifford layer maps the stabilizer group of the code to itself.

## The carried-check lemma

Write `checkOp K` for the product of the checks with coefficients `K` (a matrix on the virtual
blocks `(b, false)` (the `Z` checks of block `b`) and `(b, true)` (its `X` checks) and the check
indices), with trivial phase (`AFT.JointCircuit.checkOp`). For a fold-symmetric CSS code (`H j`
orthogonal to `H j' ∘ σ`, `AFT.JointCircuit.IsCSS`) these form a group: `checkOp K * checkOp K' =
checkOp (K + K')`, and they commute. If a layer maps every `checkOp K` to some `checkOp K'`
(`hstab`, the layer preserves the stabilizer group, signs included) and acts on the fold
coordinates by an involution `A` (`hinv`), then `K' = Aᵀ K` up to the kernel of `K ↦ K H`
(`AFT.JointCircuit.apply_checkOp`): the gates preserve the symplectic form, and the form pairs the
fold coordinates `W` of an error with `checkOp K` as `tr (K H Wᵀ)`. So **each check after a layer
is a product of the checks before it**, with coefficients a column of `A`, which are exactly the
coefficients of the detector of the virtual sector.

## Main results

* `AFT.JointCircuit.apply_checkOp`: the carried-check lemma.
* `AFT.JointCircuit.detOK`: the detectors of the virtual sector vanish on every fault-free record
  of positive Born-rule probability, for a fold-symmetric CSS code and layers that preserve the
  stabilizer group and act by involutions on the fold coordinates.
-/

open Matrix Pauli Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι] [Fintype Lbl] [DecidableEq Lbl]

/-- Without gates, the carried operator gains the symplectic vectors of the measured operators of
the labels of the parity. -/
theorem toSymp_fwdR (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (R : Pauli ι) :
    (fwdR c ops R).toSymp = R.toSymp + Symp.mk (xacc c ops) (zacc c ops) := by
  induction ops generalizing R with
  | nil => simp [fwdR, xacc, zacc]
  | cons op ops ih =>
    have hg' := fun op' h => hg op' (List.mem_cons_of_mem _ h)
    cases op with
    | gate g => exact absurd (hg (gate g) (by simp)) id
    | meas ℓ P =>
      change (fwdR c ops _).toSymp = _
      rw [ih hg']
      rcases F2.eq_zero_or_eq_one (c ℓ) with h | h
      · simp [h, xacc, zacc]
      · simp only [h, ↓reduceIte, xacc, zacc, one_smul, GenPauli.toSymp, GenPauli.mul_x,
          GenPauli.mul_z, Symp.mk_add, add_assoc]
    | fault μ E =>
      change (fwdR c ops R).toSymp = _
      rw [ih hg']
      rfl

end LOp

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] (C : JointCircuit B ι κ Lg)

/-! ### Products of checks -/

/-- The symplectic vector of the product of the checks with coefficients `K`: `X` part
`(K H) (b, true) ∘ σ` and `Z` part `(K H) (b, false)` on block `b`. -/
def checkSymp (K : Matrix (Fin B × Bool) κ F2) : Symp (Fin B × ι) F2 :=
  Symp.mk (fun p => (K * C.H) (p.1, true) (C.σ p.2)) (fun p => (K * C.H) (p.1, false) p.2)

/-- **The product of the checks with coefficients `K`**, with trivial phase. -/
def checkOp (K : Matrix (Fin B × Bool) κ F2) : Pauli (Fin B × ι) :=
  GenPauli.ofSymp (C.checkSymp K)

/-- **The fold-symmetric CSS condition**: the `Z` check `H j` and the `X` check `H j' ∘ σ` overlap
evenly. -/
def IsCSS : Prop :=
  ∀ j j', ∑ q, C.H j q * C.H j' (C.σ q) = 0

theorem checkSymp_add (K K' : Matrix (Fin B × Bool) κ F2) :
    C.checkSymp (K + K') = C.checkSymp K + C.checkSymp K' := by
  rw [checkSymp, checkSymp, checkSymp, Symp.mk_add]
  congr 1 <;> funext p <;> simp [Matrix.add_mul]

theorem checkSymp_zero : C.checkSymp 0 = 0 := by
  rw [checkSymp, ← Symp.mk_zero]
  congr 1 <;> funext p <;> simp

theorem checkOp_zero : C.checkOp 0 = 1 := by
  rw [checkOp, checkSymp_zero]
  rfl

theorem sum_mul_sum_eq_zero (hC : C.IsCSS) (a a' : κ → F2) :
    ∑ q, (∑ j, a j * C.H j q) * (∑ j', a' j' * C.H j' (C.σ q)) = 0 := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j' _ => ?_
  calc ∑ q, a j * C.H j q * (a' j' * C.H j' (C.σ q))
      = a j * a' j' * ∑ q, C.H j q * C.H j' (C.σ q) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    _ = 0 := by rw [hC j j', mul_zero]

theorem z_dotProduct_x (hC : C.IsCSS) (K K' : Matrix (Fin B × Bool) κ F2) :
    Symp.z (C.checkSymp K) ⬝ᵥ Symp.x (C.checkSymp K') = 0 := by
  simp only [checkSymp, Symp.z_mk, Symp.x_mk, dotProduct, Fintype.sum_prod_type,
    Matrix.mul_apply]
  exact Finset.sum_eq_zero fun b _ => C.sum_mul_sum_eq_zero hC _ _

/-- **Products of checks form a group**: for a fold-symmetric CSS code, the product of the checks
with coefficients `K` and `K'` is the product with coefficients `K + K'`, phases included. -/
theorem checkOp_mul (hC : C.IsCSS) (K K' : Matrix (Fin B × Bool) κ F2) :
    C.checkOp K * C.checkOp K' = C.checkOp (K + K') := by
  ext1
  · simp [checkOp, checkSymp_add]
  · simp [checkOp, checkSymp_add]
  · simp only [checkOp, GenPauli.mul_phase, GenPauli.ofSymp_phase, GenPauli.ofSymp_z,
      GenPauli.ofSymp_x, C.z_dotProduct_x hC, map_zero, add_zero]

/-- **Products of checks commute**. -/
theorem commute_checkOp (hC : C.IsCSS) (K K' : Matrix (Fin B × Bool) κ F2) :
    Commute (C.checkOp K) (C.checkOp K') := by
  rw [Pauli.commute_iff, checkOp, checkOp, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
    Symp.form_eq_add, dotProduct_comm, C.z_dotProduct_x hC, dotProduct_comm,
    C.z_dotProduct_x hC, add_zero]

/-! ### The carried-check lemma -/

/-- The fold coordinates of a symplectic vector: the inverse of `foldSymp`. -/
def unfoldSymp (u : Symp (Fin B × ι) F2) : Matrix (Fin B × Bool) ι F2 :=
  Matrix.of fun v q =>
    if v.2 then u (Sum.inr ((v.1, C.σ q) : Fin B × ι)) else u (Sum.inl ((v.1, q) : Fin B × ι))

theorem foldSymp_unfoldSymp (u : Symp (Fin B × ι) F2) : foldSymp C.σ (C.unfoldSymp u) = u := by
  funext i
  rcases i with ⟨b, q⟩ | ⟨b, q⟩
  · rfl
  · simp [foldSymp, blockSymp, unfoldSymp, C.hσ]

/-- **The symplectic pairing of an error with a product of checks**: the error with fold
coordinates `W` anticommutes with `checkOp K` according to `tr (K H Wᵀ)`. -/
theorem form_foldSymp_checkSymp (W : Matrix (Fin B × Bool) ι F2)
    (K : Matrix (Fin B × Bool) κ F2) :
    Symp.form (foldSymp C.σ W) (C.checkSymp K) = Matrix.trace ((K * C.H) * Wᵀ) := by
  rw [Symp.form_eq_add]
  simp only [foldSymp, blockSymp, checkSymp, Symp.x_mk, Symp.z_mk, dotProduct,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm]
  congr 1
  · exact Equiv.sum_comp C.σ (fun q => (∑ j, K (b, true) j * C.H j q) * W (b, true) q)
  · exact Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem trace_mul_transpose_mul (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (W : Matrix (Fin B × Bool) ι F2) (Y : Matrix (Fin B × Bool) ι F2) :
    Matrix.trace (Y * (A * W)ᵀ) = Matrix.trace ((Aᵀ * Y) * Wᵀ) := by
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem eq_of_form_foldSymp {s t : Symp (Fin B × ι) F2}
    (h : ∀ W, Symp.form (foldSymp C.σ W) s = Symp.form (foldSymp C.σ W) t) : s = t := by
  have h0 : s - t = 0 := by
    refine Symp.form_nondegenerate.1 (s - t) fun u => ?_
    rw [← C.foldSymp_unfoldSymp u, Symp.form_comm, map_sub, h, sub_self]
  exact sub_eq_zero.1 h0

/-- **The carried-check lemma** (Zhou et al., arXiv:2406.17653v2, SI Section *Algorithmic fault
tolerance*, detectors of the transversal circuit): if a layer maps the products of checks to
products of checks (`hstab`) and acts on the fold coordinates by an involution, it maps the
product of the checks with coefficients `K` to the product with coefficients `(lay n)ᵀ K`. -/
theorem apply_checkOp (n : Fin C.T) (hinv : C.lay n * C.lay n = 1)
    (hstab : ∀ K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (K : Matrix (Fin B × Bool) κ F2) :
    CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp ((C.lay n)ᵀ * K) := by
  obtain ⟨K', hK'⟩ := hstab K
  rw [hK', checkOp, checkOp]
  congr 1
  refine C.eq_of_form_foldSymp fun W => ?_
  have h1 := PauliAut.form_toSymp_apply (CliffordCircuit.toPauliAut (C.gates n))
    (GenPauli.ofSymp (foldSymp C.σ (C.lay n * W))) (C.checkOp K)
  rw [CliffordCircuit.toPauliAut_apply, CliffordCircuit.toPauliAut_apply, C.hlay, hK',
    ← Matrix.mul_assoc, hinv, Matrix.one_mul, GenPauli.toSymp_ofSymp, checkOp,
    GenPauli.toSymp_ofSymp, checkOp, GenPauli.toSymp_ofSymp, form_foldSymp_checkSymp,
    form_foldSymp_checkSymp] at h1
  rw [form_foldSymp_checkSymp, form_foldSymp_checkSymp, h1, trace_mul_transpose_mul]
  simp only [Matrix.mul_assoc]

end JointCircuit

end AFT
