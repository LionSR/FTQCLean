/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.Joint
import FTQCLean.FT.AlgorithmicFT.CNOT.Det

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

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι]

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
  (C : JointCircuit B ι κ Lg)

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

omit [DecidableEq κ] in
/-- Products of checks are additive in the exponent matrix. (2406.17653 SI §B) -/
theorem checkSymp_add (K K' : Matrix (Fin B × Bool) κ F2) :
    C.checkSymp (K + K') = C.checkSymp K + C.checkSymp K' := by
  rw [checkSymp, checkSymp, checkSymp, Symp.mk_add]
  congr 1 <;> funext p <;> simp [Matrix.add_mul]

omit [DecidableEq κ] in
/-- The empty product of checks has zero symplectic vector. (2406.17653 SI §B) -/
theorem checkSymp_zero : C.checkSymp 0 = 0 := by
  rw [checkSymp, ← Symp.mk_zero]
  congr 1 <;> funext p <;> simp

omit [DecidableEq κ] in
/-- The empty product of checks is the identity. (2406.17653 SI §B) -/
theorem checkOp_zero : C.checkOp 0 = 1 := by
  rw [checkOp, checkSymp_zero]
  rfl

omit [DecidableEq κ] in
/-- Under the fold-CSS condition, an `X` combination and a `Z` combination of checks are
orthogonal. (2406.17653 SI §B) -/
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

omit [DecidableEq κ] in
/-- Under the fold-CSS condition, `z` and `x` parts of two check products are orthogonal.
(2406.17653 SI §B) -/
theorem z_dotProduct_x (hC : C.IsCSS) (K K' : Matrix (Fin B × Bool) κ F2) :
    Symp.z (C.checkSymp K) ⬝ᵥ Symp.x (C.checkSymp K') = 0 := by
  simp only [checkSymp, Symp.z_mk, Symp.x_mk, dotProduct, Fintype.sum_prod_type,
    Matrix.mul_apply]
  exact Finset.sum_eq_zero fun b _ => C.sum_mul_sum_eq_zero hC _ _

omit [DecidableEq κ] in
/-- **Products of checks form a group**: for a fold-symmetric CSS code, the product of the checks
with coefficients `K` and `K'` is the product with coefficients `K + K'`, phases included. -/
theorem checkOp_mul (hC : C.IsCSS) (K K' : Matrix (Fin B × Bool) κ F2) :
    C.checkOp K * C.checkOp K' = C.checkOp (K + K') := by
  ext1
  · simp [checkOp, checkSymp_add]
  · simp [checkOp, checkSymp_add]
  · simp only [checkOp, GenPauli.mul_phase, GenPauli.ofSymp_phase, GenPauli.ofSymp_z,
      GenPauli.ofSymp_x, C.z_dotProduct_x hC, map_zero, add_zero]

omit [DecidableEq κ] in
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

omit [Fintype κ] [DecidableEq κ] in
/-- Fold coordinates invert the unfolding. (2406.17653 SI §B) -/
theorem foldSymp_unfoldSymp (u : Symp (Fin B × ι) F2) : foldSymp C.σ (C.unfoldSymp u) = u := by
  funext i
  rcases i with ⟨b, q⟩ | ⟨b, q⟩
  · rfl
  · simp [foldSymp, blockSymp, unfoldSymp, C.hσ]

omit [DecidableEq κ] in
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

omit [DecidableEq ι] in
/-- Cyclic rearrangement of the trace pairing of fold coordinates. (2406.17653 SI §B) -/
theorem trace_mul_transpose_mul (A : Matrix (Fin B × Bool) (Fin B × Bool) F2)
    (W : Matrix (Fin B × Bool) ι F2) (Y : Matrix (Fin B × Bool) ι F2) :
    Matrix.trace (Y * (A * W)ᵀ) = Matrix.trace ((Aᵀ * Y) * Wᵀ) := by
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
/-- Two vectors with the same pairing against all fold-coordinate errors are equal. (2406.17653
SI §B) -/
theorem eq_of_form_foldSymp {s t : Symp (Fin B × ι) F2}
    (h : ∀ W, Symp.form (foldSymp C.σ W) s = Symp.form (foldSymp C.σ W) t) : s = t := by
  have h0 : s - t = 0 := by
    refine Symp.form_nondegenerate.1 (s - t) fun u => ?_
    rw [← C.foldSymp_unfoldSymp u, Symp.form_comm, map_sub, h, sub_self]
  exact sub_eq_zero.1 h0

omit [DecidableEq κ] in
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

/-! ### The checks as products of checks -/

/-- The coefficient matrix of the single check `j` of the virtual block `v`. -/
def unitK (v : Fin B × Bool) (j : κ) : Matrix (Fin B × Bool) κ F2 :=
  Matrix.of fun v' j' => if v' = v ∧ j' = j then 1 else 0

/-- Entries of the product of a unit exponent matrix with the checks. (2406.17653 SI §B) -/
theorem unitK_mul_apply (v : Fin B × Bool) (j : κ) (v' : Fin B × Bool) (q : ι) :
    (unitK v j * C.H) v' q = if v' = v then C.H j q else 0 := by
  simp only [unitK, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : v' = v <;> simp [h]

/-- A `Z` check is the check product of a unit exponent matrix. (2406.17653 SI §B) -/
theorem zCheck_eq (b : Fin B) (j : κ) : C.zCheck b j = C.checkOp (unitK (b, false) j) := by
  ext1
  · funext p; simp [zCheck, checkOp, checkSymp, unitK_mul_apply]
  · funext p; simp [zCheck, checkOp, checkSymp, unitK_mul_apply, blockVec]
  · rfl

/-- An `X` check is the check product of a unit exponent matrix. (2406.17653 SI §B) -/
theorem xCheck_eq (b : Fin B) (j : κ) : C.xCheck b j = C.checkOp (unitK (b, true) j) := by
  ext1
  · funext p; simp [xCheck, checkOp, checkSymp, unitK_mul_apply, blockVec]
  · funext p; simp [xCheck, checkOp, checkSymp, unitK_mul_apply]
  · rfl

omit [DecidableEq κ] in
/-- A measured check of a round is a check product. (2406.17653 SI §B) -/
theorem eq_checkOp_of_mem {P : Pauli (Fin B × ι)} (hP : P ∈ Set.range C.checkOp)
    {K : Matrix (Fin B × Bool) κ F2} (h : P.toSymp = C.checkSymp K) : P = C.checkOp K := by
  obtain ⟨K', rfl⟩ := hP
  rw [checkOp, GenPauli.toSymp_ofSymp] at h
  rw [checkOp, h]
  rfl

/-- Measuring a check product leaves a check product carried, under the fold-CSS condition.
(2406.17653 SI §B) -/
theorem stepOK_check (hC : C.IsCSS) (c : C.Lbl → F2) (ℓ : C.Lbl) (v : Fin B × Bool) (j : κ) :
    LOp.StepOK (Mech := C.Mech) c (Set.range C.checkOp) (LOp.meas ℓ (C.checkOp (unitK v j))) := by
  rintro _ ⟨K, rfl⟩
  refine ⟨C.commute_checkOp hC _ _, ?_⟩
  split_ifs
  · exact ⟨_, (C.checkOp_mul hC _ _).symm⟩
  · exact ⟨K, rfl⟩

/-! ### Forward propagation of products of checks -/

/-- The coefficients of a parity on the check labels of round `n`. -/
def Cr (c : C.Lbl → F2) (n : ℕ) : Matrix (Fin B × Bool) κ F2 :=
  Matrix.of fun v j => if h : n < C.T + 1 then c (Sum.inl (⟨n, h⟩, v, j)) else 0

/-- The `Z`-check part of `Cr`. -/
def CrZ (c : C.Lbl → F2) (n : ℕ) : Matrix (Fin B × Bool) κ F2 :=
  Matrix.of fun v j => if v.2 then 0 else C.Cr c n v j

/-- The `X`-check part of `Cr`. -/
def CrX (c : C.Lbl → F2) (n : ℕ) : Matrix (Fin B × Bool) κ F2 :=
  Matrix.of fun v j => if v.2 then C.Cr c n v j else 0

omit [Fintype κ] [DecidableEq κ] in
/-- The round contributions of the `Z` and `X` checks sum to the round contribution. (2406.17653
SI §B) -/
theorem CrZ_add_CrX (c : C.Lbl → F2) (n : ℕ) : C.CrZ c n + C.CrX c n = C.Cr c n := by
  ext v j
  simp only [CrZ, CrX, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
/-- A fault slot does not change the carried check product. (2406.17653 SI §B) -/
theorem fwd_slot (c : C.Lbl → F2) (n : ℕ) (R : Pauli (Fin B × ι)) :
    LOp.FwdOK c (C.slot n) R ∧ LOp.fwdR c (C.slot n) R = R := by
  unfold slot
  split_ifs
  · refine LOp.fwd_fix c _ R (fun op h => ?_) (fun ℓ h => ?_) (fun ℓ P h => ?_)
    · rcases List.mem_append.1 h with h | h <;> exact LOp.noGate_faults op h
    · rw [LOp.lbls_append, LOp.lbls_faults, LOp.lbls_faults] at h; simp at h
    · rcases List.mem_append.1 h with h | h <;> (obtain ⟨a, -, ha⟩ := LOp.mem_faults h; cases ha)
  · exact ⟨trivial, rfl⟩

omit [DecidableEq κ] in
/-- A `Z`-check round multiplies the carried check product by the measured `Z` checks.
(2406.17653 SI §B) -/
theorem fwd_zRound (hC : C.IsCSS) (c : C.Lbl → F2) (n : ℕ) (K : Matrix (Fin B × Bool) κ F2) :
    LOp.FwdOK c (C.zRound n) (C.checkOp K) ∧
      LOp.fwdR c (C.zRound n) (C.checkOp K) = C.checkOp (K + C.CrZ c n) := by
  classical
  unfold zRound
  split_ifs with h
  · have hinv := LOp.fwd_of_inv (Mech := C.Mech) c (Set.range C.checkOp)
      (LOp.trips (univ : Finset (Fin B × κ)).toList fun a =>
        (Sum.inl (⟨n, h⟩, (a.1, false), a.2), C.zCheck a.1 a.2,
          Sum.inr (⟨n, h⟩, (a.1, false), a.2), GenPauli.X (a.1, C.piv a.2)))
      (fun op hop => ?_) _ ⟨K, rfl⟩
    · refine ⟨hinv.1, C.eq_checkOp_of_mem hinv.2 ?_⟩
      rw [LOp.toSymp_fwdR c _ (fun op h => LOp.noGate_trips op h), checkOp,
        GenPauli.toSymp_ofSymp, checkSymp_add, LOp.xacc_trips, LOp.zacc_trips,
        Finset.sum_map_toList, Finset.sum_map_toList]
      congr 1
      refine Symp.ext_xz ?_ ?_ <;> funext p
      · simp [checkSymp, CrZ, Cr, h, zCheck, Matrix.mul_apply]
      · simp [checkSymp, CrZ, Cr, h, zCheck, Finset.sum_apply, blockVec, Fintype.sum_prod_type,
          Matrix.mul_apply]
    · obtain ⟨a, -, rfl | rfl⟩ := LOp.mem_trips hop
      · trivial
      · rw [zCheck_eq]; exact C.stepOK_check hC c _ _ _
  · refine ⟨trivial, ?_⟩
    have : C.CrZ c n = 0 := by ext v j; simp [CrZ, Cr, h]
    rw [this, add_zero]
    rfl

omit [DecidableEq κ] in
/-- An `X`-check round multiplies the carried check product by the measured `X` checks.
(2406.17653 SI §B) -/
theorem fwd_xRound (hC : C.IsCSS) (c : C.Lbl → F2) (n : ℕ) (K : Matrix (Fin B × Bool) κ F2) :
    LOp.FwdOK c (C.xRound n) (C.checkOp K) ∧
      LOp.fwdR c (C.xRound n) (C.checkOp K) = C.checkOp (K + C.CrX c n) := by
  classical
  unfold xRound
  split_ifs with h
  · have hinv := LOp.fwd_of_inv (Mech := C.Mech) c (Set.range C.checkOp)
      (LOp.trips (univ : Finset (Fin B × κ)).toList fun a =>
        (Sum.inl (⟨n, h⟩, (a.1, true), a.2), C.xCheck a.1 a.2,
          Sum.inr (⟨n, h⟩, (a.1, true), a.2), GenPauli.Z (a.1, C.σ (C.piv a.2))))
      (fun op hop => ?_) _ ⟨K, rfl⟩
    · refine ⟨hinv.1, C.eq_checkOp_of_mem hinv.2 ?_⟩
      rw [LOp.toSymp_fwdR c _ (fun op h => LOp.noGate_trips op h), checkOp,
        GenPauli.toSymp_ofSymp, checkSymp_add, LOp.xacc_trips, LOp.zacc_trips,
        Finset.sum_map_toList, Finset.sum_map_toList]
      congr 1
      refine Symp.ext_xz ?_ ?_ <;> funext p
      · simp [checkSymp, CrX, Cr, h, xCheck, Finset.sum_apply, blockVec, Fintype.sum_prod_type,
          Matrix.mul_apply]
      · simp [checkSymp, CrX, Cr, h, xCheck, Matrix.mul_apply]
    · obtain ⟨a, -, rfl | rfl⟩ := LOp.mem_trips hop
      · trivial
      · rw [xCheck_eq]; exact C.stepOK_check hC c _ _ _
  · refine ⟨trivial, ?_⟩
    have : C.CrX c n = 0 := by ext v j; simp [CrX, Cr, h]
    rw [this, add_zero]
    rfl

omit [DecidableEq κ] in
/-- A gate layer carries a check product to the check product of the transposed layer.
(2406.17653 SI §B) -/
theorem fwd_layerOps (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (c : C.Lbl → F2) (n : ℕ) (K : Matrix (Fin B × Bool) κ F2) :
    LOp.FwdOK c (C.layerOps n) (C.checkOp K) ∧
      LOp.fwdR c (C.layerOps n) (C.checkOp K) = C.checkOp ((C.sector.lay n)ᵀ * K) := by
  unfold layerOps
  split_ifs with h
  · refine ⟨LOp.fwdOK_gates _ _ _, ?_⟩
    rw [LOp.fwdR_gates, C.apply_checkOp _ (hinv _) (hstab _),
      show C.sector.lay n = C.lay ⟨n, h⟩ from dite_eq_left h]
  · refine ⟨trivial, ?_⟩
    rw [show C.sector.lay n = 1 from dite_eq_right h, transpose_one, Matrix.one_mul]
    rfl

omit [DecidableEq κ] in
/-- One stage carries the check product of `K` to that of the next exponent matrix. (2406.17653
SI §B) -/
theorem fwd_stage (hC : C.IsCSS) (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (c : C.Lbl → F2) (n : ℕ) (K : Matrix (Fin B × Bool) κ F2) :
    LOp.FwdOK c (C.stage n) (C.checkOp K) ∧
      LOp.fwdR c (C.stage n) (C.checkOp K) =
        C.checkOp ((C.sector.lay n)ᵀ * (K + C.Cr c n)) := by
  rw [stage]
  simp only [LOp.fwdOK_append, LOp.fwdR_append]
  obtain ⟨s1, s2⟩ := C.fwd_slot c n (C.checkOp K)
  obtain ⟨z1, z2⟩ := C.fwd_zRound hC c n K
  obtain ⟨x1, x2⟩ := C.fwd_xRound hC c n (K + C.CrZ c n)
  obtain ⟨l1, l2⟩ := C.fwd_layerOps hinv hstab c n (K + C.Cr c n)
  rw [s2, z2, x2, add_assoc, CrZ_add_CrX, l2]
  exact ⟨⟨⟨⟨s1, z1⟩, x1⟩, l1⟩, rfl⟩

/-- The check coefficients of the operator carried by a parity. -/
def Kseq (c : C.Lbl → F2) (K : Matrix (Fin B × Bool) κ F2) : ℕ → Matrix (Fin B × Bool) κ F2
  | 0 => K
  | n + 1 => (C.sector.lay n)ᵀ * (Kseq c K n + C.Cr c n)

omit [DecidableEq κ] in
/-- The stages carry the check product along the exponent sequence `Kseq`. (2406.17653 SI §B) -/
theorem fwd_stages (hC : C.IsCSS) (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (c : C.Lbl → F2) (K : Matrix (Fin B × Bool) κ F2) (k : ℕ) :
    LOp.FwdOK c (C.stages 0 k) (C.checkOp K) ∧
      LOp.fwdR c (C.stages 0 k) (C.checkOp K) = C.checkOp (C.Kseq c K k) := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    rw [stages_succ, LOp.fwdOK_append, LOp.fwdR_append, ih.2]
    have := C.fwd_stage hC hinv hstab c k (C.Kseq c K k)
    exact ⟨⟨ih.1, ih.2 ▸ this.1⟩, this.2⟩

/-! ### Preparation and final measurements -/

omit [Fintype κ] [DecidableEq κ] in
/-- Preparation of a `Z`-type operator from the zero state. (2406.17653 SI §B) -/
theorem fwdR_prep_ofZ (c : C.Lbl → F2) (w : Fin B × ι → F2) :
    LOp.fwdR c C.prep (GenPauli.ofZ w) =
      ⟨fun p => if C.plusBlk p.1 then w p else 0, fun p => if C.plusBlk p.1 then 0 else w p,
        0⟩ := by
  rw [prep, LOp.fwdR_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
  ext1
  · funext p; simp [GenPauli.ofZ]
  · funext p; simp [GenPauli.ofZ]
  · simp [GenPauli.ofZ]

/-- The `Z`-type stabilizer of `|0…0⟩` whose image under the preparation is `checkOp K`, for
coefficients `K` on the virtual blocks outside the frame. -/
def startW (K : Matrix (Fin B × Bool) κ F2) : Fin B × ι → F2 :=
  fun p => if C.plusBlk p.1 then (K * C.H) (p.1, true) (C.σ p.2) else (K * C.H) (p.1, false) p.2

omit [DecidableEq κ] in
/-- An exponent matrix supported on rows killed by the checks multiplies to zero. (2406.17653 SI
§B) -/
theorem mul_H_eq_zero_of_row {K : Matrix (Fin B × Bool) κ F2} {v : Fin B × Bool}
    (h : ∀ j, K v j = 0) (q : ι) : (K * C.H) v q = 0 := by
  simp [Matrix.mul_apply, h]

omit [DecidableEq κ] in
/-- Preparation produces the starting check product of a detector. (2406.17653 SI §B) -/
theorem fwdR_prep_startW (c : C.Lbl → F2) (K : Matrix (Fin B × Bool) κ F2)
    (hK : ∀ v j, C.sector.frameBlk v = true → K v j = 0) :
    LOp.fwdR c C.prep (GenPauli.ofZ (C.startW K)) = C.checkOp K := by
  rw [fwdR_prep_ofZ]
  ext1
  · funext p
    by_cases hb : C.plusBlk p.1 = true
    · simp [hb, startW, checkOp, checkSymp]
    · have := C.mul_H_eq_zero_of_row (fun j => hK (p.1, true) j (by simpa using hb)) (C.σ p.2)
      simp [hb, checkOp, checkSymp, this]
  · funext p
    by_cases hb : C.plusBlk p.1 = true
    · have := C.mul_H_eq_zero_of_row (fun j => hK (p.1, false) j (by simpa using hb)) p.2
      simp [hb, checkOp, checkSymp, this]
    · simp [hb, startW, checkOp, checkSymp]
  · rfl

/-- The operators carried into the final measurements: trivial phase, `X`-type on the
`X`-measured blocks and `Z`-type on the others. -/
def finalSet : Set (Pauli (Fin B × ι)) :=
  {P | P.phase = 0 ∧ (∀ p, C.xMeasBlk p.1 = true → P.z p = 0) ∧
    (∀ p, C.xMeasBlk p.1 = false → P.x p = 0)}

omit [Fintype κ] [DecidableEq κ] in
/-- Accumulated operators of the final transversal measurement. (2406.17653 SI §B) -/
theorem acc_final (c : C.Lbl → F2) :
    LOp.xacc c C.final = (fun p => if C.xMeasBlk p.1 then c (Sum.inr p) else 0) ∧
      LOp.zacc c C.final = (fun p => if C.xMeasBlk p.1 then 0 else c (Sum.inr p)) := by
  rw [final, LOp.xacc_meass, LOp.zacc_meass, Finset.sum_map_toList, Finset.sum_map_toList]
  constructor <;> funext p <;> by_cases hp : C.xMeasBlk p.1 = true <;>
    simp only [Finset.sum_apply, apply_ite, hp, ↓reduceIte, Bool.false_eq_true] <;>
    rw [Finset.sum_eq_single p (fun b _ hb => by split_ifs <;> simp [Ne.symm hb])
      (by simp)] <;> simp [hp]

omit [Fintype κ] [DecidableEq κ] in
/-- The final measurements carry an operator in the final invariant set to a stabilizer.
(2406.17653 SI §B) -/
theorem fwd_final (c : C.Lbl → F2) (R : Pauli (Fin B × ι)) (hR : R ∈ C.finalSet) :
    LOp.FwdOK c C.final R ∧ LOp.fwdR c C.final R = GenPauli.ofSymp (R.toSymp +
      Symp.mk (fun p => if C.xMeasBlk p.1 then c (Sum.inr p) else 0)
        (fun p => if C.xMeasBlk p.1 then 0 else c (Sum.inr p))) := by
  have hinv := LOp.fwd_of_inv c C.finalSet C.final (fun op hop => ?_) R hR
  · refine ⟨hinv.1, ?_⟩
    obtain ⟨h0, -, -⟩ := hinv.2
    have ht := LOp.toSymp_fwdR c C.final (fun op h => LOp.noGate_meass op h) R
    rw [(C.acc_final c).1, (C.acc_final c).2] at ht
    ext1
    · exact congrArg Symp.x ht
    · exact congrArg Symp.z ht
    · exact h0
  · obtain ⟨p, -, rfl⟩ := LOp.mem_meass hop
    rintro R ⟨h0, hz, hx⟩
    by_cases hp : C.xMeasBlk p.1 = true
    · simp only [hp, ↓reduceIte]
      refine ⟨Pauli.commute_iff.2 ?_, ?_⟩
      · simp [Symp.form_eq_add, GenPauli.toSymp, hz p hp]
      · split_ifs
        · refine ⟨by simp [h0, hz p hp], fun p' hp' => by simp [hz p' hp'], fun p' hp' => ?_⟩
          have : p' ≠ p := fun h => by rw [h] at hp'; simp [hp] at hp'
          simp [hx p' hp', this]
        · exact ⟨h0, hz, hx⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.not_eq_true] at hp
      refine ⟨Pauli.commute_iff.2 ?_, ?_⟩
      · simp [Symp.form_eq_add, GenPauli.toSymp, hx p hp]
      · split_ifs
        · refine ⟨by simp [h0], fun p' hp' => ?_, fun p' hp' => by simp [hx p' hp']⟩
          have : p' ≠ p := fun h => by rw [h] at hp'; simp [hp] at hp'
          simp [hz p' hp', this]
        · exact ⟨h0, hz, hx⟩

/-! ### The parities of the detectors -/

omit [Fintype κ] [DecidableEq κ] in
/-- The restriction map on a check label. (2406.17653 SI §B) -/
theorem rho_inl (u : C.Lbl → F2) (m : Fin (C.T + 1) × (Fin B × Bool) × κ) :
    C.rho u (Sum.inl m) = u (Sum.inl m) := rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The restriction map on a final-measurement label. (2406.17653 SI §B) -/
theorem rho_inr (u : C.Lbl → F2) (b : Fin B) (t : Bool) (q : ι) :
    C.rho u (Sum.inr ((b, t), q)) =
      if t then u (Sum.inr (b, C.σ q)) else u (Sum.inr (b, q)) := rfl

/-- The parity of the labels of a detector. -/
def cd (d : C.JDet) (ℓ : C.Lbl) : F2 :=
  C.detLinJ (Pi.single ℓ 1) d

omit [Fintype κ] in
/-- Coefficients of a detector on check labels. (2406.17653 SI §B) -/
theorem cd_inl (d : C.JDet) (m : Fin (C.T + 1) × (Fin B × Bool) × κ) :
    C.cd d (Sum.inl m) = C.sector.detFun (Pi.single (Sum.inl m) 1) d := by
  change C.sector.detFun (C.rho (Pi.single (Sum.inl m) 1)) d = _
  congr 1
  funext x
  rcases x with m' | ⟨⟨b, t⟩, q⟩
  · simp [rho_inl, Pi.single_apply]
  · rw [rho_inr]
    cases t <;> simp

omit [Fintype κ] in
/-- Coefficients of a detector on final-measurement labels. (2406.17653 SI §B) -/
theorem cd_inr (d : C.JDet) (p : Fin B × ι) :
    C.cd d (Sum.inr p) =
      (if C.sector.active d.1 d.2.1 ∧ (d.1 : ℕ) = C.T + 1 ∧ (p.1, false) = d.2.1 then
        C.H d.2.2 p.2 else 0) +
      (if C.sector.active d.1 d.2.1 ∧ (d.1 : ℕ) = C.T + 1 ∧ (p.1, true) = d.2.1 then
        C.H d.2.2 (C.σ p.2) else 0) := by
  have hr : C.rho (Pi.single (Sum.inr p) 1) =
      Pi.single (Sum.inr ((p.1, false), p.2)) 1 + Pi.single (Sum.inr ((p.1, true), C.σ p.2)) 1 := by
    funext x
    rcases x with m | ⟨⟨b, t⟩, q⟩
    · simp [rho_inl]
    · rw [rho_inr]
      obtain ⟨b', q'⟩ := p
      cases t
      · simp [Pi.single_apply]
      · have hq : (q = C.σ q') ↔ (C.σ q = q') :=
          ⟨fun h => by rw [h, C.hσ], fun h => by rw [← h, C.hσ]⟩
        simp [Pi.single_apply, hq]
  change C.sector.detLin (C.rho (Pi.single (Sum.inr p) 1)) d = _
  rw [hr, map_add, Pi.add_apply]
  exact congrArg₂ (· + ·) (C.sector.detFun_single_inr _ d) (C.sector.detFun_single_inr _ d)

/-- The unit coefficient matrix of an active detector. -/
def E (d : C.JDet) : Matrix (Fin B × Bool) κ F2 :=
  Matrix.of fun v j => if C.sector.active d.1 d.2.1 ∧ v = d.2.1 ∧ j = d.2.2 then 1 else 0

omit [Fintype κ] in
/-- Entries of the transposed layer times the round exponent matrix. (2406.17653 SI §B) -/
theorem transpose_mul_E_apply (A : Matrix (Fin B × Bool) (Fin B × Bool) F2) (d : C.JDet)
    (v' : Fin B × Bool) (j' : κ) :
    (Aᵀ * C.E d) v' j' = if C.sector.active d.1 d.2.1 ∧ j' = d.2.2 then A d.2.1 v' else 0 := by
  simp only [Matrix.mul_apply, E, of_apply, transpose_apply, mul_ite, mul_one, mul_zero]
  by_cases h : C.sector.active d.1 d.2.1 ∧ j' = d.2.2
  · rw [Finset.sum_eq_single d.2.1]
    · simp [h]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.2⟩ h
    · rfl

/-- Entries of the round exponent matrix times the checks. (2406.17653 SI §B) -/
theorem E_mul_H_apply (d : C.JDet) (v : Fin B × Bool) (q : ι) :
    (C.E d * C.H) v q = if C.sector.active d.1 d.2.1 ∧ v = d.2.1 then C.H d.2.2 q else 0 := by
  simp only [Matrix.mul_apply, E, of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : C.sector.active d.1 d.2.1 ∧ v = d.2.1
  · rw [Finset.sum_eq_single d.2.2]
    · simp [h]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl

omit [Fintype κ] in
/-- The round contribution of a detector's coefficients is its round exponent matrix.
(2406.17653 SI §B) -/
theorem Cr_cd (d : C.JDet) (n : ℕ) (hn : n < C.T + 1) :
    C.Cr (C.cd d) n = (if n = d.1.val then C.E d else 0) +
      (if d.1.val ≠ 0 ∧ n = d.1.val - 1 then (C.sector.lay n)ᵀ * C.E d else 0) := by
  ext v' j'
  simp only [Cr, of_apply, hn, ↓reduceDIte, cd_inl]
  refine (C.sector.detFun_single_inl
    ((⟨n, hn⟩, v', j') : Fin (C.sector.T + 1) × (Fin B × Bool) × κ) d).trans ?_
  obtain ⟨⟨t, ht⟩, v, j⟩ := d
  rw [Matrix.add_apply]
  by_cases h1 : n = t
  · subst h1
    have h2 : ¬ (n ≠ 0 ∧ n = n - 1) := by omega
    have h3 : ¬ (¬n = 0 ∧ n = n - 1 ∧ j' = j) := fun h => by omega
    by_cases ha : C.sector.active n v <;> simp [h2, h3, ha, E]
  · by_cases h2 : t ≠ 0 ∧ n = t - 1
    · obtain ⟨-, rfl⟩ := h2
      have ht0 : t ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Matrix.zero_apply, zero_add, ht0, ne_eq, not_false_eq_true,
        true_and, and_true]
      rw [transpose_mul_E_apply]
      by_cases ha : C.sector.active t v <;> simp [ha]
    · have h3 : ¬ (t ≠ 0 ∧ n = t - 1 ∧ j' = j) := fun h => h2 ⟨h.1, h.2.1⟩
      simp [h1, h2, h3]

omit [Fintype κ] in
/-- The round exponent matrix is its own negative over `F₂`. (2406.17653 SI §B) -/
theorem E_add_self (d : C.JDet) : C.E d + C.E d = 0 := by
  ext i j; exact CharTwo.add_self_eq_zero (C.E d i j)

omit [Fintype κ] [DecidableEq κ] in
/-- The virtual layer matrices of the sector square to the identity. (2406.17653 SI §B) -/
theorem sector_lay_mul_self (hinv : ∀ n, C.lay n * C.lay n = 1) (n : ℕ) :
    (C.sector.lay n)ᵀ * (C.sector.lay n)ᵀ = 1 := by
  rw [← transpose_mul, ← transpose_one]
  congr 1
  by_cases h : n < C.T
  · rw [show C.sector.lay n = C.lay ⟨n, h⟩ from dite_eq_left h, hinv]
  · rw [show C.sector.lay n = 1 from dite_eq_right h, Matrix.one_mul]

omit [Fintype κ] in
/-- **The check coefficients carried by a detector**: the unit matrix of the detector at its own
time, zero at every other time. -/
theorem Kseq_cd (hinv : ∀ n, C.lay n * C.lay n = 1) (d : C.JDet) :
    ∀ n ≤ C.T + 1, C.Kseq (C.cd d) (if d.1.val = 0 then C.E d else 0) n =
      if n = d.1.val then C.E d else 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    by_cases h : d.1.val = 0
    · simp [Kseq, h]
    · simp [Kseq, h, Ne.symm h]
  | succ n ih =>
    intro hn
    rw [Kseq, ih (by omega), C.Cr_cd d n (by omega)]
    obtain ⟨⟨t, ht⟩, v, j⟩ := d
    simp only
    by_cases h1 : n = t
    · subst h1
      have h2 : ¬ (n ≠ 0 ∧ n = n - 1) := by omega
      have hE := C.E_add_self (⟨n, ht⟩, v, j)
      simp [h2, hE]
    · by_cases h2 : t ≠ 0 ∧ n = t - 1
      · obtain ⟨ht0, rfl⟩ := h2
        have h1' : t - 1 + 1 = t := by omega
        simp [h1, ht0, h1', ← Matrix.mul_assoc, C.sector_lay_mul_self hinv]
      · simp [h1, h2, show n + 1 ≠ t by omega]

/-! ### The carried stabilizers of the detectors -/

omit [Fintype κ] in
/-- A detector's starting coefficients lie on frame-free blocks. (2406.17653 SI §B) -/
theorem start_frame (d : C.JDet) (v : Fin B × Bool) (j : κ) (hv : C.sector.frameBlk v = true) :
    (if d.1.val = 0 then C.E d else 0) v j = 0 := by
  by_cases h : d.1.val = 0
  · simp only [h, ↓reduceIte, E, of_apply]
    rw [ite_eq_right_iff]
    rintro ⟨ha, rfl, -⟩
    have := ha.1 rfl
    rw [this] at hv
    exact absurd hv (by simp)
  · simp [h]

/-- Final measurement coefficients of a detector on `X`-measured blocks. (2406.17653 SI §B) -/
theorem final_z (d : C.JDet) (p : Fin B × ι) (hp : C.xMeasBlk p.1 = true) :
    ((if C.T + 1 = d.1.val then C.E d else 0) * C.H) (p.1, false) p.2 = 0 := by
  by_cases h : C.T + 1 = d.1.val
  · simp only [h, ↓reduceIte, E_mul_H_apply]
    rw [ite_eq_right_iff]
    rintro ⟨ha, hv⟩
    have := ha.2 h.symm
    rw [← hv] at this
    simp [hp] at this
  · simp [h]

/-- Final measurement coefficients of a detector on `Z`-measured blocks. (2406.17653 SI §B) -/
theorem final_x (d : C.JDet) (p : Fin B × ι) (hp : C.xMeasBlk p.1 = false) :
    ((if C.T + 1 = d.1.val then C.E d else 0) * C.H) (p.1, true) (C.σ p.2) = 0 := by
  by_cases h : C.T + 1 = d.1.val
  · simp only [h, ↓reduceIte, E_mul_H_apply]
    rw [ite_eq_right_iff]
    rintro ⟨ha, hv⟩
    have := ha.2 h.symm
    rw [← hv] at this
    simp [hp] at this
  · simp [h]

/-- The final coefficients of a detector form an operator in the final invariant set.
(2406.17653 SI §B) -/
theorem final_sum (d : C.JDet) :
    C.checkSymp (if C.T + 1 = d.1.val then C.E d else 0) +
      Symp.mk (fun p => if C.xMeasBlk p.1 then C.cd d (Sum.inr p) else 0)
        (fun p => if C.xMeasBlk p.1 then 0 else C.cd d (Sum.inr p)) = 0 := by
  refine Symp.ext_xz ?_ ?_ <;> funext p
  · by_cases hp : C.xMeasBlk p.1 = true
    · by_cases h : C.T + 1 = d.1.val
      · obtain ⟨⟨t, ht⟩, v, j⟩ := d
        simp only at h
        subst h
        by_cases ha : C.sector.active (C.T + 1) v
        · have hm := ha.2 rfl
          have hf : (p.1, false) ≠ v := fun h => by rw [← h] at hm; simp [hp] at hm
          simp [checkSymp, E_mul_H_apply, cd_inr, hp, ha, hf, CharTwo.add_self_eq_zero]
        · simp [checkSymp, E_mul_H_apply, cd_inr, ha]
      · simp [checkSymp, cd_inr, h, Ne.symm h]
    · simp only [Bool.not_eq_true] at hp
      simp [checkSymp, C.final_x d p hp, hp]
  · by_cases hp : C.xMeasBlk p.1 = true
    · simp [checkSymp, C.final_z d p hp, hp]
    · by_cases h : C.T + 1 = d.1.val
      · obtain ⟨⟨t, ht⟩, v, j⟩ := d
        simp only at h
        subst h
        by_cases ha : C.sector.active (C.T + 1) v
        · have hm := ha.2 rfl
          have hf : (p.1, true) ≠ v := fun h => by rw [← h] at hm; simp [hp] at hm
          simp [checkSymp, E_mul_H_apply, cd_inr, hp, ha, hf, CharTwo.add_self_eq_zero]
        · simp [checkSymp, E_mul_H_apply, cd_inr, ha]
      · simp [checkSymp, cd_inr, h, Ne.symm h]

/-- **The stabilizer carried by a detector**: the `Z`-type stabilizer of `|0…0⟩` that the
preparation turns into the check of the detector, for a detector at time `0`, the identity
otherwise, is carried through the circuit, multiplied by the measured operators of the labels of
the detector, to the identity. -/
theorem fwd_cd (hC : C.IsCSS) (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K')
    (d : C.JDet) :
    LOp.FwdOK (C.cd d) C.ops (GenPauli.ofZ (C.startW (if d.1.val = 0 then C.E d else 0))) ∧
      LOp.fwdR (C.cd d) C.ops
        (GenPauli.ofZ (C.startW (if d.1.val = 0 then C.E d else 0))) = 1 := by
  have hP := C.fwdR_prep_startW (C.cd d) _ (fun v j hv => C.start_frame d v j hv)
  have hS := C.fwd_stages hC hinv hstab (C.cd d) (if d.1.val = 0 then C.E d else 0) (C.T + 1)
  rw [C.Kseq_cd hinv d (C.T + 1) le_rfl] at hS
  have hSl := C.fwd_slot (C.cd d) (C.T + 1)
    (C.checkOp (if C.T + 1 = d.1.val then C.E d else 0))
  have hF := C.fwd_final (C.cd d) (C.checkOp (if C.T + 1 = d.1.val then C.E d else 0))
    ⟨rfl, fun p hp => C.final_z d p hp, fun p hp => C.final_x d p hp⟩
  rw [ops]
  simp only [LOp.fwdOK_append, LOp.fwdR_append]
  rw [hP, hS.2, hSl.2, hF.2]
  refine ⟨⟨⟨⟨LOp.fwdOK_gates _ _ _, hS.1⟩, hSl.1⟩, hF.1⟩, ?_⟩
  rw [checkOp, GenPauli.toSymp_ofSymp, final_sum]
  rfl

/-- **The detectors of a joint-frame transversal Clifford circuit are deterministic** (Zhou et
al., arXiv:2406.17653v2, SI Section *Algorithmic fault tolerance*, detectors of the transversal
circuit): for a fold-symmetric CSS code (`hC`), layers acting on the fold coordinates by
involutions (`hinv`) and mapping the group of products of checks, phases included, to itself
(`hstab`), every detector vanishes on every fault-free record of positive Born-rule probability.
-/
theorem detOK (hC : C.IsCSS) (hinv : ∀ n, C.lay n * C.lay n = 1)
    (hstab : ∀ n K, ∃ K', CliffordCircuit.apply (C.gates n) (C.checkOp K) = C.checkOp K') :
    C.DetOK := by
  intro v hv
  funext d
  change LOp.lpar (fun ℓ => C.detLinJ (Pi.single ℓ 1) d) C.ops ⬝ᵥ v = 0
  obtain ⟨h1, h2⟩ := C.fwd_cd hC hinv hstab d
  exact LOp.lpar_dotProduct_eq_of_fwd _ _ C.measHerm_ops _ _ 0 v
    LOp.isStabState_zeroStab.1 (by rw [signed_zero]; exact LOp.ofZ_mem_zeroStab _) h1 h2 hv

end JointCircuit

end AFT
