/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Verification

/-!
# Coupling an accepted cat to the data

Branches accepted after a faulty comparison, and the effect of the errors of an accepted cat on the
data.
-/

/-!
## Single-location Pauli support in the addressed dit verifier

Candidate wires are controls throughout. A phase on one verifier can feed
back only to the two candidate sites addressed by that verifier. Candidate
dit shifts never spread to other candidate wires in this schedule.
-/

section

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable (p : ℕ) [Fact p.Prime]

/-- The same native gates as the comparator core, listed individually.
The Boolean records the sign of the SUM as well as its endpoint. -/
noncomputable def stepGate (edges : Addresses I K) (b : K × Bool) :
    UnitaryCircuit (geometry edges) (System I K p) :=
  if b.2 then addGate p edges b else (addGate p edges b).adjoint

noncomputable def steps (edges : Addresses I K) :
    List (K × Bool) → UnitaryCircuit (geometry edges) (System I K p)
  | [] => UnitaryCircuit.id _ _
  | b :: bs => (stepGate p edges b).comp (steps edges bs)

def comparisonSteps (ks : List K) : List (K × Bool) :=
  ks.flatMap fun k => [(k, false), (k, true)]

theorem steps_comparisonSteps (edges : Addresses I K) (ks : List K) :
    (steps p edges (comparisonSteps ks)).op = (core p edges ks).op := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [comparisonSteps, List.flatMap_cons, List.cons_append, List.nil_append,
      steps, core, UnitaryCircuit.op_comp]
    rw [show List.flatMap (fun j : K => [(j, false), (j, true)]) ks = comparisonSteps ks from rfl,
      ih, Matrix.mul_assoc]
    rfl

def afterInteraction (b : K × Bool) (remaining : List K) : List (K × Bool) :=
  (if b.2 then [] else [(b.1, true)]) ++ comparisonSteps remaining

abbrev Error (I K : Type) (p : ℕ) := QuditPauli p (Site I K)

def evolve (edges : Addresses I K) (b : K × Bool) (P : Error I K p) : Error I K p :=
  if b.2 then QuditPauli.sumGateFun (control edges b) (target b) P
  else QuditPauli.sumGateInvFun (control edges b) (target b) P

private theorem addGate_global (edges : Addresses I K) (b : K × Bool) :
    (addGate p edges b).op =
      QuditClifford.sumGateMatrix (control edges b) (target b) (control_ne_target edges b) := by
  rw [addGate_op]
  ext y x
  rw [QuditClifford.sumGateMatrix, Qudit.permMatrix_apply]
  simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq, addEquiv]

theorem stepGate_mul_error (edges : Addresses I K) (b : K × Bool) (P : Error I K p) :
    (stepGate p edges b).op * P.toMatrix =
      (evolve p edges b P).toMatrix * (stepGate p edges b).op := by
  have hc := control_ne_target edges b
  have ha (Q : Error I K p) :
      (addGate p edges b).op * Q.toMatrix =
        (QuditPauli.sumGateFun (control edges b) (target b) Q).toMatrix *
          (addGate p edges b).op := by
    rw [addGate_global, ← QuditPauliAut.sumGate_apply _ _ hc]
    exact QuditClifford.sumGateMatrix_mul_toMatrix _ _ hc Q
  by_cases h : b.2
  · simpa only [stepGate, evolve, h, ite_true] using ha P
  · rw [stepGate, ite_eq_right h, UnitaryCircuit.op_adjoint, evolve, ite_eq_right h]
    let U := (addGate p edges b).op
    let Q := QuditPauli.sumGateInvFun (control edges b) (target b) P
    change Uᴴ * P.toMatrix = Q.toMatrix * Uᴴ
    have hQ := ha Q
    have hinv := QuditPauli.sumGateFun_sumGateInvFun hc P
    change QuditPauli.sumGateFun (control edges b) (target b) Q = P at hinv
    rw [hinv] at hQ
    have hU : U * Uᴴ = 1 := by
      have hm : U ∈ Matrix.unitaryGroup _ ℂ := (addGate p edges b).op_mem_unitaryGroup
      exact Matrix.mem_unitaryGroup_iff.mp hm
    have hU' : Uᴴ * U = 1 := by
      have hm : U ∈ Matrix.unitaryGroup _ ℂ := (addGate p edges b).op_mem_unitaryGroup
      exact Matrix.mem_unitaryGroup_iff'.mp hm
    calc
      Uᴴ * P.toMatrix = Uᴴ * (P.toMatrix * U) * Uᴴ := by
        simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = Q.toMatrix * Uᴴ := by rw [← hQ, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul]

/-- Candidate support is confined to the addressed endpoints, with no
phase on any other verifier. Verifier dit shifts can be more widely
distributed because the candidate wires are controls. -/
def Confined (edges : Addresses I K) (k : K) (P : Error I K p) : Prop :=
  (∀ i, i ≠ (edges k).1 → i ≠ (edges k).2 →
    P.x (.inl i) = 0 ∧ P.z (.inl i) = 0) ∧
  (∀ j, j ≠ k → P.z (.inr j) = 0)

omit [Fintype I] [Fintype K] in
theorem confined_of_interaction (edges : Addresses I K) (b : K × Bool) (P : Error I K p)
    (h : ∀ s ∉ pair edges b, P.x s = 0 ∧ P.z s = 0) : Confined p edges b.1 P := by
  constructor
  · intro i hl hr
    apply h
    cases hb : b.2 <;> simp [control, target, hb, hl, hr]
  · intro j hj
    exact (h (.inr j) (by simp [control, target, hj])).2

omit [Fintype I] [Fintype K] in
private theorem evolve_confined (edges : Addresses I K) (k : K) (b : K × Bool) (P : Error I K p)
    (h : Confined p edges k P) : Confined p edges k (evolve p edges b P) := by
  constructor
  · intro i hl hr
    have hx := (h.1 i hl hr).1
    have hz := (h.1 i hl hr).2
    have ht : (Sum.inl i : Site I K) ≠ target b := by simp [target]
    have hc : (Sum.inl i : Site I K) = control edges b → b.1 ≠ k := by
      intro he hk
      cases hb : b.2
      · exact hl (by simpa [control, hb, hk] using he)
      · exact hr (by simpa [control, hb, hk] using he)
    by_cases hi : (Sum.inl i : Site I K) = control edges b
    · have hzt : P.z (target b) = 0 := h.2 b.1 (hc hi)
      rw [hi] at hx hz
      by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
        QuditPauli.sumGateInvFun,
        hi, hzt, hx, hz]
    · by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
        QuditPauli.sumGateInvFun, Function.update_of_ne ht, Function.update_of_ne hi, hx, hz]
  · intro j hj
    have he := h.2 j hj
    by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
      QuditPauli.sumGateInvFun, control, he]

omit [Fintype I] [Fintype K] in
private theorem evolve_candidate_x (edges : Addresses I K) (b : K × Bool) (P : Error I K p)
    (i : I) : (evolve p edges b P).x (.inl i) = P.x (.inl i) := by
  by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
    QuditPauli.sumGateInvFun, target]

/-- Through any actual suffix of the addressed verifier, an internal
two-output Pauli can affect at most the two candidate endpoints of its
faulty comparison. The candidate dit-shift vector is unchanged. -/
theorem contained_suffix (edges : Addresses I K) (b : K × Bool) (suffix : List K)
    (P : Error I K p) (h : ∀ s ∉ pair edges b, P.x s = 0 ∧ P.z s = 0) :
    ∃ Q : Error I K p, Confined p edges b.1 Q ∧ (∀ i, Q.x (.inl i) = P.x (.inl i)) ∧
      (steps p edges (afterInteraction b suffix)).op * P.toMatrix =
        Q.toMatrix * (steps p edges (afterInteraction b suffix)).op := by
  have run (bs : List (K × Bool)) (P : Error I K p) (hP : Confined p edges b.1 P) :
      ∃ Q : Error I K p, Confined p edges b.1 Q ∧ (∀ i, Q.x (.inl i) = P.x (.inl i)) ∧
        (steps p edges bs).op * P.toMatrix = Q.toMatrix * (steps p edges bs).op := by
    induction bs generalizing P with
    | nil => exact ⟨P, hP, fun _ => rfl, by simp [steps]⟩
    | cons j js ih =>
      obtain ⟨Q, hQ, hx, he⟩ := ih (evolve p edges j P) (evolve_confined p edges b.1 j P hP)
      refine ⟨Q, hQ, fun i => (hx i).trans (evolve_candidate_x p edges j P i), ?_⟩
      rw [steps, UnitaryCircuit.op_comp, Matrix.mul_assoc, stepGate_mul_error,
        ← Matrix.mul_assoc, he, Matrix.mul_assoc]
  exact run _ _ (confined_of_interaction p edges b P h)

end FTQCLean.AharonovBenOr.Cat.Equality

end

section

open Matrix QuantumCircuit

/-!
## Applying an accepted cat to data

The order is candidate error, coordinate Fourier, data-controlled SUM,
then target readout. A dit error in the original cat frame feeds back
as a data phase. An original cat phase translates the syndrome report.
-/

section

open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Coupling

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

variable (p : ℕ) [Fact p.Prime]

/-- The residual candidate ket in the original cat frame, with shift
word `u` applied after the phase of total exponent `z`. -/
noncomputable def residualCat (u : Word I p) (z : ZMod p) : Word I p → ℂ :=
  fun y => shiftedCat p none z (y - u)

/-- The field-valued pairing of two words. -/
def pairing (x y : Word I p) : ZMod p := ∑ i, x i * y i

theorem fourier_residualCat (u : Word I p) (z : ZMod p) (y : Word I p) :
    ((parityFourier p).op *ᵥ residualCat p u z) y =
      QuditPauli.phaseChar p (pairing p y u) *
        (if parity p y = -z then amplitude p ^ Fintype.card I else 0) := by
  rw [← fourier_shiftedCat p none z y]
  change (∑ x : Word I p, (parityFourier p).op y x * residualCat p u z x) =
    QuditPauli.phaseChar p (pairing p y u) *
      ∑ x : Word I p, (parityFourier p).op y x * shiftedCat p none z x
  rw [← Equiv.sum_comp (Equiv.addRight u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (parityFourier p).op y (x + u) * shiftedCat p none z (x + u - u) = _
  rw [add_sub_cancel_right, parityFourier_entry, parityFourier_entry]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, pairing, AddChar.map_add_eq_mul]
  ring

/-- A fixed raw target-word branch for a supplied candidate ket. The
candidate first goes through the physical coordinate Fourier layer. -/
noncomputable def branch (word : A → Word I p) (φ : Word I p → ℂ) (r : Word I p) :
    Matrix A A ℂ :=
  (KrausFamily.traceRight A (Word I p)).op r *
    forwardMatrix (controlledAdd word) *
      (KrausFamily.attach A (fun _ : Unit => (parityFourier p).op *ᵥ φ)).op ()

theorem branch_apply (word : A → Word I p) (φ : Word I p → ℂ) (r : Word I p) (a b : A) :
    branch p word φ r a b =
      if a = b then ((parityFourier p).op *ᵥ φ) (r - word a) else 0 := by
  rw [branch, Matrix.mul_assoc, KrausFamily.traceRight_op,
    Matrix.conjTranspose_basisInclusion_mul_apply]
  change ((forwardMatrix (controlledAdd word)) *ᵥ
      (fun s => (KrausFamily.attach A (fun _ : Unit => (parityFourier p).op *ᵥ φ)).op ()
        s b)) (a, r) = _
  rw [forwardMatrix_mulVec]
  rfl

/-- Fixed raw branch of the existing native parallel data-to-target SUM
layer. `R` accompanies the data throughout the calculation. -/
noncomputable def nativeBranch (R : Type) [Fintype R] [DecidableEq R]
    (φ : Word I p → ℂ) (r : Word I p) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  (KrausFamily.traceRight (R × Word I p) (Word I p)).op r *
    syndromeSumWithReference p R *
      (KrausFamily.attach (R × Word I p)
        (fun _ : Unit => (parityFourier p).op *ᵥ φ)).op ()

theorem nativeBranch_eq (R : Type) [Fintype R] [DecidableEq R]
    (φ : Word I p → ℂ) (r : Word I p) :
    nativeBranch p R φ r = branch p (Prod.snd : R × Word I p → Word I p) φ r := by
  rw [nativeBranch, syndromeSumWithReference_eq]
  rfl

/-- A diagonal phase on data, with each term using the error on
the corresponding candidate coordinate. -/
noncomputable def dataPhase (word : A → Word I p) (u : Word I p) : Matrix A A ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (-(pairing p (word a) u))

/-- Change the root of a record to represent its shifted scalar
syndrome. The choice of root has no effect on the ideal branch. -/
def adjusted (r : Word I p) (z : ZMod p) : Word I p :=
  Function.update r none (r none + z)

theorem parity_adjusted (r : Word I p) (z : ZMod p) :
    parity p (adjusted p r z) = parity p r + z := by
  simp only [parity, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.sum_option,
    adjusted, Function.update_self, Function.update_of_ne (Option.some_ne_none _)]
  ring

/-- The same ideal syndrome projector, at the shifted report, with
a known global phase and a phase back-action on the data. -/
theorem residual_branch (word : A → Word I p) (u : Word I p) (z : ZMod p) (r : Word I p) :
    branch p word (residualCat p u z) r =
      QuditPauli.phaseChar p (pairing p r u) •
        (dataPhase p word u * syndromeBranch word (parityCode p) (adjusted p r z)) := by
  ext a b
  rw [branch_apply, fourier_residualCat, Matrix.smul_apply, dataPhase,
    Matrix.diagonal_mul, syndromeBranch_apply, smul_eq_mul]
  by_cases hab : a = b
  · have hz : parity p (r - word a) = -z ↔
        parity p (adjusted p r z - word a) = 0 := by
      simp only [map_sub, parity_adjusted]
      rw [add_sub_right_comm, add_eq_zero_iff_eq_neg]
    have hc : QuditPauli.phaseChar p (pairing p (r - word a) u) =
        QuditPauli.phaseChar p (pairing p r u) *
          QuditPauli.phaseChar p (-(pairing p (word a) u)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]
    have ht (y : Word I p) : syndromeTarget (parityCode p) y =
        if parity p y = 0 then amplitude p ^ Fintype.card I else 0 := by
      rw [← fourier_catKet, ← shiftedCat_zero p (none : Site I), fourier_shiftedCat, neg_zero]
    rw [ite_eq_left hab, ite_eq_left hab, hc, ht, mul_assoc]
    by_cases h : parity p (r - word a) = -z
    · rw [ite_eq_left h, ite_eq_left (hz.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hz.mpr h)]
  · simp [hab]

/-- Exact unnormalized raw native branch, including the reference.
The scalar phase cancels in the joint Kraus action. -/
theorem native_residual_map (R : Type) [Fintype R] [DecidableEq R]
    (u : Word I p) (z : ZMod p) (r : Word I p)
    (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) :
    (KrausFamily.single (nativeBranch p R (residualCat p u z) r)).map ρ =
      let word : R × Word I p → Word I p := Prod.snd
      let B := dataPhase p word u * syndromeBranch word (parityCode p) (adjusted p r z)
      B * ρ * Bᴴ := by
  rw [nativeBranch_eq, residual_branch, KrausFamily.map_single]
  let c := QuditPauli.phaseChar p (pairing p r u)
  have hc : c * star c = 1 := by
    simp only [c, GenPauli.star_addChar, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, mul_comm (star c) c, hc, one_smul]

omit [DecidableEq I] [Fintype A] in
/-- A pure phase in the original cat frame only translates the syndrome. -/
theorem dataPhase_zero (word : A → Word I p) : dataPhase p word 0 = 1 := by
  rw [dataPhase, ← Matrix.diagonal_one]
  congr 1
  funext a
  simp [pairing]

end FTQCLean.AharonovBenOr.Cat.Coupling

end

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

open SplitX

variable {n m : ℕ}

/-!
## Physical per-site controls, including partial enables

Evaluate the Fourier, private controlled SUM and target trace on a
single computational basis term. A common effective value contributes
only a scalar on each parity sector. The other coordinates give an
operator with literal matrix support on the data. A reference register
is retained without measuring the data.
-/

section

open Cat Cat.Coupling

noncomputable section

abbrev Bits (n : ℕ) := Cat.Word (Fin n) 2

abbrev Joint (n : ℕ) (R : Type) := R × Bits n

abbrev Index (n : ℕ) := Option (Fin n)

abbrev DataOp (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

abbrev JointOp (n : ℕ) (R : Type) := Matrix (Joint n R) (Joint n R) ℂ

def digit (b : Bool) : ZMod 2 := if b then 1 else 0

def bits (x : Paper.Site n → Bool) : Bits n := fun i => digit (x ((finSuccEquiv n).symm i))

variable (R : Type) [Fintype R] [DecidableEq R]

/-- At site i, coefficient 0 means no coupling and 1 means CNOT.
Each coefficient depends on a separate local control. -/
def masked (w v r : Bits n) : JointOp n R :=
  (KrausFamily.traceRight (Joint n R) (Bits n)).op r *
    weightedSyndromeSumWithReference 2 w R *
    (KrausFamily.attach (Joint n R)
      (fun _ : Unit => (parityFourier 2).op *ᵥ (Pi.single v 1 : Bits n → ℂ))).op ()

def sector (n : ℕ) (s : ZMod 2) : JointOp n R :=
  Matrix.diagonal fun a => if parity 2 a.2 = s then 1 else 0

def SectorLocal (D : Finset (Index n)) (s : ZMod 2) (B : JointOp n R) : Prop :=
  ∃ E : DataOp n, Matrix.IsSupportedOn (X := fun _ => ZMod 2) E D ∧
    B * sector R n s = ((1 : Matrix R R ℂ) ⊗ₖ E) * sector R n s

theorem masked_apply (w v r : Bits n) (a b : Joint n R) :
    masked R w v r a b =
      if a = b then amplitude 2 ^ (Fintype.card (Fin n) + 1) *
        QuditPauli.phaseChar 2 (pairing 2 (r - weightedSyndromeWord 2 w a.2) v)
      else 0 := by
  rw [masked, weightedSyndromeSumWithReference_eq]
  change branch 2 (weightedSyndromeWord 2 w ∘ Prod.snd : Joint n R → Bits n)
    (Pi.single v 1) r a b = _
  rw [branch_apply, Matrix.mulVec_single_one]
  simp only [Function.comp_apply, Matrix.col_apply, parityFourier_entry, pairing]

def factor (w v r : Bits n) (s t : ZMod 2) (x : Bits n) : ℂ :=
  amplitude 2 ^ (Fintype.card (Fin n) + 1) *
    QuditPauli.phaseChar 2 (pairing 2 r v - s * t - pairing 2 x (fun i => w i * v i - t))

theorem factor_eq (w v r x : Bits n) (t : ZMod 2) :
    factor w v r (parity 2 x) t x =
      amplitude 2 ^ (Fintype.card (Fin n) + 1) *
        QuditPauli.phaseChar 2 (pairing 2 (r - weightedSyndromeWord 2 w x) v) := by
  unfold factor
  congr 2
  simp only [parity, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairing, Pi.sub_apply,
    weightedSyndromeWord, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_sub_sub_cancel_right]
  congr 1
  have move (a b c : ZMod 2) : a * (b * c) = b * a * c := by
    rw [← mul_assoc, mul_comm a b]
  exact Finset.sum_congr rfl fun i _ => move (x i) (w i) (v i)

theorem supported_diagonal (D : Finset (Index n)) (f : Bits n → ℂ)
    (hf : ∀ x y, (∀ i ∈ D, x i = y i) → f x = f y) :
    Matrix.IsSupportedOn (X := fun _ => ZMod 2) (Matrix.diagonal f) D := by
  constructor
  · rintro x y ⟨i, _, hi⟩
    exact Matrix.diagonal_apply_ne _ (fun h => hi (congrFun h i))
  · intro x y u v hx hy hxy huv
    have hiff : x = y ↔ u = v := by
      constructor
      · intro he
        funext i
        by_cases hi : i ∈ D
        · rw [← hx i hi, ← hy i hi, he]
        · exact huv i hi
      · intro he
        funext i
        by_cases hi : i ∈ D
        · rw [hx i hi, hy i hi, he]
        · exact hxy i hi
    simp only [Matrix.diagonal_apply, hiff, hf x u hx]

theorem masked_local (D : Finset (Index n)) (w v r : Bits n) (s t : ZMod 2)
    (ht : ∀ i ∉ D, w i * v i = t) : SectorLocal R D s (masked R w v r) := by
  refine ⟨Matrix.diagonal (factor w v r s t), supported_diagonal D _ ?_, ?_⟩
  · intro x y h
    unfold factor
    suffices pairing 2 x (fun i => w i * v i - t) =
        pairing 2 y (fun i => w i * v i - t) by rw [this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ D
    · rw [h i hi]
    · simp [ht i hi]
  · ext a b
    rw [sector, Matrix.mul_diagonal, Matrix.mul_diagonal, masked_apply,
      ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst b
      by_cases hs : parity 2 a.2 = s
      · subst s
        simp [factor_eq]
      · simp [hs]
    · simp [hab]

end

end

/-!
## Coherent branch support of the reconciled binary verifier

On a fixed data parity sector, the common support set survives coherent
sums with arbitrary complex amplitudes. An endpoint Weyl term on the
target changes the raw readout or its scalar, and a data Weyl term is
paid at its physical site. The common set is chosen before the branch,
packet values, reference, parity, readout and superposition.
-/

noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]

variable {D : Finset (Index n)} {s : ZMod 2} {B : JointOp n R}

theorem SectorLocal.post (h : SectorLocal R D s B) (A : DataOp n)
    (hA : Matrix.IsSupportedOn (X := fun _ => ZMod 2) A D) :
    SectorLocal R D s (((1 : Matrix R R ℂ) ⊗ₖ A) * B) := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨A * E, hA.mul hE, ?_⟩
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

def sectorSpace (R : Type) [Fintype R] [DecidableEq R] (D : Finset (Index n)) (s : ZMod 2) :
    Submodule ℂ (JointOp n R) where
  carrier := {A | SectorLocal R D s A}
  zero_mem' := by
    refine ⟨0, Matrix.IsSupportedOn.zero D, ?_⟩
    rw [Matrix.kronecker_zero]
  add_mem' := by
    rintro A B ⟨E, hE, hA⟩ ⟨G, hG, hB⟩
    refine ⟨E + G, hE.add hG, ?_⟩
    rw [Matrix.kronecker_add, Matrix.add_mul, Matrix.add_mul, hA, hB]
  smul_mem' := by
    rintro c A ⟨E, hE, hA⟩
    refine ⟨c • E, hE.smul c, ?_⟩
    rw [Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul, hA]

/-- At the final three-port gate retain the data X and Z exponents
and the target X exponent. The private control is consumed. -/
def dataFault (d : Device n m) : QuditPauli 2 (Index n) :=
  ⟨bits (fun i => (endGate d i).left), bits (fun i => (endGate d i).right), 0⟩

def targetShift (d : Device n m) := bits (fun i => (endGate d i).tape)

def term (R : Type) [Fintype R] [DecidableEq R] (d : Device n m) (b : Bool) (q : Pick m)
    (r : Bits n) : JointOp n R :=
  ((1 : Matrix R R ℂ) ⊗ₖ QuditPauli.toMatrix (dataFault d)) *
    masked R (bits (vote d b q)) (bits (cat d b)) (r - targetShift d)

theorem term_support (d : Device n m) (b : Bool) (q : Pick m) (r : Bits n)
    (z : Bool) (h : ∀ i ∉ D, effective d b q ((finSuccEquiv n).symm i) = z ∧
      endGate d ((finSuccEquiv n).symm i) = zero) :
    SectorLocal R D s (term R d b q r) := by
  refine SectorLocal.post (masked_local R D _ _ _ s (digit z) ?_) _ ?_
  · intro i hi
    rw [← (h i hi).1]
    simp only [bits, effective]
    cases cat d b ((finSuccEquiv n).symm i) <;>
      cases vote d b q ((finSuccEquiv n).symm i) <;> simp [digit]
  · have hs : (dataFault d).support ⊆ D := by
      intro i hi
      by_contra hn
      simp [GenPauli.mem_support, dataFault, bits, (h i hn).2, zero, digit] at hi
    exact (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar 2) (dataFault d)).mono hs

/-- Linear extension permits interference of the two cat terms, phase
faults in the reversible prefix, and branch selection by work labels.
No positivity, product law, or conditional normalization is used here. -/
theorem coherent_support (F : Finset (Gate n m)) (q : Pick m) (hF : F.card ≤ 1) :
    ∃ D : Finset (Index n), D.card ≤ 2 * F.card ∧
      ∀ (R K : Type) [Fintype R] [DecidableEq R] [Fintype K]
        (s : ZMod 2) (p : K → Device n m) (b : K → Bool) (r : K → Bits n) (c : K → ℂ),
        SectorLocal R D s (∑ k, c k • term R (packet F (p k)) (b k) q (r k)) := by
  obtain ⟨T, ht, h⟩ := private_support F q hF
  let D := T.map (finSuccEquiv n).toEmbedding
  refine ⟨D, by simpa [D] using ht, ?_⟩
  intro R K _ _ _ s p b r c
  change _ ∈ sectorSpace R D s
  refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ ?_)
  obtain ⟨z, hz⟩ := h (p k) (b k)
  apply term_support _ _ _ _ z
  intro i hi
  refine hz _ (fun hm => hi ?_)
  exact Finset.mem_map.mpr ⟨_, hm, (finSuccEquiv n).apply_symm_apply i⟩

end

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

/-!
## Accepted candidate after one comparison interaction fault

The input to the comparison is the clean cat. A single Pauli follows one
native SUM or inverse SUM, on its two outputs. The other comparisons,
including preparation and raw readout of all fresh verifiers, are ideal.
-/

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

variable (p : ℕ) [Fact p.Prime]

abbrev Wire (J : Type) := Cat.Site J

def throughInteraction (pre : List K) (b : K × Bool) : List (K × Bool) :=
  comparisonSteps pre ++ if b.2 then [(b.1, false), (b.1, true)] else [(b.1, false)]

theorem steps_append (edges : Addresses (Wire J) K) (pre post : List (K × Bool)) :
    (steps p edges (pre ++ post)).op = (steps p edges post).op * (steps p edges pre).op := by
  induction pre with
  | nil => simp [steps]
  | cons j js ih =>
    simp only [List.cons_append, steps, UnitaryCircuit.op_comp, ih, Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] in
private theorem through_append_after (pre post : List K) (b : K × Bool) :
    throughInteraction pre b ++ afterInteraction b post =
      comparisonSteps (pre ++ b.1 :: post) := by
  obtain ⟨k, o⟩ := b
  cases o <;> simp [throughInteraction, afterInteraction, comparisonSteps, List.append_assoc]

/-- Matrix of the actual addressed sequence with the location Pauli
inserted immediately after interaction `b`. -/
noncomputable def faultOp (edges : Addresses (Wire J) K) (pre post : List K) (b : K × Bool)
    (P : Error (Wire J) K p) : Matrix (Packet (Wire J) K p) (Packet (Wire J) K p) ℂ :=
  ((steps p edges (afterInteraction b post)).op * P.toMatrix) *
    (steps p edges (throughInteraction pre b)).op

private theorem faultOp_eq (edges : Addresses (Wire J) K) (pre post : List K) (b : K × Bool)
    (P Q : Error (Wire J) K p)
    (h : (steps p edges (afterInteraction b post)).op * P.toMatrix =
      Q.toMatrix * (steps p edges (afterInteraction b post)).op) :
    faultOp p edges pre post b P = Q.toMatrix * (core p edges (pre ++ b.1 :: post)).op := by
  rw [faultOp, h, Matrix.mul_assoc, ← steps_append, through_append_after, steps_comparisonSteps]

/-- Insert fresh verifiers and select their physical computational
readout. The preparation and read matrices are those of the native schedule. -/
noncomputable def faultyCandidateBranch (edges : Addresses (Wire J) K)
    (pre post : List K) (b : K × Bool) (P : Error (Wire J) K p) (r : Record K p) :
    Matrix (Word J p) (Word J p) ℂ :=
  fun y x => faultOp p edges pre post b P (pack p y r) (pack p x 0)

theorem faultyCandidateBranch_eq_layers (edges : Addresses (Wire J) K)
    (pre post : List K) (b : K × Bool) (P : Error (Wire J) K p)
    (f : (freshLayer p edges).Index) (d : (readLayer p edges).Index) (y x : Word J p) :
    (((readLayer p edges).kraus KrausGate.ev d * faultOp p edges pre post b P) *
      (freshLayer p edges).kraus KrausGate.ev f) (port p y) (port p x) =
      faultyCandidateBranch p edges pre post b P (readValue p d) y x := by
  rw [Matrix.mul_apply]
  simp only [freshLayer_kraus, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mul_apply, readLayer_kraus, ite_mul, zero_mul, one_mul,
    faultyCandidateBranch]

def candidateX (Q : Error (Wire J) K p) : Word J p := fun i => Q.x (.inl i)

def candidateZ (Q : Error (Wire J) K p) : ZMod p := ∑ i : Wire J, Q.z (.inl i)

def verifierX (Q : Error (Wire J) K p) : Record K p := fun k => Q.x (.inr k)

omit [Fintype K] [DecidableEq K] in
private theorem clean_diff (edges : Addresses (Wire J) K) (y : Word J p)
    (h : onSupport p Finset.univ y) : diff p edges y = 0 := by
  have hy (i : Wire J) : y i = y none := by
    cases i with
    | none => rfl
    | some j => simpa only [onSupport, Finset.mem_univ, ite_true] using h j
  funext k
  simp [diff, hy]

private theorem core_column (edges : Addresses (Wire J) K) (ks : List K)
    (hn : ks.Nodup) (hall : ∀ k, k ∈ ks) (y : Packet (Wire J) K p) (x : Word J p) :
    (core p edges ks).op y (pack p x 0) =
      if y = pack p x (diff p edges x) then 1 else 0 := by
  calc
    _ = ((core p edges ks).op *ᵥ Pi.single (pack p x 0) 1) y := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    _ = _ := ?_
  simp only [core_mulVec p edges ks hn, Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext s
    cases s with
    | inl i => exact congrFun h (.inl i)
    | inr k =>
      have hk : k ∈ ks.toFinset := List.mem_toFinset.mpr (hall k)
      have hd : y (.inr k) - diff p edges (fun i => y (.inl i)) k = 0 := by
        simpa only [before, pack, Pi.zero_apply, hk, ite_true] using congrFun h (.inr k)
      have hx : (fun i => y (.inl i)) = x := funext fun i => congrFun h (.inl i)
      rw [hx] at hd
      exact sub_eq_zero.mp hd
  · rintro rfl
    funext s
    cases s with
    | inl _ => rfl
    | inr k =>
      have hk : k ∈ ks.toFinset := List.mem_toFinset.mpr (hall k)
      simp [before, pack, hk]

private theorem faultKet_entry (edges : Addresses (Wire J) K) (pre post : List K)
    (b : K × Bool) (P Q : Error (Wire J) K p)
    (hc : faultOp p edges pre post b P = Q.toMatrix * (core p edges (pre ++ b.1 :: post)).op)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post)
    (r : Record K p) (y : Word J p) :
    (faultyCandidateBranch p edges pre post b P r *ᵥ catKet p) y =
      ∑ x : Word J p, Q.toMatrix (pack p y r) (pack p x 0) * catKet p x := by
  simp only [Matrix.mulVec, dotProduct, faultyCandidateBranch, hc, Matrix.mul_apply,
    core_column p edges _ hn hall, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : onSupport p Finset.univ x
  · rw [clean_diff p edges x hx]
  · simp [catKet, partialCat, hx]

private theorem error_entry (Q : Error (Wire J) K p) (r : Record K p) (y x : Word J p) :
    Q.toMatrix (pack p y r) (pack p x 0) =
      if x = y - candidateX p Q ∧ r = verifierX p Q then
        QuditPauli.phaseChar p Q.phase *
          QuditPauli.phaseChar p (∑ i : Wire J, Q.z (.inl i) * x i) else 0 := by
  rw [QuditPauli.toMatrix_apply]
  have he : pack p y r = pack p x 0 + Q.x ↔ x = y - candidateX p Q ∧ r = verifierX p Q := by
    constructor
    · intro h
      exact ⟨funext fun i => (eq_sub_iff_add_eq.mpr (congrFun h (.inl i)).symm),
        funext fun k => by
          simpa only [Pi.add_apply, pack, Pi.zero_apply, zero_add, verifierX] using
            congrFun h (.inr k)⟩
    · rintro ⟨hx, hr⟩
      funext s
      cases s with
      | inl i => exact (eq_sub_iff_add_eq.mp (congrFun hx i)).symm
      | inr k =>
        simpa only [Pi.add_apply, pack, Pi.zero_apply, zero_add, verifierX] using congrFun hr k
  simp [he, dotProduct, Fintype.sum_sum_type, pack]

omit [Fintype K] [DecidableEq K] in
private theorem phase_constant (Q : Error (Wire J) K p) (x : Word J p) :
    QuditPauli.phaseChar p (∑ i : Wire J, Q.z (.inl i) * x i) * catKet p x =
      shiftedCat p none (candidateZ p Q) x := by
  unfold shiftedCat
  by_cases hx : onSupport p Finset.univ x
  · have hy (i : Wire J) : x i = x none := by
      cases i with
      | none => rfl
      | some j => simpa only [onSupport, Finset.mem_univ, ite_true] using hx j
    have he : (∑ i : Wire J, Q.z (.inl i) * x i) = candidateZ p Q * x none := by
      simp only [hy, candidateZ, Finset.sum_mul]
    rw [he]
  · simp [catKet, partialCat, hx]

/-- An exact conditional branch once a Pauli has been conjugated
through the physical suffix. -/
theorem faultyCandidate_of_output (edges : Addresses (Wire J) K) (pre post : List K)
    (b : K × Bool) (P Q : Error (Wire J) K p)
    (he : (steps p edges (afterInteraction b post)).op * P.toMatrix =
      Q.toMatrix * (steps p edges (afterInteraction b post)).op)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post)
    (r : Record K p) :
    faultyCandidateBranch p edges pre post b P r *ᵥ catKet p =
      if r = verifierX p Q then
        QuditPauli.phaseChar p Q.phase • Coupling.residualCat p (candidateX p Q) (candidateZ p Q)
      else 0 := by
  funext y
  rw [faultKet_entry p edges pre post b P Q (faultOp_eq p edges pre post b P Q he) hn hall]
  simp only [error_entry]
  by_cases hr : r = verifierX p Q
  · simp only [hr, eq_self, and_true, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Pi.smul_apply, smul_eq_mul, Coupling.residualCat, mul_assoc, phase_constant]
  · simp [hr]

/-- At most one candidate shift, phases confined to two endpoints, and
the complete exact unnormalized branch for every verifier report. -/
theorem faultyCandidate_clean (edges : Addresses (Wire J) K) (pre post : List K)
    (b : K × Bool) (P : Error (Wire J) K p)
    (hP : ∀ s ∉ pair edges b, P.x s = 0 ∧ P.z s = 0)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post) :
    ∃ Q : Error (Wire J) K p, Confined p edges b.1 Q ∧
      (∀ i, Sum.inl i ≠ control edges b → candidateX p Q i = 0) ∧
      ∀ r, faultyCandidateBranch p edges pre post b P r *ᵥ catKet p =
        if r = verifierX p Q then
          QuditPauli.phaseChar p Q.phase • Coupling.residualCat p (candidateX p Q) (candidateZ p Q)
        else 0 := by
  obtain ⟨Q, hc, hx, he⟩ := contained_suffix p edges b post P hP
  exact ⟨Q, hc, fun i hi => (hx i).trans (hP (.inl i) (by simp [hi, target])).1,
    faultyCandidate_of_output p edges pre post b P Q he hn hall⟩

end FTQCLean.AharonovBenOr.Cat.Equality

end

/-!
## Data effect of accepted candidate errors

Ideal verification of a dirty input gives an unnormalized clean cat.
For one fault during a final comparison on a clean cat, the native
coupling has at most one site of data phase back-action. The reported
syndrome can nevertheless be wrong and requires independent protection.
-/

namespace FTQCLean.AharonovBenOr.Cat.Coupling

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-- A site phase on the data subsystem. The reference index is untouched. -/
noncomputable def localPhase (R : Type) [DecidableEq R] (i : Site I) (e : ZMod p) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (-(a.2 i * e))

theorem localPhase_neg_mul (R : Type) [Fintype R] [DecidableEq R] (i : Site I) (e : ZMod p) :
    localPhase p R i (-e) * localPhase p R i e = 1 := by
  rw [localPhase, localPhase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [← AddChar.map_add_eq_mul, mul_neg, neg_neg, add_neg_cancel, AddChar.map_zero_eq_one]

omit [DecidableEq I] in
theorem dataPhase_local (R : Type) [DecidableEq R] (u : Word I p) (i : Site I)
    (h : ∀ j ≠ i, u j = 0) :
    dataPhase p (Prod.snd : R × Word I p → Word I p) u = localPhase p R i (u i) := by
  unfold dataPhase localPhase
  congr 1
  funext a
  have he : pairing p a.2 u = a.2 i * u i := by
    unfold pairing
    exact Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, mul_zero])
      (fun hi => False.elim (hi (Finset.mem_univ i)))
  rw [he]

private theorem nativeBranch_smul (R : Type) [Fintype R] [DecidableEq R]
    (c : ℂ) (φ : Word I p → ℂ) (r : Word I p) :
    nativeBranch p R (c • φ) r = c • nativeBranch p R φ r := by
  rw [nativeBranch_eq, nativeBranch_eq]
  ext a b
  rw [branch_apply, Matrix.mulVec_smul, Matrix.smul_apply, branch_apply]
  by_cases hab : a = b <;> simp [hab]

private theorem nativeBranch_zero (R : Type) [Fintype R] [DecidableEq R] (r : Word I p) :
    nativeBranch p R (0 : Word I p → ℂ) r = 0 := by
  rw [nativeBranch_eq]
  ext a b
  rw [branch_apply, Matrix.mulVec_zero]
  simp

section SingleComparison

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The candidate address of the particular faulty interaction. -/
def candidateAddress (edges : Equality.Addresses (Site I) K) (b : K × Bool) : Site I :=
  if b.2 then (edges b.1).2 else (edges b.1).1

/-- What a single late comparison fault can do through actual data
coupling. Every impossible verifier report has zero joint branch. The
other report selects the shifted syndrome and a single-site data phase. -/
theorem faultyComparison_native_map (R : Type) [Fintype R] [DecidableEq R]
    (edges : Equality.Addresses (Site I) K) (pre post : List K) (b : K × Bool)
    (P : Equality.Error (Site I) K p)
    (hP : ∀ s ∉ Equality.pair edges b, P.x s = 0 ∧ P.z s = 0)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post) :
    ∃ Q : Equality.Error (Site I) K p, Equality.Confined p edges b.1 Q ∧
      ∀ (s : Equality.Record K p) (r : Word I p)
        (ρ : Matrix (R × Word I p) (R × Word I p) ℂ),
      (KrausFamily.single (nativeBranch p R
        (Equality.faultyCandidateBranch p edges pre post b P s *ᵥ catKet p) r)).map ρ =
        if s = Equality.verifierX p Q then
          let i := candidateAddress edges b
          let D := localPhase p R i (Equality.candidateX p Q i)
          let B := D * syndromeBranch Prod.snd (parityCode p)
            (adjusted p r (Equality.candidateZ p Q))
          B * ρ * Bᴴ
        else 0 := by
  obtain ⟨Q, hQ, hx, h⟩ := Equality.faultyCandidate_clean p edges pre post b P hP hn hall
  refine ⟨Q, hQ, fun s r ρ => ?_⟩
  rw [h s]
  by_cases hs : s = Equality.verifierX p Q
  · rw [ite_eq_left hs, ite_eq_left hs, nativeBranch_smul, KrausFamily.map_single]
    let c := QuditPauli.phaseChar p Q.phase
    have hc : star c * c = 1 := by
      simp only [c, GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, hc, one_smul, ← KrausFamily.map_single, native_residual_map]
    dsimp only
    have hx' (j : Site I) (hj : j ≠ candidateAddress edges b) :
        Equality.candidateX p Q j = 0 :=
      hx j (fun he => hj (Sum.inl.inj he))
    rw [dataPhase_local p R _ (candidateAddress edges b) hx']
  · rw [ite_eq_right hs, ite_eq_right hs, nativeBranch_zero, KrausFamily.map_single, zero_mul,
      zero_mul]

end SingleComparison

/-- On a block with a definite true syndrome, the data error is a diagonal
conjugation, with exact unnormalized weight at each compatible raw word.
A subsequent ideal read of the same syndrome therefore sees the same
sector even after a data phase. -/
theorem residual_on_coset (R : Type) [Fintype R] [DecidableEq R]
    (u e r : Word I p) (z : ZMod p) (ρ : Matrix (R × Word I p) (R × Word I p) ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → parity p a.2 = parity p e ∧ parity p b.2 = parity p e) :
    (KrausFamily.single (nativeBranch p R (residualCat p u z) r)).map ρ =
      if parity p r = parity p e - z then
        let D := dataPhase p Prod.snd u
        (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ • (D * ρ * Dᴴ)
      else 0 := by
  rw [native_residual_map]
  let D := dataPhase p (Prod.snd : R × Word I p → Word I p) u
  let B := syndromeBranch (Prod.snd : R × Word I p → Word I p) (parityCode p) (adjusted p r z)
  change (D * B) * ρ * (D * B)ᴴ = _
  have hfactor : (D * B) * ρ * (D * B)ᴴ = D * (B * ρ * Bᴴ) * Dᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hB : B * ρ * Bᴴ =
      if parity p r = parity p e - z then (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ • ρ
      else 0 := by
    rw [show B = syndromeBranch Prod.snd (parityCode p) (adjusted p r z) from rfl,
      syndromeBranch_on_coset _ _ e _ ρ (fun a b h => ?_)]
    · simp only [mem_parityCode, map_sub, parity_adjusted, sub_eq_zero, ← eq_sub_iff_add_eq]
    · simpa only [mem_parityCode, map_sub, sub_eq_zero] using hρ a b h
  rw [hfactor, hB]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- A pure candidate phase changes only the reported syndrome. A true
syndrome sector and every data/reference coherence in it are retained. -/
theorem purePhase_on_coset (R : Type) [Fintype R] [DecidableEq R]
    (e r : Word I p) (z : ZMod p) (ρ : Matrix (R × Word I p) (R × Word I p) ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → parity p a.2 = parity p e ∧ parity p b.2 = parity p e) :
    (KrausFamily.single (nativeBranch p R (residualCat p 0 z) r)).map ρ =
      if parity p r = parity p e - z then (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ • ρ
      else 0 := by
  rw [residual_on_coset p R 0 e r z ρ hρ]
  simp only [dataPhase_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

section IndependentReports

variable {S : Type} [DecidableEq S]

/-- Decode three readings of a stable syndrome when one reading may differ. -/
def reportVote (a b c : S) : S := if a = b then a else c

theorem reportVote_eq (a b c t : S)
    (h : (a = t ∧ b = t) ∨ (a = t ∧ c = t) ∨ (b = t ∧ c = t)) :
    reportVote a b c = t := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · simp [reportVote, ha, hb]
  · simp [reportVote, ha, hc]
  · by_cases ha : a = t <;> simp_all [reportVote]

omit [DecidableEq S] in
/-- With two possible syndromes, two reports cannot correct one arbitrary
report corruption. Either component of a disagreeing pair can be true. -/
theorem two_reports_insufficient {a b : S} (hne : a ≠ b) :
    ¬ ∃ D : S → S → S, ∀ x y t, x = t ∨ y = t → D x y = t := by
  rintro ⟨D, hD⟩
  exact hne ((hD a b a (Or.inl rfl)).symm.trans (hD a b b (Or.inr rfl)))

end IndependentReports

section IdealVerification

variable {n : ℕ}

/-- With ideal checks, even a dirty supplied candidate yields only a
scalar multiple of the clean cat on acceptance. The order here is
phase probe first and adjacent comparison second. -/
theorem idealAccepted_clean (φ : Word (Fin n) p → ℂ) :
    ∃ c : ℂ, ∀ (is : List (Site (Fin n))) (ks : List (Fin n)),
      is.Nodup → (∀ i, i ∈ is) → ks.Nodup → (∀ k, k ∈ ks) →
      (Equality.physicalBranch p (Equality.adjacent n) ks
          (Equality.selected p (Equality.adjacent n) ks 0) *
        Probe.physicalBranch p is (Probe.selected p is 0)) *ᵥ φ = c • catKet p := by
  let m := (p : ℂ)⁻¹ * ∑ a : ZMod p, φ (fun _ => a)
  have ha : amplitude p ≠ 0 := by
    apply inv_ne_zero
    have h : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by
      exact_mod_cast (Fact.out : p.Prime).pos))
    exact_mod_cast h
  refine ⟨m / amplitude p, fun is ks hin hia hkn hka => ?_⟩
  rw [Probe.selectedBranch_eq p is hin hia, Equality.selectedBranch_eq p _ ks hkn hka,
    ← Matrix.mulVec_mulVec]
  funext y
  rw [Equality.branch_mulVec]
  by_cases hy : onSupport p Finset.univ y
  · rw [ite_eq_left ((Equality.adjacent_zero_iff p y).mpr hy), Probe.branch_mulVec]
    have hy' (i : Site (Fin n)) : y i = y none := by
      cases i with
      | none => rfl
      | some j => simpa only [onSupport, Finset.mem_univ, ite_true] using hy j
    have hsum : (∑ a : ZMod p, φ (Probe.backShift p a y)) =
        ∑ a : ZMod p, φ (fun _ => a) := by
      let e : Equiv.Perm (ZMod p) :=
        ⟨fun a => y none - a, fun a => y none - a, fun a => sub_sub_cancel _ _,
          fun a => sub_sub_cancel _ _⟩
      calc
        _ = ∑ a : ZMod p, φ (fun _ => e a) :=
          Finset.sum_congr rfl fun a _ => congrArg φ (funext fun i => by
            change y i - a = y none - a
            rw [hy' i])
        _ = _ := Equiv.sum_comp e (fun a : ZMod p => φ (fun _ => a))
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, hsum,
      Pi.smul_apply, smul_eq_mul, catKet, partialCat, ite_eq_left hy, m]
    rw [div_mul_cancel₀ _ ha]
  · rw [ite_eq_right (mt (Equality.adjacent_zero_iff p y).mp hy)]
    simp [hy, catKet, partialCat]

end IdealVerification

end FTQCLean.AharonovBenOr.Cat.Coupling

end
