/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ReversibleArithmetic
import FTQCLean.Clifford.QuditClifford
import QICLean.Channel.KrausMap.KrausFamilyAncilla
import Mathlib.Algebra.Group.Subgroup.Finite
import QICLean.Circuit.Model.Unitary

/-!
# The SUM half of the syndrome measurement

The transversal weighted SUM layer and the half-round of syndrome extraction for the polynomial
code.
-/

/-!
## The polynomial-code SUM syndrome half-round

The data word controls an addition into a fresh target uniform on a classical
additive code. The coherent operator retains that target. Slicing it at any
raw target word gives a scalar times the projector onto one coset.

A reference is included in the input basis using the projection to the data
word as the control. The matrix identities apply to arbitrary joint operators.

### Source calculation

In Aharonov–Ben-Or, DOI 10.1137/S0097539799359385, published §4.10,
the basis-word arrow suppresses the codeword component of the data.
For data word `w + e` and target word `u`, a SUM sends the target to
`u + w + e`. The target becomes uniform on `C + e` after summing over
`u ∈ C`, since translation by `w ∈ C` permutes `C`.
`coherentSyndromeOp_apply` and `syndromeBranch_on_coset` give the literal
basis action and the resulting linear identity, respectively.
-/

section

open scoped Matrix
open Matrix BigOperators
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

section Syndrome

attribute [local instance] Classical.propDecidable

variable {A W : Type} [Fintype A] [DecidableEq A] [AddCommGroup W] [Fintype W]
  [DecidableEq W]

/-- The common amplitude of words in the normalized uniform target. -/
noncomputable def syndromeAmplitude (C : AddSubgroup W) : ℂ :=
  ((Real.sqrt (Nat.card C : ℝ))⁻¹ : ℝ)

/-- The target ket is uniform on the computational words of the code. -/
noncomputable def syndromeTarget (C : AddSubgroup W) (u : W) : ℂ :=
  if u ∈ C then syndromeAmplitude C else 0

omit [Fintype W] [DecidableEq W] in
theorem syndromeAmplitude_star_mul (C : AddSubgroup W) :
    star (syndromeAmplitude C) * syndromeAmplitude C = (Nat.card C : ℂ)⁻¹ := by
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Nat.card C))
  simp only [syndromeAmplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_natCast]
  congr 1
  rw [← mul_inv, ← pow_two, hsq]

omit [DecidableEq W] in
theorem syndromeTarget_normalized (C : AddSubgroup W) :
    ∑ u : W, star (syndromeTarget C u) * syndromeTarget C u = 1 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hterm (u : W) : star (syndromeTarget C u) * syndromeTarget C u =
      if u ∈ C then (Nat.card C : ℂ)⁻¹ else 0 := by
    by_cases hu : u ∈ C
    · simpa only [syndromeTarget, ite_eq_left hu] using syndromeAmplitude_star_mul C
    · simp [syndromeTarget, hu]
  simp only [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard.ne')

/-- The coherent half-round, with the raw target still present. For a joint
input on reference and data use `word := Prod.snd`. -/
noncomputable def coherentSyndromeOp (word : A → W) (C : AddSubgroup W) :
    Matrix (A × W) A ℂ :=
  forwardMatrix (controlledAdd word) *
    (KrausFamily.attach A (fun _ : Unit => syndromeTarget C)).op ()

theorem coherentSyndromeOp_isometry (word : A → W) (C : AddSubgroup W) :
    (coherentSyndromeOp word C)ᴴ * coherentSyndromeOp word C = 1 := by
  let U := forwardMatrix (controlledAdd word)
  have hU : Uᴴ * U = 1 := by
    change (Equiv.Perm.permMatrix ℂ (controlledAdd word).symm)ᴴ *
      Equiv.Perm.permMatrix ℂ (controlledAdd word).symm = 1
    simp only [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one]
  rw [coherentSyndromeOp, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc ((KrausFamily.attach A (fun _ : Unit => syndromeTarget C)).op ())ᴴ,
    hU, Matrix.mul_one,
    KrausFamily.conjTranspose_attach_op_mul (fun _ : Unit => syndromeTarget C) ()]
  change (∑ u : W, star (syndromeTarget C u) * syndromeTarget C u) • _ = _
  rw [syndromeTarget_normalized, one_smul]

theorem coherentSyndromeOp_apply (word : A → W) (C : AddSubgroup W)
    (a b : A) (r : W) :
    coherentSyndromeOp word C (a, r) b =
      if a = b then syndromeTarget C (r - word a) else 0 := by
  classical
  change (forwardMatrix (controlledAdd word)).mulVec
    (fun s => (KrausFamily.attach A (fun _ : Unit => syndromeTarget C)).op () s b)
    (a, r) = _
  rw [forwardMatrix_mulVec]
  rfl

/-- The fixed-record Kraus operator, with its physical amplitude. -/
noncomputable def syndromeBranch (word : A → W) (C : AddSubgroup W) (r : W) :
    Matrix A A ℂ :=
  (KrausFamily.traceRight A W).op r * coherentSyndromeOp word C

theorem syndromeBranch_apply (word : A → W) (C : AddSubgroup W) (r : W) (a b : A) :
    syndromeBranch word C r a b =
      if a = b then syndromeTarget C (r - word a) else 0 := by
  classical
  rw [syndromeBranch, KrausFamily.traceRight_op, Matrix.conjTranspose_basisInclusion_mul_apply,
    coherentSyndromeOp_apply]
  rfl

/-- Project onto data whose coset agrees with the raw record. -/
noncomputable def syndromeCosetProjector (word : A → W) (C : AddSubgroup W) (r : W) :
    Matrix A A ℂ :=
  Matrix.diagonal fun a => if r - word a ∈ C then 1 else 0

theorem syndromeBranch_eq_smul_projector (word : A → W) (C : AddSubgroup W) (r : W) :
    syndromeBranch word C r = syndromeAmplitude C • syndromeCosetProjector word C r := by
  ext a b
  rw [syndromeBranch_apply]
  by_cases hab : a = b
  · subst b
    by_cases h : r - word a ∈ C <;> simp [syndromeTarget, syndromeCosetProjector, h]
  · simp [hab, syndromeCosetProjector]

private theorem syndromeBranch_eq_diagonal (word : A → W) (C : AddSubgroup W) (r : W) :
    syndromeBranch word C r =
      Matrix.diagonal (fun a => syndromeTarget C (r - word a)) := by
  ext a b
  rw [syndromeBranch_apply, Matrix.diagonal_apply]

/-- A fixed record scales each surviving joint matrix entry by the reciprocal
of the code size. Entries across incompatible cosets vanish. -/
theorem syndromeBranch_conjugation_apply (word : A → W) (C : AddSubgroup W) (r : W)
    (ρ : Matrix A A ℂ) (a b : A) :
    (syndromeBranch word C r * ρ * (syndromeBranch word C r)ᴴ) a b =
      if r - word a ∈ C ∧ r - word b ∈ C then (Nat.card C : ℂ)⁻¹ * ρ a b else 0 := by
  rw [syndromeBranch_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  change syndromeTarget C (r - word a) * ρ a b *
    star (syndromeTarget C (r - word b)) = _
  by_cases ha : r - word a ∈ C <;> by_cases hb : r - word b ∈ C
  · simp only [syndromeTarget, ha, hb, and_self, ite_true]
    rw [mul_right_comm, mul_comm (syndromeAmplitude C), syndromeAmplitude_star_mul]
  all_goals simp [syndromeTarget, ha, hb]

/-- On a single data coset the raw record either keeps the whole joint
operator with its original unnormalized factor, or gives a zero branch. -/
theorem syndromeBranch_on_coset (word : A → W) (C : AddSubgroup W) (e r : W)
    (ρ : Matrix A A ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → word a - e ∈ C ∧ word b - e ∈ C) :
    syndromeBranch word C r * ρ * (syndromeBranch word C r)ᴴ =
      if r - e ∈ C then (Nat.card C : ℂ)⁻¹ • ρ else 0 := by
  have hmem (a : A) (ha : word a - e ∈ C) :
      r - word a ∈ C ↔ r - e ∈ C := by
    rw [show r - e = (r - word a) + (word a - e) by abel]
    exact (C.add_mem_cancel_right ha).symm
  ext a b
  rw [syndromeBranch_conjugation_apply]
  by_cases h : ρ a b = 0
  · by_cases hr : r - e ∈ C <;> simp [hr, h]
  · by_cases hr : r - e ∈ C <;> simp [hmem a (hρ a b h).1, hmem b (hρ a b h).2, hr]

/-- A permutation of the data and a shift by `b` on the target immediately
after SUM shift the raw record by `b` and leave the data permutation at the
output. Choosing translations at one coordinate gives the joint dit-flip
fault on the two outputs of that coordinate gate. -/
theorem syndromeBranch_after_output_shift (word : A → W) (C : AddSubgroup W)
    (e : Equiv.Perm A) (b r : W) :
    (KrausFamily.traceRight A W).op r *
      (forwardMatrix (e.prodCongr (Equiv.addRight b)) * coherentSyndromeOp word C) =
      forwardMatrix e * syndromeBranch word C (r - b) := by
  ext a x
  rw [KrausFamily.traceRight_op, Matrix.conjTranspose_basisInclusion_mul_apply]
  change ((forwardMatrix (e.prodCongr (Equiv.addRight b))).mulVec
    (fun z => coherentSyndromeOp word C z x)) (a, r) =
      (forwardMatrix e).mulVec (fun z => syndromeBranch word C (r - b) z x) a
  rw [forwardMatrix_mulVec, forwardMatrix_mulVec]
  change coherentSyndromeOp word C (e.symm a, (Equiv.addRight b).symm r) x =
    syndromeBranch word C (r - b) (e.symm a) x
  simp only [Equiv.addRight_symm_apply, ← sub_eq_add_neg, coherentSyndromeOp_apply,
    syndromeBranch_apply]

/-- The complete raw-readout family. Its indices include impossible records. -/
noncomputable def syndromeReadout (word : A → W) (C : AddSubgroup W) : KrausFamily A A :=
  ⟨W, syndromeBranch word C⟩

theorem syndromeReadout_isTP (word : A → W) (C : AddSubgroup W) :
    (syndromeReadout word C).IsTP := by
  let V := coherentSyndromeOp word C
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change ∑ r : W, ((KrausFamily.traceRight A W).op r * V)ᴴ *
    ((KrausFamily.traceRight A W).op r * V) = 1
  calc
    _ = Vᴴ * (KrausFamily.traceRight A W).effect * V := by
      rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [KrausFamily.isTP_iff_effect_eq_one.mp KrausFamily.isTP_traceRight,
        Matrix.mul_one, coherentSyndromeOp_isometry]

/-- Discarding the coherent target sums all raw readout branches on the
joint input matrix, including any reference. -/
theorem partialTrace_coherentSyndromeOp (word : A → W) (C : AddSubgroup W)
    (ρ : Matrix A A ℂ) :
    Matrix.partialTraceRight
        (coherentSyndromeOp word C * ρ * (coherentSyndromeOp word C)ᴴ) =
      (syndromeReadout word C).map ρ := by
  rw [← KrausFamily.map_traceRight, KrausFamily.map_apply, KrausFamily.map_apply]
  simp only [syndromeReadout, syndromeBranch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rfl

end Syndrome

end FTQCLean.AharonovBenOr

end

/-!
## The transversal weighted qudit SUM layer for syndrome extraction

Each cell contains exactly the two wires at one coordinate. The local
unitaries are the qudit Clifford SUM matrices. Reindexing the evaluated
QICLean layer to separate data and target words gives controlled addition.
-/

section

open scoped Matrix Kronecker
open Matrix QuantumCircuit BigOperators
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-- One cell per coordinate, containing its data and target sites. -/
abbrev syndromeGeometry (I : Type) [DecidableEq I] : Geometry (I × Bool) where
  Cell := I
  cell i := {(i, false), (i, true)}
  cost _ := 1

omit [Fintype I] in
private theorem syndromeGeometry_mem (i : I) (s : I × Bool) :
    s ∈ (syndromeGeometry I).cell i ↔ s.1 = i := by
  obtain ⟨j, b⟩ := s
  cases b <;> simp

private theorem syndromeGeometry_disjoint :
    ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (syndromeGeometry I).cell := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun s hi hj => hij ?_
  exact ((syndromeGeometry_mem i s).mp hi).symm.trans ((syndromeGeometry_mem j s).mp hj)

private def dataSite (i : I) : (syndromeGeometry I).cell i :=
  ⟨(i, false), (syndromeGeometry_mem i _).mpr rfl⟩

private def targetSite (i : I) : (syndromeGeometry I).cell i :=
  ⟨(i, true), (syndromeGeometry_mem i _).mpr rfl⟩

omit [Fintype I] in
private theorem dataSite_ne_targetSite (i : I) : dataSite i ≠ targetSite i := by
  intro h
  have hbit := congrArg (fun s : (syndromeGeometry I).cell i => s.val.2) h
  cases hbit

/-- A weighted controlled addition on the two addressed sites. A zero
weight is allowed: the corresponding cell acts as the identity. -/
private def weightedCellAdd (i : I) (a : ZMod p) :
    Equiv.Perm ((syndromeGeometry I).cell i → ZMod p) where
  toFun x := Function.update x (targetSite i) (x (targetSite i) + a * x (dataSite i))
  invFun x := Function.update x (targetSite i) (x (targetSite i) - a * x (dataSite i))
  left_inv x := by
    funext j
    by_cases hj : j = targetSite i
    · subst j
      simp [Function.update_of_ne (dataSite_ne_targetSite i)]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = targetSite i
    · subst j
      simp [Function.update_of_ne (dataSite_ne_targetSite i)]
    · simp [Function.update_of_ne hj]

/-- The diagonal map of the classical data word used by a weighted check. -/
def weightedSyndromeWord (h x : I → ZMod p) : I → ZMod p := fun i => h i * x i

omit [Fintype I] [DecidableEq I] in
@[simp] theorem weightedSyndromeWord_one (x : I → ZMod p) :
    weightedSyndromeWord p (fun _ => 1) x = x := funext fun _ => one_mul _

omit [Fintype I] [DecidableEq I] in
@[simp] theorem weightedSyndromeWord_zero (x : I → ZMod p) :
    weightedSyndromeWord p (fun _ => 0) x = 0 := funext fun _ => zero_mul _

variable (h : I → ZMod p)

private noncomputable def weightedSyndromeSumLayer :
    Layer (syndromeGeometry I) KrausGate (fun _ => ZMod p) (fun _ => ZMod p) :=
  Layer.ofCells Finset.univ syndromeGeometry_disjoint fun b =>
    KrausFamily.single (Qudit.permMatrix (weightedCellAdd p b.val (h b.val)))

private theorem weightedSyndromeSumLayer_unitary :
    (weightedSyndromeSumLayer (I := I) p h).Forall KrausGate.ev KrausFamily.IsUnitary := by
  apply Layer.forall_ofCells KrausGate.ev (KrausFamily.isUnitary_single (one_mem _))
  intro b
  exact KrausFamily.isUnitary_single
    (Qudit.permMatrix_mem_unitaryGroup (weightedCellAdd p b.val (h b.val)))

/-- The native parallel layer of one weighted controlled addition per coordinate. -/
noncomputable def weightedSyndromeSumCircuit :
    UnitaryCircuit (syndromeGeometry I) (fun _ => ZMod p) :=
  UnitaryCircuit.ofLayer (weightedSyndromeSumLayer p h) (weightedSyndromeSumLayer_unitary p h)

theorem weightedSyndromeSumCircuit_gateCount :
    (weightedSyndromeSumCircuit (I := I) p h).gateCount = Fintype.card I := by
  rw [weightedSyndromeSumCircuit, UnitaryCircuit.gateCount_ofLayer]
  change (∑ _i : (Finset.univ : Finset I), (1 : ℕ)) = Fintype.card I
  simp

/-- Identify the QICLean site basis with the data word and the target word. -/
def syndromeWordBasis : (I × Bool → ZMod p) ≃ (I → ZMod p) × (I → ZMod p) where
  toFun x := (fun i => x (i, false), fun i => x (i, true))
  invFun x s := if s.2 then x.2 s.1 else x.1 s.1
  left_inv x := by
    funext s
    obtain ⟨i, b⟩ := s
    cases b <;> rfl
  right_inv _ := rfl

omit [Fintype I] in
private theorem restrict_weightedSumEquiv_iff (i : I) (y x : I × Bool → ZMod p) :
    (fun s : (syndromeGeometry I).cell i => y s.val) =
      weightedCellAdd p i (h i)
        (fun s => x s.val) ↔
      y (i, false) = x (i, false) ∧ y (i, true) = x (i, true) + h i * x (i, false) := by
  let f := weightedCellAdd p i (h i)
    (fun s => x s.val)
  have hd : f (dataSite i) = x (i, false) := by
    change Function.update (fun s => x s.val) (targetSite i)
      (x (i, true) + h i * x (i, false)) (dataSite i) = _
    rw [Function.update_of_ne (dataSite_ne_targetSite i)]
    rfl
  have ht : f (targetSite i) = x (i, true) + h i * x (i, false) := by
    change Function.update (fun s => x s.val) (targetSite i)
      (x (i, true) + h i * x (i, false)) (targetSite i) = _
    rw [Function.update_self]
  change (fun s : (syndromeGeometry I).cell i => y s.val) = f ↔ _
  constructor
  · intro heq
    exact ⟨(congrFun heq (dataSite i)).trans hd, (congrFun heq (targetSite i)).trans ht⟩
  · rintro ⟨hdata, htarget⟩
    funext s
    obtain ⟨⟨j, b⟩, h⟩ := s
    have hj : j = i := (syndromeGeometry_mem i (j, b)).mp h
    subst j
    cases b
    · exact hdata.trans hd.symm
    · exact htarget.trans ht.symm

private theorem weightedSyndromeSumLayer_gate_entry (y x : I × Bool → ZMod p)
    (b : (weightedSyndromeSumLayer (I := I) p h).cells)
    (i : (weightedSyndromeSumLayer (I := I) p h).Index) :
    KrausGate.ev ((weightedSyndromeSumLayer p h).gate b) (i.1 b)
      (fun v => y v.val) (fun v => x v.val) =
      if y (b.val, false) = x (b.val, false) ∧
        y (b.val, true) = x (b.val, true) + h b.val * x (b.val, false) then 1 else 0 := by
  change Qudit.permMatrix (weightedCellAdd p b.val (h b.val)) _ _ = _
  rw [Qudit.permMatrix_apply]
  exact ite_congr (propext (restrict_weightedSumEquiv_iff p h b.val y x))
    (fun _ => rfl) (fun _ => rfl)

/-- Exact operator of all coordinate gates, with their physical controls and
targets regrouped into words. -/
theorem weightedSyndromeSumCircuit_op (y x : I × Bool → ZMod p) :
    (weightedSyndromeSumCircuit (I := I) p h).op y x =
      forwardMatrix (controlledAdd (weightedSyndromeWord p h))
        (syndromeWordBasis p y) (syndromeWordBasis p x) := by
  classical
  let L := weightedSyndromeSumLayer (I := I) p h
  let i : L.Index := (fun _ => (), fun _ => ())
  let same (j : I) := y (j, false) = x (j, false) ∧
    y (j, true) = x (j, true) + h j * x (j, false)
  let : IsEmpty L.Free := ⟨fun s => s.property (Finset.mem_biUnion.mpr
    ⟨s.val.1, Finset.mem_univ _, (syndromeGeometry_mem s.val.1 s.val).mpr rfl⟩)⟩
  rw [weightedSyndromeSumCircuit, UnitaryCircuit.op_ofLayer _ _ i, Layer.kraus_apply]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  calc
    _ = ∏ b : L.cells, (if same b.val then 1 else 0 : ℂ) := by
      exact Finset.prod_congr rfl fun b _ => weightedSyndromeSumLayer_gate_entry p h y x b i
    _ = if ∀ j, same j then 1 else 0 := by
      rw [Fintype.prod_boole]
      have hall : (∀ b : L.cells, same b.val) ↔ ∀ j, same j :=
        ⟨fun h j => h ⟨j, Finset.mem_univ j⟩, fun h b => h b.val⟩
      simp only [hall]
    _ = _ := by
      simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq]
      have hall : (∀ j, same j) ↔ syndromeWordBasis p y =
          controlledAdd (weightedSyndromeWord p h) (syndromeWordBasis p x) := by
        constructor
        · intro h
          exact Prod.ext (funext fun j => (h j).1) (funext fun j => (h j).2)
        · intro h j
          exact ⟨congrFun (congrArg Prod.fst h) j, congrFun (congrArg Prod.snd h) j⟩
      simp only [hall]

/-- Evaluate the weighted physical layer, tensored with the untouched reference, in
the joint reference/data/target basis. -/
noncomputable def weightedSyndromeSumWithReference (R : Type) [DecidableEq R] :
    Matrix ((R × (I → ZMod p)) × (I → ZMod p)) ((R × (I → ZMod p)) × (I → ZMod p)) ℂ :=
  let reindex (a : (R × (I → ZMod p)) × (I → ZMod p)) :=
    (a.1.1, (syndromeWordBasis p).symm (a.1.2, a.2))
  ((1 : Matrix R R ℂ) ⊗ₖ (weightedSyndromeSumCircuit (I := I) p h).op).submatrix reindex reindex

theorem weightedSyndromeSumWithReference_eq (R : Type) [DecidableEq R] :
    weightedSyndromeSumWithReference (I := I) p h R =
      forwardMatrix (controlledAdd
        (weightedSyndromeWord p h ∘ (Prod.snd : R × (I → ZMod p) → I → ZMod p))) := by
  classical
  ext ⟨⟨r, y⟩, v⟩ ⟨⟨s, x⟩, u⟩
  simp only [weightedSyndromeSumWithReference, Matrix.submatrix_apply, Matrix.kronecker_apply,
    weightedSyndromeSumCircuit_op, Equiv.apply_symm_apply, forwardMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.symm_apply_eq, Matrix.one_apply, controlledAdd_apply, Prod.mk.injEq, Function.comp_apply]
  by_cases hrs : r = s <;> simp [hrs]

/-- Compose the actual coordinate layer with the specified fresh target.
The identity is for the coherent operator, before any raw-record slicing. -/
theorem weightedCoherentSyndromeOp_eq_circuit (R : Type) [Fintype R] [DecidableEq R]
    (C : AddSubgroup (I → ZMod p)) :
    coherentSyndromeOp
      (weightedSyndromeWord p h ∘ (Prod.snd : R × (I → ZMod p) → I → ZMod p)) C =
      weightedSyndromeSumWithReference p h R *
        (KrausFamily.attach (R × (I → ZMod p)) (fun _ : Unit => syndromeTarget C)).op () := by
  rw [weightedSyndromeSumWithReference_eq, coherentSyndromeOp]

/-- Each reference-preserving raw leaf has the physical uniform-target
amplitude at the target pulled back by the weighted data word. -/
theorem weightedSyndromeCircuit_rawLeaf (R : Type) [Fintype R] [DecidableEq R]
    (C : AddSubgroup (I → ZMod p)) (r : I → ZMod p)
    (a b : R × (I → ZMod p)) :
    ((KrausFamily.traceRight (R × (I → ZMod p)) (I → ZMod p)).op r *
      (weightedSyndromeSumWithReference p h R *
        (KrausFamily.attach (R × (I → ZMod p)) (fun _ : Unit => syndromeTarget C)).op ())) a b =
      if a = b then syndromeTarget C (r - weightedSyndromeWord p h a.2) else 0 := by
  rw [← weightedCoherentSyndromeOp_eq_circuit]
  exact syndromeBranch_apply _ C r a b

/-- The subgroup of words whose field-coordinate sum vanishes. The ideal
Fourier-transformed diagonal cat is uniform on this subgroup; that state
preparation identity is separate from the controlled-add row below. -/
def zeroSumSyndromeTarget : AddSubgroup (I → ZMod p) :=
  (show (I → ZMod p) →+ ZMod p from
    { toFun := fun x => ∑ j : I, x j
      map_zero' := by simp
      map_add' := fun x y => by simp [Finset.sum_add_distrib] }).ker

omit [DecidableEq I] in
@[simp] theorem mem_zeroSumSyndromeTarget (x : I → ZMod p) :
    x ∈ zeroSumSyndromeTarget (I := I) p ↔ (∑ j : I, x j) = 0 := Iff.rfl

/-- The full raw word is retained. Its coordinate sum records the value of
the paper's linear check, while the other report coordinates are not
projected out or replaced by a single summed outcome. -/
theorem weightedSyndromeCircuit_zeroSumLeaf (R : Type) [Fintype R] [DecidableEq R]
    (r : I → ZMod p) (a b : R × (I → ZMod p)) :
    ((KrausFamily.traceRight (R × (I → ZMod p)) (I → ZMod p)).op r *
      (weightedSyndromeSumWithReference p h R *
        (KrausFamily.attach (R × (I → ZMod p))
          (fun _ : Unit => syndromeTarget (zeroSumSyndromeTarget (I := I) p))).op ())) a b =
      if a = b ∧ (∑ j : I, r j) = ∑ j : I, h j * a.2 j then
        syndromeAmplitude (zeroSumSyndromeTarget (I := I) p) else 0 := by
  rw [weightedSyndromeCircuit_rawLeaf]
  by_cases hab : a = b
  · simp [hab, syndromeTarget, weightedSyndromeWord, Finset.sum_sub_distrib, sub_eq_zero]
  · simp [hab]

/-- A target translation after the addressed weighted row pulls the actual
raw record back by that translation. The data permutation, including any
operation on the reference, remains outside the fixed-record map. -/
theorem weightedSyndromeCircuit_shiftedRawLeaf (R : Type) [Fintype R] [DecidableEq R]
    (C : AddSubgroup (I → ZMod p))
    (e : Equiv.Perm (R × (I → ZMod p))) (δ r : I → ZMod p) :
    (KrausFamily.traceRight (R × (I → ZMod p)) (I → ZMod p)).op r *
      (forwardMatrix (e.prodCongr (Equiv.addRight δ)) *
        (weightedSyndromeSumWithReference p h R *
          (KrausFamily.attach (R × (I → ZMod p))
            (fun _ : Unit => syndromeTarget C)).op ())) =
      forwardMatrix e *
        syndromeBranch
          (weightedSyndromeWord p h ∘ (Prod.snd : R × (I → ZMod p) → I → ZMod p)) C (r - δ) := by
  rw [← weightedCoherentSyndromeOp_eq_circuit]
  exact syndromeBranch_after_output_shift _ C e δ r

/-- The former unweighted circuit is the all-one specialization. -/
noncomputable def syndromeSumCircuit :
    UnitaryCircuit (syndromeGeometry I) (fun _ => ZMod p) :=
  weightedSyndromeSumCircuit (I := I) p (fun _ => 1)

theorem syndromeSumCircuit_gateCount :
    (syndromeSumCircuit (I := I) p).gateCount = Fintype.card I :=
  weightedSyndromeSumCircuit_gateCount p (fun _ => 1)

theorem syndromeSumCircuit_op (y x : I × Bool → ZMod p) :
    (syndromeSumCircuit (I := I) p).op y x =
      forwardMatrix (controlledAdd id) (syndromeWordBasis p y) (syndromeWordBasis p x) := by
  have hw : weightedSyndromeWord (I := I) p (fun _ => 1) = id := funext (weightedSyndromeWord_one p)
  rw [syndromeSumCircuit, weightedSyndromeSumCircuit_op, hw]

noncomputable def syndromeSumWithReference (R : Type) [DecidableEq R] :
    Matrix ((R × (I → ZMod p)) × (I → ZMod p)) ((R × (I → ZMod p)) × (I → ZMod p)) ℂ :=
  weightedSyndromeSumWithReference (I := I) p (fun _ => 1) R

theorem syndromeSumWithReference_eq (R : Type) [DecidableEq R] :
    syndromeSumWithReference (I := I) p R =
      forwardMatrix (controlledAdd (Prod.snd : R × (I → ZMod p) → I → ZMod p)) := by
  have hw : weightedSyndromeWord (I := I) p (fun _ => 1) = id := funext (weightedSyndromeWord_one p)
  rw [syndromeSumWithReference, weightedSyndromeSumWithReference_eq, hw]
  rfl

theorem coherentSyndromeOp_eq_circuit (R : Type) [Fintype R] [DecidableEq R]
    (C : AddSubgroup (I → ZMod p)) :
    coherentSyndromeOp (Prod.snd : R × (I → ZMod p) → I → ZMod p) C =
      syndromeSumWithReference p R *
        (KrausFamily.attach (R × (I → ZMod p)) (fun _ : Unit => syndromeTarget C)).op () := by
  rw [syndromeSumWithReference_eq, coherentSyndromeOp]

end FTQCLean.AharonovBenOr

end
