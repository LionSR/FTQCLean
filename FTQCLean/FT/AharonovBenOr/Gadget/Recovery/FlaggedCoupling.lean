/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.DegreeReduction

/-!
# The conditional SUM with a physical flag

A SUM controlled by a flag on each coordinate, the branch of the phase check, and faults on one
coordinate of the target.
-/

/-!
## Coordinate-local conditional SUM with a physical flag register

Each coordinate cell owns its data control, rejection flag, and candidate
target. In the computational basis the target gets
`gain * (1 - reject) * data`. The official polynomial-code phase check uses
unit gain in the dual basis. The native gate leaves both controls in place.
-/

section

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FlaggedCoupling

inductive Port
  | data | reject | target
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.data, .reject, .target}, fun s => by cases s <;> simp⟩

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

abbrev Site (I : Type) := I × Port

abbrev System (I : Type) (p : ℕ) : Site I → Type := fun _ => ZMod p

abbrev Word (I : Type) (p : ℕ) := I → ZMod p

abbrev Grid (I : Type) (p : ℕ) := Site I → ZMod p

/-- Flag `0` enables the interaction and flag `1` disables it.
Outside those labels the affine multiplier gives the full qudit unitary. -/
def increment (g reject data : ZMod p) : ZMod p := g * (1 - reject) * data

def localPerm (g : ZMod p) : Equiv.Perm (Port → ZMod p) where
  toFun x := Function.update x .target (x .target + increment p g (x .reject) (x .data))
  invFun x := Function.update x .target (x .target - increment p g (x .reject) (x .data))
  left_inv x := by
    funext s
    cases s <;> simp
  right_inv x := by
    funext s
    cases s <;> simp

theorem localPerm_apply (g : ZMod p) (x : Port → ZMod p) :
    localPerm p g x .data = x .data ∧ localPerm p g x .reject = x .reject ∧
      localPerm p g x .target = x .target + increment p g (x .reject) (x .data) := by
  simp [localPerm]

/-- The cell contains distinct data, flag, and target ports at coordinate `i`. -/
abbrev geometry (I : Type) [DecidableEq I] : Geometry (Site I) where
  Cell := I
  cell i := Finset.univ.image (fun s : Port => (i, s))
  cost _ := 1

omit [Fintype I] in
theorem mem_cell (i : I) (s : Site I) : s ∈ (geometry I).cell i ↔ s.1 = i := by
  rcases s with ⟨j, b⟩
  constructor
  · rintro h
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp h
    exact (congrArg Prod.fst he).symm
  · rintro rfl
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩

private theorem cells_disjoint :
    ((Finset.univ : Finset I) : Set I).PairwiseDisjoint (geometry I).cell := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun s hi hj => hij ?_
  exact ((mem_cell i s).mp hi).symm.trans ((mem_cell j s).mp hj)

omit [Fintype I] in
def portAt (i : I) (s : Port) : (geometry I).cell i :=
  ⟨(i, s), (mem_cell i (i, s)).mpr rfl⟩

omit [Fintype I] in
def cellBasis (i : I) : Config (fun _ : (geometry I).cell i => ZMod p) ≃ (Port → ZMod p) where
  toFun x s := x (portAt i s)
  invFun x s := x s.val.2
  left_inv x := by
    funext ⟨⟨j, s⟩, h⟩
    have hj : j = i := (mem_cell i (j, s)).mp h
    subst j
    rfl
  right_inv _ := rfl

omit [Fintype I] in
def cellPerm (i : I) (g : ZMod p) : Equiv.Perm (Config (fun _ : (geometry I).cell i => ZMod p)) :=
  (cellBasis p i).trans ((localPerm p g).trans (cellBasis p i).symm)

abbrev CellMatrix (i : I) :=
  Matrix (Config (fun _ : (geometry I).cell i => ZMod p))
    (Config (fun _ : (geometry I).cell i => ZMod p)) ℂ

omit [Fintype I] in
noncomputable def cellMatrix (i : I) (g : ZMod p) : CellMatrix p i :=
  Qudit.permMatrix (cellPerm p i g)

/-- One actual layer of independent three-port gates. The parameter is
also used to express an arbitrary operator replacement at a cell. -/
noncomputable def layer (M : (i : I) → CellMatrix p i) :
    Layer (geometry I) KrausGate (System I p) (System I p) :=
  Layer.ofCells Finset.univ cells_disjoint fun b => KrausFamily.single (M b.val)

private theorem layer_unitary (g : Word I p) :
    (layer p (fun i => cellMatrix p i (g i))).Forall KrausGate.ev KrausFamily.IsUnitary := by
  apply Layer.forall_ofCells KrausGate.ev (KrausFamily.isUnitary_single (one_mem _))
  intro b
  exact KrausFamily.isUnitary_single (Qudit.permMatrix_mem_unitaryGroup _)

/-- The native controlled layer, with no shared flag or scratch site. -/
noncomputable def circuit (g : Word I p) : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.ofLayer (layer p (fun i => cellMatrix p i (g i))) (layer_unitary p g)

theorem gateCount (g : Word I p) : (circuit p g).gateCount = Fintype.card I := by
  rw [circuit, UnitaryCircuit.gateCount_ofLayer]
  change (∑ _ : (Finset.univ : Finset I), (1 : ℕ)) = Fintype.card I
  simp

/-- Packed physical basis with a separate word for each port. -/
def pack (f x y : Word I p) : Grid I p := fun s =>
  match s.2 with
  | .data => x s.1
  | .reject => f s.1
  | .target => y s.1

def offset (gain flags data : Word I p) : Word I p :=
  fun i => increment p (gain i) (flags i) (data i)

/-- Basis word update of the full transversal operation. -/
def shift (g : Word I p) (x : Grid I p) : Grid I p :=
  pack p (fun i => x (i, .reject)) (fun i => x (i, .data))
    (fun i => x (i, .target) + increment p (g i) (x (i, .reject)) (x (i, .data)))

omit [Fintype I] in
private theorem cellPerm_restrict (g : Word I p) (x : Grid I p) (i : I) :
    cellPerm p i (g i) (fun s => x s.val) = fun s => shift p g x s.val := by
  funext ⟨⟨j, s⟩, h⟩
  have hj : j = i := (mem_cell i (j, s)).mp h
  subst j
  cases s <;> simp [cellPerm, cellBasis, localPerm, portAt, shift, pack]

/-- The raw branch of the layer when its cell matrices need not be
unitary. This lets a single replacement be an arbitrary Kraus operator. -/
noncomputable def evalLayer (M : (i : I) → CellMatrix p i) :
    Matrix (Grid I p) (Grid I p) ℂ :=
  (layer p M).kraus KrausGate.ev (fun _ => (), fun _ => ())

/-- Local permutation matrices evaluate to the permutation of the full
basis when their cell restrictions agree with that basis update. -/
theorem evalLayer_perm_entry (e : (i : I) →
    Equiv.Perm (Config (fun _ : (geometry I).cell i => ZMod p)))
    (update : Grid I p → Grid I p)
    (hupdate : ∀ x i, e i (fun s => x s.val) = fun s => update x s.val)
    (y x : Grid I p) :
    evalLayer p (fun i => Qudit.permMatrix (e i)) y x = if y = update x then 1 else 0 := by
  classical
  let L := layer p (fun i => Qudit.permMatrix (e i))
  let ind : L.Index := (fun _ => (), fun _ => ())
  let : IsEmpty L.Free := ⟨fun s => s.property (Finset.mem_biUnion.mpr
    ⟨s.val.1, Finset.mem_univ _, (mem_cell s.val.1 s.val).mpr rfl⟩)⟩
  change L.kraus KrausGate.ev ind y x = _
  rw [Layer.kraus_apply]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hcell (b : L.cells) :
      KrausGate.ev (L.gate b) (ind.1 b) (fun s => y s.val) (fun s => x s.val) =
        if ∀ s ∈ (geometry I).cell b.val, y s = update x s then 1 else 0 := by
    change Qudit.permMatrix (e b.val) (fun s => y s.val) (fun s => x s.val) = _
    rw [Qudit.permMatrix_apply, hupdate]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    exact propext ⟨fun h s hs => congrFun h ⟨s, hs⟩, fun h => funext fun s => h s.val s.property⟩
  simp only [hcell]
  rw [Fintype.prod_boole]
  have h : (∀ b : L.cells, ∀ s ∈ (geometry I).cell b.val, y s = update x s) ↔
      y = update x := by
    constructor
    · intro h
      funext s
      exact h ⟨s.1, Finset.mem_univ _⟩ s ((mem_cell s.1 s).mpr rfl)
    · intro h b s _
      exact congrFun h s
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

theorem coherent_entry (g : Word I p) (y x : Grid I p) :
    (circuit p g).op y x = if y = shift p g x then 1 else 0 := by
  rw [circuit, UnitaryCircuit.op_ofLayer _ _ (fun _ => (), fun _ => ())]
  exact evalLayer_perm_entry p (fun i => cellPerm p i (g i)) (shift p g)
    (fun x i => cellPerm_restrict p g x i) y x

/-- The real cell layer evaluates to the product of the placed cell
operators in any complete ordering of its disjoint coordinates. -/
theorem evalLayer_prod (M : (i : I) → CellMatrix p i)
    (ls : List I) (hn : ls.Nodup) (ha : ∀ j, j ∈ ls) :
    evalLayer p M =
      (ls.map (fun j => ManyBody.place (X := System I p) ((geometry I).cell j) (M j))).prod := by
  let L := layer p M
  let idx : L.Index := (fun _ => (), fun _ => ())
  let e : I ↪ L.cells :=
    ⟨fun j => ⟨j, Finset.mem_univ j⟩, fun _ _ h => congrArg Subtype.val h⟩
  have he (c : L.cells) : c = e c.val := Subtype.ext rfl
  have hm (c : L.cells) : c ∈ ls.map e := by
    exact List.mem_map.mpr ⟨c.val, ha c.val, (he c).symm⟩
  have onsite : L.onsiteOp idx = fun _ => 1 := by
    funext s
    have hs : s ∈ L.cells.biUnion (geometry I).cell :=
      Finset.mem_biUnion.mpr ⟨s.1, Finset.mem_univ _, (mem_cell s.1 s).mpr rfl⟩
    simp only [Layer.onsiteOp, dite_eq_right (not_not_intro hs)]
  change L.kraus KrausGate.ev idx = _
  rw [Layer.kraus_eq_prod_place_mul_piKronecker _ _ _ (hn.map e.injective) hm idx,
    onsite, Matrix.piKronecker_one, Matrix.mul_one, List.map_map]
  rfl

theorem evalLayer_ideal (g : Word I p) :
    evalLayer p (fun i => cellMatrix p i (g i)) = (circuit p g).op := by
  exact (UnitaryCircuit.op_ofLayer _ _ (fun _ => (), fun _ => ())).symm

def replaceAt (M : (i : I) → CellMatrix p i) (i : I)
    (A : CellMatrix p i) (j : I) : CellMatrix p j :=
  if h : i = j then h ▸ A else M j

/-- Replacing one cell of a disjoint unitary layer by an arbitrary local
Kraus operator produces an exact residual supported on that cell. -/
theorem evalLayer_replace_one_cell (M : (i : I) → CellMatrix p i)
    (i : I) (hM : M i ∈ Matrix.unitaryGroup
      (Config (fun _ : (geometry I).cell i => ZMod p)) ℂ) (A : CellMatrix p i) :
    ∃ E ∈ ManyBody.supportedOperators (System I p) ((geometry I).cell i),
      evalLayer p (replaceAt p M i A) = E * evalLayer p M := by
  let D := (geometry I).cell i
  let E := ManyBody.place (X := System I p) D (A * (M i)ᴴ)
  refine ⟨E, place_mem_supportedOperators _, ?_⟩
  let tail := ((Finset.univ : Finset I).erase i).toList
  let ls := i :: tail
  have hnot : i ∉ tail := by simp [tail]
  have hn : ls.Nodup := List.nodup_cons.mpr ⟨hnot, Finset.nodup_toList _⟩
  have hall (j : I) : j ∈ ls := by
    by_cases h : j = i <;> simp [ls, tail, h]
  have htail : (tail.map fun j => ManyBody.place (X := System I p) ((geometry I).cell j)
      (replaceAt p M i A j)) =
      tail.map (fun j => ManyBody.place (X := System I p) ((geometry I).cell j) (M j)) := by
    refine List.map_congr_left fun j hj => ?_
    have hij : i ≠ j := fun e => hnot (e ▸ hj)
    simp [replaceAt, hij]
  rw [evalLayer_prod p _ ls hn hall, evalLayer_prod p _ ls hn hall]
  change (List.map (fun j => ManyBody.place (X := System I p) ((geometry I).cell j)
      (replaceAt p M i A j)) (i :: tail)).prod =
      E * (List.map (fun j => ManyBody.place (X := System I p) ((geometry I).cell j)
        (M j)) (i :: tail)).prod
  simp only [List.map_cons, List.prod_cons]
  rw [htail, show replaceAt p M i A i = A from by simp [replaceAt]]
  have hu : (M i)ᴴ * M i = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  change _ = ManyBody.place (X := System I p) D (A * (M i)ᴴ) *
    (ManyBody.place (X := System I p) D (M i) * _)
  rw [← Matrix.mul_assoc, ← place_mul, Matrix.mul_assoc A, hu, Matrix.mul_one]

/-- The conditional SUM instance of the local replacement law. -/
theorem replace_one_cell (g : Word I p) (i : I) (A : CellMatrix p i) :
    ∃ E ∈ ManyBody.supportedOperators (System I p) ((geometry I).cell i),
      evalLayer p (replaceAt p (fun j => cellMatrix p j (g j)) i A) = E * (circuit p g).op := by
  rw [← evalLayer_ideal]
  exact evalLayer_replace_one_cell p (fun j => cellMatrix p j (g j)) i
    (Qudit.permMatrix_mem_unitaryGroup _) A

end FTQCLean.AharonovBenOr.FlaggedCoupling

end

/-!
## The conditional phase-check branch

The flag bank remains a quantum register. Both data and candidate undergo
the weighted Fourier rotation, followed by the conditional coupling, and
the inverse rotation acts on the data alone. A raw target slice identifies
the unnormalized branch without discarding the flags or reference.
-/

section

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FlaggedCoupling

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

/-- Reference, flag word, and controlled data word. -/
abbrev Joint (R I : Type) (p : ℕ) := (R × Word I p) × Word I p

def jointOffset (g : Word I p) (a : Joint R I p) : Word I p := offset p g a.1.2 a.2

private def layout (a : Joint R I p × Word I p) : R × Grid I p :=
  (a.1.1.1, pack p a.1.1.2 a.1.2 a.2)

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
private theorem pack_eq (f x y f' x' y' : Word I p) :
    pack p f x y = pack p f' x' y' ↔ f = f' ∧ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (i, .reject),
      funext fun i => congrFun h (i, .data), funext fun i => congrFun h (i, .target)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Regroup the actual native layer into the joint and target basis. -/
noncomputable def withReference (R : Type) [DecidableEq R] (g : Word I p) :
    Matrix (Joint R I p × Word I p) (Joint R I p × Word I p) ℂ :=
  ((1 : Matrix R R ℂ) ⊗ₖ (circuit p g).op).submatrix (layout p) (layout p)

/-- Conditional field addition of the actual native layer, with neither
the auxiliary flag word nor the live reference projected or traced. -/
theorem withReference_eq (g : Word I p) :
    withReference p R g = forwardMatrix (controlledAdd (jointOffset (R := R) p g)) := by
  ext ⟨⟨⟨r, f⟩, y⟩, v⟩ ⟨⟨⟨s, h⟩, x⟩, u⟩
  rw [withReference, Matrix.submatrix_apply, Matrix.kronecker_apply, coherent_entry]
  change (1 : Matrix R R ℂ) r s *
    (if pack p f y v = pack p h x (u + offset p g h x) then 1 else 0) = _
  simp only [Matrix.one_apply, pack_eq, forwardMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Equiv.symm_apply_eq, controlledAdd_apply, Prod.mk.injEq, jointOffset]
  by_cases hr : r = s <;> simp [hr, and_assoc]

section Branch

variable [Fintype R]

/-- The target is supplied in the dual basis as an unnormalized ket.
The summed unitary step keeps the target coherent. -/
noncomputable def nativeCoherent (R : Type) [Fintype R] [DecidableEq R] (g : Word I p)
    (φ : Word I p → ℂ) : Matrix (Joint R I p × Word I p) (Joint R I p) ℂ :=
  withReference p R g * (KrausFamily.attach (Joint R I p) (fun _ : Unit => φ)).op ()

noncomputable def dualBranch (R : Type) [Fintype R] [DecidableEq R] (g : Word I p)
    (φ : Word I p → ℂ) (r : Word I p) : Matrix (Joint R I p) (Joint R I p) ℂ :=
  (KrausFamily.traceRight (Joint R I p) (Word I p)).op r * nativeCoherent p R g φ

theorem dualBranch_eq (g : Word I p) (φ : Word I p → ℂ) (r : Word I p) :
    dualBranch p R g φ r = Matrix.diagonal (fun a => φ (r - jointOffset p g a)) := by
  ext a b
  rw [dualBranch, nativeCoherent, withReference_eq, KrausFamily.traceRight_op,
    Matrix.conjTranspose_basisInclusion_mul_apply, Matrix.diagonal_apply]
  change ((forwardMatrix (controlledAdd (jointOffset p g))) *ᵥ
    (fun x => (KrausFamily.attach (Joint R I p) (fun _ : Unit => φ)).op () x b)) (a, r) = _
  rw [forwardMatrix_mulVec]
  rfl

/-- Rotate both input words to their dual bases, conditionally couple them,
then rotate only the data back. The branch fixes the inspection word of the
rotated candidate; the flag bank and reference stay live. -/
noncomputable def phaseBranch (R : Type) [Fintype R] [DecidableEq R]
    (c : I → (ZMod p)ˣ) (g : Word I p) (ψ : Word I p → ℂ) (r : Word I p) :
    Matrix (Joint R I p) (Joint R I p) ℂ :=
  let U := referenceWeightedFourier (R := R × Word I p) c
  (KrausFamily.traceRight (Joint R I p) (Word I p)).op r *
    ((referenceWeightedInverseFourier (R := R × Word I p) c ⊗ₖ
        (1 : Matrix (Word I p) (Word I p) ℂ)) *
      nativeCoherent p R g ((weightedFourierCircuit p c).op *ᵥ ψ) * U)

theorem phaseBranch_eq (c : I → (ZMod p)ˣ) (g : Word I p) (ψ : Word I p → ℂ)
    (r : Word I p) :
    phaseBranch p R c g ψ r =
      let U := referenceWeightedFourier (R := R × Word I p) c
      let φ := (weightedFourierCircuit p c).op *ᵥ ψ
      Uᴴ * Matrix.diagonal (fun a => φ (r - jointOffset p g a)) * U := by
  unfold phaseBranch
  dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, recordSlice_mul_kronecker_one,
    Matrix.mul_assoc _ _ (nativeCoherent p R g _),
    ← dualBranch, dualBranch_eq, referenceWeightedFourier_adjoint]

/-- In the dual basis the joint matrix keeps both input coherences and
physical raw amplitudes, even between different flag words. -/
theorem dualBranch_map_apply (g : Word I p) (φ : Word I p → ℂ) (r : Word I p)
    (ρ : Matrix (Joint R I p) (Joint R I p) ℂ) (a b : Joint R I p) :
    (KrausFamily.single (dualBranch p R g φ r)).map ρ a b =
      φ (r - jointOffset p g a) * ρ a b * star (φ (r - jointOffset p g b)) := by
  rw [KrausFamily.map_single, dualBranch_eq, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]

/-- The unit-gain instance consumed by the published phase check with a
supplied degree-`d` zero-label candidate. The interpolation weights live
in the Fourier layers and the supplied target rotates to the degree-`2d` code state. -/
theorem published_phaseBranch (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (r : Word I p) :
    phaseBranch p R (polynomialFourierWeights p α hα hα₀) 1
        (polynomialLabelKet α hα₀ d 0) r =
      let c := polynomialFourierWeights p α hα hα₀
      let U := referenceWeightedFourier (R := R × Word I p) c
      Uᴴ * syndromeBranch (jointOffset p 1) (reedSolomon α (2 * d + 1)).toAddSubgroup r * U := by
  rw [phaseBranch_eq]
  dsimp only
  rw [polynomialFourier_zeroLabel_eq_twiceDegree_target α hα hα₀ hm]
  congr 2
  ext a b
  rw [Matrix.diagonal_apply, syndromeBranch_apply]

/-- Exact unnormalized channel branch in the original data basis, with a
supplied target state and the actual weighted Fourier coefficients. -/
theorem phaseBranch_map (c : I → (ZMod p)ˣ) (g : Word I p) (ψ : Word I p → ℂ) (r : Word I p)
    (ρ : Matrix (Joint R I p) (Joint R I p) ℂ) :
    (KrausFamily.single (phaseBranch p R c g ψ r)).map ρ =
      let U := referenceWeightedFourier (R := R × Word I p) c
      let φ := (weightedFourierCircuit p c).op *ᵥ ψ
      let K := Uᴴ * Matrix.diagonal (fun a => φ (r - jointOffset p g a)) * U
      K * ρ * Kᴴ := by
  rw [KrausFamily.map_single, phaseBranch_eq]

end Branch

end FTQCLean.AharonovBenOr.FlaggedCoupling

end

/-!
## One-coordinate target faults in the conditional phase check

An incoming original-basis dit shift becomes a dual-basis clock. A target
clock feeds back only onto the data and flag at its coordinate. A target
dit shift only changes the raw target word. These identities are at the
conditional coupling boundary with a supplied flag word or flag state.
-/

section

open Matrix
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.FlaggedCoupling

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

/-- The positive weighted Fourier turns an original-basis dit shift
into a clock whose exponent is multiplied by the Fourier weight. -/
theorem weightedFourier_ditShift (c : I → (ZMod p)ˣ) (e : Word I p) :
    (weightedFourierCircuit p c).op * forwardMatrix (Equiv.addRight e) =
      syndromePhaseError p (fun i => (c i : ZMod p) * e i) *
        (weightedFourierCircuit p c).op := by
  ext y x
  have he (u : Word I p) :
      forwardMatrix (Equiv.addRight e) u x = if u = x + e then 1 else 0 := by
    simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      ← sub_eq_add_neg, sub_eq_iff_eq_add]
  rw [Matrix.mul_apply, syndromePhaseError, Matrix.diagonal_mul]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [weightedFourierCircuit_op, weightedFourierCircuit_op, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let w : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹
  let u : ZMod p := (c i : ZMod p) * e i * y i
  let v : ZMod p := y i * ((c i : ZMod p) * x i)
  change w * QuditPauli.phaseChar p (y i * ((c i : ZMod p) * (x i + e i))) =
    QuditPauli.phaseChar p u * (w * QuditPauli.phaseChar p v)
  rw [mul_left_comm (QuditPauli.phaseChar p u) w, ← AddChar.map_add_eq_mul]
  congr 2
  dsimp only [u, v]
  ring

/-- After the data/candidate Fourier rotation, a target Weyl fault
acts by local shift followed by local clock. -/
noncomputable def targetWeyl (i : I) (z b : ZMod p)
    (φ : Word I p → ℂ) (y : Word I p) : ℂ :=
  QuditPauli.phaseChar p (z * y i) * φ (y - Pi.single i b)

/-- An original-basis target shift on one coordinate produces precisely
the local rotated-basis clock consumed by the conditional branch theorem. -/
theorem weightedFourier_coordinateShift (c : I → (ZMod p)ˣ) (i : I) (e : ZMod p)
    (ψ : Word I p → ℂ) :
    (weightedFourierCircuit p c).op *ᵥ
      (forwardMatrix (Equiv.addRight (Pi.single i e : Word I p)) *ᵥ ψ) =
      targetWeyl p i ((c i : ZMod p) * e) 0 ((weightedFourierCircuit p c).op *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec, weightedFourier_ditShift, ← Matrix.mulVec_mulVec]
  funext y
  rw [syndromePhaseError, Matrix.mulVec_diagonal]
  have h : (∏ j, QuditPauli.phaseChar p (((c j : ZMod p) * (Pi.single i e : Word I p) j) * y j)) =
      QuditPauli.phaseChar p (((c i : ZMod p) * e) * y i) := by
    rw [Fintype.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  rw [h]
  simp [targetWeyl]

/-- Local phase back-action on the live flag and data at the addressed
coordinate. A rejecting flag at that site cancels the back-action. -/
noncomputable def backPhase (R : Type) [DecidableEq R] (g : Word I p) (i : I) (z : ZMod p) :
    Matrix (Joint R I p) (Joint R I p) ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (-(z * jointOffset p g a i))

omit [DecidableEq I] [Fintype R] in
theorem backPhase_rejected (g : Word I p) (i : I) (z : ZMod p) (a : Joint R I p)
    (h : a.1.2 i = 1) : backPhase p R g i z a a = 1 := by
  rw [backPhase, Matrix.diagonal_apply_eq]
  simp [jointOffset, offset, increment, h]

/-- A local target Weyl changes a single raw dit and induces a phase
depending only on the two controls in the same cell. The factor on the
record is a global branch phase, including for coherent flags. -/
theorem dualBranch_targetWeyl (g : Word I p) (i : I) (z b : ZMod p)
    (φ : Word I p → ℂ) (r : Word I p) :
    dualBranch p R g (targetWeyl p i z b φ) r =
      QuditPauli.phaseChar p (z * r i) •
        (backPhase p R g i z * dualBranch p R g φ (r - Pi.single i b)) := by
  rw [dualBranch_eq, dualBranch_eq, backPhase]
  ext a a'
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases h : a = a'
  · simp only [h, eq_self, ite_true, targetWeyl]
    have hr : r - jointOffset p g a' - Pi.single i b =
        r - Pi.single i b - jointOffset p g a' := by abel
    rw [hr, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    change z * (r i - jointOffset p g a' i) = z * r i + -(z * jointOffset p g a' i)
    ring
  · simp [h]

end FTQCLean.AharonovBenOr.FlaggedCoupling

end
