/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RepeatedExtraction
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual
import FTQCLean.Circuit.AddressedFaultHistory
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Clifford.QuditClifford

/-!
# Physical transversal SUM at a two-block correction boundary

The two data blocks occupy the two wires in each coordinate column.
The retained reference can contain both recovery workspaces. On a
fixed physical history, arbitrary joint replacement Kraus operators
are pulled to the output of the chronological gate list. This adds
only the originally marked columns to the incoming Pauli support.
-/

open Matrix Finset
open scoped Matrix BigOperators Kronecker
namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport FeedbackGate RepeatedExtraction

variable {I : Type} [DecidableEq I] {p : ℕ} [Fact p.Prime]

abbrev Wire (I : Type) := RepeatedExtraction.Site I Unit
abbrev WordPair (I : Type) (p : ℕ) := RepeatedExtraction.Basis I Unit p

local notation "W" => WordPair I p

/-- Two physical wires per data coordinate. The single target-block
label does not turn it into an ancilla or a discarded register. -/
def visits (order : List I) : List (Unit × I) :=
  order.map fun i => ((), i)

def coordinateGate (i : I) : FeedbackGate (Wire I) p := extractionGate ((), i)

variable [Fintype I]

def addressedSUM (order : List I) : List (Gate (fun _ : Wire I => ZMod p)) :=
  addressedExtraction (visits order)

theorem addressedSUM_cons (i : I) (order : List I) :
    addressedSUM (p := p) (i :: order) = addressed (coordinateGate i) :: addressedSUM order := rfl

/-- The basis inverse uses target minus control; this is the pullback,
not the forward action of the circuit on a ket label. -/
theorem sum_on_reference {R : Type} [Fintype R] [DecidableEq R]
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (ψ : R × (RepeatedExtraction.Word I p × (Unit → RepeatedExtraction.Word I p)) → ℂ)
    (r : R) (u v : RepeatedExtraction.Word I p) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (addressedSUM order)).mulVec
      (fun z => ψ (z.1, wordBasis z.2))) (r, wordBasis.symm (u, fun _ => v)) =
      ψ (r, (u, fun _ => v - u)) := by
  have hvs : (visits order).Nodup := List.Nodup.map
    (fun x y h => congrArg Prod.snd h) hn
  have hv : ∀ v, v ∈ visits order := by
    rintro ⟨⟨⟩, i⟩
    exact List.mem_map.mpr ⟨i, hall i, rfl⟩
  exact extraction_raw_branch (visits order) hvs hv ψ r u (fun _ => v)

section Encoded

omit [DecidableEq I] [Fintype I] in
/-- At every configuration the pair of polynomial fibers transforms
with the same orientation as the qudit SUM. -/
theorem polynomialLabels_sum_pullback (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (a b : ZMod p)
    (u v : RepeatedExtraction.Word I p) :
    polynomialLabelKet α hα₀ d a u * polynomialLabelKet α hα₀ d b (v - u) =
      polynomialLabelKet α hα₀ d a u * polynomialLabelKet α hα₀ d (b + a) v := by
  classical
  let C := (zeroLabelCode α hα₀ d).toAddSubgroup
  by_cases hu : u - (fun _ => a) ∈ C
  · have hwords : (v - u) - (fun _ => b) =
        (v - (fun _ => b + a)) - (u - (fun _ => a)) := by
      funext i
      change v i - u i - b = v i - (b + a) - (u i - a)
      abel
    have hmem : (v - u) - (fun _ => b) ∈ C ↔ v - (fun _ => b + a) ∈ C := by
      rw [hwords]
      constructor
      · intro h
        have h' := C.add_mem h hu
        rwa [sub_add_cancel] at h'
      · exact fun h => C.sub_mem h hu
    simp only [polynomialLabelKet, syndromeTarget]
    change _ * (if (v - u) - (fun _ => b) ∈ C then _ else 0) =
      _ * (if v - (fun _ => b + a) ∈ C then _ else 0)
    rw [propext hmem]
  · have hzero : polynomialLabelKet α hα₀ d a u = 0 := by
      unfold polynomialLabelKet syndromeTarget
      exact ite_eq_right hu
    rw [hzero, zero_mul, zero_mul]

/-- Joint encoding of two logical qudits. The input coefficient
array is arbitrary and can be entangled with the reference. -/
noncomputable def polynomialPairKet {R : Type} (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × (ZMod p × ZMod p) → ℂ) :
    R × (RepeatedExtraction.Word I p × (Unit → RepeatedExtraction.Word I p)) → ℂ :=
  fun y => ∑ ab : ZMod p × ZMod p, ψ (y.1, ab) *
    (polynomialLabelKet α hα₀ d ab.1 y.2.1 *
      polynomialLabelKet α hα₀ d ab.2 (y.2.2 ()))

omit [DecidableEq I] [Fintype I] in
/-- The basis pullback agrees with encoding the logical SUM at once,
not merely testing its action separately on the two logical inputs. -/
theorem polynomialPairKet_sum_pullback {R : Type} (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × (ZMod p × ZMod p) → ℂ)
    (r : R) (u v : RepeatedExtraction.Word I p) :
    polynomialPairKet α hα₀ d ψ (r, (u, fun _ => v - u)) =
      polynomialPairKet α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1)))
        (r, (u, fun _ => v)) := by
  simp only [polynomialPairKet]
  let e : (ZMod p × ZMod p) ≃ ZMod p × ZMod p :=
    ReversibleArithmetic.controlledAdd id
  symm
  calc
    _ = ∑ ab : ZMod p × ZMod p,
      ψ (r, ab) * (polynomialLabelKet α hα₀ d ab.1 u *
        polynomialLabelKet α hα₀ d (ab.2 + ab.1) v) := by
      have h := Equiv.sum_comp e (fun ab : ZMod p × ZMod p =>
        ψ (r, (ab.1, ab.2 - ab.1)) *
          (polynomialLabelKet α hα₀ d ab.1 u * polynomialLabelKet α hα₀ d ab.2 v))
      simpa [e, ReversibleArithmetic.controlledAdd] using h.symm
    _ = _ := sum_congr rfl fun ab _ => by
      rw [polynomialLabels_sum_pullback α hα₀ d ab.1 ab.2 u v]

/-- The complete addressed circuit realizes the logical SUM on the
existing polynomial code, coherently for every reference amplitude. -/
theorem sum_polynomialPairKet {R : Type} [Fintype R] [DecidableEq R]
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : RepeatedExtraction.Word I p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) (r : R) (u v : RepeatedExtraction.Word I p) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (addressedSUM order)).mulVec
      (fun z => polynomialPairKet α hα₀ d ψ (z.1, wordBasis z.2)))
        (r, wordBasis.symm (u, fun _ => v)) =
      polynomialPairKet α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1)))
        (r, (u, fun _ => v)) :=
  (sum_on_reference order hn hall _ r u v).trans
    (polynomialPairKet_sum_pullback α hα₀ d ψ r u v)

end Encoded

/-- Exact frame transformation after each physical location, in the
same order as the chronological matrix product. -/
def propagate : List I → QuditPauli p (Wire I) → QuditPauli p (Wire I)
  | [], P => P
  | i :: order, P => propagate order (QuditPauli.sumGateFun (none, i) (some (), i) P)

private theorem local_intertwine (i : I) (P : QuditPauli p (Wire I)) :
    (addressed (coordinateGate i)).op * QuditPauli.toMatrix P =
      QuditPauli.toMatrix (QuditPauli.sumGateFun (none, i) (some (), i) P) *
        (addressed (coordinateGate i)).op := by
  have heq : (coordinateGate (p := p) i).perm =
      QuditClifford.sumEquiv (p := p) (none, i) (some (), i) (by simp) :=
    FeedbackGate.sum_perm_eq _ _ _
  change Qudit.permMatrix (coordinateGate i).perm * QuditPauli.toMatrix P = _
  rw [heq]
  change QuditClifford.sumGateMatrix (none, i) (some (), i) (by simp) * QuditPauli.toMatrix P =
    QuditPauli.toMatrix (QuditPauliAut.sumGate (none, i) (some (), i) (by simp) P) *
      QuditClifford.sumGateMatrix (none, i) (some (), i) (by simp)
  exact QuditClifford.sumGateMatrix_mul_toMatrix (none, i) (some (), i) (by simp) P

/-- The propagated frame is an exact intertwiner of the real gate
product, including all relative phases. -/
theorem eval_intertwine (order : List I) (P : QuditPauli p (Wire I)) :
    eval (addressedSUM order) * QuditPauli.toMatrix P =
      QuditPauli.toMatrix (propagate order P) * eval (addressedSUM order) := by
  induction order generalizing P with
  | nil => simp [addressedSUM, visits, addressedExtraction, extractionSchedule, eval, propagate]
  | cons i order ih =>
    rw [addressedSUM_cons]
    change (eval (addressedSUM order) * (addressed (coordinateGate i)).op) *
      QuditPauli.toMatrix P = QuditPauli.toMatrix (propagate (i :: order) P) *
        (eval (addressedSUM order) * (addressed (coordinateGate i)).op)
    rw [Matrix.mul_assoc, local_intertwine, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    rfl

omit [Fintype I] in
/-- The control X and target Z components are invariant, and the
other two components use the exact signed visit counts. -/
theorem propagate_components (order : List I) (P : QuditPauli p (Wire I)) (i : I) :
    (propagate order P).x (none, i) = P.x (none, i) ∧
    (propagate order P).z (some (), i) = P.z (some (), i) ∧
    (propagate order P).x (some (), i) =
      P.x (some (), i) + (order.count i : ZMod p) * P.x (none, i) ∧
    (propagate order P).z (none, i) =
      P.z (none, i) - (order.count i : ZMod p) * P.z (some (), i) := by
  induction order generalizing P with
  | nil => simp [propagate]
  | cons j order ih =>
    rw [propagate]
    obtain ⟨hx, hz, hxt, hzc⟩ := ih (QuditPauli.sumGateFun (none, j) (some (), j) P)
    by_cases h : i = j
    · subst j
      have hct : ((none : Option Unit), i) ≠ (some (), i) := by simp
      simp only [QuditPauli.sumGateFun, Function.update_self, Function.update_of_ne hct,
        Function.update_of_ne hct.symm] at hx hz hxt hzc ⊢
      refine ⟨hx, hz, ?_, ?_⟩
      · rw [hxt, List.count_cons_self, Nat.cast_add, Nat.cast_one]
        ring
      · rw [hzc, List.count_cons_self, Nat.cast_add, Nat.cast_one]
        ring
    · have hctrl : ((none : Option Unit), i) ≠ (none, j) := by simpa using h
      have htgt : (some (), i) ≠ (some (), j) := by simpa using h
      have hAll := And.intro hx (And.intro hz (And.intro hxt hzc))
      simpa [QuditPauli.sumGateFun, h, Ne.symm h, hctrl, htgt] using hAll

omit [Fintype I] in
/-- In a complete transversal layer an input target Z moves to the
control with the negative sign; a control X moves to the target
with a positive sign. -/
theorem complete_components (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (P : QuditPauli p (Wire I)) (i : I) :
    (propagate order P).x (some (), i) = P.x (some (), i) + P.x (none, i) ∧
    (propagate order P).z (none, i) = P.z (none, i) - P.z (some (), i) := by
  have h := (propagate_components order P i).2.2
  rwa [List.count_eq_one_of_mem hn (hall i), Nat.cast_one, one_mul, one_mul] at h

/-- Column regions charge both wires as one coordinate, without
identifying their Pauli components. -/
def region (D : Finset I) : Finset (Wire I) := univ.filter (fun t => t.2 ∈ D)

@[simp] theorem mem_region (D : Finset I) (t : Wire I) :
    t ∈ region D ↔ t.2 ∈ D := by simp [region]

theorem region_mono {D E : Finset I} (h : D ⊆ E) : region D ⊆ region E :=
  fun _ ht => (mem_region _ _).mpr (h ((mem_region _ _).mp ht))

theorem region_union (D E : Finset I) : region (D ∪ E) = region D ∪ region E := by
  ext t
  simp

private theorem pauli_zero_off {D : Finset I} {P : QuditPauli p (Wire I)}
    (hP : P.support ⊆ region D) {t : Wire I} (ht : t.2 ∉ D) :
    P.x t = 0 ∧ P.z t = 0 := by
  have hn : t ∉ P.support := fun h => ht ((mem_region _ _).mp (hP h))
  simpa only [GenPauli.mem_support, not_or, not_not] using hn

private theorem local_support {D : Finset I} (i : I) (P : QuditPauli p (Wire I))
    (hP : P.support ⊆ region D) :
    (QuditPauli.sumGateFun (none, i) (some (), i) P).support ⊆ region D := by
  intro t ht
  by_contra hn
  have htd : t.2 ∉ D := fun h => hn ((mem_region _ _).mpr h)
  obtain ⟨hx, hz⟩ := pauli_zero_off hP htd
  have x0 : Function.update P.x (some (), i) (P.x (some (), i) + P.x (none, i)) t = 0 := by
    by_cases he : t = (some (), i)
    · subst t
      have hd : P.x (none, i) = 0 := (pauli_zero_off hP (t := (none, i)) htd).1
      simp [hx, hd]
    · simp [he, hx]
  have z0 : Function.update P.z (none, i) (P.z (none, i) - P.z (some (), i)) t = 0 := by
    by_cases he : t = (none, i)
    · subst t
      have hd : P.z (some (), i) = 0 := (pauli_zero_off hP (t := (some (), i)) htd).2
      simp [hz, hd]
    · simp [he, hz]
  rw [GenPauli.mem_support] at ht
  exact ht.elim (fun h => h x0) (fun h => h z0)

/-- Fault-free SUM does not enlarge the union of affected columns
of an arbitrary incoming two-block frame. -/
theorem propagate_support (order : List I) (D : Finset I) (P : QuditPauli p (Wire I))
    (hP : P.support ⊆ region D) : (propagate order P).support ⊆ region D := by
  induction order generalizing P with
  | nil => exact hP
  | cons i order ih => exact ih _ (local_support i P hP)

/-- Apply a physical matrix to one slice at a time, leaving the
reference and both earlier instrument records untouched. -/
def onPair {R : Type} (M : Matrix W W ℂ) : (R × W → ℂ) →ₗ[ℂ] (R × W → ℂ) where
  toFun ψ y := M.mulVec (fun x => ψ (y.1, x)) y.2
  map_add' ψ ξ := by
    funext ⟨r, y⟩
    exact congrFun (mulVec_add M (fun x => ψ (r, x)) (fun x => ξ (r, x))) y
  map_smul' z ψ := by
    funext ⟨r, y⟩
    exact congrFun (mulVec_smul M z (fun x => ψ (r, x))) y

theorem onPair_mul {R : Type} (M N : Matrix W W ℂ) (ψ : R × W → ℂ) :
    onPair (M * N) ψ = onPair M (onPair N ψ) := by
  funext ⟨r, y⟩
  exact congrFun (mulVec_mulVec (fun x => ψ (r, x)) M N).symm y

/-- The slicewise operation is the same matrix action as tensoring
the physical gate with the identity on the reference. -/
theorem onPair_eq_tensor {R : Type} [Fintype R] [DecidableEq R]
    (M : Matrix W W ℂ) (ψ : R × W → ℂ) :
    onPair M ψ = ((1 : Matrix R R ℂ) ⊗ₖ M).mulVec ψ := by
  funext ⟨r, y⟩
  simp only [onPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- View the two polynomial blocks in physical addressed-wire order. -/
noncomputable def encodedPair {R : Type} (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × (ZMod p × ZMod p) → ℂ) : R × W → ℂ :=
  fun x => polynomialPairKet α hα₀ d ψ (x.1, wordBasis x.2)

/-- The reference-slice form exposes the ideal output for a subsequent
noisy recovery, without changing its encoding or its amplitudes. -/
theorem sum_encodedPair {R : Type} [Finite R]
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : RepeatedExtraction.Word I p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) :
    onPair (eval (addressedSUM order)) (encodedPair α hα₀ d ψ) =
      encodedPair α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))) := by
  classical
  let _ := Fintype.ofFinite R
  rw [onPair_eq_tensor]
  unfold encodedPair
  funext ⟨r, w⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := (wordBasis (I := I) (J := Unit) (p := p)).symm.surjective w
  have hv : (fun _ : Unit => v ()) = v := funext (fun ⟨⟩ => rfl)
  simpa only [encodedPair, hv, Equiv.apply_symm_apply] using
    sum_polynomialPairKet order hn hall α hα₀ d ψ r u (v ())

/-- Coherent fault paths, not a probability mixture of Pauli errors. -/
noncomputable def pairSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ (R × W → ℂ) :=
  Submodule.span ℂ {u | ∃ P : QuditPauli p (Wire I), P.support ⊆ region D ∧
    onPair (QuditPauli.toMatrix P) ψ = u}

theorem generator_mem {R : Type} {D : Finset I} (ψ : R × W → ℂ)
    (P : QuditPauli p (Wire I)) (hP : P.support ⊆ region D) :
    onPair (QuditPauli.toMatrix P) ψ ∈ pairSpan D ψ :=
  Submodule.subset_span ⟨P, hP, rfl⟩

theorem ideal_mem {R : Type} (D : Finset I) (ψ : R × W → ℂ) : ψ ∈ pairSpan D ψ := by
  have hP : (1 : QuditPauli p (Wire I)).support ⊆ region D := by
    intro t ht
    simp at ht
  have h := generator_mem ψ 1 hP
  rw [map_one] at h
  have hId : onPair (1 : Matrix W W ℂ) ψ = ψ := by
    funext ⟨r, y⟩
    exact congrFun (one_mulVec (fun x => ψ (r, x))) y
  rwa [hId] at h

theorem physical_mul_mem {R : Type} (D E : Finset I) (ψ : R × W → ℂ)
    (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : Wire I => ZMod p) (region E))
    {u : R × W → ℂ} (hu : u ∈ pairSpan D ψ) :
    onPair M u ∈ pairSpan (D ∪ E) ψ := by
  classical
  change u ∈ (pairSpan (D ∪ E) ψ).comap (onPair M)
  refine (Submodule.span_le.mpr ?_) hu
  rintro _ ⟨P, hP, rfl⟩
  let L : Matrix W W ℂ →ₗ[ℂ] (R × W → ℂ) :=
    { toFun := fun A => onPair A (onPair (QuditPauli.toMatrix P) ψ)
      map_add' := by
        intro A B
        funext ⟨r, y⟩
        exact congrFun (add_mulVec _ _ _) y
      map_smul' := by
        intro b A
        funext ⟨r, y⟩
        exact congrFun (smul_mulVec _ _ _) y }
  have hm : M ∈ Submodule.span ℂ ((fun Q : QuditPauli p (Wire I) =>
      QuditPauli.toMatrix Q) '' {Q | Q.support ⊆ region E}) := by
    rw [GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
      (QuditPauli.isPrimitive_phaseChar_id p)]
    exact hM
  change M ∈ (pairSpan (D ∪ E) ψ).comap L
  refine (Submodule.span_le.mpr ?_) hm
  rintro _ ⟨Q, hQ, rfl⟩
  change onPair (QuditPauli.toMatrix Q) (onPair (QuditPauli.toMatrix P) ψ) ∈ pairSpan (D ∪ E) ψ
  rw [← onPair_mul, ← map_mul]
  apply generator_mem
  intro t ht
  by_contra hn
  have htD : t.2 ∉ D := fun h => hn ((mem_region _ _).mpr (mem_union_left _ h))
  have htE : t.2 ∉ E := fun h => hn ((mem_region _ _).mpr (mem_union_right _ h))
  obtain ⟨hx, hz⟩ := pauli_zero_off hP htD
  obtain ⟨hx', hz'⟩ := pauli_zero_off hQ htE
  simp [GenPauli.mem_support, hx, hz, hx', hz'] at ht

theorem sum_mem {R : Type} (order : List I) (D : Finset I)
    (ψ : R × W → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D ψ) :
    onPair (eval (addressedSUM order)) u ∈ pairSpan D (onPair (eval (addressedSUM order)) ψ) := by
  change u ∈ (pairSpan D (onPair (eval (addressedSUM order)) ψ)).comap
    (onPair (eval (addressedSUM order)))
  refine (Submodule.span_le.mpr ?_) hu
  rintro _ ⟨P, hP, rfl⟩
  let U : Matrix W W ℂ := eval (addressedSUM order)
  change onPair U (onPair (QuditPauli.toMatrix P) ψ) ∈ pairSpan D (onPair U ψ)
  have heq : U * QuditPauli.toMatrix P = QuditPauli.toMatrix (propagate order P) * U :=
    eval_intertwine order P
  rw [← onPair_mul, heq, onPair_mul]
  exact generator_mem _ _ (propagate_support order D P hP)

/-- Each addressed location touches precisely the two data wires in
its own column. Thus any union of complete columns is closed. -/
theorem addressedSUM_closed (order : List I) (D : Finset I)
    (g : Gate (fun _ : Wire I => ZMod p)) (hg : g ∈ addressedSUM order) :
    Disjoint (region D) g.ports ∨ g.ports ⊆ region D := by
  have hh : addressedSUM (p := p) order = order.map (fun i => addressed (coordinateGate i)) := by
    simp [addressedSUM, visits, addressedExtraction, extractionSchedule, coordinateGate,
      List.map_map, Function.comp_def]
  rw [hh] at hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  have hport (t : Wire I) (ht : t ∈ (addressed (coordinateGate (p := p) i)).ports) :
      t.2 = i := by
    change t ∈ ({(none, i), (some (), i)} : Finset (Wire I)) at ht
    rcases mem_insert.mp ht with h | h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd (mem_singleton.mp h)
  by_cases hi : i ∈ D
  · exact Or.inr fun t ht => (mem_region _ _).mpr (hport t ht ▸ hi)
  · exact Or.inl (disjoint_left.mpr fun t ht ht' => hi (hport t ht' ▸ (mem_region _ _).mp ht))

/-- The original chronology includes each actual marked replacement.
Faulty Kraus operators need not be tensor products on the two ports. -/
structure History (order : List I) (p : ℕ) [Fact p.Prime] where
  steps : List (Step (fun _ : Wire I => ZMod p))
  schedule_eq : steps.map Step.gate = addressedSUM order

def History.faultColumns {order : List I} (H : History order p) : Finset I :=
  (faultPorts H.steps).image Prod.snd

theorem History.factor {order : List I} (H : History order p) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Wire I => ZMod p) (region H.faultColumns),
      evalHistory H.steps = E * eval (addressedSUM order) := by
  obtain ⟨E, hE, hEq⟩ := evalHistory_factor H.steps
  have hf : faultPorts H.steps ⊆ region H.faultColumns :=
    fun t ht => (mem_region _ _).mpr (mem_image_of_mem _ ht)
  have hc (g : Gate (fun _ : Wire I => ZMod p)) (hg : g ∈ H.steps.map Step.gate) :
      Disjoint (region H.faultColumns) g.ports ∨ g.ports ⊆ region H.faultColumns :=
    addressedSUM_closed order _ g (H.schedule_eq ▸ hg)
  exact ⟨E, ManyBody.supportedOperators_mono (historyForward_subset_of_closed _ hf hc) hE,
    by rwa [H.schedule_eq] at hEq⟩

/-- Compose two-block entangled input errors with the actual noisy gate
list, before any clean terminal correction. The ideal comparison
ket remains coherent across both blocks and the arbitrary reference. -/
theorem History.mem_handoff {R : Type} {order : List I} (H : History order p)
    (D : Finset I) (ψ : R × W → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D ψ) :
    onPair (evalHistory H.steps) u ∈
      pairSpan (D ∪ H.faultColumns) (onPair (eval (addressedSUM order)) ψ) := by
  obtain ⟨E, hE, h⟩ := H.factor
  rw [h, onPair_mul]
  exact physical_mul_mem D H.faultColumns _ E hE (sum_mem order D ψ hu)

/-- An arbitrary coherent incoming error frame on the encoded pair
becomes a supported frame on the ideal logical-SUM output. No extra
correction is inserted between the gate and this boundary. -/
theorem History.encoded_handoff {R : Type} [Finite R]
    {order : List I} (H : History order p) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (D : Finset I) (α : RepeatedExtraction.Word I p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : R × W → ℂ}
    (hu : u ∈ pairSpan D (encodedPair α hα₀ d ψ)) :
    onPair (evalHistory H.steps) u ∈ pairSpan (D ∪ H.faultColumns)
      (encodedPair α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1)))) := by
  have h := H.mem_handoff D (encodedPair α hα₀ d ψ) hu
  rwa [sum_encodedPair order hn hall α hα₀ d ψ] at h

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
