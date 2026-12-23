/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FinalFault

/-!
# One replacement in the final physical copy network

The paired predicates see two labelled probe words. A copy fault can
reach all copies of one labelled dit, including the original probe.
Every nonzero raw summand from a valid input pair therefore differs
from that same pair at at most one shared lattice coordinate. The
actual private flags stay zero and the elementary replacement is the
identity on both data blocks.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FinalFactoryFault

open PreparedFactory
open PairedReplacement (Input Output Live Probe Bank)
open ElementaryReplacement (WithWork appendScratch)
open FactoryProbes (lift lift_mulVec)
open RepeatedExtraction (addressedExtraction extractionGate faultColumns faultColumns_support)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "CodeWord" => FactoryProbes.Word I p
local notation "Raw" => I → Probe I p
local notation "CopyBasis" => RepeatedExtraction.Basis (Bool × I) I p
local notation "CopySite" => RepeatedExtraction.Site (Bool × I) I

local instance finalCopyDecEqWord : DecidableEq CodeWord := inferInstance
local instance finalCopyDecEqProbe : DecidableEq (Probe I p) := inferInstance
local instance finalCopyDecEqLive : DecidableEq (Live R I p) := inferInstance
local instance finalCopyDecEqInput : DecidableEq (Input R I p) := inferInstance
local instance finalCopyDecEqBank : DecidableEq (Bank I p) := inferInstance
local instance finalCopyDecEqOutput : DecidableEq (Output R I p) := inferInstance
local instance finalCopyDecEqWork : DecidableEq (WithWork R I p) := inferInstance

/-- A cut at a labelled final probe copy SUM, with arbitrary replacement
on its addressed source and resident ports. -/
structure CopyCut where
  before : List (I × (Bool × I))
  visit : I × (Bool × I)
  after : List (I × (Bool × I))
  cut : PairedReplacement.visits I = before ++ visit :: after
  replacement : Matrix CopyBasis CopyBasis ℂ
  support : replacement ∈ ManyBody.supportedOperators (fun _ : CopySite => ZMod p)
    (FeedbackGate.addressed (extractionGate (p := p) visit)).ports

/-- Both words already belong to their respective probe codes. -/
def validPair (C D : Set CodeWord) (w : Probe I p) : Prop :=
  (fun i => w (false, i)) ∈ C ∧ (fun i => w (true, i)) ∈ D

omit [DecidableEq I] in
private theorem reject_zero_of_same_outside (C D : Set CodeWord) (u v : Probe I p) (j : I)
    (hu : validPair p C D u) (hv : ∀ t : Bool × I, t.2 ≠ j → u t = v t) :
    PairedReplacement.reject p C D v = 0 := by
  classical
  have hη : PairedReplacement.packProbe p (fun i => v (false, i)) (fun i => v (true, i)) = v := by
    funext ⟨b, i⟩
    cases b <;> rfl
  rw [← hη]
  apply (PairedReplacement.reject_pack p C D _ _).mpr
  apply (PairedProbe.near_iff_shared_support C D 1 _ _).mpr
  refine ⟨_, hu.1, _, hu.2, {j}, by simp, fun i hi => ⟨?_, ?_⟩⟩
  · exact hv (false, i) (by simpa using hi)
  · exact hv (true, i) (by simpa using hi)

private theorem copies_agree (loc : CopyCut (I := I) p) (v : Probe I p × Raw) (x : Probe I p)
    (hv : faultColumns loc.before loc.after loc.replacement v x ≠ 0)
    (t : CopySite) (ht : t.2 ≠ loc.visit.2) :
    RepeatedExtraction.wordBasis.symm v t =
      RepeatedExtraction.wordBasis.symm (x, fun _ => x) t :=
  faultColumns_support loc.before loc.after loc.visit
    (loc.cut ▸ Finset.nodup_toList _) (loc.cut ▸ fun _ => by simp [PairedReplacement.visits])
    loc.replacement loc.support v x hv t ht

/-- The output columns of the physical pair-copy circuit with one faulty gate. -/
noncomputable def copyColumnsWithFault (loc : CopyCut (I := I) p) :
    Matrix (Input R I p × Raw) (Input R I p) ℂ :=
  Matrix.of fun y x => (1 : Matrix (Live R I p) (Live R I p) ℂ) y.1.1 x.1 *
    faultColumns loc.before loc.after loc.replacement (y.1.2, y.2) x.2

/-- Actual copy fault followed by the ideal addressed paired predicate
bank. Allocation of the predicate work follows the physical copies. -/
noncomputable def prepareWithCopyFault (C D : Set CodeWord) (loc : CopyCut (I := I) p) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
    Matrix.basisInclusion (PairedReplacement.allocateBank p)) * copyColumnsWithFault p loc

private def outputBasis : Output R I p ≃ (Probe I p × Bank I p) × Live R I p where
  toFun y := ((y.1.2, y.2), y.1.1)
  invFun y := ((y.2, y.1.1), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact coherent probe-only matrix for the faulted compiler.
Its row retains the original probe and every physical predicate lane. -/
noncomputable def copyProbeOp (C D : Set CodeWord) (loc : CopyCut (I := I) p) :
    Matrix (Probe I p × Bank I p) (Probe I p) ℂ :=
  Matrix.of fun y x => ∑ raw : Raw,
    PairedReplacement.predicateBank p C D y.2 (fun k => PrivateRejectionFlags.cleanLane p (raw k)) *
      faultColumns loc.before loc.after loc.replacement (y.1, raw) x

/-- The probe compiler leaves all data and reference registers intact,
even before fixing a record and for coherent joint inputs. -/
theorem prepareWithCopyFault_lift (C D : Set CodeWord) (loc : CopyCut (I := I) p) :
    prepareWithCopyFault (R := R) p C D loc =
      lift (copyProbeOp p C D loc) (Equiv.prodComm _ _) (outputBasis p) := by
  classical
  apply Matrix.ext
  intro y x
  rw [prepareWithCopyFault, Matrix.mul_apply, Fintype.sum_prod_type,
    lift, Matrix.submatrix_apply, Matrix.kronecker_apply]
  rw [Finset.sum_eq_single y.1]
  · change (∑ raw : Raw, _ ) = (∑ raw : Raw, _) *
      (1 : Matrix (Live R I p) (Live R I p) ℂ) y.1.1 x.1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro raw _
    rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
    change ((1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 y.1 * _) * _ = _
    rw [Matrix.one_apply_eq, one_mul]
    let B := PairedReplacement.predicateBank p C D y.2
      (fun k => PrivateRejectionFlags.cleanLane p (raw k))
    let A := faultColumns loc.before loc.after loc.replacement (y.1.2, raw) x.2
    let L := (1 : Matrix (Live R I p) (Live R I p) ℂ) y.1.1 x.1
    change B * (L * A) = (B * A) * L
    ring
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro raw _
    rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
    change ((1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 z * _) * _ = _
    rw [Matrix.one_apply_ne' hz, zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem copyProbeOp_flags_zero (C D : Set CodeWord) (loc : CopyCut (I := I) p)
    (y : Probe I p × Bank I p) (x : Probe I p) (hx : validPair p C D x)
    (hne : copyProbeOp p C D loc y x ≠ 0) :
    PairedReplacement.flags p y.2 = 0 := by
  classical
  change (∑ raw : Raw, _ * faultColumns loc.before loc.after loc.replacement (y.1, raw) x) ≠ 0
    at hne
  obtain ⟨raw, _, hraw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hb, hc⟩ := mul_ne_zero_iff.mp hraw
  rw [PairedReplacement.predicateBank_entry] at hb
  have he : y.2 = fun k => PairedReplacement.finishedLane p C D (raw k) := by
    by_contra h
    exact hb (ite_eq_right h)
  funext k
  change PairedReplacement.flags p y.2 k = 0
  rw [he]
  change PairedReplacement.reject p C D (raw k) = 0
  apply reject_zero_of_same_outside p C D x (raw k) loc.visit.2.2 hx
  intro t ht
  have ht' : t ≠ loc.visit.2 := fun h => ht (congrArg Prod.snd h)
  exact (copies_agree p loc (y.1, raw) x hc (some k, t) ht').symm

/-- Every nonzero compiled amplitude has the actual all-accept flags
when the incoming probe words are in their respective codes. -/
theorem prepareWithCopyFault_zero_flags (C D : Set CodeWord) (loc : CopyCut (I := I) p)
    (ψ : Input R I p → ℂ) (hψ : ∀ x, ψ x ≠ 0 → validPair p C D x.2)
    (y : Output R I p) (hy : (prepareWithCopyFault p C D loc *ᵥ ψ) y ≠ 0) :
    PairedReplacement.flags p y.2 = 0 := by
  classical
  rw [prepareWithCopyFault_lift, Matrix.mulVec, dotProduct] at hy
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [lift, Matrix.submatrix_apply, Matrix.kronecker_apply] at hx
  obtain ⟨hcx, hψx⟩ := mul_ne_zero_iff.mp hx
  exact copyProbeOp_flags_zero p C D loc (y.1.2, y.2) x.2 (hψ x hψx)
    (mul_ne_zero_iff.mp hcx).1

/-- The native elementary replacement followed by the physical final
flag report, with precisely one faulty final copy SUM. -/
noncomputable def copyBranch (C D : Set CodeWord) (loc : CopyCut (I := I) p) (f : CodeWord) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  projectReport p f *
    (ElementaryReplacement.swapColumns p R * prepareWithCopyFault p C D loc)

private theorem appendScratch_mulVec_apply (φ : Output R I p → ℂ)
    (y : Output R I p) (w : CodeWord) :
    (Matrix.basisInclusion (appendScratch p) *ᵥ φ) (y, w) =
      if w = 0 then φ y else 0 := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · change (if (y, w) = (y, 0) then (1 : ℂ) else 0) * φ y = _
    by_cases hw : w = 0 <;> simp [hw]
  · intro x _ hx
    change (if (y, w) = (x, 0) then (1 : ℂ) else 0) * φ x = 0
    rw [ite_eq_right (fun h => hx (congrArg Prod.fst h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Exact unnormalized output for arbitrary coherent joint input on valid
probe pairs. The all-accept report attaches clean scratch to the real
faulted compiler output, and all other flag reports have zero amplitude. -/
theorem copyBranch_mulVec (C D : Set CodeWord) (loc : CopyCut (I := I) p) (f : CodeWord)
    (ψ : Input R I p → ℂ) (hψ : ∀ x, ψ x ≠ 0 → validPair p C D x.2) :
    copyBranch p C D loc f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (appendScratch p) *ᵥ
        (prepareWithCopyFault p C D loc *ᵥ ψ) else 0 := by
  classical
  let φ := prepareWithCopyFault p C D loc *ᵥ ψ
  have hf : ∀ x : Output R I p, φ x ≠ 0 → PairedReplacement.flags p x.2 = 0 :=
    fun x hx => prepareWithCopyFault_zero_flags p C D loc ψ hψ x hx
  rw [copyBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change projectReport p f *ᵥ (ElementaryReplacement.swapColumns p R *ᵥ φ) = _
  rw [ElementaryReplacement.swapColumns_mulVec_zero_flags p φ hf]
  funext ⟨y, w⟩
  rw [projectReport, Matrix.mulVec_diagonal]
  change _ = (if f = 0 then Matrix.basisInclusion (appendScratch p) *ᵥ φ else 0) (y, w)
  simp only [ite_apply, Pi.zero_apply, appendScratch_mulVec_apply]
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [hf y hy]
    by_cases he : f = 0
    · subst f
      simp
    · have he' : (0 : CodeWord) ≠ f := Ne.symm he
      simp [he, he']

/-- For an admissible raw pair, the faulted copy and compiler program
acts on the probe and bank factors alone. The actual physical
projection and swap leave the other factors intact. -/
theorem copyBranch_separated (C D : Set CodeWord) (loc : CopyCut (I := I) p)
    (u : Probe I p → ℂ) (v : Live R I p → ℂ)
    (hu : ∀ raw, u raw ≠ 0 → validPair p C D raw) (f : CodeWord) (y : Output R I p)
    (w : CodeWord) :
    (copyBranch p C D loc f *ᵥ fun x => u x.2 * v x.1) (y, w) =
      if f = 0 ∧ w = 0 then
        (copyProbeOp p C D loc *ᵥ u) (y.1.2, y.2) * v y.1.1
      else 0 := by
  rw [copyBranch_mulVec p C D loc _ _ (fun x hx => hu x.2 (fun hz => hx (by simp [hz])))]
  by_cases hf : f = 0
  · rw [ite_eq_left hf, appendScratch_mulVec_apply, prepareWithCopyFault_lift]
    simp only [hf, true_and]
    have he := congrFun (lift_mulVec (copyProbeOp p C D loc)
      (Equiv.prodComm _ _) (outputBasis p) u v) y
    change (lift (copyProbeOp p C D loc) (Equiv.prodComm _ _) (outputBasis p) *ᵥ
      fun x => u x.2 * v x.1) y = _ at he
    rw [he]
    rfl
  · simp [hf]

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (Output (TailReference R I p) I p) := inferInstance

/-- The five-block factory with a replacement in the final copy network.
The actual final flags and the elementary replacement are retained. -/
noncomputable def nativeCopyBranch (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (loc : CopyCut (I := I) p)
    (f : CodeWord) : Matrix (TailOutput R I p) R ℂ :=
  copyBranch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) loc f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The clean five-block head satisfies the exact code support needed
for the faulty copy contract. All amplitudes retain the live reference. -/
theorem nativeCopyBranch_mulVec (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : CopyCut (I := I) p) (f : CodeWord) (ψ : R → ℂ) :
    nativeCopyBranch p α ha h₀ e loc f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (appendScratch p) *ᵥ
        (prepareWithCopyFault p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) loc *ᵥ
          tailKet p α h₀ d 0 ψ) else 0 := by
  rw [nativeCopyBranch, ← Matrix.mulVec_mulVec, nativeTailInput_mulVec p α ha h₀ e hm]
  exact copyBranch_mulVec p _ _ loc f _ fun x hx => tailKet_probeCodes p α h₀ 0 ψ x hx

/-- Both data blocks keep the clean zero-label state on the accepting
branch. The reference and the preliminary profile factor unchanged.
Only the final probe and bank coefficient is evaluated with the fault. -/
theorem nativeCopyBranch_clean_blocks (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : CopyCut (I := I) p) (ψ : R → ℂ)
    (y : Output (TailReference R I p) I p) (w : CodeWord) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let r := y.1.1.1.1
    (nativeCopyBranch p α ha h₀ e loc 0 *ᵥ ψ) (y, w) =
      if w = 0 then
        (copyProbeOp p (C : Set CodeWord) (D : Set CodeWord) loc *ᵥ
          fun raw => syndromeTarget C (fun i => raw (false, i)) *
            syndromeTarget D (fun i => raw (true, i))) (y.1.2, y.2) *
        (ψ r.1.1 * syndromeTarget C y.1.1.1.2 * FactoryProbes.probeProfile p C 0 r.1.2 r.2 *
          syndromeTarget C y.1.1.2)
      else 0 := by
  classical
  dsimp only
  rw [nativeCopyBranch_mulVec p α ha h₀ e hm, ite_eq_left rfl, appendScratch_mulVec_apply]
  congr 1
  rw [prepareWithCopyFault_lift]
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let u : Probe I p → ℂ := fun raw => syndromeTarget C (fun i => raw (false, i)) *
    syndromeTarget D (fun i => raw (true, i))
  let v : Live (TailReference R I p) I p → ℂ := fun t =>
    ψ t.1.1.1.1 * syndromeTarget C t.1.2 *
      FactoryProbes.probeProfile p C 0 t.1.1.1.2 t.1.1.2 * syndromeTarget C t.2
  have h : tailKet p α h₀ d 0 ψ =
      fun x => u x.2 * v x.1 := by
    funext x
    change ψ x.1.1.1.1.1 * syndromeTarget C x.1.1.2 *
      syndromeTarget C (fun i => x.2 (false, i)) * syndromeTarget D (fun i => x.2 (true, i)) *
      FactoryProbes.probeProfile p C 0 x.1.1.1.1.2 x.1.1.1.2 * syndromeTarget C x.1.2 = _
    dsimp only [u, v]
    ring
  rw [h]
  exact congrFun (lift_mulVec (copyProbeOp p (C : Set CodeWord) (D : Set CodeWord) loc)
    (Equiv.prodComm _ _) (outputBasis p) u v) y

end FTQCLean.AharonovBenOr.FinalFactoryFault
