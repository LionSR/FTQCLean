/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryGram
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryUnverifiedTarget
import FTQCLean.Circuit.ProjectiveRecord
import FTQCLean.Circuit.RecordedContinuation

/-!
# An actual target input in the compiled correction half

Expose the input of one target copy as a quantum wire. All other copies
are born in their specified uniform code states. The marked word may
be entangled with the data or an arbitrary spectator; the circuit
does not measure or replace that word before the addressed SUMs.
-/

open Matrix Finset
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryMarkedTarget

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultSets RecoveryLaneFault
open RecoveryFaultLocations (Schedule)
open RepeatedExtraction (wordBasis)
open RecoveryResourceBoundary CompiledRecoveryAttachment
open FTQCLean.CircuitGram

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "Rest" j => ({k : I // k ≠ j} → W)

/-- Remove just the marked copy, using an equivalence of physical
computational bases. The split leaves all other copy names intact. -/
def split (j : I) : In ≃ (W × W) × Rest j :=
  wordBasis.trans ((Equiv.prodCongr (Equiv.refl W) (Equiv.funSplitAt j W)).trans
    (Equiv.prodAssoc W W (Rest j)).symm)

/-- The untouched copies have one normalized code ket each. -/
noncomputable def spectators (C : LinearCode (ZMod p) I) (j : I) (t : Rest j) : ℂ :=
  ∏ k : {k : I // k ≠ j}, syndromeTarget C.toAddSubgroup (t k)

theorem spectators_dot (C : LinearCode (ZMod p) I) (j : I) :
    (∑ t : Rest j, star (spectators C j t) * spectators C j t) = 1 := by
  classical
  calc
    _ = ∑ t : Rest j, ∏ k : {k : I // k ≠ j},
        star (syndromeTarget C.toAddSubgroup (t k)) * syndromeTarget C.toAddSubgroup (t k) := by
      simp only [spectators, star_prod, Finset.prod_mul_distrib]
    _ = ∏ _ : {k : I // k ≠ j}, ∑ w : W,
        star (syndromeTarget C.toAddSubgroup w) * syndromeTarget C.toAddSubgroup w :=
      (Fintype.prod_sum (κ := fun _ : {k : I // k ≠ j} => W)
        (fun _ w => star (syndromeTarget C.toAddSubgroup w) *
          syndromeTarget C.toAddSubgroup w)).symm
    _ = 1 := by simp only [syndromeTarget_normalized, Finset.prod_const_one]

/-- Put an arbitrary joint data/target/reference amplitude into the
physical input and allocate only the other targets. -/
noncomputable def load (C : LinearCode (ZMod p) I) (j : I) :
    (((R × W) × W) → ℂ) →ₗ[ℂ] ((R × In) → ℂ) where
  toFun v y := v ((y.1, (split j y.2).1.1), (split j y.2).1.2) *
    spectators C j (split j y.2).2
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

/-- Mixed Gram preservation on each reference fiber, without product
or on-code assumptions for the two supplied quantum words. -/
theorem load_dot_fiber (C : LinearCode (ZMod p) I) (j : I)
    (v w : ((R × W) × W) → ℂ) (r : R) :
    (∑ x : In, star (load C j v (r, x)) * load C j w (r, x)) =
      ∑ y : W × W, star (v ((r, y.1), y.2)) * w ((r, y.1), y.2) := by
  classical
  let e := (split (p := p) j).symm
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp (Equiv.prodComm (Rest j) (W × W))]
  have h (f : ((R × W) × W) → ℂ) (t : (Rest j) × (W × W)) :
      load C j f (r, e (t.2, t.1)) = spectators C j t.1 * f ((r, t.2.1), t.2.2) := by
    change f ((r, (split j (e (t.2, t.1))).1.1), (split j (e (t.2, t.1))).1.2) *
      spectators C j (split j (e (t.2, t.1))).2 = _
    rw [show split j (e (t.2, t.1)) = (t.2, t.1) from (split j).apply_symm_apply _]
    exact mul_comm _ _
  calc
    _ = ∑ t : (Rest j) × (W × W),
        star (spectators C j t.1 * v ((r, t.2.1), t.2.2)) *
          (spectators C j t.1 * w ((r, t.2.1), t.2.2)) := by
      apply Finset.sum_congr rfl
      intro t _
      change star (load C j v (r, e (t.2, t.1))) * load C j w (r, e (t.2, t.1)) = _
      rw [h v t, h w t]
    _ = _ := dot_fixedKet (spectators C j) (spectators_dot C j)
      (fun y : W × W => v ((r, y.1), y.2)) (fun y => w ((r, y.1), y.2))

/-- Run the already compiled schedule, with the marked word supplied
as a quantum input instead of a fixed resource vector. -/
noncomputable def run (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) :
    (((R × W) × W) → ℂ) →ₗ[ℂ] ((R × Out) → ℂ) where
  toFun v y := (halfMatrix p s C q b *ᵥ (fun x => load C j v (y.1, x))) y.2
  map_add' v w := by
    funext y
    have h : (fun x => load C j (v + w) (y.1, x)) =
        (fun x : In => load C j v (y.1, x)) + (fun x => load C j w (y.1, x)) := by
      rw [map_add]
      rfl
    change (halfMatrix p s C q b *ᵥ (fun x => load C j (v + w) (y.1, x))) y.2 =
      (halfMatrix p s C q b *ᵥ (fun x => load C j v (y.1, x))) y.2 +
        (halfMatrix p s C q b *ᵥ (fun x => load C j w (y.1, x))) y.2
    rw [h, Matrix.mulVec_add]
    rfl
  map_smul' a v := by
    funext y
    have h : (fun x => load C j (a • v) (y.1, x)) =
        a • (fun x : In => load C j v (y.1, x)) := by
      rw [map_smul]
      rfl
    change (halfMatrix p s C q b *ᵥ (fun x => load C j (a • v) (y.1, x))) y.2 =
      a * (halfMatrix p s C q b *ᵥ (fun x => load C j v (y.1, x))) y.2
    rw [h, Matrix.mulVec_smul]
    rfl

/-- On product inputs, the joint-input map gives exactly the earlier
physical loading with one independently supplied word. This is a
specialization, not a product assumption in the circuit definition. -/
theorem load_product (C : LinearCode (ZMod p) I) (j : I) (β : W → ℂ)
    (v : R × W → ℂ) :
    load C j (fun y => v y.1 * β y.2) = loadTargets v (oneTargetBank C j β) := by
  funext ⟨r, x⟩
  let t : Raw := (wordBasis x).2
  have hs : oneTargetBank C j β t = β (t j) * spectators C j (fun k => t k.val) := by
    rw [oneTargetBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    rw [spectators, ← Finset.prod_subtype (Finset.univ.erase j)
      (fun k => by simp) (fun k => syndromeTarget C.toAddSubgroup (t k))]
    exact Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1
  change (v (r, (wordBasis x).1) * β (t j)) * spectators C j (fun k => t k.val) =
    v (r, (wordBasis x).1) * oneTargetBank C j β t
  rw [hs, mul_assoc]

theorem run_product (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) (β : W → ℂ) (v : R × W → ℂ) :
    run s C q b j (fun y => v y.1 * β y.2) =
      loadedHalf s C q b 1 1 (oneTargetBank C j β) v := by
  funext ⟨r, y⟩
  change (halfMatrix p s C q b *ᵥ
    (fun z => load C j (fun x => v x.1 * β x.2) (r, z))) y = _
  rw [load_product]
  simp only [loadedHalf, mul_one]
  rfl

/-- The single-site replacement corollary is an exact equality on
joint data/reference amplitudes, before the compiled raw readout. -/
theorem run_product_site (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (v : R × W → ℂ) :
    run s C q b j (fun y => v y.1 *
      (ManyBody.placeAt i K *ᵥ syndromeTarget C.toAddSubgroup) y.2) =
      loadedHalf s C q b (LoadFault.target j i K).inputOp 1 (uniformBank C) v :=
  (run_product s C q b j _ v).trans (loadedHalf_oneTarget_local s C j i _ K rfl q b v)


/-- A marked one-site preparation disturbance shares the incoming
shift radius. The readout amplitudes are still those of the compiled
half. The bound charges the faulty physical coordinate, not the
label of the marked copy. -/
theorem run_product_site_support (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b e z : W) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (he : phaseBudget {i} e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    run s C q b j (fun y => dataWeyl e z v y.1 *
      (ManyBody.placeAt i K *ᵥ syndromeTarget C.toAddSubgroup) y.2) ∈
      weylSetSpan {i} (dataWeyl 0 z v) := by
  rw [run_product_site]
  let f : LoadFault I p := .target j i K
  have h := loadedHalf_weyl s C q b f.targetSites f.tailSites f.inputOp (f.tailOp b)
    f.input_supported (f.tail_supported b) e z he hd v hv
  simpa only [f, LoadFault.targetSites, LoadFault.tailSites, LoadFault.tailOp,
    Finset.union_empty] using h


omit [Fintype I] in
/-- If the extraction output shift occupies one marked report site,
only its matching diagonal coordinate can survive the tail. The
phase component is deliberately not replaced by zero here. -/
theorem columnResidue_marked (P : QuditPauli p (RepeatedExtraction.Site I I))
    (j i : I) (a : ZMod p) (h : P.x = Pi.single (some j, i) a) (k : I) :
    columnResidue P k = if k = j ∧ k = i then -a else 0 := by
  by_cases hj : k = j <;> by_cases hi : k = i <;>
    simp_all [columnResidue, dataWord, reportWord, Pi.single_apply, apply_ite, eq_comm]


variable [Fintype R]

/-- The marked correction half is an isometry on its exact joint
quantum input. This is prior to readout and does not assume that the
marked word was a clean syndrome target. -/
theorem run_dot (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) (v w : ((R × W) × W) → ℂ) :
    star (run s C q b j v) ⬝ᵥ run s C q b j w = star v ⬝ᵥ w := by
  let e : R × (W × W) ≃ (R × W) × W := (Equiv.prodAssoc R W W).symm
  let A : Matrix Out In ℂ := halfMatrix p s C q b
  let a (r : R) (x : In) := load C j v (r, x)
  let a' (r : R) (x : In) := load C j w (r, x)
  calc
    _ = ∑ r : R, ∑ y : Out, star ((A *ᵥ a r) y) * (A *ᵥ a' r) y :=
      Fintype.sum_prod_type (fun y : R × Out =>
        star ((A *ᵥ a y.1) y.2) * (A *ᵥ a' y.1) y.2)
    _ = ∑ r : R, ∑ z : W × W, star (v ((r, z.1), z.2)) * w ((r, z.1), z.2) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (dot_isometry_mulVec (halfMatrix_gram p s C q b) (a r) (a' r)).trans
        (load_dot_fiber C j v w r)
    _ = ∑ z : R × (W × W), star (v (e z)) * w (e z) :=
      (Fintype.sum_prod_type (fun z : R × (W × W) => star (v (e z)) * w (e z))).symm
    _ = _ := e.sum_comp (fun z => star (v z) * w z)

section Instrument

open FTQCLean.RecordedKraus

variable [DecidableEq R]

local notation "Payload" => (R × W) × W
local notation "Physical" => R × Out

/-- The same linear programme as a rectangular matrix. -/
noncomputable abbrev toMatrix (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) : Matrix Physical Payload ℂ :=
  LinearMap.toMatrix' (run (R := R) s C q b j)

theorem toMatrix_gram (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) (j : I) :
    (toMatrix (R := R) s C q b j)ᴴ * toMatrix (R := R) s C q b j = 1 := by
  classical
  let M : Matrix Physical Payload ℂ := toMatrix s C q b j
  ext a a'
  change (∑ y : Physical, star (M y a) * M y a') = _
  let va : Payload → ℂ := Pi.single a 1
  let vb : Payload → ℂ := Pi.single a' 1
  have h' : (∑ y : Physical, star (M y a) * M y a') = ∑ x : Payload, star (va x) * vb x :=
    run_dot s C q b j va vb
  rw [h']
  have h (x : Payload) : star (va x) * vb x =
      if x = a then if a = a' then (1 : ℂ) else 0 else 0 := by
    by_cases hx : x = a
    · subst x
      simp [va, vb, Pi.single_apply, eq_comm (a := a) (b := a')]
    · simp [va, vb, Pi.single_apply, hx]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]

/-- Only the later raw bank is measured. The physical representation
of that bank and the original reference remain in the output. -/
noncomputable abbrev instrument (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) : KrausFamily Payload Physical :=
  readAfter (KrausFamily.single (toMatrix s C q b j))
    (fun y => PrivateReports.readRaw y.2)

theorem instrument_isTP (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) (j : I) :
    (instrument (R := R) s C q b j).IsTP := by
  apply readAfter_isTP
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact toMatrix_gram s C q b j

variable {A F : Type} [Fintype A] [DecidableEq F]

/-- Keep the source instrument's hidden alternative and true report,
and add the actual raw result of the marked correction. -/
noncomputable abbrev append (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) (K : KrausFamily A Payload) (report₀ : K.Index → F) :
    KrausFamily A Physical :=
  onOutcome K report₀ (fun _ => instrument s C q b j)

omit [Fintype A] [DecidableEq F] in
theorem append_isTP [DecidableEq A] (s : Schedule I) (C : LinearCode (ZMod p) I)
    (q : ℕ) (b : W) (j : I) (K : KrausFamily A Payload) (report₀ : K.Index → F)
    (hK : K.IsTP) : (append s C q b j K report₀).IsTP :=
  onOutcome_isTP K report₀ _ hK (fun _ => instrument_isTP s C q b j)

omit [DecidableEq F] in
/-- Fixed alternatives are composed as operators, with the new raw
mask acting on the actual joint output. No branch is normalized. -/
theorem append_branch_entry (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) (K : KrausFamily A Payload) (report₀ : K.Index → F)
    (ρ : Matrix A A ℂ) (i : K.Index) (f : Raw) (y y' : Physical) :
    branch (append s C q b j K report₀) ρ ⟨i, ⟨(), f⟩⟩ y y' =
      if PrivateReports.readRaw y.2 = f ∧ PrivateReports.readRaw y'.2 = f then
        (toMatrix s C q b j * branch K ρ i *
          (toMatrix s C q b j)ᴴ : Matrix Physical Physical ℂ) y y'
      else 0 := by
  have h := bind_branch K (fun _ => instrument s C q b j) ρ i ⟨(), f⟩
  let V : KrausFamily Payload Physical := KrausFamily.single (toMatrix s C q b j)
  have h' := bind_branch V (fun _ => flagRead (fun y : Physical =>
    PrivateReports.readRaw y.2)) (branch K ρ i) () f
  refine (congrFun (congrFun (h.trans h') y) y').trans ?_
  exact flagRead_entry _ _ f y y'

omit [Fintype A] in
/-- Effect of a true source report is unchanged when summing the new
raw alternatives. The source instrument can output an entangled joint
data/target/reference state and need not itself be complete. -/
theorem append_reportEffect (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (j : I) (K : KrausFamily A Payload) (report₀ : K.Index → F) (f : F) :
    reportEffect (append s C q b j K report₀) (fun i => report₀ i.1) f =
      reportEffect K report₀ f :=
  onOutcome_reportEffect_of_isTP K report₀ _ f (instrument_isTP s C q b j)

end Instrument

end FTQCLean.AharonovBenOr.RecoveryMarkedTarget
