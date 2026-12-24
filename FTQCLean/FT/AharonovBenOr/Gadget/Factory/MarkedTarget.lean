/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CompiledRecovery

/-!
# A factory word used as a syndrome target

A recorded factory word as the target of the compiled correction, its coherent form, and two
factories that feed separate recovery copies.
-/

/-!
## An actual target input in the compiled correction half

Expose the input of one target copy as a quantum wire. All other copies
are born in their specified uniform code states. The marked word may
be entangled with the data or an arbitrary spectator; the circuit
does not measure or replace that word before the addressed SUMs.
-/

section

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

end

/-!
## Coherent transport of a marked target error through both halves

The marked word enters the same addressed dit circuit as before. The
first bank stays live during the clean complementary half. The final
span records only dit shifts, but it does not dephase alternatives or
discard amplitudes of either raw bank.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryCoherentMarkedTarget

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations (Schedule idealSpectator)
open CompiledRecoveryAttachment
open FactoryCompiledRecovery (dataSlice)
open FactoryCompiledInstrument (bankReport selectBoth_dataSlice)
open ManyBody PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "SOut" => ((R × Env) × Out)
local notation "Banks" => Env × Env

/-- After an ideal complementary half, the residual generators are
shift-only. Both banks may retain arbitrary joint amplitudes. -/
noncomputable def shifted (D : Finset I) (v : R × W → ℂ) :
    Submodule ℂ (SOut → ℂ) :=
  Submodule.span ℂ {w | ∃ a : W, wordSupport a ⊆ D ∧
    ∃ η : Banks → ℂ, w = bothSpectators (dataWeyl a 0 v) η}

/-- The linear sum of the one-site shift spaces. It does not impose
one common residual site on every coherent summand. -/
noncomputable def oneSiteShifted (v : R × W → ℂ) : Submodule ℂ (SOut → ℂ) :=
  ⨆ i : I, shifted p {i} v

/-- The actual complementary phase operation, with all earlier bank
ports regrouped into the live reference. -/
noncomputable def finish (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × Out → ℂ) →ₗ[ℂ] (SOut → ℂ) :=
  (phaseRun p s C q c b).comp keepEarlierPorts

/-- An exact first-bank Weyl generator leaves a shift and a known
coherent spectator amplitude after the clean second half. -/
theorem finish_generator (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (a t z b : W)
    (ht : hammingNorm (t + z) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (η : Env → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C) :
    finish p s C q c b (dataSpectator (dataWeyl a t (dataWeyl 0 z v)) η) =
      let e := weightedFourierPhaseShift p c (t + z)
      QuditPauli.phaseChar p (forwardPhase c a ⬝ᵥ e) •
        bothSpectators (dataWeyl a 0 v)
          (fun u => η u.1 * idealSpectator C q e b u.2) := by
  simp only [finish, LinearMap.comp_apply, dataWeyl_phase_dataWeyl]
  rw [keepEarlierPorts_dataWeyl,
    phaseRun_weyl p s C q c a (t + z) b ht hd _
      (attachEarlier_rotated_support p C c v η hF)]
  dsimp only
  have hw : dataWeyl a 0 (attachEarlier v η) = attachEarlier (dataWeyl a 0 v) η := by
    funext y
    simp only [dataWeyl, attachEarlier, mul_assoc]
  rw [hw, bothSpectators_product]

/-- Linear transport, not independent treatment of each measured
fault: the whole earlier Weyl span maps into the shift-only span.
The `phaseBudget` includes the incoming phase and every permitted
residual phase on the disturbed coordinates. -/
theorem finish_mem (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (z b : W) (D : Finset I)
    (hz : phaseBudget D z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C)
    (w : R × Out → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z v)) :
    finish p s C q c b w ∈ shifted p D v := by
  change w ∈ (shifted p D v).comap (finish p s C q c b)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, t, ha, ht, η, rfl⟩
  change finish p s C q c b _ ∈ shifted p D v
  rw [finish_generator p s C q c a t z b
    ((hammingNorm_add_le_phaseBudget D z t ht).trans hz) hd v η hF]
  exact (shifted p D v).smul_mem _ (Submodule.subset_span ⟨a, ha, _, rfl⟩)

/-- The two physical raw projections preserve the shift-only span:
they act on the two banks, not on the data. -/
theorem selectBoth_shifted (rawX rawZ : Raw I p) (D : Finset I) (v : R × W → ℂ)
    (w : SOut → ℂ) (hw : w ∈ shifted p D v) :
    selectBoth p rawX rawZ w ∈ shifted p D v := by
  change w ∈ (shifted p D v).comap (selectBoth p rawX rawZ)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, ha, η, rfl⟩
  apply Submodule.subset_span
  refine ⟨a, ha, fun u => if bankReport p u = (rawX, rawZ) then η u else 0, ?_⟩
  funext y
  let u : Banks := (y.1.2, (outputSplit y.2).2)
  let x : W := (outputSplit y.2).1
  have he : outputSplit.symm (x, u.2) = y.2 := outputSplit.symm_apply_apply _
  have hx := selectBoth_dataSlice p (bothSpectators (dataWeyl a 0 v) η)
    y.1.1 u (rawX, rawZ) x
  change selectBoth p rawX rawZ (bothSpectators (dataWeyl a 0 v) η)
    ((y.1.1, u.1), outputSplit.symm (x, u.2)) =
      if bankReport p u = (rawX, rawZ) then
        bothSpectators (dataWeyl a 0 v) η ((y.1.1, u.1), outputSplit.symm (x, u.2))
      else 0 at hx
  rw [he] at hx
  change selectBoth p rawX rawZ (bothSpectators (dataWeyl a 0 v) η) y =
    dataWeyl a 0 v (y.1.1, x) * (if bankReport p u = (rawX, rawZ) then η u else 0)
  rw [hx]
  by_cases hm : bankReport p u = (rawX, rawZ)
  · simp only [hm, ite_true]
    rfl
  · simp only [hm, ite_false, mul_zero]

theorem selectBoth_oneSiteShifted (rawX rawZ : Raw I p) (v : R × W → ℂ)
    (w : SOut → ℂ) (hw : w ∈ oneSiteShifted p v) :
    selectBoth p rawX rawZ w ∈ oneSiteShifted p v := by
  change w ∈ (oneSiteShifted p v).comap (selectBoth p rawX rawZ)
  have hle : oneSiteShifted p v ≤ (oneSiteShifted p v).comap (selectBoth p rawX rawZ) := by
    refine iSup_le ?_
    intro i a ha
    exact Submodule.mem_iSup_of_mem i (selectBoth_shifted p rawX rawZ {i} v a ha)
  exact hle hw

/-- Local matrix on the marked input word; compose the two physical
halves before taking either outcome. -/
noncomputable def run (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (j : I) :
    (((R × W) × W) → ℂ) →ₗ[ℂ] (SOut → ℂ) :=
  (finish p sZ (reedSolomon α (2 * d + 1)) (d / 2)
    (polynomialFourierWeights p α ha h₀) bZ).comp
      (RecoveryMarkedTarget.run sX (reedSolomon α (d + 1)) d bX j)

/-- An actual one-site action on the marked target has a shift-only
output span after both halves. This is the arbitrary-matrix statement,
not a mixture-of-Weyls assumption. -/
theorem run_site (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (hx : phaseBudget {i} e ≤ d) (hz : phaseBudget {i} z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) :
    let v := polynomialJointKet α h₀ d ψ
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    run p sX sZ α ha h₀ d bX bZ j (fun y => dataWeyl e z v y.1 * (placeAt i K *ᵥ S) y.2) ∈
      shifted p {i} v := by
  intro v S
  let c := polynomialFourierWeights p α ha h₀
  let B := reedSolomon α (d + 1)
  let C := reedSolomon α (2 * d + 1)
  have hB : ∀ y, v y ≠ 0 → y.2 ∈ B := polynomialJointKet_support α h₀ d ψ
  have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
    simpa only [v, c, C, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  have hX := radius_le_minDist p α ha (k := d + 1) (q := d) (by omega) (by omega)
  have hZ := radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  let w := RecoveryMarkedTarget.run sX B d bX j
    (fun y => dataWeyl e z v y.1 * (placeAt i K *ᵥ S) y.2)
  have hw : w ∈ weylSetSpan {i} (dataWeyl 0 z v) :=
    RecoveryMarkedTarget.run_product_site_support sX B d bX e z j i K hx hX v hB
  exact finish_mem p sZ C (d / 2) c z bZ {i} hz hZ v hC w hw

/-- The physical joint input depends linearly on the target error
operator. In particular, expanding a sum does not replace it by a
sum of Kraus maps. -/
noncomputable def targetInput (v : R × W → ℂ) (S : W → ℂ) :
    Matrix W W ℂ →ₗ[ℂ] (((R × W) × W) → ℂ) where
  toFun E y := v y.1 * (E *ᵥ S) y.2
  map_add' E F := by
    funext y
    change v y.1 * ((E + F) *ᵥ S) y.2 = _
    rw [Matrix.add_mulVec]
    exact mul_add _ _ _
  map_smul' a E := by
    funext y
    change v y.1 * ((a • E) *ᵥ S) y.2 = a * (v y.1 * (E *ᵥ S) y.2)
    rw [Matrix.smul_mulVec]
    exact mul_left_comm _ _ _

private theorem exists_placeAt {i : I} {E : Matrix W W ℂ}
    (hE : E.IsSupportedOn {i}) :
    ∃ B : Matrix (ZMod p) (ZMod p) ℂ, E = placeAt i B := by
  obtain ⟨B, hB⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators
    (X := fun _ : I => ZMod p) hE
  let e := ManyBody.siteEquiv (fun _ : I => ZMod p) i
  refine ⟨B.submatrix e.symm e.symm, hB.trans ?_⟩
  rw [← ManyBody.place_siteEquiv_eq_placeAt]
  congr 1
  ext x y
  simp [Matrix.submatrix_apply, e]

/-- Every coherent one-site-error operator on the marked input word
survives the two scheduled halves in the shift-only span. Uniform
one-unit headroom is sufficient even when the fault coordinate
differs between summands. No fixed site is inferred for their sum. -/
theorem run_siteErrors (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j : I) (E : Matrix W W ℂ)
    (hE : E ∈ siteErrors (fun _ : I => ZMod p) 1)
    (hx : hammingNorm e + 1 ≤ d) (hz : hammingNorm z + 1 ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let v := polynomialJointKet α h₀ d ψ
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
      (targetInput p (dataWeyl e z v) S E)) ∈ oneSiteShifted p v := by
  intro v S
  apply selectBoth_oneSiteShifted
  let L := (run p sX sZ α ha h₀ d bX bZ j).comp (targetInput p (dataWeyl e z v) S)
  change E ∈ (oneSiteShifted p v).comap L
  rw [siteErrors_eq_span] at hE
  refine (Submodule.span_le.mpr ?_) hE
  intro A hA
  have : Nonempty I := ⟨j⟩
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (show A.opSupport.card ≤ 1 from hA)
  obtain ⟨B, rfl⟩ := exists_placeAt p ((isSupportedOn_opSupport A).mono hi)
  have he : phaseBudget {i} e ≤ d :=
    ((phaseBudget_le_sum {i} e).trans (by simpa only [Finset.card_singleton] using hx))
  have hz' : phaseBudget {i} z ≤ d / 2 :=
    ((phaseBudget_le_sum {i} z).trans (by simpa only [Finset.card_singleton] using hz))
  exact Submodule.mem_iSup_of_mem i
    (run_site p sX sZ α ha h₀ hm bX bZ e z j i B he hz' ψ)

/-- Form stated at the actual selected-target support boundary.
Later measurement is applied to the already coherent ket. -/
theorem run_selectedSupport (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j : I) (β : W → ℂ)
    (hβ : SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup) β)
    (hx : hammingNorm e + 1 ≤ d) (hz : hammingNorm z + 1 ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let v := polynomialJointKet α h₀ d ψ
    selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
      (fun y => dataWeyl e z v y.1 * β y.2)) ∈ oneSiteShifted p v := by
  obtain ⟨E, hE, rfl⟩ := hβ
  exact run_siteErrors p sX sZ α ha h₀ hm bX bZ e z j E hE hx hz ψ rawX rawZ

omit [DecidableEq I] in
/-- Two radius-one labels compatible with the same translated raw
record must agree. This is a fixed incoming frame statement. -/
theorem oneSite_coset_unique (C : LinearCode (ZMod p) I) (frame r a a' : W)
    (hd : (3 : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ha : hammingNorm a ≤ 1) (ha' : hammingNorm a' ≤ 1)
    (hr : r - frame - a ∈ C) (hr' : r - frame - a' ∈ C) : a = a' := by
  have decode (x : W) (hx : hammingNorm x ≤ 1) (h : r - frame - x ∈ C) :
      correctionLeader C (r - frame) = x := by
    apply correctionLeader_eq_error C _ _ h
    exact (show ((2 * hammingNorm x + 1 : ℕ) : ℕ∞) ≤ 3 by
      exact_mod_cast (show 2 * hammingNorm x + 1 ≤ 3 by omega)).trans hd
  exact (decode a ha hr).symm.trans (decode a' ha' hr')

/-- The nonzero support of the clean spectator ket gives an actual
raw word in the translated code on every report copy. -/
theorem idealSpectator_coset (C : LinearCode (ZMod p) I) (q : ℕ) (e b : W)
    (u : Env) (hu : idealSpectator C q e b u ≠ 0) (j : I) :
    PrivateReports.readRaw (outputSplit.symm (0, u)) j - e ∈ C := by
  classical
  by_contra hn
  apply hu
  unfold idealSpectator
  apply Finset.sum_eq_zero
  intro t _
  have hn' : u ≠ (outputSplit (PrivateReports.reported C q
      ((0, b), fun i => (t i).val + e))).2 := by
    intro he
    apply hn
    rw [he]
    change (t j).val + e - e ∈ C
    rw [add_sub_cancel_right]
    exact (t j).property
  simp only [intactSpectator, ite_eq_right hn', mul_zero]

/-- For an actual generator of the first-stage Weyl span, a nonzero
outcome of the composed correction has the later raw report in the
translated phase code. The earlier bank remains live. -/
theorem finish_generator_phaseCoset (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (a t z b : W)
    (ht : hammingNorm (t + z) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (η : Env → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Raw I p) (r : R) (u : Banks) (x : W)
    (hn : dataSlice p (selectBoth p rawX rawZ (finish p s C q c b
      (dataSpectator (dataWeyl a t (dataWeyl 0 z v)) η))) r u x ≠ 0) (j : I) :
    rawZ j - weightedFourierPhaseShift p c (t + z) ∈ C := by
  let e := weightedFourierPhaseShift p c (t + z)
  let w := finish p s C q c b (dataSpectator (dataWeyl a t (dataWeyl 0 z v)) η)
  have hmask := selectBoth_dataSlice p w r u (rawX, rawZ) x
  have he : bankReport p u = (rawX, rawZ) := by
    by_contra hb
    exact hn (hmask.trans (ite_eq_right hb))
  have hslice : dataSlice p w r u x ≠ 0 := by
    intro hz
    exact hn (hmask.trans ((ite_eq_left he).trans hz))
  have hk : idealSpectator C q e b u.2 ≠ 0 := by
    intro hz
    have hz' : idealSpectator C q (weightedFourierPhaseShift p c (t + z)) b u.2 = 0 := hz
    apply hslice
    refine (congrArg (fun f : SOut → ℂ => dataSlice p f r u x)
      (finish_generator p s C q c a t z b ht hd v η hF)).trans ?_
    simp only [dataSlice, Pi.smul_apply, smul_eq_mul, bothSpectators,
      Equiv.apply_symm_apply, hz', mul_zero]
  have h := idealSpectator_coset p C q e b u.2 hk j
  have hr : PrivateReports.readRaw (outputSplit.symm (0, u.2)) = rawZ :=
    congrArg Prod.snd he
  rw [hr] at h
  exact h

omit [DecidableEq I] in
/-- At fixed incoming shifts, the claimed cosets of the two raw
records can identify at most one radius-one shift/phase pair. No
orthogonality is inferred across distinct incoming frames. -/
theorem twoCosets_identify (C₁ C₂ : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ)
    (e z r₁ r₂ a a' t t' : W)
    (hd₁ : (3 : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hd₂ : (3 : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (ha : hammingNorm a ≤ 1) (ha' : hammingNorm a' ≤ 1)
    (ht : hammingNorm t ≤ 1) (ht' : hammingNorm t' ≤ 1)
    (h₁ : r₁ - e - a ∈ C₁) (h₁' : r₁ - e - a' ∈ C₁)
    (h₂ : r₂ - weightedFourierPhaseShift p c z - weightedFourierPhaseShift p c t ∈ C₂)
    (h₂' : r₂ - weightedFourierPhaseShift p c z - weightedFourierPhaseShift p c t' ∈ C₂) :
    (a, t) = (a', t') := by
  have hA := oneSite_coset_unique p C₁ e r₁ a a' hd₁ ha ha' h₁ h₁'
  have hT := oneSite_coset_unique p C₂ (weightedFourierPhaseShift p c z) r₂
    (weightedFourierPhaseShift p c t) (weightedFourierPhaseShift p c t') hd₂
    (by simpa only [hammingNorm_weightedFourierPhaseShift] using ht)
    (by simpa only [hammingNorm_weightedFourierPhaseShift] using ht') h₂ h₂'
  refine Prod.ext hA (funext fun i => ?_)
  have hi := congrFun hT i
  change -t i / (c i : ZMod p) = -t' i / (c i : ZMod p) at hi
  apply neg_injective
  simpa only [div_mul_cancel₀ _ (c i).ne_zero] using
    congrArg (fun a : ZMod p => a * (c i : ZMod p)) hi

end FTQCLean.AharonovBenOr.RecoveryCoherentMarkedTarget

end

/-!
## Using a recorded native factory word as a syndrome target

The complementary-degree factory output is rotated on the actual
selected word with the reference untouched. The supplied data are an
additional live input, not a replacement for either of those registers.
-/

section

open Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryMarkedTarget

open JointExtractionFault FactoryInitialization FactoryInstrumentBoundary
open PreparedFactory RecoveryMarkedTarget
open RecoveryFaultLocations (Schedule)
open FactoryScratchInstrument (fourierWithReference fourierWithReference_isometry)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "Payload" => (R × W) × W
local notation "Physical" => R × JointExtractionFault.Output I p
local notation "Work" => TailOutput R I p
local notation "readFactory" => FactoryInstrumentBoundary.terminal (I := I) (R := R) p
local notation "rpt" => FactoryInstrumentBoundary.report (I := I) (R := R) p

/-- Reorder the real selected-word/reference and data inputs. -/
def supplyLayout : Payload ≃ (W × R) × W where
  toFun y := ((y.2, y.1.1), y.1.2)
  invFun z := ((z.1.2, z.2), z.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Apply the factory instrument on its reference input while the
data input is the exact identity, even on off-diagonal input entries. -/
noncomputable abbrev supply (K : KrausFamily R (W × R)) : KrausFamily (R × W) Payload :=
  ⟨K.Index, fun j => (K.op j ⊗ₖ (1 : Matrix W W ℂ)).submatrix (supplyLayout p) id⟩

omit [DecidableEq R] in
theorem supply_gram (K : KrausFamily R (W × R)) (j : K.Index) :
    ((supply p K).op j)ᴴ * (supply p K).op j =
      ((K.op j)ᴴ * K.op j) ⊗ₖ (1 : Matrix W W ℂ) := by
  exact (gram_reindex_rows (K.op j ⊗ₖ (1 : Matrix W W ℂ)) (supplyLayout p)).trans
    (gram_tensorIdentity (K.op j))

variable {F : Type} [DecidableEq F]

omit [DecidableEq R] in
/-- The actual source report effect acts on the factory input tensor
the data identity. The result does not assume independence of inputs. -/
theorem supply_reportEffect (K : KrausFamily R (W × R)) (report₀ : K.Index → F) (f : F) :
    reportEffect (supply p K) report₀ f =
      reportEffect K report₀ f ⊗ₖ (1 : Matrix W W ℂ) := by
  ext ⟨r, x⟩ ⟨r', x'⟩
  simp only [reportEffect, Matrix.sum_apply, Matrix.kronecker_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun M : Matrix (R × W) (R × W) ℂ => M (r, x) (r', x'))
    (supply_gram p K k)

/-- The exact rotated source family. Rotation preserves the effect
of each source alternative separately. -/
noncomputable abbrev rotateSource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (K : KrausFamily R (W × R)) : KrausFamily R (W × R) :=
  replaceOps K (fun j => fourierWithReference (R := R) p α ha h₀ * K.op j)

theorem rotateSource_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (K : KrausFamily R (W × R)) (report₀ : K.Index → F) (f : F) :
    reportEffect (rotateSource p α ha h₀ K) report₀ f = reportEffect K report₀ f := by
  apply reportEffect_of_gram
  intro j _
  rw [gram_mul, fourierWithReference_isometry p α ha h₀, Matrix.mul_one]

/-- Feed the rotated native word into the actual named target copy
of the addressed dit correction. Keep the original and later records
as separate alternatives. -/
noncomputable abbrev ditFromFactory (s : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit D) (b : W) (j : I) : KrausFamily (R × W) Physical :=
  let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
  append s (reedSolomon α (d + 1)) d b j (supply p (rotateSource p α ha h₀ (readFactory P)))
    (rpt P)

/-- Taking the trace over all later raw sectors preserves the first
physical factory report, with no normalization or substitution by
the expected clean resource ket. -/
theorem ditFromFactory_reportEffect (s : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit D) (b : W) (j : I) (f : W) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    reportEffect (ditFromFactory (R := R) p s α ha h₀ e l K b j) (fun i => rpt P i.1) f =
      reportEffect (readFactory P) (rpt P) f ⊗ₖ (1 : Matrix W W ℂ) := by
  intro P
  let T := readFactory P
  let V := rotateSource p α ha h₀ T
  have h := append_reportEffect s (reedSolomon α (d + 1)) d b j (supply p V) (rpt P) f
  exact h.trans ((supply_reportEffect p V (rpt P) f).trans
    (congrArg (fun E : Matrix R R ℂ => E ⊗ₖ (1 : Matrix W W ℂ))
      (rotateSource_reportEffect p α ha h₀ T (rpt P) f)))

/-- Before the addressed round, every actual Kraus column of the
complementary factory has the one-site target support after the real
weighted Fourier. The data register is untouched on these columns;
this is not a claim that the joint output state factors. -/
theorem ditFromFactory_input_slice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e : Fin (2 * d) ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D) :
    let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
    let V := rotateSource p α ha h₀ (readFactory P)
    ∀ (k : V.Index) (a r : R) (x y : W),
      SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
        (fun w => (supply p V).op k ((r, y), w) (a, x)) := by
  intro P V k a r x y
  change SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
    (fun w => (V.op k (w, r) a) * (1 : Matrix W W ℂ) y x)
  by_cases he : y = x
  · simp only [Matrix.one_apply, he, ite_true, mul_one]
    exact FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e l K k a r
  · simp only [Matrix.one_apply, he, ite_false, mul_zero]
    exact SelectedSupport.zero p _

end FTQCLean.AharonovBenOr.FactoryMarkedTarget

end

/-!
## Sequential factories feeding distinct recovery copies

The second factory can act on a live reference correlated with the
data and the first factory word. Its actual operator is tensored
with the identity on both of those existing words. True reports
from the sources and the later recovery are never identified.
-/

section

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryTargetPair

open JointExtractionFault FactoryInitialization FactoryInstrumentBoundary PreparedFactory
open FactoryMarkedTarget RecoveryTargetPartition
open RecoveryFaultLocations (Schedule)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R A F G : Type} [DecidableEq I]

variable {p : ℕ}

local notation "W" => I → ZMod p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "Prior" => (R × W) × W
local notation "Out" => R × JointExtractionFault.Output I p
local notation "J" j:arg k:arg => ({j, k} : Finset I)
local notation "Live" j:arg k:arg => ({i : I // i ∈ J j k} → W)
local notation "Payload" j:arg k:arg => (R × W) × Live j k

/-- Two distinct copy names are two independent basis coordinates,
not a diagonal use of the same quantum word. -/
def pairWords (j k : I) (hjk : j ≠ k) : W × W ≃ Live j k where
  toFun w := fun i => if i.val = j then w.1 else w.2
  invFun w := (w ⟨j, by simp⟩, w ⟨k, by simp⟩)
  left_inv w := by simp [Ne.symm hjk]
  right_inv w := by
    funext i
    rcases i with ⟨i, hi⟩
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      simp
    · obtain rfl := Finset.mem_singleton.mp h
      simp [Ne.symm hjk]

theorem pairWords_first (j k : I) (hjk : j ≠ k) (w : W × W) :
    pairWords j k hjk w ⟨j, by simp⟩ = w.1 := by
  simp [pairWords]

theorem pairWords_second (j k : I) (hjk : j ≠ k) (w : W × W) :
    pairWords j k hjk w ⟨k, by simp⟩ = w.2 := by
  simp [pairWords, Ne.symm hjk]

/-- The second source reads the reference and produces one word; the
previous data and marked word are only permuted between layouts. -/
def inputLayout : Prior ≃ R × (W × W) := Equiv.prodAssoc R W W

def outputLayout (j k : I) (hjk : j ≠ k) : Payload j k ≃ (W × R) × (W × W) where
  toFun y := ((y.2 ⟨k, by simp⟩, y.1.1), (y.1.2, y.2 ⟨j, by simp⟩))
  invFun y := ((y.1.2, y.2.1), pairWords j k hjk (y.2.2, y.1.1))
  left_inv y := by
    change (y.1, pairWords j k hjk ((pairWords j k hjk).symm y.2)) = y
    rw [Equiv.apply_symm_apply]
  right_inv y := by
    simp only [pairWords_first, pairWords_second]

variable [Fintype I] [Fact p.Prime]

/-- Extend the second factory across the two existing words. It
need not be complete, and the old payload need not be separable. -/
noncomputable abbrev extend (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R)) :
    KrausFamily Prior (Payload j k) :=
  ⟨L.Index, fun i => (L.op i ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix
    (outputLayout j k hjk) inputLayout⟩

omit [Fact p.Prime] in
theorem extend_op_apply (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R))
    (i : L.Index) (y : Payload j k) (z : Prior) :
    (extend j k hjk L).op i y z =
      L.op i (y.2 ⟨k, by simp⟩, y.1.1) z.1.1 *
        (1 : Matrix (W × W) (W × W) ℂ) (y.1.2, y.2 ⟨j, by simp⟩) (z.1.2, z.2) := rfl

variable [Fintype R]

theorem extend_gram (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R)) (i : L.Index) :
    ((extend j k hjk L).op i)ᴴ * (extend j k hjk L).op i =
      (((L.op i)ᴴ * L.op i) ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix
        inputLayout inputLayout := by
  let V : Matrix ((W × R) × (W × W)) (R × (W × W)) ℂ :=
    L.op i ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)
  change (V.submatrix (outputLayout j k hjk) inputLayout)ᴴ *
    (V.submatrix (outputLayout j k hjk) inputLayout) = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _
    inputLayout (outputLayout j k hjk) inputLayout]
  exact congrArg (fun M : Matrix (R × (W × W)) (R × (W × W)) ℂ =>
    M.submatrix inputLayout inputLayout) (gram_tensorIdentity (L.op i))

theorem extend_effect (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R)) :
    (extend j k hjk L).effect =
      (L.effect ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix inputLayout inputLayout := by
  ext a b
  change (∑ i, (((extend j k hjk L).op i)ᴴ * (extend j k hjk L).op i)) a b =
    (∑ i, (L.op i)ᴴ * L.op i) (inputLayout a).1 (inputLayout b).1 *
      (1 : Matrix (W × W) (W × W) ℂ) (inputLayout a).2 (inputLayout b).2
  simp only [Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun M : Matrix Prior Prior ℂ => M a b) (extend_gram j k hjk L i)

theorem extend_isTP [DecidableEq R] (j k : I) (hjk : j ≠ k) (L : KrausFamily R (W × R))
    (hL : L.IsTP) : (extend j k hjk L).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, extend_effect,
    KrausFamily.isTP_iff_effect_eq_one.mp hL, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- Compose on the real, retained first outcome, with no fresh
reference or replacement of the first supplied word. -/
noncomputable abbrev prepare (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior)
    (first : K.Index → F) (L : F → KrausFamily R (W × R)) : KrausFamily A (Payload j k) :=
  onOutcome K first (fun f => extend j k hjk (L f))

/-- The shared live reference is contracted coherently between factories.
Only the old data and first word are fixed by the identity wires. -/
theorem prepare_op_apply (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior)
    (first : K.Index → F) (L : F → KrausFamily R (W × R)) (i : K.Index)
    (l : (L (first i)).Index) (a : A) (r : R) (x u v : W) :
    (prepare j k hjk K first L).op ⟨i, l⟩ ((r, x), pairWords j k hjk (u, v)) a =
      ∑ t : R, (L (first i)).op l (v, r) t * K.op i ((t, x), u) a := by
  classical
  let y : Payload j k := ((r, x), pairWords j k hjk (u, v))
  change (∑ z : Prior, (extend j k hjk (L (first i))).op l y z * K.op i z a) = _
  rw [← Equiv.sum_comp (inputLayout (I := I) (p := p) (R := R)).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  have entry (w : W × W) :
      (extend j k hjk (L (first i))).op l y (inputLayout.symm (t, w)) *
        K.op i (inputLayout.symm (t, w)) a =
        if w = (x, u) then (L (first i)).op l (v, r) t * K.op i ((t, x), u) a
        else 0 := by
    rw [extend_op_apply]
    change ((L (first i)).op l ((pairWords j k hjk (u, v)) ⟨k, by simp⟩, r) t *
      (1 : Matrix (W × W) (W × W) ℂ) (x, (pairWords j k hjk (u, v)) ⟨j, by simp⟩) w) *
      K.op i ((t, w.1), w.2) a = _
    rw [pairWords_first, pairWords_second]
    by_cases hw : w = (x, u)
    · subst w
      simp only [Matrix.one_apply_eq, mul_one, ite_true]
    · simp only [Matrix.one_apply_ne (Ne.symm hw), mul_zero, zero_mul, ite_eq_right hw]
  simp only [entry, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Each earlier outcome has its own continuation and effect; no
trace-preservation or independence hypothesis is hidden here. -/
theorem prepare_firstEffect [DecidableEq F] (j k : I) (hjk : j ≠ k)
    (K : KrausFamily A Prior) (first : K.Index → F) (L : F → KrausFamily R (W × R)) (f : F) :
    reportEffect (prepare j k hjk K first L) (fun i => first i.1) f =
      ∑ i with first i = f, (K.op i)ᴴ *
        (((L f).effect ⊗ₖ (1 : Matrix (W × W) (W × W) ℂ)).submatrix
          inputLayout inputLayout) * K.op i := by
  exact (onOutcome_reportEffect K first (fun f => extend j k hjk (L f)) f).trans (by
    rw [extend_effect])

variable [DecidableEq R]

/-- Send the pair through the compiled addressed circuit, allocating
the complement only. The two source indices remain distinguishable. -/
noncomputable abbrev run (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G) : KrausFamily A Out :=
  RecoveryTargetPartition.append s C q b (J j k) (prepare j k hjk K first L)
    (fun i => (first i.1, second (first i.1) i.2))

theorem run_pairEffect [DecidableEq F] [DecidableEq G]
    (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G) (f : F × G) :
    reportEffect (run s C q b j k hjk K first L second)
      (fun i => (first i.1.1, second (first i.1.1) i.1.2)) f =
      reportEffect (prepare j k hjk K first L) (fun i => (first i.1, second (first i.1) i.2)) f :=
  append_reportEffect s C q b (J j k) (prepare j k hjk K first L) _ f

/-- Fixed source and recovery alternatives compose on the full
matrix, retaining all off-diagonal terms in the true raw sector. -/
theorem run_branch_entry [Fintype A]
    (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G)
    (ρ : Matrix A A ℂ) (i : K.Index) (l : (L (first i)).Index) (f : Raw) (y y' : Out) :
    branch (run s C q b j k hjk K first L second) ρ ⟨⟨i, l⟩, ⟨(), f⟩⟩ y y' =
      if PrivateReports.readRaw y.2 = f ∧ PrivateReports.readRaw y'.2 = f then
        (toMatrix s C q b (J j k) *
          branch (extend j k hjk (L (first i))) (branch K ρ i) l *
          (toMatrix s C q b (J j k))ᴴ : Matrix Out Out ℂ) y y' else 0 := by
  rw [append_branch_entry]
  rw [show branch (prepare j k hjk K first L) ρ ⟨i, l⟩ =
    branch (extend j k hjk (L (first i))) (branch K ρ i) l from
    bind_branch K (fun i => extend j k hjk (L (first i))) ρ i l]

section Native

local notation "Work" => TailOutput R I p

/-- The actual rotated terminal family, not a selected ideal ket. -/
noncomputable abbrev nativeSource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit (ZMod p)) : KrausFamily R (W × R) :=
  let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
  rotateSource p α ha h₀ (terminal p P)

/-- A two-source native dit recovery keeps both actual verifier
reports. Either initializer disturbance can act on a different
point in its own factory; no correction guarantee is asserted here. -/
noncomputable abbrev ditFromFactories (s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K₁ K₂ : KrausFamily PUnit (ZMod p)) (b : W) (j k : I) (hjk : j ≠ k) :
    KrausFamily (R × W) Out :=
  let P₁ : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e₁ l₁ K₁
  let P₂ : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e₂ l₂ K₂
  run s (reedSolomon α (d + 1)) d b j k hjk
    (supply p (nativeSource α ha h₀ e₁ l₁ K₁)) (report p P₁)
    (fun _ => nativeSource α ha h₀ e₂ l₂ K₂) (fun _ => report p P₂)

/-- At fixed native alternatives, the marked pair lies in the span
of products of its two one-site target error spaces. The actual
coefficients are a coherent sum over one shared intermediate reference,
not two unrelated marginals and not a probabilistic mixture. -/
theorem native_pair_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K₁ K₂ : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K₁).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ K₂).Index)
    (a r : R) (x y : W) :
    let V₁ : KrausFamily R (W × R) := nativeSource α ha h₀ e₁ l₁ K₁
    let V₂ : KrausFamily R (W × R) := nativeSource α ha h₀ e₂ l₂ K₂
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    let M := prepare j k hjk (supply p V₁) (fun _ => ()) (fun _ => V₂)
    ∃ f g : R → W → ℂ, (∀ t, SelectedSupport p S (f t)) ∧
      (∀ t, SelectedSupport p S (g t)) ∧ ∀ u v : W,
      M.op ⟨i, l⟩ ((r, y), pairWords j k hjk (u, v)) (a, x) =
        (1 : Matrix W W ℂ) y x * ∑ t, f t u * g t v := by
  intro V₁ V₂ S M
  refine ⟨fun t u => V₁.op i (u, t) a, fun t v => V₂.op l (v, r) t, ?_, ?_, ?_⟩
  · intro t
    exact FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e₁ l₁ K₁ i a t
  · intro t
    exact FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e₂ l₂ K₂ l t r
  · intro u v
    change (prepare j k hjk (supply p V₁) (fun _ => ()) (fun _ => V₂)).op
      ⟨i, l⟩ ((r, y), pairWords j k hjk (u, v)) (a, x) = _
    rw [prepare_op_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change V₂.op l (v, r) t * (V₁.op i (u, t) a * (1 : Matrix W W ℂ) y x) =
      (1 : Matrix W W ℂ) y x * (V₁.op i (u, t) a * V₂.op l (v, r) t)
    ring

end Native

end FTQCLean.AharonovBenOr.FactoryTargetPair

end
