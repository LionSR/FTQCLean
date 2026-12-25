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

/-- Local matrix on the marked input word; compose the two physical
halves before taking either outcome. -/
noncomputable def run (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (j : I) :
    (((R × W) × W) → ℂ) →ₗ[ℂ] (SOut → ℂ) :=
  (finish p sZ (reedSolomon α (2 * d + 1)) (d / 2)
    (polynomialFourierWeights p α ha h₀) bZ).comp
      (RecoveryMarkedTarget.run sX (reedSolomon α (d + 1)) d bX j)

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

/-- The exact rotated source family. Rotation preserves the effect
of each source alternative separately. -/
noncomputable abbrev rotateSource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (K : KrausFamily R (W × R)) : KrausFamily R (W × R) :=
  replaceOps K (fun j => fourierWithReference (R := R) p α ha h₀ * K.op j)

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

variable [DecidableEq R]

/-- Send the pair through the compiled addressed circuit, allocating
the complement only. The two source indices remain distinguishable. -/
noncomputable abbrev run (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ) (b : W)
    (j k : I) (hjk : j ≠ k) (K : KrausFamily A Prior) (first : K.Index → F)
    (L : F → KrausFamily R (W × R)) (second : ∀ f, (L f).Index → G) : KrausFamily A Out :=
  RecoveryTargetPartition.append s C q b (J j k) (prepare j k hjk K first L)
    (fun i => (first i.1, second (first i.1) i.2))

section Native

local notation "Work" => TailOutput R I p

/-- The actual rotated terminal family, not a selected ideal ket. -/
noncomputable abbrev nativeSource (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (K : KrausFamily PUnit (ZMod p)) : KrausFamily R (W × R) :=
  let P : KrausFamily R Work := FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l K
  rotateSource p α ha h₀ (terminal p P)

end Native

end FTQCLean.AharonovBenOr.FactoryTargetPair

end
