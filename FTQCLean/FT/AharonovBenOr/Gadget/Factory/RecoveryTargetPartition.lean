/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CompiledRecoveryGram
import FTQCLean.Circuit.ProjectiveRecord
import FTQCLean.Circuit.RecordedContinuation

/-!
# Joint target registers in an addressed recovery half

Only the unmarked copies are initialized by the recovery circuit.
The data, reference, and marked copies constitute a single input,
so the interface also applies to correlated native target factories.
-/

open Matrix Finset
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryTargetPartition

open JointExtractionFault RecoveryResourceBoundary CompiledRecoveryAttachment
open RecoveryFaultLocations (Schedule)
open RepeatedExtraction (wordBasis)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "Live" j:arg => ({k : I // k ∈ j} → W)
local notation "Rest" j:arg => ({k : I // k ∉ j} → W)
local notation "Payload" j:arg => (R × W) × Live j
local notation "Physical" => R × Out

/-- The partition preserves the physical names of both groups of copies. -/
def split (J : Finset I) : In ≃ (W × Live J) × Rest J :=
  wordBasis.trans ((Equiv.prodCongr (Equiv.refl W)
    (Equiv.piEquivPiSubtypeProd (fun j => j ∈ J) (fun _ => W))).trans
    (Equiv.prodAssoc W (Live J) (Rest J)).symm)

omit [Fintype I] [Fact p.Prime] in
theorem split_apply (J : Finset I) (x : In) :
    split J x = (((wordBasis x).1, fun j => (wordBasis x).2 j.val),
      fun j => (wordBasis x).2 j.val) := rfl

/-- The allocated part is independent of the marked quantum payload;
there is no independence requirement within the marked payload. -/
noncomputable def spectators (C : LinearCode (ZMod p) I) (J : Finset I) (t : Rest J) : ℂ :=
  ∏ k : {k : I // k ∉ J}, syndromeTarget C.toAddSubgroup (t k)

theorem spectators_dot (C : LinearCode (ZMod p) I) (J : Finset I) :
    (∑ t : Rest J, star (spectators C J t) * spectators C J t) = 1 := by
  classical
  calc
    _ = ∑ t : Rest J, ∏ k : {k : I // k ∉ J},
        star (syndromeTarget C.toAddSubgroup (t k)) * syndromeTarget C.toAddSubgroup (t k) := by
      simp only [spectators, star_prod, Finset.prod_mul_distrib]
    _ = ∏ _ : {k : I // k ∉ J}, ∑ w : W,
        star (syndromeTarget C.toAddSubgroup w) * syndromeTarget C.toAddSubgroup w :=
      (Fintype.prod_sum (κ := fun _ : {k : I // k ∉ J} => W)
        (fun _ w => star (syndromeTarget C.toAddSubgroup w) *
          syndromeTarget C.toAddSubgroup w)).symm
    _ = 1 := by simp only [syndromeTarget_normalized, Finset.prod_const_one]

/-- Install the marked bank and allocate precisely its complement. -/
noncomputable def load (C : LinearCode (ZMod p) I) (J : Finset I) :
    (Payload J → ℂ) →ₗ[ℂ] ((R × In) → ℂ) where
  toFun v y := v ((y.1, (split J y.2).1.1), (split J y.2).1.2) *
    spectators C J (split J y.2).2
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

theorem load_dot_fiber (C : LinearCode (ZMod p) I) (J : Finset I)
    (v w : Payload J → ℂ) (r : R) :
    (∑ x : In, star (load C J v (r, x)) * load C J w (r, x)) =
      ∑ y : W × Live J, star (v ((r, y.1), y.2)) * w ((r, y.1), y.2) := by
  classical
  let e := (split (p := p) J).symm
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp (Equiv.prodComm (Rest J) (W × Live J))]
  have h (f : Payload J → ℂ) (t : Rest J × (W × Live J)) :
      load C J f (r, e (t.2, t.1)) = spectators C J t.1 * f ((r, t.2.1), t.2.2) := by
    change f ((r, (split J (e (t.2, t.1))).1.1), (split J (e (t.2, t.1))).1.2) *
      spectators C J (split J (e (t.2, t.1))).2 = _
    rw [show split J (e (t.2, t.1)) = (t.2, t.1) from (split J).apply_symm_apply _]
    exact mul_comm _ _
  calc
    _ = ∑ t : Rest J × (W × Live J),
        star (spectators C J t.1 * v ((r, t.2.1), t.2.2)) *
          (spectators C J t.1 * w ((r, t.2.1), t.2.2)) := by
      apply Finset.sum_congr rfl
      intro t _
      change star (load C J v (r, e (t.2, t.1))) * load C J w (r, e (t.2, t.1)) = _
      rw [h v t, h w t]
    _ = _ := dot_fixedKet (spectators C J) (spectators_dot C J)
      (fun y : W × Live J => v ((r, y.1), y.2)) (fun y => w ((r, y.1), y.2))

/-- Complete the supplied marked-bank amplitude to the full bank.
The supplied bank can itself be an entangled superposition. -/
noncomputable def completeBank (C : LinearCode (ZMod p) I) (J : Finset I)
    (β : Live J → ℂ) (u : Raw) : ℂ :=
  β (fun j => u j.val) * spectators C J (fun j => u j.val)

theorem load_product (C : LinearCode (ZMod p) I) (J : Finset I)
    (β : Live J → ℂ) (v : R × W → ℂ) :
    load C J (fun y => v y.1 * β y.2) = loadTargets v (completeBank C J β) := by
  funext ⟨r, x⟩
  change (v (r, (wordBasis x).1) * β (fun j => (wordBasis x).2 j.val)) *
    spectators C J (fun j => (wordBasis x).2 j.val) =
    v (r, (wordBasis x).1) * (β (fun j => (wordBasis x).2 j.val) *
      spectators C J (fun j => (wordBasis x).2 j.val))
  exact mul_assoc _ _ _

/-- The actual compiled addressed half, with an arbitrary marked payload. -/
noncomputable def run (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : (Payload J → ℂ) →ₗ[ℂ] (Physical → ℂ) where
  toFun v y := (halfMatrix p s C q b *ᵥ (fun x => load C J v (y.1, x))) y.2
  map_add' v w := by
    funext y
    have h : (fun x => load C J (v + w) (y.1, x)) =
        (fun x : In => load C J v (y.1, x)) + (fun x => load C J w (y.1, x)) := by
      rw [map_add]
      rfl
    change (halfMatrix p s C q b *ᵥ (fun x => load C J (v + w) (y.1, x))) y.2 =
      (halfMatrix p s C q b *ᵥ (fun x => load C J v (y.1, x))) y.2 +
        (halfMatrix p s C q b *ᵥ (fun x => load C J w (y.1, x))) y.2
    rw [h, Matrix.mulVec_add]
    rfl
  map_smul' a v := by
    funext y
    have h : (fun x => load C J (a • v) (y.1, x)) =
        a • (fun x : In => load C J v (y.1, x)) := by
      rw [map_smul]
      rfl
    change (halfMatrix p s C q b *ᵥ (fun x => load C J (a • v) (y.1, x))) y.2 =
      a * (halfMatrix p s C q b *ᵥ (fun x => load C J v (y.1, x))) y.2
    rw [h, Matrix.mulVec_smul]
    rfl

theorem run_product (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (β : Live J → ℂ) (v : R × W → ℂ) :
    run s C q b J (fun y => v y.1 * β y.2) =
      loadedHalf s C q b 1 1 (completeBank C J β) v := by
  funext ⟨r, y⟩
  change (halfMatrix p s C q b *ᵥ
    (fun z => load C J (fun x => v x.1 * β x.2) (r, z))) y = _
  rw [load_product]
  simp only [loadedHalf, mul_one]
  rfl

variable [Fintype R]

/-- The arbitrary joint payload is faithfully embedded before the new
raw records are selected. -/
theorem run_dot (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (v w : Payload J → ℂ) :
    star (run s C q b J v) ⬝ᵥ run s C q b J w = star v ⬝ᵥ w := by
  let e : R × (W × Live J) ≃ Payload J := (Equiv.prodAssoc R W (Live J)).symm
  let A : Matrix Out In ℂ := halfMatrix p s C q b
  let a (r : R) (x : In) := load C J v (r, x)
  let a' (r : R) (x : In) := load C J w (r, x)
  calc
    _ = ∑ r : R, ∑ y : Out, star ((A *ᵥ a r) y) * (A *ᵥ a' r) y :=
      Fintype.sum_prod_type (fun y : Physical => star ((A *ᵥ a y.1) y.2) * (A *ᵥ a' y.1) y.2)
    _ = ∑ r : R, ∑ z : W × Live J, star (v ((r, z.1), z.2)) * w ((r, z.1), z.2) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (dot_isometry_mulVec (halfMatrix_gram p s C q b) (a r) (a' r)).trans
        (load_dot_fiber C J v w r)
    _ = ∑ z : R × (W × Live J), star (v (e z)) * w (e z) :=
      (Fintype.sum_prod_type (fun z : R × (W × Live J) => star (v (e z)) * w (e z))).symm
    _ = _ := e.sum_comp (fun z => star (v z) * w z)

variable [DecidableEq R]

/-- Basis matrix of the exact joint-input linear map. -/
noncomputable abbrev toMatrix (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : Matrix Physical (Payload J) ℂ :=
  LinearMap.toMatrix' (run (R := R) s C q b J)

theorem toMatrix_gram (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) :
    (toMatrix (R := R) s C q b J)ᴴ * toMatrix (R := R) s C q b J = 1 := by
  classical
  let M : Matrix Physical (Payload J) ℂ := toMatrix s C q b J
  ext a a'
  change (∑ y : Physical, star (M y a) * M y a') = _
  let va : Payload J → ℂ := Pi.single a 1
  let vb : Payload J → ℂ := Pi.single a' 1
  have h' : (∑ y : Physical, star (M y a) * M y a') = ∑ x : Payload J, star (va x) * vb x :=
    run_dot s C q b J va vb
  rw [h']
  have h (x : Payload J) : star (va x) * vb x =
      if x = a then if a = a' then (1 : ℂ) else 0 else 0 := by
    by_cases hx : x = a
    · subst x
      simp [va, vb, Pi.single_apply, eq_comm (a := a) (b := a')]
    · simp [va, vb, Pi.single_apply, hx]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]

/-- Read precisely the new raw bank after applying the isometry. -/
noncomputable abbrev instrument (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : KrausFamily (Payload J) Physical :=
  readAfter (KrausFamily.single (toMatrix s C q b J)) (fun y => PrivateReports.readRaw y.2)

theorem instrument_isTP (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) : (instrument (R := R) s C q b J).IsTP := by
  apply readAfter_isTP
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact toMatrix_gram s C q b J

variable {A F : Type} [Fintype A] [DecidableEq F]

/-- Append the addressed correction while retaining the source alternative. -/
noncomputable abbrev append (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (K : KrausFamily A (Payload J)) (report₀ : K.Index → F) :
    KrausFamily A Physical :=
  onOutcome K report₀ (fun _ => instrument s C q b J)

omit [DecidableEq F] in
/-- The exact unnormalized matrix entry keeps the source alternative
and projects only the new raw report. -/
theorem append_branch_entry (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (K : KrausFamily A (Payload J)) (report₀ : K.Index → F)
    (ρ : Matrix A A ℂ) (i : K.Index) (f : Raw) (y y' : Physical) :
    branch (append s C q b J K report₀) ρ ⟨i, ⟨(), f⟩⟩ y y' =
      if PrivateReports.readRaw y.2 = f ∧ PrivateReports.readRaw y'.2 = f then
        (toMatrix s C q b J * branch K ρ i *
          (toMatrix s C q b J)ᴴ : Matrix Physical Physical ℂ) y y'
      else 0 := by
  have h := bind_branch K (fun _ => instrument s C q b J) ρ i ⟨(), f⟩
  let V : KrausFamily (Payload J) Physical := KrausFamily.single (toMatrix s C q b J)
  have h' := bind_branch V (fun _ => flagRead (fun y : Physical =>
    PrivateReports.readRaw y.2)) (branch K ρ i) () f
  refine (congrFun (congrFun (h.trans h') y) y').trans ?_
  exact flagRead_entry _ _ f y y'

omit [Fintype A] in
/-- Marginalizing the new result preserves the full effect of the old
report, even for a source instrument that is not trace preserving. -/
theorem append_reportEffect (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b : W) (J : Finset I) (K : KrausFamily A (Payload J)) (report₀ : K.Index → F) (f : F) :
    reportEffect (append s C q b J K report₀) (fun i => report₀ i.1) f =
      reportEffect K report₀ f :=
  onOutcome_reportEffect_of_isTP K report₀ _ f (instrument_isTP s C q b J)

end FTQCLean.AharonovBenOr.RecoveryTargetPartition
