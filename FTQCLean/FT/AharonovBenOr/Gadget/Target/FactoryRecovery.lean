/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.SuppliedRecovery
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceInstruments

/-!
# Recovery with verified factory targets

Complementary factories that supply the syndrome targets, one ledger for factories and recovery, and
the rectangle with leading correction.
-/

/-!
## One occurrence ledger for the factories and the recovery rectangle

Every target has its own source clock. Either physical frame may have
a different number of source operations. A marked source counts against
the same budget as an extraction, private arithmetic gate, wait or SUM.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

namespace RecoveryFaultSets.RecoveryMasks

variable {I L : Type}

/-- Count stage supports separately, even at a repeated column. -/
def charge (m : RecoveryMasks I) : ℕ :=
  m.ditExtract.card + m.ditTail.card + m.phaseExtract.card + m.phaseTail.card

variable [DecidableEq I]

theorem charge_occurrences (foot : L → RecoveryMasks I) (S : Finset L)
    (h : ∀ l, (foot l).charge ≤ 1) : (ofOccurrences foot S).charge ≤ S.card := by
  calc
    _ ≤ ∑ l ∈ S, (foot l).charge := by
      simp only [charge, ofOccurrences, sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add card_biUnion_le card_biUnion_le)
        card_biUnion_le) card_biUnion_le
    _ ≤ ∑ _ ∈ S, 1 := sum_le_sum (fun l _ => h l)
    _ = _ := by simp

theorem terminal_le_charge (m : RecoveryMasks I) : m.terminal.card ≤ m.charge := by
  unfold terminal beforePhaseTail charge
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl)

end RecoveryFaultSets.RecoveryMasks

namespace TwoBlockSumBoundary

open RecoveryFaultSets

variable {I A : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

theorem one_stage (clock : PairedClock s order ↪ A) (j : Bool) (l : (s j).Clock) :
    ((pairedIncoming clock).footprint j l).charge ≤ 1 := by
  apply le_trans _ (nativeSchedule_terminal_card_le_one (s j) l)
  change (nativeRecoveryFootprint (s j).ditCode (s j).phaseCode (s j).ditRadius
    (s j).phaseRadius (s j).ditSchedule (s j).phaseSchedule (s j).ditWaits
      (s j).phaseWaits l).charge ≤ _
  rcases l with l | (l | (l | l)) <;>
    simp [RecoveryMasks.charge, RecoveryMasks.terminal, RecoveryMasks.beforePhaseTail,
      nativeRecoveryFootprint, RecoveryClock.footprint]

variable [DecidableEq A]

theorem draw_decomposition (clock : PairedClock s order ↪ A) (F : Finset A) :
    (localDraw clock F).card =
      ((pairedIncoming clock).draw false F).card + ((pairedIncoming clock).draw true F).card +
      (sumDraw clock F).card := by
  have h (b : Bool) : ((pairedIncoming clock).draw b F).card =
      ∑ u : (s b).Clock, if clock (.inl ⟨b, u⟩) ∈ F then 1 else 0 := by
    rw [OwnedRecovery.draw, card_filter]
    rfl
  rw [localDraw, card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool,
    h false, h true, sumDraw, card_filter]
  exact congrArg₂ Nat.add (Nat.add_comm _ _) rfl

theorem charge_body (clock : PairedClock s order ↪ A) (F : Finset A) :
    (incomingMasks clock false F).charge + (incomingMasks clock true F).charge +
      (sumDrawColumns clock F).card ≤ (localDraw clock F).card := by
  rw [draw_decomposition]
  refine Nat.add_le_add (Nat.add_le_add
    (RecoveryMasks.charge_occurrences _ _ (one_stage clock false))
    (RecoveryMasks.charge_occurrences _ _ (one_stage clock true))) ?_
  exact card_biUnion_le.trans ((sum_le_sum
    (fun l _ => columnFoot_card clock (.inr l))).trans (by simp))

namespace PolynomialFrame

/-- Order of the indices is block, frame, copy, then source occurrence.
The right summand has all the existing non-source operations. -/
abbrev SuppliedClock (f : PolynomialFrame I p) (w : Waits I p) (G : Bool → Type) :=
  (Bool × (Σ b, I × G b)) ⊕ f.Clock w

variable {f : PolynomialFrame I p} {w : Waits I p} {G : Bool → Type}
  (clock : f.SuppliedClock w G ↪ A)

def bodyPart : f.Clock w ↪ A := ⟨fun u => clock (.inr u),
  fun _ _ h => Sum.inr.inj (clock.injective h)⟩

def sourcePart (j b : Bool) (i : I) : G b ↪ A :=
  ⟨fun u => clock (.inl (j, ⟨b, i, u⟩)), by
    intro x y he
    have h := congrArg Prod.snd (Sum.inl.inj (clock.injective he))
    have h' : (i, x) = (i, y) := sigma_mk_injective (β := fun b : Bool => I × G b) h
    exact congrArg Prod.snd h'⟩

variable [∀ b, Fintype (G b)] (F : Finset A)

def copies (j b : Bool) : Finset I :=
  univ.filter fun i => 0 < (hits (sourcePart clock j b i) F).card

def spent (j b : Bool) : ℕ := ∑ i, (hits (sourcePart clock j b i) F).card

theorem copies_le (j b : Bool) : (copies clock F j b).card ≤ spent clock F j b := by
  rw [copies, card_filter]
  exact sum_le_sum fun _ _ => by split <;> omega

theorem single_source_le (j b : Bool) (i : I) :
    (hits (sourcePart clock j b i) F).card ≤ spent clock F j b :=
  single_le_sum (f := fun i => (hits (sourcePart clock j b i) F).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Partition the actual draw, with no bound on its multiplicity
outside this rectangle. -/
theorem supplied_decomposition :
    (hits clock F).card = spent clock F false false + spent clock F false true +
      (spent clock F true false + spent clock F true true) +
      (localDraw (bodyPart clock) F).card := by
  have h (j b : Bool) : spent clock F j b =
      ∑ i : I, ∑ u : G b, if clock (.inl (j, ⟨b, i, u⟩)) ∈ F then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    rw [hits, card_filter]
    rfl
  rw [hits, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  refine congrArg₂ Nat.add ?_ ?_
  · rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, h]
    omega
  · rw [localDraw, card_filter]
    rfl

def paid (j : Bool) : ℕ := (incomingMasks (bodyPart clock) j F).charge +
  (copies clock F j false).card + (copies clock F j true).card

theorem paid_le :
    paid clock F false + paid clock F true + (sumDrawColumns (bodyPart clock) F).card ≤
      (hits clock F).card := by
  rw [supplied_decomposition]
  unfold paid
  have h := charge_body (bodyPart clock) F
  have a := copies_le clock F false false
  have b := copies_le clock F false true
  have c := copies_le clock F true false
  have d := copies_le clock F true true
  omega

theorem source_le (j b : Bool) (i : I) :
    (hits (sourcePart clock j b i) F).card ≤ (hits clock F).card := by
  refine (single_source_le clock F j b i).trans ?_
  rw [supplied_decomposition]
  cases j <;> cases b <;> omega

end PolynomialFrame

end TwoBlockSumBoundary

end

end FTQCLean.AharonovBenOr

end

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

/-!
## Discharging both prepared banks into the original four histories

A source record can be a coherent sum over different physical positions.
Each term gives the very same scheduled recovery with a bounded number
of affected columns. The span is over matrices acting on all inputs, so
the expansion cannot depend on the unknown encoded state.
-/

section

open AddressedFaultSupport RecoveryFaultSets RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {v : OwnedRecovery.NativeSchedule I p}

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Op" => Matrix W W ℂ

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

noncomputable local instance recoverEnv : Fintype Env := inferInstance

/-- A generator retains the schedule and the two final work records.
No bound on its action is postulated. -/
structure Piece (v : OwnedRecovery.NativeSchedule I p) where
  dx : ExtractionHistory v.ditSchedule p
  tx : TailHistory v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits
  dz : ExtractionHistory v.phaseSchedule p
  tz : TailHistory v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits
  x : OtherPorts I p
  z : OtherPorts I p
  ditReserve : I → ZMod p
  phaseReserve : I → ZMod p

def Piece.masks (m : Piece v) := historyMasks m.dx m.tx m.dz m.tz

def Piece.full (m : Piece v) (c : I → (ZMod p)ˣ) (e t : W) :=
  selectedRecoveryMatrix m.dx m.tx m.dz m.tz c e t m.ditReserve m.phaseReserve
    (earlierRaw m.x) (earlierRaw m.z)

def Piece.op (m : Piece v) (c : I → (ZMod p)ˣ) : Op :=
  (m.full c 0 0).submatrix (fun u => ((m.x, m.z), u)) id

theorem Piece.mul (m : Piece v) (c : I → (ZMod p)ˣ) (e z : W) :
    m.full c 0 0 * QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I) = m.full c e z :=
  selectedRecoveryMatrix_mul_weyl _ _ _ _ _ _ _ _ _ _ _

def blockSpace (v : OwnedRecovery.NativeSchedule I p) (c : I → (ZMod p)ˣ) (n : ℕ) :
    Submodule ℂ Op :=
  Submodule.span ℂ {M | ∃ g : Piece v, g.masks.charge ≤ n ∧ M = g.op c}

/-- Both target banks can be disturbed, with no agreement of the sites
across terms or frames. -/
theorem stitch_delivery (c : I → (ZMod p)ˣ)
    (TX : TailHistory v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits)
    (TZ : TailHistory v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits)
    (k l : Env) (bX bZ : W) {X Z : Matrix In W ℂ} {n a b : ℕ}
    (hX : X ∈ deliverySpace v.ditSchedule v.ditCode a)
    (hZ : Z ∈ deliverySpace v.phaseSchedule v.phaseCode b)
    (h : a + TX.coordinates.card + b + TZ.coordinates.card ≤ n) :
    stitched c (cut bX (evalHistory TX.steps) k X) (cut bZ (evalHistory TZ.steps) l Z) ∈
      blockSpace v c n := by
  obtain ⟨A, hA, rfl⟩ := hX
  obtain ⟨B, hB, rfl⟩ := hZ
  let L := (cut bX (evalHistory TX.steps) k).comp (pre (install (stock v.ditCode)))
  let R := (cut bZ (evalHistory TZ.steps) l).comp (pre (install (stock v.phaseCode)))
  let U := weightedFourierCircuit p c
  change A ∈ (blockSpace v c n).comap ((post (U.adjoint.op * R B * U.op)).comp L)
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨H, hH, rfl⟩
  let K := L (evalHistory H.steps)
  change B ∈ (blockSpace v c n).comap
    ((pre K).comp ((pre U.op).comp ((post U.adjoint.op).comp R)))
  refine (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨J, hJ, rfl⟩
  refine Submodule.subset_span ⟨⟨H, TX, J, TZ, k, l, bX, bZ⟩, ?_, ?_⟩
  · change H.coordinates.card + TX.coordinates.card + J.coordinates.card +
      TZ.coordinates.card ≤ n
    omega
  · exact stitched_eq H TX J TZ c k l bX bZ

/-- Sum over both reserve *amplitudes* inside each Kraus operator.
Even a completely compromised reserve cannot escape the faulty lanes
on correctable input. There is no assumption on a reserve's support. -/
theorem stitch_reserves (c : I → (ZMod p)ˣ)
    (TX : TailHistory v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits)
    (TZ : TailHistory v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits)
    (k l : Env) (rx rz : Source I p) (j : rx.Label) (i : rz.Label)
    {X Z : Matrix In W ℂ} {n a b : ℕ}
    (hX : X ∈ deliverySpace v.ditSchedule v.ditCode a)
    (hZ : Z ∈ deliverySpace v.phaseSchedule v.phaseCode b)
    (h : a + TX.coordinates.card + b + TZ.coordinates.card ≤ n) :
    stitched c (slice k (evalHistory TX.steps * (attach rx).op j * X))
      (slice l (evalHistory TZ.steps * (attach rz).op i * Z)) ∈ blockSpace v c n := by
  rw [attached_slice, attached_slice]
  simp only [stitched, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
  exact stitch_delivery (v := v) c TX TZ k l _ _ hX hZ h

namespace DrawFront

variable {m : RecoveryMasks I} (d : DrawFront v m) (x z : I → Source I p)
  (rx rz : Source I p)

def suppliedDit : KrausFamily W W :=
  reserveHalf rx x ⟨d.X, fun i => evalHistory (d.physical.ditExtract (∅, ()) i).steps⟩
    ⟨d.T, fun i => evalHistory (d.physical.ditTail (∅, ()) i).steps⟩

def suppliedPhase (j : d.X × d.T) : KrausFamily W W :=
  reserveHalf rz z ⟨d.Z, fun i => evalHistory (d.physical.phaseExtract (∅, ()) j i).steps⟩
    ⟨d.V, fun i => evalHistory (d.physical.phaseTail (∅, ()) j i).steps⟩

abbrev SupplyLabel (A B : Type) (x : I → Source I p) (r : Source I p) :=
  ((A × (prepare x).Index) × (B × r.Label)) × Env

def stage (a : SupplyLabel d.X d.T x rx) : d.X × d.T := (a.1.1.1, a.1.2.1)

variable (c : I → (ZMod p)ˣ)

def supplied : KrausFamily W W :=
  ⟨(d.suppliedDit x rx).Index × SupplyLabel d.Z d.V z rz, fun a =>
    (rotated c (d.suppliedPhase z rz (d.stage x rx a.1))).op a.2 *
      (d.suppliedDit x rx).op a.1⟩

theorem supplied_tp : (d.supplied x z rx rz c).IsTP := by
  have hx : (d.suppliedDit x rx).IsTP :=
    reserveHalf_tp rx x (d.physical.ditExtract_complete (∅, ()))
    (d.physical.ditTail_complete (∅, ()))
  have hz (a : (d.suppliedDit x rx).Index) :
      (rotated c (d.suppliedPhase z rz (d.stage x rx a))).IsTP :=
    rotated_tp c (reserveHalf_tp rz z
      (d.physical.phaseExtract_complete (∅, ()) (d.stage x rx a))
      (d.physical.phaseTail_complete (∅, ()) (d.stage x rx a)))
  exact kraus_conditional_gram (K := SupplyLabel d.Z d.V z rz) (d.suppliedDit x rx).op
    (fun a => (rotated c (d.suppliedPhase z rz (d.stage x rx a))).op) hx hz

set_option maxHeartbeats 800000 in
-- Instantiate both source records and the dependent phase history.
/-- Every real Kraus label lies in the charged matrix span. -/
theorem supplied_mem {D E : Finset I} (hx : Quality x v.ditCode D)
    (hz : Quality z v.phaseCode E) (a : (d.supplied x z rx rz c).Index) :
    (d.supplied x z rx rz c).op a ∈ blockSpace v c (m.charge + D.card + E.card) := by
  let i := d.stage x rx a.1
  let j : d.Z × d.V := (a.2.1.1.1, a.2.1.2.1)
  let H := d.physical.ditExtract (∅, ()) i.1
  let T := d.physical.ditTail (∅, ()) i.2
  let J := d.physical.phaseExtract (∅, ()) i j.1
  let V := d.physical.phaseTail (∅, ()) i j.2
  refine stitch_reserves (v := v) c T V a.1.2 a.2.2 rx rz a.1.1.2.2 a.2.1.2.2
    (prepare_delivery x hx a.1.1.1.2 H) (prepare_delivery z hz a.2.1.1.2 J) ?_
  have h : H.coordinates.card + T.coordinates.card + J.coordinates.card +
      V.coordinates.card = m.charge := congrArg RecoveryMasks.charge (d.exactMasks i j)
  omega

end DrawFront

end

end

/-!
## Recovery of entangled blocks with no common support hypothesis

The incoming amplitude can be a coherent sum over different column
sets. The same holds for each of the two independently wired physical
recovery matrices. The output weight depends only on fresh faults.
-/

section

open RecoveryFaultSets JointExtractionFault JointPhaseExtractionFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {R : Type}

local notation "U" => JointExtractionFault.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "Op" => Matrix U U ℂ
local notation "Env" => OtherPorts I p

attribute [-instance] CompiledRecoveryAttachment.otherPortsFintype

noncomputable local instance tierEnv : Fintype Env := inferInstance

/-- Weight bound for an amplitude, distinct from a single known set. -/
def tier (n : ℕ) (ψ : R × W → ℂ) : Submodule ℂ (R × W → ℂ) :=
  ⨆ D : {D : Finset I // D.card ≤ n}, pairSpan D.val ψ

theorem mem_tier {n : ℕ} {D : Finset I} {ψ v : R × W → ℂ}
    (h : D.card ≤ n) (hv : v ∈ pairSpan D ψ) : v ∈ tier n ψ :=
  Submodule.mem_iSup_of_mem (⟨D, h⟩ : {D : Finset I // D.card ≤ n}) hv

theorem tier_ideal (n : ℕ) (ψ : R × W → ℂ) : ψ ∈ tier n ψ :=
  mem_tier (by simp : (∅ : Finset I).card ≤ n) (ideal_mem _ _)

theorem tier_induction {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {ψ v : R × W → ℂ} (hv : v ∈ tier n ψ) (L : (R × W → ℂ) →ₗ[ℂ] V)
    (M : Submodule ℂ V) (h : ∀ D : Finset I, D.card ≤ n →
      ∀ u ∈ pairSpan D ψ, L u ∈ M) : L v ∈ M := by
  change v ∈ M.comap L
  have hsub : tier n ψ ≤ M.comap L := by
    unfold tier
    refine iSup_le ?_
    intro D u hu
    exact h _ D.property u hu
  exact hsub hv

def coupled (A B : Op) : Matrix W W ℂ := Matrix.of fun y x =>
  A (fun i => y (none, i)) (fun i => x (none, i)) *
    B (fun i => y (some (), i)) (fun i => x (some (), i))

def together (A B : KrausFamily U U) : KrausFamily W W :=
  ⟨A.Index × B.Index, fun a => coupled (A.op a.1) (B.op a.2)⟩

private def extra (A : Op) : Matrix (Unit × U) U ℂ := A.submatrix Prod.snd id

private theorem extra_gram (A : Op) : (extra A)ᴴ * extra A = Aᴴ * A := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

theorem together_tp {A B : KrausFamily U U} (hA : A.IsTP) (hB : B.IsTP) :
    (together A B).IsTP := by
  have ha : ∑ i, (extra (A.op i))ᴴ * extra (A.op i) = 1 := by
    simp_rw [extra_gram]
    exact hA
  have hb : ∑ i, (extra (B.op i))ᴴ * extra (B.op i) = 1 := by
    simp_rw [extra_gram]
    exact hB
  have h := pairRecoveryOperator_complete _ _ ha hb
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] at h
  change ∑ a : A.Index × B.Index, (coupled (A.op a.1) (B.op a.2))ᴴ *
    coupled (A.op a.1) (B.op a.2) = 1
  rw [Fintype.sum_prod_type]
  exact h

def coupledLeft (B : Op) : Op →ₗ[ℂ] Matrix W W ℂ where
  toFun A := coupled A B
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; exact mul_assoc _ _ _

def coupledRight (A : Op) : Op →ₗ[ℂ] Matrix W W ℂ where
  toFun B := coupled A B
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' _ _ := by ext; exact mul_left_comm _ _ _

def actOn (v : R × W → ℂ) : Matrix W W ℂ →ₗ[ℂ] (R × W → ℂ) where
  toFun M := onPair M v
  map_add' _ _ := by
    funext y
    exact congrFun (Matrix.add_mulVec _ _ _) y.2
  map_smul' _ _ := by
    funext y
    exact congrFun (Matrix.smul_mulVec _ _ _) y.2

namespace PolynomialFrame

variable (f : PolynomialFrame I p) {w : Waits I p}

theorem pieceFits {j : Bool} (k : Piece (f.schedule w j)) {D : Finset I}
    (hd : D.card ≤ f.budget) (hk : k.masks.charge ≤ f.budget) :
    k.masks.InputFits D (2 * f.budget) (2 * f.budget) := by
  have hm := k.masks.terminal_le_charge.trans hk
  have h (E : Finset I) (he : E ⊆ k.masks.terminal) : (D ∪ E).card ≤ 2 * f.budget :=
    (card_union_le _ _).trans ((Nat.add_le_add hd ((card_le_card he).trans hm)).trans
      (by omega))
  exact ⟨h _ k.masks.ditExtract_subset_terminal, h _ k.masks.beforePhaseTail_subset_terminal⟩

theorem pieceResponse {j : Bool} (k : Piece (f.schedule w j)) {D : Finset I}
    (hd : D.card ≤ f.budget) (hk : k.masks.charge ≤ f.budget)
    (e z : U) (he : wordSupport e ⊆ D) (hz : wordSupport z ⊆ D) :
    Nonempty (LocalResponse (ZMod p) (Env × Env)
      (SupportedLabels (p := p) k.masks.terminal) k.masks.terminal
      (polynomialLabelKet f.points f.nz f.degree) (k.full f.weights e z)) := by
  have hf := f.pieceFits k hd hk
  exact selectedRecovery_localResponse k.dx k.tx k.dz k.tz f.weights e z
    k.ditReserve k.phaseReserve
    (earlierRaw k.x) (earlierRaw k.z) (hf.ditBudget he) f.dit_dist
    (hf.phaseBudget_le hz) f.phase_dist _ f.dit_support f.phase_support

set_option maxHeartbeats 800000 in
-- Simultaneous amplitude calculation for both sides on a fixed incoming support.
theorem piece_pair (a : Piece (f.schedule w false)) (b : Piece (f.schedule w true))
    {D : Finset I} (hd : D.card ≤ f.budget)
    (ha : a.masks.charge ≤ f.budget) (hb : b.masks.charge ≤ f.budget)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D (f.code ψ)) :
    onPair (coupled (a.op f.weights) (b.op f.weights)) u ∈
      pairSpan (a.masks.terminal ∪ b.masks.terminal) (f.code ψ) := by
  let L := a.full f.weights 0 0
  let N := b.full f.weights 0 0
  let v : (R × Unit) × W → ℂ := fun y => u (y.1.1, y.2)
  have hv : RecordedPairSpan D (f.code ψ) v := fun _ => hu
  have hre : RecordedPairSpan (a.masks.terminal ∪ b.masks.terminal) (f.code ψ)
      (appendPairRecovery L N v) := by
    apply appendPairRecovery_recordedSpan _ _ hv
    apply applyLocalPair_spanGenerator
    intro x z y t hx hz hy ht
    dsimp only [L, N]
    rw [Piece.mul, Piece.mul]
    exact pairedSpan_of_ownedResponses f.points f.nz f.degree
      (f.pieceResponse a hd ha x z hx hz) (f.pieceResponse b hd hb y t hy ht) ψ
  have he : onPair (coupled (a.op f.weights) (b.op f.weights)) u =
      fun y => appendPairRecovery L N v ((y.1, ((), (a.x, a.z), (b.x, b.z))), y.2) := by
    funext y
    exact pairRecoveryOperator_onPair L N (a.x, a.z) (b.x, b.z) u y.1 y.2
  rw [he]
  exact hre ((), (a.x, a.z), (b.x, b.z))

/-- The two coherent expansions need not share a support or depend
on the incoming amplitude in any way. -/
theorem coupled_tier {A B : Op} {a b : ℕ}
    (hA : A ∈ blockSpace (f.schedule w false) f.weights a)
    (hB : B ∈ blockSpace (f.schedule w true) f.weights b)
    (hab : a + b ≤ f.budget) (ψ : R × Q → ℂ) {u : R × W → ℂ}
    (hu : u ∈ tier f.budget (f.code ψ)) :
    onPair (coupled A B) u ∈ tier (a + b) (f.code ψ) := by
  apply tier_induction hu
  intro D hd v hv
  let M := tier (a + b) (f.code ψ)
  change A ∈ M.comap ((actOn v).comp (coupledLeft B))
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨g, hg, rfl⟩
  change B ∈ M.comap ((actOn v).comp (coupledRight (g.op f.weights)))
  refine (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨k, hk, rfl⟩
  have h := f.piece_pair g k hd (by omega) (by omega) ψ hv
  exact mem_tier ((card_union_le _ _).trans (Nat.add_le_add
    (g.masks.terminal_le_charge.trans hg) (k.masks.terminal_le_charge.trans hk))) h

end PolynomialFrame

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

/-!
## A leading-correction rectangle with its own target factories

One local device has a clean operation, a channel at each single faulty
source occurrence and an arbitrary multi-fault continuation. The local
contract concerns freshly prepared resources only. It mentions no
encoded input, logical action, subsequent extraction or output.
-/

namespace FTQCLean.AharonovBenOr

open RecoveryFaultSets PreparedFactory

noncomputable section

/-- Operations at the source boundary. The last field allows an
adversarial complete resource if two operations of this source fail. -/
structure SourceTable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
    (C : LinearCode (ZMod p) I) (G : Type) where
  clean : Source I p
  single : G → Source I p
  multiple : Finset G → Source I p
  ideal : ∀ a, ∃ c : ℂ, clean.ket a = c • syndromeTarget C.toAddSubgroup
  support : ∀ i a, SelectedSupport p (syndromeTarget C.toAddSubgroup) ((single i).ket a)

namespace SourceTable

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {G : Type}
  {C : LinearCode (ZMod p) I} (d : SourceTable C G)

def select (S : Finset G) : Source I p :=
  if h : S.Nonempty then
    if S.card = 1 then d.single h.choose else d.multiple S
  else d.clean

theorem select_clean {S : Finset G} (h : ¬ 0 < S.card) :
    d.select S = d.clean := by simp [select, ← card_pos, h]

theorem select_support {S : Finset G} (h : 0 < S.card) (hu : S.card ≤ 1) :
    ∀ a, SelectedSupport p (syndromeTarget C.toAddSubgroup) ((d.select S).ket a) := by
  rw [select, dite_eq_left (card_pos.mp h), ite_eq_left (show S.card = 1 by omega)]
  exact d.support _

theorem select_one (g : G) : d.select {g} = d.single g := by
  have hn := singleton_nonempty g
  rw [select, dite_eq_left hn, ite_eq_left (card_singleton g), mem_singleton.mp hn.choose_spec]

end SourceTable

namespace TwoBlockSumBoundary.PolynomialFrame

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type}
  {A : Type} [DecidableEq A] {R : Type}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

def targetCode (b : Bool) : LinearCode (ZMod p) I :=
  reedSolomon f.points ((if b then 2 * f.degree else f.degree) + 1)

/-- One separate table for each block, frame and physical copy. -/
structure Workshop (w : Waits I p) (G : Bool → Type) where
  sources : Bool → (b : Bool) → I → SourceTable (f.targetCode b) (G b)
  reserves : Bool → Bool → Source I p
  rest : f.Devices w

variable [∀ b, Fintype (G b)] (c : f.SuppliedClock w G ↪ A) (F : Finset A)
  (d : f.Workshop w G)

def ready (j b : Bool) (i : I) : Source I p :=
  (d.sources j b i).select (hits (sourcePart c j b i) F)

def NoDouble : Prop := ∀ j b i, (hits (sourcePart c j b i) F).card ≤ 1

theorem ready_quality (h : f.NoDouble c F) (j b : Bool) :
    Quality (f.ready c F d j b) (f.targetCode b) (copies c F j b) := by
  constructor
  · intro i hi
    have hh : ¬ 0 < (hits (sourcePart c j b i) F).card :=
      fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
    rw [ready, SourceTable.select_clean _ hh]
    exact (d.sources j b i).ideal
  · intro i hi
    exact (d.sources j b i).select_support (mem_filter.mp hi).2 (h j b i)

def preparedFront (j : Bool) :=
  (f.front (bodyPart c) F d.rest j).supplied (f.ready c F d j false)
    (f.ready c F d j true) (d.reserves j false) (d.reserves j true) f.weights

theorem preparedFront_tp (j : Bool) : (f.preparedFront c F d j).IsTP :=
  DrawFront.supplied_tp _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
-- Reduce both dependent target codes at the hardware-selected frame.
theorem preparedFront_mem (h : f.NoDouble c F) (j : Bool)
    (a : (f.preparedFront c F d j).Index) :
    (f.preparedFront c F d j).op a ∈
      blockSpace (f.schedule w j) f.weights (paid c F j) :=
  DrawFront.supplied_mem (f.front (bodyPart c) F d.rest j) _ _ _ _ _
    (f.ready_quality c F d h j false)
    (f.ready_quality c F d h j true) a

/-- The issued physical circuit, including its initial resource
states and both final work records, before the next fault window. -/
def issued : KrausFamily W W :=
  let P := f.transversal (bodyPart c) F d.rest
  (KrausFamily.mk P.Outcome P.operator).comp
    (together (f.preparedFront c F d false) (f.preparedFront c F d true))

theorem issued_tp : (f.issued c F d).IsTP :=
  KrausFamily.IsTP.comp (f.transversal (bodyPart c) F d.rest).operator_complete
    (together_tp (f.preparedFront_tp c F d false) (f.preparedFront_tp c F d true))

/-- The fresh degree equals the actual number of marked occurrences
in this rectangle, even if the input already had full incoming weight. -/
theorem issued_tier [Finite R] (a : (f.issued c F d).Index)
    (hh : (hits c F).card ≤ f.budget) (h : f.NoDouble c F)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ tier f.budget (f.code ψ)) :
    onPair ((f.issued c F d).op a) u ∈
      tier (hits c F).card (f.code (sumLabels ψ)) := by
  let P := f.transversal (bodyPart c) F d.rest
  have hc : nativeSUMColumns P = sumDrawColumns (bodyPart c) F :=
    native_columns_from_pairedClock _ F P (d.rest.gate.marked _ _)
  have he := paid_le c F
  have hdeg : paid c F false + paid c F true ≤ f.budget := by omega
  have hv := f.coupled_tier (f.preparedFront_mem c F d h false a.2.1)
    (f.preparedFront_mem c F d h true a.2.2) hdeg ψ hu
  let K := together (f.preparedFront c F d false) (f.preparedFront c F d true)
  change onPair (P.operator a.1 * K.op a.2) u ∈ _
  rw [onPair_mul]
  apply tier_induction hv
  intro D hd v hv'
  have hs := nativeSUM_encoded_mem P (fullSchedule I).order_nodup (fullSchedule I).all_lanes
    f.points f.nz f.degree D ψ hv' a.1
  apply mem_tier _ hs
  rw [hc]
  exact (card_union_le _ _).trans ((Nat.add_le_add hd le_rfl).trans he)

end TwoBlockSumBoundary.PolynomialFrame

end

end FTQCLean.AharonovBenOr

namespace FTQCLean.AharonovBenOr.NativeSource

/-!
## Physical Fourier rotation of a freshly verified resource

An arbitrary complete one-dit replacement at the selected coordinate
is compiled into the full tensor layer. All other coordinates undergo
their intended weighted Fourier gates and the factory label stays live.
-/

section

open FTQCLean.CircuitGram
open RecoveryFaultSets RecoveryFaultLocations RecoveryVerifiedTarget PreparedFactory

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Small" => Matrix D D ℂ
local notation "Big" => Matrix W W ℂ

def proceed (s : Source I p) (L : KrausFamily W W) (h : L.IsTP) : Source I p where
  Label := s.Label × L.Index
  ket a := L.op a.2 *ᵥ s.ket a.1
  gram := by
    rw [Fintype.sum_prod_type, ← s.gram]
    exact sum_congr rfl fun a _ => kraus_pair_sum L.op h (s.ket a) (s.ket a)

def rotate (c : I → (ZMod p)ˣ) (s : Source I p) : Source I p where
  Label := s.Label
  ket a := (weightedFourierCircuit p c).op *ᵥ s.ket a
  gram := by
    rw [← s.gram]
    exact sum_congr rfl fun a _ => dotProduct_unitary_mulVec _
      (Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup)
      (s.ket a) (s.ket a)

def place (i : I) : Small →+* Big where
  toFun := ManyBody.placeAt (X := fun _ : I => ZMod p) i
  map_zero' := by ext; simp [ManyBody.placeAt_apply]
  map_one' := ManyBody.placeAt_one (X := fun _ : I => ZMod p) i
  map_add' K L := ManyBody.placeAt_add (X := fun _ : I => ZMod p) i K L
  map_mul' K L := ManyBody.placeAt_mul (X := fun _ : I => ZMod p) i K L

theorem place_star (i : I) (K : Small) : place i Kᴴ = (place i K)ᴴ :=
  ManyBody.placeAt_conjTranspose (X := fun _ : I => ZMod p) i K

theorem place_gram (i : I) (K : KrausFamily D D) (h : K.IsTP) :
    ∑ a, (place i (K.op a))ᴴ * place i (K.op a) = 1 :=
  placeFamily_isTP (place i) (place_star i) h

def layer (c : I → (ZMod p)ˣ) (i : I) (K : KrausFamily D D) : KrausFamily W W :=
  ⟨K.Index, fun a => fourierReplacement .forward c i (K.op a)⟩

set_option maxHeartbeats 800000 in
-- Elaboration involves both tensor and single-site embeddings of the same operator.
theorem layer_tp (c : I → (ZMod p)ˣ) (i : I) {K : KrausFamily D D}
    (h : K.IsTP) : (layer c i K).IsTP := by
  let U := (weightedFourierCircuit p c).op
  let V := (FourierDirection.forward.factor (c i))ᴴ
  have hU : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
  have hV : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (FourierDirection.factor_unitary .forward (c i))
  have hh : (place i V)ᴴ * place i V = 1 := by
    rw [← place_star, ← map_mul, hV, map_one]
  let L := place i V * U
  have hL : Lᴴ * L = 1 := by
    unfold L
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (place i V)ᴴ, hh, Matrix.one_mul, hU]
  have he (a : K.Index) : (layer c i K).op a = place i (K.op a) * L := by
    change fourierReplacement .forward c i (K.op a) = _
    rw [fourierReplacement_post, fourierLayer_forward]
    change place i (K.op a * V) * U = place i (K.op a) * (place i V * U)
    rw [map_mul, Matrix.mul_assoc]
  change ∑ a : K.Index, ((layer c i K).op a)ᴴ * (layer c i K).op a = 1
  calc
    _ = Lᴴ * (∑ a, (place i (K.op a))ᴴ * place i (K.op a)) * L := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [he, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [place_gram i K h, Matrix.mul_one, hL]

def badRotation (c : I → (ZMod p)ˣ) (s : Source I p) (i : I)
    (K : KrausFamily D D) (h : K.IsTP) : Source I p := proceed s (layer c i K) (layer_tp c i h)

theorem rotation_support (c : I → (ZMod p)ˣ) (s : Source I p) (i : I)
    (K : KrausFamily D D) (h : K.IsTP) {u : W → ℂ}
    (hs : ∀ a, ∃ t : ℂ, (rotate c s).ket a = t • u) :
    ∀ a, SelectedSupport p u ((badRotation c s i K h).ket a) := by
  rintro ⟨a, j⟩
  obtain ⟨t, ht⟩ := hs a
  exact faulty_rotation_of_clean p c i (K.op j) t ht

end

end

/-!
## A finite alphabet of physical source faults for both frames

The first five blocks have one birth per site. The seed embedding
determines which of them are coefficient ports. Every private copy,
the two compiler workspaces and the selection scratch are distinct.
The selection operations, final idles, flag detections and target
rotations follow these allocations. Other factory gates are ideal in
this particular alphabet.
-/

section

open PreparedFactory RecoveryFaultSets FactoryInitialization
open FactorySelectionCoverage (SelectionTick gates)
open ElementaryReplacement (coordinates)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p

abbrev Birth (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] :=
  (Fin 5 × I) ⊕ (I × I) ⊕ (I × WorkspaceSite I p) ⊕ (I × (Bool × I)) ⊕
    (I × WorkspaceSite (Bool × I) p) ⊕ I

def allocation (e : Fin k ↪ I) : Birth I p → Initializer p e
  | .inl (b, i) => open _root_.Classical in
    if h : i ∈ Set.range e then .seed (blockResource b) h.choose
    else .nonseed (blockResource b) i h
  | .inr (.inl (i, j)) => .preliminaryCopy i j
  | .inr (.inr (.inl (i, j))) => .preliminaryWorkspace i j
  | .inr (.inr (.inr (.inl (i, j)))) => .finalCopy i j
  | .inr (.inr (.inr (.inr (.inl (i, j))))) => .finalWorkspace i j
  | .inr (.inr (.inr (.inr (.inr i)))) => .scratch i

def address (e : Fin k ↪ I) : Initializer p e → Birth I p
  | .seed b j => .inl (resourceBlock b, e j)
  | .nonseed b i _ => .inl (resourceBlock b, i)
  | .preliminaryCopy i j => .inr (.inl (i, j))
  | .preliminaryWorkspace i j => .inr (.inr (.inl (i, j)))
  | .finalCopy i j => .inr (.inr (.inr (.inl (i, j))))
  | .finalWorkspace i j => .inr (.inr (.inr (.inr (.inl (i, j)))))
  | .scratch i => .inr (.inr (.inr (.inr (.inr i))))

private theorem resource_inverse (b : SourceResource ⊕ ProbeResource) :
    blockResource (resourceBlock b) = b := by
  rcases b with b | b <;> cases b <;> rfl

/-- No padded or duplicated initializer address. -/
def births (e : Fin k ↪ I) : Birth I p ≃ Initializer p e where
  toFun := allocation e
  invFun := address e
  left_inv := by
    rintro (⟨b, i⟩ | (⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _⟩ | _))))) <;> try rfl
    by_cases h : i ∈ Set.range e
    · rw [allocation, dite_eq_left h, address, resourceBlock_blockResource, h.choose_spec]
    · rw [allocation, dite_eq_right h, address, resourceBlock_blockResource]
  right_inv := by
    intro l
    cases l with
    | seed b j =>
      have h : e j ∈ Set.range e := ⟨j, rfl⟩
      rw [address, allocation, dite_eq_left h, resource_inverse, e.injective h.choose_spec]
    | nonseed b i hi => rw [address, allocation, dite_eq_right hi, resource_inverse]
    | _ => rfl

abbrev Terminal (I : Type) [Fintype I] := Bool × Fin (coordinates I).length

def terminalTick : Terminal I → FactoryTerminalClock.Tick I
  | (false, i) => .selectedIdle i
  | (true, i) => .flagReadout i

abbrev Port (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :=
  Birth I p ⊕ SelectionTick (I := I) p ⊕ Terminal I ⊕ I

/-- Raw preparations, Kraus matrices and explicit local completeness.
There is no code preservation or verification condition on the devices. -/
structure Parts (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  init : Birth I p → KrausFamily PUnit (ZMod p)
  init_tp : ∀ l, (init l).IsTP
  select : Replacements (gates (I := I) p)
  detector : Terminal I → KrausFamily (ZMod p) (ZMod p)
  detector_tp : ∀ l, (detector l).IsTP
  rotation : I → KrausFamily (ZMod p) (ZMod p)
  rotation_tp : ∀ i, (rotation i).IsTP
  damaged : Finset (Port I p) → Source I p

def Parts.atSwap (d : Parts I p) (i : SelectionTick (I := I) p) :
    KrausFamily (ElementarySwap.Basis I p) (ElementarySwap.Basis I p) :=
  ⟨d.select.label i, d.select.op i⟩

theorem Parts.atSwap_tp (d : Parts I p) (i : SelectionTick (I := I) p) :
    (d.atSwap i).IsTP := d.select.complete i

end

end

/-!
## Native complementary factory columns as complete syndrome sources

We retain the hidden environment, flag and discarded registers in the
preparation label. The unit input is the fresh source boundary, separate
from the live data. All seven classes of births, the elementary
conditional selection schedule, selected-word idles and flag readout
ports use actual declared local replacement families.
-/

section

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "Grid" => ElementarySwap.Basis I p
local notation "Sys" => fun _ : ElementarySwap.Site I => ZMod p

variable {R : Type} [Fintype R] [DecidableEq R] (a : R)

/-- Turn the true recorded terminal instrument into its preparation
columns. The total mass follows from its Gram matrix. -/
def columns (K : KrausFamily R (W × R)) (h : K.IsTP) : Source I p where
  Label := K.Index × R
  ket i x := K.op i.1 (x, i.2) a
  gram := by
    have he := congrArg (fun M : Matrix R R ℂ => M a a)
      (show ∑ i, (K.op i)ᴴ * K.op i = 1 from h)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq] at he ⊢
    rw [← he]
    exact sum_congr rfl fun _ _ => sum_comm

local notation "Ref" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance hereRef : Fintype Ref := inferInstance
local instance hereLive : Fintype (PairedReplacement.Live Ref I p) := inferInstance
local instance hereBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance hereOutput : Fintype (PairedReplacement.Output Ref I p) := inferInstance
local instance hereWork : Fintype Work := inferInstance
local instance hereEq : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

/-- Actual noise-free complementary factory with terminal flag measurements. -/
def fresh : Source I p :=
  let M := RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e
  columns a (terminal (R := R) p (KrausFamily.single M))
    (terminal_isTP (R := R) p (KrausFamily.single M) (by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact cleanBeforeReadout_isometry (R := R) p α ha h₀ e))

-- Identify the concrete columns at the native spectator configuration.
theorem fresh_ideal (hk : k < Fintype.card I) (i : (fresh a α ha h₀ e).Label) :
    ∃ c : ℂ, (fresh a α ha h₀ e).ket i =
      c • syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  rcases i with ⟨⟨⟨t, b⟩, j⟩, r⟩
  let M := RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e
  have he : (fun x => (terminal (R := R) p (KrausFamily.single M)).op ⟨⟨t, b⟩, j⟩ (x, r) a) =
      FactoryOutputRecovery.branchSlice p
        (RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e)
        (Pi.single a 1) (sliceRecord p b r j) := by
    funext x
    rw [terminal_entry]
    simp only [FactoryOutputRecovery.branchSlice, Matrix.mulVec_single_one]
    rfl
  change ∃ c : ℂ, (fun x => (terminal (R := R) p (KrausFamily.single M)).op
    ⟨⟨t, b⟩, j⟩ (x, r) a) = _
  rw [he]
  exact RecoveryComplementaryFactory.clean_selectedScalar p α ha h₀ e hk _ _

def birth (l : Initializer p e) (K : KrausFamily PUnit (ZMod p)) (h : K.IsTP) : Source I p :=
  let P := FactoryInitializerInstrument.initializerPrefix (R := R) p α ha h₀ e l K
  columns a (terminal p P) (terminal_isTP p P
    (FactoryInitializerInstrument.prefix_isTP (R := R) p α ha h₀ e l h))

theorem birth_support (hp : 1 ≤ k) (hk : k < Fintype.card I)
    (l : Initializer p e) (K : KrausFamily PUnit (ZMod p)) (h : K.IsTP)
    (i : (birth a α ha h₀ e l K h).Label) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      ((birth a α ha h₀ e l K h).ket i) :=
  FactoryInitializerInstrument.slice_support (R := R) p α ha h₀ e hp hk l K i.1 a i.2

def swap (q : SelectionTick (I := I) p) (K : KrausFamily Grid Grid) (h : K.IsTP) :
    Source I p :=
  let P := FactorySelectionInstrument.selectionPrefix (R := R) p α ha h₀ e q K
  columns a (terminal p P) (terminal_isTP p P
    (FactorySelectionInstrument.selectionPrefix_isTP (R := R) p α ha h₀ e q h))

theorem swap_support (hk : k < Fintype.card I)
    (q : SelectionTick (I := I) p) (K : KrausFamily Grid Grid) (h : K.IsTP)
    (hl : ∀ i, K.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[q.val].ports)
    (i : (swap a α ha h₀ e q K h).Label) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      ((swap a α ha h₀ e q K h).ket i) :=
  FactorySelectionInstrument.slice_support (R := R) p α ha h₀ e hk q K hl i.1 a i.2

def last (q : FactoryTerminalClock.Tick I) (K : KrausFamily (ZMod p) (ZMod p)) (h : K.IsTP) :
    Source I p :=
  let P := terminalFaultPrefix (R := R) p α ha h₀ e q K
  columns a (terminal (R := R) p P)
    (terminalFault_isTP (R := R) p α ha h₀ e q h)

theorem last_support (hk : k < Fintype.card I)
    (q : FactoryTerminalClock.Tick I) (K : KrausFamily (ZMod p) (ZMod p)) (h : K.IsTP)
    (i : (last a α ha h₀ e q K h).Label) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      ((last a α ha h₀ e q K h).ket i) := by
  apply terminal_slice_support (R := R) p α h₀ k
    (terminalFaultPrefix (R := R) p α ha h₀ e q K) _ i.1 a i.2
  intro j ψ t
  rw [funext (terminalFaultPrefix_eq (R := R) p α ha h₀ e q K j)]
  exact RecoveryComplementaryFactory.terminal_support p α ha h₀ e hk q (K.op j) ψ t

end

end

end FTQCLean.AharonovBenOr.NativeSource

end
