/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.TerminalRecovery
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NativeRecoveryLedger

/-!
# Native stochastic instrument at the two-block SUM

The Kraus outcomes normalize at each fixed original draw. In
particular, no relative probabilities are assigned to individual
Weyl contributions of one physical outcome.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RepeatedExtraction RecoveryFaultSets
open FTQCLean.AharonovBenOr.NativeKrausPattern (selected mem_selected)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

/-- Turn an actual conditional native SUM outcome into a history on
the same physical clock. The resulting gate list is not an idealized
subsequence, even at unmarked locations. -/
def nativeSUMHistory {order : List I} {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K) (u : P.Outcome) : History order p :=
  ⟨P.steps u, P.steps_schedule u⟩

/-- Both addressed ports belong to exactly the coordinate visited
by this native gate. This lemma also holds for repeated visits. -/
theorem addressedSUM_portColumn (order : List I) (i : ℕ)
    (hi : i < (addressedSUM (p := p) order).length) :
    ∃ hj : i < order.length,
      ((addressedSUM (p := p) order)[i]).ports.image Prod.snd = {order[i]} := by
  have hh : addressedSUM (p := p) order =
      order.map (fun x => FeedbackGate.addressed (coordinateGate (p := p) x)) := by
    simp [addressedSUM, visits, addressedExtraction, extractionSchedule, coordinateGate,
      List.map_map, Function.comp_def]
  have hj : i < order.length := by simpa only [hh, List.length_map] using hi
  refine ⟨hj, ?_⟩
  have hgate : (addressedSUM (p := p) order)[i] =
      FeedbackGate.addressed (coordinateGate (p := p) order[i]) :=
    (List.getElem_of_eq hh hi).trans (List.getElem_map _)
  rw [hgate]
  change ({(none, order[i]), (some (), order[i])} : Finset (Wire I)).image Prod.snd = _
  simp

/-- The conservative footprint does not depend on the conditional
Kraus outcome, including an outcome with zero probability. -/
def nativeSUMColumns {order : List I} {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K) : Finset I :=
  (selected P.marked).biUnion fun i => (addressedSUM (p := p) order)[i].ports.image Prod.snd

theorem nativeSUMHistory_columns {order : List I}
    {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K) (u : P.Outcome) :
    (nativeSUMHistory P u).faultColumns = nativeSUMColumns P :=
  P.projectedFaultPorts_eq u Prod.snd

/-- Restrict the original global draw to the native SUM clock.
An earlier recovery may use the same draw with its own clock
embedding; no resampling at the SUM is required. -/
theorem nativeSUMColumns_of_draw {L : Type} [DecidableEq L] {order : List I}
    {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K)
    (tag : Fin (addressedSUM (p := p) order).length ↪ L) (draw : Finset L)
    (hmark : ∀ i, P.marked i = true ↔ tag i ∈ draw) :
    nativeSUMColumns P =
      draw.biUnion (fun a =>
        (selected (fun i => decide (tag i = a))).biUnion
          fun i => (addressedSUM (p := p) order)[i].ports.image Prod.snd) := by
  classical
  ext d
  simp only [nativeSUMColumns, mem_biUnion, mem_selected, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hdi⟩
    exact ⟨tag i, (hmark i).mp hi, i, rfl, hdi⟩
  · rintro ⟨a, ha, i, rfl, hdi⟩
    exact ⟨i, (hmark i).mpr ha, hdi⟩

private theorem sum_mulVec_cross_gram {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (M : J → Matrix B A ℂ) (v w : A → ℂ) :
    (∑ j, star ((M j).mulVec v) ⬝ᵥ (M j).mulVec w) =
      star v ⬝ᵥ (∑ j, (M j)ᴴ * M j).mulVec w := by
  calc
    _ = ∑ j, star v ⬝ᵥ ((M j)ᴴ * M j).mulVec w := by
      apply sum_congr rfl
      intro j _
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
    _ = _ := by simp only [Matrix.sum_mulVec, dotProduct_sum]

/-- A trace-preserving matrix family preserves inner products after
summing complete outcomes. This remains true for two distinct input
kets; no assumption of orthogonality or separability is used. -/
theorem sum_mulVec_cross {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]
    (M : J → Matrix B A ℂ) (hM : ∑ j, (M j)ᴴ * M j = 1) (v w : A → ℂ) :
    (∑ j, star ((M j).mulVec v) ⬝ᵥ (M j).mulVec w) = star v ⬝ᵥ w := by
  rw [sum_mulVec_cross_gram, hM, one_mulVec]

/-- A verified cross-pairing identity for a complete one-block
circuit can be used as its rectangular Gram certificate. -/
theorem gram_one_of_sum_mulVec_cross {A B J : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]
    (M : J → Matrix B A ℂ)
    (h : ∀ v w : A → ℂ,
      (∑ j, star ((M j).mulVec v) ⬝ᵥ (M j).mulVec w) = star v ⬝ᵥ w) :
    (∑ j, (M j)ᴴ * M j) = 1 := by
  ext a b
  have hh := h (Pi.single a 1) (Pi.single b 1)
  rw [sum_mulVec_cross_gram] at hh
  simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hh

theorem sum_onPair_jointPair {R J : Type} [Fintype R] [Fintype J]
    (M : J → Matrix W W ℂ) (hM : ∑ j, (M j)ᴴ * M j = 1) (v w : R × W → ℂ) :
    (∑ j, jointPair (onPair (M j) v) (onPair (M j) w)) = jointPair v w := by
  unfold jointPair
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  exact sum_mulVec_cross M hM (fun x => v (r, x)) (fun x => w (r, x))

/-- The two incoming instruments compose on a fixed draw, even when
their input is entangled. This is a statement about complete
conditional families, not a product law for the draws. -/
theorem sum_localPair_cross {R S T J L : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype L]
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (ψ φ : R × W → ℂ) (r r' : R) :
    (∑ j, ∑ l, ∑ su : S × U, ∑ tv : T × U,
      star (applyLocalPair (M j) (N l) ψ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
        applyLocalPair (M j) (N l) φ ((r', (su.1, tv.1)), wireWords su.2 tv.2)) =
      ∑ u : U, ∑ v : U, star (ψ (r, wireWords u v)) * φ (r', wireWords u v) := by
  simp_rw [applyLocalPair_targetAfterControl]
  have h (j : J) (su : S × U) :=
    sum_mulVec_cross N hN
      (fun y => (M j).mulVec (fun x => ψ (r, wireWords x y)) su)
      (fun y => (M j).mulVec (fun x => φ (r', wireWords x y)) su)
  have he (j : J) :
      (∑ l, ∑ su : S × U, ∑ tv : T × U,
        star ((N l).mulVec (fun y => (M j).mulVec (fun x => ψ (r, wireWords x y)) su) tv) *
          (N l).mulVec (fun y => (M j).mulVec (fun x => φ (r', wireWords x y)) su) tv) =
      ∑ su : S × U, ∑ y : U, star ((M j).mulVec (fun x => ψ (r, wireWords x y)) su) *
        (M j).mulVec (fun x => φ (r', wireWords x y)) su := by
    rw [sum_comm]
    exact sum_congr rfl fun su _ => h j su
  simp_rw [he]
  have hm (j : J) :
      (∑ su : S × U, ∑ y : U, star ((M j).mulVec (fun x => ψ (r, wireWords x y)) su) *
        (M j).mulVec (fun x => φ (r', wireWords x y)) su) =
      ∑ y : U, ∑ su : S × U, star ((M j).mulVec (fun x => ψ (r, wireWords x y)) su) *
        (M j).mulVec (fun x => φ (r', wireWords x y)) su := sum_comm
  simp_rw [hm]
  rw [sum_comm]
  exact (sum_congr rfl fun y _ => sum_mulVec_cross M hM (fun x => ψ (r, wireWords x y))
    (fun x => φ (r', wireWords x y))).trans sum_comm

theorem nativeSUM_jointPair {R : Type} [Fintype R] {order : List I}
    {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K) (v w : R × W → ℂ) :
    (∑ u : P.Outcome, jointPair (onPair (P.operator u) v) (onPair (P.operator u) w)) =
      jointPair v w :=
  sum_onPair_jointPair P.operator P.operator_complete v w

/-- The same original footprint bound certifies every physical SUM
outcome on a known incoming recorded span. The sum gate itself may
have arbitrary joint two-port replacement Kraus operators. -/
theorem nativeSUM_recordedSpan {R F : Type} {order : List I}
    {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K)
    (D : Finset I) (ψ : R × W → ℂ) {v : (R × F) × W → ℂ}
    (hv : RecordedPairSpan D ψ v) (u : P.Outcome) :
    RecordedPairSpan (D ∪ nativeSUMColumns P) (onPair (eval (addressedSUM (p := p) order)) ψ)
      (onPair (P.operator u) v) := by
  have h := history_recordedHandoff (nativeSUMHistory P u) D ψ v hv
  rwa [nativeSUMHistory_columns] at h

/-- The synchronized ensemble is over original draws. Conditional
kraus labels may depend on the draw, and the incoming pair can
already carry its weight or earlier correlated record. -/
theorem nativeSUM_event {R L : Type} [Fintype R] {order : List I}
    {K : Fin (addressedSUM (p := p) order).length → Type} [∀ i, Fintype (K i)]
    (events : Finset L) (weight : L → ℂ)
    (P : L → FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (v w : L → R × W → ℂ) :
    (∑ a ∈ events, weight a * ∑ u : (P a).Outcome,
      jointPair (onPair ((P a).operator u) (v a)) (onPair ((P a).operator u) (w a))) =
      ∑ a ∈ events, weight a * jointPair (v a) (w a) := by
  simp only [nativeSUM_jointPair]


local notation "Env" => JointPhaseExtractionFault.OtherPorts I p
noncomputable local instance sumEnvFintype : Fintype Env := inferInstance
noncomputable local instance sumDoubleEnvFintype : Fintype (Env × Env) := inferInstance

section NativeInputs

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations RecoveryLaneFault

variable {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
  {waitsX waitsZ : List (PrivateReports.Site I p)}

/-- Attach the actual two selected final reports to every pair of
native extraction/tail histories. No precursor is selected. -/
noncomputable def selectedFamily {J L M N : Type}
    (HX : J → ExtractionHistory sX p) (TX : L → TailHistory B qX sX.order waitsX)
    (HZ : J × L → M → ExtractionHistory sZ p)
    (TZ : J × L → N → TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U)
    (i : (J × L) × (M × N) × (Raw I p × Raw I p)) :
    Matrix ((Env × Env) × U) U ℂ :=
  selectedRecoveryMatrix (HX i.1.1) (TX i.1.2) (HZ i.1 i.2.1.1) (TZ i.1 i.2.1.2)
    c e z bX bZ i.2.2.1 i.2.2.2

set_option maxHeartbeats 800000 in
-- Elaborating the dependent native schedule parameters uses the two code frames repeatedly.
/-- Rectangular Gram identity for the actual incoming recovery,
including its real final raw selectors and both reindexed banks. -/
theorem selectedFamily_complete {J L M N : Type} [Fintype J] [Fintype L] [Fintype M] [Fintype N]
    (HX : J → ExtractionHistory sX p) (TX : L → TailHistory B qX sX.order waitsX)
    (HZ : J × L → M → ExtractionHistory sZ p)
    (TZ : J × L → N → TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U)
    (hX : ∑ j, (evalHistory (HX j).steps)ᴴ * evalHistory (HX j).steps = 1)
    (hTX : ∑ l, (evalHistory (TX l).steps)ᴴ * evalHistory (TX l).steps = 1)
    (hZ : ∀ i, ∑ m, (evalHistory (HZ i m).steps)ᴴ * evalHistory (HZ i m).steps = 1)
    (hTZ : ∀ i, ∑ n, (evalHistory (TZ i n).steps)ᴴ * evalHistory (TZ i n).steps = 1) :
    (∑ i, (selectedFamily HX TX HZ TZ c e z bX bZ i)ᴴ *
      selectedFamily HX TX HZ TZ c e z bX bZ i) = 1 := by
  apply gram_one_of_sum_mulVec_cross
  intro v w
  let ψ : Unit × U → ℂ := fun y => v y.2
  let φ : Unit × U → ℂ := fun y => w y.2
  let V := QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp
    (GenPauli.toMatrix_mem_unitaryGroup (QuditPauli.phaseChar p) (⟨e, z, 0⟩ : QuditPauli p I))
  have h := twoHalf_report_kraus_jointPair B C c bX bZ
    (fun j => evalHistory (HX j).steps) (fun l => evalHistory (TX l).steps)
    (fun i m => evalHistory (HZ i m).steps) (fun i n => evalHistory (TZ i n).steps)
    hX hTX hZ hTZ (wordAction V ψ) (wordAction V φ)
  rw [jointPair_of_preservesSlicePair (wordAction_preservesSlicePair V hV)] at h
  simp only [Fintype.sum_prod_type (α₁ := J × L),
    Fintype.sum_prod_type (α₁ := M × N) (α₂ := Raw I p × Raw I p)]
  calc
    _ = ∑ i : J × L, ∑ k : M × N, ∑ r : Raw I p × Raw I p,
      jointPair
        (physicalPatternOutcome B C c bX bZ (evalHistory (HX i.1).steps)
          (evalHistory (HZ i k.1).steps) (evalHistory (TX i.2).steps)
          (evalHistory (TZ i k.2).steps) r.1 r.2 (wordAction V ψ))
        (physicalPatternOutcome B C c bX bZ (evalHistory (HX i.1).steps)
          (evalHistory (HZ i k.1).steps) (evalHistory (TX i.2).steps)
          (evalHistory (TZ i k.2).steps) r.1 r.2 (wordAction V φ)) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro r _
      rw [← keepBothEarlier_jointPair]
      simp only [dotProduct, Fintype.sum_prod_type (α₁ := Env × Env) (α₂ := U),
        jointPair, Fintype.sum_prod_type (α₁ := Unit) (α₂ := Env × Env),
        Fintype.sum_unique, slicePair, Pi.star_apply]
      apply sum_congr rfl
      intro env _
      apply sum_congr rfl
      intro u _
      have hentry (g : U → ℂ) :
          (selectedFamily HX TX HZ TZ c e z bX bZ (i, k, r)).mulVec g (env, u) =
            keepBothEarlier
              (physicalPatternOutcome B C c bX bZ (evalHistory (HX i.1).steps)
                (evalHistory (HZ i k.1).steps) (evalHistory (TX i.2).steps)
                (evalHistory (TZ i k.2).steps) r.1 r.2
                (wordAction V (fun y : Unit × U => g y.2))) (((), env), u) := by
        unfold selectedFamily
        exact selectedRecoveryMatrix_eval (HX i.1) (TX i.2) (HZ i k.1) (TZ i k.2)
          c e z bX bZ r.1 r.2 (fun y : Unit × U => g y.2) () u env
      rw [hentry v, hentry w]
    _ = _ := by
      have hu : jointPair ψ φ = star v ⬝ᵥ w := by
        simp only [jointPair, Fintype.sum_unique, slicePair, ψ, φ, dotProduct, Pi.star_apply]
      rw [← hu]
      exact h

end NativeInputs

/-- Reindex the addressed pair by its two words, not by their record
values. In particular this counts every data basis state once. -/
def wireWordsEquiv : (U × U) ≃ W where
  toFun := fun x => wireWords x.1 x.2
  invFun := fun x => (fun i => x (none, i), fun i => x (some (), i))
  left_inv := fun _ => rfl
  right_inv w := by
    obtain ⟨u, v, rfl⟩ := wireWords_surjective w
    rfl

theorem jointPair_wireWords {R : Type} [Fintype R] (v w : R × W → ℂ) :
    jointPair v w =
      ∑ r : R, ∑ u : U, ∑ y : U, star (v (r, wireWords u y)) * w (r, wireWords u y) := by
  unfold jointPair
  apply sum_congr rfl
  intro r _
  unfold slicePair
  rw [← Equiv.sum_comp wireWordsEquiv, Fintype.sum_prod_type]
  rfl

/-- The order on the two local output indices is only a reindexing.
It preserves the record pairing even for off-diagonal inputs. -/
theorem localPair_jointPair {R S T : Type} [Fintype R] [Fintype S] [Fintype T]
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (ψ φ : R × W → ℂ) :
    jointPair (applyLocalPair M N ψ) (applyLocalPair M N φ) =
      ∑ r : R, ∑ su : S × U, ∑ tv : T × U,
        star (applyLocalPair M N ψ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
          applyLocalPair M N φ ((r, (su.1, tv.1)), wireWords su.2 tv.2) := by
  let e : (R × ((S × U) × (T × U))) ≃ ((R × (S × T)) × W) :=
    { toFun := fun x => ((x.1, (x.2.1.1, x.2.2.1)), wireWords x.2.1.2 x.2.2.2)
      invFun := fun x => (x.1.1, ((x.1.2.1, (wireWordsEquiv.symm x.2).1),
        (x.1.2.2, (wireWordsEquiv.symm x.2).2)))
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨r, s, t⟩, w⟩
        obtain ⟨u, v, rfl⟩ := wireWords_surjective w
        rfl }
  let f (x : (R × (S × T)) × W) :=
    star (applyLocalPair M N ψ x) * applyLocalPair M N φ x
  calc
    _ = ∑ x, f x := (Fintype.sum_prod_type f).symm
    _ = ∑ x, f (e x) := (Equiv.sum_comp e f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro r _
      rw [Fintype.sum_prod_type]
      rfl


theorem sum_localPair_jointPair {R S T J L : Type}
    [Fintype R] [Fintype S] [Fintype T] [Fintype J] [Fintype L]
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (ψ φ : R × W → ℂ) :
    (∑ j, ∑ l, jointPair (applyLocalPair (M j) (N l) ψ) (applyLocalPair (M j) (N l) φ)) =
      jointPair ψ φ := by
  simp_rw [localPair_jointPair]
  have h (j : J) :
      (∑ l, ∑ r : R, ∑ su : S × U, ∑ tv : T × U,
        star (applyLocalPair (M j) (N l) ψ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
          applyLocalPair (M j) (N l) φ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) =
      ∑ r : R, ∑ l, ∑ su : S × U, ∑ tv : T × U,
        star (applyLocalPair (M j) (N l) ψ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
          applyLocalPair (M j) (N l) φ ((r, (su.1, tv.1)), wireWords su.2 tv.2) := sum_comm
  simp_rw [h]
  rw [sum_comm, jointPair_wireWords]
  exact sum_congr rfl fun r _ => sum_localPair_cross M N hM hN ψ φ r r

/-- At each fixed draw the input Kraus pair and subsequent SUM
give one complete physical family. The conditional SUM operators
may depend on both input labels. -/
theorem nativeSUM_after_complete_input {R S T J L : Type}
    [Fintype R] [Fintype S] [Fintype T] [Fintype J] [Fintype L]
    {order : List I} {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)]
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (P : J → L → FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (ψ φ : R × W → ℂ) :
    (∑ j, ∑ l, ∑ k : (P j l).Outcome,
      jointPair (onPair ((P j l).operator k) (applyLocalPair (M j) (N l) ψ))
        (onPair ((P j l).operator k) (applyLocalPair (M j) (N l) φ))) = jointPair ψ φ := by
  simp_rw [nativeSUM_jointPair]
  exact sum_localPair_jointPair M N hM hN ψ φ

set_option maxHeartbeats 800000 in
-- The dependent native Kraus outcome and two polynomial code frames need extra elaboration.
/-- The good conditional SUM instrument has all its actual outputs
in the clean terminal range. After those terminals the retained
joint environment accounts for exactly the old input mass. -/
theorem nativeSUM_goodTerminalMass {R : Type} [Fintype R] {order : List I}
    {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)] (P : FTQCLean.AharonovBenOr.NativeKrausPattern
      (addressedSUM (p := p) order) K)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ) (D : Finset I)
    (c d : TerminalBlock I p)
    (hc : c.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα₀ degree))
    (hd : d.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα₀ degree))
    (ψ : R × (ZMod p × ZMod p) → ℂ) (v : R × W → ℂ)
    (hv : v ∈ pairSpan D (encodedPair α hα₀ degree ψ))
    (hunit : jointPair
      (encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))))
      (encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) = 1) :
    let ψ' := encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))
    ∃ η : P.Outcome → (Env × Env) × (Env × Env) → ℂ,
      (∀ j r s t u, applyLocalPair c.matrix d.matrix (onPair (P.operator j) v) ((r, (s, t)), u) =
        ψ' (r, u) * η j (s, t)) ∧
      (∑ j : P.Outcome, ∑ s : Env × Env, ∑ t : Env × Env,
        star (η j (s, t)) * η j (s, t)) = jointPair v v := by
  classical
  intro ψ'
  let ψL : R × (ZMod p × ZMod p) → ℂ := fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))
  have hs (j : P.Outcome) : onPair (P.operator j) v ∈ pairSpan (D ∪ nativeSUMColumns P) ψ' := by
    have hh := (nativeSUMHistory P j).mem_handoff D (encodedPair α hα₀ degree ψ) hv
    rwa [nativeSUMHistory_columns, sum_encodedPair order hn hall α hα₀ degree ψ] at hh
  have hh (j : P.Outcome) := localTerminals_correctSpan (c.certificate hc) (d.certificate hd)
    Subset.rfl Subset.rfl ψL (hs j)
  choose η hη using hh
  have he (j : P.Outcome) (r : R) (s t : Env × Env) (u : W) :
      applyLocalPair c.matrix d.matrix (onPair (P.operator j) v) ((r, (s, t)), u) =
        ψ' (r, u) * η j (s, t) := (congrFun (hη j) ((r, (s, t)), u)).symm
  refine ⟨η, he, ?_⟩
  have hm (j : P.Outcome) :=
    terminalMatrices_factoredMass c d ψ' (onPair (P.operator j) v) (η j) (he j)
      ((jointPair_wireWords ψ' ψ').symm.trans hunit)
  simp_rw [hm, ← jointPair_wireWords]
  exact nativeSUM_jointPair P v v

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
