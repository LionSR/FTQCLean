/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.Output

/-!
# Handoff of a noisy recovery to the next gate

Incoming records retained by a noisy paired recovery, and a fault budget that depends on the draw.
-/

open Matrix Finset
open scoped Matrix BigOperators

/-!
## Noisy paired recovery with retained incoming records

A recovery round on the actual encoded output of a SUM must act on the
existing joint ket. A generator certificate for the incoming supported
Paulis extends by linearity, with all earlier and later records retained.
The completeness identity does not require the generator certificate and
also accounts for draws for which the support test fails.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport QuantumCircuit RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

noncomputable section

section Handoff

variable {R F S T : Type}

/-- Append fresh records while keeping the earlier record in the reference
index during both physical block operations. -/
def appendPairRecovery (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (v : (R × F) × W → ℂ) : (R × (F × (S × T))) × W → ℂ :=
  fun y => applyLocalPair M N v (((y.1.1, y.1.2.1), y.1.2.2), y.2)

theorem appendPairRecovery_slice (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (v : (R × F) × W → ℂ) (f : F) (s : S) (t : T) (y : R × W) :
    appendPairRecovery M N v ((y.1, (f, s, t)), y.2) =
      applyLocalPair M N (fun z : R × W => v ((z.1, f), z.2)) ((y.1, (s, t)), y.2) := rfl

/-- Slice a rectangular pair operation at a fixed pair of fresh records. -/
def pairRecoverySlice (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (s : S) (t : T) : (R × W → ℂ) →ₗ[ℂ] (R × W → ℂ) where
  toFun := fun v y => applyLocalPair M N v ((y.1, (s, t)), y.2)
  map_add' := by
    intro v w
    funext y
    simp [applyLocalPair, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro b v
    funext y
    simp only [applyLocalPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- It suffices to check fixed incoming Weyl errors on a common encoded
reference ket. This keeps all linear combinations, not just mixtures. -/
theorem appendPairRecovery_recordedSpan
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    {D E : Finset I} {ψ : R × W → ℂ} {v : (R × F) × W → ℂ}
    (hv : RecordedPairSpan D ψ v)
    (hgen : ∀ P : QuditPauli p (Wire I), P.support ⊆ region D →
      RecordedPairSpan E ψ (applyLocalPair M N (onPair (QuditPauli.toMatrix P) ψ))) :
    RecordedPairSpan E ψ (appendPairRecovery M N v) := by
  rintro ⟨f, s, t⟩
  let L : (R × W → ℂ) →ₗ[ℂ] (R × W → ℂ) := pairRecoverySlice M N s t
  change L (fun y : R × W => v ((y.1, f), y.2)) ∈ pairSpan E ψ
  change (fun y : R × W => v ((y.1, f), y.2)) ∈ (pairSpan E ψ).comap L
  refine (Submodule.span_le.mpr ?_) (hv f)
  rintro _ ⟨P, hP, rfl⟩
  exact hgen P hP (s, t)

/-- The fresh operation is coherent across different incoming records
and states: its completeness preserves the full cross inner product. -/
theorem appendPairRecovery_jointPair [Fintype R] [Fintype F] [Fintype S] [Fintype T]
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (v w : (R × F) × W → ℂ) :
    jointPair (appendPairRecovery M N v) (appendPairRecovery M N w) =
      jointPair (applyLocalPair M N v) (applyLocalPair M N w) := by
  let e : (R × (F × (S × T))) × W ≃ ((R × F) × (S × T)) × W :=
    { toFun := fun y => (((y.1.1, y.1.2.1), y.1.2.2), y.2)
      invFun := fun y => ((y.1.1.1, (y.1.1.2, y.1.2)), y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f (y : ((R × F) × (S × T)) × W) :=
    star (applyLocalPair M N v y) * applyLocalPair M N w y
  calc
    _ = ∑ y, f (e y) := (Fintype.sum_prod_type (fun y => f (e y))).symm
    _ = ∑ y, f y := Equiv.sum_comp e f
    _ = _ := Fintype.sum_prod_type f

theorem appendPairRecovery_complete {J L : Type}
    [Fintype R] [Fintype F] [Fintype S] [Fintype T] [Fintype J] [Fintype L]
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1)
    (v w : (R × F) × W → ℂ) :
    (∑ j, ∑ l, jointPair (appendPairRecovery (M j) (N l) v)
      (appendPairRecovery (M j) (N l) w)) = jointPair v w := by
  simp_rw [appendPairRecovery_jointPair]
  exact sum_localPair_jointPair M N hM hN v w

end Handoff

section SUM

variable {R F S T : Type} {order : List I}
  {K : Fin (addressedSUM (p := p) order).length → Type} [∀ i, Fintype (K i)]

/-- A noisy SUM followed by two noisy recovery instruments exports a
coherent supported span relative to the ideal SUM, not the clean decoded
matrix of the preceding operation. -/
theorem appendPairRecovery_afterSUM
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    {D E : Finset I} {ψ : R × W → ℂ} {v : (R × F) × W → ℂ}
    (hv : RecordedPairSpan D ψ v)
    (hgen : ∀ Q : QuditPauli p (Wire I), Q.support ⊆ region (D ∪ nativeSUMColumns P) →
      let φ := onPair (eval (addressedSUM order)) ψ
      RecordedPairSpan E φ (applyLocalPair M N (onPair (QuditPauli.toMatrix Q) φ)))
    (u : P.Outcome) :
    RecordedPairSpan E (onPair (eval (addressedSUM order)) ψ)
      (appendPairRecovery M N (onPair (P.operator u) v)) :=
  appendPairRecovery_recordedSpan M N (nativeSUM_recordedSpan P D ψ hv u) hgen

/-- Subsequent instruments may depend on the actual SUM outcome.
The sum uses complete physical Kraus families, not norm preservation
conditioned on good reports. -/
theorem appendPairRecovery_afterSUM_complete {J L : Type}
    [Fintype R] [Fintype F] [Fintype S] [Fintype T] [Fintype J] [Fintype L]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (hM : ∀ u, ∑ j, (M u j)ᴴ * M u j = 1) (hN : ∀ u, ∑ l, (N u l)ᴴ * N u l = 1)
    (v w : (R × F) × W → ℂ) :
    (∑ u, ∑ j, ∑ l,
      jointPair (appendPairRecovery (M u j) (N u l) (onPair (P.operator u) v))
        (appendPairRecovery (M u j) (N u l) (onPair (P.operator u) w))) = jointPair v w := by
  calc
    _ = ∑ u, jointPair (onPair (P.operator u) v) (onPair (P.operator u) w) :=
      sum_congr rfl fun u _ => appendPairRecovery_complete (M u) (N u) (hM u) (hN u) _ _
    _ = _ := nativeSUM_jointPair P v w

end SUM

section FactorPair

open RecoveryLaneFault

variable {R S T : Type}

/-- Move the two physical input Weyls into their corresponding
rectangular Kraus operators without reading either record. -/
theorem applyLocalPair_pairWeyl (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (a z b t : U) (v : R × W → ℂ) :
    applyLocalPair M N (onPair (QuditPauli.toMatrix (pairWeyl a z b t)) v) =
      applyLocalPair (M * QuditPauli.toMatrix (⟨a, z, 0⟩ : QuditPauli p I))
        (N * QuditPauli.toMatrix (⟨b, t, 0⟩ : QuditPauli p I)) v := by
  let L := QuditPauli.toMatrix (⟨a, z, 0⟩ : QuditPauli p I)
  let Q := QuditPauli.toMatrix (⟨b, t, 0⟩ : QuditPauli p I)
  funext ⟨⟨r, s, j⟩, uv⟩
  obtain ⟨x, y, rfl⟩ := wireWords_surjective uv
  rw [applyLocalPair_targetAfterControl, applyLocalPair_targetAfterControl]
  change N.mulVec (fun y' =>
    M.mulVec (fun x' => onPair (QuditPauli.toMatrix (pairWeyl a z b t)) v
      (r, wireWords x' y')) (s, x)) (j, y) =
    (N * Q).mulVec (fun y' => (M * L).mulVec (fun x' => v (r, wireWords x' y')) (s, x))
      (j, y)
  rw [← Matrix.mulVec_mulVec]
  apply congrArg (fun f : U → ℂ => N.mulVec f (j, y))
  funext y'
  have h (x' : U) :
      onPair (QuditPauli.toMatrix (pairWeyl a z b t)) v (r, wireWords x' y') =
        QuditPauli.phaseChar p (t ⬝ᵥ (y' - b)) *
          L.mulVec (fun k => v (r, wireWords k (y' - b))) x' := by
    rw [onPair_pairWeyl]
    simp only [L, pauli_mulVec, AddChar.map_zero_eq_one, one_mul]
    ring
  simp_rw [h]
  rw [show (fun x' => QuditPauli.phaseChar p (t ⬝ᵥ (y' - b)) *
        L.mulVec (fun k => v (r, wireWords k (y' - b))) x') =
      QuditPauli.phaseChar p (t ⬝ᵥ (y' - b)) •
        L.mulVec (fun k => v (r, wireWords k (y' - b))) from rfl,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  change _ = (QuditPauli.toMatrix (⟨b, t, 0⟩ : QuditPauli p I)).mulVec _ y'
  rw [pauli_mulVec]
  simp only [AddChar.map_zero_eq_one, one_mul, Pi.smul_apply, smul_eq_mul]

/-- Pull a scalar phase out of the selected operation, rather than
dropping it when coherent fault paths meet the same raw report. -/
theorem applyLocalPair_smul (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (c : ℂ) (v : R × W → ℂ) :
    applyLocalPair M N (c • v) = c • applyLocalPair M N v := by
  funext y
  exact congrFun (map_smul (pairRecoverySlice M N y.1.2.1 y.1.2.2) c v) (y.1.1, y.2)

/-- Split the generator of the two-block span into its control and
target factors and retain its scalar phase. This is independent of the
classical noise law. -/
theorem applyLocalPair_spanGenerator (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    {D E : Finset I} (ψ : R × W → ℂ)
    (h : ∀ a z b t : U, RecoveryFaultSets.wordSupport a ⊆ D →
      RecoveryFaultSets.wordSupport z ⊆ D → RecoveryFaultSets.wordSupport b ⊆ D →
      RecoveryFaultSets.wordSupport t ⊆ D →
      RecordedPairSpan E ψ
        (applyLocalPair (M * QuditPauli.toMatrix (⟨a, z, 0⟩ : QuditPauli p I))
          (N * QuditPauli.toMatrix (⟨b, t, 0⟩ : QuditPauli p I)) ψ))
    (P : QuditPauli p (Wire I)) (hP : P.support ⊆ region D) :
    RecordedPairSpan E ψ (applyLocalPair M N (onPair (QuditPauli.toMatrix P) ψ)) := by
  rcases P with ⟨x, ζ, k⟩
  obtain ⟨a, b, rfl⟩ := wireWords_surjective x
  obtain ⟨z, t, rfl⟩ := wireWords_surjective ζ
  have hx (j : Option Unit) (i : I) (hn : i ∉ D) :
      wireWords a b (j, i) = 0 ∧ wireWords z t (j, i) = 0 := by
    have hh : (j, i) ∉ (⟨wireWords a b, wireWords z t, k⟩ : QuditPauli p (Wire I)).support :=
      fun hm => hn ((mem_region _ _).mp (hP hm))
    rw [GenPauli.mem_support] at hh
    exact ⟨not_ne_iff.mp (not_or.mp hh).1, not_ne_iff.mp (not_or.mp hh).2⟩
  have ha : RecoveryFaultSets.wordSupport a ⊆ D := fun i hi => by
    by_contra hn
    exact (RecoveryFaultSets.mem_wordSupport a i).mp hi (hx none i hn).1
  have hz : RecoveryFaultSets.wordSupport z ⊆ D := fun i hi => by
    by_contra hn
    exact (RecoveryFaultSets.mem_wordSupport z i).mp hi (hx none i hn).2
  have hb : RecoveryFaultSets.wordSupport b ⊆ D := fun i hi => by
    by_contra hn
    exact (RecoveryFaultSets.mem_wordSupport b i).mp hi (hx (some ()) i hn).1
  have ht : RecoveryFaultSets.wordSupport t ⊆ D := fun i hi => by
    by_contra hn
    exact (RecoveryFaultSets.mem_wordSupport t i).mp hi (hx (some ()) i hn).2
  have hh : onPair (QuditPauli.toMatrix (⟨wireWords a b, wireWords z t, k⟩ :
      QuditPauli p (Wire I))) ψ =
      QuditPauli.phaseChar p k • onPair (QuditPauli.toMatrix (pairWeyl a z b t)) ψ := by
    funext ⟨r, uv⟩
    obtain ⟨u, v, rfl⟩ := wireWords_surjective uv
    rw [Pi.smul_apply, onPair_pairWeyl]
    change (QuditPauli.toMatrix (⟨wireWords a b, wireWords z t, k⟩ :
      QuditPauli p (Wire I))).mulVec (fun w => ψ (r, w)) (wireWords u v) = _
    rw [pauli_mulVec]
    simp only [wireWords_sub, wireWords_dot, AddChar.map_add_eq_mul, smul_eq_mul]
    ring
  rw [hh, applyLocalPair_smul, applyLocalPair_pairWeyl]
  intro j
  exact Submodule.smul_mem _ _ (h a z b t ha hz hb ht j)

end FactorPair

section FactorInput

open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

local notation "Env" => OtherPorts I p

noncomputable local instance noisyPairEnvFintype : Fintype Env := inferInstance

noncomputable local instance noisyPairDoubleEnvFintype : Fintype (Env × Env) := inferInstance

variable {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
  {waitsX waitsZ : List (PrivateReports.Site I p)}

/-- Inserting a fixed incoming Weyl in the response lemma is exactly
precomposition of the same selected physical recovery. In particular
it does not introduce a second physical error at a composed boundary. -/
theorem selectedRecoveryMatrix_mul_weyl
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U) (rX rZ : Raw I p) :
    selectedRecoveryMatrix HX TX HZ TZ c 0 0 bX bZ rX rZ *
      QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I) =
      selectedRecoveryMatrix HX TX HZ TZ c e z bX bZ rX rZ := by
  classical
  let P := QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)
  have heval (v : U → ℂ) (k : Env × Env) (u : U) :
      (selectedRecoveryMatrix HX TX HZ TZ c 0 0 bX bZ rX rZ).mulVec (P.mulVec v) (k, u) =
        (selectedRecoveryMatrix HX TX HZ TZ c e z bX bZ rX rZ).mulVec v (k, u) := by
    rw [selectedRecoveryMatrix_eval HX TX HZ TZ c 0 0 bX bZ rX rZ
          (fun y : Unit × U => P.mulVec v y.2) () u k,
        selectedRecoveryMatrix_eval HX TX HZ TZ c e z bX bZ rX rZ
          (fun y : Unit × U => v y.2) () u k]
    have hId : QuditPauli.toMatrix (⟨(0 : U), 0, 0⟩ : QuditPauli p I) = 1 := by
      exact map_one QuditPauli.toMatrix
    have hword : wordAction (1 : Matrix U U ℂ) (fun y : Unit × U => P.mulVec v y.2) =
        wordAction P (fun y : Unit × U => v y.2) := by
      funext y
      change ((1 : Matrix U U ℂ).mulVec (P.mulVec v)) y.2 = P.mulVec v y.2
      rw [Matrix.one_mulVec]
    simp only [selectedRecovery, LinearMap.comp_apply, hId, hword]
    rfl
  ext ⟨k, u⟩ j
  have hh := heval (Pi.single j 1) k u
  rw [Matrix.mulVec_mulVec] at hh
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using hh

end FactorInput

section NativeRecords

open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault

variable {A Ω H T₀ J V R F : Type}
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {s : Bool → OwnedRecovery.NativeSchedule I p}

local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)
local notation "Env" => OtherPorts I p

noncomputable local instance nativePairEnvFintype : Fintype Env := inferInstance

noncomputable local instance nativePairDoubleEnvFintype : Fintype (Env × Env) := inferInstance

/-- The outgoing family really uses four native stages and the two final
raw reports. Incoming faults already reside in the physical ket, so it
uses zero explicitly inserted input errors. -/
theorem appendOwnedRecovery_afterSUM_complete [Fintype R] [Fintype F]
    {order : List I} {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : ∀ b, OwnedRecoveryInstrument (s b) A Ω H T₀ J V)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U) (x : Finset A × Ω)
    (v w : (R × F) × W → ℂ) :
    let f b : Label → _ := ownedSelectedFamily (M b) (weights b) 0 0 (bX b) (bZ b) x
    (∑ u, ∑ j, ∑ l,
      jointPair (appendPairRecovery (f false j) (f true l) (onPair (P.operator u) v))
        (appendPairRecovery (f false j) (f true l) (onPair (P.operator u) w))) = jointPair v w := by
  intro f
  exact appendPairRecovery_afterSUM_complete P (fun _ => f false) (fun _ => f true)
    (fun _ => ownedSelectedFamily_complete (M false) (weights false) 0 0 (bX false) (bZ false) x)
    (fun _ => ownedSelectedFamily_complete (M true) (weights true) 0 0 (bX true) (bZ true) x) v w

/-- The factorization uses the actual selected histories at this
draw and Kraus label, with the same two reports on both sides. -/
theorem ownedSelectedFamily_mul_weyl (j : Bool)
    (M : OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (weights : I → (ZMod p)ˣ) (e z bX bZ : U) (x : Finset A × Ω) (k : Label) :
    ownedSelectedFamily M weights 0 0 bX bZ x k *
      QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I) =
      ownedSelectedFamily M weights e z bX bZ x k := by
  exact selectedRecoveryMatrix_mul_weyl (M.ditExtract x k.1.1) (M.ditTail x k.1.2)
    (M.phaseExtract x k.1 k.2.1.1) (M.phaseTail x k.1 k.2.1.2)
    weights e z bX bZ k.2.2.1 k.2.2.2

set_option maxHeartbeats 800000 in
-- Both native schedules and the paired dependent outcomes are elaborated.
/-- Export a noisy physical pair handoff at a good draw of the outgoing
clock. The previous support must fit each scheduled input mask; the
resulting budget is the union of the two new terminal masks. -/
theorem appendOwnedRecovery_recordedSpan [DecidableEq A]
    {order : List I} (clock : PairedClock s order ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding clock) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      JointPhaseExtractionFault.wordAction
        (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {D : Finset I} (hu : RecordedPairSpan D (encodedPair α hα₀ degree ψ) u)
    (hX : ∀ j, D ⊆ (s j).ditInput) (hZ : ∀ j, D ⊆ (s j).phaseInput)
    {budget : ℕ} {x : Finset A × Ω} (hx : ¬ PairedBad clock budget x.1) (k l : Label) :
    RecordedPairSpan ((incomingMasks clock false x.1).terminal ∪
        (incomingMasks clock true x.1).terminal) (encodedPair α hα₀ degree ψ)
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x k)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l) u) := by
  apply appendPairRecovery_recordedSpan _ _ hu
  apply applyLocalPair_spanGenerator
  intro a z b t ha hz hb ht
  rw [ownedSelectedFamily_mul_weyl, ownedSelectedFamily_mul_weyl]
  have hc := ownedSelectedFamily_response clock false (M false) (hM false) (weights false)
    a z (bX false) (bZ false) (ha.trans (hX false)) (hz.trans (hZ false)) (hdX false) (hdZ false)
    (polynomialLabelKet α hα₀ degree) (hC false) (hFourier false) hx k
  have hd := ownedSelectedFamily_response clock true (M true) (hM true) (weights true)
    b t (bX true) (bZ true) (hb.trans (hX true)) (ht.trans (hZ true)) (hdX true) (hdZ true)
    (polynomialLabelKet α hα₀ degree) (hC true) (hFourier true) hx l
  exact pairedSpan_of_ownedResponses α hα₀ degree hc hd ψ

set_option maxHeartbeats 800000 in
-- The expanded family carries two clocks' dependent outputs.
/-- A transversal SUM with native two-port faults followed by the true
outgoing noisy recovery gives the encoded logical SUM with a new
supported residual, retaining all prior records. -/
theorem appendOwnedRecovery_afterSUM_recordedSpan [DecidableEq A] [Finite R]
    {order post : List I} {K : Fin (addressedSUM (p := p) order).length → Type}
    [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (clock : PairedClock s post ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding clock) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {D : Finset I} (hu : RecordedPairSpan D (encodedPair α hα₀ degree ψ) u)
    (hX : ∀ j, D ∪ nativeSUMColumns P ⊆ (s j).ditInput)
    (hZ : ∀ j, D ∪ nativeSUMColumns P ⊆ (s j).phaseInput)
    {budget : ℕ} {x : Finset A × Ω} (hx : ¬ PairedBad clock budget x.1)
    (a : P.Outcome) (k l : Label) :
    RecordedPairSpan ((incomingMasks clock false x.1).terminal ∪
        (incomingMasks clock true x.1).terminal)
      (encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))))
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x k)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l)
        (onPair (P.operator a) u)) := by
  have hh := nativeSUM_recordedSpan P D (encodedPair α hα₀ degree ψ) hu a
  rw [sum_encodedPair order hn hall α hα₀ degree ψ] at hh
  exact appendOwnedRecovery_recordedSpan clock M hM weights bX bZ α hα₀ degree hdX hdZ hC hFourier
    _ hh hX hZ hx k l

end NativeRecords

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

/-!
## Draw-dependent budgets for an outgoing noisy recovery

The X correction sees the incoming support and the first extraction.
The Z correction sees the phase input and the first three sets of fault
locations. Neither test needs to pad the incoming support to every
location it could have had on other draws.
-/

namespace FTQCLean.AharonovBenOr

open RepeatedExtraction AddressedFaultSupport QuantumCircuit RecoveryFaultSets
open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p

namespace RecoveryFaultSets.RecoveryMasks

/-- Sufficient budgets before the two native selectors. These tests use
unions, so hitting the same physical coordinate twice is not charged twice. -/
structure InputFits (m : RecoveryMasks I) (D : Finset I) (qX qZ : ℕ) : Prop where
  dit : (D ∪ m.ditExtract).card ≤ qX
  phase : (D ∪ m.beforePhaseTail).card ≤ qZ

theorem InputFits.ditBudget {m : RecoveryMasks I} {D : Finset I} {qX qZ : ℕ}
    (h : m.InputFits D qX qZ) {e : U} (he : wordSupport e ⊆ D) :
    phaseBudget m.ditExtract e ≤ qX := by
  rw [phaseBudget_eq_card_union]
  exact (card_le_card (union_subset_union he Subset.rfl)).trans h.dit

theorem InputFits.phaseBudget_le {m : RecoveryMasks I} {D : Finset I} {qX qZ : ℕ}
    (h : m.InputFits D qX qZ) {z : U} (hz : wordSupport z ⊆ D) :
    phaseBudget m.beforePhaseTail z ≤ qZ := by
  rw [phaseBudget_eq_card_union]
  exact (card_le_card (union_subset_union hz Subset.rfl)).trans h.phase

omit [Fintype I] in
theorem InputFits.of_subset {m n : RecoveryMasks I} {D E : Finset I} {qX qZ : ℕ}
    (h : n.InputFits E qX qZ) (hD : D ⊆ E)
    (hX : m.ditExtract ⊆ n.ditExtract) (hZ : m.beforePhaseTail ⊆ n.beforePhaseTail) :
    m.InputFits D qX qZ :=
  ⟨(card_le_card (union_subset_union hD hX)).trans h.dit,
    (card_le_card (union_subset_union hD hZ)).trans h.phase⟩

end RecoveryFaultSets.RecoveryMasks

namespace TwoBlockSumBoundary

noncomputable section

local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p

noncomputable local instance fittedPairEnvFintype : Fintype Env := inferInstance

noncomputable local instance fittedPairDoubleEnvFintype : Fintype (Env × Env) := inferInstance

variable {A Ω H T J V R F : Type}
  [Fintype H] [Fintype T] [Fintype J] [Fintype V]
  {s : Bool → OwnedRecovery.NativeSchedule I p}

local notation "Label" => (H × T) × (J × V) × (Raw I p × Raw I p)

section NativeBudget

variable [DecidableEq A]

/-- The four chosen histories agree with the draw independently of the
classical Kraus labels. -/
theorem fitted_historyMasks_eq {post : List I} (clock : PairedClock s post ↪ A) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j) (x : Finset A × Ω) (k : Label) :
    historyMasks (M.ditExtract x k.1.1) (M.ditTail x k.1.2)
      (M.phaseExtract x k.1 k.2.1.1) (M.phaseTail x k.1 k.2.1.2) =
      incomingMasks clock j x.1 :=
  hM x k.1 k.2.1

/-- Certify the same rectangular physical operator for an incoming support
which is selected by this draw, without using the static input masks. -/
theorem ownedSelectedFamily_response_of_inputFits {Q : Type} {post : List I}
    (clock : PairedClock s post ↪ A) (j : Bool)
    (M : OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : M.MatchesDraw s (incomingEmbedding clock) j)
    (weights : I → (ZMod p)ˣ) (e z bX bZ : U) {D : Finset I}
    (he : wordSupport e ⊆ D) (hz : wordSupport z ⊆ D)
    (hdX : ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (C : Q → U → ℂ) (hC : ∀ y : Q × U, C y.1 y.2 ≠ 0 → y.2 ∈ (s j).ditCode)
    (hFourier : ∀ y : Q × U,
      wordAction (weightedFourierCircuit p weights).op (fun x => C x.1 x.2) y ≠ 0 →
        y.2 ∈ (s j).phaseCode)
    (x : Finset A × Ω) (k : Label)
    (hx : (incomingMasks clock j x.1).InputFits D (s j).ditRadius (s j).phaseRadius) :
    let E := (incomingMasks clock j x.1).terminal
    Nonempty (LocalResponse Q (Env × Env) (SupportedLabels (p := p) E) E C
      (ownedSelectedFamily M weights e z bX bZ x k)) := by
  intro E
  let HX := M.ditExtract x k.1.1
  let TX := M.ditTail x k.1.2
  let HZ := M.phaseExtract x k.1 k.2.1.1
  let TZ := M.phaseTail x k.1 k.2.1.2
  have hh : historyMasks HX TX HZ TZ = incomingMasks clock j x.1 :=
    fitted_historyMasks_eq clock j M hM x k
  have hx' : (historyMasks HX TX HZ TZ).InputFits D (s j).ditRadius (s j).phaseRadius := by
    rwa [hh]
  have hE : (historyMasks HX TX HZ TZ).terminal = E := congrArg RecoveryMasks.terminal hh
  rw [← hE]
  exact selectedRecovery_localResponse HX TX HZ TZ weights e z bX bZ k.2.2.1 k.2.2.2
    (hx'.ditBudget he) hdX (hx'.phaseBudget_le hz) hdZ C hC hFourier

set_option maxHeartbeats 800000 in
-- Instantiate both code frames and their selected physical histories.
/-- Propagate the native recovery through all prior coherent fault
paths. Only the draw-dependent early support unions are premises. -/
theorem appendOwnedRecovery_recordedSpan_of_inputFits
    {post : List I} (clock : PairedClock s post ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding clock) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {D : Finset I} (hu : RecordedPairSpan D (encodedPair α hα₀ degree ψ) u)
    (x : Finset A × Ω) (k l : Label)
    (hx : ∀ j, (incomingMasks clock j x.1).InputFits D (s j).ditRadius (s j).phaseRadius) :
    RecordedPairSpan ((incomingMasks clock false x.1).terminal ∪
        (incomingMasks clock true x.1).terminal) (encodedPair α hα₀ degree ψ)
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x k)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l) u) := by
  apply appendPairRecovery_recordedSpan _ _ hu
  apply applyLocalPair_spanGenerator
  intro a z b t ha hz hb ht
  rw [ownedSelectedFamily_mul_weyl, ownedSelectedFamily_mul_weyl]
  have hleft := ownedSelectedFamily_response_of_inputFits clock false (M false) (hM false)
    (weights false) a z (bX false) (bZ false) ha hz (hdX false) (hdZ false)
    (polynomialLabelKet α hα₀ degree) (hC false) (hFourier false) x k (hx false)
  have hright := ownedSelectedFamily_response_of_inputFits clock true (M true) (hM true)
    (weights true) b t (bX true) (bZ true) hb ht (hdX true) (hdZ true)
    (polynomialLabelKet α hα₀ degree) (hC true) (hFourier true) x l (hx true)
  exact pairedSpan_of_ownedResponses α hα₀ degree hleft hright ψ

end NativeBudget

section Pipeline

variable {b : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I}

local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

def pipePre (clock : Clock ↪ A) : PairedClock b pre ↪ A :=
  ⟨fun l => clock (Sum.inl l), fun _ _ h => Sum.inl.inj (clock.injective h)⟩

def pipePost (clock : Clock ↪ A) : PairedClock s post ↪ A :=
  ⟨fun l => clock (Sum.inr l), fun _ _ h => Sum.inr.inj (clock.injective h)⟩

/-- Distinct times are not identified even if the corresponding fault
footprints strike the same data column. -/
theorem pipePre_ne_pipePost (clock : Clock ↪ A)
    (u : PairedClock b pre) (v : PairedClock s post) :
    pipePre clock u ≠ pipePost clock v := by
  intro h
  have hh : Sum.inl u = Sum.inr v := clock.injective h
  cases hh

variable [DecidableEq A]

/-- Failure belongs to one draw on the combined clock. At the second
round one charges the earlier residual together with each relevant
early mask, not a product of two marginal failure events. -/
def PipeBad (clock : Clock ↪ A) (f : Finset A) : Prop :=
  PairedBad (pipePre clock) (Fintype.card I) f ∨
    ¬ ∀ j, (incomingMasks (pipePost clock) j f).InputFits
      (pairedResidual (pipePre clock) f) (s j).ditRadius (s j).phaseRadius

theorem pipeBad_mono (clock : Clock ↪ A) {f g : Finset A} (h : f ⊆ g) :
    PipeBad clock f → PipeBad clock g := by
  rintro (hf | hf)
  · exact Or.inl (pairedBad_mono _ _ h hf)
  · apply Or.inr
    intro hg
    apply hf
    intro j
    let after := pipePost clock
    obtain ⟨hX, hT, hZ, _⟩ :=
      RecoveryMasks.ofOccurrences_mono ((pairedIncoming after).footprint j)
        ((pairedIncoming after).draw_mono j h)
    exact (hg j).of_subset (pairedResidual_mono _ h) hX
      (union_subset_union (union_subset_union hX hT) hZ)

theorem pipeGood_inputFits (clock : Clock ↪ A) {f : Finset A} (h : ¬ PipeBad clock f) :
    ∀ j, (incomingMasks (pipePost clock) j f).InputFits
      (pairedResidual (pipePre clock) f) (s j).ditRadius (s j).phaseRadius := by
  classical
  exact not_not.mp fun hn => h (Or.inr hn)

set_option maxHeartbeats 800000 in
-- Simultaneous elaboration of the two owned schedule embeddings.
/-- A single passing original draw certifies the native SUM and
its next noisy correction. The incoming pair may already be coherent
over arbitrarily many retained records. -/
theorem pipeGood_encodedHandoff [Finite R] (clock : Clock ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα₀ degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα₀ degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : (R × F) × W → ℂ}
    {x : Finset A × Ω} (hx : ¬ PipeBad clock x.1)
    (hu : RecordedPairSpan ((incomingMasks (pipePre clock) false x.1).terminal ∪
        (incomingMasks (pipePre clock) true x.1).terminal) (encodedPair α hα₀ degree ψ) u)
    {K : SUMClock I p pre → Type} [∀ i, Fintype (K i)]
    (P : FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ i, P.marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    (a : P.Outcome) (k l : Label) :
    RecordedPairSpan ((incomingMasks (pipePost clock) false x.1).terminal ∪
        (incomingMasks (pipePost clock) true x.1).terminal)
      (encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))))
      (appendPairRecovery
        (ownedSelectedFamily (M false) (weights false) 0 0 (bX false) (bZ false) x k)
        (ownedSelectedFamily (M true) (weights true) 0 0 (bX true) (bZ true) x l)
        (onPair (P.operator a) u)) := by
  have h := nativeSUM_recordedSpan P _ (encodedPair α hα₀ degree ψ) hu a
  rw [native_columns_from_pairedClock (pipePre clock) x.1 P hP,
    sum_encodedPair pre hn hall α hα₀ degree ψ] at h
  exact appendOwnedRecovery_recordedSpan_of_inputFits (pipePost clock) M hM weights bX bZ
    α hα₀ degree hdX hdZ hC hFourier _ h x k l (pipeGood_inputFits clock hx)

variable [Fintype A]

/-- Minimal failing physical patterns, with no side-record multiplicity. -/
def pipeWitnesses (clock : Clock ↪ A) : Finset (Finset A) := by
  classical
  exact Finset.univ.filter fun f => PipeBad clock f ∧
    ∀ g ∈ f.powerset.erase f, ¬ PipeBad clock g

theorem pipeBad_iff_witness (clock : Clock ↪ A) (f : Finset A) :
    PipeBad clock f ↔ ∃ g ∈ pipeWitnesses clock, g ⊆ f := by
  classical
  constructor
  · revert f
    intro f
    refine Finset.strongInductionOn f ?_
    intro g ih hg
    by_cases hw : g ∈ pipeWitnesses clock
    · exact ⟨g, hw, Subset.rfl⟩
    · have hnot : ¬ ∀ j ∈ g.powerset.erase g, ¬ PipeBad clock j := by
        intro hh
        exact hw (mem_filter.mpr ⟨mem_univ _, hg, hh⟩)
      simp only [not_forall, not_not] at hnot
      obtain ⟨j, hj, hjb⟩ := hnot
      obtain ⟨hne, hjg⟩ := mem_erase.mp hj
      have hsub := mem_powerset.mp hjg
      obtain ⟨k, hk, hkj⟩ := ih j (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hjb
      exact ⟨k, hk, hkj.trans hsub⟩
  · rintro ⟨g, hg, hgf⟩
    exact pipeBad_mono clock hgf (mem_filter.mp hg).2.1

theorem pipeBadMass_le {O : Type} [Fintype O] (a : FTQCLean.FaultRecordLaw A O)
    (clock : Clock ↪ A) :
    a.jointEventMass (fun f _ => PipeBad clock f) ≤ a.budget (pipeWitnesses clock) := by
  classical
  refine (a.jointEventMass_le_marginal _ (PipeBad clock) (fun _ _ _ h => h)).trans ?_
  exact a.stochastic.sum_le_sum_of_exists_subset _ _
    (fun f h => (pipeBad_iff_witness clock f).mp h)

/-- If the concrete schedule rules out failure before the d-th marked
occurrence, the witness estimate starts at degree d. No such schedule
claim is assumed as a theorem of this module. -/
theorem pipeBadMass_le_card_mul_pow {O : Type} [Fintype O] (a : FTQCLean.FaultRecordLaw A O)
    (clock : Clock ↪ A) (d : ℕ) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : ∀ l, a.rates l ≤ η) (hsafe : ∀ f : Finset A, f.card < d → ¬ PipeBad clock f) :
    a.jointEventMass (fun f _ => PipeBad clock f) ≤ (pipeWitnesses clock).card * η ^ d := by
  apply (pipeBadMass_le a clock).trans
  classical
  calc
    _ ≤ ∑ _w ∈ pipeWitnesses clock, η ^ d := by
      apply Finset.sum_le_sum
      intro w hw
      have hd : d ≤ w.card := by
        by_contra! h
        exact hsafe w h (mem_filter.mp hw).2.1
      calc
        _ ≤ η ^ w.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) (fun l _ => hr l)
        _ ≤ η ^ d := by
          rw [show w.card = d + (w.card - d) by omega, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hη _) (pow_le_one₀ hη hη1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Pipeline

section CompletePipe

variable {b : Bool → OwnedRecovery.NativeSchedule I p}

set_option maxHeartbeats 800000 in
-- Dependent SUM branches each carry two sets of native reporting alphabets.
/-- On every original draw (passing or failing), sum the actual input
instruments, noisy SUM, and actual outgoing instruments as one complete
family. No conditioning or product of separate fault patterns enters. -/
theorem pipeOwned_complete [Fintype R]
    {order : List I} {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]
    (M : ∀ j, OwnedRecoveryInstrument (b j) A Ω H T J V)
    (N : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T J V)
    (c d : Bool → I → (ZMod p)ˣ) (e z bX bZ uX uZ : Bool → U)
    (x : Finset A × Ω)
    (P : Label → Label →
      FTQCLean.AharonovBenOr.NativeKrausPattern (addressedSUM (p := p) order) K)
    (v w : R × W → ℂ) :
    let M' j : Label → _ := ownedSelectedFamily (M j) (c j) (e j) (z j) (bX j) (bZ j) x
    let N' j : Label → _ := ownedSelectedFamily (N j) (d j) 0 0 (uX j) (uZ j) x
    let out j l (a : (P j l).Outcome) k t (q : R × W → ℂ) :=
      appendPairRecovery (N' false k) (N' true t)
        (onPair ((P j l).operator a) (applyLocalPair (M' false j) (M' true l) q))
    (∑ j, ∑ l, ∑ a, ∑ k, ∑ t, jointPair (out j l a k t v) (out j l a k t w)) =
      jointPair v w := by
  intro M' N' out
  have hh (j l : Label) :
      (∑ a, ∑ k, ∑ t, jointPair (out j l a k t v) (out j l a k t w)) =
        jointPair (applyLocalPair (M' false j) (M' true l) v)
          (applyLocalPair (M' false j) (M' true l) w) :=
    appendOwnedRecovery_afterSUM_complete (P j l) N d uX uZ x _ _
  simp_rw [hh]
  exact sum_localPair_jointPair (M' false) (M' true)
    (ownedSelectedFamily_complete (M false) (c false) (e false) (z false) (bX false) (bZ false) x)
    (ownedSelectedFamily_complete (M true) (c true) (e true) (z true) (bX true) (bZ true) x) v w

end CompletePipe

end

end TwoBlockSumBoundary

end FTQCLean.AharonovBenOr
