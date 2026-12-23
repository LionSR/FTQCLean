/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.TwoBlockSumBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CleanKetRecovery

/-!
# Retained recovery records at the transversal SUM input

Paulis on the two incoming blocks are embedded in their addressed wire
order. Reindexing a selected recovery output does not trace its records,
and the support union charges a coordinate once even when both input
blocks carry an error there.
-/

open Matrix Finset
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RepeatedExtraction RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault

variable {I : Type} {p : ℕ}

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

/-- Assemble the control and target words in chronological gate-wire order. -/
def wireWords (u v : RepeatedExtraction.Word I p) : W :=
  wordBasis.symm (u, fun _ => v)

@[simp] theorem wireWords_none (u v : RepeatedExtraction.Word I p) (i : I) :
    wireWords u v (none, i) = u i := rfl

@[simp] theorem wireWords_some (u v : RepeatedExtraction.Word I p) (i : I) :
    wireWords u v (some (), i) = v i := rfl

theorem wireWords_surjective (w : W) : ∃ u v : U, wireWords u v = w := by
  refine ⟨fun i => w (none, i), fun i => w (some (), i), ?_⟩
  funext ⟨j, i⟩
  cases j with
  | none => rfl
  | some j => cases j; rfl

variable [Fact p.Prime]

theorem wireWords_sub (u v a b : RepeatedExtraction.Word I p) :
    wireWords u v - wireWords a b = wireWords (u - a) (v - b) := by
  funext ⟨j, i⟩
  cases j with
  | none => rfl
  | some j => cases j; rfl

variable [Fintype I]

theorem wireWords_dot (u v x y : U) :
    wireWords u v ⬝ᵥ wireWords x y = u ⬝ᵥ x + v ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_prod_type, Fintype.sum_option]

/-- Weyl convention: each phase is evaluated after its own shift. -/
def pairWeyl (a z b t : RepeatedExtraction.Word I p) : QuditPauli p (Wire I) :=
  ⟨wireWords a b, wireWords z t, 0⟩

variable [DecidableEq I]

theorem pairWeyl_support {D E : Finset I} {a z b t : U}
    (ha : wordSupport a ⊆ D) (hz : wordSupport z ⊆ D)
    (hb : wordSupport b ⊆ E) (ht : wordSupport t ⊆ E) :
    (pairWeyl a z b t).support ⊆ region (D ∪ E) := by
  rintro ⟨j, i⟩ hi
  apply (mem_region _ _).mpr
  cases j with
  | none =>
    apply mem_union_left
    rw [GenPauli.mem_support] at hi
    change (wireWords a b (none, i) ≠ 0 ∨ wireWords z t (none, i) ≠ 0) at hi
    rcases hi with h | h
    · exact ha ((mem_wordSupport a i).mpr h)
    · exact hz ((mem_wordSupport z i).mpr h)
  | some j =>
    cases j
    apply mem_union_right
    rw [GenPauli.mem_support] at hi
    change (wireWords a b (some (), i) ≠ 0 ∨ wireWords z t (some (), i) ≠ 0) at hi
    rcases hi with h | h
    · exact hb ((mem_wordSupport b i).mpr h)
    · exact ht ((mem_wordSupport t i).mpr h)

theorem onPair_pairWeyl {R : Type} (a z b t : U) (ψ : R × W → ℂ)
    (r : R) (u v : U) :
    onPair (QuditPauli.toMatrix (pairWeyl a z b t)) ψ (r, wireWords u v) =
      (QuditPauli.phaseChar p (z ⬝ᵥ (u - a)) *
        QuditPauli.phaseChar p (t ⬝ᵥ (v - b))) *
        ψ (r, wireWords (u - a) (v - b)) := by
  change (QuditPauli.toMatrix (pairWeyl a z b t)).mulVec
    (fun w => ψ (r, w)) (wireWords u v) = _
  rw [pauli_mulVec]
  simp only [pairWeyl, wireWords_sub, wireWords_dot, AddChar.map_add_eq_mul,
    AddChar.map_zero_eq_one, one_mul]

/-- Keep two recovery-side amplitudes without measuring either one.
Their coefficients need not be real or nonnegative. -/
def attachRecords {R S T : Type} (ψ : R × W → ℂ) (η : S → ℂ) (ξ : T → ℂ) :
    (R × (S × T)) × W → ℂ :=
  fun y => ψ (y.1.1, y.2) * (η y.1.2.1 * ξ y.1.2.2)

theorem pairWeyl_attachRecords {R S T : Type} (a z b t : U) (ψ : R × W → ℂ)
    (η : S → ℂ) (ξ : T → ℂ) :
    onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (attachRecords ψ η ξ) =
      attachRecords (onPair (QuditPauli.toMatrix (pairWeyl a z b t)) ψ) η ξ := by
  funext ⟨⟨r, s, t'⟩, w⟩
  obtain ⟨u, v, rfl⟩ := wireWords_surjective w
  rw [onPair_pairWeyl]
  simp only [attachRecords, onPair_pairWeyl]
  exact (mul_assoc _ _ _).symm


/-- The selected recovery records remain quantum registers. The
condition on each slice does not replace the ket by a mixture. -/
def RecordedPairSpan {R S : Type} (D : Finset I) (ψ : R × W → ℂ)
    (w : (R × S) × W → ℂ) : Prop :=
  ∀ s, (fun y : R × W => w ((y.1, s), y.2)) ∈ pairSpan D ψ

theorem onPair_recordSlice {R S : Type} (M : Matrix W W ℂ)
    (w : (R × S) × W → ℂ) (s : S) :
    (fun y : R × W => onPair M w ((y.1, s), y.2)) =
      onPair M (fun y : R × W => w ((y.1, s), y.2)) := rfl

theorem history_recordedHandoff {R S : Type} {order : List I} (H : History order p)
    (D : Finset I) (ψ : R × W → ℂ) (w : (R × S) × W → ℂ)
    (hw : RecordedPairSpan D ψ w) :
    RecordedPairSpan (D ∪ H.faultColumns) (onPair (eval (addressedSUM order)) ψ)
      (onPair (evalHistory H.steps) w) := by
  intro s
  rw [onPair_recordSlice]
  exact H.mem_handoff D ψ (hw s)

section LocalResponses

variable {A B R S T L M : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype M]

/-- Joint encoding or recorded output assembled over a common,
possibly entangled, logical coefficient array. -/
def joinKets (C : A → U → ℂ) (D : B → U → ℂ) (ψ : R × (A × B) → ℂ) :
    R × W → ℂ :=
  fun y => ∑ ab : A × B, ψ (y.1, ab) *
    (C ab.1 (fun i => y.2 (none, i)) * D ab.2 (fun i => y.2 (some (), i)))

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem joinKets_apply (C : A → U → ℂ) (D : B → U → ℂ)
    (ψ : R × (A × B) → ℂ) (r : R) (u v : U) :
    joinKets C D ψ (r, wireWords u v) =
      ∑ ab : A × B, ψ (r, ab) * (C ab.1 u * D ab.2 v) := rfl

/-- A single local response is certified simultaneously for all
encoded labels, using the same Kraus amplitudes. Separate per-label
certificates would permit leaking the logical label to the records. -/
structure LocalResponse (Q E J : Type) [Fintype J] (D : Finset I) (C : Q → U → ℂ)
    (K : Matrix (E × U) U ℂ) where
  x : J → U
  z : J → U
  xSupport : ∀ j, wordSupport (x j) ⊆ D
  zSupport : ∀ j, wordSupport (z j) ⊆ D
  amp : J → E → ℂ
  evaluate : ∀ q e u, K.mulVec (C q) (e, u) =
    ∑ j, amp j e * (QuditPauli.phaseChar p (z j ⬝ᵥ (u - x j)) * C q (u - x j))

/-- The rectangular local matrices act on separate data blocks,
while both retained records appear in the joint output index. -/
def applyLocalPair (K : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (ψ : R × W → ℂ) : (R × (S × T)) × W → ℂ :=
  fun y => ∑ uv : U × U,
    (K (y.1.2.1, fun i => y.2 (none, i)) uv.1 *
      N (y.1.2.2, fun i => y.2 (some (), i)) uv.2) *
      ψ (y.1.1, wireWords uv.1 uv.2)

/-- The circuit may run the control recovery before the target
recovery. The first output word and its record are spectators of
the second local map, even for an entangled input. -/
theorem applyLocalPair_targetAfterControl (K : Matrix (S × U) U ℂ)
    (N : Matrix (T × U) U ℂ) (ψ : R × W → ℂ)
    (r : R) (s : S) (t : T) (u v : U) :
    applyLocalPair K N ψ ((r, (s, t)), wireWords u v) =
      N.mulVec (fun y => K.mulVec (fun x => ψ (r, wireWords x y)) (s, u)) (t, v) := by
  simp only [applyLocalPair, wireWords_none, wireWords_some, Matrix.mulVec, dotProduct, mul_sum]
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem applyLocalPair_joinKets (K : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (C : A → U → ℂ) (D : B → U → ℂ) (ψ : R × (A × B) → ℂ)
    (r : R) (s : S) (t : T) (u v : U) :
    applyLocalPair K N (joinKets C D ψ) ((r, (s, t)), wireWords u v) =
      ∑ ab : A × B, ψ (r, ab) * (K.mulVec (C ab.1) (s, u) * N.mulVec (D ab.2) (t, v)) := by
  simp only [applyLocalPair, wireWords_none, wireWords_some, joinKets_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ab _
  simp only [Matrix.mulVec, dotProduct, sum_mul, mul_sum]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u' _
  apply sum_congr rfl
  intro v' _
  ring

/-- The correlated physical ket is given by a coherent sum in the
original data and record indices, not just by agreement of probabilities. -/
theorem applyLocalPair_response {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT : Finset I}
    (c : LocalResponse A S L DC C K) (d : LocalResponse B T M DT D N)
    (ψ : R × (A × B) → ℂ) (r : R) (s : S) (t : T) (w : W) :
    applyLocalPair K N (joinKets C D ψ) ((r, (s, t)), w) =
      ∑ jk : L × M, (c.amp jk.1 s * d.amp jk.2 t) *
        onPair (QuditPauli.toMatrix (pairWeyl (c.x jk.1) (c.z jk.1) (d.x jk.2) (d.z jk.2)))
          (joinKets C D ψ) (r, w) := by
  obtain ⟨u, v, rfl⟩ := wireWords_surjective w
  simp only [applyLocalPair_joinKets, c.evaluate, d.evaluate, onPair_pairWeyl, joinKets_apply,
    sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro ab _
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem localResponses_recordedPairSpan {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT : Finset I}
    (c : LocalResponse A S L DC C K) (d : LocalResponse B T M DT D N)
    (ψ : R × (A × B) → ℂ) :
    RecordedPairSpan (DC ∪ DT) (joinKets C D ψ) (applyLocalPair K N (joinKets C D ψ)) := by
  rintro ⟨s, t⟩
  have heq : (fun y : R × W => applyLocalPair K N (joinKets C D ψ) ((y.1, (s, t)), y.2)) =
      ∑ jk : L × M, (c.amp jk.1 s * d.amp jk.2 t) •
        onPair (QuditPauli.toMatrix (pairWeyl (c.x jk.1) (c.z jk.1) (d.x jk.2) (d.z jk.2)))
          (joinKets C D ψ) := by
    funext ⟨r, w⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      applyLocalPair_response c d ψ r s t w
  rw [heq]
  apply Submodule.sum_mem
  intro jk _
  apply Submodule.smul_mem
  exact generator_mem _ _ (pairWeyl_support (c.xSupport jk.1) (c.zSupport jk.1)
    (d.xSupport jk.2) (d.zSupport jk.2))

end LocalResponses


section SharedAmplitudes

local notation "Env" => OtherPorts I p

/-- Finite enumeration of all supported Weyl labels. Using a subtype
ensures that every coefficient in the full sum has the certified support. -/
def SupportedLabels (D : Finset I) :=
  {az : U × U // wordSupport az.1 ⊆ D ∧ wordSupport az.2 ⊆ D}

noncomputable instance (D : Finset I) : Fintype (SupportedLabels (p := p) D) := by
  classical
  unfold SupportedLabels
  infer_instance

/-- Realize a whole coefficient array and keep the two older banks.
The reference variable does not occur in the coefficient array. -/
noncomputable def responseArray {R : Type} (D : Finset I) (ψ : R × U → ℂ) :
    (SupportedLabels (p := p) D → Env × Env → ℂ) →ₗ[ℂ]
      ((R × (Env × Env)) × U → ℂ) where
  toFun κ y := ∑ az, κ az y.1.2 * dataWeyl az.val.1 az.val.2 ψ (y.1.1, y.2)
  map_add' κ τ := by
    funext y
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' b κ := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_sum, RingHom.id_apply]

/-- Apply the stitched-span certificate once, with the entire
logical-label family stored coherently in the reference. This
recovers one response array, not a separately chosen array per label. -/
theorem stitched_responseArray {R : Type} (D : Finset I) (ψ : R × U → ℂ)
    {w : (R × Env) × Output I p → ℂ} (hw : w ∈ stitchedWeylSpan D ψ) :
    keepBothEarlier w ∈ (responseArray D ψ).range := by
  classical
  change w ∈ (responseArray D ψ).range.comap keepBothEarlier
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  let j : SupportedLabels (p := p) D := ⟨(a, z), ha, hz⟩
  change keepBothEarlier (bothSpectators (dataWeyl a z ψ) η) ∈ (responseArray D ψ).range
  rw [keepBothEarlier_dataWeyl]
  refine ⟨fun az => if az = j then η else 0, ?_⟩
  funext y
  simp only [responseArray, LinearMap.coe_mk, AddHom.coe_mk, ite_apply, Pi.zero_apply,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp only [j, dataWeyl, attachAux]
  ring

/-- Closing the one-block interface requires equality with the actual
rectangular matrix on all encoded labels. Once that equality is proved,
the stitched support theorem supplies the shared label-independent data. -/
theorem localResponse_of_stitched {Q : Type} (D : Finset I) (C : Q → U → ℂ)
    (K : Matrix ((Env × Env) × U) U ℂ)
    {w : (Q × Env) × Output I p → ℂ}
    (hw : w ∈ stitchedWeylSpan D (fun y : Q × U => C y.1 y.2))
    (hK : ∀ q e u, K.mulVec (C q) (e, u) = keepBothEarlier w ((q, e), u)) :
    Nonempty (LocalResponse Q (Env × Env) (SupportedLabels (p := p) D) D C K) := by
  obtain ⟨κ, hκ⟩ := stitched_responseArray D _ hw
  exact ⟨{
    x := fun az => az.val.1
    z := fun az => az.val.2
    xSupport := fun az => az.property.1
    zSupport := fun az => az.property.2
    amp := κ
    evaluate := fun q e u => (hK q e u).trans (congrFun hκ.symm ((q, e), u)) }⟩

end SharedAmplitudes


section PhysicalResponses

open RecoveryFaultLocations QuantumCircuit
local notation "Env" => OtherPorts I p

noncomputable local instance : Fintype Env := inferInstance

variable {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
  {waitsX waitsZ : List (PrivateReports.Site I p)}

/-- Apply the two selected *final* records and preserve both
workspaces. The optional incoming error is an actual Weyl action
before the first extraction, not an update to a classical report. -/
noncomputable def selectedRecovery {R : Type}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U) (rX rZ : Raw I p) :
    (R × U → ℂ) →ₗ[ℂ] ((R × (Env × Env)) × U → ℂ) :=
  keepBothEarlier.comp ((selectBothFinal rX rZ).comp
    ((dualHalfRun HZ TZ c bZ).comp (keepEarlierPorts.comp
      ((runHalfInput B bX (evalHistory HX.steps) (evalHistory TX.steps)).comp
        (wordAction (QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)))))))

theorem selectedRecovery_slice {R : Type}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U) (rX rZ : Raw I p) (ψ : R × U → ℂ)
    (r : R) (u : U) (k : Env × Env) :
    selectedRecovery HX TX HZ TZ c e z bX bZ rX rZ ψ ((r, k), u) =
      selectedRecovery HX TX HZ TZ c e z bX bZ rX rZ (fun y : Unit × U => ψ (r, y.2))
        (((), k), u) := by
  let V := QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)
  let Y := outputSplit.symm (u, k.2)
  change (if earlierRaw k.1 = rX ∧ PrivateReports.readRaw Y = rZ then
    dualHalfRun HZ TZ c bZ (keepEarlierPorts
      (runHalfInput B bX (evalHistory HX.steps) (evalHistory TX.steps) (wordAction V ψ)))
      ((r, k.1), Y) else 0) =
    if earlierRaw k.1 = rX ∧ PrivateReports.readRaw Y = rZ then
      dualHalfRun HZ TZ c bZ (keepEarlierPorts
        (runHalfInput B bX (evalHistory HX.steps) (evalHistory TX.steps)
          (wordAction V (fun y : Unit × U => ψ (r, y.2))))) (((), k.1), Y) else 0
  by_cases h : earlierRaw k.1 = rX ∧ PrivateReports.readRaw Y = rZ
  · simp only [ite_eq_left h]
    conv_lhs => rw [dualHalfRun_referencewise (R := R × Env) HZ TZ c bZ]
    conv_rhs => rw [dualHalfRun_referencewise (R := Unit × Env) HZ TZ c bZ]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- Convert the very same referencewise physical operation to a
rectangular matrix on one block. No physical selector is replaced. -/
noncomputable def selectedRecoveryMatrix
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U) (rX rZ : Raw I p) :
    Matrix ((Env × Env) × U) U ℂ := by
  classical
  let _ : Fintype (Env × Env) := inferInstance
  exact LinearMap.toMatrix' {
    toFun := fun f y => selectedRecovery HX TX HZ TZ c e z bX bZ rX rZ
      (fun a : Unit × U => f a.2) (((), y.1), y.2)
    map_add' := by
      intro f g
      funext y
      exact congrFun (map_add (selectedRecovery HX TX HZ TZ c e z bX bZ rX rZ)
        (fun a : Unit × U => f a.2) (fun a : Unit × U => g a.2)) (((), y.1), y.2)
    map_smul' := by
      intro b f
      funext y
      exact congrFun (map_smul (selectedRecovery HX TX HZ TZ c e z bX bZ rX rZ) b
        (fun a : Unit × U => f a.2)) (((), y.1), y.2) }

theorem selectedRecoveryMatrix_eval {R : Type}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U) (rX rZ : Raw I p) (ψ : R × U → ℂ)
    (r : R) (u : U) (k : Env × Env) :
    (selectedRecoveryMatrix HX TX HZ TZ c e z bX bZ rX rZ).mulVec
      (fun x => ψ (r, x)) (k, u) =
      selectedRecovery HX TX HZ TZ c e z bX bZ rX rZ ψ ((r, k), u) := by
  rw [selectedRecovery_slice HX TX HZ TZ c e z bX bZ rX rZ ψ r u k]
  unfold selectedRecoveryMatrix
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem selectedRecovery_localResponse {Q : Type}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : U) (rX rZ : Raw I p)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set U))
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set U))
    (f : Q → U → ℂ) (hf : ∀ y : Q × U, f y.1 y.2 ≠ 0 → y.2 ∈ B)
    (hFourier : ∀ y : Q × U,
      wordAction (weightedFourierCircuit p c).op (fun x => f x.1 x.2) y ≠ 0 → y.2 ∈ C) :
    let D := ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates
    Nonempty (LocalResponse Q (Env × Env) (SupportedLabels (p := p) D) D f
      (selectedRecoveryMatrix HX TX HZ TZ c e z bX bZ rX rZ)) := by
  intro D
  let ψ : Q × U → ℂ := fun y => f y.1 y.2
  have hw := stitched_extraction_tail_histories HX TX HZ TZ c e z bX bZ he hX hz hZ
    ψ hf hFourier rX rZ
  refine localResponse_of_stitched D f _ hw ?_
  intro q k u
  rw [show f q = fun x => ψ (q, x) from rfl, selectedRecoveryMatrix_eval]
  have hW : wordAction (QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)) ψ =
      dataWeyl e z ψ := by
    funext ⟨r, x⟩
    change (QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)).mulVec
      (fun t => ψ (r, t)) x = _
    rw [pauli_mulVec]
    simp [dataWeyl]
  simp only [selectedRecovery, LinearMap.comp_apply, hW]
  rw [runHalfInput_weyl B e z bX _ _ ψ hf, selectBothFinal_dualHalfRun]

/-- The physical polynomial encoding supplies the two support
hypotheses; no claim about separate logical-label-dependent recovery
maps is needed. The margins apply to the actual selected histories. -/
theorem selectedPolynomialRecovery_localResponse
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) {degree : ℕ}
    (hd : degree < Fintype.card I)
    (HX : ExtractionHistory sX p)
    (TX : TailHistory (reedSolomon α (degree + 1)) qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p)
    (TZ : TailHistory (reedSolomon α (Fintype.card I - degree)) qZ sZ.order waitsZ)
    (e z bX bZ : U) (rX rZ : Raw I p)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (degree + 1) : Set U))
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (Fintype.card I - degree) : Set U)) :
    let D := ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates
    Nonempty (LocalResponse (ZMod p) (Env × Env) (SupportedLabels (p := p) D) D
      (polynomialLabelKet α hα₀ degree)
      (selectedRecoveryMatrix HX TX HZ TZ (polynomialFourierWeights p α hα hα₀)
        e z bX bZ rX rZ)) := by
  apply selectedRecovery_localResponse HX TX HZ TZ _ e z bX bZ rX rZ he hX hz hZ
  · intro ⟨a, x⟩ hx
    have ha : x - (fun _ => a) ∈ zeroLabelCode α hα₀ degree := by
      by_contra h
      apply hx
      rw [polynomialLabelKet, syndromeTarget, ite_eq_right
        (show x - (fun _ => a) ∉ (zeroLabelCode α hα₀ degree).toAddSubgroup from h)]
    obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α hα₀ degree a x).mp ha
    exact mem_reedSolomon.mpr ⟨f.poly,
      (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt
        (by exact_mod_cast Nat.lt_succ_self degree), hf⟩
  · rintro ⟨a, x⟩ hx
    by_contra h
    apply hx
    change (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op.mulVec
      (polynomialLabelKet α hα₀ degree a) x = 0
    rw [polynomialFourier_labelKet_apply α hα hα₀ hd, ite_eq_right h]

end PhysicalResponses

/-- The selected incoming frames and marked gate columns form one
coordinate set at the next logical boundary, with both recovery
workspaces and any input reference still present. -/
theorem history_localResponses_encodedHandoff {R S T L M : Type}
    [Finite R] [Fintype L] [Fintype M] {order : List I} (H : History order p)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ} {DC DT : Finset I}
    (c : LocalResponse (ZMod p) S L DC (polynomialLabelKet α hα₀ degree) K)
    (d : LocalResponse (ZMod p) T M DT (polynomialLabelKet α hα₀ degree) N)
    (ψ : R × (ZMod p × ZMod p) → ℂ) :
    RecordedPairSpan ((DC ∪ DT) ∪ H.faultColumns)
      (encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))))
      (onPair (evalHistory H.steps) (applyLocalPair K N (encodedPair α hα₀ degree ψ))) := by
  have heq : joinKets (polynomialLabelKet α hα₀ degree)
      (polynomialLabelKet α hα₀ degree) ψ = encodedPair α hα₀ degree ψ := rfl
  have hy := localResponses_recordedPairSpan c d ψ
  rw [heq] at hy
  have hz := history_recordedHandoff H (DC ∪ DT) _ _ hy
  rwa [sum_encodedPair order hn hall α hα₀ degree ψ] at hz

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
