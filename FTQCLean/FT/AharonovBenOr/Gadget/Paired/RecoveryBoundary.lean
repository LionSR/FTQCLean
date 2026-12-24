/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CleanRecovery

/-!
# Recovery records before and after the SUM

Records of the leading recovery at the transversal SUM, and the clean terminal correction after it.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RepeatedExtraction RecoveryFaultSets RecoveryLaneFault

/-!
## Retained recovery records at the transversal SUM input

Paulis on the two incoming blocks are embedded in their addressed wire
order. Reindexing a selected recovery output does not trace its records,
and the support union charges a coordinate once even when both input
blocks carry an error there.
-/

section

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

end

/-!
## Clean terminal correction after a noisy two-block SUM

Correct both output blocks without discarding either earlier recovery
workspace. The terminal factorization uses one coherent amplitude
array for all logical input/reference indices, including entangled
inputs on the two blocks.
-/

section

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations QuantumCircuit

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p

/-- Both independent block words are read from the same addressed
Pauli. No phase variable is dropped when passing to their product. -/
theorem splitPauli {R : Type} (P : QuditPauli p (Wire I)) (ψ : R × W → ℂ) :
    onPair (QuditPauli.toMatrix P) ψ =
      QuditPauli.phaseChar p P.phase •
        onPair (QuditPauli.toMatrix
          (pairWeyl (fun i => P.x (none, i)) (fun i => P.z (none, i))
            (fun i => P.x (some (), i)) (fun i => P.z (some (), i)))) ψ := by
  let Q := pairWeyl (fun i => P.x (none, i)) (fun i => P.z (none, i))
    (fun i => P.x (some (), i)) (fun i => P.z (some (), i))
  have ex : Q.x = P.x := by
    funext ⟨j, i⟩
    cases j with
    | none => rfl
    | some j => cases j; rfl
  have ez : Q.z = P.z := by
    funext ⟨j, i⟩
    cases j with
    | none => rfl
    | some j => cases j; rfl
  funext ⟨r, w⟩
  change (QuditPauli.toMatrix P).mulVec (fun u => ψ (r, u)) w =
    QuditPauli.phaseChar p P.phase * (QuditPauli.toMatrix Q).mulVec (fun u => ψ (r, u)) w
  rw [pauli_mulVec, pauli_mulVec, ex, ez]
  simp [show Q.phase = 0 from rfl, mul_assoc]

theorem splitPauli_support {D : Finset I} {P : QuditPauli p (Wire I)}
    (hP : P.support ⊆ region D) (j : Option Unit) :
    wordSupport (fun i => P.x (j, i)) ⊆ D ∧ wordSupport (fun i => P.z (j, i)) ⊆ D := by
  constructor
  · intro i hi
    exact (mem_region D (j, i)).mp (hP (GenPauli.mem_support.mpr
      (Or.inl ((mem_wordSupport (fun k => P.x (j, k)) i).mp hi))))
  · intro i hi
    exact (mem_region D (j, i)).mp (hP (GenPauli.mem_support.mpr
      (Or.inr ((mem_wordSupport (fun k => P.z (j, k)) i).mp hi))))

section Terminal

variable {A B R S T F : Type} [Fintype A] [Fintype B]

/-- A one-block terminal certificate with a common logical-label
independent record amplitude for every admissible pair of errors. -/
structure LocalTerminal (Q E : Type) (D : Finset I) (C : Q → U → ℂ)
    (K : Matrix (E × U) U ℂ) where
  amp : U → U → E → ℂ
  evaluate : ∀ a z, wordSupport a ⊆ D → wordSupport z ⊆ D →
    ∀ q e u, K.mulVec (fun x => QuditPauli.phaseChar p (z ⬝ᵥ (x - a)) * C q (x - a))
      (e, u) = C q u * amp a z e

/-- All terminal records can carry coherence with one another and
with older records, but factor from the prescribed data/reference ket. -/
def terminalFactor (ψ : R × W → ℂ) : (S × T → ℂ) →ₗ[ℂ] ((R × (S × T)) × W → ℂ) where
  toFun η y := ψ (y.1.1, y.2) * η y.1.2
  map_add' a b := by
    funext y
    exact mul_add _ _ _
  map_smul' a b := by
    funext y
    exact mul_left_comm _ _ _

def applyLocalPairLinear (K : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ) :
    (R × W → ℂ) →ₗ[ℂ] ((R × (S × T)) × W → ℂ) where
  toFun := applyLocalPair K N
  map_add' a b := by
    funext y
    simp only [applyLocalPair, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c a := by
    funext y
    simp only [applyLocalPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro x _
    ring

theorem onPair_pairWeyl_joinKets (C : A → U → ℂ) (D : B → U → ℂ)
    (ψ : R × (A × B) → ℂ) (a z b t : U) :
    onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (joinKets C D ψ) =
      joinKets (fun q x => QuditPauli.phaseChar p (z ⬝ᵥ (x - a)) * C q (x - a))
        (fun q x => QuditPauli.phaseChar p (t ⬝ᵥ (x - b)) * D q (x - b)) ψ := by
  funext ⟨r, w⟩
  obtain ⟨u, v, rfl⟩ := wireWords_surjective w
  simp only [onPair_pairWeyl, joinKets_apply, mul_sum]
  apply sum_congr rfl
  intro ab _
  ring

theorem localTerminal_pairWeyl
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT : Finset I}
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (c : LocalTerminal A S DC C K) (d : LocalTerminal B T DT D N)
    (ψ : R × (A × B) → ℂ) {a z b t : U}
    (ha : wordSupport a ⊆ DC) (hz : wordSupport z ⊆ DC)
    (hb : wordSupport b ⊆ DT) (ht : wordSupport t ⊆ DT) :
    applyLocalPair K N (onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (joinKets C D ψ)) =
      terminalFactor (joinKets C D ψ) (fun y => c.amp a z y.1 * d.amp b t y.2) := by
  rw [onPair_pairWeyl_joinKets]
  funext ⟨⟨r, s, k⟩, w⟩
  obtain ⟨u, v, rfl⟩ := wireWords_surjective w
  rw [applyLocalPair_joinKets]
  simp only [c.evaluate a z ha hz, d.evaluate b t hb ht, terminalFactor,
    LinearMap.coe_mk, AddHom.coe_mk, joinKets_apply, sum_mul]
  apply sum_congr rfl
  intro ab _
  ring

theorem localTerminals_correctSpan
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT E : Finset I}
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (c : LocalTerminal A S DC C K) (d : LocalTerminal B T DT D N)
    (hC : E ⊆ DC) (hD : E ⊆ DT) (ψ : R × (A × B) → ℂ)
    {v : R × W → ℂ} (hv : v ∈ pairSpan E (joinKets C D ψ)) :
    applyLocalPair K N v ∈ (terminalFactor (S := S) (T := T) (joinKets C D ψ)).range := by
  change v ∈ (terminalFactor (S := S) (T := T) (joinKets C D ψ)).range.comap
    (applyLocalPairLinear K N)
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨P, hP, rfl⟩
  change applyLocalPairLinear K N (onPair (QuditPauli.toMatrix P) (joinKets C D ψ)) ∈
    (terminalFactor (joinKets C D ψ)).range
  rw [splitPauli, map_smul]
  apply Submodule.smul_mem
  obtain ⟨ha, hz⟩ := splitPauli_support hP none
  obtain ⟨hb, ht⟩ := splitPauli_support hP (some ())
  change applyLocalPair K N _ ∈ (terminalFactor (joinKets C D ψ)).range
  rw [localTerminal_pairWeyl c d ψ (ha.trans hC) (hz.trans hC) (hb.trans hD) (ht.trans hD)]
  exact LinearMap.mem_range_self _ _

/-- Previous physical workspaces need not be independent of either
terminal workspace. The factorization is for their joint record. -/
theorem localTerminals_correctRecordedSpan
    {C : A → U → ℂ} {D : B → U → ℂ} {DC DT E : Finset I}
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ}
    (c : LocalTerminal A S DC C K) (d : LocalTerminal B T DT D N)
    (hC : E ⊆ DC) (hD : E ⊆ DT) (ψ : R × (A × B) → ℂ)
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan E (joinKets C D ψ) v) :
    ∃ η : F → S × T → ℂ, ∀ r f s t w,
      applyLocalPair K N v (((r, f), (s, t)), w) =
        joinKets C D ψ (r, w) * η f (s, t) := by
  classical
  have h (f : F) := localTerminals_correctSpan c d hC hD ψ (hv f)
  choose η hη using h
  refine ⟨η, ?_⟩
  intro r f s t w
  exact (congrFun (hη f) ((r, (s, t)), w)).symm

end Terminal

section PhysicalTerminal

noncomputable local instance terminalEnvFintype : Fintype Env := inferInstance

/-- Parameters of one actual fault-free correction of a block.
The target states and reserves are the native, already loaded ones. -/
structure TerminalBlock (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  bitCode : LinearCode (ZMod p) I
  phaseCode : LinearCode (ZMod p) I
  bitRadius : ℕ
  phaseRadius : ℕ
  bitSchedule : Schedule I
  phaseSchedule : Schedule I
  weights : I → (ZMod p)ˣ
  bitReserve : RepeatedExtraction.Word I p
  phaseReserve : RepeatedExtraction.Word I p

noncomputable def TerminalBlock.run {R : Type} (b : TerminalBlock I p) :
    (R × U → ℂ) →ₗ[ℂ] ((R × (Env × Env)) × U → ℂ) :=
  keepBothEarlier.comp (cleanWeylKet b.bitCode b.phaseCode b.bitRadius b.phaseRadius
    b.bitSchedule b.phaseSchedule b.weights b.bitReserve b.phaseReserve)

theorem TerminalBlock.run_slice {R : Type} (b : TerminalBlock I p)
    (ψ : R × U → ℂ) (r : R) (u : U) (k : Env × Env) :
    b.run ψ ((r, k), u) = b.run (fun y : Unit × U => ψ (r, y.2)) (((), k), u) := rfl

theorem TerminalBlock.run_jointPair {R : Type} [Fintype R] (b : TerminalBlock I p)
    (v w : R × U → ℂ) : jointPair (b.run v) (b.run w) = jointPair v w := by
  simp only [TerminalBlock.run, LinearMap.comp_apply, keepBothEarlier_jointPair,
    cleanWeylKet_jointPair]

noncomputable def TerminalBlock.matrix (b : TerminalBlock I p) :
    Matrix ((Env × Env) × U) U ℂ :=
  LinearMap.toMatrix' {
    toFun := fun f y => b.run (fun a : Unit × U => f a.2) (((), y.1), y.2)
    map_add' := by
      intro f g
      funext y
      exact congrFun (map_add b.run (fun a : Unit × U => f a.2)
        (fun a : Unit × U => g a.2)) (((), y.1), y.2)
    map_smul' := by
      intro c f
      funext y
      exact congrFun (map_smul b.run c (fun a : Unit × U => f a.2)) (((), y.1), y.2) }

theorem TerminalBlock.matrix_eval {R : Type} (b : TerminalBlock I p)
    (ψ : R × U → ℂ) (r : R) (u : U) (k : Env × Env) :
    b.matrix.mulVec (fun x => ψ (r, x)) (k, u) = b.run ψ ((r, k), u) := by
  rw [b.run_slice ψ r u k, TerminalBlock.matrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem TerminalBlock.matrix_crossPair (b : TerminalBlock I p) (v w : U → ℂ) :
    (∑ k : (Env × Env) × U, star (b.matrix.mulVec v k) * b.matrix.mulVec w k) =
      ∑ x : U, star (v x) * w x := by
  have h := b.run_jointPair (fun y : Unit × U => v y.2) (fun y : Unit × U => w y.2)
  simp only [jointPair, slicePair, Fintype.sum_prod_type, Fintype.sum_unique] at h
  rw [Fintype.sum_prod_type]
  simp_rw [b.matrix_eval (fun y : Unit × U => v y.2) (),
    b.matrix_eval (fun y : Unit × U => w y.2) ()]
  simpa only [Fintype.sum_prod_type] using h

/-- The two terminal matrices run the actual control and target
recoveries, with the full control record and word passed as
spectators of the target recovery. -/
theorem terminalMatrices_run {R : Type} (c d : TerminalBlock I p)
    (ψ : R × W → ℂ) (r : R) (s t : Env × Env) (u v : U) :
    applyLocalPair c.matrix d.matrix ψ ((r, (s, t)), wireWords u v) =
      d.run (fun y : (R × (Env × Env) × U) × U =>
        c.run (fun x : (R × U) × U => ψ (x.1.1, wireWords x.2 x.1.2))
          (((y.1.1, y.2), y.1.2.1), y.1.2.2)) (((r, s, u), t), v) := by
  rw [applyLocalPair_targetAfterControl]
  rw [← d.matrix_eval]
  congr 1
  funext y
  rw [← c.matrix_eval]

/-- No branch is selected by the output corrections. Their joint
pairing preserves the input pairing, even for a bad incoming history. -/
theorem terminalMatrices_slicePair {R : Type} (c d : TerminalBlock I p)
    (ψ φ : R × W → ℂ) (r r' : R) :
    (∑ su : (Env × Env) × U, ∑ tv : (Env × Env) × U,
      star (applyLocalPair c.matrix d.matrix ψ ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
      applyLocalPair c.matrix d.matrix φ ((r', (su.1, tv.1)), wireWords su.2 tv.2)) =
      ∑ u : U, ∑ v : U, star (ψ (r, wireWords u v)) * φ (r', wireWords u v) := by
  simp_rw [applyLocalPair_targetAfterControl]
  simp_rw [d.matrix_crossPair]
  rw [sum_comm]
  simp_rw [c.matrix_crossPair]
  exact sum_comm

noncomputable local instance terminalDoubleEnvFintype : Fintype (Env × Env) := inferInstance

/-- A fixed incoming history can be subnormalized. When the reference
ket is normalized, the joint terminal record carries exactly the
incoming mass, not a product of two independently assigned weights. -/
theorem terminalMatrices_factoredMass {R : Type} [Fintype R]
    (c d : TerminalBlock I p) (ψ v : R × W → ℂ)
    (η : (Env × Env) × (Env × Env) → ℂ)
    (hv : ∀ r s t u, applyLocalPair c.matrix d.matrix v ((r, (s, t)), u) =
      ψ (r, u) * η (s, t))
    (hψ : (∑ r : R, ∑ u : U, ∑ w : U, star (ψ (r, wireWords u w)) *
      ψ (r, wireWords u w)) = 1) :
    (∑ s : Env × Env, ∑ t : Env × Env, star (η (s, t)) * η (s, t)) =
      ∑ r : R, ∑ u : U, ∑ w : U, star (v (r, wireWords u w)) * v (r, wireWords u w) := by
  let G (r : R) (u w : U) := star (ψ (r, wireWords u w)) * ψ (r, wireWords u w)
  let J (s t : Env × Env) := star (η (s, t)) * η (s, t)
  have h (r : R) :=
    terminalMatrices_slicePair c d v v r r
  have heq (r : R) (su tv : (Env × Env) × U) :
      star (applyLocalPair c.matrix d.matrix v
        ((r, (su.1, tv.1)), wireWords su.2 tv.2)) *
        applyLocalPair c.matrix d.matrix v
          ((r, (su.1, tv.1)), wireWords su.2 tv.2) =
        J su.1 tv.1 * G r su.2 tv.2 := by
    simp only [hv, star_mul, J, G]
    ring
  simp_rw [heq] at h
  simp only [Fintype.sum_prod_type (α₁ := Env × Env) (α₂ := U)] at h
  have comm (r : R) (s : Env × Env) :
      (∑ u : U, ∑ t : Env × Env, ∑ w : U, J s t * G r u w) =
        ∑ t : Env × Env, ∑ u : U, ∑ w : U, J s t * G r u w := sum_comm
  simp_rw [comm, ← mul_sum] at h
  have hr (r : R) :
      (∑ s : Env × Env, ∑ t : Env × Env, J s t) * (∑ u : U, ∑ w : U, G r u w) =
        ∑ u : U, ∑ w : U, star (v (r, wireWords u w)) * v (r, wireWords u w) := by
    simpa only [sum_mul] using h r
  have h' := sum_congr (s₁ := (univ : Finset R)) rfl fun r _ => hr r
  rw [← mul_sum, show (∑ r : R, ∑ u : U, ∑ w : U, G r u w) = 1 from hψ, mul_one] at h'
  exact h'

/-- The encoded family must live in the two specified code frames.
These are tests on each physical codeword and its Fourier image, not
on the probabilities of recording any particular syndrome. -/
structure TerminalBlock.Fits {Q : Type} (b : TerminalBlock I p) (D : Finset I)
    (C : Q → U → ℂ) : Prop where
  bitBudget : D.card ≤ b.bitRadius
  phaseBudget : D.card ≤ b.phaseRadius
  bitDistance : ((2 * b.bitRadius + 1 : ℕ) : ℕ∞) ≤
    ClassicalCode.minDist (b.bitCode : Set U)
  phaseDistance : ((2 * b.phaseRadius + 1 : ℕ) : ℕ∞) ≤
    ClassicalCode.minDist (b.phaseCode : Set U)
  bitSupport : ∀ q u, C q u ≠ 0 → u ∈ b.bitCode
  phaseSupport : ∀ q u, (weightedFourierCircuit p b.weights).op.mulVec (C q) u ≠ 0 →
    u ∈ b.phaseCode

noncomputable def TerminalBlock.certificate {Q : Type} (b : TerminalBlock I p)
    {D : Finset I} {C : Q → U → ℂ} (fit : b.Fits D C) :
    LocalTerminal Q (Env × Env) D C b.matrix where
  amp a z y := idealSpectator b.bitCode b.bitRadius a b.bitReserve y.1 *
    idealSpectator b.phaseCode b.phaseRadius (weightedFourierPhaseShift p b.weights z)
      b.phaseReserve y.2
  evaluate := by
    intro a z ha hz q k u
    let ψ : Q × U → ℂ := fun y => C y.1 y.2
    have ba : hammingNorm a ≤ b.bitRadius := (hammingNorm_eq_support_card a).trans_le
      ((card_le_card ha).trans fit.bitBudget)
    have bz : hammingNorm z ≤ b.phaseRadius := (hammingNorm_eq_support_card z).trans_le
      ((card_le_card hz).trans fit.phaseBudget)
    have da : ((2 * hammingNorm a + 1 : ℕ) : ℕ∞) ≤ ((2 * b.bitRadius + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 2 * hammingNorm a + 1 ≤ 2 * b.bitRadius + 1 by omega)
    have dz : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ((2 * b.phaseRadius + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show 2 * hammingNorm z + 1 ≤ 2 * b.phaseRadius + 1 by omega)
    change b.matrix.mulVec (fun x => dataWeyl a z ψ (q, x)) (k, u) = _
    rw [b.matrix_eval (dataWeyl a z ψ), TerminalBlock.run, LinearMap.comp_apply]
    rw [cleanWeylKet_dataWeyl b.bitCode b.phaseCode b.bitRadius b.phaseRadius b.bitSchedule
      b.phaseSchedule b.weights a z b.bitReserve b.phaseReserve ba bz (da.trans fit.bitDistance)
      (dz.trans fit.phaseDistance) ψ (fun y => fit.bitSupport y.1 y.2)
      (fun y => fit.phaseSupport y.1 y.2)]
    have h := (outputSplit (I := I) (p := p)).apply_symm_apply (u, k.2)
    change ψ (q, (outputSplit (outputSplit.symm (u, k.2))).1) *
      (idealSpectator b.bitCode b.bitRadius a b.bitReserve k.1 *
        idealSpectator b.phaseCode b.phaseRadius (weightedFourierPhaseShift p b.weights z)
          b.phaseReserve (outputSplit (outputSplit.symm (u, k.2))).2) = _
    rw [h]

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
/-- Entrywise trace of the terminal output, including cross terms
between separately certified histories of the same input. -/
theorem retainedFactor_trace {R S : Type} [Fintype S]
    (ψ φ : R × W → ℂ) (v w : (R × S) × W → ℂ) (η ξ : S → ℂ)
    (hv : ∀ r s u, v ((r, s), u) = ψ (r, u) * η s)
    (hw : ∀ r s u, w ((r, s), u) = φ (r, u) * ξ s)
    (r r' : R) (u u' : W) :
    (∑ s : S, v ((r, s), u) * star (w ((r', s), u'))) =
      (∑ s : S, η s * star (ξ s)) * (ψ (r, u) * star (φ (r', u'))) := by
  simp only [sum_mul, hv, hw, star_mul]
  apply sum_congr rfl
  intro s _
  ring

set_option maxHeartbeats 800000 in
-- The dependent polynomial-code and recovery-workspace indices need extra elaboration.
/-- In a fixed rectangular history, clean physical output corrections
recover the ideal encoded SUM before any of the older or terminal
records are erased. The residual footprint is charged on both blocks. -/
theorem history_then_cleanTerminals
    {R S T L M : Type} [Finite R] [Fintype L] [Fintype M]
    {order : List I} (H : History order p)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : U) (hα₀ : ∀ i, α i ≠ 0) (degree : ℕ)
    {K : Matrix (S × U) U ℂ} {N : Matrix (T × U) U ℂ} {DC DT : Finset I}
    (c : LocalResponse (ZMod p) S L DC (polynomialLabelKet α hα₀ degree) K)
    (d : LocalResponse (ZMod p) T M DT (polynomialLabelKet α hα₀ degree) N)
    (c' d' : TerminalBlock I p)
    (hc : c'.Fits ((DC ∪ DT) ∪ H.faultColumns) (polynomialLabelKet α hα₀ degree))
    (hd : d'.Fits ((DC ∪ DT) ∪ H.faultColumns) (polynomialLabelKet α hα₀ degree))
    (ψ : R × (ZMod p × ZMod p) → ℂ) :
    let out := encodedPair α hα₀ degree (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))
    let v := onPair (evalHistory H.steps) (applyLocalPair K N (encodedPair α hα₀ degree ψ))
    ∃ η : (S × T) → (Env × Env) × (Env × Env) → ℂ, ∀ r f s t w,
      applyLocalPair c'.matrix d'.matrix v (((r, f), (s, t)), w) =
        out (r, w) * η f (s, t) := by
  intro out v
  have hv := history_localResponses_encodedHandoff H hn hall α hα₀ degree c d ψ
  exact localTerminals_correctRecordedSpan (c'.certificate hc) (d'.certificate hd)
    (Subset.rfl) (Subset.rfl) (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))) hv

end PhysicalTerminal

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
