/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryMultiTargetWeyl

/-!
# Weyl faults in the supplied targets

Exact propagation of a Weyl fault in one marked target, and coordinates for two targets.
-/

/-!
## Weyl coordinates for two supplied syndrome targets

Connect the marked loader to the exact full-bank Weyl formula,
retaining the common Pauli phase. The decoder radii concern each
dit report separately and the *sum* of phases at the next half.
-/

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryPairWeylBank

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryResourceBoundary RecoveryCoherentMarkedTarget
open RecoveryMultiTargetWeyl RecoveryTargetPartition
open RecoveryFaultSets
open RecoveryFaultLocations (Schedule idealSpectator)
open FactoryTargetPair PreparedFactory ManyBody

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "P" => QuditPauli p I
local notation "Pair" j:arg k:arg => ({i : I // i ∈ ({j, k} : Finset I)} → W)

/-- Two distinct supplied labels; all other copies have no input shift. -/
def profile (j k : I) (a b : W) : Raw :=
  Pi.single j a + Pi.single k b

omit [Fintype I] in
theorem profile_first {j k : I} (h : j ≠ k) (a b : W) :
    profile j k a b j = a := by
  simp only [profile, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h, add_zero]

omit [Fintype I] in
theorem profile_second {j k : I} (h : j ≠ k) (a b : W) :
    profile j k a b k = b := by
  simp only [profile, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm, zero_add]

omit [Fintype I] in
theorem profile_other {j k i : I} (hj : i ≠ j) (hk : i ≠ k) (a b : W) :
    profile j k a b i = 0 := by
  simp only [profile, Pi.add_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hk, add_zero]

/-- Joint phase action in the first report round, not an independence
statement about the two factories. -/
theorem kick_profile (j k : I) (a b : W) :
    phaseKick (profile j k a b) = -(a + b) := by
  classical
  simp only [phaseKick, profile, Pi.add_apply, Finset.sum_add_distrib,
    Finset.sum_pi_single', Finset.mem_univ, ite_true]

/-- Feed the two wavefunctions at exactly their original copy names. -/
noncomputable def pairKet (j k : I) (f g : W → ℂ) : Pair j k → ℂ :=
  fun y => f (y ⟨j, by simp⟩) * g (y ⟨k, by simp⟩)

private theorem split_target_product (C : LinearCode (ZMod p) I) {j k : I} (h : j ≠ k)
    (a b : W) (u : Raw) :
    uniformBank C (u - profile j k a b) =
      (syndromeTarget C.toAddSubgroup (u j - a) * syndromeTarget C.toAddSubgroup (u k - b)) *
        spectators C ({j, k} : Finset I) (fun i => u i.val) := by
  let f (i : I) := syndromeTarget C.toAddSubgroup (u i - profile j k a b i)
  change (∏ i, f i) = _
  rw [← Finset.prod_mul_prod_compl ({j, k} : Finset I) f,
    Finset.prod_insert (by simpa using h), Finset.prod_singleton,
    Finset.prod_subtype (F := inferInstanceAs (Fintype {i : I // i ∉ ({j, k} : Finset I)}))
      ({j, k} : Finset I)ᶜ (fun _ => Finset.mem_compl) f]
  have hs : (∏ i : {i : I // i ∉ ({j, k} : Finset I)}, f i.val) =
      spectators C ({j, k} : Finset I) (fun i => u i.val) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.property
    have hj : i.val ≠ j := fun e => hi (by simp [e])
    have hk : i.val ≠ k := fun e => hi (by simp [e])
    change f i.val = syndromeTarget C.toAddSubgroup (u i.val)
    simp only [f, profile_other hj hk, sub_zero]
  rw [hs]
  simp only [f, profile_first h, profile_second h]

private theorem profile_dot_sum (j k : I) (a b : W) (u : Raw) :
    (∑ i, profile j k a b i ⬝ᵥ u i) = a ⬝ᵥ u j + b ⬝ᵥ u k := by
  classical
  have single (l : I) (v : W) :
      (∑ i, (Pi.single l v : Raw) i ⬝ᵥ u i) = v ⬝ᵥ u l := by
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_dotProduct]
    · simp
  simp only [profile, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib, single]

/-- The allocated complement exactly reproduces the full-bank Weyl
action, up to the product of the declared global Weyl phases. -/
theorem completeBank_pairPauli (C : LinearCode (ZMod p) I) {j k : I} (h : j ≠ k) (U V : P) :
    completeBank C ({j, k} : Finset I)
      (pairKet j k (QuditPauli.toMatrix U *ᵥ syndromeTarget C.toAddSubgroup)
        (QuditPauli.toMatrix V *ᵥ syndromeTarget C.toAddSubgroup)) =
      (QuditPauli.phaseChar p U.phase * QuditPauli.phaseChar p V.phase) •
        shiftedBank C (profile j k U.x V.x) (profile j k U.z V.z) := by
  funext u
  change ((QuditPauli.toMatrix U *ᵥ syndromeTarget C.toAddSubgroup) (u j) *
    (QuditPauli.toMatrix V *ᵥ syndromeTarget C.toAddSubgroup) (u k)) *
    spectators C ({j, k} : Finset I) (fun i => u i.val) = _
  rw [pauli_mulVec, pauli_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, shiftedBank, split_target_product C h,
    profile_dot_sum, profile_first h, profile_second h, AddChar.map_add_eq_mul]
  ring

omit [DecidableEq I] in
private theorem pauli_norm_le (U : P) :
    hammingNorm U.x ≤ U.weight ∧ hammingNorm U.z ≤ U.weight := by
  rw [GenPauli.weight_eq_card_support]
  exact ⟨hammingNorm_le_card_of_forall_notMem fun i hi =>
    not_ne_iff.mp (fun h => hi (GenPauli.mem_support.mpr (Or.inl h))),
    hammingNorm_le_card_of_forall_notMem fun i hi =>
    not_ne_iff.mp (fun h => hi (GenPauli.mem_support.mpr (Or.inr h)))⟩

/-- Sufficient budgets based on the input support sizes. The dit
budget need not charge both copies on each report; the phase budget
does charge both unless a sharper joint witness is available. -/
theorem paired_budget {j k : I} (h : j ≠ k) (U V : P) (e z : W) (qX qZ : ℕ)
    (he : hammingNorm e + max U.weight V.weight ≤ qX)
    (hz : hammingNorm z + U.weight + V.weight ≤ qZ) :
    (∀ i, hammingNorm (profile j k U.x V.x i + e) ≤ qX) ∧
      hammingNorm (phaseKick (profile j k U.z V.z) + z) ≤ qZ := by
  obtain ⟨hUx, hUz⟩ := pauli_norm_le U
  obtain ⟨hVx, hVz⟩ := pauli_norm_le V
  constructor
  · intro i
    by_cases hj : i = j
    · subst i
      rw [profile_first h]
      have hsum := hammingNorm_add_le U.x e
      have hm := le_max_left U.weight V.weight
      omega
    · by_cases hk : i = k
      · subst i
        rw [profile_second h]
        have hsum := hammingNorm_add_le V.x e
        have hm := le_max_right U.weight V.weight
        omega
      · rw [profile_other hj hk, zero_add]
        omega
  · rw [kick_profile]
    have hsum := hammingNorm_add_le (-(U.z + V.z)) z
    rw [hammingNorm_neg] at hsum
    have hp := hammingNorm_add_le U.z V.z
    omega

/-- A sharper joint witness can charge overlapping phase coordinates
once, or remove a coordinate where the two contributions cancel. -/
theorem paired_phase_budget_on (j k : I) (U V : P) (z : W) (D : Finset I) {q : ℕ}
    (h : ∀ i ∉ D, U.z i + V.z i = 0) (hq : phaseBudget D z ≤ q) :
    hammingNorm (phaseKick (profile j k U.z V.z) + z) ≤ q := by
  rw [kick_profile]
  refine (hammingNorm_add_le_phaseBudget D z _ ?_).trans hq
  intro i hi
  by_contra hn
  exact (mem_wordSupport _ _).mp hi (by simp only [Pi.neg_apply, Pi.add_apply, h i hn, neg_zero])

/-- Exact generator specialization of both circuit halves. The
shorter budgets suffice, but users with native correlated witnesses
may instead use `completeBank_pairPauli` and the sharper per-report
hypotheses of the underlying exact theorem. -/
theorem twoHalves_pairPauli (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ e z : W) {j k : I} (h : j ≠ k)
    (U V : P) (he : hammingNorm e + max U.weight V.weight ≤ qX)
    (hz : hammingNorm z + U.weight + V.weight ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂) :
    let a := profile j k U.x V.x
    let t := profile j k U.z V.z
    let f := weightedFourierPhaseShift p c (phaseKick t + z)
    runBank sX sZ C₁ C₂ qX qZ c bX bZ (dataWeyl e z v)
      (completeBank C₁ ({j, k} : Finset I)
        (pairKet j k (QuditPauli.toMatrix U *ᵥ syndromeTarget C₁.toAddSubgroup)
          (QuditPauli.toMatrix V *ᵥ syndromeTarget C₁.toAddSubgroup))) =
      ((QuditPauli.phaseChar p U.phase * QuditPauli.phaseChar p V.phase) *
        QuditPauli.phaseChar p (forwardPhase c (diagonalResidue a) ⬝ᵥ f)) •
          bothSpectators (dataWeyl (diagonalResidue a) 0 v)
            (fun u => outputBank C₁ qX bX e a t u.1 * idealSpectator C₂ qZ f bZ u.2) := by
  intro a t f
  obtain ⟨hx', hz'⟩ := paired_budget h U V e z qX qZ he hz
  rw [completeBank_pairPauli C₁ h, map_smul,
    twoHalves_exact sX sZ C₁ C₂ qX qZ c bX bZ e z a t hx' hz' hdX hdZ v hv hF, smul_smul]

/-- Every checked one-site slice has a finite coherent Weyl expansion.
No probabilistic meaning is attached to the coefficients. -/
theorem selected_weyl_sum (S f : W → ℂ) (h : SelectedSupport p S f) :
    ∃ c : {U : P // U.weight ≤ 1} → ℂ,
      (∑ U : {U : P // U.weight ≤ 1}, c U • (QuditPauli.toMatrix U.val *ᵥ S)) = f := by
  classical
  obtain ⟨E, hE, rfl⟩ := h
  rw [← GenPauli.span_toMatrix_weight_le (ι := I) (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) 1] at hE
  have hr : Set.range (fun U : {U : P // U.weight ≤ 1} => QuditPauli.toMatrix U.val) =
      (fun U : P => QuditPauli.toMatrix U) '' {U : P | U.weight ≤ 1} := by
    ext X
    constructor
    · rintro ⟨U, rfl⟩
      exact ⟨U.val, U.property, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨⟨U, hU⟩, rfl⟩
  rw [← hr] at hE
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hE
  refine ⟨c, ?_⟩
  have ht := congrArg (fun M : Matrix W W ℂ => M *ᵥ S) hc
  simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec] using ht

variable [Fintype R] [DecidableEq R]

/-- The two actual complementary-degree sources give a coherent
sum over a *single* reference index and two small Weyl labels. This
expansion does not say that the two historical fault coordinates
were sampled independently or that their joint phase fits the radius. -/
theorem native_weyl_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I)
    (l₁ : FactoryInitialization.Initializer p e₁) (l₂ : FactoryInitialization.Initializer p e₂)
    (K₁ K₂ : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K₁).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ K₂).Index)
    (a r : R) (x y : W) :
    let V₁ : KrausFamily R (W × R) := nativeSource α ha h₀ e₁ l₁ K₁
    let V₂ : KrausFamily R (W × R) := nativeSource α ha h₀ e₂ l₂ K₂
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    let M := prepare j k hjk (FactoryMarkedTarget.supply p V₁) (fun _ => ()) (fun _ => V₂)
    ∃ c d' : R → {U : P // U.weight ≤ 1} → ℂ, ∀ u v : W,
      M.op ⟨i, l⟩ ((r, y), pairWords j k hjk (u, v)) (a, x) =
        (1 : Matrix W W ℂ) y x * ∑ t : R, ∑ U, ∑ V,
          (c t U * d' t V) * ((QuditPauli.toMatrix U.val *ᵥ S) u *
            (QuditPauli.toMatrix V.val *ᵥ S) v) := by
  classical
  intro V₁ V₂ S M
  obtain ⟨f, g, hf, hg, hcol⟩ := native_pair_column α ha h₀ hm hd e₁ e₂ l₁ l₂ K₁ K₂
    j k hjk i l a r x y
  choose c hc using fun t => selected_weyl_sum S (f t) (hf t)
  choose d' hd' using fun t => selected_weyl_sum S (g t) (hg t)
  refine ⟨c, d', fun u v => (hcol u v).trans ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← hc t, ← hd' t]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro V _
  ring

end FTQCLean.AharonovBenOr.RecoveryPairWeylBank

end

/-!
## Exact propagation of a Weyl fault in one marked syndrome target

The SUM preserves the report shift but pushes the opposite report phase
onto the data. The raw report of that copy is displaced, even if its
copy label is different from the noisy coordinate. Only a displacement
in the copy used by that coordinate survives the ideal dit correction.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryExactMarkedTarget

open JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryLaneFault RecoveryResourceBoundary
open RecoveryFaultLocations (Schedule idealSpectator)
open RepeatedExtraction (addressedExtraction extractionSchedule wordBasis)
open FeedbackGate AddressedFaultSupport

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Raw" => JointExtractionFault.Raw I p
local notation "P" => QuditPauli p Wire

noncomputable local instance markedCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Single-qudit translation with phase evaluated on the input digit. -/
noncomputable def digitWeyl (a z : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun y x => if y = x + a then QuditPauli.phaseChar p (z * x) else 0

/-- The fault after commuting the target Weyl through all SUMs. -/
def pushed (j i : I) (a z : ZMod p) : P where
  x := Pi.single (some j, i) a
  z := Pi.single (some j, i) z + Pi.single (none, i) (-z)
  phase := 0

private theorem eq_add_single_iff {S : Type} [DecidableEq S]
    (k : S) (a : ZMod p) (x y : S → ZMod p) :
    y = x + Pi.single k a ↔ (∀ t, t ≠ k → y t = x t) ∧ y k = x k + a := by
  constructor
  · rintro rfl
    exact ⟨fun t ht => by simp [ht], by simp⟩
  · rintro ⟨ho, hk⟩
    funext t
    by_cases ht : t = k
    · subst t
      simpa using hk
    · simpa [Pi.single_apply, ht, eq_comm] using ho t ht

private theorem placed_entry (j i : I) (a z : ZMod p) (y x : In) :
    ManyBody.placeAt (some j, i) (digitWeyl a z) y x =
      if y = x + Pi.single (some j, i) a then
        QuditPauli.phaseChar p (z * x (some j, i)) else 0 := by
  rw [ManyBody.placeAt_apply, digitWeyl]
  have h := eq_add_single_iff (some j, i) a x y
  rw [ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)]
  split_ifs <;> simp_all

omit [Fintype I] in
private theorem schedule_shift (visits : List (I × I)) (j i : I) (a : ZMod p) (x : In) :
    schedulePerm (extractionSchedule visits) (x + Pi.single (some j, i) a) =
      schedulePerm (extractionSchedule visits) x + Pi.single (some j, i) a := by
  let δ : In := Pi.single (some j, i) a
  change schedulePerm (extractionSchedule visits) (x + δ) =
    schedulePerm (extractionSchedule visits) x + δ
  funext ⟨l, h⟩
  cases l with
  | none => simp only [Pi.add_apply, RepeatedExtraction.extraction_data]
  | some l =>
    have hzero : δ (none, h) = 0 := by simp [δ]
    simp only [Pi.add_apply, RepeatedExtraction.extraction_raw, hzero, add_zero]
    abel

private theorem schedule_phase (visits : List (I × I))
    (hn : visits.Nodup) (hall : ∀ v, v ∈ visits) (j i : I) (a z : ZMod p) (x : In) :
    (pushed j i a z).z ⬝ᵥ schedulePerm (extractionSchedule visits) x =
      z * x (some j, i) := by
  let y := schedulePerm (extractionSchedule visits) x
  have hc := RepeatedExtraction.extraction_complete visits hn hall x
  have hd : y (none, i) = x (none, i) := congrFun (congrArg Prod.fst hc) i
  have ht : y (some j, i) = x (some j, i) + x (none, i) :=
    congrFun (congrFun (congrArg Prod.snd hc) j) i
  change (Pi.single (some j, i) z + Pi.single (none, i) (-z) : In) ⬝ᵥ y = _
  rw [add_dotProduct, single_dotProduct, single_dotProduct, hd, ht]
  ring

private theorem perm_commute {S : Type} [Fintype S] [DecidableEq S]
    (f : Equiv.Perm S) (L N : Matrix S S ℂ) (h : ∀ y x, L (f.symm y) x = N y (f x)) :
    Qudit.permMatrix f * L = N * Qudit.permMatrix f := by
  ext y x
  rw [Qudit.permMatrix_mul_apply, Qudit.mul_permMatrix_apply, h]

/-- Exact matrix identity before the private readout and correction.
No Kraus decomposition or dephasing is used in this commutation. -/
theorem commute_target (visits : List (I × I))
    (hn : visits.Nodup) (hall : ∀ v, v ∈ visits) (j i : I) (a z : ZMod p) :
    eval (addressedExtraction visits) * ManyBody.placeAt (some j, i) (digitWeyl a z) =
      QuditPauli.toMatrix (pushed j i a z) * eval (addressedExtraction visits) := by
  classical
  rw [addressedExtraction, eval_addressed]
  let f : Equiv.Perm In := schedulePerm (extractionSchedule visits)
  apply perm_commute f
  intro y x
  rw [placed_entry, QuditPauli.toMatrix_apply]
  have hp : (pushed j i a z).z ⬝ᵥ f x = z * x (some j, i) :=
    schedule_phase visits hn hall j i a z x
  have hs : f (x + Pi.single (some j, i) a) = f x + (pushed j i a z).x :=
    schedule_shift visits j i a x
  rw [hp, show (pushed j i a z : P).phase = 0 from rfl, AddChar.map_zero_eq_one, one_mul]
  have hiff : f.symm y = x + Pi.single (some j, i) a ↔ y = f x + (pushed j i a z).x := by
    rw [f.symm_apply_eq, hs]
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

theorem pushed_support (j i : I) (a z : ZMod p) : (pushed j i a z).support ⊆ columns {i} := by
  rintro ⟨k, l⟩ h
  apply (mem_columns _ _).mpr
  by_contra hn
  have hli : l ≠ i := fun he => hn (by simp [he])
  have hx : (k, l) ≠ (some j, i) := fun he => hli (congrArg Prod.snd he)
  have hz : (k, l) ≠ (none, i) := fun he => hli (congrArg Prod.snd he)
  simp [GenPauli.mem_support, pushed, hx, hz] at h

omit [Fintype I] in
/-- The incoming phase must be added to this kicked-back data phase,
not replaced by it. -/
theorem pushed_dataPhase (j i : I) (a z : ZMod p) :
    dataWord (pushed j i a z).z = Pi.single i (-z) := by
  funext k
  by_cases hk : i = k
  · subst k
    simp [dataWord, pushed]
  · simp [dataWord, pushed, Ne.symm hk]

omit [Fintype I] in
theorem pushed_reportShift (j i k : I) (a z : ZMod p) :
    reportWord (pushed j i a z).x k = if k = j then Pi.single i a else 0 := by
  funext l
  by_cases hk : k = j
  · subst k
    simp [reportWord, pushed, Pi.single_apply]
  · simp [reportWord, pushed, hk]

omit [Fintype I] in
theorem pushed_residue (j i : I) (a z : ZMod p) :
    columnResidue (pushed j i a z) = if j = i then Pi.single i (-a) else 0 := by
  funext k
  rw [RecoveryMarkedTarget.columnResidue_marked _ j i a rfl]
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  · have hnot : ¬ (k = j ∧ k = i) := fun h => hj (h.1.symm.trans h.2)
    simp [hnot, hj]

/-- Every term in the physical first-half expansion has the same
shift and phase on the data. The full raw register still distinguishes
all recentered target tuples. -/
theorem run_markedWeyl (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b e z : W) (j i : I) (a t : ZMod p)
    (he : phaseBudget {i} e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    RecoveryMarkedTarget.run s C q b j (fun y => dataWeyl e z v y.1 *
      (ManyBody.placeAt i (digitWeyl a t) *ᵥ syndromeTarget C.toAddSubgroup) y.2) =
    ∑ w : I → C, (targetAmplitude C * columnSpectatorPhase (pushed j i a t) e w) •
      atRaw C q b (columnRaw (pushed j i a t) e w)
        (dataWeyl (columnResidue (pushed j i a t)) (Pi.single i (-t)) (dataWeyl 0 z v)) := by
  classical
  rw [RecoveryMarkedTarget.run_product_site, loadedHalf_uniform, mul_one]
  rw [show (LoadFault.target j i (digitWeyl a t)).inputOp =
    ManyBody.placeAt (some j, i) (digitWeyl a t) from rfl,
    commute_target s.visits s.visits_nodup s.all_visits]
  rw [runHalfInput_weyl C e z b _ _ v hv]
  rw [runHalf_extractionWeyl C q s {i} _ (pushed_support j i a t) e b he hd]
  rw [pushed_dataPhase]
  apply congrArg (fun w : R × W → ℂ => ∑ u : I → C,
    (targetAmplitude C * columnSpectatorPhase (pushed j i a t) e u) •
      atRaw C q b (columnRaw (pushed j i a t) e u)
        (dataWeyl (columnResidue (pushed j i a t)) (Pi.single i (-t)) w))
  apply extendCode_restrict
  rintro ⟨r, x⟩ hn
  apply hv (r, x)
  intro hz
  exact hn (by simp [dataWeyl, hz])

section TwoHalves

open RecoveryCoherentMarkedTarget CompiledRecoveryAttachment
open FactoryCompiledRecovery (dataSlice)
open FactoryCompiledInstrument (bankReport selectBoth_dataSlice)
open PreparedFactory

local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "SOut" => (R × Env) × Out

/-- All the recorded amplitudes of the marked dit half, with the
reserve and workspace of the actual compiler left in place. -/
noncomputable def markedBank (C : LinearCode (ZMod p) I) (q : ℕ)
    (b e : W) (j i : I) (a t : ZMod p) (u : Env) : ℂ :=
  ∑ w : I → C, (targetAmplitude C * columnSpectatorPhase (pushed j i a t) e w) *
    intactSpectator C q b (columnRaw (pushed j i a t) e w) u

/-- Factoring this ket is valid for a specified Weyl component:
different components need not share a spectator ket. -/
theorem first_factored (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (b e z : W) (j i : I) (a t : ZMod p) (he : phaseBudget {i} e ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    RecoveryMarkedTarget.run s C q b j (fun y => dataWeyl e z v y.1 *
      (ManyBody.placeAt i (digitWeyl a t) *ᵥ syndromeTarget C.toAddSubgroup) y.2) =
      dataSpectator (dataWeyl (columnResidue (pushed j i a t)) (Pi.single i (-t))
        (dataWeyl 0 z v)) (markedBank C q b e j i a t) := by
  classical
  rw [run_markedWeyl s C q b e z j i a t he hd v hv]
  simp_rw [atRaw_dataSpectator]
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dataSpectator, markedBank,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem read_reported (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) (raw : Raw) :
    PrivateReports.readRaw (PrivateReports.reported C q ((0, b), raw)) = raw := by
  funext j i
  rfl

private theorem outputBank_injective (C : LinearCode (ZMod p) I) (q : ℕ) (b : W) :
    Function.Injective
      (fun raw : Raw => (outputSplit (PrivateReports.reported C q ((0, b), raw))).2) := by
  intro x y he
  have hh : outputSplit (PrivateReports.reported C q ((0, b), x)) =
      outputSplit (PrivateReports.reported C q ((0, b), y)) := Prod.ext rfl he
  have h := congrArg PrivateReports.readRaw (outputSplit.injective hh)
  simpa only [read_reported] using h

/-- Distinct recentered tuples occupy distinct physical bank
configurations. At one such configuration the full sum is exactly
one coefficient, not an upper bound or a triangle inequality. -/
theorem markedBank_atTuple (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W)
    (j i : I) (a t : ZMod p) (w : I → C) :
    let raw := columnRaw (pushed j i a t) e w
    markedBank C q b e j i a t (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 =
      targetAmplitude C * columnSpectatorPhase (pushed j i a t) e w := by
  classical
  intro raw
  have hraw : Function.Injective (columnRaw (C := C) (pushed j i a t) e) := by
    intro x y hh
    funext k
    apply Subtype.ext
    have hk := congrFun hh k
    change (x k).val + e + reportWord (pushed j i a t).x k =
      (y k).val + e + reportWord (pushed j i a t).x k at hk
    exact add_right_cancel (add_right_cancel hk)
  unfold markedBank
  rw [Finset.sum_eq_single w]
  · have hh : raw = columnRaw (pushed j i a t) e w := rfl
    simp only [intactSpectator, hh, ite_true, mul_one]
  · intro v _ hv
    have hne : (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 ≠
        (outputSplit (PrivateReports.reported C q
          ((0, b), columnRaw (pushed j i a t) e v))).2 := by
      intro he
      exact hv (hraw ((outputBank_injective C q b he).symm))
    simp only [intactSpectator, ite_eq_right hne, mul_zero]
  · simp

/-- Any nonzero bank amplitude pins the raw word of every copy to
its own translated code. This is a support statement, not a Born law. -/
theorem markedBank_coset (C : LinearCode (ZMod p) I) (q : ℕ) (b e : W)
    (j i : I) (a t : ZMod p) (u : Env) (hu : markedBank C q b e j i a t u ≠ 0) (k : I) :
    PrivateReports.readRaw (outputSplit.symm (0, u)) k - e -
      (if k = j then Pi.single i a else 0) ∈ C := by
  classical
  by_contra hn
  apply hu
  unfold markedBank
  apply Finset.sum_eq_zero
  intro w _
  let raw := columnRaw (pushed j i a t) e w
  have hm : u ≠ (outputSplit (PrivateReports.reported C q ((0, b), raw))).2 := by
    intro he
    apply hn
    have hr : PrivateReports.readRaw (outputSplit.symm (0, u)) = raw := by
      rw [he]
      have h : (0, (outputSplit (PrivateReports.reported C q ((0, b), raw))).2) =
          outputSplit (PrivateReports.reported C q ((0, b), raw)) := rfl
      rw [h, Equiv.symm_apply_apply, read_reported]
    rw [hr]
    change (w k).val + e + reportWord (pushed j i a t).x k - e -
      (if k = j then Pi.single i a else 0) ∈ C
    rw [pushed_reportShift]
    convert (w k).property using 1
    abel
  simp only [show columnRaw (pushed j i a t) e w = raw from rfl, intactSpectator,
    ite_eq_right hm, mul_zero]

/-- At fixed input frames, the same exact amplitude determines both
physical raw cosets; the only remaining dit label is the shift from
the report used by the disturbed coordinate. Applies to any code
pair and weighted Fourier circuit satisfying the given hypotheses. -/
theorem twoHalves_exact (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ e z : W) (j i : I) (a t : ZMod p)
    (he : phaseBudget {i} e ≤ qX) (hz : hammingNorm (Pi.single i (-t) + z) ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂) :
    let a' : W := if j = i then Pi.single i (-a) else 0
    let f := weightedFourierPhaseShift p c (Pi.single i (-t) + z)
    finish p sZ C₂ qZ c bZ (RecoveryMarkedTarget.run sX C₁ qX bX j
      (fun y => dataWeyl e z v y.1 *
        (ManyBody.placeAt i (digitWeyl a t) *ᵥ syndromeTarget C₁.toAddSubgroup) y.2)) =
      QuditPauli.phaseChar p (forwardPhase c a' ⬝ᵥ f) •
        bothSpectators (dataWeyl a' 0 v)
          (fun u => markedBank C₁ qX bX e j i a t u.1 * idealSpectator C₂ qZ f bZ u.2) := by
  intro a' f
  rw [first_factored sX C₁ qX bX e z j i a t he hdX v hv, pushed_residue]
  exact finish_generator p sZ C₂ qZ c a' (Pi.single i (-t)) z bZ hz hdZ v _ hF

/-- The selected amplitude is zero outside the jointly required raw
cosets. This does not claim that all allowed records are nonzero. -/
theorem selected_cosets (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ e z : W) (j i : I) (a t : ZMod p)
    (he : phaseBudget {i} e ≤ qX) (hz : hammingNorm (Pi.single i (-t) + z) ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (rawX rawZ : Raw) (r : R) (u : Banks) (x : W)
    (hn : dataSlice p (selectBoth p rawX rawZ (finish p sZ C₂ qZ c bZ
      (RecoveryMarkedTarget.run sX C₁ qX bX j (fun y => dataWeyl e z v y.1 *
        (ManyBody.placeAt i (digitWeyl a t) *ᵥ
          syndromeTarget C₁.toAddSubgroup) y.2)))) r u x ≠ 0)
    (k : I) :
    rawX k - e - (if k = j then Pi.single i a else 0) ∈ C₁ ∧
      rawZ k - weightedFourierPhaseShift p c (Pi.single i (-t) + z) ∈ C₂ := by
  rw [first_factored sX C₁ qX bX e z j i a t he hdX v hv] at hn
  refine ⟨?_, finish_generator_phaseCoset p sZ C₂ qZ c _ _ z bZ hz hdZ
    v _ hF rawX rawZ r u x hn k⟩
  let w : SOut → ℂ := finish p sZ C₂ qZ c bZ (dataSpectator
    (dataWeyl (columnResidue (pushed j i a t)) (Pi.single i (-t)) (dataWeyl 0 z v))
    (markedBank C₁ qX bX e j i a t))
  have hm := selectBoth_dataSlice p w r u (rawX, rawZ) x
  have hr : bankReport p u = (rawX, rawZ) := by
    by_contra hb
    exact hn (hm.trans (ite_eq_right hb))
  have hk : markedBank C₁ qX bX e j i a t u.1 ≠ 0 := by
    intro hzero
    apply hn
    refine hm.trans ((ite_eq_left hr).trans ?_)
    dsimp only [w]
    rw [finish_generator p sZ C₂ qZ c _ _ z bZ hz hdZ v _ hF]
    simp only [dataSlice, Pi.smul_apply, smul_eq_mul, bothSpectators,
      Equiv.apply_symm_apply, hzero, zero_mul, mul_zero]
  have h := markedBank_coset C₁ qX bX e j i a t u.1 hk k
  rw [show PrivateReports.readRaw (outputSplit.symm (0, u.1)) = rawX from congrArg Prod.fst hr] at h
  exact h

/-- The diagonal residual is supported on the copy used by the
compiler. In particular there is no remaining dit action when the
marked copy and the faulty coordinate have different labels. -/
theorem finish_marked_residue_mem (sX sZ : Schedule I)
    (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ) (c : I → (ZMod p)ˣ)
    (bX bZ e z : W) (j i : I) (a t : ZMod p)
    (he : phaseBudget {i} e ≤ qX) (hz : hammingNorm (Pi.single i (-t) + z) ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (rawX rawZ : Raw) :
    selectBoth p rawX rawZ (finish p sZ C₂ qZ c bZ (RecoveryMarkedTarget.run sX C₁ qX bX j
      (fun y => dataWeyl e z v y.1 *
        (ManyBody.placeAt i (digitWeyl a t) *ᵥ syndromeTarget C₁.toAddSubgroup) y.2))) ∈
      shifted p (if j = i then {i} else ∅) v := by
  apply selectBoth_shifted p
  rw [twoHalves_exact sX sZ C₁ C₂ qX qZ c bX bZ e z j i a t he hz hdX hdZ v hv hF]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨_, ?_, _, rfl⟩
  intro k hk
  by_cases h : j = i
  · rw [ite_eq_left h] at hk ⊢
    by_contra hn
    have hki : k ≠ i := fun hi => hn (by simp [hi])
    exact (mem_wordSupport _ k).mp hk (Pi.single_eq_of_ne hki _)
  · rw [ite_eq_right h] at hk ⊢
    exact False.elim ((mem_wordSupport _ k).mp hk rfl)

private theorem support_single (i : I) (a : ZMod p) :
    wordSupport (Pi.single i a : W) ⊆ {i} := by
  intro k hk
  by_contra hn
  have hki : k ≠ i := fun hi => hn (by simp [hi])
  exact (mem_wordSupport _ k).mp hk (Pi.single_eq_of_ne hki _)

private theorem digitWeyl_span :
    Submodule.span ℂ (Set.range fun x : ZMod p × ZMod p => digitWeyl x.1 x.2) = ⊤ := by
  classical
  let e := Equiv.funUnique Unit (ZMod p)
  let L := Matrix.reindexLinearEquiv ℂ ℂ e e
  let M := Submodule.span ℂ (Set.range fun x : ZMod p × ZMod p => digitWeyl x.1 x.2)
  apply top_unique
  intro K _
  have h : L.symm K ∈ Submodule.span ℂ
      ((fun P₁ : QuditPauli p Unit => QuditPauli.toMatrix P₁) ''
        {P₁ | P₁.support ⊆ (Finset.univ : Finset Unit)}) := by
    rw [GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
      (QuditPauli.isPrimitive_phaseChar_id p)]
    change L.symm K ∈ ManyBody.supportedOperators (fun _ : Unit => ZMod p) Finset.univ
    rw [ManyBody.supportedOperators_univ]
    trivial
  have hle : Submodule.span ℂ
      ((fun P₁ : QuditPauli p Unit => QuditPauli.toMatrix P₁) ''
        {P₁ | P₁.support ⊆ (Finset.univ : Finset Unit)}) ≤ M.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P₁, -, rfl⟩
    change L (QuditPauli.toMatrix P₁) ∈ M
    have hL : L (QuditPauli.toMatrix P₁) =
        QuditPauli.phaseChar p P₁.phase • digitWeyl (P₁.x ()) (P₁.z ()) := by
      ext y x
      change QuditPauli.toMatrix P₁ (fun _ => y) (fun _ => x) =
        QuditPauli.phaseChar p P₁.phase * digitWeyl (P₁.x ()) (P₁.z ()) y x
      rw [QuditPauli.toMatrix_apply, digitWeyl]
      have hiff : (fun _ : Unit => y) = (fun _ => x) + P₁.x ↔ y = x + P₁.x () := by
        constructor
        · exact fun h => congrFun h ()
        · intro h
          funext ⟨⟩
          exact h
      rw [if_congr hiff rfl rfl]
      simp only [dotProduct, Fintype.sum_unique, mul_ite, mul_zero]
    rw [hL]
    exact M.smul_mem _ (Submodule.subset_span ⟨(P₁.x (), P₁.z ()), rfl⟩)
  have hk : L (L.symm K) ∈ M := hle h
  simpa only [LinearEquiv.apply_symm_apply] using hk

/-- Linear extension to an arbitrary local target operator. In the
off-diagonal case every summand has zero residual dit shift. This
conclusion does not require resolving the operator into probabilities. -/
theorem finish_marked_local_mem (sX sZ : Schedule I)
    (C₁ C₂ : LinearCode (ZMod p) I) (qX qZ : ℕ) (c : I → (ZMod p)ˣ)
    (bX bZ e z : W) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (he : phaseBudget {i} e ≤ qX) (hz : phaseBudget {i} z ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂)
    (rawX rawZ : Raw) :
    selectBoth p rawX rawZ (finish p sZ C₂ qZ c bZ (RecoveryMarkedTarget.run sX C₁ qX bX j
      (fun y => dataWeyl e z v y.1 *
        (ManyBody.placeAt i K *ᵥ syndromeTarget C₁.toAddSubgroup) y.2))) ∈
      shifted p (if j = i then {i} else ∅) v := by
  let D := ZMod p
  let op (E : Matrix D D ℂ) : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => D) i E
  let place : Matrix D D ℂ →ₗ[ℂ] Matrix W W ℂ :=
    { toFun := op
      map_add' := by
        intro E F
        exact ManyBody.placeAt_add (X := fun _ : I => D) i E F
      map_smul' := by
        intro k E
        change op (k • E) = k • op E
        exact ManyBody.placeAt_smul (X := fun _ : I => D) i E k }
  let L := (selectBoth p rawX rawZ).comp ((finish p sZ C₂ qZ c bZ).comp
    ((RecoveryMarkedTarget.run (R := R) sX C₁ qX bX j).comp
      ((targetInput p (dataWeyl e z v) (syndromeTarget C₁.toAddSubgroup)).comp place)))
  change K ∈ (shifted p (if j = i then {i} else ∅) v).comap L
  have hK : K ∈ Submodule.span ℂ (Set.range fun x : ZMod p × ZMod p => digitWeyl x.1 x.2) := by
    rw [digitWeyl_span]
    trivial
  refine (Submodule.span_le.mpr ?_) hK
  rintro _ ⟨⟨a, t⟩, rfl⟩
  exact finish_marked_residue_mem sX sZ C₁ C₂ qX qZ c bX bZ e z j i a t he
    ((hammingNorm_add_le_phaseBudget {i} z _ (support_single i (-t))).trans hz)
    hdX hdZ v hv hF rawX rawZ

/-- The diagonal-only conclusion at the actual polynomial-code
parameters, for arbitrary operator and arbitrary logical/reference ket. -/
theorem run_polynomial_marked_local_mem (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (he : phaseBudget {i} e ≤ d) (hz : phaseBudget {i} z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw) :
    let v := polynomialJointKet α h₀ d ψ
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
      (fun y => dataWeyl e z v y.1 * (ManyBody.placeAt i K *ᵥ S) y.2)) ∈
      shifted p (if j = i then {i} else ∅) v := by
  intro v S
  let c := polynomialFourierWeights p α ha h₀
  let C₁ := reedSolomon α (d + 1)
  let C₂ := reedSolomon α (2 * d + 1)
  have h₁ : ∀ y, v y ≠ 0 → y.2 ∈ C₁ := polynomialJointKet_support α h₀ d ψ
  have h₂ : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂ := by
    simpa only [v, c, C₂, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  exact finish_marked_local_mem sX sZ C₁ C₂ d (d / 2) c bX bZ e z j i K he hz
    (radius_le_minDist p α ha (k := d + 1) (q := d) (by omega) (by omega))
    (radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega))
    v h₁ h₂ rawX rawZ

/-- The undisplaced sector consists of a single clean joint
data/reference ket tensored with an arbitrary two-bank ket. -/
noncomputable def tensorBanks (v : R × W → ℂ) :
    (Banks → ℂ) →ₗ[ℂ] (SOut → ℂ) where
  toFun := bothSpectators v
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem shifted_empty_eq_range (v : R × W → ℂ) :
    shifted p ∅ v = LinearMap.range (tensorBanks v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, η, rfl⟩
    have hz : a = 0 := by
      funext i
      by_contra hn
      exact Finset.notMem_empty i (ha ((mem_wordSupport a i).mpr hn))
    rw [hz, dataWeyl_zero]
    exact ⟨η, rfl⟩
  · rintro _ ⟨η, rfl⟩
    apply Submodule.subset_span
    exact ⟨0, by simp [wordSupport], η, by simp only [dataWeyl_zero]; rfl⟩

/-- For an off-diagonal marked copy, every selected branch is
exactly factored with the original joint data-reference ket,
even for a coherent local operator. The bank may be the zero ket. -/
theorem offDiagonal_selected_factor (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j i : I) (hji : j ≠ i) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (he : phaseBudget {i} e ≤ d) (hz : phaseBudget {i} z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw) :
    let v := polynomialJointKet α h₀ d ψ
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    ∃ η : Banks → ℂ,
      selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
        (fun y => dataWeyl e z v y.1 * (ManyBody.placeAt i K *ᵥ S) y.2)) =
        bothSpectators v η := by
  intro v S
  have h := run_polynomial_marked_local_mem sX sZ α ha h₀ hm bX bZ e z j i K he hz
    ψ rawX rawZ
  change selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
    (fun y => dataWeyl e z v y.1 * (ManyBody.placeAt i K *ᵥ S) y.2)) ∈
      shifted p (if j = i then {i} else ∅) v at h
  rw [ite_eq_right hji, shifted_empty_eq_range] at h
  obtain ⟨η, hη⟩ := h
  exact ⟨η, hη.symm⟩

private theorem hamming_single_le (i : I) (a : ZMod p) :
    hammingNorm (Pi.single i a : W) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha, Pi.single_zero]
  · rw [hammingNorm_single i ha]

omit [Fintype I] [DecidableEq I] in
private theorem weightedShift_add (c : I → (ZMod p)ˣ) (z t : W) :
    weightedFourierPhaseShift p c (z + t) =
      weightedFourierPhaseShift p c z + weightedFourierPhaseShift p c t := by
  funext k
  simp only [weightedFourierPhaseShift, Pi.add_apply, neg_add, add_div]

/-- At fixed incoming Weyl frames and fixed marked wire, no two
distinct local Weyl labels can contribute to one physical raw pair.
The local phase conclusion uses the second code, not the first bank. -/
theorem cosets_identify_digit (C₁ C₂ : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ)
    (e z rX rZ : W) (i : I) (a a' t t' : ZMod p)
    (hdX : (3 : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : (3 : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (hX : rX - e - Pi.single i a ∈ C₁) (hX' : rX - e - Pi.single i a' ∈ C₁)
    (hZ : rZ - weightedFourierPhaseShift p c (Pi.single i (-t) + z) ∈ C₂)
    (hZ' : rZ - weightedFourierPhaseShift p c (Pi.single i (-t') + z) ∈ C₂) :
    (a, t) = (a', t') := by
  have hc (b : ZMod p)
      (h : rZ - weightedFourierPhaseShift p c (Pi.single i (-b) + z) ∈ C₂) :
      rZ - weightedFourierPhaseShift p c z -
        weightedFourierPhaseShift p c (Pi.single i (-b)) ∈ C₂ := by
    rw [add_comm, weightedShift_add c, ← sub_sub] at h
    exact h
  have he := twoCosets_identify p C₁ C₂ c e z rX rZ (Pi.single i a) (Pi.single i a')
    (Pi.single i (-t)) (Pi.single i (-t')) hdX hdZ
    (hamming_single_le i a) (hamming_single_le i a') (hamming_single_le i (-t))
    (hamming_single_le i (-t')) hX hX' (hc t hZ) (hc t' hZ')
  apply Prod.ext
  · simpa only [Pi.single_eq_same] using congrFun (congrArg Prod.fst he) i
  · apply neg_injective
    simpa only [Pi.single_eq_same] using congrFun (congrArg Prod.snd he) i

end TwoHalves

end FTQCLean.AharonovBenOr.RecoveryExactMarkedTarget

end
