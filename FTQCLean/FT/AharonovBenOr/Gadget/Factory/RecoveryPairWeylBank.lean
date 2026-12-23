/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TargetPair
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryMultiTargetWeyl

/-!
# Weyl coordinates for two supplied syndrome targets

Connect the marked loader to the exact full-bank Weyl formula,
retaining the common Pauli phase. The decoder radii concern each
dit report separately and the *sum* of phases at the next half.
-/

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
