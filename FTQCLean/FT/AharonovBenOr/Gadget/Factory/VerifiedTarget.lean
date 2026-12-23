/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SingleFaultRecovery
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.UnverifiedTarget

/-!
# A verified polynomial syndrome target

Back-action in a verification of two bases without protection, one fault at the last visits of a
target wire, and the target produced by the verified factory.
-/

/-!
## A verified polynomial syndrome target

The degree-d native zero factory, followed by the weighted Fourier
layer, supplies the Reed–Solomon target used in the phase-flip half
of the SIAM §4.10 correction. One replacement can be in the resource
preparation, in its verification and selection, or in the appended
onsite Fourier. Each branch keeps the original factory records.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryVerifiedTarget

open PreparedFactory FactoryOutputRecovery FactoryNativeRecovery RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

private theorem product_mem_siteErrors (dir : FourierDirection) (c : I → (ZMod p)ˣ) {r : ℕ}
    {E : Matrix W W ℂ} (hE : E ∈ siteErrors (fun _ : I => ZMod p) r) :
    fourierLayer dir c * E * (fourierLayer dir c)ᴴ ∈
      siteErrors (fun _ : I => ZMod p) r := by
  let U := fourierLayer dir c
  let L : Matrix W W ℂ →ₗ[ℂ] Matrix W W ℂ :=
    { toFun := fun E => U * E * Uᴴ
      map_add' := fun E F => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a E => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  change E ∈ (siteErrors (fun _ : I => ZMod p) r).comap L
  apply (show siteErrors (fun _ : I => ZMod p) r ≤ _ from ?_) hE
  rw [siteErrors_eq_span]
  refine Submodule.span_le.mpr fun A hA => ?_
  have hs := isSupportedOn_opSupport A
  have hu (i : I) : dir.factor (c i) * (dir.factor (c i))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (dir.factor_unitary (c i))
  have hout := hs.piKron_mul_mul_piKron hu
  change U * A * Uᴴ ∈ Submodule.span ℂ {M | M.opWeight ≤ r}
  rw [← siteErrors_eq_span]
  rw [show U = Matrix.piKronecker (fun i => dir.factor (c i)) from rfl,
    Matrix.conjTranspose_piKronecker]
  exact hout.mem_siteErrors hA

/-- The weighted Fourier acts on the selected word alone, including
when the input is a coherent sum of errors on different sites. -/
theorem rotate_support (dir : FourierDirection) (c : I → (ZMod p)ˣ) {S a : W → ℂ}
    (h : SelectedSupport p S a) :
    SelectedSupport p (fourierLayer dir c *ᵥ S) (fourierLayer dir c *ᵥ a) := by
  obtain ⟨E, hE, rfl⟩ := h
  let U := fourierLayer dir c
  have hu : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.piKronecker_mem_unitaryGroup fun i => dir.factor_unitary (c i))
  refine ⟨U * E * Uᴴ, product_mem_siteErrors p dir c hE, ?_⟩
  change U *ᵥ (E *ᵥ S) = (U * E * Uᴴ) *ᵥ (U *ᵥ S)
  simp only [Matrix.mulVec_mulVec, mul_assoc, hu, mul_one]

/-- If the input slice is clean under the ideal Fourier layer, a
replacement of one physical forward factor acts on that site alone. -/
theorem faulty_rotation_of_clean (c : I → (ZMod p)ˣ) (i : I) (K : DitOp)
    {s out : W → ℂ} (a : ℂ) (h : (weightedFourierCircuit p c).op *ᵥ s = a • out) :
    SelectedSupport p out (fourierReplacement .forward c i K *ᵥ s) := by
  rw [fourierReplacement_post, fourierLayer_forward, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  refine SelectedSupport.of_site p (j := i) ?_ rfl
  apply ManyBody.mem_supportedOperators_iff.mp
  exact (ManyBody.supportedOperators (fun _ : I => ZMod p) {i}).smul_mem
    (ManyBody.placeAt_mem_supportedOperators i _) a

variable {R : Type} [Fintype R] [DecidableEq R]

variable {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}

variable {d : ℕ} {e : Fin d ↪ I}

/-- The appended native Fourier layer has one addressed gate at each
site. There is one fault in the combined circuit, not one per stage. -/
inductive Fault (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I)
  | factory (s : Location p α ha h₀ e) (K : Replacement p s)
  | rotation (i : I) (K : DitOp)

noncomputable def cleanSlice (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) : W → ℂ :=
  branchSlice p (nativeFactoryBranch p R α ha h₀ e 0) ψ t

/-- Physical fixed-record target amplitudes. The report, original
reference and residual factory registers in t remain jointly live. -/
noncomputable def targetBranch [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d) (f : Fault p α ha h₀ e)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) : W → ℂ := by
  rcases f with ⟨s, K⟩ | ⟨i, K⟩
  · exact (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      branchSlice p (s.branch p hd K) ψ t
  · exact fourierReplacement .forward (polynomialFourierWeights p α ha h₀) i K *ᵥ
      cleanSlice p α ha h₀ e ψ t

/-- The clean target is the uniform degree-at-most-2d RS ket in the
basis where the phase half does its physical SUM. -/
theorem clean_rotation (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    ∃ a : ℂ, (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      cleanSlice p α ha h₀ e ψ t =
        a • syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup := by
  obtain ⟨a, h⟩ := ideal_selectedScalar p α ha h₀ e hm ψ t
  change cleanSlice p α ha h₀ e ψ t = _ at h
  refine ⟨a, ?_⟩
  rw [h, Matrix.mulVec_smul, ← FactoryProbes.labelZero_eq,
    polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm]

/-- Both one-fault budgets hold for the degree-d source factory and its
onsite target rotation. The original factory's fifth-word fallback
remains part of the branch, so no retry or postselection is required. -/
theorem fault_support [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (hm : Fintype.card I = 3 * d + 1)
    (f : Fault p α ha h₀ e) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup)
      (targetBranch p α ha h₀ e hd f ψ t) := by
  cases f with
  | factory s K =>
    have h := rotate_support p .forward (polynomialFourierWeights p α ha h₀)
      (s.support p hd hm K ψ t)
    rwa [fourierLayer_forward, ← FactoryProbes.labelZero_eq,
      polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm] at h
  | rotation i K =>
    obtain ⟨a, ha'⟩ := clean_rotation p α ha h₀ e hm ψ t
    exact faulty_rotation_of_clean p (polynomialFourierWeights p α ha h₀) i K a ha'

end FTQCLean.AharonovBenOr.RecoveryVerifiedTarget

end

/-!
## The last two visits of a native target fill

The penultimate SUM into a nonseed admits a phase fault on its
target output. The last SUM pulls that phase back onto both its
control and target. This applies to the actual list order, with
no fixed enumeration of coefficient visits assumed.
-/

section

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open PreparedFactory AddressedFaultSupport FeedbackGate
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations RecoveryFaultSets
open ZeroLabelEncoder

variable {I : Type} [Fintype I] [DecidableEq I] {p k : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Out" => Output I p

omit [DecidableEq I] in
/-- Every information-set polynomial is nonzero at each nonseed.
Otherwise it would have the other seed roots, the root at zero,
and one extra root. -/
theorem coeff_nonseed_ne (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : Fin k) (i : Outside seeds) :
    coeff (encode α hα h₀ seeds) j i.val ≠ 0 := by
  classical
  let v := encode α hα h₀ seeds (Pi.single j 1)
  let u := (scaleByNodes α h₀).symm v
  have hm : u ∈ reedSolomon α k := by
    apply (scale_mem_zeroLabel_iff α h₀ u).mp
    rw [show scaleByNodes α h₀ u = v from (scaleByNodes α h₀).apply_symm_apply v]
    exact encode_mem α hα h₀ seeds _
  have hv (r : Fin k) : v (seeds r) = (Pi.single j (1 : ZMod p) : Fin k → ZMod p) r :=
    congrFun (readSeeds_encode α hα h₀ seeds (Pi.single j 1)) r
  have hne : u ≠ 0 := by
    intro hz
    have hh : v = 0 := by
      rw [← (scaleByNodes α h₀).apply_symm_apply v]
      change scaleByNodes α h₀ u = 0
      rw [hz, map_zero]
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [hh] using (hv j).symm)
  have hw := card_lt_hammingNorm_add_of_mem_reedSolomon hα hm hne
  intro hi
  let S := (Finset.univ.erase j).map seeds
  have hiS : i.val ∉ S := fun h => by
    obtain ⟨r, _, hr⟩ := Finset.mem_map.mp h
    exact i.property ⟨r, hr⟩
  have hS : (insert i.val S).card = k := by
    rw [Finset.card_insert_of_notMem hiS, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have := j.isLt
    omega
  have hdis : Disjoint (insert i.val S) (wordSupport u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm'
    have hu : u x ≠ 0 := (mem_wordSupport _ _).mp hm'
    apply hu
    have hvzero : v x = 0 := by
      rcases Finset.mem_insert.mp hx with he | he
      · subst x
        exact hi
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp he
        rw [hv, Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]
    change v x / α x = 0
    rw [hvzero, zero_div]
  have hall := Finset.card_le_card (Finset.subset_univ ((insert i.val S) ∪ wordSupport u))
  rw [Finset.card_union_of_disjoint hdis, hS, Finset.card_univ,
    ← hammingNorm_eq_support_card] at hall
  omega

private theorem fill_choice (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : Fin k) (i : Outside seeds) :
    FeedbackGate.sum (p := p) (seeds j) i.val (fun h => i.property ⟨j, h⟩) ∈
      TargetFill α hα h₀ seeds := by
  classical
  unfold TargetFill ZeroLabelEncoder.schedule ZeroLabelEncoder.fillSchedule
  apply List.mem_flatMap.mpr
  refine ⟨(j, i), by simp, ?_⟩
  apply List.mem_replicate.mpr
  exact ⟨fun h => coeff_nonseed_ne α hα h₀ seeds j i ((ZMod.val_eq_zero _).mp h), rfl⟩

private theorem cut_before_last {A : Type} (P : A → Bool) (l : List A)
    (h : 2 ≤ (l.filter P).length) :
    ∃ pre g rest, l = pre ++ g :: rest ∧ P g ∧ (rest.filter P).length = 1 := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    by_cases hs : 2 ≤ (rest.filter P).length
    · obtain ⟨pre, g, r, hr, hp, hlen⟩ := ih hs
      exact ⟨a :: pre, g, r, by simp only [List.cons_append, hr], hp, hlen⟩
    · have hp : P a := by
        by_contra hn
        rw [List.filter_cons_of_neg hn] at h
        exact hs h
      have hlen : (rest.filter P).length = 1 := by
        simp [hp] at h
        omega
      exact ⟨[], a, rest, rfl, hp, hlen⟩

/-- A nonseed with at least two seeds has an actual fill location after
which exactly one SUM into it remains, regardless of enumeration. -/
theorem exists_penultimate (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (hk : 2 ≤ k) (i : Outside seeds) :
    ∃ before g after, TargetFill α hα h₀ seeds = before ++ g :: after ∧
      g.target = i.val ∧ (after.filter (fun u => decide (u.target = i.val))).length = 1 := by
  let gs := TargetFill α hα h₀ seeds
  let P (g : FeedbackGate I p) := decide (g.target = i.val)
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let g₀ : FeedbackGate I p := .sum (seeds j₀) i.val (fun h => i.property ⟨j₀, h⟩)
  let g₁ : FeedbackGate I p := .sum (seeds j₁) i.val (fun h => i.property ⟨j₁, h⟩)
  have h₀' : g₀ ∈ gs.filter P :=
    List.mem_filter.mpr ⟨fill_choice α hα h₀ seeds j₀ i, by simp [P, g₀, target]⟩
  have h₁' : g₁ ∈ gs.filter P :=
    List.mem_filter.mpr ⟨fill_choice α hα h₀ seeds j₁ i, by simp [P, g₁, target]⟩
  have hn : g₀ ≠ g₁ := fun he => by
    have hd := seeds.injective (FeedbackGate.sum.inj he).1
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val hd)
  have hlen : 2 ≤ (gs.filter P).length := by
    cases h : gs.filter P with
    | nil => simp [h] at h₀'
    | cons a l =>
      cases l with
      | nil =>
        simp [h] at h₀' h₁'
        exact (hn (h₀'.trans h₁'.symm)).elim
      | cons b l => simp
  obtain ⟨before, g, after, hcut, hp, he⟩ := cut_before_last P gs hlen
  exact ⟨before, g, after, hcut, of_decide_eq_true hp, he⟩

private theorem fill_shape (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) {g : FeedbackGate I p}
    (hg : g ∈ TargetFill α hα h₀ seeds) :
    ∃ (j : Fin k) (i : Outside seeds),
      g = .sum (seeds j) i.val (fun h => i.property ⟨j, h⟩) := by
  unfold TargetFill ZeroLabelEncoder.schedule ZeroLabelEncoder.fillSchedule at hg
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hg
  exact ⟨a.1, a.2, List.eq_of_mem_replicate ha⟩

private theorem one_remaining_sum (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds)
    (after : List (FeedbackGate I p))
    (hsub : ∀ g ∈ after, g ∈ TargetFill α hα h₀ seeds)
    (hlen : (after.filter (fun u => decide (u.target = i.val))).length = 1) :
    ∃ j : Fin k, ∀ x : W, schedulePerm after x i.val = x i.val + x (seeds j) := by
  induction after with
  | nil => simp at hlen
  | cons g rest ih =>
    have hmem (u : FeedbackGate I p) (hu : u ∈ rest) : u ∈ TargetFill α hα h₀ seeds :=
      hsub u (List.mem_cons_of_mem _ hu)
    obtain ⟨j, t, rfl⟩ := fill_shape α hα h₀ seeds (hsub g List.mem_cons_self)
    by_cases ht : t.val = i.val
    · refine ⟨j, fun x => ?_⟩
      have hempty : rest.filter (fun u => decide (u.target = i.val)) = [] := by
        apply List.length_eq_zero_iff.mp
        have hh := hlen
        let P (u : FeedbackGate I p) := decide (u.target = i.val)
        have hp : P (.sum (seeds j) t.val (fun h => t.property ⟨j, h⟩)) := decide_eq_true ht
        rw [List.filter_cons_of_pos hp, List.length_cons] at hh
        exact Nat.succ.inj hh
      have hpres (y : W) : schedulePerm rest y i.val = y i.val := by
        apply schedule_preserves_site
        intro u hu hui
        obtain ⟨l, v, rfl⟩ := fill_shape α hα h₀ seeds (hmem u hu)
        change i.val ∈ {seeds l, v.val} at hui
        rcases Finset.mem_insert.mp hui with he | he
        · exact i.property ⟨l, he.symm⟩
        · have hh : FeedbackGate.sum (p := p) (seeds l) v.val
              (fun h => v.property ⟨l, h⟩) ∈
                rest.filter (fun u => decide (u.target = i.val)) :=
            List.mem_filter.mpr ⟨hu, decide_eq_true (Finset.mem_singleton.mp he).symm⟩
          rw [hempty] at hh
          exact List.not_mem_nil hh
      rw [schedulePerm_cons, hpres]
      simp [FeedbackGate.target, FeedbackGate.offset, ht]
    · have hlen' : (rest.filter (fun u => decide (u.target = i.val))).length = 1 := by
        simpa [FeedbackGate.target, ht] using hlen
      obtain ⟨l, hl⟩ := ih hmem hlen'
      refine ⟨l, fun x => ?_⟩
      rw [schedulePerm_cons, hl]
      have hn : seeds l ≠ t.val := fun h => t.property ⟨l, h⟩
      simp [FeedbackGate.target, Ne.symm ht, hn]

omit [Fintype I] in
private theorem preserves_off_target (gs : List (FeedbackGate I p)) (x : W) (i : I)
    (h : ∀ g ∈ gs, i ≠ g.target) : schedulePerm gs x i = x i := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [schedulePerm_cons, ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact Function.update_of_ne (h g List.mem_cons_self) _ _

/-- On the actual penultimate visit, a local phase becomes a prepared
target phase of support exactly two. The target's basis probabilities,
including its support in the Reed–Solomon code, are unchanged. -/
theorem native_fill_phase_support_two (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (hk : 2 ≤ k) (i : Outside seeds) :
    ∃ (f : TargetFault α hα h₀ seeds) (z : W), hammingNorm z = 2 ∧
      f.ket = fun x => QuditPauli.phaseChar p (z ⬝ᵥ x) *
        syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  obtain ⟨before, g, after, hcut, hg, hlen⟩ := exists_penultimate α hα h₀ seeds hk i
  have hsub (u : FeedbackGate I p) (hu : u ∈ after) : u ∈ TargetFill α hα h₀ seeds := by
    rw [hcut]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
  obtain ⟨j, hj⟩ := one_remaining_sum α hα h₀ seeds i after hsub hlen
  obtain ⟨K, hK⟩ := fillPhase_at_location g (1 : ZMod p)
  let z : W := Pi.single i.val (α i.val) - Pi.single (seeds j) (α (seeds j))
  have hne : i.val ≠ seeds j := fun h => i.property ⟨j, h.symm⟩
  have hsupport : wordSupport z = {i.val, seeds j} := by
    ext t
    rw [mem_wordSupport]
    by_cases hti : t = i.val
    · subst t
      simp [z, Pi.single_eq_of_ne hne, h₀]
    · by_cases htj : t = seeds j
      · subst t
        simp [z, Pi.single_eq_of_ne hne.symm, h₀]
      · simp [z, hti, htj, Pi.single_eq_of_ne]
  refine ⟨.fill before after g hcut K, z, ?_, ?_⟩
  · rw [hammingNorm_eq_support_card, hsupport, Finset.card_pair hne]
  · funext x
    rw [fillPhase_ket α hα h₀ seeds before after g hcut 1 K hK, hg, one_mul]
    let y := (scaleByNodes α h₀) x
    let v := (schedulePerm after).symm y
    have hy : y i.val = v i.val + v (seeds j) := by
      have h := hj v
      rw [show schedulePerm after v = y from (schedulePerm after).apply_symm_apply y] at h
      exact h
    have hj' : y (seeds j) = v (seeds j) := by
      have hs (u : FeedbackGate I p) (hu : u ∈ after) : seeds j ≠ u.target := by
        obtain ⟨l, t, rfl⟩ := fill_shape α hα h₀ seeds (hsub u hu)
        exact fun h => t.property ⟨j, h⟩
      have hh : schedulePerm after v (seeds j) = v (seeds j) :=
        preserves_off_target after v (seeds j) hs
      rwa [show schedulePerm after v = y from (schedulePerm after).apply_symm_apply y] at hh
    congr 2
    change v i.val = z ⬝ᵥ x
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    change v i.val = y i.val - y (seeds j)
    rw [hy, hj', add_sub_cancel_right]

private theorem nonzero_syndromeAmplitude {A : Type} [Finite A] [AddCommGroup A]
    (C : AddSubgroup A) : syndromeAmplitude C ≠ 0 := by
  have hc : 0 < Nat.card C := Nat.card_pos
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hc)))

private theorem phase_nonzero (z : ZMod p) : QuditPauli.phaseChar p z ≠ 0 := by
  intro h
  have hn : QuditPauli.phaseChar p z * QuditPauli.phaseChar p (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [h, zero_mul] at hn
  exact zero_ne_one hn

/-- Native preparation of a single phase-half target can leave a
physical shift of weight two after perfect extraction, feedback, and
inverse Fourier. Each basis record kept by the faulty target is still
compatible with the original code. -/
theorem native_phaseHalf_shift_two {R : Type} (s : Schedule I) (α : W)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) (seeds : Fin (2 * d + 1) ↪ I)
    (i : Outside seeds) (j : I) (b : W) (ψ : R × ZMod p → ℂ) :
    let C := reedSolomon α (2 * d + 1)
    let v := polynomialJointKet α h₀ d ψ
    let c := polynomialFourierWeights p α hα h₀
    ∃ (f : TargetFault α hα h₀ seeds) (a : W) (η : OtherPorts I p → ℂ),
      hammingNorm a = 2 ∧ η ≠ 0 ∧
      onData (weightedFourierCircuit p c).adjoint.op
        (loadedHalf s C (d / 2) b 1 1 (nativeFaultBank α hα h₀ seeds j f)
          (wordAction (weightedFourierCircuit p c).op v)) =
        dataSpectator (dataWeyl a 0 v) η := by
  intro C v c
  obtain ⟨f, z, hb, hf⟩ := native_fill_phase_support_two α hα h₀ seeds (by omega) i
  let η : OtherPorts I p → ℂ := fun u =>
    QuditPauli.phaseChar p (z ⬝ᵥ PrivateReports.readRaw (outputSplit.symm (0, u)) j) *
      idealSpectator C (d / 2) 0 b u
  refine ⟨f, inverseShift c (-z), η, ?_, ?_, ?_⟩
  · rw [hammingNorm_eq_support_card, wordSupport_inverseShift]
    have he : wordSupport (-z) = wordSupport z := by
      ext t
      simp [wordSupport]
    rw [he, ← hammingNorm_eq_support_card, hb]
  · classical
    let y := PrivateReports.reported C (d / 2) ((0, b), 0)
    let u := (outputSplit y).2
    suffices h : η u ≠ 0 from fun h' => h (congrFun h' u)
    have hκ : idealSpectator C (d / 2) 0 b u = targetAmplitude C := by
      have hraw (t : I → C) :
          u = (outputSplit (PrivateReports.reported C (d / 2) ((0, b),
            fun j => (t j).val + 0))).2 ↔ t = 0 := by
        constructor
        · intro he
          funext j
          apply Subtype.ext
          funext l
          have hneq : (PrivateReports.rawSite (p := p) j l).2 ≠ .inr 0 := by
            simp [PrivateReports.rawSite]
          have hh := congrFun he ⟨PrivateReports.rawSite j l, hneq⟩
          change (0 : ZMod p) = (t j).val l + (0 : W) l at hh
          simpa using hh.symm
        · intro he
          subst t
          have he' : (fun j : I => ((0 : I → C) j).val + (0 : W)) = 0 := by
            funext j l
            simp
          rw [he']
      unfold idealSpectator
      simp only [intactSpectator, hraw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hA : targetAmplitude C ≠ 0 := by
      unfold targetAmplitude
      exact pow_ne_zero _ (nonzero_syndromeAmplitude C.toAddSubgroup)
    change QuditPauli.phaseChar p _ * idealSpectator C (d / 2) 0 b u ≠ 0
    rw [hκ]
    exact mul_ne_zero (phase_nonzero _) hA
  · rw [nativeFaultBank_eq, hf]
    have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
      simpa only [C, v, c, show Fintype.card I - d = 2 * d + 1 by omega] using
        polynomial_rotated_support α hα h₀ (d := d) (by omega) ψ
    exact phase_target_inverse_output s C (d / 2) b c j z v hC
      (CompiledRecoveryAttachment.radius_le_minDist p α hα (by omega) (by omega))

/-- A two-site shift of the encoded zero state has a nonzero
amplitude at the shifted zero word, where every one-site Weyl term
has zero amplitude. The discrimination is on the data word with
one fixed spectator configuration. -/
theorem shifted_zero_not_one_site {R : Type} (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) (a : W) (ha : hammingNorm a = 2)
    (c : R → ℂ) (r : R) (hr : c r ≠ 0) (η : OtherPorts I p → ℂ) (hη : η ≠ 0)
    (i : I) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    let ψ : R × W → ℂ := fun y => c y.1 * S y.2
    dataSpectator (dataWeyl a 0 ψ) η ∉ weylSetSpan {i} ψ := by
  intro S ψ
  classical
  obtain ⟨u, hu⟩ : ∃ u, η u ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (funext h)
  let y : Out := outputSplit.symm (a, u)
  let P : (R × Out → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => w (r, y), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hread : outputSplit y = (a, u) := outputSplit.apply_symm_apply _
  have hor : weylSetSpan {i} ψ ≤ LinearMap.ker P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, z, he, _, ξ, rfl⟩
    change dataSpectator (dataWeyl e z ψ) ξ (r, y) = 0
    change dataWeyl e z ψ (r, (outputSplit y).1) * ξ (outputSplit y).2 = 0
    rw [hread]
    have hw : hammingNorm e ≤ 1 := by
      simpa only [hammingNorm_eq_support_card, Finset.card_singleton] using Finset.card_le_card he
    have hne : a - e ≠ 0 := sub_ne_zero.mpr (fun h => by rw [← h, ha] at hw; omega)
    have hcard : hammingNorm (a - e) ≤ 3 := by
      rw [sub_eq_add_neg]
      have hneg : hammingNorm (-e) = hammingNorm e := by
        have h : wordSupport (-e) = wordSupport e := by ext j; simp [wordSupport]
        exact congrArg Finset.card h
      have h := hammingNorm_add_le a (-e)
      omega
    have hn : a - e ∉ zeroLabelCode α h₀ d := fun hh => by
      have h := card_lt_hammingNorm_add_of_mem_reedSolomon hα (zeroLabelCode_le α h₀ d hh) hne
      omega
    have hS : S (a - e) = 0 := ite_eq_right hn
    change QuditPauli.phaseChar p (z ⬝ᵥ (a - e)) * (c r * S (a - e)) * ξ u = 0
    rw [hS, mul_zero, mul_zero, zero_mul]
  intro hh
  have hz : dataSpectator (dataWeyl a 0 ψ) η (r, y) = 0 := hor hh
  change dataWeyl a 0 ψ (r, (outputSplit y).1) * η (outputSplit y).2 = 0 at hz
  rw [hread] at hz
  have hzero : S 0 ≠ 0 := by
    have h0 : (0 : W) ∈ (zeroLabelCode α h₀ d).toAddSubgroup := AddSubgroup.zero_mem _
    change syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup 0 ≠ 0
    rw [syndromeTarget, ite_eq_left h0]
    exact nonzero_syndromeAmplitude _
  have hprod := mul_ne_zero (mul_ne_zero hr hzero) hu
  apply hprod
  simpa only [dataWeyl, sub_self, dotProduct_zero, AddChar.map_zero_eq_one, one_mul, ψ] using hz

/-- A genuine native fill replacement defeats the one-site residual
claim on encoded zero, even with a single faulty target bank and
otherwise clean recovery. Repeating the report leader cannot undo
the phase already acquired by the data. -/
theorem native_phaseHalf_not_one_site (s : Schedule I) (α : W)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (hm : Fintype.card I = 3 * d + 1) (seeds : Fin (2 * d + 1) ↪ I)
    (i : Outside seeds) (j : I) (b : W) :
    let C := reedSolomon α (2 * d + 1)
    let ψ : Unit × W → ℂ := fun y => syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup y.2
    let c := polynomialFourierWeights p α hα h₀
    ∃ f : TargetFault α hα h₀ seeds, ∀ t : I,
      onData (weightedFourierCircuit p c).adjoint.op
        (loadedHalf s C (d / 2) b 1 1 (nativeFaultBank α hα h₀ seeds j f)
          (wordAction (weightedFourierCircuit p c).op ψ)) ∉ weylSetSpan {t} ψ := by
  intro C ψ c
  let v : Unit × ZMod p → ℂ := fun y => if y.2 = 0 then 1 else 0
  obtain ⟨f, a, η, ha, hη, h⟩ := native_phaseHalf_shift_two s α hα h₀
    (by omega) hm seeds i j b v
  have hψ : polynomialJointKet α h₀ d v = ψ := by
    funext y
    simp only [ψ, v, polynomialJointKet, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, FactoryProbes.labelZero_eq]
  rw [hψ] at h
  refine ⟨f, fun t => ?_⟩
  rw [h]
  simpa only [one_mul] using shifted_zero_not_one_site α hα h₀ hd hm a ha
    (fun _ : Unit => (1 : ℂ)) () one_ne_zero η hη t

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary

end

/-!
## Back-action in an unprotected two-basis verifier

A nondestructive code-membership comparison can accept every reported
word and still transfer a phase from the verifier into the candidate.
The verifier here uses an independently prepared uniform auxiliary
word and the actual addressed SUM schedule in each basis.
-/

section

open Matrix QuantumCircuit ManyBody
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.RecoveryTargetVerification

open PreparedFactory FactoryProbes JointPhaseExtractionFault RecoveryResourceBoundary
open RecoveryFaultLocations RecoveryVerifiedTarget RecoveryFaultSets
open AddressedFaultSupport FTQCLean.ReversibleArithmetic

variable {I : Type} [Fintype I] [DecidableEq I]

variable {p : ℕ} [Fact p.Prime]

variable {R : Type}

local notation "W" => I → ZMod p

/-- A single independently prepared verifier word is a one-lane
instance of the addressed recovery SUM program. -/
noncomputable def comparisonVisits (I : Type) [Fintype I] : List (Unit × I) :=
  Finset.univ.toList

/-- Fixed computational readout of the verifier word after the SUMs.
The live reference can be entangled with the incoming candidate. -/
noncomputable def comparison (β : W → ℂ) (report : W) (ψ : R × W → ℂ) : R × W → ℂ :=
  fun y => ψ y * β (report - y.2)

theorem comparison_physical [Fintype R] [DecidableEq R]
    (β : W → ℂ) (report : W) (ψ : R × W → ℂ) (r : R) (x : W) :
    (((1 : Matrix R R ℂ) ⊗ₖ
      AddressedFaultSupport.eval (RepeatedExtraction.addressedExtraction
        (p := p) (comparisonVisits I))).mulVec
        (fun y => ψ (y.1, (RepeatedExtraction.wordBasis y.2).1) *
          β ((RepeatedExtraction.wordBasis y.2).2 ())))
      (r, RepeatedExtraction.wordBasis.symm (x, fun _ : Unit => report)) =
      comparison β report ψ (r, x) := by
  classical
  exact RepeatedExtraction.extraction_raw_branch (comparisonVisits I)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    (fun y => ψ (y.1, y.2.1) * β (y.2.2 ())) r x (fun _ => report)

/-- The two comparisons with an actual weighted Fourier between them.
Final amplitudes are in the rotated basis, ready for use as a target. -/
noncomputable def verification (c : I → (ZMod p)ˣ)
    (β₁ β₂ : W → ℂ) (a b : W) (ψ : R × W → ℂ) : R × W → ℂ :=
  comparison β₂ b (wordAction (weightedFourierCircuit p c).op (comparison β₁ a ψ))

omit [Fintype I] [DecidableEq I] in
open scoped _root_.Classical in
private theorem comparison_clean (C : AddSubgroup W) (report : W) (hr : report ∈ C)
    (ψ : R × W → ℂ) :
    comparison (syndromeTarget C) report ψ =
      fun y => if y.2 ∈ C then syndromeAmplitude C * ψ y else 0 := by
  funext y
  have h : report - y.2 ∈ C ↔ y.2 ∈ C := by
    constructor
    · intro h
      simpa using C.sub_mem hr h
    · exact C.sub_mem hr
  simp [comparison, syndromeTarget, h, mul_ite, mul_comm]

open scoped _root_.Classical in
/-- The ideal two comparisons project arbitrary incoming amplitudes
onto the required uniform word. Every accepting pair of records is
handled separately. The coefficient still depends on the reference. -/
theorem ideal_verification (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {k : ℕ} (hk : k < Fintype.card I) :
    let C := (zeroLabelCode α h₀ k).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    ∀ a ∈ C, ∀ b ∈ D, ∀ ψ : R × W → ℂ,
      verification c (syndromeTarget C) (syndromeTarget D) a b ψ =
        fun y => ((weightedFourierCircuit p c).op 0 0 *
          ∑ x ∈ Finset.univ.filter (· ∈ C), syndromeAmplitude C * ψ (y.1, x)) *
            syndromeTarget D y.2 := by
  classical
  intro C D c a ha' b hb' ψ
  let U := (weightedFourierCircuit p c).op
  have hU (x y : W) (hx : x ∈ C) (hy : y ∈ D) : U y x = U 0 0 := by
    have hann := (weightedAnnihilator_iff_reedSolomon α ha h₀ hk y).mpr hy x hx
    change (∑ i, x i * ((c i : ZMod p) * y i)) = 0 at hann
    have he : (∑ i, y i * ((c i : ZMod p) * x i)) = 0 := by
      rw [← hann]
      exact Finset.sum_congr rfl fun i _ => by ring
    change (weightedFourierCircuit p c).op y x = (weightedFourierCircuit p c).op 0 0
    simp only [weightedFourierCircuit_op, Finset.prod_mul_distrib, ← AddChar.map_sum_eq_prod,
      he, AddChar.map_zero_eq_one, Pi.zero_apply, mul_zero, Finset.prod_const_one]
  simp only [verification, comparison_clean C a ha', comparison_clean D b hb']
  funext y
  by_cases hy : y.2 ∈ D
  · rw [ite_eq_left hy, syndromeTarget, ite_eq_left hy]
    change syndromeAmplitude D *
      (U *ᵥ (fun x => if x ∈ C then syndromeAmplitude C * ψ (y.1, x) else 0)) y.2 = _
    rw [Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    rw [show (∑ x ∈ Finset.univ.filter (· ∈ C),
        U y.2 x * (syndromeAmplitude C * ψ (y.1, x))) =
        U 0 0 * ∑ x ∈ Finset.univ.filter (· ∈ C), syndromeAmplitude C * ψ (y.1, x)
      from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by rw [hU x y.2 (Finset.mem_filter.mp hx).2 hy]]
    exact mul_comm _ _
  · simp [hy, syndromeTarget]

omit [DecidableEq I] in
private theorem comparison_phased (C : AddSubgroup W) (z : W) (report : W)
    (ψ : R × W → ℂ) :
    comparison (fun x => QuditPauli.phaseChar p (z ⬝ᵥ x) * syndromeTarget C x) report ψ =
      QuditPauli.phaseChar p (z ⬝ᵥ report) •
        dataWeyl 0 (-z) (comparison (syndromeTarget C) report ψ) := by
  funext y
  simp only [comparison, dataWeyl, sub_zero, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, neg_dotProduct]
  ring

/-- Returning to the source basis shows a two-site translation, with
the full accepted record's scalar and reference amplitudes retained. -/
theorem verification_phase_pullback (c : I → (ZMod p)ˣ)
    (C D : AddSubgroup W) (hFourier : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C =
      syndromeTarget D)
    (a b : W) (ha : a ∈ C) (hb : b ∈ D) (v : R → ℂ) (z : W) :
    let ψ := fun (y : R × W) => v y.1 * syndromeTarget C y.2
    wordAction (weightedFourierCircuit p c).adjoint.op
      (verification c (syndromeTarget C)
        (fun x => QuditPauli.phaseChar p (z ⬝ᵥ x) * syndromeTarget D x) a b ψ) =
      (QuditPauli.phaseChar p (z ⬝ᵥ b) * (syndromeAmplitude D * syndromeAmplitude C)) •
        dataWeyl (inverseShift c (-z)) 0 ψ := by
  classical
  intro ψ
  have h₁ : comparison (syndromeTarget C) a ψ = syndromeAmplitude C • ψ := by
    rw [comparison_clean C a ha]
    funext y
    by_cases h : y.2 ∈ C
    · simp [h]
    · simp [h, ψ, syndromeTarget]
  have hφ : wordAction (weightedFourierCircuit p c).op ψ =
      fun y => v y.1 * syndromeTarget D y.2 := by
    funext y
    change ((weightedFourierCircuit p c).op *ᵥ (v y.1 • syndromeTarget C)) y.2 = _
    rw [Matrix.mulVec_smul, hFourier]
    rfl
  have h₂ : comparison (syndromeTarget D) b (wordAction (weightedFourierCircuit p c).op ψ) =
      syndromeAmplitude D • wordAction (weightedFourierCircuit p c).op ψ := by
    rw [comparison_clean D b hb, hφ]
    funext y
    by_cases h : y.2 ∈ D
    · simp [h]
    · simp [h, syndromeTarget]
  have hs (s : ℂ) (φ : R × W → ℂ) :
      comparison (syndromeTarget D) b (s • φ) = s • comparison (syndromeTarget D) b φ := by
    ext y
    simp only [comparison, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hw (s : ℂ) (φ : R × W → ℂ) :
      dataWeyl (p := p) 0 (-z) (s • φ) = s • dataWeyl 0 (-z) φ := by
    ext y
    simp only [dataWeyl, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [verification, comparison_phased D z b, h₁]
  simp only [map_smul]
  rw [hs, h₂, hw, hw]
  simp only [map_smul]
  rw [inverseFourier_dataWeyl, wordFourier_cancel]
  have hzero : inversePhase c (0 : W) = 0 := funext fun i => mul_zero _
  simp [hzero, dotProduct_zero, smul_smul, mul_comm (syndromeAmplitude C)]

/-- A one-site error cannot reach a word at distance greater than
one from the support of a ket, including with coherent errors. -/
private theorem one_site_vanishes (C : AddSubgroup W) (a : W)
    (hfar : ∀ x ∈ C, 1 < hammingNorm (a - x)) (E : Matrix W W ℂ)
    (hE : E ∈ siteErrors (fun _ : I => ZMod p) 1) :
    (E *ᵥ syndromeTarget C) a = 0 := by
  let L : Matrix W W ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun E => (E *ᵥ syndromeTarget C) a
      map_add' := fun F G => congrFun (Matrix.add_mulVec F G _) _
      map_smul' := fun z F => congrFun (Matrix.smul_mulVec z F _) _ }
  have h : siteErrors (fun _ : I => ZMod p) 1 ≤ LinearMap.ker L := by
    rw [siteErrors_eq_span]
    refine Submodule.span_le.mpr fun F hF => ?_
    classical
    change (F *ᵥ syndromeTarget C) a = 0
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ C
    · have hne : ∃ i ∉ F.opSupport, a i ≠ x i := by
        by_contra! he
        have hle := hammingNorm_le_card_of_forall_notMem (x := a - x)
          (fun i hi => sub_eq_zero.mpr (he i hi))
        exact (not_le_of_gt (hfar x hx)) (hle.trans hF)
      rw [(isSupportedOn_opSupport F).1 _ _ hne, zero_mul]
    · rw [syndromeTarget, ite_eq_right hx, mul_zero]
  exact h hE

omit [DecidableEq I] in
private theorem inverseShift_neg_weight (c : I → (ZMod p)ˣ) (z : W) :
    hammingNorm (inverseShift c (-z)) = hammingNorm z := by
  classical
  rw [hammingNorm_eq_support_card, hammingNorm_eq_support_card]
  congr 1
  ext i
  simp only [mem_wordSupport, inverseShift, Pi.neg_apply, div_ne_zero_iff, neg_ne_zero]
  exact and_iff_left (c i).ne_zero

omit [DecidableEq I] in
private theorem twiceDegree_far (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (a : W) (hw : hammingNorm a = 2) :
    ∀ x ∈ (zeroLabelCode α h₀ (2 * d)).toAddSubgroup, 1 < hammingNorm (a - x) := by
  intro x hx
  by_contra! h
  have hxw : hammingNorm x ≤ 3 := by
    have hle := hammingNorm_add_le (x - a) a
    have hn : hammingNorm (x - a) = hammingNorm (a - x) := by
      rw [← hammingDist_eq_hammingNorm_sub, hammingDist_comm, hammingDist_eq_hammingNorm_sub]
    rw [sub_add_cancel, hn, hw] at hle
    omega
  by_cases hn : x = 0
  · rw [hn, sub_zero, hw] at h
    omega
  · have hh := zeroLabel_nonzero_weight p α ha h₀ (d := 2 * d) hx hn
    omega

private theorem syndromeAmplitude_ne {A : Type} [AddCommGroup A] [Finite A]
    (C : AddSubgroup A) : syndromeAmplitude C ≠ 0 := by
  have hz := target_zero_ne C
  rwa [syndromeTarget, ite_eq_left (C.zero_mem)] at hz

/-- In the dit-half target construction, raw SUM membership checks
in both bases can accept a physical two-site residual. The one
fault is in the second verifier's native RS fill, with the incoming
candidate and first verifier ideal. Every accepted pair of reports
has a nonzero branch on each nonzero reference amplitude, and the
branch lies outside the linear one-site error span of the target. -/
theorem dit_target_verifier_counterexample (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (seeds : Fin (d + 1) ↪ I) (i : ZeroLabelEncoder.Outside seeds) :
    let C := (zeroLabelCode α h₀ (2 * d)).toAddSubgroup
    let D := (reedSolomon α (d + 1)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    ∃ f : TargetFault α ha h₀ seeds, ∀ a ∈ C, ∀ b ∈ D, ∀ (v : R → ℂ) (r : R), v r ≠ 0 →
      ¬ SelectedSupport p (syndromeTarget D)
        (fun x => verification c (syndromeTarget C) f.ket a b
          (fun y => v y.1 * syndromeTarget C y.2) (r, x)) := by
  intro C D c
  obtain ⟨f, z, hz, hf⟩ := native_fill_phase_support_two α ha h₀ seeds (by omega) i
  refine ⟨f, fun a haC b hbD v r hr hs => ?_⟩
  let ψ : R × W → ℂ := fun y => v y.1 * syndromeTarget C y.2
  have hF : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    rw [show syndromeTarget C = polynomialLabelKet α h₀ (2 * d) 0 from
      (FactoryProbes.labelZero_eq p α h₀ (2 * d)).symm]
    exact polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm
  have hI : (weightedFourierCircuit p c).adjoint.op *ᵥ syndromeTarget D = syndromeTarget C := by
    have hu : (weightedFourierCircuit p c).opᴴ * (weightedFourierCircuit p c).op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
    rw [← hF, Matrix.mulVec_mulVec, UnitaryCircuit.op_adjoint, hu, Matrix.one_mulVec]
  have hfault := rotate_support p .inverse c hs
  rw [fourierLayer_inverse, hI] at hfault
  obtain ⟨E, hE, hEq⟩ := hfault
  let u := inverseShift c (-z)
  have hu₂ : hammingNorm u = 2 := (inverseShift_neg_weight c z).trans hz
  have hv := one_site_vanishes C u (twiceDegree_far α ha h₀ hd hm u hu₂) E hE
  have hph := verification_phase_pullback c C D hF a b haC hbD v z
  rw [← hf] at hph
  have hbranch := congrFun hph (r, u)
  change ((weightedFourierCircuit p c).adjoint.op *ᵥ
    (fun x => verification c (syndromeTarget C) f.ket a b ψ (r, x))) u = _ at hbranch
  rw [congrFun hEq u, hv] at hbranch
  simp only [u, dataWeyl, sub_self, dotProduct_zero, AddChar.map_zero_eq_one, one_mul,
    Pi.smul_apply, smul_eq_mul] at hbranch
  have hχ : QuditPauli.phaseChar p (z ⬝ᵥ b) ≠ 0 := by
    intro hn
    have he : QuditPauli.phaseChar p (z ⬝ᵥ b) *
        QuditPauli.phaseChar p (-(z ⬝ᵥ b)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hn, zero_mul] at he
    exact zero_ne_one he
  exact (mul_ne_zero (mul_ne_zero hχ (mul_ne_zero (syndromeAmplitude_ne D)
    (syndromeAmplitude_ne C))) (mul_ne_zero hr (target_zero_ne C))) hbranch.symm

omit [DecidableEq I] in
/-- Beyond the full interpolation dimension, the Reed--Solomon
membership test accepts every word. -/
theorem reedSolomon_eq_top_of_card_le (α : W) (ha : Function.Injective α)
    {k : ℕ} (hk : Fintype.card I ≤ k) :
    reedSolomon α k = ⊤ := by
  have htop : reedSolomon α (Fintype.card I) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_reedSolomon ha le_rfl, finrank_top, Module.finrank_fintype_fun_eq_card]
  exact top_unique (htop ▸ reedSolomon_mono α hk)

omit [DecidableEq I] in
/-- At the actual complementary dimension, no word of weight two
is within one site of a codeword when the source degree is at least
three. -/
theorem complementary_word_far (α : W) (ha : Function.Injective α)
    {k : ℕ} (hk : 3 ≤ k) (v : W) (hv : hammingNorm v = 2) :
    ∀ x ∈ (reedSolomon α (Fintype.card I - k)).toAddSubgroup, 1 < hammingNorm (v - x) := by
  intro x hx
  by_contra! h
  have hw : hammingNorm x ≤ 3 := by
    have he := hammingNorm_add_le (x - v) v
    have hn : hammingNorm (x - v) = hammingNorm (v - x) := by
      rw [← hammingDist_eq_hammingNorm_sub, hammingDist_comm, hammingDist_eq_hammingNorm_sub]
    rw [sub_add_cancel, hn, hv] at he
    omega
  by_cases hz : x = 0
  · rw [hz, sub_zero, hv] at h
    omega
  · have hh := card_lt_hammingNorm_add_of_mem_reedSolomon ha hx hz
    have hcard : hammingNorm x ≤ Fintype.card I := by
      classical
      exact Finset.card_filter_le _ _
    omega

omit [DecidableEq I] in
/-- The corrected complementary test rejects the same report pair
that the literal dimension bound admits. -/
theorem complement_rejects_weight_two (α : W) (ha : Function.Injective α)
    (C : Set W) {k : ℕ} (hk : 3 ≤ k) (q v : W) (hv : hammingNorm v = 2) :
    PairedReplacement.reject p C (reedSolomon α (Fintype.card I - k))
      (PairedReplacement.packProbe p q v) = 1 := by
  apply PairedReplacement.reject_pack_far
  intro h
  obtain ⟨_, _, x, hx, J, hJ, he⟩ := (PairedProbe.near_iff_shared_support _ _ _ _ _).mp h
  have hle : hammingNorm (v - x) ≤ 1 :=
    (hammingNorm_le_card_of_forall_notMem (x := v - x)
      (fun i hi => sub_eq_zero.mpr (he i hi).2.symm)).trans hJ
  exact (not_le_of_gt (complementary_word_far α ha hk v hv x hx)) hle

private theorem lastFill_output_replacement (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {k : ℕ} (e : Fin k ↪ I)
    (pre : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = pre ++ [g])
    (E : Matrix W W ℂ) (hE : E.IsSupportedOn g.ports) :
    let l : NativePreparationLocation p α ha h₀ e := .fill pre [] g cut
    ∃ K : Matrix (l.Local p) (l.Local p) ℂ, locatedPreparation p α ha h₀ e l K =
      E *ᵥ syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  obtain ⟨K, hK⟩ := afterLocation_as_replacement p g E
    (ManyBody.mem_supportedOperators_iff.mpr hE)
  refine ⟨K, ?_⟩
  change fourthReplacement p e pre [] g K = _
  simp only [fourthReplacement, List.map_nil, eval, Matrix.one_mulVec, ← hK,
    ← Matrix.mulVec_mulVec]
  congr 1
  have hF : (fun y => (FifthPreparation.seedFourier p e).op y 0) =
      (FifthPreparation.seedFourier p e).op *ᵥ Pi.single (0 : W) 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hP : eval ((ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)).map
      FeedbackGate.addressed) = g.addressed.op * eval (pre.map FeedbackGate.addressed) := by
    rw [cut, List.map_append, eval_append]
    simp [eval]
  rw [hF, Matrix.mulVec_mulVec, ← hP, Matrix.mulVec_mulVec]
  change FifthPreparation.preparationOp p α ha h₀ e *ᵥ Pi.single (0 : W) 1 = _
  funext y
  rw [Matrix.mulVec_single_one]
  change FifthPreparation.preparationOp p α ha h₀ e y 0 = _
  rw [FifthPreparation.preparationOp_zero, labelZero_eq]

private theorem sourceError_rotate (c : I → (ZMod p)ˣ) (C D : AddSubgroup W)
    (hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D) (v : W) :
    (weightedFourierCircuit p c).op *ᵥ (sourceError p c 0 v *ᵥ syndromeTarget C) =
      shifted p D v := by
  have hp : weightedFourierPhaseShift p c (fun i => -(c i : ZMod p) * v i) = v := by
    funext i
    change -(-(c i : ZMod p) * v i) / (c i : ZMod p) = v i
    rw [neg_mul, neg_neg, mul_comm, mul_div_cancel_right₀ _ (c i).ne_zero]
  have hid : forwardMatrix (Equiv.addRight (0 : W)) = 1 := by
    ext x y
    simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
    rfl
  rw [sourceError, hid, one_mul, Matrix.mulVec_mulVec, weightedFourierCircuit_phaseError,
    hp, ← Matrix.mulVec_mulVec, hU, forwardMatrix_mulVec]
  funext x
  rw [Equiv.addRight_symm_apply, shifted, sub_eq_add_neg]

/-- In the literal program the paired predicate tests dimension
`2*k+1`. At source degree `2*d` that predicate is vacuous on the
Fourier word. One two-port phase at a last fill SUM on block one
therefore reaches the retained block with two-coordinate support.
This uses the actual pair report and elementary selection circuit. -/
theorem literal_dit_factory_fault (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) :
    let C := (zeroLabelCode α h₀ (2 * d)).toAddSubgroup
    let T := (reedSolomon α (2 * (2 * d) + 1) : Set W)
    ∃ (l : NativePreparationLocation p α ha h₀ e) (K : Matrix (l.Local p) (l.Local p) ℂ)
      (y : W), hammingNorm y = 2 ∧
      PairedReplacement.reject p (C : Set W) T (PairedReplacement.packProbe p 0 y) = 0 ∧
      PairedReplacement.reject p (C : Set W) (reedSolomon α (d + 1))
        (PairedReplacement.packProbe p 0 y) = 1 ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : R → ℂ) (r : R), ψ r ≠ 0 →
        let bank : PreBank I p := fun _ => PrivateRejectionFlags.finishedLane p (C : Set W) 0
        ¬ SelectedSupport p (syndromeTarget C) (fun x =>
          (nativeSourceBranch p R α ha h₀ e .first l K 0 *ᵥ ψ)
            (selectedSourceRecord p (C : Set W) T ((r, 0), bank) 0 y 0 x)) := by
  classical
  intro C T
  let D := (reedSolomon α (Fintype.card I - 2 * d)).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  let S := syndromeTarget C
  let U := (weightedFourierCircuit p c).op
  obtain ⟨pre, g, a, b, hab, hcut, rfl⟩ :=
    nativeFill_lastSUM_of_lt p α ha h₀ e (by omega) (by omega)
  let g : FeedbackGate I p := .sum a b hab
  let y : W := Pi.single a 1 + Pi.single b 1
  have hy : hammingNorm y = 2 := by
    have hw : wordSupport y = {a, b} := by
      ext i
      by_cases hia : i = a
      · subst i
        simp [y, mem_wordSupport, Pi.single_eq_of_ne hab]
      · by_cases hib : i = b
        · subst i
          simp [y, mem_wordSupport, Pi.single_eq_of_ne hab.symm]
        · simp [y, mem_wordSupport, hia, hib, Pi.single_eq_of_ne]
    rw [hammingNorm_eq_support_card, hw, Finset.card_pair hab]
  have hports : ∀ i ∉ g.ports, y i = 0 := by
    intro i hi
    have hh : i ≠ a ∧ i ≠ b := by simpa [g, FeedbackGate.ports] using hi
    simp [y, Pi.single_eq_of_ne, hh.1, hh.2]
  let E := sourceError p c 0 y
  obtain ⟨K, hK⟩ := lastFill_output_replacement α ha h₀ e pre g hcut E
    (sourceError_supported p c 0 y _ (fun _ _ => rfl) hports)
  let l : NativePreparationLocation p α ha h₀ e := .fill pre [] g hcut
  have hT : reedSolomon α (2 * (2 * d) + 1) = ⊤ :=
    reedSolomon_eq_top_of_card_le α ha (by omega)
  have hf : PairedReplacement.reject p (C : Set W) T (PairedReplacement.packProbe p 0 y) = 0 := by
    apply (PairedReplacement.reject_pack p _ _ _ _).mpr
    apply (PairedProbe.near_iff_shared_support _ _ 1 _ _).mpr
    exact ⟨0, C.zero_mem, y, by change y ∈ reedSolomon α (2 * (2 * d) + 1); rw [hT]; trivial,
      ∅, by simp, fun _ _ => ⟨rfl, rfl⟩⟩
  have hfix := complement_rejects_weight_two α ha (C : Set W)
    (k := 2 * d) (by omega) 0 y hy
  rw [show Fintype.card I - 2 * d = d + 1 by omega] at hfix
  refine ⟨l, K, y, hy, hf, hfix, ?_⟩
  intro R _ _ ψ r hr bank hs
  have hU : U *ᵥ S = syndromeTarget D := by
    rw [show S = polynomialLabelKet α h₀ (2 * d) 0 from (labelZero_eq p α h₀ (2 * d)).symm]
    exact polynomialFourier_zeroLabel_eq_target α ha h₀ (by omega)
  have hf' : ¬ PairedReplacement.reject p (C : Set W) T
      (PairedReplacement.packProbe p 0 y) = 1 := by rw [hf]; exact zero_ne_one
  have hclean : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) = S := by
    funext x
    rw [FifthPreparation.preparationOp_zero, labelZero_eq]
  have hb : ∀ x, (nativeSourceBranch p R α ha h₀ e .first l K 0 *ᵥ ψ)
      (selectedSourceRecord p (C : Set W) T ((r, 0), bank) 0 y 0 x) =
        (ψ r * probeProfile p C 0 0 bank * S 0) * sourceFirst p c D (E *ᵥ S) S 0 y x := by
    intro x
    rw [nativeSourceBranch, nativeSourceBranchWithPredicate, hclean, hK, selectedSourceRecord]
    simp only [SourceResource.kets, hf', ite_false]
    have he := sourceBranchWithPredicate_on_image p α ha h₀ e D T hU
      (E *ᵥ S) S S ψ 0 r 0 y 0 x 0 bank
    change (sourceBranchWithPredicate p R α ha h₀ e T (E *ᵥ S) S S 0 *ᵥ ψ)
      (coherentImage p (C : Set W) T (((((r, 0), bank), x), 0),
        PairedReplacement.packProbe p 0 y)) = _ at he
    rw [he]
    exact ite_eq_left (funext fun _ => hf)
  have hrotate : U *ᵥ sourceFirst p c D (E *ᵥ S) S 0 y =
      (S 0 * syndromeTarget D 0) • shifted p D y := by
    have hInv : U * (weightedFourierCircuit p c).adjoint.op = 1 := by
      rw [QuantumCircuit.UnitaryCircuit.op_adjoint]
      exact Matrix.mem_unitaryGroup_iff.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
    rw [sourceFirst, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
    have hb₀ : (fun x => (E *ᵥ S) x * S (0 - x)) = S 0 • (E *ᵥ S) := by
      funext x
      by_cases h : x ∈ C
      · have hneg : 0 - x ∈ C := C.sub_mem C.zero_mem h
        simp only [S, syndromeTarget, ite_eq_left hneg, ite_eq_left C.zero_mem, Pi.smul_apply,
          smul_eq_mul, mul_comm]
      · have hid : forwardMatrix (Equiv.addRight (0 : W)) = 1 := by
          ext u v
          simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
          rfl
        have hx : (E *ᵥ S) x = 0 := by
          change (sourceError p c 0 y *ᵥ S) x = 0
          rw [sourceError, hid, one_mul, syndromePhaseError, Matrix.mulVec_diagonal]
          exact mul_eq_zero_of_right _ (show S x = 0 from ite_eq_right h)
        simp [hx]
    rw [hb₀, Matrix.mulVec_smul, sourceError_rotate c C D hU]
    funext x
    by_cases hx : x - y ∈ D
    · have hn : y - x ∈ D := by rwa [← neg_sub, D.neg_mem_iff]
      simp only [shifted, syndromeTarget, ite_eq_left hx, ite_eq_left hn, ite_eq_left D.zero_mem,
        Pi.smul_apply, smul_eq_mul, mul_assoc]
    · simp [shifted, syndromeTarget, hx]
  have hs' := rotate_support p .forward c hs
  rw [fourierLayer_forward, hU, funext hb] at hs'
  obtain ⟨L, hL, he⟩ := hs'
  change U *ᵥ ((ψ r * probeProfile p C 0 0 bank * S 0) •
    sourceFirst p c D (E *ᵥ S) S 0 y) = L *ᵥ syndromeTarget D at he
  rw [Matrix.mulVec_smul, hrotate] at he
  have hv := one_site_vanishes D y (complementary_word_far α ha (k := 2 * d) (by omega) y hy) L hL
  have hn := congrFun he y
  rw [hv] at hn
  have hbank : probeProfile p C 0 0 bank = S 0 := by
    rw [probeProfile, ite_eq_left rfl, shifted_zero]
  simp only [Pi.smul_apply, smul_eq_mul, hbank, shifted, sub_self] at hn
  have hS : S 0 ≠ 0 := target_zero_ne C
  have hD : syndromeTarget D 0 ≠ 0 := target_zero_ne D
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hS) hS)
    (mul_ne_zero (mul_ne_zero hS hD) hD)) hn

/-- Using the actual complementary test in the same addressed
selection circuit suffices for native preparation faults in block
one, two or five. This is the dit-half resource after its ideal
target rotation, with all original records and the reference fixed. -/
theorem dit_target_source_support {R : Type} [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (e : Fin (2 * d) ↪ I)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ)
    (f : W) (r : R) (q y w spare : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ (2 * d)).toAddSubgroup
    let D := (reedSolomon α (d + 1)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    SelectedSupport p (syndromeTarget D)
      ((weightedFourierCircuit p c).op *ᵥ fun x =>
        (nativeSourceBranchWithPredicate p R α ha h₀ e (D : Set W) source loc K f *ᵥ ψ)
          (selectedSourceRecord p (C : Set W) (D : Set W) ((r, w), bank) q y spare x)) := by
  intro C D c
  have hdim : Fintype.card I - 2 * d = d + 1 := by omega
  obtain ⟨J, E, hJ, hE, he⟩ := nativeSource_complement_selected_supported p α ha h₀ e
    (by omega) source loc K f r q y w spare bank
  have he' := he ψ
  simp only [hdim] at he'
  have hs : SelectedSupport p (syndromeTarget C) (ψ r • (E *ᵥ syndromeTarget C)) := by
    refine ⟨ψ r • E, (hE.smul _).mem_siteErrors hJ, ?_⟩
    rw [Matrix.smul_mulVec]
  have hout := rotate_support p .forward c hs
  have hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    rw [show syndromeTarget C = polynomialLabelKet α h₀ (2 * d) 0 from
      (labelZero_eq p α h₀ (2 * d)).symm]
    exact polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm
  rw [fourierLayer_forward, hU] at hout
  rw [he']
  exact hout

/-- A native preparation replacement in block three or four,
followed by the addressed complementary check and the ideal output
rotation, supplies a dit-half target with one-site support. The
fixed bank here is the physical compiler image of the two raw probes. -/
theorem dit_target_probe_support {R : Type} [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (e : Fin (2 * d) ↪ I)
    (b : ProbeResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ)
    (f : W) (s : TailReference R I p) (q y spare : W) :
    let C := (zeroLabelCode α h₀ (2 * d)).toAddSubgroup
    let D := (reedSolomon α (d + 1)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    SelectedSupport p (syndromeTarget D)
      ((weightedFourierCircuit p c).op *ᵥ fun x =>
        (probePreparationWithPredicate p α ha h₀ e (D : Set W) b loc K f *ᵥ ψ)
          (selectedSourceRecord p (C : Set W) (D : Set W) s q y spare x)) := by
  intro C D c
  have hs := probeTail_selectedSupport p α ha h₀ e (by omega) (D : Set W) b
    (locatedPreparation p α ha h₀ e loc K) ψ f s q y spare
  have h := rotate_support p .forward c hs
  have hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    rw [show syndromeTarget C = polynomialLabelKet α h₀ (2 * d) 0 from
      (labelZero_eq p α h₀ (2 * d)).symm]
    exact polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm
  rw [fourierLayer_forward, hU] at h
  have hC : (C : Set W) = (zeroLabelCode α h₀ (2 * d) : Set W) := rfl
  rw [hC]
  simpa only [probePreparationWithPredicate] using h

end FTQCLean.AharonovBenOr.RecoveryTargetVerification

end
