/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryNativeTargetFault

/-!
# The last two visits of a native target fill

The penultimate SUM into a nonseed admits a phase fault on its
target output. The last SUM pulls that phase back onto both its
control and target. This applies to the actual list order, with
no fixed enumeration of coefficient visits assumed.
-/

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
