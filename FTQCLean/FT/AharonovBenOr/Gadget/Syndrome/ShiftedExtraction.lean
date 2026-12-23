/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanWeylPreservation

/-!
# Shifted and phase-twisted extraction banks

Different banks can carry different displacements. At each raw record the
displacements determine the report cosets, not the logical input word.
Phases on pre-extraction bank words are split into a record factor and a
data factor; discarding the latter would in general change the channel.
-/

namespace FTQCLean.AharonovBenOr.ShiftedExtraction

open Matrix FeedbackGate AddressedFaultSupport QuantumCircuit
open CleanRawSyndromeInstrument CleanNativeReserve
open RecoveryCosetReserve CleanPhaseRange
open scoped BigOperators Matrix Kronecker

section Algebra

variable {W S B R : Type*} [AddCommGroup W] [AddCommGroup S] [Fintype B]

/-- At fixed bank report, ignore the scalar phase for the moment. -/
noncomputable def amp (check : W →+ S) (c : ℂ) (raw a : B → W) (x : W) : ℂ :=
  ∏ j, target check c (raw j - x - a j)

theorem amp_eq (check : W →+ S) (c : ℂ) (raw a : B → W) {x y : W}
    (h : check x = check y) :
    amp check c raw a x = amp check c raw a y := by
  classical
  unfold amp
  apply Finset.prod_congr rfl
  intro j hj
  simp [CleanRawSyndromeInstrument.target, map_sub, h]

theorem check_of_amp_ne_zero (check : W →+ S) (c : ℂ) (raw a : B → W) {e : W}
    (h : amp check c raw a e ≠ 0) (j : B) :
    check (raw j - (e + a j)) = 0 := by
  classical
  by_contra hn
  apply h
  unfold amp
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  have he : raw j - e - a j = raw j - (e + a j) := by abel
  rw [he, CleanRawSyndromeInstrument.target, ite_eq_right hn]

/-- A nonzero common raw report on a cross term constrains the sum of
the syndrome and the bank shift, not either contribution separately. -/
theorem shared_report_forces_total (check : W →+ S) (c₁ c₂ : ℂ) (raw a b : B → W)
    {e f : W} (h₁ : amp check c₁ raw a e ≠ 0)
    (h₂ : amp check c₂ raw b f ≠ 0) (j : B) :
    check (e + a j) = check (f + b j) := by
  have ha := check_of_amp_ne_zero check c₁ raw a h₁ j
  have hb := check_of_amp_ne_zero check c₂ raw b h₂ j
  rw [map_sub, sub_eq_zero] at ha hb
  exact ha.symm.trans hb

/-- Independent input-bank characters induce a common diagonal data
factor as well as a raw-record factor. This is an amplitude identity. -/
theorem factored_product (check : W →+ S) (c : ℂ) (raw a : B → W)
    (χ : B → W → ℂ) (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y) (x : W) :
    (∏ j, χ j (raw j - x) * target check c (raw j - x - a j)) =
      (∏ j, χ j (raw j)) * (∏ j, χ j (-x)) * amp check c raw a x := by
  classical
  simp only [sub_eq_add_neg, hχ, amp, Finset.prod_mul_distrib]

/-- The factor even holds when the input word lies outside the coset,
where the amplitudes on both sides are zero. -/
theorem factored_on_coset (check : W →+ S) (c : ℂ) (raw a : B → W)
    (χ : B → W → ℂ) (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y)
    (e : W) (ψ : W × R → ℂ) (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (x : W) (r : R) :
    (∏ j, χ j (raw j - x) * target check c (raw j - x - a j)) * ψ (x, r) =
      ((∏ j, χ j (raw j)) * amp check c raw a e) *
        ((∏ j, χ j (-x)) * ψ (x, r)) := by
  rw [factored_product check c raw a χ hχ]
  by_cases hx : check x = check e
  · rw [amp_eq check c raw a hx]
    ring
  · have hz := hψ (x, r) hx
    simp [hz]

/-- Cross-syndrome raw branches can be discarded only when the total
syndromes differ on some bank. The two fault paths may share a report. -/
theorem shifted_cross_zero (check : W →+ S) (c₁ c₂ : ℂ) (raw a b : B → W)
    {e f : W} (j : B) (h : check (e + a j) ≠ check (f + b j)) :
    amp check c₁ raw a e * star (amp check c₂ raw b f) = 0 := by
  by_cases h₁ : amp check c₁ raw a e = 0
  · simp [h₁]
  by_cases h₂ : amp check c₂ raw b f = 0
  · simp [h₂]
  exact (h (shared_report_forces_total check c₁ c₂ raw a b h₁ h₂ j)).elim

/-- Contraction of a shared raw record on two coherent paths keeps
the cross coefficient from the two amplitudes, not a product of
probabilities. The reference indices are arbitrary and independent. -/
theorem retained_cross_entry (check : W →+ S) (c₁ c₂ : ℂ) (raw a b : B → W)
    (χ η : B → W → ℂ)
    (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y)
    (hη : ∀ j x y, η j (x + y) = η j x * η j y)
    (e f : W) (ψ ξ : W × R → ℂ)
    (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (hξ : ∀ u, check u.1 ≠ check f → ξ u = 0) (u v : W × R) :
    ((∏ j, χ j (raw j - u.1) * target check c₁ (raw j - u.1 - a j)) * ψ u) *
      star ((∏ j, η j (raw j - v.1) * target check c₂ (raw j - v.1 - b j)) * ξ v) =
    (((∏ j, χ j (raw j)) * amp check c₁ raw a e) *
      star ((∏ j, η j (raw j)) * amp check c₂ raw b f)) *
    (((∏ j, χ j (-u.1)) * ψ u) * star ((∏ j, η j (-v.1)) * ξ v)) := by
  rcases u with ⟨x, r⟩
  rcases v with ⟨y, s⟩
  rw [factored_on_coset check c₁ raw a χ hχ e ψ hψ x r,
    factored_on_coset check c₂ raw b η hη f ξ hξ y s]
  simp only [star_mul]
  ring

end Algebra

section Native

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
variable {S : Type*} [AddCommGroup S]
variable {R : Type} [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p

omit [DecidableEq I] in
/-- The physical weighted Fourier phase pairing is a character in
the bank word, so the abstract phase factorization applies to a Weyl term. -/
theorem weighted_character_mul (c : I → (ZMod p)ˣ) (z x y : W) :
    QuditPauli.phaseChar p (weightedPair c z (x + y)) =
      QuditPauli.phaseChar p (weightedPair c z x) *
        QuditPauli.phaseChar p (weightedPair c z y) := by
  rw [weightedPair_add_right, AddChar.map_add_eq_mul]

omit [DecidableEq I] in
/-- The data factor is the negative sum of all the bank phase exponents
at each site. A large number of banks does not enlarge its support. -/
theorem aggregate_data_phase (c : I → (ZMod p)ˣ) {B : Type*} [Fintype B]
    (z : B → W) (x : W) :
    (∏ j, QuditPauli.phaseChar p (weightedPair c (z j) (-x))) =
      QuditPauli.phaseChar p (weightedPair c (-∑ j, z j) x) := by
  rw [← AddChar.map_sum_eq_prod]
  congr 1
  simp only [weightedPair, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib,
    Finset.sum_apply, neg_mul, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq I] [Fintype I] in
theorem aggregate_data_phase_support {B : Type*} [Fintype B] (z : B → W)
    (A : Finset I) (h : ∀ j i, i ∉ A → z j i = 0) :
    ∀ i, i ∉ A → (-∑ j, z j) i = 0 := by
  intro i hi
  simp [Finset.sum_apply, fun j => h j i hi]

/-- Pull the native addressed SUM matrix back through the fixed shifted
and phase-twisted bank kets. Nothing measures the data or reference. -/
theorem native_amplitude (check : W →+ S) (c : ℂ)
    (visits : List (I × I)) (hn : visits.Nodup) (hall : ∀ a, a ∈ visits)
    (a : I → W) (χ : I → W → ℂ) (hχ : ∀ j x y, χ j (x + y) = χ j x * χ j y)
    (e : W) (ψ : W × R → ℂ) (hψ : ∀ u, check u.1 ≠ check e → ψ u = 0)
    (r : R) (x : W) (raw : I → W) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (RepeatedExtraction.addressedExtraction visits)).mulVec
      (fun z =>
        let y := RepeatedExtraction.wordBasis z.2
        (∏ j : I, χ j (y.2 j) * target check c (y.2 j - a j)) * ψ (y.1, z.1)))
      (r, RepeatedExtraction.wordBasis.symm (x, raw)) =
      ((∏ j, χ j (raw j)) * amp check c raw a e) *
        ((∏ j, χ j (-x)) * ψ (x, r)) := by
  rw [RepeatedExtraction.extraction_raw_branch (R := R) visits hn hall
    (fun z => (∏ j : I, χ j (z.2.2 j) * target check c (z.2.2 j - a j)) * ψ (z.2.1, z.1))]
  exact factored_on_coset check c raw a χ hχ e ψ hψ x r

omit [DecidableEq I] in
/-- Each private decoder reads its own shifted bank, with a possibly
different leader from the other banks. -/
theorem bank_leader (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {raw a : I → W} {e : W} (hm : amp check c raw a e ≠ 0)
    (j : I) (hw : hammingNorm (e + a j) ≤ q) (hb : hammingNorm (e + a j) + q < D) :
    correctionLeader C (raw j) = e + a j := by
  have hc := (hker _).mp (check_of_amp_ne_zero check c raw a hm j)
  exact accepted_eq_error C hD hc ((leader_weight_le C hc).trans hw) hb

/-- With the actual private report and recovery schedule, each accepted
lane subtracts its own leader and leaves its reserve unchanged. -/
theorem native_lane_accept (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (x b : W) (raw : I → W) (j : I) (h : hammingNorm (correctionLeader C (raw j)) ≤ q) :
    let out := terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)))
    out.1 j = x j - correctionLeader C (raw j) j ∧ out.2 j = b j := by
  let input : RepeatedExtraction.Basis I I p := RepeatedExtraction.wordBasis.symm (x, raw)
  let coord := RepeatedExtraction.coordinateInputs C q input b
  have terminal := PrivateReports.reportAndUse_terminal C q order hn hall input b
  have lane (t : CoordinateRecovery.Port) :
      schedulePerm (PrivateReports.reportAndUse C q order)
          (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, t)) =
        schedulePerm (CoordinateRecovery.laneSchedule j) coord (j, t) := by
    have hh := congrFun terminal (j, t)
    change _ = schedulePerm (CoordinateRecovery.recoverySchedule order) coord (j, t) at hh
    rwa [CoordinateRecovery.recoverySchedule_apply order hn j (hall j)] at hh
  have hw : coord (j, .work) = 0 := rfl
  have hr : coord (j, .reject) = 0 := by
    change (if q < hammingNorm (correctionLeader C (raw j)) then 1 else 0) = 0
    rw [ite_eq_right (not_lt.mpr h)]
  constructor
  · change schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, .data)) = _
    rw [lane, CoordinateRecovery.laneSchedule_accept j coord hr hw, Function.update_self]
    change x j + -correctionLeader C (raw j) j = _
    rw [sub_eq_add_neg]
  · change schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x, b), raw)) (PrivateReports.recoverySites (j, .replacement)) = _
    rw [lane, CoordinateRecovery.laneSchedule_accept j coord hr hw,
      Function.update_of_ne (by simp : ((j, .replacement) : CoordinateRecovery.Site I) ≠
        (j, .data))]
    rfl

omit [DecidableEq I] in
/-- Local faults are charged by the union of affected coordinates,
not by adding the individual weights of two overlapping shifts. -/
theorem shared_radius (A : Finset I) (e a : W)
    (he : ∀ i, i ∉ A → e i = 0) (ha : ∀ i, i ∉ A → a i = 0) :
    hammingNorm (e + a) ≤ A.card := by
  exact hammingNorm_le_card_of_forall_notMem fun i hi => by
    simp [he i hi, ha i hi]

/-- If the data and that bank have no extra shift on coordinate j, the
true terminal circuit restores the original coordinate under the shared
radius budget, without requiring the observed words to be equal. -/
theorem native_clean_coordinate (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    {raw a : I → W} {e d : W} (hm : amp check c raw a e ≠ 0)
    (x b : W) (j : I) (hw : hammingNorm (e + a j) ≤ q)
    (hb : hammingNorm (e + a j) + q < D) (ha : a j j = 0) (hd : d j = 0) :
    let out := terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e + d, b), raw)))
    out.1 j = x j ∧ out.2 j = b j := by
  have hl := bank_leader check C hker c hD hm j hw hb
  have hr : hammingNorm (correctionLeader C (raw j)) ≤ q := hl.symm ▸ hw
  obtain ⟨hlane, hreserve⟩ :=
    native_lane_accept C q order hn hall (x + e + d) b raw j hr
  refine ⟨hlane.trans ?_, hreserve⟩
  rw [hl]
  simp [ha, hd]

omit [DecidableEq I] in
/-- Two fault paths using the same raw report and staying within the
decoding radius have identical total errors at every such bank, even
if their incoming and bank displacements individually differ. -/
theorem shared_report_forces_leader (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c₁ c₂ : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    {raw a b : I → W} {e f : W}
    (h₁ : amp check c₁ raw a e ≠ 0) (h₂ : amp check c₂ raw b f ≠ 0)
    (j : I) (hw₁ : hammingNorm (e + a j) ≤ q) (hw₂ : hammingNorm (f + b j) ≤ q)
    (hbudget : 2 * q < D) :
    e + a j = f + b j := by
  have hl₁ := bank_leader check C hker c₁ hD h₁ j hw₁ (by omega)
  have hl₂ := bank_leader check C hker c₂ hD h₂ j hw₂ (by omega)
  exact hl₁.symm.trans hl₂

/-- Count a shared set of columns once for every extraction bank. The
same support controls the residual of the actual clean private suffix. -/
theorem native_clean_outside (check : W →+ S) (C : LinearCode (ZMod p) I)
    (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (c : ℂ) {q D : ℕ} (hD : (D : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    {raw a : I → W} {e d : W} (hm : amp check c raw a e ≠ 0)
    (x b : W) (A : Finset I) (hA : A.card ≤ q) (hbudget : 2 * q < D)
    (he : ∀ i, i ∉ A → e i = 0) (ha : ∀ j i, i ∉ A → a j i = 0)
    (hd : ∀ i, i ∉ A → d i = 0) :
    let out := terminalWords (schedulePerm (PrivateReports.reportAndUse C q order)
      (PrivateReports.prepared ((x + e + d, b), raw)))
    ∀ j, j ∉ A → out.1 j = x j ∧ out.2 j = b j := by
  intro out j hj
  have hw := (shared_radius A e (a j) he (ha j)).trans hA
  exact native_clean_coordinate check C hker c hD order hn hall hm
    x b j hw (by omega) (ha j j hj) (hd j hj)

end Native

end FTQCLean.AharonovBenOr.ShiftedExtraction
