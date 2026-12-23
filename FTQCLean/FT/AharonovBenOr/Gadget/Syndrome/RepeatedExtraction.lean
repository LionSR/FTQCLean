/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CoordinateRecovery
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.List.Nodup

/-!
# Repeated transverse syndrome extraction

Published §4.10 couples the same data block to separately addressed
report blocks before computing the individual correction dits. Its
physical SUM network is local by data *coordinate*, even when one
input of a report decoder is shared causally with other reports.
-/

open Matrix
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.RepeatedExtraction

open FeedbackGate
open AddressedFaultSupport

variable {I J : Type} [DecidableEq I] [DecidableEq J] {p : ℕ} [Fact p.Prime]

/-- At a coordinate, the data wire has label `none`. Each `some j`
is the resident wire of the jth report block. -/
abbrev Site (I J : Type) := Option J × I
abbrev Word (I : Type) (p : ℕ) := I → ZMod p
abbrev Basis (I J : Type) (p : ℕ) := Site I J → ZMod p

/-- The native physical SUM at one report/coordinate pair. -/
def extractionGate (v : J × I) : FeedbackGate (Site I J) p :=
  .sum (none, v.2) (some v.1, v.2) (by simp)

def extractionSchedule (visits : List (J × I)) : List (FeedbackGate (Site I J) p) :=
  visits.map extractionGate

theorem extraction_data (visits : List (J × I)) (x : Basis I J p) (i : I) :
    schedulePerm (extractionSchedule visits) x (none, i) = x (none, i) := by
  induction visits generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [extractionSchedule, List.map_cons, schedulePerm_cons]
    change schedulePerm (extractionSchedule vs) ((extractionGate v).perm x) (none, i) = _
    rw [ih]
    simp [extractionGate, target]

/-- The number of visits determines the exact sum at every raw site.
This also describes intermediate prefixes and faulty suffixes. -/
theorem extraction_raw (visits : List (J × I)) (x : Basis I J p) (j : J) (i : I) :
    schedulePerm (extractionSchedule visits) x (some j, i) =
      x (some j, i) + (visits.count (j, i) : ZMod p) * x (none, i) := by
  induction visits generalizing x with
  | nil => simp [extractionSchedule]
  | cons v vs ih =>
    rw [extractionSchedule, List.map_cons, schedulePerm_cons]
    change schedulePerm (extractionSchedule vs) ((extractionGate v).perm x) (some j, i) = _
    rw [ih]
    obtain ⟨k, t⟩ := v
    by_cases h : (j, i) = (k, t)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [extractionGate, target, offset, List.count_cons_self, Nat.cast_add, add_mul, add_assoc,
        add_comm, add_left_comm]
    · have hn : (some j, i) ≠ (some k, t) := by simpa using h
      simp [extractionGate, target, Ne.symm h, hn]

/-- Put the data and all retained raw words in product-basis order. -/
def wordBasis : Basis I J p ≃ Word I p × (J → Word I p) where
  toFun x := (fun i => x (none, i), fun j i => x (some j, i))
  invFun z
    | (none, i) => z.1 i
    | (some j, i) => z.2 j i
  left_inv x := funext fun ⟨j, _⟩ => by cases j <;> rfl
  right_inv _ := rfl

/-- Exact permutation of all raw words when each physical pair is
visited once. Each raw register is shifted by the same data word. -/
def repeatedSUM : Equiv.Perm (Word I p × (J → Word I p)) :=
  ReversibleArithmetic.controlledAdd (fun d _ => d)

theorem extraction_complete (visits : List (J × I)) (hn : visits.Nodup)
    (hall : ∀ v, v ∈ visits) (x : Basis I J p) :
    wordBasis (schedulePerm (extractionSchedule visits) x) = repeatedSUM (wordBasis x) := by
  apply Prod.ext
  · funext i
    exact extraction_data visits x i
  · funext j i
    change schedulePerm (extractionSchedule visits) x (some j, i) =
      x (some j, i) + x (none, i)
    rw [extraction_raw, List.count_eq_one_of_mem hn (hall (j, i)), Nat.cast_one, one_mul]

variable [Fintype I] [Fintype J]

/-- The actual chronological matrix schedule, including the gate ports. -/
def addressedExtraction (visits : List (J × I)) :
    List (Gate (fun _ : Site I J => ZMod p)) :=
  (extractionSchedule visits).map addressed

theorem extraction_eval (visits : List (J × I)) (hn : visits.Nodup)
    (hall : ∀ v, v ∈ visits) (x y : Basis I J p) :
    eval (addressedExtraction visits) y x =
      Qudit.permMatrix repeatedSUM (wordBasis y) (wordBasis x) := by
  rw [addressedExtraction, eval_addressed, Qudit.permMatrix_apply, Qudit.permMatrix_apply,
    ← extraction_complete visits hn hall x]
  exact ite_congr (propext wordBasis.apply_eq_iff_eq.symm) (fun _ => rfl) (fun _ => rfl)

private theorem reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (U : Matrix (Basis I J p) (Basis I J p) ℂ)
    (e : Equiv.Perm (Word I p × (J → Word I p)))
    (hU : ∀ y x, U y x = Qudit.permMatrix e (wordBasis y) (wordBasis x))
    (ψ : R × (Word I p × (J → Word I p)) → ℂ) (r : R)
    (y : Word I p × (J → Word I p)) :
    (((1 : Matrix R R ℂ) ⊗ₖ U).mulVec (fun z => ψ (z.1, wordBasis z.2)))
      (r, wordBasis.symm y) = ψ (r, e.symm y) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hU, Equiv.apply_symm_apply]
  rw [← wordBasis.symm.sum_comp (fun z =>
    Qudit.permMatrix e y (wordBasis z) * ψ (r, wordBasis z))]
  simp only [Equiv.apply_symm_apply, Qudit.permMatrix_apply, ← e.symm_apply_eq,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Extend the physical list operator by an arbitrary untouched
reference. The fixed raw branch pulls back every input amplitude,
including zero branches and entanglement with the raw registers. -/
theorem extraction_raw_branch {R : Type} [Fintype R] [DecidableEq R]
    (visits : List (J × I)) (hn : visits.Nodup) (hall : ∀ v, v ∈ visits)
    (ψ : R × (Word I p × (J → Word I p)) → ℂ) (r : R) (d : Word I p)
    (raw : J → Word I p) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (addressedExtraction visits)).mulVec
      (fun z => ψ (z.1, wordBasis z.2))) (r, wordBasis.symm (d, raw)) =
      ψ (r, (d, fun j => raw j - d)) :=
  reference_branch _ repeatedSUM (fun y x => extraction_eval visits hn hall x y) ψ r (d, raw)

/-- The coordinate column containing the data wire and every same-coordinate
report wire. This is different from a report decoder's output lane. -/
def column (i : I) : Finset (Site I J) := Finset.univ.filter (fun s => s.2 = i)

omit [DecidableEq J] in
@[simp] theorem mem_column (i : I) (s : Site I J) : s ∈ column i ↔ s.2 = i := by
  simp [column]

omit [DecidableEq J] in
private theorem disjoint_column {i t : I} (h : i ≠ t) :
    Disjoint (column (J := J) i) (column t) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact h (((mem_column i z).mp hz).symm.trans ((mem_column t z).mp hz'))

private theorem ports_column (v : J × I) :
    (addressed (extractionGate (p := p) v)).ports ⊆ column v.2 := by
  intro z hz
  change z ∈ ({(none, v.2), (some v.1, v.2)} : Finset (Site I J)) at hz
  rcases Finset.mem_insert.mp hz with rfl | h
  · simp
  · rw [Finset.mem_singleton.mp h]
    simp

/-- At an arbitrary physical copy-SUM location, a replacement Kraus
operator on both gate ports has an exact output factor supported in
that coordinate column. In particular the support may reach several
report blocks. -/
theorem extraction_one_fault (before after : List (J × I)) (v : J × I)
    (F : Matrix (Basis I J p) (Basis I J p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p)
      (addressed (extractionGate (p := p) v)).ports) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p) (column v.2),
      eval (addressedExtraction after) * F * eval (addressedExtraction before) =
        E * eval (addressedExtraction (before ++ v :: after)) := by
  let g := addressed (extractionGate (p := p) v)
  obtain ⟨E, hE, h⟩ := replace_one (addressedExtraction before) (addressedExtraction after) g F hF
  have hclosed : ∀ q ∈ addressedExtraction (p := p) after,
      Disjoint (column v.2) q.ports ∨ q.ports ⊆ column v.2 := by
    intro q hq
    have hmap : addressedExtraction (p := p) after =
        after.map (fun t => addressed (extractionGate t)) := by
      simp only [addressedExtraction, extractionSchedule, List.map_map, Function.comp_def]
    rw [hmap] at hq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
    by_cases he : v.2 = u.2
    · exact Or.inr (he ▸ ports_column u)
    · exact Or.inl (Finset.disjoint_of_subset_right (ports_column u) (disjoint_column he))
  have happ : addressedExtraction (p := p) (before ++ v :: after) =
      addressedExtraction before ++ g :: addressedExtraction after := by
    simp only [addressedExtraction, extractionSchedule, List.map_append, List.map_cons, g]
  exact ⟨E, ManyBody.supportedOperators_mono
    (forward_subset_of_closed _ (ports_column v) hclosed) hE,
    h.trans (congrArg (fun gs => E * eval gs) happ.symm)⟩

/-- A joint dit-shift label on the two ports of the copy SUM. Insert it
after the gate, at the cut between the original prefix and suffix. -/
def shiftAtCut (before after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p) :
    List (FeedbackGate (Site I J) p) :=
  extractionSchedule before ++
    [.shift (none, i₀) a, .shift (some j₀, i₀) b] ++ extractionSchedule after

/-- The two dit-shift factors can be a single faulty replacement of
the copy SUM. Both operators fit on that gate's original two ports,
and the remaining physical addresses retain their order. -/
theorem shiftAtCopyLocation (before after : List (J × I)) (j : J) (i : I) (a b : ZMod p) :
    ∃ F ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p)
        (addressed (extractionGate (p := p) (j, i))).ports,
      eval ((shiftAtCut (before ++ [(j, i)]) after j i a b).map addressed) =
        eval (addressedExtraction after) * F * eval (addressedExtraction before) := by
  let g := addressed (extractionGate (p := p) (j, i))
  let Xd := addressed (FeedbackGate.shift (none, i) a : FeedbackGate (Site I J) p)
  let Xt := addressed (FeedbackGate.shift (some j, i) b : FeedbackGate (Site I J) p)
  have hd : Xd.ports ⊆ g.ports := by
    change ({(none, i)} : Finset (Site I J)) ⊆ {(none, i), (some j, i)}
    simp
  have ht : Xt.ports ⊆ g.ports := by
    change ({(some j, i)} : Finset (Site I J)) ⊆ {(none, i), (some j, i)}
    simp
  refine ⟨Xt.op * Xd.op * g.op, mul_mem (mul_mem
    (ManyBody.supportedOperators_mono ht Xt.supported)
    (ManyBody.supportedOperators_mono hd Xd.supported)) g.supported, ?_⟩
  simp [shiftAtCut, addressedExtraction, extractionSchedule, eval_append, eval, g, Xd, Xt,
    Matrix.mul_assoc]

/-- The suffix copies the data shift into reports still to be visited at
that coordinate. Only one report has the extra direct target shift. -/
def reportShift (after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p) (j : J) :
    ZMod p :=
  (if (j, i₀) ∈ after then a else 0) + (if j = j₀ then b else 0)

omit [Fintype I] [Fintype J] in
theorem shiftAtCut_data (before after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p)
    (x : Basis I J p) (i : I) :
    schedulePerm (shiftAtCut before after j₀ i₀ a b) x (none, i) =
      x (none, i) + (Pi.single i₀ a : Word I p) i := by
  unfold shiftAtCut
  rw [schedulePerm_append, extraction_data, schedulePerm_append]
  by_cases hi : i = i₀
  · subst i
    simp [target, offset, extraction_data]
  · simp [target, offset, hi, extraction_data]

omit [Fintype I] [Fintype J] in
private theorem split_count_sum (before after : List (J × I)) (v : J × I)
    (hn : (before ++ after).Nodup) (hv : v ∈ before ++ after) :
    (before.count v : ZMod p) + (after.count v : ZMod p) = 1 := by
  rw [← Nat.cast_add, ← List.count_append, List.count_eq_one_of_mem hn hv, Nat.cast_one]

omit [Fintype I] [Fintype J] in
/-- The actual noisy copy circuit changes each raw word only at the
fault coordinate, with the coefficient determined by the original
chronology. Every report is still retained. -/
theorem shiftAtCut_raw (before after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p)
    (hn : (before ++ after).Nodup) (hall : ∀ v, v ∈ before ++ after)
    (x : Basis I J p) (j : J) (i : I) :
    schedulePerm (shiftAtCut before after j₀ i₀ a b) x (some j, i) =
      x (some j, i) + x (none, i) +
        (Pi.single i₀ (reportShift after j₀ i₀ a b j) : Word I p) i := by
  unfold shiftAtCut
  rw [schedulePerm_append, extraction_raw, schedulePerm_append]
  have hc := split_count_sum (p := p) before after (j, i) hn (hall (j, i))
  by_cases hi : i = i₀
  · subst i
    have hcnt : (after.count (j, i₀) : ZMod p) = if (j, i₀) ∈ after then 1 else 0 := by
      by_cases hm : (j, i₀) ∈ after
      · simp [hm, List.count_eq_one_of_mem (List.nodup_append.mp hn).2.1 hm]
      · simp [hm, List.count_eq_zero_of_not_mem hm]
    by_cases hj : j = j₀
    · subst j
      simp only [schedulePerm_cons, schedulePerm_nil, perm_apply, target, offset,
        Function.update_self, Function.update_of_ne (show (none, i₀) ≠ (some j₀, i₀) by simp),
        Function.update_of_ne (show (some j₀, i₀) ≠ (none, i₀) by simp), extraction_raw,
        extraction_data, Pi.single_eq_same, reportShift, ite_true]
      rw [show (if (j₀, i₀) ∈ after then a else 0) = (after.count (j₀, i₀) : ZMod p) * a by
        by_cases hm : (j₀, i₀) ∈ after <;> simp [hcnt, hm]]
      linear_combination x (none, i₀) * hc
    · have hj' : (some j, i₀) ≠ (some j₀, i₀) := by simpa using hj
      simp only [schedulePerm_cons, schedulePerm_nil, perm_apply, target, offset,
        Function.update_self, Function.update_of_ne hj',
        Function.update_of_ne (show (none, i₀) ≠ (some j₀, i₀) by simp),
        Function.update_of_ne (show (some j, i₀) ≠ (none, i₀) by simp), extraction_raw,
        extraction_data, Pi.single_eq_same, reportShift, ite_eq_right hj, add_zero]
      rw [show (if (j, i₀) ∈ after then a else 0) = (after.count (j, i₀) : ZMod p) * a by
        by_cases hm : (j, i₀) ∈ after <;> simp [hcnt, hm]]
      linear_combination x (none, i₀) * hc
  · have hs : (some j, i) ≠ (some j₀, i₀) := fun he => hi (congrArg Prod.snd he)
    simp [target, offset, hi, hs, extraction_data, extraction_raw]
    linear_combination x (none, i) * hc

private def outputShift (after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p) :
    Word I p × (J → Word I p) :=
  (Pi.single i₀ a, fun j => Pi.single i₀ (reportShift after j₀ i₀ a b j))

private theorem shiftAtCut_eval (before after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p)
    (hn : (before ++ after).Nodup) (hall : ∀ v, v ∈ before ++ after)
    (x y : Basis I J p) :
    eval ((shiftAtCut before after j₀ i₀ a b).map addressed) y x =
      Qudit.permMatrix (repeatedSUM.trans (Equiv.addRight (outputShift after j₀ i₀ a b)))
        (wordBasis y) (wordBasis x) := by
  have h : wordBasis (schedulePerm (shiftAtCut before after j₀ i₀ a b) x) =
      repeatedSUM (wordBasis x) + outputShift after j₀ i₀ a b := by
    apply Prod.ext
    · funext i
      exact shiftAtCut_data before after j₀ i₀ a b x i
    · funext j i
      exact shiftAtCut_raw before after j₀ i₀ a b hn hall x j i
  rw [eval_addressed, Qudit.permMatrix_apply, Qudit.permMatrix_apply]
  change (if y = schedulePerm (shiftAtCut before after j₀ i₀ a b) x then 1 else 0) =
    (if wordBasis y = repeatedSUM (wordBasis x) + outputShift after j₀ i₀ a b then 1 else 0)
  rw [← h]
  exact ite_congr (propext wordBasis.apply_eq_iff_eq.symm) (fun _ => rfl) (fun _ => rfl)

/-- Fixed raw branch for the joint dit-shift fault on an arbitrary
reference-entangled input. This preserves the original amplitudes and
does not infer anything from a normalized or sampled report. -/
theorem shiftAtCut_raw_branch {R : Type} [Fintype R] [DecidableEq R]
    (before after : List (J × I)) (j₀ : J) (i₀ : I) (a b : ZMod p)
    (hn : (before ++ after).Nodup) (hall : ∀ v, v ∈ before ++ after)
    (ψ : R × (Word I p × (J → Word I p)) → ℂ) (r : R)
    (d : Word I p) (raw : J → Word I p) :
    let prior := d - (Pi.single i₀ a : Word I p)
    (((1 : Matrix R R ℂ) ⊗ₖ eval ((shiftAtCut before after j₀ i₀ a b).map addressed)).mulVec
      (fun z => ψ (z.1, wordBasis z.2))) (r, wordBasis.symm (d, raw)) =
      ψ (r, (prior, fun j => raw j - Pi.single i₀ (reportShift after j₀ i₀ a b j) - prior)) := by
  have h := reference_branch _ _ (fun y x =>
    shiftAtCut_eval before after j₀ i₀ a b hn hall x y) ψ r (d, raw)
  simpa only [Equiv.symm_trans_apply, Equiv.addRight_symm_apply, repeatedSUM,
    ReversibleArithmetic.controlledAdd_symm_apply, outputShift, ← sub_eq_add_neg, Prod.fst_sub,
    Prod.snd_sub, Pi.sub_def] using h

private theorem single_hamming_le (i : I) (a : ZMod p) :
    hammingNorm (Pi.single i a : Word I p) ≤ 1 := by
  by_cases h : a = 0
  · simp [h, Pi.single_zero]
  · rw [hammingNorm_single i h]

/-- The separately read correction dits from the actual minimum-weight
table agree with the incoming error on every lane except the fault
coordinate. The promise leaves room for one more bad coordinate, so
every report's computed leader remains inside the same radius. This
is a statement about the dit-shift histories of extraction followed
by ideal per-copy decoding. -/
theorem shiftAtCut_report_leader (before after : List (I × I)) (j₀ i₀ : I)
    (a b : ZMod p) (hn : (before ++ after).Nodup) (hall : ∀ v, v ∈ before ++ after)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (c e : Word I p) (targets : I → Word I p)
    (hc : c ∈ reedSolomon α k) (ht : ∀ j, targets j ∈ reedSolomon α k)
    (he : hammingNorm e + 1 ≤ q) (j : I) :
    let x := wordBasis.symm (c + e, targets)
    let raw : Word I p :=
      fun i => schedulePerm (shiftAtCut before after j₀ i₀ a b) x (some j, i)
    let δ := Pi.single i₀ (reportShift after j₀ i₀ a b j)
    correctionLeader (reedSolomon α k) raw = e + δ ∧
      hammingNorm (correctionLeader (reedSolomon α k) raw) ≤ q ∧
      (j ≠ i₀ → correctionLeader (reedSolomon α k) raw j = e j) := by
  dsimp only
  let δ : Word I p := Pi.single i₀ (reportShift after j₀ i₀ a b j)
  let raw : Word I p := fun i =>
    schedulePerm (shiftAtCut before after j₀ i₀ a b) (wordBasis.symm (c + e, targets)) (some j, i)
  have hraw : raw = (targets j + c) + (e + δ) := by
    funext i
    rw [show raw i = _ from shiftAtCut_raw before after j₀ i₀ a b hn hall _ j i]
    change targets j i + (c i + e i) + δ i = (targets j i + c i) + (e i + δ i)
    ring
  have hw : hammingNorm (e + δ) ≤ q :=
    (hammingNorm_add_le e δ).trans ((Nat.add_le_add_left (single_hamming_le _ _) _).trans he)
  have herr : correctionLeader (reedSolomon α k) raw = e + δ := by
    apply correctionLeader_eq_error
    · rw [hraw, add_sub_cancel_right]
      exact (reedSolomon α k).add_mem (ht j) hc
    · exact reedSolomon_correctable_radius α hα hk hkm (by omega)
  change correctionLeader (reedSolomon α k) raw = e + δ ∧ _ ∧ _
  refine ⟨herr, herr.symm ▸ hw, ?_⟩
  intro hj
  rw [herr]
  exact add_eq_left.mpr (Pi.single_eq_of_ne hj _)


/-- Basis specification of the independently computed reports consumed
by coordinate recovery. Report j reads only the jth raw block. The
reversible computation of these report dits is a separate stage. -/
noncomputable def coordinateInputs (C : LinearCode (ZMod p) I) (q : ℕ)
    (extracted : Basis I I p) (replacement : Word I p) : CoordinateRecovery.Basis I p
  | (j, .data) => extracted (none, j)
  | (j, .replacement) => replacement j
  | (j, .correction) => -correctionLeader C (fun i => extracted (some j, i)) j
  | (j, .reject) => if q < hammingNorm (correctionLeader C
      (fun i => extracted (some j, i))) then 1 else 0
  | (_, .work) => 0

/-- In a complete fixed dit-shift history with ideal independent report
computation, all lanes accept and the actual coordinate recovery restores
every data coordinate except the fault coordinate. No equality of
normalized or independently sampled report distributions is required. -/
theorem shiftAtCut_coordinateRecovery (before after : List (I × I)) (j₀ i₀ : I)
    (a b : ZMod p) (hn : (before ++ after).Nodup) (hall : ∀ v, v ∈ before ++ after)
    (α : Word I p) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hq : 2 * q ≤ Fintype.card I - k)
    (c e replacement : Word I p) (targets : I → Word I p)
    (hc : c ∈ reedSolomon α k) (ht : ∀ j, targets j ∈ reedSolomon α k)
    (he : hammingNorm e + 1 ≤ q) (order : List I) (ho : order.Nodup) (hoa : ∀ j, j ∈ order) :
    let extracted := schedulePerm (shiftAtCut before after j₀ i₀ a b)
      (wordBasis.symm (c + e, targets))
    let inputs := coordinateInputs (reedSolomon α k) q extracted replacement
    (∀ j, inputs (j, .reject) = 0) ∧
      ∀ j ≠ i₀, schedulePerm (CoordinateRecovery.recoverySchedule order) inputs
        (j, .data) = c j := by
    dsimp only
    let extracted := schedulePerm (shiftAtCut before after j₀ i₀ a b)
      (wordBasis.symm (c + e, targets))
    let inputs := coordinateInputs (reedSolomon α k) q extracted replacement
    have hleader j := shiftAtCut_report_leader before after j₀ i₀ a b hn hall α hα
      hk hkm hq c e targets hc ht he j
    have haccept (j : I) : inputs (j, .reject) = 0 := by
      change (if q < hammingNorm (correctionLeader (reedSolomon α k)
        (fun i => extracted (some j, i))) then 1 else 0) = 0
      rw [ite_eq_right (not_lt_of_ge (hleader j).2.1)]
    refine ⟨haccept, fun j hj => ?_⟩
    change schedulePerm (CoordinateRecovery.recoverySchedule order) inputs (j, .data) = _
    rw [CoordinateRecovery.recoverySchedule_apply order ho j (hoa j),
      CoordinateRecovery.laneSchedule_accept j inputs (haccept j) rfl, Function.update_self]
    change extracted (none, j) + -correctionLeader (reedSolomon α k)
      (fun i => extracted (some j, i)) j = _
    rw [(hleader j).2.2 hj]
    rw [show extracted (none, j) = _ from shiftAtCut_data before after j₀ i₀ a b _ j]
    change c j + e j + (Pi.single i₀ a : Word I p) j + -e j = c j
    rw [Pi.single_eq_of_ne hj]
    simp

/-- A physical copy-SUM replacement on the columns with fresh copies zero.
Both the original source and all resident copies remain in the row index. -/
noncomputable def faultColumns (before after : List (J × I))
    (F : Matrix (Basis I J p) (Basis I J p) ℂ) :
    Matrix (Word I p × (J → Word I p)) (Word I p) ℂ :=
  let M : Matrix (Basis I J p) (Basis I J p) ℂ :=
    eval (addressedExtraction after) * F * eval (addressedExtraction before)
  Matrix.of fun y x => M (wordBasis.symm y) (wordBasis.symm (x, 0))

/-- Each nonzero column entry of a located copy fault agrees with the
same original word off the charged source coordinate on every wire. -/
theorem faultColumns_support (before after : List (J × I)) (v : J × I)
    (hn : (before ++ v :: after).Nodup) (hall : ∀ w, w ∈ before ++ v :: after)
    (F : Matrix (Basis I J p) (Basis I J p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p)
      (addressed (extractionGate (p := p) v)).ports)
    (y : Word I p × (J → Word I p)) (x : Word I p)
    (hne : faultColumns before after F y x ≠ 0) (s : Site I J) (hs : s.2 ≠ v.2) :
    wordBasis.symm y s = wordBasis.symm (x, fun _ => x) s := by
  obtain ⟨E, hE, heq⟩ := extraction_one_fault before after v F hF
  have hcopy : schedulePerm (extractionSchedule (before ++ v :: after))
      (wordBasis.symm (x, (0 : J → Word I p))) = wordBasis.symm (x, fun _ => x) := by
    apply wordBasis.injective
    rw [extraction_complete _ hn hall, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [repeatedSUM, ReversibleArithmetic.controlledAdd_apply]
  rw [faultColumns, Matrix.of_apply, heq, addressedExtraction, eval_addressed,
    Qudit.mul_permMatrix_apply, hcopy] at hne
  by_contra hdiff
  exact hne (ManyBody.apply_eq_zero_of_mem_supportedOperators hE (by simpa using hs) hdiff)

end FTQCLean.AharonovBenOr.RepeatedExtraction
