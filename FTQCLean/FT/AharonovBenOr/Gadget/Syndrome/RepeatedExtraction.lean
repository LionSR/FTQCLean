/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CoordinateRecovery
import FTQCLean.Circuit.AddressedFaultHistory
import Mathlib.Data.List.Nodup

/-!
# Repeated extraction and the two-block SUM

Repeated transversal syndrome extraction, and the physical SUM between two corrected blocks.
-/

/-!
## Repeated transverse syndrome extraction

Published §4.10 couples the same data block to separately addressed
report blocks before computing the individual correction dits. Its
physical SUM network is local by data *coordinate*, even when one
input of a report decoder is shared causally with other reports.
-/

section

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

end

/-!
## Physical transversal SUM at a two-block correction boundary

The two data blocks occupy the two wires in each coordinate column.
The retained reference can contain both recovery workspaces. On a
fixed physical history, arbitrary joint replacement Kraus operators
are pulled to the output of the chronological gate list. This adds
only the originally marked columns to the incoming Pauli support.
-/

section

open Matrix Finset
open scoped Matrix BigOperators Kronecker

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport FeedbackGate RepeatedExtraction

variable {I : Type} [DecidableEq I] {p : ℕ} [Fact p.Prime]

abbrev Wire (I : Type) := RepeatedExtraction.Site I Unit

abbrev WordPair (I : Type) (p : ℕ) := RepeatedExtraction.Basis I Unit p

local notation "W" => WordPair I p

/-- Two physical wires per data coordinate. The single target-block
label does not turn it into an ancilla or a discarded register. -/
def visits (order : List I) : List (Unit × I) :=
  order.map fun i => ((), i)

def coordinateGate (i : I) : FeedbackGate (Wire I) p := extractionGate ((), i)

variable [Fintype I]

def addressedSUM (order : List I) : List (Gate (fun _ : Wire I => ZMod p)) :=
  addressedExtraction (visits order)

theorem addressedSUM_cons (i : I) (order : List I) :
    addressedSUM (p := p) (i :: order) = addressed (coordinateGate i) :: addressedSUM order := rfl

/-- The basis inverse uses target minus control; this is the pullback,
not the forward action of the circuit on a ket label. -/
theorem sum_on_reference {R : Type} [Fintype R] [DecidableEq R]
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (ψ : R × (RepeatedExtraction.Word I p × (Unit → RepeatedExtraction.Word I p)) → ℂ)
    (r : R) (u v : RepeatedExtraction.Word I p) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (addressedSUM order)).mulVec
      (fun z => ψ (z.1, wordBasis z.2))) (r, wordBasis.symm (u, fun _ => v)) =
      ψ (r, (u, fun _ => v - u)) := by
  have hvs : (visits order).Nodup := List.Nodup.map
    (fun x y h => congrArg Prod.snd h) hn
  have hv : ∀ v, v ∈ visits order := by
    rintro ⟨⟨⟩, i⟩
    exact List.mem_map.mpr ⟨i, hall i, rfl⟩
  exact extraction_raw_branch (visits order) hvs hv ψ r u (fun _ => v)

section Encoded

omit [DecidableEq I] [Fintype I] in
/-- At every configuration the pair of polynomial fibers transforms
with the same orientation as the qudit SUM. -/
theorem polynomialLabels_sum_pullback (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (a b : ZMod p)
    (u v : RepeatedExtraction.Word I p) :
    polynomialLabelKet α hα₀ d a u * polynomialLabelKet α hα₀ d b (v - u) =
      polynomialLabelKet α hα₀ d a u * polynomialLabelKet α hα₀ d (b + a) v := by
  classical
  let C := (zeroLabelCode α hα₀ d).toAddSubgroup
  by_cases hu : u - (fun _ => a) ∈ C
  · have hwords : (v - u) - (fun _ => b) =
        (v - (fun _ => b + a)) - (u - (fun _ => a)) := by
      funext i
      change v i - u i - b = v i - (b + a) - (u i - a)
      abel
    have hmem : (v - u) - (fun _ => b) ∈ C ↔ v - (fun _ => b + a) ∈ C := by
      rw [hwords]
      constructor
      · intro h
        have h' := C.add_mem h hu
        rwa [sub_add_cancel] at h'
      · exact fun h => C.sub_mem h hu
    simp only [polynomialLabelKet, syndromeTarget]
    change _ * (if (v - u) - (fun _ => b) ∈ C then _ else 0) =
      _ * (if v - (fun _ => b + a) ∈ C then _ else 0)
    rw [propext hmem]
  · have hzero : polynomialLabelKet α hα₀ d a u = 0 := by
      unfold polynomialLabelKet syndromeTarget
      exact ite_eq_right hu
    rw [hzero, zero_mul, zero_mul]

/-- Joint encoding of two logical qudits. The input coefficient
array is arbitrary and can be entangled with the reference. -/
noncomputable def polynomialPairKet {R : Type} (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × (ZMod p × ZMod p) → ℂ) :
    R × (RepeatedExtraction.Word I p × (Unit → RepeatedExtraction.Word I p)) → ℂ :=
  fun y => ∑ ab : ZMod p × ZMod p, ψ (y.1, ab) *
    (polynomialLabelKet α hα₀ d ab.1 y.2.1 *
      polynomialLabelKet α hα₀ d ab.2 (y.2.2 ()))

omit [DecidableEq I] [Fintype I] in
/-- The basis pullback agrees with encoding the logical SUM at once,
not merely testing its action separately on the two logical inputs. -/
theorem polynomialPairKet_sum_pullback {R : Type} (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × (ZMod p × ZMod p) → ℂ)
    (r : R) (u v : RepeatedExtraction.Word I p) :
    polynomialPairKet α hα₀ d ψ (r, (u, fun _ => v - u)) =
      polynomialPairKet α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1)))
        (r, (u, fun _ => v)) := by
  simp only [polynomialPairKet]
  let e : (ZMod p × ZMod p) ≃ ZMod p × ZMod p :=
    ReversibleArithmetic.controlledAdd id
  symm
  calc
    _ = ∑ ab : ZMod p × ZMod p,
      ψ (r, ab) * (polynomialLabelKet α hα₀ d ab.1 u *
        polynomialLabelKet α hα₀ d (ab.2 + ab.1) v) := by
      have h := Equiv.sum_comp e (fun ab : ZMod p × ZMod p =>
        ψ (r, (ab.1, ab.2 - ab.1)) *
          (polynomialLabelKet α hα₀ d ab.1 u * polynomialLabelKet α hα₀ d ab.2 v))
      simpa [e, ReversibleArithmetic.controlledAdd] using h.symm
    _ = _ := sum_congr rfl fun ab _ => by
      rw [polynomialLabels_sum_pullback α hα₀ d ab.1 ab.2 u v]

/-- The complete addressed circuit realizes the logical SUM on the
existing polynomial code, coherently for every reference amplitude. -/
theorem sum_polynomialPairKet {R : Type} [Fintype R] [DecidableEq R]
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : RepeatedExtraction.Word I p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) (r : R) (u v : RepeatedExtraction.Word I p) :
    (((1 : Matrix R R ℂ) ⊗ₖ eval (addressedSUM order)).mulVec
      (fun z => polynomialPairKet α hα₀ d ψ (z.1, wordBasis z.2)))
        (r, wordBasis.symm (u, fun _ => v)) =
      polynomialPairKet α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1)))
        (r, (u, fun _ => v)) :=
  (sum_on_reference order hn hall _ r u v).trans
    (polynomialPairKet_sum_pullback α hα₀ d ψ r u v)

end Encoded

/-- Exact frame transformation after each physical location, in the
same order as the chronological matrix product. -/
def propagate : List I → QuditPauli p (Wire I) → QuditPauli p (Wire I)
  | [], P => P
  | i :: order, P => propagate order (QuditPauli.sumGateFun (none, i) (some (), i) P)

private theorem local_intertwine (i : I) (P : QuditPauli p (Wire I)) :
    (addressed (coordinateGate i)).op * QuditPauli.toMatrix P =
      QuditPauli.toMatrix (QuditPauli.sumGateFun (none, i) (some (), i) P) *
        (addressed (coordinateGate i)).op := by
  have heq : (coordinateGate (p := p) i).perm =
      QuditClifford.sumEquiv (p := p) (none, i) (some (), i) (by simp) :=
    FeedbackGate.sum_perm_eq _ _ _
  change Qudit.permMatrix (coordinateGate i).perm * QuditPauli.toMatrix P = _
  rw [heq]
  change QuditClifford.sumGateMatrix (none, i) (some (), i) (by simp) * QuditPauli.toMatrix P =
    QuditPauli.toMatrix (QuditPauliAut.sumGate (none, i) (some (), i) (by simp) P) *
      QuditClifford.sumGateMatrix (none, i) (some (), i) (by simp)
  exact QuditClifford.sumGateMatrix_mul_toMatrix (none, i) (some (), i) (by simp) P

/-- The propagated frame is an exact intertwiner of the real gate
product, including all relative phases. -/
theorem eval_intertwine (order : List I) (P : QuditPauli p (Wire I)) :
    eval (addressedSUM order) * QuditPauli.toMatrix P =
      QuditPauli.toMatrix (propagate order P) * eval (addressedSUM order) := by
  induction order generalizing P with
  | nil => simp [addressedSUM, visits, addressedExtraction, extractionSchedule, eval, propagate]
  | cons i order ih =>
    rw [addressedSUM_cons]
    change (eval (addressedSUM order) * (addressed (coordinateGate i)).op) *
      QuditPauli.toMatrix P = QuditPauli.toMatrix (propagate (i :: order) P) *
        (eval (addressedSUM order) * (addressed (coordinateGate i)).op)
    rw [Matrix.mul_assoc, local_intertwine, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    rfl

omit [Fintype I] in
/-- The control X and target Z components are invariant, and the
other two components use the exact signed visit counts. -/
theorem propagate_components (order : List I) (P : QuditPauli p (Wire I)) (i : I) :
    (propagate order P).x (none, i) = P.x (none, i) ∧
    (propagate order P).z (some (), i) = P.z (some (), i) ∧
    (propagate order P).x (some (), i) =
      P.x (some (), i) + (order.count i : ZMod p) * P.x (none, i) ∧
    (propagate order P).z (none, i) =
      P.z (none, i) - (order.count i : ZMod p) * P.z (some (), i) := by
  induction order generalizing P with
  | nil => simp [propagate]
  | cons j order ih =>
    rw [propagate]
    obtain ⟨hx, hz, hxt, hzc⟩ := ih (QuditPauli.sumGateFun (none, j) (some (), j) P)
    by_cases h : i = j
    · subst j
      have hct : ((none : Option Unit), i) ≠ (some (), i) := by simp
      simp only [QuditPauli.sumGateFun, Function.update_self, Function.update_of_ne hct,
        Function.update_of_ne hct.symm] at hx hz hxt hzc ⊢
      refine ⟨hx, hz, ?_, ?_⟩
      · rw [hxt, List.count_cons_self, Nat.cast_add, Nat.cast_one]
        ring
      · rw [hzc, List.count_cons_self, Nat.cast_add, Nat.cast_one]
        ring
    · have hctrl : ((none : Option Unit), i) ≠ (none, j) := by simpa using h
      have htgt : (some (), i) ≠ (some (), j) := by simpa using h
      have hAll := And.intro hx (And.intro hz (And.intro hxt hzc))
      simpa [QuditPauli.sumGateFun, h, Ne.symm h, hctrl, htgt] using hAll

omit [Fintype I] in
/-- In a complete transversal layer an input target Z moves to the
control with the negative sign; a control X moves to the target
with a positive sign. -/
theorem complete_components (order : List I) (hn : order.Nodup)
    (hall : ∀ i, i ∈ order) (P : QuditPauli p (Wire I)) (i : I) :
    (propagate order P).x (some (), i) = P.x (some (), i) + P.x (none, i) ∧
    (propagate order P).z (none, i) = P.z (none, i) - P.z (some (), i) := by
  have h := (propagate_components order P i).2.2
  rwa [List.count_eq_one_of_mem hn (hall i), Nat.cast_one, one_mul, one_mul] at h

/-- Column regions charge both wires as one coordinate, without
identifying their Pauli components. -/
def region (D : Finset I) : Finset (Wire I) := univ.filter (fun t => t.2 ∈ D)

@[simp] theorem mem_region (D : Finset I) (t : Wire I) :
    t ∈ region D ↔ t.2 ∈ D := by simp [region]

theorem region_mono {D E : Finset I} (h : D ⊆ E) : region D ⊆ region E :=
  fun _ ht => (mem_region _ _).mpr (h ((mem_region _ _).mp ht))

theorem region_union (D E : Finset I) : region (D ∪ E) = region D ∪ region E := by
  ext t
  simp

private theorem pauli_zero_off {D : Finset I} {P : QuditPauli p (Wire I)}
    (hP : P.support ⊆ region D) {t : Wire I} (ht : t.2 ∉ D) :
    P.x t = 0 ∧ P.z t = 0 := by
  have hn : t ∉ P.support := fun h => ht ((mem_region _ _).mp (hP h))
  simpa only [GenPauli.mem_support, not_or, not_not] using hn

private theorem local_support {D : Finset I} (i : I) (P : QuditPauli p (Wire I))
    (hP : P.support ⊆ region D) :
    (QuditPauli.sumGateFun (none, i) (some (), i) P).support ⊆ region D := by
  intro t ht
  by_contra hn
  have htd : t.2 ∉ D := fun h => hn ((mem_region _ _).mpr h)
  obtain ⟨hx, hz⟩ := pauli_zero_off hP htd
  have x0 : Function.update P.x (some (), i) (P.x (some (), i) + P.x (none, i)) t = 0 := by
    by_cases he : t = (some (), i)
    · subst t
      have hd : P.x (none, i) = 0 := (pauli_zero_off hP (t := (none, i)) htd).1
      simp [hx, hd]
    · simp [he, hx]
  have z0 : Function.update P.z (none, i) (P.z (none, i) - P.z (some (), i)) t = 0 := by
    by_cases he : t = (none, i)
    · subst t
      have hd : P.z (some (), i) = 0 := (pauli_zero_off hP (t := (some (), i)) htd).2
      simp [hz, hd]
    · simp [he, hz]
  rw [GenPauli.mem_support] at ht
  exact ht.elim (fun h => h x0) (fun h => h z0)

/-- Fault-free SUM does not enlarge the union of affected columns
of an arbitrary incoming two-block frame. -/
theorem propagate_support (order : List I) (D : Finset I) (P : QuditPauli p (Wire I))
    (hP : P.support ⊆ region D) : (propagate order P).support ⊆ region D := by
  induction order generalizing P with
  | nil => exact hP
  | cons i order ih => exact ih _ (local_support i P hP)

/-- Apply a physical matrix to one slice at a time, leaving the
reference and both earlier instrument records untouched. -/
def onPair {R : Type} (M : Matrix W W ℂ) : (R × W → ℂ) →ₗ[ℂ] (R × W → ℂ) where
  toFun ψ y := M.mulVec (fun x => ψ (y.1, x)) y.2
  map_add' ψ ξ := by
    funext ⟨r, y⟩
    exact congrFun (mulVec_add M (fun x => ψ (r, x)) (fun x => ξ (r, x))) y
  map_smul' z ψ := by
    funext ⟨r, y⟩
    exact congrFun (mulVec_smul M z (fun x => ψ (r, x))) y

theorem onPair_mul {R : Type} (M N : Matrix W W ℂ) (ψ : R × W → ℂ) :
    onPair (M * N) ψ = onPair M (onPair N ψ) := by
  funext ⟨r, y⟩
  exact congrFun (mulVec_mulVec (fun x => ψ (r, x)) M N).symm y

/-- The slicewise operation is the same matrix action as tensoring
the physical gate with the identity on the reference. -/
theorem onPair_eq_tensor {R : Type} [Fintype R] [DecidableEq R]
    (M : Matrix W W ℂ) (ψ : R × W → ℂ) :
    onPair M ψ = ((1 : Matrix R R ℂ) ⊗ₖ M).mulVec ψ := by
  funext ⟨r, y⟩
  simp only [onPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- View the two polynomial blocks in physical addressed-wire order. -/
noncomputable def encodedPair {R : Type} (α : RepeatedExtraction.Word I p)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × (ZMod p × ZMod p) → ℂ) : R × W → ℂ :=
  fun x => polynomialPairKet α hα₀ d ψ (x.1, wordBasis x.2)

/-- The reference-slice form exposes the ideal output for a subsequent
noisy recovery, without changing its encoding or its amplitudes. -/
theorem sum_encodedPair {R : Type} [Finite R]
    (order : List I) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (α : RepeatedExtraction.Word I p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) :
    onPair (eval (addressedSUM order)) (encodedPair α hα₀ d ψ) =
      encodedPair α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))) := by
  classical
  let _ := Fintype.ofFinite R
  rw [onPair_eq_tensor]
  unfold encodedPair
  funext ⟨r, w⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := (wordBasis (I := I) (J := Unit) (p := p)).symm.surjective w
  have hv : (fun _ : Unit => v ()) = v := funext (fun ⟨⟩ => rfl)
  simpa only [encodedPair, hv, Equiv.apply_symm_apply] using
    sum_polynomialPairKet order hn hall α hα₀ d ψ r u (v ())

/-- Coherent fault paths, not a probability mixture of Pauli errors. -/
noncomputable def pairSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ (R × W → ℂ) :=
  Submodule.span ℂ {u | ∃ P : QuditPauli p (Wire I), P.support ⊆ region D ∧
    onPair (QuditPauli.toMatrix P) ψ = u}

theorem generator_mem {R : Type} {D : Finset I} (ψ : R × W → ℂ)
    (P : QuditPauli p (Wire I)) (hP : P.support ⊆ region D) :
    onPair (QuditPauli.toMatrix P) ψ ∈ pairSpan D ψ :=
  Submodule.subset_span ⟨P, hP, rfl⟩

theorem ideal_mem {R : Type} (D : Finset I) (ψ : R × W → ℂ) : ψ ∈ pairSpan D ψ := by
  have hP : (1 : QuditPauli p (Wire I)).support ⊆ region D := by
    intro t ht
    simp at ht
  have h := generator_mem ψ 1 hP
  rw [map_one] at h
  have hId : onPair (1 : Matrix W W ℂ) ψ = ψ := by
    funext ⟨r, y⟩
    exact congrFun (one_mulVec (fun x => ψ (r, x))) y
  rwa [hId] at h

theorem physical_mul_mem {R : Type} (D E : Finset I) (ψ : R × W → ℂ)
    (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : Wire I => ZMod p) (region E))
    {u : R × W → ℂ} (hu : u ∈ pairSpan D ψ) :
    onPair M u ∈ pairSpan (D ∪ E) ψ := by
  classical
  change u ∈ (pairSpan (D ∪ E) ψ).comap (onPair M)
  refine (Submodule.span_le.mpr ?_) hu
  rintro _ ⟨P, hP, rfl⟩
  let L : Matrix W W ℂ →ₗ[ℂ] (R × W → ℂ) :=
    { toFun := fun A => onPair A (onPair (QuditPauli.toMatrix P) ψ)
      map_add' := by
        intro A B
        funext ⟨r, y⟩
        exact congrFun (add_mulVec _ _ _) y
      map_smul' := by
        intro b A
        funext ⟨r, y⟩
        exact congrFun (smul_mulVec _ _ _) y }
  have hm : M ∈ Submodule.span ℂ ((fun Q : QuditPauli p (Wire I) =>
      QuditPauli.toMatrix Q) '' {Q | Q.support ⊆ region E}) := by
    rw [GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
      (QuditPauli.isPrimitive_phaseChar_id p)]
    exact hM
  change M ∈ (pairSpan (D ∪ E) ψ).comap L
  refine (Submodule.span_le.mpr ?_) hm
  rintro _ ⟨Q, hQ, rfl⟩
  change onPair (QuditPauli.toMatrix Q) (onPair (QuditPauli.toMatrix P) ψ) ∈ pairSpan (D ∪ E) ψ
  rw [← onPair_mul, ← map_mul]
  apply generator_mem
  intro t ht
  by_contra hn
  have htD : t.2 ∉ D := fun h => hn ((mem_region _ _).mpr (mem_union_left _ h))
  have htE : t.2 ∉ E := fun h => hn ((mem_region _ _).mpr (mem_union_right _ h))
  obtain ⟨hx, hz⟩ := pauli_zero_off hP htD
  obtain ⟨hx', hz'⟩ := pauli_zero_off hQ htE
  simp [GenPauli.mem_support, hx, hz, hx', hz'] at ht

theorem sum_mem {R : Type} (order : List I) (D : Finset I)
    (ψ : R × W → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D ψ) :
    onPair (eval (addressedSUM order)) u ∈ pairSpan D (onPair (eval (addressedSUM order)) ψ) := by
  change u ∈ (pairSpan D (onPair (eval (addressedSUM order)) ψ)).comap
    (onPair (eval (addressedSUM order)))
  refine (Submodule.span_le.mpr ?_) hu
  rintro _ ⟨P, hP, rfl⟩
  let U : Matrix W W ℂ := eval (addressedSUM order)
  change onPair U (onPair (QuditPauli.toMatrix P) ψ) ∈ pairSpan D (onPair U ψ)
  have heq : U * QuditPauli.toMatrix P = QuditPauli.toMatrix (propagate order P) * U :=
    eval_intertwine order P
  rw [← onPair_mul, heq, onPair_mul]
  exact generator_mem _ _ (propagate_support order D P hP)

/-- Each addressed location touches precisely the two data wires in
its own column. Thus any union of complete columns is closed. -/
theorem addressedSUM_closed (order : List I) (D : Finset I)
    (g : Gate (fun _ : Wire I => ZMod p)) (hg : g ∈ addressedSUM order) :
    Disjoint (region D) g.ports ∨ g.ports ⊆ region D := by
  have hh : addressedSUM (p := p) order = order.map (fun i => addressed (coordinateGate i)) := by
    simp [addressedSUM, visits, addressedExtraction, extractionSchedule, coordinateGate,
      List.map_map, Function.comp_def]
  rw [hh] at hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  have hport (t : Wire I) (ht : t ∈ (addressed (coordinateGate (p := p) i)).ports) :
      t.2 = i := by
    change t ∈ ({(none, i), (some (), i)} : Finset (Wire I)) at ht
    rcases mem_insert.mp ht with h | h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd (mem_singleton.mp h)
  by_cases hi : i ∈ D
  · exact Or.inr fun t ht => (mem_region _ _).mpr (hport t ht ▸ hi)
  · exact Or.inl (disjoint_left.mpr fun t ht ht' => hi (hport t ht' ▸ (mem_region _ _).mp ht))

/-- The original chronology includes each actual marked replacement.
Faulty Kraus operators need not be tensor products on the two ports. -/
structure History (order : List I) (p : ℕ) [Fact p.Prime] where
  steps : List (Step (fun _ : Wire I => ZMod p))
  schedule_eq : steps.map Step.gate = addressedSUM order

def History.faultColumns {order : List I} (H : History order p) : Finset I :=
  (faultPorts H.steps).image Prod.snd

theorem History.factor {order : List I} (H : History order p) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Wire I => ZMod p) (region H.faultColumns),
      evalHistory H.steps = E * eval (addressedSUM order) := by
  obtain ⟨E, hE, hEq⟩ := evalHistory_factor H.steps
  have hf : faultPorts H.steps ⊆ region H.faultColumns :=
    fun t ht => (mem_region _ _).mpr (mem_image_of_mem _ ht)
  have hc (g : Gate (fun _ : Wire I => ZMod p)) (hg : g ∈ H.steps.map Step.gate) :
      Disjoint (region H.faultColumns) g.ports ∨ g.ports ⊆ region H.faultColumns :=
    addressedSUM_closed order _ g (H.schedule_eq ▸ hg)
  exact ⟨E, ManyBody.supportedOperators_mono (historyForward_subset_of_closed _ hf hc) hE,
    by rwa [H.schedule_eq] at hEq⟩

/-- Compose two-block entangled input errors with the actual noisy gate
list, before any clean terminal correction. The ideal comparison
ket remains coherent across both blocks and the arbitrary reference. -/
theorem History.mem_handoff {R : Type} {order : List I} (H : History order p)
    (D : Finset I) (ψ : R × W → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D ψ) :
    onPair (evalHistory H.steps) u ∈
      pairSpan (D ∪ H.faultColumns) (onPair (eval (addressedSUM order)) ψ) := by
  obtain ⟨E, hE, h⟩ := H.factor
  rw [h, onPair_mul]
  exact physical_mul_mem D H.faultColumns _ E hE (sum_mem order D ψ hu)

/-- An arbitrary coherent incoming error frame on the encoded pair
becomes a supported frame on the ideal logical-SUM output. No extra
correction is inserted between the gate and this boundary. -/
theorem History.encoded_handoff {R : Type} [Finite R]
    {order : List I} (H : History order p) (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (D : Finset I) (α : RepeatedExtraction.Word I p) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) {u : R × W → ℂ}
    (hu : u ∈ pairSpan D (encodedPair α hα₀ d ψ)) :
    onPair (evalHistory H.steps) u ∈ pairSpan (D ∪ H.faultColumns)
      (encodedPair α hα₀ d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1)))) := by
  have h := H.mem_handoff D (encodedPair α hα₀ d ψ) hu
  rwa [sum_encodedPair order hn hall α hα₀ d ψ] at h

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end
