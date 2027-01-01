/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Knill.ConcatSemantics

/-!
# Concatenated `C4/C6` error-detecting teleportation: from the circuit to the tower

This file ties the hierarchical decoding of `FTQCLean.FT.Knill.ConcatSemantics` to the
error-detecting teleportation of `FTQCLean.FT.Knill.Postselection` (`PauliFrame.edTeleport`,
Knill's teleportation with the Bell record applied as a Pauli frame; Gottesman, Section 16.1,
titled only, and Figure 12.13), run on a block of the concatenated `C4/C6` code of level `n`.

## The circuit

* The data block (with an input error `f` on its qubits) and the first block of an encoded Bell
  pair are measured transversally in the Bell basis (`PauliFrame.BellFaults`: a `CNOT`, an `X` and
  a `Z` measurement per qubit); the Bell record is applied to the second block.
* The encoded Bell pair of the concatenated code is the ideal encoded state followed by arbitrary
  Pauli errors on its qubits (`TwoPrepGadget.idealWithError`).
* The physical locations (`KnillConcat.TPLoc n`, the extended rectangle `PauliFrame.EDLoc`) are,
  for every qubit of the block, its input error, the two Bell-pair qubits, the three locations of
  the Bell measurement and the correction: seven locations per qubit (`KnillConcat.tpPos`).
* The code is the concatenated `C4/C6` code: its stabilizer space `KnillConcat.concatV n` is the
  dual of the hierarchical normalizer `KnillConcat.N n`.

## Main results

* `KnillConcat.edRecord_eq`: the physical Bell record is the ideal record (a normalizer element)
  plus the **record fault** `KnillConcat.recFault b` (input error, error of the first Bell block,
  flips of the Bell measurement), which is supported on the qubits of the faulty locations
  (`KnillConcat.support_recFault`).
* `KnillConcat.edAccepts_iff`, `KnillConcat.outcome_eq_semED` (**the post-selected outcome of the
  physical teleportation is the outcome of the `C4/C6` tower**): the teleportation is accepted
  exactly when the hierarchical error detection accepts the record fault, and its post-selected
  outcome (rejected / accepted with the ideal logical correction / accepted with a wrong one) is
  `KnillConcat.semED n (recFault b)`, which is `KnillHTower.outcome` of the tower of `C4/C6`
  rules (`KnillConcat.semED_eq_outcome`).
* `KnillConcat.tp_prob_wrong_le`, `KnillConcat.tp_isFactory` (**the post-selected `C4/C6`
  tower**): under local stochastic noise of rate `q` per location, the level-`(n + 1)`
  teleportation is accepted with a wrong logical correction with probability at most
  `(882 q ^ 2) ^ (2 ^ n) / 3`, and it is an ancilla factory with acceptance
  `1 - 7 q |Pos (n + 1)|`.
* `KnillConcat.dec_edRecord_eq_ideal_iff`, `KnillConcat.tp_knill_prob_ne_ideal_le`,
  `KnillConcat.tp_knill_prob_ne_ideal_le_odd` (**Knill's decoding without post-selection**): with
  `C4` detection and flagged `C6` correction, the decoded Bell record differs from the ideal one
  (flagged or wrong) with probability at most `(eb (7 q) n).1`, at most
  `(3276 q) ^ (2 ^ k) / 117` at level `2 k + 1` when `q ≤ 1 / 3276`.
* `KnillConcat.tp_knill_instance`: the hypotheses hold for independent noise.

## Restrictions

* The encoded Bell pair is ideal up to Pauli errors on its qubits (one fault location per qubit,
  the convention of the library's other Knill and Steane ancilla theorems). Knill's recursive
  preparation of the level-`n` Bell pair by level-`(n - 1)` gadgets, with its own
  post-selection, is not modelled; neither is the transversal application of logical gates.
* One teleportation step is analyzed. The errors of the output block (second Bell block and
  correction) are the input errors of the next step, where they enter its record fault.
* The post-selected bound `tp_isFactory` keeps Knill's ancilla-factory form: its acceptance
  `1 - 7 q |Pos (n + 1)|` decays with the level. The bound of Knill's flagged decoding
  (`tp_knill_prob_ne_ideal_le`) has no post-selection.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

/-! ### The concatenated code and the teleportation -/

/-- **The stabilizer space of the concatenated `C4/C6` code of level `n`**: the dual of its
hierarchical normalizer. -/
def concatV (n : ℕ) : Submodule F2 (Symp (Pos n) F2) := Symp.dual (N n)

theorem dual_concatV (n : ℕ) : Symp.dual (concatV n) = N n := Symp.dual_dual _

/-- The branches of the Bell pair: the Pauli errors of its two blocks. -/
abbrev BellBr (n : ℕ) : Type := Symp (Pos n) F2 × Symp (Pos n) F2

/-- The ideal encoded Bell pair of level `n` followed by arbitrary Pauli errors. -/
abbrev bellGadget (n : ℕ) : TwoPrepGadget (Pos n) (BellBr n) :=
  TwoPrepGadget.idealWithError (Pos n)

/-- A branch of the teleportation: the input error and the branch of the teleportation gadget. -/
abbrev Branch (n : ℕ) : Type := Symp (Pos n) F2 × KnillECFaults (concatV n) (BellBr n)

/-- **The record fault** of a branch: the input error, the error of the first Bell block and the
flips of the Bell measurement. -/
def recFault {n : ℕ} (b : Branch n) : Symp (Pos n) F2 :=
  b.1 + b.2.bell.1 + bellFlip b.2.meas

/-- **The physical Bell record is the ideal record plus the record fault.** -/
theorem edRecord_eq {n : ℕ} (l : Symp (Pos n) F2) (b : Branch n) :
    edRecord (bellGadget n) (l + b.1) b.2 = ((b.2.ρ₀ : Symp (Pos n) F2) + l) + recFault b := by
  change (b.2.ρ₀ : Symp (Pos n) F2) + (l + b.1 + b.2.bell.1 + bellFlip b.2.meas) = _
  rw [recFault]
  abel

/-- The ideal record of the teleportation of a logical frame is in the normalizer. -/
theorem ideal_mem {n : ℕ} {l : Symp (Pos n) F2} (hl : l ∈ N n) (b : Branch n) :
    (b.2.ρ₀ : Symp (Pos n) F2) + l ∈ N n := by
  have h : ∀ v ∈ Symp.dual (concatV n), v ∈ N n := fun v hv => by rwa [dual_concatV] at hv
  exact (N n).add_mem (h _ b.2.ρ₀.property) hl

/-- **The teleportation is accepted exactly when the record fault is in the normalizer**: the
syndrome check of the concatenated code is the hierarchical error detection of the record
fault. -/
theorem edAccepts_iff {n : ℕ} {l : Symp (Pos n) F2} (hl : l ∈ N n) (b : Branch n) :
    EDAccepts (concatV n) (bellGadget n) (l + b.1) b.2 ↔ semED n (recFault b) ≠ none := by
  rw [Ne, semED_eq_none_iff, not_not]
  change edRecord _ _ _ ∈ Symp.dual (concatV n) ↔ _
  rw [dual_concatV, edRecord_eq]
  exact (N n).add_mem_iff_right (ideal_mem hl b)

/-- The logical value of the physical Bell record is the ideal one plus that of the record
fault. -/
theorem L_edRecord {n : ℕ} (l : Symp (Pos n) F2) (b : Branch n) :
    L n (edRecord (bellGadget n) (l + b.1) b.2) =
      L n ((b.2.ρ₀ : Symp (Pos n) F2) + l) + L n (recFault b) := by
  rw [edRecord_eq, map_add]

/-- **The decoding of the physical Bell record** is the decoding of the record fault shifted by
the ideal logical value, for every decoder of the concatenated code. -/
theorem dec_edRecord (corr : ℕ → Bool) {n : ℕ} {l : Symp (Pos n) F2} (hl : l ∈ N n)
    (b : Branch n) :
    dec corr n (edRecord (bellGadget n) (l + b.1) b.2) =
      (dec corr n (recFault b)).map (L n ((b.2.ρ₀ : Symp (Pos n) F2) + l) + ·) := by
  rw [edRecord_eq]
  exact dec_add corr n (ideal_mem hl b) _

/-- **The decoded Bell record is the ideal one exactly when the record fault decodes to `0`.** -/
theorem dec_edRecord_eq_ideal_iff (corr : ℕ → Bool) {n : ℕ} {l : Symp (Pos n) F2}
    (hl : l ∈ N n) (b : Branch n) :
    dec corr n (edRecord (bellGadget n) (l + b.1) b.2) =
        some (L n ((b.2.ρ₀ : Symp (Pos n) F2) + l)) ↔
      dec corr n (recFault b) = some 0 := by
  rw [dec_edRecord corr hl]
  cases dec corr n (recFault b) <;> simp

/-- The run is rejected: the syndrome of the Bell record is nonzero. -/
def TPRejected {n : ℕ} (l : Symp (Pos n) F2) (b : Branch n) : Prop :=
  ¬ EDAccepts (concatV n) (bellGadget n) (l + b.1) b.2

/-- The logical value of the Bell record is the ideal one, so that the logical Pauli correction
applied to the output block is the right one. -/
def TPCorrect {n : ℕ} (l : Symp (Pos n) F2) (b : Branch n) : Prop :=
  L n (edRecord (bellGadget n) (l + b.1) b.2) = L n ((b.2.ρ₀ : Symp (Pos n) F2) + l)

open scoped Classical in
/-- **The post-selected outcome of the physical teleportation is the outcome of the `C4/C6`
tower** on its record fault (`KnillConcat.semED_eq_outcome`): rejected when the hierarchical
error detection fires, accepted and correct when the record fault has logical value `0`. -/
theorem outcome_eq_semED {n : ℕ} {l : Symp (Pos n) F2} (hl : l ∈ N n) (b : Branch n) :
    PostSelected.outcome (TPRejected l) (TPCorrect l) b = semED n (recFault b) := by
  unfold PostSelected.outcome
  split_ifs with hr
  · exact (not_not.1 (mt (edAccepts_iff hl b).2 hr)).symm
  · have hacc : recFault b ∈ N n := by
      by_contra h
      exact (edAccepts_iff hl b).1 (not_not.1 hr) (semED_eq_none_iff.2 h)
    have hgood : TPCorrect l b ↔ L n (recFault b) = 0 := by
      rw [TPCorrect, L_edRecord, add_eq_left]
    symm
    rw [semED_eq_some_iff]
    exact ⟨hacc, by simp [hgood]⟩

/-! ### Locations -/

/-- The locations of the extended rectangle of the teleportation of a level-`n` block: per qubit,
the input error, the two Bell-pair qubits, the `CNOT`, `X` and `Z` measurement of the Bell
measurement, and the correction. -/
abbrev TPLoc (n : ℕ) : Type := EDLoc (Pos n) (Pos n ⊕ Pos n)

/-- The faulty locations of a Bell-pair branch: the qubits with an error in each block. -/
def bellSupp {n : ℕ} (φ : BellBr n) : Finset (Pos n ⊕ Pos n) :=
  (Symp.support φ.1).disjSum (Symp.support φ.2)

/-- The qubit of a location. -/
def tpPos {n : ℕ} : TPLoc n → Pos n :=
  Sum.elim id (Sum.elim (Sum.elim id id) (Sum.elim (Sum.elim id (Sum.elim id id)) id))

set_option synthInstance.maxSize 1024 in
instance (n : ℕ) : DecidableEq (TPLoc n) :=
  inferInstanceAs (DecidableEq (Pos n ⊕ (Pos n ⊕ Pos n) ⊕ (Pos n ⊕ Pos n ⊕ Pos n) ⊕ Pos n))

/-- Every qubit carries seven locations. -/
theorem card_tpPos_fiber_le {n : ℕ} (x : Pos n) :
    #(univ.filter fun e : TPLoc n => tpPos e = x) ≤ 7 := by
  have hsub : univ.filter (fun e : TPLoc n => tpPos e = x) ⊆
      {Sum.inl x, Sum.inr (Sum.inl (Sum.inl x)), Sum.inr (Sum.inl (Sum.inr x)),
        Sum.inr (Sum.inr (Sum.inl (Sum.inl x))), Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl x)))),
        Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))), Sum.inr (Sum.inr (Sum.inr x))} := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    subst he
    rcases e with y | (y | y) | (y | y | y) | y <;> simp [tpPos]
  refine (card_le_card hsub).trans ?_
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_insert_le _ _).trans (by simp)

theorem mem_support_bellFlip {ι : Type*} [Fintype ι] [DecidableEq ι] {g : BellFaults ι} {x : ι}
    (hx : x ∈ Symp.support (bellFlip g)) :
    x ∈ Symp.support g.gateData ∪ Symp.support g.gateAnc ∨ g.flipX x ≠ 0 ∨ g.flipZ x ≠ 0 := by
  simp only [bellFlip, Symp.mem_support, Symp.mk_inl, Symp.mk_inr, Pi.add_apply,
    Symp.x_apply, Symp.z_apply] at hx
  simp only [mem_union, Symp.mem_support]
  by_contra h
  push Not at h
  obtain ⟨⟨⟨-, hd⟩, ⟨ha, -⟩⟩, hX, hZ⟩ := h
  rw [ha, hX, hd, hZ] at hx
  simp at hx

/-- **The record fault is supported on the qubits of the faulty locations.** -/
theorem support_recFault {n : ℕ} (b : Branch n) :
    Symp.support (recFault b) ⊆ (edSupp bellSupp b).image tpPos := by
  intro x hx
  rw [mem_image]
  have h1 := Symp.support_add_subset _ _ hx
  rw [mem_union] at h1
  rcases h1 with h1 | h1
  · have h2 := Symp.support_add_subset _ _ h1
    rw [mem_union] at h2
    rcases h2 with h2 | h2
    · exact ⟨Sum.inl x, by simp [edSupp, h2], rfl⟩
    · exact ⟨Sum.inr (Sum.inl (Sum.inl x)), by simp [edSupp, bellSupp, h2], rfl⟩
  · rcases mem_support_bellFlip h1 with h2 | h2 | h2
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (Sum.inl x))), by simp [edSupp, BellFaults.supp, h2], rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl x)))),
        by simp [edSupp, BellFaults.supp, h2], rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))),
        by simp [edSupp, BellFaults.supp, h2], rfl⟩

/-! ### Probabilities -/

section Prob

variable {n : ℕ} {w : Finset (TPLoc n) → ℝ} {p : TPLoc n → ℝ} {q : ℝ}

theorem sum_rate_le (hq : ∀ e, p e ≤ q) (hq0 : 0 ≤ q) (x : Pos n) :
    ∑ e with tpPos e = x, p e ≤ 7 * q := by
  refine (sum_le_card_nsmul _ _ q fun e _ => hq e).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_tpPos_fiber_le x) hq0

theorem support_recFault_real {real : Finset (TPLoc n) → Branch n}
    (hreal : PostSelected.IsRealization (edSupp bellSupp) real) (Ψ : Finset (TPLoc n)) :
    Symp.support (recFault (real Ψ)) ⊆ Ψ.image tpPos :=
  (support_recFault _).trans (image_subset_image (hreal Ψ))

open scoped Classical in
/-- The law of the post-selected outcome of the teleportation is the law of the outcome of the
tower on the record fault. -/
theorem outcomeWeight_eq {l : Symp (Pos n) F2} (hl : l ∈ N n)
    (real : Finset (TPLoc n) → Branch n) (o : AncillaFactory.Outcome) :
    PostSelected.outcomeWeight w real (TPRejected l) (TPCorrect l) o =
      ∑ Ψ with semED n (recFault (real Ψ)) = o, w Ψ := by
  unfold PostSelected.outcomeWeight
  exact sum_congr (filter_congr fun Ψ _ => by rw [outcome_eq_semED hl]) fun _ _ => rfl

end Prob

section ProbSucc

variable {n : ℕ} {w : Finset (TPLoc (n + 1)) → ℝ} {p : TPLoc (n + 1) → ℝ} {q : ℝ}

open scoped Classical in
/-- **The post-selected `C4/C6` tower, accepted logical error.** Under local stochastic noise of
rate at most `q` per location, the teleportation of a level-`(n + 1)` block (`C4` at level `1`,
`C6` above) is accepted with a wrong logical correction with probability at most
`(882 q ^ 2) ^ (2 ^ n) / 3`. -/
theorem tp_prob_wrong_le (hw : IsLocalStochastic w p) (hq : ∀ e, p e ≤ q) (hq0 : 0 ≤ q)
    {l : Symp (Pos (n + 1)) F2} (hl : l ∈ N (n + 1))
    {real : Finset (TPLoc (n + 1)) → Branch (n + 1)}
    (hreal : PostSelected.IsRealization (edSupp bellSupp) real) :
    ∑ Ψ with (¬ TPRejected l (real Ψ) ∧ ¬ TPCorrect l (real Ψ)), w Ψ ≤
      (882 * q ^ 2) ^ (2 ^ n) / 3 := by
  have h := prob_semED_bad_le hw n tpPos (by linarith) (sum_rate_le hq hq0)
    (fun Ψ => recFault (real Ψ)) (support_recFault_real hreal)
  rw [show (18 : ℝ) * (7 * q) ^ 2 = 882 * q ^ 2 by ring] at h
  refine le_trans (le_of_eq (sum_congr (filter_congr fun Ψ _ => ?_) fun _ _ => rfl)) h
  have := outcome_eq_semED hl (real Ψ)
  unfold PostSelected.outcome at this
  constructor
  · rintro ⟨hr, hc⟩
    rw [← this]
    split_ifs
    simp [hc]
  · intro hs
    rw [← this] at hs
    split_ifs at hs with hr
    exact ⟨hr, by simpa using hs⟩

open scoped Classical in
/-- **The post-selected `C4/C6` tower is an ancilla factory**: with `R = 7 q |Pos (n + 1)| < 1`
it accepts with probability at least `1 - R`, and an accepted run carries a wrong logical
correction with conditional probability at most `(882 q ^ 2) ^ (2 ^ n) / 3 / (1 - R)`. -/
theorem tp_isFactory (hw : IsLocalStochastic w p) (hq : ∀ e, p e ≤ q) (hq0 : 0 ≤ q)
    {l : Symp (Pos (n + 1)) F2} (hl : l ∈ N (n + 1))
    {real : Finset (TPLoc (n + 1)) → Branch (n + 1)}
    (hreal : PostSelected.IsRealization (edSupp bellSupp) real)
    (hR : Fintype.card (Pos (n + 1)) * (7 * q) < 1) :
    AncillaFactory.IsFactory (PostSelected.outcomeWeight w real (TPRejected l) (TPCorrect l))
      (1 - Fintype.card (Pos (n + 1)) * (7 * q))
      ((882 * q ^ 2) ^ (2 ^ n) / 3 / (1 - Fintype.card (Pos (n + 1)) * (7 * q))) := by
  set R := (Fintype.card (Pos (n + 1)) : ℝ) * (7 * q) with hRdef
  set B := (882 * q ^ 2) ^ (2 ^ n) / 3 with hB
  set P := PostSelected.outcomeWeight w real (TPRejected l) (TPCorrect l)
  have hP : ∀ o, P o = ∑ Ψ with semED (n + 1) (recFault (real Ψ)) = o, w Ψ :=
    outcomeWeight_eq hl real
  have hsum : ∑ o, P o = 1 := by
    simp only [hP]
    rw [sum_fiberwise univ (fun Ψ => semED (n + 1) (recFault (real Ψ))) w, hw.sum_eq_one]
  have hnone : P none ≤ R := by
    rw [hP]
    refine le_trans ?_ (prob_semED_ne_good_le hw (n + 1) tpPos (by linarith) (sum_rate_le hq hq0)
      (fun Ψ => recFault (real Ψ)) (support_recFault_real hreal))
    exact sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => mem_filter.2 ⟨mem_univ _, by
      rw [(mem_filter.1 hΨ).2]; simp⟩) fun Ψ _ _ => hw.nonneg Ψ
  have hbad : P (some false) ≤ B := by
    rw [hP]
    have h := prob_semED_bad_le hw n tpPos (by linarith) (sum_rate_le hq hq0)
      (fun Ψ => recFault (real Ψ)) (support_recFault_real hreal)
    rwa [show (18 : ℝ) * (7 * q) ^ 2 = 882 * q ^ 2 by ring] at h
  have hacc : P (some true) + P (some false) = 1 - P none := by
    rw [← hsum, Fintype.sum_option, Fintype.sum_bool]
    ring
  have ha : 0 < 1 - R := by linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨fun o => by rw [hP]; exact sum_nonneg fun Ψ _ => hw.nonneg Ψ, hsum, by linarith, ?_⟩
  rw [hacc]
  calc P (some false) ≤ B := hbad
    _ = B / (1 - R) * (1 - R) := by field_simp
    _ ≤ B / (1 - R) * (1 - P none) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB0 ha.le)

end ProbSucc

section Knill

variable {n : ℕ} {w : Finset (TPLoc n) → ℝ} {p : TPLoc n → ℝ} {q : ℝ}

/-- **Knill's `C4/C6` teleportation without post-selection.** With `C4` error detection at level
`1` and flagged `C6` correction above, under local stochastic noise of rate at most `q` per
location, the decoded Bell record of the teleportation of a level-`n` block differs from the
ideal one (it is flagged, or the logical correction is wrong) with probability at most
`(eb (7 q) n).1`. -/
theorem tp_knill_prob_ne_ideal_le (hw : IsLocalStochastic w p) (hq : ∀ e, p e ≤ q) (hq0 : 0 ≤ q)
    {l : Symp (Pos n) F2} (hl : l ∈ N n) {real : Finset (TPLoc n) → Branch n}
    (hreal : PostSelected.IsRealization (edSupp bellSupp) real) :
    ∑ Ψ with dec knillCorr n (edRecord (bellGadget n) (l + (real Ψ).1) (real Ψ).2) ≠
        some (L n (((real Ψ).2.ρ₀ : Symp (Pos n) F2) + l)), w Ψ ≤ (eb (7 * q) n).1 := by
  refine le_trans (le_of_eq (sum_congr (filter_congr fun Ψ _ => ?_) fun _ _ => rfl))
    (prob_knill_ne_good_le hw n tpPos (by linarith) (sum_rate_le hq hq0)
      (fun Ψ => recFault (real Ψ)) (support_recFault_real hreal))
  rw [Ne, Ne, dec_edRecord_eq_ideal_iff knillCorr hl]

/-- **The threshold of Knill's `C4/C6` teleportation**: for `q ≤ 1 / 3276` per location, at the
level `2 k + 1` (`k` pairs of `C6` levels above the `C4` level) the decoded Bell record differs
from the ideal one with probability at most `(3276 q) ^ (2 ^ k) / 117`, which tends to `0`
doubly exponentially in `k` for `q < 1 / 3276`. -/
theorem tp_knill_prob_ne_ideal_le_odd (k : ℕ) {w : Finset (TPLoc (2 * k + 1)) → ℝ}
    {p : TPLoc (2 * k + 1) → ℝ} (hw : IsLocalStochastic w p) (hq : ∀ e, p e ≤ q) (hq0 : 0 ≤ q)
    (hq1 : 3276 * q ≤ 1) {l : Symp (Pos (2 * k + 1)) F2} (hl : l ∈ N (2 * k + 1))
    {real : Finset (TPLoc (2 * k + 1)) → Branch (2 * k + 1)}
    (hreal : PostSelected.IsRealization (edSupp bellSupp) real) :
    ∑ Ψ with dec knillCorr (2 * k + 1)
        (edRecord (bellGadget (2 * k + 1)) (l + (real Ψ).1) (real Ψ).2) ≠
        some (L (2 * k + 1) (((real Ψ).2.ρ₀ : Symp (Pos (2 * k + 1)) F2) + l)), w Ψ ≤
      (3276 * q) ^ (2 ^ k) / 117 := by
  have h := (tp_knill_prob_ne_ideal_le hw hq hq0 hl hreal).trans
    (eb_odd_le (r := 7 * q) (by linarith) (by linarith) k).1
  rwa [show (468 : ℝ) * (7 * q) = 3276 * q by ring] at h

end Knill

/-! ### The hypotheses are satisfiable -/

/-- The fault-free branch of the teleportation. -/
def zeroBranch (n : ℕ) : Branch n :=
  (0, ⟨(0, 0), ⟨0, 0, 0, 0⟩, 0, ⟨0, (Symp.dual (concatV n)).zero_mem⟩⟩)

theorem isRealization_zeroBranch (n : ℕ) :
    PostSelected.IsRealization (edSupp bellSupp) fun _ : Finset (TPLoc n) => zeroBranch n := by
  intro Ψ x hx
  simp [edSupp, bellSupp, zeroBranch, BellFaults.supp] at hx

/-- **The hypotheses of `tp_knill_prob_ne_ideal_le_odd` are satisfiable**: independent noise of
rate `q ≤ 1 / 3276` on the locations, the logical frame `0`, and the fault-free realization. -/
theorem tp_knill_instance (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : 3276 * q ≤ 1) :
    ∑ Ψ with dec knillCorr (2 * k + 1)
        (edRecord (bellGadget (2 * k + 1)) (0 + (zeroBranch (2 * k + 1)).1)
          (zeroBranch (2 * k + 1)).2) ≠
        some (L (2 * k + 1) (((zeroBranch (2 * k + 1)).2.ρ₀ : Symp (Pos (2 * k + 1)) F2) + 0)),
      faultWeight (fun _ : TPLoc (2 * k + 1) => q) Ψ ≤ (3276 * q) ^ (2 ^ k) / 117 :=
  tp_knill_prob_ne_ideal_le_odd k (real := fun _ => zeroBranch (2 * k + 1))
    (isLocalStochastic_faultWeight (fun _ => hq0) fun _ => by linarith) (fun _ => le_rfl) hq0 hq1
    (N (2 * k + 1)).zero_mem (isRealization_zeroBranch _)

end KnillConcat
