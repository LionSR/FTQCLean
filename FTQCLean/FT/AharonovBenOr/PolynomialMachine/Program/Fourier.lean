/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.BlockPrograms

/-!
# The logical Fourier gate and degree transfer

Transfer between complementary degrees, the logical Fourier program, and physical readout at either
degree.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-!
## Exact labels and robust physical readout at either degree

The code-induced label and the noisy decoder agree on the full
classical word space up to the decoding radius.
-/

section

def evalWord (x : Wd) : κ := ∑ i, zeroWeight f.points i * x i

theorem eval_add (x y : Wd) : f.evalWord (x + y) = f.evalWord x + f.evalWord y := by
  simp [evalWord, mul_add, Finset.sum_add_distrib]

theorem eval_sub (x y : Wd) : f.evalWord (x - y) = f.evalWord x - f.evalWord y := by
  simp [evalWord, mul_sub, Finset.sum_sub_distrib]

theorem eval_const (a : κ) : f.evalWord (fun _ => a) = a := by
  have hh : (Polynomial.C a).degree < Fintype.card I :=
    Polynomial.degree_C_le.trans_lt (by exact_mod_cast (show 0 < Fintype.card I by
      rw [f.length]; omega))
  simpa only [evalWord, Polynomial.eval_C] using sum_zeroWeight_eval f.points f.inj _ hh

omit [DecidableEq I] in
theorem const_rs (d : ℕ) (a : κ) : (fun _ => a) ∈ reedSolomon f.points (d + 1) :=
  mem_reedSolomon.mpr ⟨Polynomial.C a, Polynomial.degree_C_le.trans_lt
    (by exact_mod_cast Nat.succ_pos d), fun _ => Polynomial.eval_C⟩

omit [DecidableEq I] in
theorem low_high : Low ≤ High := by
  intro x hx
  obtain ⟨g, h, he⟩ := mem_reedSolomon.mp hx
  exact mem_reedSolomon.mpr ⟨g, h.trans_le (by exact_mod_cast (show
    f.degree + 1 ≤ 2 * f.degree + 1 by omega)), he⟩

variable {d : ℕ}

theorem label_test (hd : d < Fintype.card I) (a : κ) (x : Wd) :
    x - (fun _ => a) ∈ zeroLabelCode f.points f.nz d ↔
      x ∈ reedSolomon f.points (d + 1) ∧ f.evalWord x = a := by
  rw [mem_polynomialLabelFiber_iff]
  constructor
  · rintro ⟨g, hg⟩
    have he := Polynomial.degree_le_of_natDegree_le g.natDegree_le
    refine ⟨mem_reedSolomon.mpr ⟨g.poly,
      he.trans_lt (by exact_mod_cast Nat.lt_succ_self d), hg⟩, ?_⟩
    simpa only [evalWord, hg, PolyFiber.eval_zero] using sum_zeroWeight_eval f.points f.inj _
      (he.trans_lt (by exact_mod_cast hd))
  rintro ⟨hx, rfl⟩
  obtain ⟨g, hg, hx⟩ := mem_reedSolomon.mp hx
  refine ⟨⟨⟨g, Polynomial.mem_degreeLT.mpr hg⟩, ?_⟩, hx⟩
  have he := sum_zeroWeight_eval f.points f.inj g
    (hg.trans_le (by exact_mod_cast Nat.succ_le_of_lt hd))
  simp only [hx] at he
  exact he.symm

open _root_.Classical in
theorem label_entry (hd : d < Fintype.card I) (a : κ) (x : Wd) :
    polynomialLabelKet f.points f.nz d a x =
      if x ∈ reedSolomon f.points (d + 1) ∧ f.evalWord x = a then
        syndromeAmplitude (zeroLabelCode f.points f.nz d).toAddSubgroup else 0 := by
  exact ite_congr (propext (f.label_test hd a x)) (fun _ => rfl) (fun _ => rfl)

theorem read_agrees (hd : d < Fintype.card I) {s : Finset I}
    (hs : 2 * s.card ≤ Fintype.card I - (d + 1)) {x y : Wd}
    (hx : x ∈ reedSolomon f.points (d + 1)) (ha : Agrees s x y) :
    polynomialReadLabel f.points d y = f.evalWord x := by
  have he : wordSupport (y - x) ⊆ s := by
    intro i hi
    by_contra h
    apply (mem_wordSupport _ _).mp hi
    exact sub_eq_zero.mpr (ha i h).symm
  have hd' := readoutDistance_of_support f.points f.inj hd he hs
  have hlead : correctionLeader (reedSolomon f.points (d + 1)) y = y - x :=
    correctionLeader_eq_error _ _ _ (by simpa using hx) hd'
  rw [polynomialReadLabel, hlead, sub_sub_cancel]
  rfl

end

/-!
## Connected transfer from the complementary degree

Use a fresh uniform low-degree word. For high word h and fresh word
x, the physical interaction keeps x and exposes h − x as a raw word.
The latter lives in the high-degree code and can be decoded with
private views. No high-degree diagonal phase is used.
-/

def uniformColumn (C : LinearCode κ I) : Matrix Wd Unit ℂ :=
  Matrix.of fun x _ => syndromeTarget C.toAddSubgroup x

omit [Fintype I] [DecidableEq I] in
theorem amp_nonzero [Finite I] (C : LinearCode κ I) : syndromeAmplitude C.toAddSubgroup ≠ 0 := by
  have hc : 0 < Nat.card C.toAddSubgroup := Nat.card_pos
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hc)))

def highEncoding : Matrix Wd κ ℂ :=
  Matrix.of fun x a => polynomialLabelKet f.points f.nz (2 * f.degree) a x

def subtractIntoRaw (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.2 + z.1, z.1)
  left_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)

def transferDecision : Decision I κ κ :=
  fun _ r => Equiv.addRight (polynomialReadLabel f.points (2 * f.degree) r)

def transferInput : Matrix (I → κ × κ) κ ℂ :=
  couple (subtractIntoRaw p) (besideFresh f.highEncoding (uniformColumn Low))

theorem transfer_apply (r y : Wd) (a : κ) :
    rows f.transferInput r y a =
      polynomialLabelKet f.points f.nz (2 * f.degree) a (r + y) *
        syndromeTarget (Low).toAddSubgroup y := by
  rw [rows, Matrix.submatrix_apply, transferInput, couple, perm_pull]
  rfl

theorem transfer_support (r : Wd) (h : r ∉ High) : rows f.transferInput r = 0 := by
  classical
  have hd : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  ext y a
  rw [transfer_apply]
  by_cases hy : y ∈ Low
  · have he : r + y ∉ High := by
      intro hm
      exact h (by simpa using (High).sub_mem hm (f.low_high hy))
    rw [f.label_entry hd, ite_eq_right (fun he' => he he'.1), zero_mul]
    rfl
  rw [syndromeTarget, ite_eq_right (show y ∉ (Low).toAddSubgroup from hy), mul_zero]
  rfl

omit [DecidableEq I] in
/-- The frames of the library, which tolerate a fault behind one error, have degree at least two. -/
theorem degree_two (hk : 0 < f.budget) : 2 ≤ f.degree := by
  have := f.room
  omega

theorem transfer_agrees {s : Finset I} (hs : 2 * s.card ≤ f.degree) {r : Wd}
    (hr : r ∈ High) {v : Wd} (hv : Agrees s r v) :
    polynomialReadLabel f.points (2 * f.degree) v = f.evalWord r := by
  apply f.read_agrees (by rw [f.length]; omega) _ hr hv
  rw [f.length]
  omega

theorem transfer_reliable {s : Finset I} (hs : 2 * s.card ≤ f.degree)
    {r : Wd} (hr : r ∈ High) : Reliable s f.transferDecision r := by
  intro i _ w hw
  unfold transferDecision
  rw [f.transfer_agrees hs hr hw, f.transfer_agrees hs hr (fun _ _ => rfl)]

omit [DecidableEq I] in
theorem low_shift (y : Wd) (a : κ) :
    y - (fun _ => a) ∈ Low ↔ y ∈ Low := by
  have h := f.const_rs f.degree a
  refine ⟨fun hy => ?_, fun hy => (Low).sub_mem hy h⟩
  simpa using (Low).add_mem hy h

/-!
## Coherent high-to-low identity on every retained record

For every legal raw word the resulting map on logical columns is the
same scalar times the low encoder. The scalar is independent of the
logical input and the record. Illegal clean records give zero.
-/

section

def transferScale : ℂ :=
  syndromeAmplitude (zeroLabelCode f.points f.nz (2 * f.degree)).toAddSubgroup *
    syndromeAmplitude (Low).toAddSubgroup /
      syndromeAmplitude (zeroLabelCode f.points f.nz f.degree).toAddSubgroup

theorem transfer_output {r : Wd} (hr : r ∈ High) (y : Wd) (a : κ) :
    rows f.transferInput r (y - fun _ => f.evalWord r) a =
      f.transferScale * f.encodeWord y a := by
  classical
  let z := y - (fun _ => f.evalWord r)
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have hd' : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have he : f.evalWord (r + z) = f.evalWord y := by
    unfold z
    rw [eval_add, eval_sub, eval_const]
    abel
  rw [transfer_apply]
  change polynomialLabelKet f.points f.nz (2 * f.degree) a (r + z) *
    syndromeTarget (Low).toAddSubgroup z =
      f.transferScale * polynomialLabelKet f.points f.nz f.degree a y
  rw [f.label_entry hd', f.label_entry hd, he]
  by_cases hy : y ∈ Low
  · have hz : z ∈ Low := (f.low_shift _ _).mpr hy
    have hh := (High).add_mem hr (f.low_high hz)
    rw [syndromeTarget, ite_eq_left (show z ∈ (Low).toAddSubgroup from hz)]
    simp only [hh, hy, true_and]
    split
    · exact (div_mul_cancel₀ _ (amp_nonzero _)).symm
    · rw [zero_mul, mul_zero]
  · have hz : z ∉ Low := mt (f.low_shift _ _).mp hy
    rw [syndromeTarget, ite_eq_right (show z ∉ (Low).toAddSubgroup from hz),
      mul_zero, ite_eq_right (fun h => hy h.1), mul_zero]

theorem transfer_record {r : Wd} (hr : r ∈ High) :
    decided f.transferDecision r * rows f.transferInput r =
      f.transferScale • f.encodeWord := by
  have hr' := f.transfer_agrees (s := ∅) (by simp) hr (fun _ _ => rfl)
  ext y a
  rw [decided, perm_pull, Matrix.smul_apply]
  unfold transferDecision
  rw [hr']
  have he : (fun i => (Equiv.addRight (f.evalWord r)).symm (y i)) =
      y - (fun _ => f.evalWord r) := by
    funext i
    exact (Equiv.addRight _).symm_apply_eq.mpr (sub_add_cancel _ _).symm
  rw [he]
  exact f.transfer_output hr y a

theorem transfer_effective {k : ℕ} (hk : 2 * k ≤ f.degree) :
    Effective f.transferDecision k f.transferInput f.encodeWord := by
  intro s hs r
  by_cases hr : r ∈ High
  · refine Or.inr ⟨f.transfer_reliable (by omega) hr, ?_⟩
    rw [f.transfer_record hr]
    exact Submodule.smul_mem _ _ (window_unit _ _)
  exact Or.inl (f.transfer_support r hr)

variable [Nonempty I]

def lower (P : LevelReduction.Program G₁ ∅ₚ Letters) : LevelReduction.Program G₁ Letters Letters :=
  interact (cell p) (cell p) f.transferDecision P (subtractIntoRaw p)

theorem lower_moves {P : LevelReduction.Program G₁ ∅ₚ Letters} {k : ℕ} (hk : 2 * k ≤ f.degree)
    (hp : Source P (uniformColumn Low) k) :
    Moves (f.lower P) k f.highEncoding f.encodeWord :=
  interact_moves _ _ _ hp _ (f.transfer_effective hk)

end

/-!
## A missing feed-forward causes an observable error

For the legal all-ones high-degree record, leaving the auxiliary
unchanged gives a wrong logical label. This is a control for the
connected correction step, even if the residual scalar could vary
with the record.
-/

theorem transfer_needs_shift (z : ℂ) :
    rows f.transferInput (fun _ => 1) ≠ z • f.encodeWord := by
  intro h
  have he := congrArg (fun A : Matrix Wd κ ℂ => A 0 1) h
  have hd : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  have h₀ : f.evalWord 0 = 0 := f.eval_const 0
  rw [f.transfer_apply, add_zero, f.label_entry hd, f.eval_const,
    ite_eq_left ⟨f.const_rs _ _, rfl⟩, syndromeTarget,
    ite_eq_left ((Low).toAddSubgroup.zero_mem), Matrix.smul_apply] at he
  change _ = z • polynomialLabelKet f.points f.nz f.degree 1 0 at he
  rw [f.label_entry (by omega), h₀, ite_eq_right (fun h => zero_ne_one h.2), smul_zero] at he
  exact mul_ne_zero (amp_nonzero _) (amp_nonzero _) he

/-!
## Classical readout margin for the native polynomial code

After one admissible write and one additional displacement, the
word stays strictly inside the Reed–Solomon decoding radius.
This also holds for coherent linear combinations of errors.
-/

section

open RecoveryLaneFault

theorem sector_extra (hk : 0 < f.budget)
    {E : Matrix (I → ZMod p) (ZMod p) ℂ} (h : E ∈ f.sector f.budget)
    (x : Wd) (a : κ) (y : Wd) (ha : Adjacent (B := positionsOf I) (Q := fieldPorts p) x y) :
    E x a ≠ 0 → f.reportWord y = a := by
  change ∃ i : I, ∀ j : I, j ≠ i → x j = y j at ha
  obtain ⟨i, hi⟩ := ha
  refine Submodule.span_induction (p := fun M _ => M x a ≠ 0 → f.reportWord y = a)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨S, e, z, hs, he, _, rfl⟩ hn
    rw [disturbed_apply] at hn
    have hl := f.length
    have hroom := f.room
    have hd : f.degree < Fintype.card I := by omega
    have hh : wordSupport (y - (x - e)) ⊆ insert i S := by
      intro j hj
      rw [mem_insert]
      by_cases hji : j = i
      · exact Or.inl hji
      right
      apply he
      rw [mem_wordSupport] at hj ⊢
      rw [Pi.sub_apply, Pi.sub_apply, hi _ hji, sub_sub_cancel] at hj
      exact hj
    have hw : (insert i S).card ≤ S.card + 1 := card_insert_le _ _
    have hr := readoutDistance_of_support f.points f.inj hd hh (by omega)
    have hread := polynomialReadLabel_of_error f.points f.inj f.nz hd
      (right_ne_zero_of_mul hn) hr
    rwa [add_sub_cancel] at hread
  · simp
  · intro M N _ _ hm hn hmn
    by_cases hm' : M x a = 0
    · apply hn
      simpa only [Matrix.add_apply, hm', zero_add] using hmn
    exact hm hm'
  · intro c M _ hm hcm
    apply hm
    intro hz
    exact hcm (by rw [Matrix.smul_apply, hz, smul_zero])

theorem polynomial_margin [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) :
    (polynomialCoding f hp hk).Margin where
  same _ h x a := f.sector_support h x a
  extra _ h x a he y ha := f.sector_extra hk h x a y ha he

end

/-!
## Terminal decoding from the native polynomial block

Each private lane adds the Reed–Solomon label to its own fresh
target. The charge for a bad copy can affect all private records.
The additional unit of readout distance makes those records safe.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

def readDecision : Decision I κ κ :=
  fun _ v => Equiv.addRight (f.reportWord v)

def physicalDecoder : LevelReduction.Program G₁ (Wₚ I) (Wₚ I) :=
  readProgram f.readDecision

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem adjacent_agrees {x y : I → ZMod p} {s : Finset I}
    (hs : s.card ≤ 1) (h : Agrees s x y) :
    ∃ i : I, ∀ j : I, j ≠ i → x j = y j := by
  rcases s.eq_empty_or_nonempty with h0 | h0
  · exact ⟨Classical.choice ‹Nonempty I›, fun j _ => h j (by simp [h0])⟩
  obtain ⟨i, hi⟩ := h0
  exact ⟨i, fun j hj => h j (fun hj' => hj (card_le_one.mp hs j hj' i hi))⟩

theorem physicalDecoder_restores : LevelReduction.Reader.Restores Pc 1 f.physicalDecoder.net := by
  intro n hn T ht E he x a hx
  have ht' : f.physicalDecoder.act n T := ⟨_, ht, rfl⟩
  rw [Matrix.mul_apply] at hx
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨s, hs, hd⟩ := local_records ht' (left_ne_zero_of_mul hy)
  refine ⟨s, hs, ?_⟩
  intro i hi
  obtain ⟨w, hw, hw'⟩ := hd i hi
  have ha : f.reportWord w = a := f.sector_extra hk he y a w
    (adjacent_agrees (I := I) (hs.trans hn) hw) (right_ne_zero_of_mul hy)
  change x i = 0 + f.reportWord w at hw'
  exact hw'.trans ((zero_add _).trans ha)

def readSlots (m : ℕ) := LevelReduction.Reader.slots f.physicalDecoder.net m

def actualReader (m : ℕ) : LevelReduction.Reader G₁ Γi (f.readSlots m) :=
  LevelReduction.Reader.install f.physicalDecoder.net m f.physicalDecoder.timed (0 : κ)

theorem actualReader_correct (m : ℕ) : (f.actualReader m).Correct Pc 1 := by
  apply LevelReduction.Reader.install_correct _ _ _ _ (f.physicalDecoder_restores hp hk)
  change 2 * 1 < Fintype.card I
  have h := f.length
  omega

end

/-!
## Why taking a vote on the original code block fails

The affine polynomial X plus one has nonzero amplitude at label
one. Its evaluations are all distinct, so a vote with zero fallback
returns zero even on this fault-free record.
-/

theorem no_repetition (x : Wd) (hx : Function.Injective x)
    (hI : 2 ≤ Fintype.card I) :
    LevelReduction.Reader.voteRow (Q := fieldPorts p) (positionsOf I) (0 : κ) x = (0 : κ) := by
  let e := Fintype.equivFin I
  let y := x ∘ e.symm
  have hh (a : κ) : Word.score y a ≤ 1 := by
    rw [Word.score, tally_eq_filter_card, card_le_one]
    intro i hi j hj
    apply e.symm.injective
    apply hx
    exact (of_decide_eq_true (mem_filter.mp hi).2).trans
      (of_decide_eq_true (mem_filter.mp hj).2).symm
  change Word.majorityRow univ.toList (0 : κ) y = 0
  have he : univ.toList.find? (fun a => decide (Fintype.card I < 2 * Word.score y a)) = none := by
    refine List.find?_eq_none.mpr ?_
    intro a _
    exact fun h => (not_lt_of_ge ((Nat.mul_le_mul_left 2 (hh a)).trans hI))
      (of_decide_eq_true h)
  rw [Word.majorityRow, he]
  rfl

theorem raw_vote_fails (hp : 0 < f.degree) :
    ∃ x : Wd, f.encodeWord x 1 ≠ 0 ∧ f.reportWord x = 1 ∧
      LevelReduction.Reader.voteRow (Q := fieldPorts p) (positionsOf I) (0 : κ) x ≠
        f.reportWord x := by
  let x : Wd := fun i => f.points i + 1
  have hx : Function.Injective x := fun _ _ h => f.inj (add_right_cancel h)
  have hh : x - (fun _ => (1 : κ)) ∈ zeroLabelCode f.points f.nz f.degree := by
    refine (mem_zeroLabelCode _ _).mpr ⟨Polynomial.X, ?_, by simp, fun i => ?_⟩
    · rw [Polynomial.natDegree_X]
      exact hp
    simp [x]
  have hn : f.encodeWord x 1 ≠ 0 := by
    have hc : x - (fun _ => (1 : κ)) ∈ (zeroLabelCode f.points f.nz f.degree).toAddSubgroup := hh
    rw [encodeWord, Matrix.of_apply, polynomialLabelKet, syndromeTarget, ite_eq_left hc]
    exact amp_nonzero _
  have he := f.sector_support (f.encoder_mem _) x 1 hn
  refine ⟨x, hn, he, ?_⟩
  rw [he, no_repetition x hx (by have := f.length; omega)]
  exact (zero_ne_one : (0 : κ) ≠ 1)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Precomposition and paid Fourier layers

The perturbation statement is stable under arbitrary coherent
precomposition. Both weighted transforms use the actual one-cell
Fourier symbol at every position.
-/

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] {k : ℕ}

theorem Moves.pre [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]
    {G : Alphabet Σp} {L : Layout Σp X} {M : Layout Σp Y}
    {P : Program G (L.many I) (M.many I)}
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} (hp : Moves P k U V)
    (B : Matrix J Z ℂ) : Moves P k (U * B) (V * B) := by
  intro n A hn ha
  obtain ⟨s, hs, h⟩ := hp hn ha
  refine ⟨s, hs, ?_⟩
  intro t T ht hm
  let W := Window (s ∪ t) (V * B)
  refine Submodule.span_induction (p := fun M _ => A * M ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨E, he, rfl⟩
    rw [← Matrix.mul_assoc (Matrix.piKron E), ← Matrix.mul_assoc]
    exact window_after (h _ ht (Submodule.subset_span ⟨_, he, rfl⟩)) _
  · simp
  · intro C D _ _ hc hd
    rw [Matrix.mul_add]
    exact W.add_mem hc hd
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hm

variable [Nonempty I]

def spin (w : I → κˣ) : Program G₁ ((cell p).many I) ((cell p).many I) :=
  (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl)).program

theorem spin_time (w : I → κˣ) : (spin w).time = 1 :=
  (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl)).time

omit [Nonempty I] in
theorem fourier_tensor (w : I → κˣ) :
    Matrix.piKron (fun i => weightedFourier p (w i)) = (weightedFourierCircuit p w).op := by
  ext x y
  rw [Matrix.piKron_apply, weightedFourierCircuit_op]
  exact prod_congr rfl fun i _ => weightedFourier_apply _ _ _ _

theorem spin_moves (w : I → κˣ) (U : Matrix (I → κ) J ℂ) :
    Moves (spin w) k U ((weightedFourierCircuit p w).op * U) := by
  rw [← fourier_tensor]
  exact batch_moves (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl))
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p (w i)))
    (fun i => (fourier_matrix (w i)).line) _

omit [Nonempty I] in
theorem negative_weight (w : I → κˣ) :
    (weightedFourierCircuit p (fun i => -w i)).op =
      (weightedFourierCircuit p w).opᴴ := by
  ext x y
  rw [weightedFourierCircuit_op, ← QuantumCircuit.UnitaryCircuit.op_adjoint,
    weightedFourierCircuit_adjoint_op]
  simp only [Units.val_neg, neg_mul, mul_neg]

theorem unspin_moves (w : I → κˣ) (U : Matrix (I → κ) J ℂ) :
    Moves (spin fun i => -w i) k U ((weightedFourierCircuit p w).opᴴ * U) := by
  rw [← negative_weight]
  exact spin_moves _ _

end

end FTQCLean.AharonovBenOr.PolynomialMachine

/-!
## A complete intercolumn logical Fourier body given a physical source

First rotate to the complementary polynomial code. Then run the
charged high-to-low mechanism. Arbitrary incoming faults and internal
marks share the same output support budget.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)
local notation "Rot" => weightedFourierCircuit p

theorem spin_high : (Rot f.weights).op * f.encodeWord = f.highEncoding * Qudit.fourier p := by
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have he : Fintype.card I - f.degree - 1 = 2 * f.degree := by rw [f.length]; omega
  ext x a
  have hh := congrFun (polynomialFourier_labelKet_eq_sum f.points f.inj f.nz hd a) x
  rw [he] at hh
  change ((Rot f.weights).op *ᵥ polynomialLabelKet f.points f.nz f.degree a) x = _
  refine hh.trans ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem rescale_encoding (c : κˣ) :
    Matrix.piKron (fun _ : I => forwardMatrix c.mulLeft) * f.encodeWord =
      f.encodeWord * forwardMatrix c.mulLeft := by
  ext x a
  rw [perm_pull, post_perm]
  exact f.scale_fiber a c x

theorem rescale_weight (c w : κˣ) :
    weightedFourier p (w * c) = weightedFourier p w * forwardMatrix c.mulLeft := by
  ext x y
  rw [post_perm, weightedFourier_apply, weightedFourier_apply, Units.val_mul, mul_assoc]
  rfl

theorem spin_weighted_high (c : κˣ) :
    (Rot (fun i => f.weights i * c)).op * f.encodeWord =
      f.highEncoding * weightedFourier p c := by
  have hs : (Rot (fun i => f.weights i * c)).op = (Rot f.weights).op *
      Matrix.piKron (fun _ : I => forwardMatrix c.mulLeft) := by
    rw [← fourier_tensor, ← fourier_tensor, Matrix.piKron_mul]
    exact congrArg Matrix.piKron (funext fun _ => rescale_weight c _)
  have he : Qudit.permMatrix c.mulLeft = forwardMatrix c.mulLeft := by
    ext x y
    rw [Qudit.permMatrix_apply, fwd]
  rw [hs, Matrix.mul_assoc, rescale_encoding, ← Matrix.mul_assoc, spin_high,
    Matrix.mul_assoc, weightedFourier, he]

variable [Nonempty I]

def connectedFourier (P : LevelReduction.Program G₁ ∅ₚ Letters) (c : κˣ) :
    LevelReduction.Program G₁ Letters Letters :=
  (spin fun i => f.weights i * c).seq (f.lower P)

theorem connected_fourier_moves {P : LevelReduction.Program G₁ ∅ₚ Letters}
    {k : ℕ} (hk : 2 * k ≤ f.degree) (hp : Source P (uniformColumn Low) k) (c : κˣ) :
    Moves (f.connectedFourier P c) k f.encodeWord (f.encodeWord * weightedFourier p c) := by
  have h : Moves (spin fun i => f.weights i * c) k f.encodeWord
      (f.highEncoding * weightedFourier p c) := by
    rw [← f.spin_weighted_high c]
    exact spin_moves _ _
  intro n A hn hA
  exact Moves.seq h (Moves.pre (f.lower_moves hk hp) _) hn hA

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
