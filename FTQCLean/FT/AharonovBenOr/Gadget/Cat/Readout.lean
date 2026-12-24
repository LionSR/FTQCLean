/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.DataCoupling
import FTQCLean.Quantum.Channel.Operations

/-!
# Late faults in the cat parity readout

Transcripts of successive parity extractions, one late fault, and the correction of its output
frame.
-/

/-!
## One late fault in the native cat parity instrument

The fresh candidate is Fourier transformed and coupled by the native
data-controlled SUM layer. A fault on the outputs of one SUM may shift
its data and target dits simultaneously. The computational report is
read after this insertion, while the outgoing data enters the next round.
-/

section

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Transcript

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

/-- Two shifts after the SUM layer. A charged location is represented below
by a shift supported at one common coordinate on both output registers. -/
structure Late (I : Type) (p : ℕ) where
  data : Word I p
  target : Word I p

/-- No insertion at any coordinate. -/
def Late.ideal : Late I p := ⟨0, 0⟩

omit [Fintype I] in
/-- One two-output Pauli shift at an actual coordinate SUM. -/
def Late.coordinate (i : Site I) (e b : ZMod p) : Late I p :=
  ⟨Pi.single i e, Pi.single i b⟩

/-- Fixed raw target record, paired with that round's late shift. -/
structure Round (I : Type) (p : ℕ) where
  late : Late I p
  raw : Word I p

def pairShift (d : Word I p) : Equiv.Perm (R × Word I p) :=
  (Equiv.refl R).prodCongr (Equiv.addRight d)

omit [Fintype I] [DecidableEq I] [DecidableEq R] in
@[simp] theorem pairShift_apply (d : Word I p) (a : R × Word I p) :
    pairShift p d a = (a.1, a.2 + d) := rfl

/-- Onsite Pauli dit shifts after the physical SUM layer. Pairwise disjoint
coordinate gates allow the fault just after a specified gate to be delayed
to the end of this layer. -/
noncomputable def shiftLayer (f : Late I p) :
    UnitaryCircuit (syndromeGeometry (Site I)) (fun _ => ZMod p) :=
  UnitaryCircuit.onsite
    (fun s => Qudit.permMatrix (Equiv.addRight (if s.2 then f.target s.1 else f.data s.1)))
    fun _ => Qudit.permMatrix_mem_unitaryGroup _

theorem shiftLayer_op (f : Late I p) (y x : Site I × Bool → ZMod p) :
    (shiftLayer p f).op y x = if ∀ s, y s = x s +
      (if s.2 then f.target s.1 else f.data s.1) then 1 else 0 := by
  rw [shiftLayer, UnitaryCircuit.op_onsite, piKronecker_apply]
  simp only [Qudit.permMatrix_apply, Equiv.coe_addRight]
  exact Fintype.prod_boole

omit [Fintype I] in
/-- Only the two outputs of the selected coordinate can have nonidentity
local actions for a location fault. -/
theorem coordinate_shift_zero_off (i : Site I) (e b : ZMod p) {j : Site I} (h : j ≠ i) :
    (Late.coordinate p i e b).data j = 0 ∧ (Late.coordinate p i e b).target j = 0 := by
  simp [Late.coordinate, Pi.single_eq_of_ne h]

/-- Shift operator of the actual onsite layer regrouped into the
reference, data and target basis used by the native SUM. -/
noncomputable def shiftWithReference (R : Type) [DecidableEq R] (f : Late I p) :
    Matrix ((R × Word I p) × Word I p) ((R × Word I p) × Word I p) ℂ :=
  let reindex (a : (R × Word I p) × Word I p) :=
    (a.1.1, (syndromeWordBasis p).symm (a.1.2, a.2))
  ((1 : Matrix R R ℂ) ⊗ₖ (shiftLayer p f).op).submatrix reindex reindex

theorem shiftWithReference_eq (R : Type) [DecidableEq R] (f : Late I p) :
    shiftWithReference p R f =
      forwardMatrix ((pairShift (R := R) p f.data).prodCongr (Equiv.addRight f.target)) := by
  ext ⟨⟨r, y⟩, v⟩ ⟨⟨s, x⟩, u⟩
  rw [shiftWithReference, Matrix.submatrix_apply, Matrix.kronecker_apply, shiftLayer_op]
  have he : (∀ a : Site I × Bool, ((syndromeWordBasis p).symm (y, v)) a =
      ((syndromeWordBasis p).symm (x, u)) a +
        if a.2 then f.target a.1 else f.data a.1) ↔ y = x + f.data ∧ v = u + f.target := by
    constructor
    · intro h
      exact ⟨funext fun i => h (i, false), funext fun i => h (i, true)⟩
    · rintro ⟨rfl, rfl⟩ ⟨i, d⟩
      cases d <;> rfl
  simp only [he, forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq,
    pairShift, Equiv.prodCongr_apply, Equiv.coe_addRight, Matrix.one_apply]
  by_cases h : r = s <;> simp [h]

section Branch

variable [Fintype R]

/-- One actual unnormalized raw-record branch. The candidate is freshly
prepared in the parity ancilla, before the SUM and output fault. -/
noncomputable def nativeLateBranch (R : Type) [Fintype R] [DecidableEq R] (h : Round I p) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  let V : Matrix ((R × Word I p) × Word I p) (R × Word I p) ℂ :=
    syndromeSumWithReference p R *
      (KrausFamily.attach (R × Word I p)
        (fun _ : Unit => (parityFourier p).op *ᵥ catKet p)).op ()
  (KrausFamily.traceRight (R × Word I p) (Word I p)).op h.raw *
    (shiftWithReference p R h.late * V)

/-- Readout sees the target output shift in this round. The data output
shift occurs after the measurement coupling and changes the input to later
rounds. Both effects are retained in this fixed physical branch. -/
theorem nativeLateBranch_eq (h : Round I p) :
    nativeLateBranch p R h = forwardMatrix (pairShift p h.late.data) *
      syndromeBranch Prod.snd (parityCode p) (h.raw - h.late.target) := by
  unfold nativeLateBranch
  dsimp only
  rw [shiftWithReference_eq, fourier_catKet, ← coherentSyndromeOp_eq_circuit]
  exact syndromeBranch_after_output_shift _ _ _ _ _

theorem forward_entry {A : Type} [DecidableEq A] (E : Equiv.Perm A) (y x : A) :
    forwardMatrix E y x = if y = E x then 1 else 0 := by
  simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

/-- Exact entries of the branch, including the unchanged reference and the
old (pre-fault) syndrome test. -/
theorem nativeLateBranch_apply (h : Round I p) (a b : R × Word I p) :
    nativeLateBranch p R h a b =
      if a = (b.1, b.2 + h.late.data) ∧
          parity p (h.raw - h.late.target) = parity p b.2 then
        syndromeAmplitude (parityCode (I := I) p) else 0 := by
  rw [nativeLateBranch_eq, Matrix.mul_apply]
  simp only [syndromeBranch_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, forward_entry]
  have hp : h.raw - h.late.target - b.2 ∈ parityCode p ↔
      parity p (h.raw - h.late.target) = parity p b.2 := by
    simp only [mem_parityCode, map_sub, sub_eq_zero]
  simp only [pairShift_apply, syndromeTarget, hp]
  split_ifs <;> simp_all

end Branch

end FTQCLean.AharonovBenOr.Cat.Transcript

end

section

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Transcript

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

/-!
## Exact transcripts of successive cat parity extractions

Each round uses a fresh parity ancilla. Classical records are kept in
their physical order. The known late faults specify a translated output
frame and a set of compatible initial syndrome sectors for a raw transcript.
-/

/-- Sum of the data shifts, with chronology retained in the record test. -/
def totalShift : List (Round I p) → Word I p
  | [] => 0
  | h :: hs => h.late.data + totalShift hs

/-- A tested record measures the sector before the current data shift, and
the following round starts in the shifted sector. -/
def compatible : List (Round I p) → ZMod p → Bool
  | [], _ => true
  | h :: hs, t => decide (parity p (h.raw - h.late.target) = t) &&
      compatible hs (t + parity p h.late.data)

/-- Ordered composition of physical fixed-record operators, one for each
pass through a fresh candidate and its native SUM and readout layers. -/
noncomputable def nativeTranscript (R : Type) [Fintype R] [DecidableEq R] :
    List (Round I p) → Matrix (R × Word I p) (R × Word I p) ℂ
  | [] => 1
  | h :: hs => nativeTranscript R hs * nativeLateBranch p R h

theorem nativeTranscript_append (as bs : List (Round I p)) :
    nativeTranscript p R (as ++ bs) = nativeTranscript p R bs * nativeTranscript p R as := by
  induction as with
  | nil => simp [nativeTranscript]
  | cons a as ih => simp [nativeTranscript, ih, Matrix.mul_assoc]

/-- All raw words of one physical round, with the specified late shift
inserted whether or not its observed report is compatible. -/
noncomputable def roundFamily (R : Type) [Fintype R] [DecidableEq R]
    (f : Late I p) : KrausFamily (R × Word I p) (R × Word I p) :=
  ⟨Word I p, fun r => nativeLateBranch p R ⟨f, r⟩⟩

theorem forward_isometry {A : Type} [Fintype A] [DecidableEq A] (E : Equiv.Perm A) :
    (forwardMatrix E)ᴴ * forwardMatrix E = 1 := by
  change (Equiv.Perm.permMatrix ℂ E.symm)ᴴ * Equiv.Perm.permMatrix ℂ E.symm = 1
  simp only [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

theorem roundFamily_isTP (f : Late I p) : (roundFamily p R f).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ r : Word I p, (nativeLateBranch p R ⟨f, r⟩)ᴴ * nativeLateBranch p R ⟨f, r⟩ = 1
  simp only [nativeLateBranch_eq, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (syndromeBranch _ _ _)ᴴ, forward_isometry, Matrix.mul_one]
  let B := syndromeBranch (Prod.snd : R × Word I p → Word I p) (parityCode p)
  change ∑ r : Word I p, (B (r - f.target))ᴴ * B (r - f.target) = 1
  rw [← Equiv.sum_comp (Equiv.addRight f.target)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  exact KrausFamily.isTP_iff_effect_eq_one.mp
    (syndromeReadout_isTP (Prod.snd : R × Word I p → Word I p) (parityCode p))

/-- The complete repeated instrument as a composition of finite physical
instruments, with every raw record retained separately. -/
noncomputable def nativeInstrument (R : Type) [Fintype R] [DecidableEq R] :
    List (Late I p) → KrausFamily (R × Word I p) (R × Word I p)
  | [] => KrausFamily.single 1
  | f :: fs => (nativeInstrument R fs).comp (roundFamily p R f)

theorem nativeInstrument_isTP (fs : List (Late I p)) : (nativeInstrument p R fs).IsTP := by
  induction fs with
  | nil =>
    rw [nativeInstrument, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
    change ∑ _ : Unit, (1 : Matrix (R × Word I p) (R × Word I p) ℂ)ᴴ * 1 = 1
    simp
  | cons f fs ih => exact ih.comp (roundFamily_isTP p f)

/-- Convert the physical product index to its chronological record list. -/
def rawHistory (R : Type) [Fintype R] [DecidableEq R] :
    (fs : List (Late I p)) → (nativeInstrument p R fs).Index → List (Round I p)
  | [], _ => []
  | f :: fs, ⟨i, r⟩ => ⟨f, r⟩ :: rawHistory R fs i

theorem nativeInstrument_op (fs : List (Late I p)) (i : (nativeInstrument p R fs).Index) :
    (nativeInstrument p R fs).op i = nativeTranscript p R (rawHistory p R fs i) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨i, r⟩ := i
    change (nativeInstrument p R fs).op i * nativeLateBranch p R ⟨f, r⟩ =
      nativeTranscript p R (rawHistory p R fs i) * nativeLateBranch p R ⟨f, r⟩
    rw [ih]

/-- Exact branch amplitudes. The record tests run on the evolving sector,
while the shift moves the final word and preserves the reference index. -/
theorem nativeTranscript_apply (hs : List (Round I p)) (a b : R × Word I p) :
    nativeTranscript p R hs a b =
      if a = (b.1, b.2 + totalShift p hs) ∧ compatible p hs (parity p b.2) then
        syndromeAmplitude (parityCode (I := I) p) ^ hs.length else 0 := by
  induction hs generalizing a b with
  | nil =>
    simp [nativeTranscript, totalShift, compatible, Matrix.one_apply]
  | cons h hs ih =>
    rw [nativeTranscript, Matrix.mul_apply]
    by_cases hb : parity p (h.raw - h.late.target) = parity p b.2
    · simp only [nativeLateBranch_apply, hb, and_true, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih, totalShift, compatible,
        decide_true, Bool.true_and, map_add, List.length_cons, pow_succ, add_assoc]
      split_ifs <;> simp
    · simp_all [nativeLateBranch_apply, compatible]

/-- The input mask recognized by the transcript, before moving the data.
It is diagonal on the joint basis, including for entangled inputs. -/
noncomputable def recordProjector (R : Type) [DecidableEq R] (hs : List (Round I p)) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  Matrix.diagonal fun a => if compatible p hs (parity p a.2) then 1 else 0

omit [DecidableEq I] [Fintype R] in
private theorem recordProjector_selfAdjoint (hs : List (Round I p)) :
    (recordProjector p R hs)ᴴ = recordProjector p R hs := by
  rw [recordProjector, Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  by_cases h : compatible p hs (parity p a.2) <;> simp [h]

/-- A compositional physical transcript is a diagonal test on the *initial*
data followed by the specified total data shift. -/
theorem nativeTranscript_eq (hs : List (Round I p)) :
    nativeTranscript p R hs = syndromeAmplitude (parityCode (I := I) p) ^ hs.length •
      (forwardMatrix (pairShift p (totalShift p hs)) * recordProjector p R hs) := by
  ext a b
  rw [nativeTranscript_apply, Matrix.smul_apply, recordProjector, Matrix.mul_diagonal,
    forward_entry, smul_eq_mul]
  simp only [pairShift_apply]
  split_ifs <;> simp_all

/-- Every compatible raw word contributes one inverse code-size factor. -/
noncomputable def weight (hs : List (Round I p)) : ℂ :=
  (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ ^ hs.length

/-- Unnormalized action on any mixed joint input. Coherence within the
compatible initial syndrome sectors is retained. -/
theorem nativeTranscript_map (hs : List (Round I p)) (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) :
    (KrausFamily.single (nativeTranscript p R hs)).map ρ =
      let T : Matrix (R × Word I p) (R × Word I p) ℂ :=
        forwardMatrix (pairShift p (totalShift p hs))
      let P := recordProjector p R hs
      weight p hs • (T * (P * ρ * P) * Tᴴ) := by
  rw [KrausFamily.map_single, nativeTranscript_eq]
  dsimp only
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, star_pow, ← mul_pow, syndromeAmplitude_star_mul, Matrix.conjTranspose_mul,
    recordProjector_selfAdjoint, weight]
  simp only [Matrix.mul_assoc]

/-- A whole joint matrix is supported on a specified true data syndrome
sector. The reference entries are unconstrained. -/
def InSector (t : ZMod p) (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) : Prop :=
  ∀ a b, ρ a b ≠ 0 → parity p a.2 = t ∧ parity p b.2 = t

/-- On a known input syndrome, a compatible record preserves the entire
joint state in the translated frame, with the exact branch weight. -/
theorem nativeTranscript_on_sector (hs : List (Round I p)) (t : ZMod p)
    (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) (hρ : InSector p t ρ) :
    (KrausFamily.single (nativeTranscript p R hs)).map ρ =
      if compatible p hs t then
        let T : Matrix (R × Word I p) (R × Word I p) ℂ :=
          forwardMatrix (pairShift p (totalShift p hs))
        weight p hs • (T * ρ * Tᴴ)
      else 0 := by
  rw [nativeTranscript_map]
  dsimp only
  have hP : recordProjector p R hs * ρ * recordProjector p R hs =
      if compatible p hs t then ρ else 0 := by
    ext a b
    rw [recordProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : ρ a b = 0
    · by_cases ht : compatible p hs t <;> simp [hab, ht]
    · have ha := (hρ a b hab).1
      have hb := (hρ a b hab).2
      by_cases h : compatible p hs t <;> simp [ha, hb, h]
  rw [hP]
  split_ifs <;> simp

omit [DecidableEq I] in
/-- A mathematical syndrome tracker for a supplied history. This is a
record lemma, without any replicated physical controls. -/
theorem compatible_append_ideal (hs : List (Round I p)) (r : Word I p) (t : ZMod p) :
    compatible p (hs ++ [⟨Late.ideal p, r⟩]) t = true ↔
      compatible p hs t = true ∧ parity p r = t + parity p (totalShift p hs) := by
  induction hs generalizing t with
  | nil => simp [compatible, Late.ideal, totalShift]
  | cons h hs ih =>
    simp only [List.cons_append, compatible, Bool.and_eq_true, decide_eq_true_eq, ih,
      totalShift, map_add, add_assoc, and_assoc]

/-!
## The output frame of a late cat-readout fault

A correctly interpreted transcript carries the input sector forward by
the data shift. A single faulty SUM leaves a single-site data translation;
undoing that translation restores the joint logical state with the original
unnormalized record weight. This inverse uses the fault frame, which is
not promised to be identifiable from the raw reports.
-/

theorem forward_conjugation_apply {A : Type} [Fintype A] [DecidableEq A]
    (e : Equiv.Perm A) (ρ : Matrix A A ℂ) (a b : A) :
    (forwardMatrix e * ρ * (forwardMatrix e)ᴴ) a b = ρ (e.symm a) (e.symm b) := by
  have he (x y : A) : forwardMatrix e x y = if y = e.symm x then 1 else 0 := by
    rw [forward_entry]
    exact ite_congr (propext ((e.symm_apply_eq).symm.trans eq_comm)) (fun _ => rfl) (fun _ => rfl)
  have hc (x y : A) : (forwardMatrix e)ᴴ x y = if x = e.symm y then 1 else 0 := by
    rw [Matrix.conjTranspose_apply, he]
    split_ifs <;> simp
  simp only [Matrix.mul_apply, he, hc, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] in
theorem pairShift_symm_apply (d : Word I p) (a : R × Word I p) :
    (pairShift p d).symm a = (a.1, a.2 - d) := by
  change (a.1, (Equiv.addRight d).symm a.2) = _
  rw [Equiv.addRight_symm_apply, sub_eq_add_neg]

/-- Every nonzero output coefficient belongs to the shifted syndrome
sector. Incompatible transcripts have no output coefficients. -/
theorem nativeTranscript_output_sector (hs : List (Round I p)) (t : ZMod p)
    (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) (hρ : InSector p t ρ) :
    InSector p (t + parity p (totalShift p hs))
      ((KrausFamily.single (nativeTranscript p R hs)).map ρ) := by
  intro a b hab
  rw [nativeTranscript_on_sector p hs t ρ hρ] at hab
  let d := totalShift p hs
  by_cases ht : compatible p hs t
  · rw [ite_eq_left ht, Matrix.smul_apply, forward_conjugation_apply] at hab
    have hne : ρ ((pairShift p d).symm a) ((pairShift p d).symm b) ≠ 0 := fun h => by
      apply hab
      simp [h, d]
    obtain ⟨ha, hb⟩ := hρ _ _ hne
    simp only [pairShift_symm_apply, map_sub] at ha hb
    exact ⟨sub_eq_iff_eq_add.mp ha, sub_eq_iff_eq_add.mp hb⟩
  · exact False.elim (hab (by rw [ite_eq_right ht]; rfl))

/-- Lift raw words known to have been recorded with no output fault
into physical rounds. -/
def idealRounds (rs : List (Word I p)) : List (Round I p) :=
  rs.map (fun r => ⟨Late.ideal p, r⟩)

omit [Fintype I] [DecidableEq I] in
theorem totalShift_append (as bs : List (Round I p)) :
    totalShift p (as ++ bs) = totalShift p as + totalShift p bs := by
  induction as with
  | nil => simp [totalShift]
  | cons a as ih => simp [totalShift, ih, add_assoc]

omit [Fintype I] [DecidableEq I] in
theorem totalShift_idealRounds (rs : List (Word I p)) : totalShift p (idealRounds p rs) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp_all [idealRounds, totalShift, Late.ideal]

omit [Fintype I] in
theorem totalShift_one_coordinate (pre post : List (Word I p)) (r : Word I p)
    (i : Site I) (e b : ZMod p) :
    totalShift p (idealRounds p pre ++ ⟨Late.coordinate p i e b, r⟩ :: idealRounds p post) =
      Pi.single i e := by
  simp [totalShift_append, totalShift_idealRounds, totalShift, Late.coordinate]

omit [DecidableEq I] in
/-- A terminal data-only shift leaves the entire raw list and every input
sector test unchanged. Its data contribution is present in the output
frame. This obstruction applies after any finite prefix of rounds. -/
theorem silent_terminal (pre : List (Round I p)) (r d : Word I p) (t : ZMod p) :
    let h := pre ++ [⟨⟨d, 0⟩, r⟩]
    let h' := pre ++ [⟨Late.ideal p, r⟩]
    h.map Round.raw = h'.map Round.raw ∧
      compatible p h t = compatible p h' t ∧
      totalShift p h = totalShift p h' + d := by
  dsimp only
  refine ⟨by simp, ?_, by simp [totalShift_append, totalShift, Late.ideal]⟩
  induction pre generalizing t with
  | nil => simp [compatible, Late.ideal]
  | cons h hs ih => simp [compatible, ih]

/-- Even on a general input the silent fault is an output translation of
the same ideal-record operator. -/
theorem silent_terminal_operator (pre : List (Round I p)) (r d : Word I p) :
    nativeTranscript p R (pre ++ [⟨⟨d, 0⟩, r⟩]) = forwardMatrix (pairShift p d) *
      nativeTranscript p R (pre ++ [⟨Late.ideal p, r⟩]) := by
  have h0 : forwardMatrix (pairShift (I := I) (R := R) p 0) = 1 := by
    ext a b
    rw [forward_entry, pairShift_apply, add_zero, Prod.mk.eta, Matrix.one_apply]
  rw [nativeTranscript_append, nativeTranscript_append]
  simp only [nativeTranscript, Matrix.one_mul, nativeLateBranch_eq, sub_zero, Late.ideal, h0,
    Matrix.mul_assoc]

/-- For every joint input the two histories give exactly the same
unnormalized weight to each raw transcript. -/
theorem silent_terminal_trace (pre : List (Round I p)) (r d : Word I p)
    (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) :
    ((KrausFamily.single (nativeTranscript p R (pre ++ [⟨⟨d, 0⟩, r⟩]))).map ρ).trace =
      ((KrausFamily.single (nativeTranscript p R (pre ++ [⟨Late.ideal p, r⟩]))).map ρ).trace := by
  rw [KrausFamily.map_single, KrausFamily.map_single, silent_terminal_operator]
  let T := forwardMatrix (pairShift (R := R) p d)
  let B := nativeTranscript p R (pre ++ [⟨Late.ideal p, r⟩])
  change ((T * B) * ρ * (T * B)ᴴ).trace = (B * ρ * Bᴴ).trace
  have h : (T * B) * ρ * (T * B)ᴴ = T * (B * ρ * Bᴴ) * Tᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, forward_isometry, Matrix.one_mul]

/-- The known inverse of a one-site data fault is a data-only shift by
the negative exponent, with the reference unchanged. -/
theorem pairShift_neg_mul (d : Word I p) :
    (forwardMatrix (pairShift (R := R) p (-d))) * forwardMatrix (pairShift p d) = 1 := by
  ext a b
  change ((forwardMatrix (pairShift p (-d))) *ᵥ
    (fun x => forwardMatrix (pairShift p d) x b)) a = _
  rw [forwardMatrix_mulVec]
  simp only [forward_entry, pairShift_symm_apply, sub_neg_eq_add, Matrix.one_apply]
  simp only [← pairShift_apply, Equiv.apply_eq_iff_eq]

/-- For one fault on a known coordinate, applying the corresponding
one-site inverse restores the input joint operator on the compatible
branch, with its physical weight. This works on encoded superpositions
and references as well as on definite input words. -/
theorem one_coordinate_restores
    (pre post : List (Word I p)) (r : Word I p) (i : Site I) (e b t : ZMod p)
    (ρ : Matrix (R × Word I p) (R × Word I p) ℂ) (hρ : InSector p t ρ) :
    let hs := idealRounds p pre ++ ⟨Late.coordinate p i e b, r⟩ :: idealRounds p post
    let U : Matrix (R × Word I p) (R × Word I p) ℂ := forwardMatrix (pairShift p (-Pi.single i e))
    let out := (KrausFamily.single (nativeTranscript p R hs)).map ρ
    U * out * Uᴴ = if compatible p hs t then weight p hs • ρ else 0 := by
  dsimp only
  rw [nativeTranscript_on_sector p _ t ρ hρ]
  split_ifs
  · dsimp only
    rw [totalShift_one_coordinate, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    let U : Matrix (R × Word I p) (R × Word I p) ℂ :=
      forwardMatrix (pairShift p (-Pi.single i e))
    let T : Matrix (R × Word I p) (R × Word I p) ℂ :=
      forwardMatrix (pairShift p (Pi.single i e))
    change U * (T * ρ * Tᴴ) * Uᴴ = ρ
    calc
      _ = (U * T) * ρ * (U * T)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [show U * T = 1 from pairShift_neg_mul p _, Matrix.conjTranspose_one,
          Matrix.one_mul, Matrix.mul_one]
  · simp

end FTQCLean.AharonovBenOr.Cat.Transcript

end
