/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CatLateReadout
import FTQCLean.Quantum.Channel.KrausFamily
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture
import QICLean.ManyBody.Sites.Product.ProductFamily

/-!
# Exact transcripts of successive cat parity extractions

Each round uses a fresh parity ancilla. Classical records are kept in
their physical order. The known late faults specify a translated output
frame and a set of compatible initial syndrome sectors for a raw transcript.
-/

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Transcript

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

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

end FTQCLean.AharonovBenOr.Cat.Transcript
