/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ReadoutTranscript

/-!
# The output frame of a late cat-readout fault

A correctly interpreted transcript carries the input sector forward by
the data shift. A single faulty SUM leaves a single-site data translation;
undoing that translation restores the joint logical state with the original
unnormalized record weight. This inverse uses the fault frame, which is
not promised to be identifiable from the raw reports.
-/

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Transcript

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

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
