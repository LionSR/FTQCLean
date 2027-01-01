/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.Instrument

/-! # Unconditional distribution of the recorded factory flags

All lower reset paths, raw verifier outcomes and reference coordinates are
summed. A seed fixes the flags on its nonzero branches and may assign all
its mass to rejection. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

abbrev LowerRecords := Words × Words

def select {T : Type*} (x : T × T) (b : Bool) : T := if b then x.2 else x.1

noncomputable def recordEquiv (h : History) : Paths h ≃ (Old × Old) × LowerRecords where
  toFun p := (oldPair h p,(reports _ (p false),reports _ (p true)))
  invFun x b j := (records (axis j) (h.lower b j)).symm (select x.1 b j,select x.2 b j)
  left_inv p := by
    funext b j
    cases b <;>
      simp only [oldPair,old,reports,select,Bool.false_eq_true,ite_true,ite_false,Prod.mk.eta,
        Equiv.symm_apply_apply]
  right_inv x := by
    obtain ⟨⟨u,v⟩,⟨r,s⟩⟩ := x
    apply Prod.ext <;> apply Prod.ext <;> funext j <;>
      simp only [oldPair,old,reports,select,Bool.false_eq_true,ite_true,ite_false,
        Equiv.apply_symm_apply]

private theorem batch_mass (v : Batch) : ∑ r : Words, Complex.normSq (amplitude v r) = 1 := by
  simp only [Nested.amplitude,map_prod]
  rw [← Fintype.prod_sum (fun (j : Wire) (r : Word) => Complex.normSq
    (FactoryHistory.weight (v j).history r))]
  simp [FactoryHistory.weight_mass]

private theorem encoded_mass (z : F2 → ℂ) :
    vecNormSq (BareRead.Nested.encodeTwice *ᵥ z) = vecNormSq z := by
  have eq := Matrix.star_mulVec_dotProduct_mulVec_of_isometry BareRead.Nested.twice_isometry z z
  simpa [vecNormSq,dotProduct,Complex.mul_re,Complex.normSq_apply] using congrArg Complex.re eq

theorem target_mass (a : Axis) : vecNormSq (target a) = 1 := by
  rw [target,encoded_mass]
  cases a
  · simp only [basisKet,BareRead.basis,one_mulVec]
    simp [vecNormSq,Pi.single_apply]
  · change vecNormSq (Qubit.hadamard *ᵥ Pi.single 0 1) = 1
    rw [mulVec_single_one]
    norm_num [vecNormSq,Fin.sum_univ_two,Qubit.hadamard,Complex.normSq_inv,Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem frame_mass (E : Frames) (d : Vector) : vecNormSq (applyFrames E d) = vecNormSq d := by
  let x : Words := fun j => (E j).x
  unfold vecNormSq
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun m => Complex.normSq (applyFrames E d m))]
  simp only [Equiv.coe_addRight,applyFrames,Complex.normSq_mul,map_prod,Extraction.coefficient_mass,
    prod_const_one,one_mul]
  apply sum_congr rfl
  intro m _
  have add : (fun j => (m+x) j - (E j).x) = m := funext fun j => add_sub_cancel_right (m j) (x j)
  rw [add]

theorem terminal_mass (h : History) :
    ∑ m, Complex.normSq (applyFrames (detectorFrame h) zero m) = 1 := by
  have eq : zero = target .bit := by
    change _ = _ *ᵥ ((1 : Matrix F2 F2 ℂ) *ᵥ Pi.single 0 1)
    rw [one_mulVec,mulVec_single_one]
    rfl
  exact (frame_mass _ _).trans (eq ▸ target_mass .bit)

/-- A concrete nonzero verifier record for every signed history. This applies
even if that history deterministically causes rejection. -/
theorem shifted_record (F : Frames) : applyFrames F zero (fun j => (F j).x) ≠ 0 := by
  change (∏ j, Extraction.coefficient (F j) (F j).x) * zero (fun j => (F j).x - (F j).x) ≠ 0
  apply mul_ne_zero
  · apply prod_ne_zero_iff.mpr
    intro j _ hz
    have unit := Extraction.coefficient_mass (F j) (F j).x
    simp [hz] at unit
  · have valid : Valid 0 := ⟨fun _ => Hamming743.code.zero_mem,by
      have eq : parities 0 = 0 := by decide +kernel
      rw [eq]
      exact S.zero_mem⟩
    classical
    simpa only [sub_self,show (fun _ : Wire => (0 : Word)) = 0 from rfl,
      zero_entry,ite_eq_left valid] using pow_ne_zero 8 scale_ne_zero

noncomputable def reportWeight (h : History) (s : LowerRecords) :=
  amplitude (h.lower false) s.1 * amplitude (h.lower true) s.2

private theorem combined_mass (h : History) :
    ∑ s, Complex.normSq (reportWeight h s) = 1 :=
  product_mass _ _ (batch_mass _) (batch_mass _)

theorem flag_payoff (h : History) (f : Flags → ℝ) :
    (∑ s : LowerRecords, ∑ m, Complex.normSq
      (reportWeight h s * applyFrames (detectorFrame h) zero m) * f (flags (select s) m)) =
      f (historyFlags h) := by
  have term (s : LowerRecords) (m : Words) :
      Complex.normSq (reportWeight h s * applyFrames (detectorFrame h) zero m) *
        f (flags (select s) m) =
      Complex.normSq (reportWeight h s) * (Complex.normSq (applyFrames (detectorFrame h) zero m) *
        f (historyFlags h)) := by
    by_cases nz : reportWeight h s * applyFrames (detectorFrame h) zero m = 0
    · rcases mul_eq_zero.mp nz with z | z <;> simp [z]
    · have low := left_ne_zero_of_mul nz
      unfold reportWeight at low
      have same : flags (select s) m = historyFlags h := by
        simp only [flags,select,Bool.false_eq_true,ite_false,ite_true,historyFlags,
          actual_flag (left_ne_zero_of_mul low),actual_flag (right_ne_zero_of_mul low),
          actual_verification (right_ne_zero_of_mul nz)]
      rw [same,Complex.normSq_mul,mul_assoc]
  simp only [term,← mul_sum,← sum_mul,terminal_mass,one_mul,combined_mass]

/-- The unnormalized mass also applies to an old register entangled with a
finite reference, by evaluating each reference slice and summing. -/
theorem distribution (h : History) (a : Axis) (q : Wire → CNOT.Gate.ideal.circuit.Index)
    (r : FinishPath a (h.last false)) (d : Old × Old → ℂ) (f : Flags → ℝ) :
    (∑ x : Old × Old, ∑ s : LowerRecords, ∑ m,
      vecNormSq (branch h ((recordEquiv h).symm (x,s)) a q r m d) * f (flags (select s) m)) =
      vecNormSq d * f (historyFlags h) := by
  have branchMass (x : Old × Old) (s : LowerRecords) (m : Words) :
      vecNormSq (branch h ((recordEquiv h).symm (x,s)) a q r m d) =
        Complex.normSq (d x) *
          Complex.normSq (reportWeight h s * applyFrames (detectorFrame h) zero m) := by
    let p := (recordEquiv h).symm (x,s)
    have key := (recordEquiv h).apply_symm_apply (x,s)
    have hx : oldPair h p = x := congrArg Prod.fst key
    have hs : (reports _ (p false),reports _ (p true)) = s := congrArg Prod.snd key
    have w : lowerWeight h p = reportWeight h s := by rw [← hs]; rfl
    rw [branch_eq]
    change vecNormSq ((_ * lowerWeight h p * _) • _) = _
    have scaleMass (c : ℂ) (v : Vector) : vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
      simp only [vecNormSq,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,mul_sum]
    rw [scaleMass,frame_mass,target_mass,mul_one,w,hx,mul_assoc,Complex.normSq_mul]
  simp only [branchMass,mul_assoc,← mul_sum,flag_payoff,← sum_mul]
  rfl

end Steane713.Ancilla.Preparation.Outer
