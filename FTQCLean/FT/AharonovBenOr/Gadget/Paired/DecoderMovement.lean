/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.SharedHandoff
import FTQCLean.FT.Threshold.LogicalChoiCertificate

/-!
# Moving a decoder past a noisy SUM

The clean decoder commutes with a noisy SUM up to the logical gate; a Choi test for this statement.
-/

/-!
## Moving a clean decoder past a native noisy SUM

The incoming record can contain a bad prefix, but only its certified
correctable boundary sector is covered. The outgoing SUM's new outcome
must be summed, not identified with an outcome of the early decoder.
Every earlier classical record can be tested separately, at its original
weight. Unmeasured registers in one outcome remain coherent.
-/

section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open Matrix Finset RepeatedExtraction RecoveryFaultSets JointExtractionFault
open JointPhaseExtractionFault AddressedFaultSupport

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p
local notation "Cket" => polynomialLabelKet

noncomputable local instance movementEnv : Fintype Env := inferInstance

noncomputable local instance movementEnvPair : Fintype (Env × Env) := inferInstance

noncomputable section

/-- Bring a proportional decomposition to an exact statement at the
original trace. No division by the input branch weight is used. -/
theorem eq_trace_smul_of_factor {X : Type} [Fintype X]
    {M ρ : Matrix X X ℂ} (hρ : ρ.trace = 1)
    (h : ∃ z : ℂ, M = z • ρ) :
    M = M.trace • ρ := by
  obtain ⟨z, rfl⟩ := h
  rw [trace_smul, hρ, smul_eq_mul, mul_one]

section Forward

variable {R X F : Type} [Fintype F]

local notation "E₄" => ((Env × Env) × (Env × Env))

end Forward

section Native

variable {R X F : Type} [Fintype R] [Fintype F]
  {order : List I} {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]

section SharedClock

variable {a b c : Bool → OwnedRecovery.NativeSchedule I p} {l n : List I}
  {A : Type} [DecidableEq A]

local notation "Clock" => PairedClock a l ⊕ (PairedClock b order ⊕ PairedClock c n)

end SharedClock

end Native

section Guard

/-- An unaccounted control shift changes the target; a decoder replacement
that silently discards that late residual cannot use a footprint excluding
its column. Here the source-level word has no target shift at that column. -/
theorem controlShift_forces_target_column (order : List I) (hn : order.Nodup)
    (ha : ∀ j, j ∈ order) (P : QuditPauli p (Wire I)) (i : I)
    (ht : P.x (some (), i) = 0) (hc : P.x (none, i) ≠ 0)
    (D : Finset I) (hs : (propagate order P).support ⊆ region D) : i ∈ D := by
  have hx := (complete_components order hn ha P i).1
  rw [ht, zero_add] at hx
  apply (mem_region D (some (), i)).mp
  apply hs
  exact GenPauli.mem_support.mpr (Or.inl (by rwa [hx]))

end Guard

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## The coherent Choi test for a native SUM with terminal recoveries

Sampling one constant word of each polynomial-code fibre recovers
its logical coordinate on encoded data. This sampling is a proof
device, not a physical decoder on arbitrary data. The operation under
test is a marked native SUM followed by both actual clean terminal
recoveries. Each tested outcome retains the two workspaces.
-/

section

open Finset Matrix
open scoped BigOperators Matrix Polynomial

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport JointPhaseExtractionFault
open FTQCLean.LogicalChoiCertificate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "A" => (ZMod p × ZMod p)
local notation "Env" => OtherPorts I p
local notation "E₄" => ((Env × Env) × (Env × Env))

noncomputable local instance physicalChoiEnv : Fintype Env := inferInstance

noncomputable local instance physicalChoiEnvPair : Fintype (Env × Env) := inferInstance

noncomputable section

/-- The sampling amplitude of a polynomial logical basis ket. -/
def polynomialSampleScale (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) : ℂ :=
  syndromeAmplitude (zeroLabelCode α hα d).toAddSubgroup

omit [Fintype I] [DecidableEq I] in
theorem polynomialSampleScale_ne_zero [Finite I] (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) :
    polynomialSampleScale α hα d ≠ 0 := by
  classical
  have hcard : 0 < Nat.card (zeroLabelCode α hα d).toAddSubgroup := Nat.card_pos
  have hs : 0 < Real.sqrt (Nat.card (zeroLabelCode α hα d).toAddSubgroup : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hcard)
  simp only [polynomialSampleScale, syndromeAmplitude, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact hs.ne'

omit [DecidableEq I] in
/-- Interpolation shows that the constant word at label b is in an
encoded basis fibre precisely when that fibre has label b. -/
theorem polynomialLabelKet_constant (α : U) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (a b : ZMod p) :
    polynomialLabelKet α hα d a (fun _ => b) =
      if b = a then polynomialSampleScale α hα d else 0 := by
  classical
  have hm : (fun _ : I => b - a) ∈ zeroLabelCode α hα d ↔ b = a := by
    constructor
    · intro h
      obtain ⟨g, hg, hzero, he⟩ := (mem_zeroLabelCode α hα).mp h
      have hdg := (Polynomial.degree_le_of_natDegree_le hg).trans_lt
        (show (d : WithBot ℕ) < Fintype.card I by exact_mod_cast hd)
      have hdc : (Polynomial.C (b - a)).degree < Fintype.card I :=
        Polynomial.degree_C_le.trans_lt
          (show (0 : WithBot ℕ) < Fintype.card I by exact_mod_cast Nat.zero_lt_of_lt hd)
      have hz := sum_zeroWeight_eval α hi g hdg
      have hc := sum_zeroWeight_eval α hi (Polynomial.C (b - a)) hdc
      rw [hzero] at hz
      have heq : (∑ i, zeroWeight α i * g.eval (α i)) =
          ∑ i, zeroWeight α i * (Polynomial.C (b - a)).eval (α i) :=
        sum_congr rfl fun i _ => by rw [he i, Polynomial.eval_C]
      rw [heq, hc, Polynomial.eval_C] at hz
      exact sub_eq_zero.mp hz
    · intro h
      subst b
      simpa only [sub_self, Pi.zero_def] using (zeroLabelCode α hα d).zero_mem
  simp only [polynomialLabelKet, syndromeTarget, polynomialSampleScale]
  change (if (fun _ : I => b - a) ∈ zeroLabelCode α hα d then _ else _) = _
  rw [propext hm]
  by_cases hb : b = a <;> simp [hb]

omit [DecidableEq I] in
/-- Read logical coordinates on the encoded subspace, including when
the two blocks are entangled with a reference. -/
theorem encodedPair_constant_sample {R : Type} (α : U) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × A → ℂ) (r : R) (b : A) :
    encodedPair α hα d ψ (r, wireWords (fun _ => b.1) (fun _ => b.2)) =
      ψ (r, b) * polynomialSampleScale α hα d ^ 2 := by
  classical
  change joinKets (polynomialLabelKet α hα d) (polynomialLabelKet α hα d) ψ
    (r, wireWords (fun _ => b.1) (fun _ => b.2)) = _
  rw [joinKets_apply, sum_eq_single b]
  · simp [polynomialLabelKet_constant α hi hα hd, pow_two]
  · intro c _ hc
    have hn : ¬ (b.1 = c.1 ∧ b.2 = c.2) := fun he => hc (Prod.ext he.1.symm he.2.symm)
    rcases not_and_or.mp hn with h | h <;> simp [polynomialLabelKet_constant α hi hα hd, h]
  · intro h
    exact (h (mem_univ b)).elim

/-- The reference-logical identity ket without its common normalization. -/
def identityProbe (p : ℕ) : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) → ℂ :=
  fun x => if x.1 = x.2 then 1 else 0

section Native

variable {S : Type} {order : List I}
  {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]

end Native

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end
