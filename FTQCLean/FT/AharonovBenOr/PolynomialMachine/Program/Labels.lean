/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Interaction

/-!
# Exact labels and robust physical readout at either degree

The code-induced label and the noisy decoder agree on the full
classical word space up to the decoding radius.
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

open Classical in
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

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
