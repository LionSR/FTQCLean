/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Translation

/-!
# From a phase eigenvector on one coset to a physical error

A word in one coset and a character on the code determine the
candidate up to a common scalar. The representatives of both
classes may be changed on the same exceptional set.
-/

open scoped Kronecker
open Matrix Finset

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

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

def kick (e z : κ) : Matrix κ κ ℂ :=
  Matrix.of fun x y => (if x - e = y then 1 else 0) * χ (y * z)

theorem kick_zero : kick (0 : κ) 0 = 1 := by
  ext x y
  simp [kick, Matrix.one_apply]

omit [DecidableEq I] in
theorem kick_entry (e z x y : Wd) :
    (Matrix.piKron fun i => kick (e i) (z i)) x y =
      (if x - e = y then 1 else 0) * phase z y := by
  simp only [Matrix.piKron_apply, kick, Matrix.of_apply, Finset.prod_mul_distrib,
    ← AddChar.map_sum_eq_prod]
  exact congrArg (fun w : ℂ => w * phase z y) (delta_product (x - e) y)

theorem kick_apply (e z x : Wd) (T : Matrix Wd J ℂ) (j : J) :
    (Matrix.piKron (fun i => kick (e i) (z i)) * T) x j =
      phase z (x - e) * T (x - e) j := by
  simp only [Matrix.mul_apply, kick_entry]
  simp

def Near (C : LinearCode κ I) (s : Finset I) (v : Wd) : Prop :=
  ∃ y ∈ C, Agrees s v y

def SupportCoset (C : LinearCode κ I) (v : Wd) (A : SeedColumn I p) : Prop :=
  ∀ x, A x () ≠ 0 → x - v ∈ C

def Eigen (C : LinearCode κ I) (z : Wd) (A : SeedColumn I p) : Prop :=
  ∀ x d, d ∈ C → A (x + d) () = phase z d * A x ()

variable {C : LinearCode (ZMod p) I} {s : Finset I} {v z : I → ZMod p}
  {A : SeedColumn I p}

omit [Fintype I] [DecidableEq I] in
theorem near_zero : Near C s 0 := ⟨0, C.zero_mem, fun _ _ => rfl⟩

theorem eigen_window (h : SupportCoset C v A) (g : Eigen C z A)
    (hv : Near C s v) (hz : Near C.dual s z) :
    A ∈ Window s (uniformColumn C) := by
  obtain ⟨v₀, hv₀, hv⟩ := hv
  obtain ⟨z₀, hz₀, hz⟩ := hz
  let e := v - v₀
  let w := z - z₀
  let R (i : I) := kick (e i) (w i)
  have hs : ∀ i ∉ s, R i = 1 := by
    intro i hi
    simp only [R, e, w, Pi.sub_apply, hv i hi, hz i hi, sub_self, kick_zero]
  have hm : A = (A e () / syndromeAmplitude C.toAddSubgroup) •
      (Matrix.piKron R * uniformColumn C) := by
    ext x j
    rw [Matrix.smul_apply, kick_apply, uniformColumn, Matrix.of_apply, syndromeTarget]
    by_cases hx : x - e ∈ C
    · have he : phase w (x - e) = phase z (x - e) := by
        rw [phase, phase, show w = z - z₀ from rfl, dotProduct_sub,
          LinearCode.mem_dual.mp hz₀ _ hx, sub_zero]
      have ht := g e (x - e) hx
      rw [add_sub_cancel] at ht
      rw [ite_eq_left (show x - e ∈ C.toAddSubgroup from hx), he, smul_eq_mul,
        ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (amp_nonzero _), mul_comm]
      exact ht
    rw [ite_eq_right (show x - e ∉ C.toAddSubgroup from hx), mul_zero, smul_zero]
    by_contra hn
    exact hx (by rw [show x - e = x - v + v₀ by unfold e; abel]; exact C.add_mem (h x hn) hv₀)
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs, rfl⟩)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
