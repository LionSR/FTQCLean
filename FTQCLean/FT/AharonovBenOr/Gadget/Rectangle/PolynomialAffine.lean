/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialGates

/-!
# Polynomial cosets under affine and permutation gates

Prove the first five clean gate identities of §4.4 entry by entry
on arbitrary encoder columns, using the same SUM convention as the
physical two-block circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open FieldGate ReversibleArithmetic

omit [DecidableEq I] in
theorem shift_fiber (a c : Q) (x : W) :
    f.encodeWord (fun i => x i + -c) a = f.encodeWord x (a + c) := by
  change syndromeTarget _ ((fun i => x i + -c) - fun _ => a) =
    syndromeTarget _ (x - fun _ => a + c)
  congr 1
  funext i
  change x i + -c - a = x i - (a + c)
  abel

omit [DecidableEq I] in
theorem scale_fiber (a : Q) (c : Qˣ) (x : W) :
    f.encodeWord (fun i => (↑c⁻¹ : Q) * x i) a = f.encodeWord x (↑c * a) := by
  classical
  let C := zeroLabelCode f.points f.nz f.degree
  have hw : (fun i => (↑c⁻¹ : Q) * x i) - (fun _ => a) =
      (↑c⁻¹ : Q) • (x - fun _ => ↑c * a) := by
    funext i
    change _ - a = (↑c⁻¹ : Q) * (x i - ↑c * a)
    rw [mul_sub, c.inv_mul_cancel_left]
  have he : (↑c⁻¹ : Q) • (x - fun _ => ↑c * a) ∈ C ↔ (x - fun _ => ↑c * a) ∈ C := by
    refine ⟨fun h => ?_, fun h => C.smul_mem _ h⟩
    have ht := C.smul_mem (c : Q) h
    rwa [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at ht
  change syndromeTarget C.toAddSubgroup ((fun i => (↑c⁻¹ : Q) * x i) - fun _ => a) =
    syndromeTarget C.toAddSubgroup (x - fun _ => ↑c * a)
  rw [hw]
  exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)

theorem unary_fibers (e : Equiv.Perm Q)
    (h : ∀ (x : W) (a : Q), f.encodeWord (fun i => e.symm (x i)) a = f.encodeWord x (e a)) :
    Encodes (f.polynomialCoding hp hk) (fun _ => forwardMatrix (onOne e))
      (forwardMatrix (onOne e)) := by
  apply encodes_forward
  intro x y
  change (∏ a : Unit, f.encodeWord
    (byColumn (S := Γi) (fun _ => (onOne e).symm) x a) (y a)) =
      ∏ a : Unit, f.encodeWord (x a) (onOne e y a)
  rw [Fintype.prod_unique, Fintype.prod_unique]
  exact h _ _

theorem binary_fibers (e : Equiv.Perm Log)
    (h : ∀ (x y : W) (a b : Q),
      f.encodeWord (fun i => (e.symm (x i, y i)).1) a *
        f.encodeWord (fun i => (e.symm (x i, y i)).2) b =
      f.encodeWord x (e (a, b)).1 * f.encodeWord y (e (a, b)).2) :
    Encodes (f.polynomialCoding hp hk) (fun _ => forwardMatrix (onTwo e))
      (forwardMatrix (onTwo e)) := by
  apply encodes_forward
  intro x y
  change (∏ a : Option Unit, f.encodeWord
    (byColumn (S := Γi) (fun _ => (onTwo e).symm) x a) (y a)) =
      ∏ a : Option Unit, f.encodeWord (x a) (onTwo e y a)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_unique, Fintype.prod_unique]
  exact h _ _ _ _

theorem encodes_shift (c : Q) :
    Encodes (f.polynomialCoding hp hk) (fun _ => matrix (.shift c)) (matrix (.shift c)) :=
  f.unary_fibers hp hk (Equiv.addRight c) fun x a => f.shift_fiber a c x

theorem encodes_scale (c : Qˣ) :
    Encodes (f.polynomialCoding hp hk) (fun _ => matrix (.scale c)) (matrix (.scale c)) :=
  f.unary_fibers hp hk c.mulLeft fun x a => f.scale_fiber a c x

theorem encodes_plus :
    Encodes (f.polynomialCoding hp hk) (fun _ => sumOnWires p) (sumOnWires p) := by
  rw [← plus_matrix]
  exact f.binary_fibers hp hk (controlledAdd id) fun x y a b =>
    polynomialLabels_sum_pullback f.points f.nz f.degree a b x y

theorem encodes_minus :
    Encodes (f.polynomialCoding hp hk) (fun _ => (FieldGate.minus : FieldGate p true).matrix)
      (FieldGate.minus : FieldGate p true).matrix := by
  apply f.binary_fibers hp hk (controlledAdd id).symm
  intro x y a b
  have ht := polynomialLabels_sum_pullback f.points f.nz f.degree a (b - a) x (y + x)
  rw [add_sub_cancel_right, sub_add_cancel] at ht
  exact ht.symm

theorem encodes_reflect :
    Encodes (f.polynomialCoding hp hk) (fun _ => (FieldGate.reflect : FieldGate p true).matrix)
      (FieldGate.reflect : FieldGate p true).matrix := by
  apply f.binary_fibers hp hk (reflected p)
  intro x y a b
  have he : f.encodeWord (x - y) b = f.encodeWord (y - x) (-b) := by
    have h := f.scale_fiber b (-1) (y - x)
    simpa only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul,
      ← Pi.neg_def, neg_sub] using h
  change f.encodeWord x a * f.encodeWord (x - y) b =
    f.encodeWord x a * f.encodeWord y (a - b)
  rw [he, sub_eq_add_neg a b, add_comm a]
  exact polynomialLabels_sum_pullback f.points f.nz f.degree a (-b) x y

theorem encodes_swap :
    Encodes (f.polynomialCoding hp hk) (fun _ => (FieldGate.swap : FieldGate p true).matrix)
      (FieldGate.swap : FieldGate p true).matrix :=
  f.binary_fibers hp hk (Equiv.prodComm _ _) fun x y a b =>
    mul_comm (f.encodeWord y a) (f.encodeWord x b)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
