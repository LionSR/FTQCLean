/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Words
import Mathlib.Data.Matrix.Basis

/-!
# Integer matrix data for the compiler

An integer is stored as a difference of two naturals. Equality
and proximity are insensitive to this redundancy. A word is
multiplied at a common dyadic precision and rounded only once.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision

variable {d n j k a b c m : ℕ} {Γ : Type}

abbrev Signed := ℕ × ℕ
abbrev Digit := Signed × Signed
abbrev Grid (d : ℕ) := Fin d → Fin d → Digit

def Signed.times (x y : Signed) : Signed :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def Signed.cut (p q : ℕ) (x : Signed) : Signed :=
  (x.1 * p / q, x.2 * p / q)

def Signed.close (t : ℕ) (x y : Signed) : Bool :=
  decide (x.1 + y.2 ≤ y.1 + x.2 + t) && decide (y.1 + x.2 ≤ x.1 + y.2 + t)

def Digit.times (x y : Digit) : Digit :=
  (Signed.times x.1 y.1 + (Signed.times x.2 y.2).swap,
    Signed.times x.1 y.2 + Signed.times x.2 y.1)

def Digit.cut (p q : ℕ) (x : Digit) : Digit := (Signed.cut p q x.1, Signed.cut p q x.2)

def Digit.close (t : ℕ) (x y : Digit) : Bool :=
  Signed.close t x.1 y.1 && Signed.close t x.2 y.2

def Grid.diag (d n : ℕ) : Grid d := fun i j =>
  if i = j then ((n, 0), (0, 0)) else 0

def Grid.times (A B : Grid d) : Grid d := fun i j => ∑ r, Digit.times (A i r) (B r j)

def Grid.cut (p q : ℕ) (A : Grid d) : Grid d := fun i j => Digit.cut p q (A i j)

def Grid.close (t : ℕ) (A B : Grid d) : Bool :=
  decide (∀ i j, Digit.close t (A i j) (B i j) = true)

def product (g : Γ → Grid d) : Word Γ → Grid d
  | [] => Grid.diag d 1
  | a :: w => Grid.times (g a) (product g w)

def bits (b k l : ℕ) := k + b + l

def evaluate (g : ℕ → Γ → Grid d) (b k : ℕ) (w : Word Γ) : Grid d :=
  let s := bits b k w.length
  Grid.cut (2 ^ k) (2 ^ (s * w.length)) (product (g s) w)

end FTQCLean.AharonovBenOr.FinitePrecision
