/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.GridCountData
import FTQCLean.FT.Threshold.AGP.GridDecoder
import FTQCLean.FT.Threshold.AGP.MaskCount

/-!
# The decision on the faults of an exRec of the placed gadgets

The faults of an exRec of the placed gadgets of the `[[7, 1, 3]]` code enter the logical value
through the classes of the faults of its EC gadgets and of its gadget. This file packs these
classes into one number, bit by bit: the leading EC gadget of the first block (bits `0` to `10`),
that of the second block (from `11`), the gadget (from `22`), the trailing EC gadgets of the first
block (from `30`) and of the second (from `41`). The decisions `AGP.Grid.D1` and `AGP.Grid.D2` tell
whether the faults with a given number flip the logical value of a block.

The numbers of the single faults are in `FTQCLean.FT.Threshold.AGP.GridCountData`, together with
the masks of the decision on their pairs. The kernel checks these masks here, with a second form of
the decision in terms of the operations on natural numbers which the kernel computes directly.

## Main definitions

* `AGP.Grid.D1`, `AGP.Grid.D2`: the decisions.

## Main statements

* `AGP.Grid.rowX1_eq`, `AGP.Grid.rowZ1_eq`, `AGP.Grid.rowX2_eq`, `AGP.Grid.rowZ2_eq`: **the masks
  are those of the decision** (kernel computation).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.2 (the count of
malignant pairs by a program).
-/

namespace AGP

namespace Grid

/-- **The decision for a location on one block**: the faults with the number `X` flip the logical
value of the block. -/
def D1 (p : Pic) (X : ℕ) : Bool := dfO p (X % 2048) ((X >>> 22) % 256) ((X >>> 30) % 2048)

/-- **The decision for a `CNOT`**: the faults with the number `X` flip the logical value of one of
the two blocks. -/
def D2 : Pic → ℕ → Bool
  | .X, X => dfO .X (X % 2048) ((X >>> 22) % 256 % 16) ((X >>> 30) % 2048) ||
      dfT .X (X % 2048) ((X >>> 11) % 2048) (((X >>> 22) % 256) >>> 4) (X >>> 41)
  | .Z, X => dfT .Z ((X >>> 11) % 2048) (X % 2048) ((X >>> 22) % 256 % 16) ((X >>> 30) % 2048) ||
      dfO .Z ((X >>> 11) % 2048) (((X >>> 22) % 256) >>> 4) (X >>> 41)

/-! ### The decisions for the kernel -/

/-- `AGP.Grid.cb` for the kernel. -/
def cbK (s u v : ℕ) : Bool :=
  cond (Nat.beq s 0) false (cond (Nat.beq s u) false (cond (Nat.beq s v) false true))

/-- The sum of two bits, for the kernel. -/
def xorK (a b : Bool) : Bool := cond a (cond b false true) b

/-- The bit `3` of a number, for the kernel. -/
def bitK (n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight n 3) 1) 1

/-- The syndrome after an EC gadget, for the kernel. -/
def synK (x : ℕ) : ℕ := Nat.land (Nat.xor (Nat.shiftRight x 4) x) 7

/-- `AGP.Grid.dfO` for the kernel. -/
def dfOK (p : Pic) (x g y : ℕ) : Bool :=
  Pic.casesOn p
    (xorK (cbK (synK x) (Nat.shiftRight x 7) 0) (xorK (bitK (Nat.xor g y))
      (xorK (cbK (Nat.xor (synK x) (Nat.land (Nat.xor g (Nat.shiftRight y 4)) 7))
        (Nat.shiftRight x 7) 0) (cbK (synK y) (Nat.shiftRight y 7) 0))))
    (xorK (cbK (synK x) 0 0) (xorK (bitK (Nat.xor g y))
      (xorK (cbK (Nat.xor (synK x) (Nat.land (Nat.xor g (Nat.shiftRight y 4)) 7))
        (Nat.shiftRight y 7) 0) (cbK (synK y) 0 0))))

/-- `AGP.Grid.dfT` for the kernel. -/
def dfTK (p : Pic) (x x' g y : ℕ) : Bool :=
  Pic.casesOn p
    (xorK (cbK (synK x) (Nat.shiftRight x 7) 0) (xorK (cbK (synK x') (Nat.shiftRight x' 7) 0)
      (xorK (bitK (Nat.xor g y))
        (xorK (cbK (Nat.xor (Nat.xor (synK x') (synK x))
            (Nat.land (Nat.xor g (Nat.shiftRight y 4)) 7))
          (Nat.shiftRight x' 7) (Nat.shiftRight x 7)) (cbK (synK y) (Nat.shiftRight y 7) 0)))))
    (xorK (cbK (synK x) 0 0) (xorK (cbK (synK x') 0 0) (xorK (bitK (Nat.xor g y))
      (xorK (cbK (Nat.xor (Nat.xor (synK x') (synK x))
          (Nat.land (Nat.xor g (Nat.shiftRight y 4)) 7))
        (Nat.shiftRight y 7) 0) (cbK (synK y) 0 0)))))

/-- `AGP.Grid.D1` for the kernel. -/
def D1K (p : Pic) (X : ℕ) : Bool :=
  dfOK p (Nat.land X 2047) (Nat.land (Nat.shiftRight X 22) 255)
    (Nat.land (Nat.shiftRight X 30) 2047)

/-- `AGP.Grid.D2` for the kernel. -/
def D2K (p : Pic) (X : ℕ) : Bool :=
  Pic.casesOn p
    (cond (dfOK .X (Nat.land X 2047) (Nat.land (Nat.shiftRight X 22) 15)
        (Nat.land (Nat.shiftRight X 30) 2047)) true
      (dfTK .X (Nat.land X 2047) (Nat.land (Nat.shiftRight X 11) 2047)
        (Nat.land (Nat.shiftRight X 26) 15) (Nat.shiftRight X 41)))
    (cond (dfTK .Z (Nat.land (Nat.shiftRight X 11) 2047) (Nat.land X 2047)
        (Nat.land (Nat.shiftRight X 22) 15) (Nat.land (Nat.shiftRight X 30) 2047)) true
      (dfOK .Z (Nat.land (Nat.shiftRight X 11) 2047) (Nat.land (Nat.shiftRight X 26) 15)
        (Nat.shiftRight X 41)))

theorem cbK_eq (s u v : ℕ) : cbK s u v = cb s u v := by
  have h : ∀ a b : ℕ, Nat.beq a b = (a == b) := fun _ _ => rfl
  simp only [cbK, cb, h, bne]
  cases s == 0 <;> cases s == u <;> cases s == v <;> rfl

theorem xorK_eq (a b : Bool) : xorK a b = (a ^^ b) := by cases a <;> cases b <;> rfl

theorem bitK_eq (n : ℕ) : bitK n = n.testBit 3 := by
  have h : bitK n = ((n >>> 3) &&& 1 == 1) := rfl
  rw [h, Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (n >>> 3) with h | h <;> simp [h]

theorem land_seven (n : ℕ) : Nat.land n 7 = n % 8 := Nat.and_two_pow_sub_one_eq_mod n 3

theorem land_15 (n : ℕ) : Nat.land n 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

theorem land_255 (n : ℕ) : Nat.land n 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

theorem land_2047 (n : ℕ) : Nat.land n 2047 = n % 2048 := Nat.and_two_pow_sub_one_eq_mod n 11

theorem xor_def (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem shiftRight_def (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

theorem dfOK_eq (p : Pic) (x g y : ℕ) : dfOK p x g y = dfO p x g y := by
  cases p <;>
  · simp only [dfOK, dfO, synK, cs, cx, hd, cbK_eq, bitK_eq, land_seven, xor_def, shiftRight_def,
      xorK_eq, xor_mod_eight, Nat.testBit_xor, Nat.xor_assoc, Bool.xor_assoc]

theorem dfTK_eq (p : Pic) (x x' g y : ℕ) : dfTK p x x' g y = dfT p x x' g y := by
  cases p <;>
  · simp only [dfTK, dfT, synK, cs, cx, hd, cbK_eq, bitK_eq, land_seven, xor_def, shiftRight_def,
      xorK_eq, xor_mod_eight, Nat.testBit_xor, Nat.xor_assoc, Bool.xor_assoc]

theorem D1K_eq (p : Pic) (X : ℕ) : D1K p X = D1 p X := by
  simp only [D1K, D1, dfOK_eq, land_255, land_2047, shiftRight_def]

theorem shiftRight_split (X : ℕ) : (X >>> 22) % 256 % 16 = (X >>> 22) % 16 ∧
    ((X >>> 22) % 256) >>> 4 = (X >>> 26) % 16 := by
  have h : X / 2 ^ 26 = X / 2 ^ 22 / 2 ^ 4 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  simp only [Nat.shiftRight_eq_div_pow, h]
  omega

theorem D2K_eq (p : Pic) (X : ℕ) : D2K p X = D2 p X := by
  obtain ⟨h1, h2⟩ := shiftRight_split X
  have h : ∀ a b : Bool, cond a true b = (a || b) := by decide
  cases p <;> simp only [D2K, D2, dfOK_eq, dfTK_eq, land_15, land_2047, shiftRight_def, h, h1, h2]

/-! ### The masks -/

/-- `MaskCount.rowOf` for the kernel. -/
def rowK (D : ℕ → Bool) (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (D (Nat.xor x y)) (Nat.add (Nat.mul 2 (rowK D x l)) 1) (Nat.mul 2 (rowK D x l))

theorem rowK_eq {D D' : ℕ → Bool} (h : ∀ x, D x = D' x) (x : ℕ) (l : List ℕ) :
    rowK D x l = MaskCount.rowOf D' x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [rowK, MaskCount.rowOf, ih, h, xor_def]
    cases D' (x ^^^ y)
    · exact (Nat.zero_add _).symm
    · exact Nat.add_comm _ _

/-- The equality of two lists of numbers, for the kernel. -/
def eqK : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, y :: m => cond (Nat.beq x y) (eqK l m) false
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem eq_of_eqK : ∀ {l m : List ℕ}, eqK l m = true → l = m
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    rw [eqK] at h
    cases hb : Nat.beq x y with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      rw [Nat.eq_of_beq_eq_true hb, eq_of_eqK h]

theorem map_rowK {D D' : ℕ → Bool} (h : ∀ x, D x = D' x) {l K R : List ℕ}
    (hc : eqK (l.map fun x => rowK D x K) R = true) :
    l.map (fun x => MaskCount.rowOf D' x K) = R := by
  rw [← eq_of_eqK hc]
  exact List.map_congr_left fun x _ => (rowK_eq h x K).symm

/-- **The masks for a location on one block in the `X` picture** (kernel computation). -/
theorem rowX1_eq : valX1.map (fun x => MaskCount.rowOf (D1 .X) x valX1) = rowX1 :=
  map_rowK (D1K_eq .X) (by decide +kernel)

/-- **The masks for a location on one block in the `Z` picture** (kernel computation). -/
theorem rowZ1_eq : valZ1.map (fun x => MaskCount.rowOf (D1 .Z) x valZ1) = rowZ1 :=
  map_rowK (D1K_eq .Z) (by decide +kernel)

/-- **The masks for a `CNOT` in the `X` picture** (kernel computation). -/
theorem rowX2_eq : valX2.map (fun x => MaskCount.rowOf (D2 .X) x valX2) = rowX2 :=
  map_rowK (D2K_eq .X) (by decide +kernel)

/-- **The masks for a `CNOT` in the `Z` picture** (kernel computation). -/
theorem rowZ2_eq : valZ2.map (fun x => MaskCount.rowOf (D2 .Z) x valZ2) = rowZ2 :=
  map_rowK (D2K_eq .Z) (by decide +kernel)

end Grid

end AGP
