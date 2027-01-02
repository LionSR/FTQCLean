/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalc

/-!
# Explicit Pauli frames on bit vectors

The classical rules of `FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalc` act on pairs of bit
vectors `Q → F2`. On the qubits `Fin m` this file runs them on natural numbers read as bit vectors
(`CSSTower.ofBits`), so that the kernel evaluates them with its native arithmetic, and shows that
the two agree, so that the Pauli frames of the gadgets of the AGP tower (Gottesman, Section
14.3.3; P. Aliferis, D. Gottesman and J. Preskill, §8.2, where Pauli errors are propagated through
the circuit without leaving the Pauli group) can be decided on their local locations.

## Main definitions

* `CSSTower.ofBits`, `CSSTower.ofBitsSP`: a natural number as a bit vector, a pair of them as a
  Pauli operator without phase.
* `CSSTower.RLoc.pushN`, `CSSTower.RLoc.flipN`, `CSSTower.RLoc.backN`: the classical rules of a
  location on bit vectors.
* `CSSTower.flips`: the flips of the outcome bits of a list of locations by a Pauli operator;
  `CSSTower.pathPushN`, `CSSTower.flipsN`, `CSSTower.pathBackN`: the same on bit vectors.

## Main statements

* `CSSTower.ofBitsSP_pathPushN`, `CSSTower.flipsN_eq`, `CSSTower.map_pathBackN`: **the rules on
  bit vectors compute the classical rules.**
* `CSSTower.flipPath_eq_zipWith`: the flipped outcome bits are the outcome bits plus the flips.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.4 and 14.3.3; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.2.
-/

namespace CSSTower

/-! ### The flips of a list of locations -/

section Flips

variable {Q : Type} [DecidableEq Q]

/-- **The flips of the outcome bits of a list of locations** by a Pauli operator before it. -/
def flips : List (RLoc Q) → SP Q → List Bool
  | [], _ => []
  | i :: L, v => i.flip v :: flips L (i.push v)

/-- The flipped outcome bits are the outcome bits plus the flips. -/
theorem flipPath_eq_zipWith :
    ∀ (L : List (RLoc Q × Bool)) (v : SP Q),
      flipPath L v = List.zipWith (fun x f => (x.1, xor x.2 f)) L (flips (L.map Prod.fst) v)
  | [], _ => rfl
  | i :: L, v => by
    rw [flipPath, List.map_cons, flips, List.zipWith_cons_cons, flipPath_eq_zipWith L]

end Flips

/-! ### Bit vectors -/

section Bits

variable {m : ℕ}

/-- **A natural number as a bit vector** on `Fin m`. -/
def ofBits (n : ℕ) : Fin m → F2 :=
  fun i => F2.ofBool (n.testBit i)

/-- A pair of natural numbers as a Pauli operator without phase. -/
def ofBitsSP (p : ℕ × ℕ) : SP (Fin m) :=
  (ofBits p.1, ofBits p.2)

/-- Bit `q` flipped. -/
def flipBit (n q : ℕ) : ℕ :=
  n ^^^ 2 ^ q

/-- Bit `q` cleared. -/
def clearBit (n q : ℕ) : ℕ :=
  if n.testBit q then n ^^^ 2 ^ q else n

/-- Bit `c` flipped if bit `a` is set. -/
def copyBit (n a c : ℕ) : ℕ :=
  if n.testBit a then n ^^^ 2 ^ c else n

/-- Bits `a` and `b` exchanged. -/
def swapBits (n a b : ℕ) : ℕ :=
  if n.testBit a = n.testBit b then n else n ^^^ 2 ^ a ^^^ 2 ^ b

theorem testBit_flipBit (n q i : ℕ) :
    (flipBit n q).testBit i = xor (n.testBit i) (decide (q = i)) := by
  simp [flipBit, Nat.testBit_xor, Nat.testBit_two_pow]

theorem testBit_clearBit (n q i : ℕ) :
    (clearBit n q).testBit i = (n.testBit i && !decide (q = i)) := by
  unfold clearBit
  by_cases hqi : q = i
  · subst hqi
    split_ifs with h <;> simp [Nat.testBit_xor, h]
  · split_ifs <;> simp [Nat.testBit_xor, hqi]

theorem testBit_copyBit (n a c i : ℕ) :
    (copyBit n a c).testBit i = xor (n.testBit i) (n.testBit a && decide (c = i)) := by
  unfold copyBit
  split_ifs with h
  · simp [Nat.testBit_xor, Nat.testBit_two_pow, h]
  · simp [h]

theorem testBit_swapBits (n a b i : ℕ) :
    (swapBits n a b).testBit i =
      if i = a then n.testBit b else if i = b then n.testBit a else n.testBit i := by
  unfold swapBits
  split_ifs with h h1 h2 h1 h2 <;> simp_all [Nat.testBit_xor, Nat.testBit_two_pow] <;>
    grind

theorem ofBits_flipBit (n : ℕ) (q : Fin m) : ofBits (flipBit n q) = ofBits n + Pi.single q 1 := by
  funext i
  rw [ofBits, testBit_flipBit, F2.ofBool_xor, Pi.add_apply, ofBits, Pi.single_apply]
  by_cases h : i = q
  · subst h; simp
  · simp [h, Fin.val_inj, Ne.symm h]

theorem ofBits_clearBit (n : ℕ) (q : Fin m) :
    ofBits (clearBit n q) = Function.update (ofBits n) q 0 := by
  funext i
  rw [ofBits, testBit_clearBit, Function.update_apply]
  by_cases h : i = q
  · subst h; simp
  · simp [h, Fin.val_inj, Ne.symm h, ofBits]

theorem ofBits_copyBit (n : ℕ) (a c : Fin m) :
    ofBits (copyBit n a c) = Function.update (ofBits n) c (ofBits n c + ofBits n a) := by
  funext i
  rw [ofBits, testBit_copyBit, Function.update_apply]
  by_cases h : i = c
  · subst h; simp [ofBits, F2.ofBool_xor]
  · simp [h, Fin.val_inj, Ne.symm h, ofBits]

theorem ofBits_swapBits (n : ℕ) (a b : Fin m) :
    ofBits (swapBits n a b) = ofBits n ∘ Equiv.swap a b := by
  funext i
  rw [ofBits, testBit_swapBits, Function.comp_apply, ofBits]
  by_cases ha : i = a
  · subst ha; simp
  · by_cases hb : i = b
    · subst hb; simp [Fin.val_inj, ha]
    · simp [Fin.val_inj, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- The `X` part of a Pauli operator after a shape, on bit vectors. -/
def opXN : Bool → Op (Fin m) → ℕ → ℕ
  | _, .prep q, n => clearBit n q
  | false, .cnot a c _, n => copyBit n a c
  | true, .cnot a c _, n => copyBit n c a
  | _, .meas _, n => n
  | _, .wait _, n => n

theorem ofBits_opXN (β : Bool) (op : Op (Fin m)) (n : ℕ) :
    ofBits (opXN β op n) = opX β op (ofBits n) := by
  cases op <;> cases β <;>
    simp only [opXN, opX, ofBits_clearBit, ofBits_copyBit]

/-- The exchange of a switch, on bit vectors. -/
def swN : Option (Fin m × Fin m) → ℕ → ℕ
  | some p, n => swapBits n p.1 p.2
  | none, n => n

theorem ofBits_swN (sw : Option (Fin m × Fin m)) (n : ℕ) :
    ofBits (swN sw n) = swVec sw (ofBits n) := by
  cases sw with
  | none => rfl
  | some p => exact ofBits_swapBits n p.1 p.2

/-- The exchange of a switch, on pairs of bit vectors. -/
def swSPN (sw : Option (Fin m × Fin m)) (p : ℕ × ℕ) : ℕ × ℕ :=
  (swN sw p.1, swN sw p.2)

theorem ofBitsSP_swSPN (sw : Option (Fin m × Fin m)) (p : ℕ × ℕ) :
    ofBitsSP (swSPN sw p) = swSP sw (ofBitsSP p) :=
  Prod.ext (ofBits_swN sw p.1) (ofBits_swN sw p.2)

/-- The push through a shape, on pairs of bit vectors. -/
def opPushN (β : Bool) (op : Op (Fin m)) (p : ℕ × ℕ) : ℕ × ℕ :=
  (opXN β op p.1, opXN (!β) op p.2)

theorem ofBitsSP_opPushN (β : Bool) (op : Op (Fin m)) (p : ℕ × ℕ) :
    ofBitsSP (opPushN β op p) = opPush β op (ofBitsSP p) :=
  Prod.ext (ofBits_opXN β op p.1) (ofBits_opXN (!β) op p.2)

/-- The bit seen by a preparation or measurement with the basis `β` on `q`. -/
def obsBitN (β : Bool) (q : ℕ) (p : ℕ × ℕ) : Bool :=
  if β then p.2.testBit q else p.1.testBit q

theorem obsBit_ofBitsSP (β : Bool) (q : Fin m) (p : ℕ × ℕ) :
    obsBit β q (ofBitsSP p) = F2.ofBool (obsBitN β q p) := by
  cases β <;> rfl

/-- The flip of the outcome bit of a shape, on bit vectors. -/
def opFlipN (β : Bool) : Op (Fin m) → ℕ × ℕ → Bool
  | .prep q, p => obsBitN β q p
  | .meas q, p => obsBitN β q p
  | .cnot .., _ => false
  | .wait _, _ => false

theorem opFlipN_eq (β : Bool) (op : Op (Fin m)) (p : ℕ × ℕ) :
    opFlipN β op p = opFlip β op (ofBitsSP p) := by
  cases op <;> simp only [opFlipN, opFlip, obsBit_ofBitsSP] <;>
    cases obsBitN β _ p <;> decide

/-- The pull-back through a shape, on pairs of bit vectors. -/
def opBackN (β s : Bool) : Op (Fin m) → ℕ × ℕ → Option (ℕ × ℕ)
  | .prep q, p => if obsBitN β q p then none else some (clearBit p.1 q, clearBit p.2 q)
  | .cnot a c h, p => some (opPushN β (.cnot a c h) p)
  | .meas q, p =>
    if obsBitN β q p then none
    else some (if s then (if β then (flipBit p.1 q, p.2) else (p.1, flipBit p.2 q)) else p)
  | .wait _, p => some p

theorem map_opBackN (β s : Bool) (op : Op (Fin m)) (p : ℕ × ℕ) :
    (opBackN β s op p).map ofBitsSP = opBack β s op (ofBitsSP p) := by
  cases op with
  | prep q =>
    simp only [opBackN, opBack, obsBit_ofBitsSP]
    cases obsBitN β q p
    · simp only [Bool.false_eq_true, ite_false, Option.map_some, F2.ofBool_false, ite_true]
      exact congrArg some (Prod.ext (ofBits_clearBit p.1 q) (ofBits_clearBit p.2 q))
    · simp [F2.ofBool_true]
  | cnot a c h => exact congrArg some (ofBitsSP_opPushN β _ p)
  | meas q =>
    simp only [opBackN, opBack, obsBit_ofBitsSP]
    cases obsBitN β q p
    · simp only [Bool.false_eq_true, ite_false, Option.map_some, F2.ofBool_false, ite_true]
      refine congrArg some ?_
      cases s <;> cases β <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      all_goals first
        | exact Prod.ext rfl (ofBits_flipBit p.2 q)
        | exact Prod.ext (ofBits_flipBit p.1 q) rfl
    · simp [F2.ofBool_true]
  | wait q => rfl

namespace RLoc

/-- The push through a location, on pairs of bit vectors. -/
def pushN (i : RLoc (Fin m)) (p : ℕ × ℕ) : ℕ × ℕ :=
  opPushN i.β i.op (swSPN i.sw p)

/-- The flip of the outcome bit of a location, on pairs of bit vectors. -/
def flipN (i : RLoc (Fin m)) (p : ℕ × ℕ) : Bool :=
  opFlipN i.β i.op (swSPN i.sw p)

/-- The pull-back through a location, on pairs of bit vectors. -/
def backN (i : RLoc (Fin m)) (s : Bool) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  (opBackN i.β s i.op p).map (swSPN i.sw)

theorem ofBitsSP_pushN (i : RLoc (Fin m)) (p : ℕ × ℕ) :
    ofBitsSP (i.pushN p) = i.push (ofBitsSP p) := by
  rw [pushN, ofBitsSP_opPushN, ofBitsSP_swSPN]
  rfl

theorem flipN_eq (i : RLoc (Fin m)) (p : ℕ × ℕ) : i.flipN p = i.flip (ofBitsSP p) := by
  rw [flipN, opFlipN_eq, ofBitsSP_swSPN]
  rfl

theorem map_backN (i : RLoc (Fin m)) (s : Bool) (p : ℕ × ℕ) :
    (i.backN s p).map ofBitsSP = i.back s (ofBitsSP p) := by
  rw [backN, Option.map_map, RLoc.back, ← map_opBackN, Option.map_map]
  congr 1
  funext q
  exact ofBitsSP_swSPN i.sw q

end RLoc

/-- The push through a list of locations, on pairs of bit vectors. -/
def pathPushN : List (RLoc (Fin m)) → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | i :: L, p => pathPushN L (i.pushN p)

/-- The flips of a list of locations, on pairs of bit vectors. -/
def flipsN : List (RLoc (Fin m)) → ℕ × ℕ → List Bool
  | [], _ => []
  | i :: L, p => i.flipN p :: flipsN L (i.pushN p)

/-- The pull-back through a list of locations, on pairs of bit vectors. -/
def pathBackN : List (RLoc (Fin m)) → List Bool → ℕ × ℕ → Option (ℕ × ℕ)
  | [], _, p => some p
  | i :: L, ss, p => (pathBackN L ss.tail p).bind (i.backN (ss.headD false))

/-- **The push on bit vectors computes the push.** -/
theorem ofBitsSP_pathPushN :
    ∀ (L : List (RLoc (Fin m))) (p : ℕ × ℕ), ofBitsSP (pathPushN L p) = pathPush L (ofBitsSP p)
  | [], _ => rfl
  | i :: L, p => by rw [pathPushN, ofBitsSP_pathPushN L, RLoc.ofBitsSP_pushN]; rfl

/-- **The flips on bit vectors compute the flips.** -/
theorem flipsN_eq : ∀ (L : List (RLoc (Fin m))) (p : ℕ × ℕ), flipsN L p = flips L (ofBitsSP p)
  | [], _ => rfl
  | i :: L, p => by rw [flipsN, flipsN_eq L, RLoc.flipN_eq, RLoc.ofBitsSP_pushN]; rfl

/-- **The pull-back on bit vectors computes the pull-back.** -/
theorem map_pathBackN : ∀ (L : List (RLoc (Fin m))) (ss : List Bool) (p : ℕ × ℕ),
    (pathBackN L ss p).map ofBitsSP = pathBack L ss (ofBitsSP p)
  | [], _, _ => rfl
  | i :: L, ss, p => by
    rw [pathBackN, pathBack, ← map_pathBackN L]
    cases pathBackN L ss.tail p with
    | none => rfl
    | some q => exact RLoc.map_backN i _ q

/-- A pull-back on bit vectors that succeeds gives the pull-back. -/
theorem pathBack_of_pathBackN {L : List (RLoc (Fin m))} {ss : List Bool} {p q : ℕ × ℕ}
    (h : pathBackN L ss p = some q) : pathBack L ss (ofBitsSP p) = some (ofBitsSP q) := by
  rw [← map_pathBackN, h]
  rfl

end Bits

end CSSTower
