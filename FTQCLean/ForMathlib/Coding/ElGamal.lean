/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Diffie–Hellman key exchange and ElGamal encryption

Let `G` be a cyclic group of order `q` with generator `g`, written additively as a
`ZMod q`-module (`x • g` is "`g` to the `x`").

* `ElGamal.dh_agree`: both Diffie–Hellman parties compute the same key `(x y) • g`;
* `ElGamal.decrypt_encrypt`: ElGamal decryption inverts encryption;
* `ElGamal.ind_cpa`: **IND-CPA security from DDH** — for every adversary choosing two messages
  from the public key and then guessing, the difference of its acceptance probabilities on
  encryptions of the two messages is at most the sum of the advantages of two explicit DDH
  distinguishers built from it. The key step (`ElGamal.rand_eq`) is that with a uniformly
  random group element in place of the DH key, the ciphertext is a one-time pad.
-/

namespace ElGamal

open Finset

variable {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- The probability that a Boolean test succeeds on a uniformly random sample. -/
noncomputable def pr {Ω : Type*} [Fintype Ω] (f : Ω → Bool) : ℝ :=
  (∑ ω, if f ω then (1 : ℝ) else 0) / Fintype.card Ω

omit [NeZero q] in
/-- Diffie–Hellman key agreement. -/
theorem dh_agree (g : G) (x y : ZMod q) : y • (x • g) = x • (y • g) := by
  rw [smul_smul, smul_smul, mul_comm]

/-- ElGamal encryption of `m` under public key `X` with randomness `y`. -/
def encrypt (g X m : G) (y : ZMod q) : G × G := (y • g, m + y • X)

/-- ElGamal decryption with secret key `x`. -/
def decrypt (x : ZMod q) (c : G × G) : G := c.2 - x • c.1

omit [NeZero q] in
theorem decrypt_encrypt (g m : G) (x y : ZMod q) : decrypt x (encrypt g (x • g) m y) = m := by
  simp only [decrypt, encrypt, dh_agree, add_sub_cancel_right]

variable (g : G)

/-- Acceptance probability of a DDH distinguisher on real Diffie–Hellman triples. -/
noncomputable def ddhReal (D : G → G → G → Bool) : ℝ :=
  pr fun p : ZMod q × ZMod q => D (p.1 • g) (p.2 • g) ((p.1 * p.2) • g)

/-- Acceptance probability of a DDH distinguisher on random triples. -/
noncomputable def ddhRand (D : G → G → G → Bool) : ℝ :=
  pr fun p : ZMod q × ZMod q × ZMod q => D (p.1 • g) (p.2.1 • g) (p.2.2 • g)

/-- A chosen-plaintext adversary: it picks two messages from the public key, then guesses
from the public key and the challenge ciphertext. -/
structure Adversary (G : Type*) where
  msgs : G → G × G
  guess : G → G × G → Bool

/-- The message selected by bit `b`. -/
def Adversary.msg (A : Adversary G) (b : Bool) (X : G) : G :=
  if b then (A.msgs X).2 else (A.msgs X).1

/-- Probability that the adversary outputs `true` when message `b` is encrypted. -/
noncomputable def accept (A : Adversary G) (b : Bool) : ℝ :=
  pr fun p : ZMod q × ZMod q => A.guess (p.1 • g) (encrypt g (p.1 • g) (A.msg b (p.1 • g)) p.2)

/-- The DDH distinguisher built from the adversary and bit `b`. -/
def reduction (A : Adversary G) (b : Bool) : G → G → G → Bool :=
  fun X Y Z => A.guess X (Y, A.msg b X + Z)

theorem accept_eq (A : Adversary G) (b : Bool) :
    accept (q := q) g A b = ddhReal (q := q) g (reduction A b) := by
  unfold accept ddhReal reduction encrypt
  congr 2
  funext p
  rw [smul_smul, mul_comm]

/-- With a random key the ciphertext is a one-time pad: the reduction accepts with the same
probability for both messages. -/
theorem rand_eq (hg : ∀ h : G, ∃ c : ZMod q, h = c • g) (A : Adversary G) :
    ddhRand (q := q) g (reduction A false) = ddhRand (q := q) g (reduction A true) := by
  choose c hc using hg
  unfold ddhRand pr
  congr 1
  let e : ZMod q × ZMod q × ZMod q ≃ ZMod q × ZMod q × ZMod q :=
    { toFun := fun p => (p.1, p.2.1, p.2.2 - c (A.msg true (p.1 • g) - A.msg false (p.1 • g)))
      invFun := fun p => (p.1, p.2.1, p.2.2 + c (A.msg true (p.1 • g) - A.msg false (p.1 • g)))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  simp only [reduction, e, Equiv.coe_fn_mk, sub_smul, ← hc]
  congr 3
  refine Prod.ext rfl ?_
  dsimp only
  abel

/-- **IND-CPA security of ElGamal under DDH.** -/
theorem ind_cpa (hg : ∀ h : G, ∃ c : ZMod q, h = c • g) (A : Adversary G) :
    |accept (q := q) g A false - accept (q := q) g A true| ≤
      |ddhReal (q := q) g (reduction A false) - ddhRand (q := q) g (reduction A false)| +
        |ddhReal (q := q) g (reduction A true) - ddhRand (q := q) g (reduction A true)| := by
  rw [accept_eq, accept_eq]
  have := rand_eq (q := q) g hg A
  calc _ = |(ddhReal (q := q) g (reduction A false) - ddhRand (q := q) g (reduction A false)) -
        (ddhReal (q := q) g (reduction A true) - ddhRand (q := q) g (reduction A true))| := by
          rw [this]; ring_nf
    _ ≤ _ := abs_sub _ _

end ElGamal
