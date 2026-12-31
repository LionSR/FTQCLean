/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Memory
import FTQCLean.FT.Reliability.Cuts.Survival

/-!
# Phase errors and the permutations of a sign basis

The signs label eigenvectors of X. A phase flip negates the corresponding sign.
A presentation of the sign strings consists of a bijection from logical labels
and pattern representatives to sign strings. Changing the logical label adds
the same string in every coset. The repetition presentation allows any choice
of one member of each complementary pair.
-/

namespace Reliability.Storage

open Finset

abbrev Pattern (G : Type*) := G → Bool

variable {G X B : Type*}

/-- Translate the sign pattern by a fixed pattern e. -/
def flip (e : Pattern G) : Equiv.Perm (Pattern G) where
  toFun x i := e i ^^ x i
  invFun x i := e i ^^ x i
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

@[simp] theorem flip_twice (x y : Pattern G) : flip x (flip x y) = y :=
  (flip x).left_inv y

theorem flip_comm (x y : Pattern G) : flip x y = flip y x := by
  ext i
  exact Bool.xor_comm _ _

theorem flip_left_comm (x y z : Pattern G) : flip x (flip y z) = flip y (flip x z) := by
  ext i
  change (x i ^^ (y i ^^ z i)) = (y i ^^ (x i ^^ z i))
  rw [← Bool.xor_assoc, ← Bool.xor_assoc, Bool.xor_comm (x i)]

/-- A decomposition of the basis into logical labels and representative patterns. -/
structure Frame (G X B : Type*) where
  print : B × X ≃ Pattern G
  root : B
  word : B → Pattern G
  translate : ∀ b x, print (b, x) = flip (word b) (print (root, x))

namespace Frame

private def send (orient : Pattern G → Bool) (z : Bool × Pattern G) : Pattern (Option G)
  | none => z.1 ^^ orient z.2
  | some i => z.1 ^^ orient z.2 ^^ z.2 i

private def relative (x : Pattern (Option G)) : Pattern G := fun i ↦ x none ^^ x (some i)

private theorem relative_send (o : Pattern G → Bool) (z : Bool × Pattern G) :
    relative (send o z) = z.2 := by
  ext i
  simp only [relative, send, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- An arbitrary orientation of all complementary pairs. One distinguished
position carries the sign relative to which the other positions are written. -/
def repetition (o : Pattern G → Bool) : Frame (Option G) (Pattern G) Bool where
  print := {
    toFun := send o
    invFun x := (x none ^^ o (relative x), relative x)
    left_inv z := by
      simp [relative_send, send]
    right_inv x := by
      ext i
      cases i with
      | none => simp [send]
      | some i =>
        change (x none ^^ o (relative x) ^^ o (relative x) ^^ relative x i) = x (some i)
        rw [Bool.xor_assoc (x none), Bool.xor_self, Bool.xor_false]
        simp [relative] }
  root := false
  word b _ := b
  translate b x := by
    ext i
    cases i <;> simp [send, flip]

variable (F : Frame G X B)

/-- A representative, indexed without the logical label. -/
def base (x : X) : Pattern G := F.print (F.root, x)

/-- Extract the pattern class from the string. -/
def classOf (y : Pattern G) : X := (F.print.symm y).2

@[simp] theorem classOf_base (x : X) : F.classOf (F.base x) = x := by
  simp [classOf, base]

theorem inj : Function.Injective F.base :=
  Function.LeftInverse.injective F.classOf_base

theorem onto : Function.Surjective F.classOf :=
  Function.LeftInverse.surjective F.classOf_base

/-- Turn any ordered labelling into a permutation of the basis, leaving the
counter in the computational basis. -/
def arrange [Fintype X] {J : ℕ} (e : Label X J ≃ X × Fin J) :
    B × Label X J ≃ Pattern G × Fin J :=
  ((Equiv.prodCongr (Equiv.refl B) e).trans (Equiv.prodAssoc B X (Fin J)).symm).trans
    (Equiv.prodCongr F.print (Equiv.refl (Fin J)))

variable [Fintype G]

/-- Independent phase noise with probability p on each position. -/
noncomputable def kernel (p : ℝ) (x : X) (y : Pattern G) : ℝ :=
  productWeight (coin p) (flip (F.base x) y)

theorem kernel_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : X) (y : Pattern G) :
    0 ≤ F.kernel p x y := productWeight_nonneg (coin_nonneg h0 h1) _

theorem kernel_total [DecidableEq G] (p : ℝ) (x : X) : ∑ y, F.kernel p x y = 1 :=
  (Equiv.sum_comp (flip (F.base x)) (productWeight (coin p))).trans
    (sum_productWeight (coin_sum p))

theorem kernel_column [Fintype X] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (y : Pattern G) :
    ∑ x, F.kernel p x y ≤ 1 := by
  classical
  let e : X ↪ Pattern G := ⟨F.base, F.inj⟩
  let f : Pattern G → ℝ := fun z ↦ productWeight (coin p) (flip y z)
  have he (x : X) : F.kernel p x y = f (e x) := congrArg (productWeight (coin p)) (flip_comm _ _)
  simp_rw [he]
  rw [← sum_map]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
    (fun z _ _ ↦ productWeight_nonneg (coin_nonneg h0 h1) (flip y z))).trans_eq ?_
  exact (Equiv.sum_comp (flip y) (productWeight (coin p))).trans (sum_productWeight (coin_sum p))

/-- The allocation for a given band and choice of raw output distribution. -/
noncomputable def allocation [DecidableEq G] [Fintype X] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {v : Pattern G → ℝ} (hv : ∀ y, 0 < v y) (hn : ∑ y, v y = 1)
    {S : Finset X} (hs : S.Nonempty) : Allocation X (Pattern G) where
  law := F.kernel p
  nonneg := F.kernel_nonneg h0 h1
  total := F.kernel_total p
  columns := F.kernel_column h0 h1
  rep := F.classOf
  onto := F.onto
  weight := v
  positive := hv
  normal := hn
  band := S
  live := hs

end Frame

end Reliability.Storage
