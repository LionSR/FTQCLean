/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Reader

/-!
# Two independent banks on one preparation reservation

Each family changes only at its own measurement layer. The crossed
words are the values at the prescribed gates, obtained through the
current-layer mask. The spatial state bound holds for all horizons.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P X Z E : Type} [Fintype P] [Fintype X] [Fintype Z]

abbrev Dual (P X Z : Type) [Fintype P] [Fintype X] [Fintype Z] :=
  Saved P Z × Saved P X

noncomputable def update {Q : Type} [Fintype Q] (A : Checks P Q) (b : Bool)
    (i : Fin (Fintype.card P + 1)) (w : Word Q) (s : Saved P Q) : Saved P Q :=
  if i.val = 0 then startRegister A b w else pulse A.H s w

variable (A : Checks P Z) (C : Checks P X) (b : Bool)
    (a : Fin (Fintype.card P + 1) → Z → E) (c : Fin (Fintype.card P + 1) → X → E)

noncomputable def pair : Reader P E where
  State := Dual P X Z
  finite := by classical exact inferInstanceAs (Fintype (Dual P X Z))
  start := 0
  early i v s := (update A (!b) i (v ∘ a i) s.1, s.2)
  late i v s := (s.1, update C b i (v ∘ c i) s.2)
  value s := (s.1.1, s.2.1)

theorem paired (t : E → ℕ) (v : Word E)
    (ha : ∀ i z, t (a i z) = i.val * 21 + 10)
    (hc : ∀ i x, t (c i x) = i.val * 21 + 20)
    (i : Fin (Fintype.card P + 1)) :
    (pair A C b a c).run t v i =
      (feed A (!b) (fun j => v ∘ a j) i, feed C b (fun j => v ∘ c j) i) := by
  have az (j : Fin (Fintype.card P + 1)) :
      Reader.current t v (j.val * 21 + 10) ∘ a j = v ∘ a j := by
    funext z
    simp [Reader.current, ha]
  have cx (j : Fin (Fintype.card P + 1)) :
      Reader.current t v (j.val * 21 + 20) ∘ c j = v ∘ c j := by
    funext x
    simp [Reader.current, hc]
  induction i using Fin.induction with
  | zero =>
    simp only [Reader.run, Fin.induction_zero, Reader.tick, pair, az, cx]
    simp only [update, Fin.val_zero, ↓reduceIte, feed, Fin.induction_zero]
  | succ i ih =>
    have e : (pair A C b a c).run t v i.succ =
        (pair A C b a c).tick t v i.succ ((pair A C b a c).run t v i.castSucc) := by
      simp only [Reader.run, Fin.induction_succ]
    rw [e, ih]
    simp only [Reader.tick, pair, az, cx]
    simp only [update, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, feed, Fin.induction_succ]

theorem both (t : E → ℕ) (v : Word E)
    (ha : ∀ i z, t (a i z) = i.val * 21 + 10)
    (hc : ∀ i x, t (c i x) = i.val * 21 + 20) :
    (pair A C b a c).output t v =
      (answer A (!b) (fun j => v ∘ a j), answer C b (fun j => v ∘ c j)) := by
  rw [Reader.output, paired A C b a c t v ha hc]
  rfl

def allot (n : ℕ) := bits n n + bits n n

theorem fits_pair : Fintype.card (pair A C b a c).State ≤ 2 ^ allot (Fintype.card P) := by
  classical
  change Fintype.card (Saved P Z × Saved P X) ≤ _
  rw [Fintype.card_prod, allot, pow_add]
  refine Nat.mul_le_mul ((fits_bits (P := P) (Q := Z)).trans ?_)
    ((fits_bits (P := P) (Q := X)).trans ?_)
  · apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left A.count _)) _
  · apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left C.count _)) _

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
