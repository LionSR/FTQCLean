/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

/-!
# Ordered fault insertions

Give the places in chronological order, listing simultaneous ones in an
arbitrary order. A history assigns a coefficient to every sublist of places.
Its coefficients can be matrices. The product below sums over divisions
of the list into two complementary sublists, keeping both orders.

The ordered expansion and the recursion over layers require no commutation
of distinct insertions. Analytic estimates for an adaptive circuit are separate.
-/

namespace Reliability.Insertions

variable {ι R : Type*} [Ring R]

/-- Divide the list of places between the two factors, summing over all
choices. Equal letters at different places still give separate choices. -/
def sh (f g : List ι → R) : List ι → R
  | [] => f [] * g []
  | i :: l => sh (fun t ↦ f (i :: t)) g l + sh f (fun t ↦ g (i :: t)) l

/-- Single operator, with no insertions. -/
def empty (a : R) : List ι → R
  | [] => a
  | _ :: _ => 0

/-- Time-ordered product, with the most recent insertion on the left. -/
def forward (W : ι → R) : List ι → R
  | [] => 1
  | i :: l => forward W l * W i

/-- Signed product in the opposite order. -/
def inverse (W : ι → R) : List ι → R
  | [] => 1
  | i :: l => -(W i * inverse W l)

theorem sh_add_left (f g h : List ι → R) (l : List ι) :
    sh (fun t ↦ f t + g t) h l = sh f h l + sh g h l := by
  induction l generalizing f g h with
  | nil => simp only [sh, add_mul]
  | cons i l ih =>
    simp only [sh, ih]
    abel

theorem sh_add_right (f g h : List ι → R) (l : List ι) :
    sh f (fun t ↦ g t + h t) l = sh f g l + sh f h l := by
  induction l generalizing f g h with
  | nil => simp only [sh, mul_add]
  | cons i l ih =>
    simp only [sh, ih]
    abel

theorem sh_assoc (f g h : List ι → R) : sh (sh f g) h = sh f (sh g h) := by
  funext l
  induction l generalizing f g h with
  | nil => simp only [sh, mul_assoc]
  | cons i l ih =>
    simp only [sh, sh_add_left, sh_add_right, ih, add_assoc]

theorem sh_zero_left (g : List ι → R) (l : List ι) :
    sh (fun _ ↦ 0) g l = 0 := by
  induction l generalizing g with
  | nil => simp only [sh, zero_mul]
  | cons i l ih => simp only [sh, ih, add_zero]

theorem sh_zero_right (f : List ι → R) (l : List ι) :
    sh f (fun _ ↦ 0) l = 0 := by
  induction l generalizing f with
  | nil => simp only [sh, mul_zero]
  | cons i l ih => simp only [sh, ih, add_zero]

theorem sh_empty_left (a : R) (g : List ι → R) (l : List ι) :
    sh (empty a) g l = a * g l := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih => simp only [sh, empty, sh_zero_left, zero_add, ih]

theorem sh_empty_right (a : R) (f : List ι → R) (l : List ι) :
    sh f (empty a) l = f l * a := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp only [sh, empty, sh_zero_right, add_zero, ih]

theorem sh_mul_left (a : R) (f g : List ι → R) (l : List ι) :
    sh (fun t ↦ a * f t) g l = a * sh f g l := by
  induction l generalizing f g with
  | nil => simp only [sh, mul_assoc]
  | cons i l ih => simp only [sh, ih, mul_add]

theorem sh_mul_middle (a : R) (f g : List ι → R) :
    sh (fun t ↦ f t * a) g = sh f (fun t ↦ a * g t) := by
  funext l
  induction l generalizing f g with
  | nil => simp only [sh, mul_assoc]
  | cons i l ih => simp only [sh, ih]

theorem sh_mul_right (a : R) (f g : List ι → R) (l : List ι) :
    sh f (fun t ↦ g t * a) l = sh f g l * a := by
  induction l generalizing f g with
  | nil => simp only [sh, mul_assoc]
  | cons i l ih => simp only [sh, ih, add_mul]

theorem sh_neg_left (f g : List ι → R) (l : List ι) :
    sh (fun t ↦ -f t) g l = -sh f g l := by
  induction l generalizing f g with
  | nil => simp only [sh, neg_mul]
  | cons i l ih => simp only [sh, ih, neg_add]

theorem sh_neg_right (f g : List ι → R) (l : List ι) :
    sh f (fun t ↦ -g t) l = -sh f g l := by
  induction l generalizing f g with
  | nil => simp only [sh, mul_neg]
  | cons i l ih => simp only [sh, ih, neg_add]

/-- Inversion by cancelling the earliest place. -/
theorem forward_inverse (W : ι → R) : sh (forward W) (inverse W) = empty 1 := by
  funext l
  cases l with
  | nil => simp only [sh, forward, inverse, one_mul, empty]
  | cons i l => simp only [sh, forward, inverse, empty, sh_mul_middle, sh_neg_right, add_neg_cancel]

/-- Inversion in the other order. -/
theorem inverse_forward (W : ι → R) : sh (inverse W) (forward W) = empty 1 := by
  funext l
  induction l with
  | nil => simp only [sh, forward, inverse, one_mul, empty]
  | cons i l ih =>
    simp only [sh, inverse, forward, sh_neg_left, sh_mul_left, sh_mul_right, ih]
    cases l <;> simp [empty]

/-- The part carrying all the discrepancies at the specified places. -/
def discrepancy (W : ι → R) (A : List ι → R) : List ι → R := sh (inverse W) A

/-- Recover the true coefficients as a sum of transported products
times the discrepancies on the complementary sublists. -/
theorem reconstruction (W : ι → R) (A : List ι → R) :
    sh (forward W) (discrepancy W A) = A := by
  unfold discrepancy
  rw [← sh_assoc, forward_inverse]
  funext l
  exact (sh_empty_left _ _ _).trans (one_mul _)

/-- The discrepancy is uniquely determined by the reconstructed history. -/
theorem uniqueness (W : ι → R) (A E : List ι → R) :
    sh (forward W) E = A ↔ E = discrepancy W A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ reconstruction W A⟩
  rw [← h, discrepancy, ← sh_assoc, inverse_forward]
  funext l
  rw [sh_empty_left, one_mul]

theorem sh_append (f g : List ι → R) (i : ι) (l : List ι) :
    sh f g (l ++ [i]) =
      sh (fun t ↦ f (t ++ [i])) g l + sh f (fun t ↦ g (t ++ [i])) l := by
  induction l generalizing f g with
  | nil => simp only [List.nil_append, sh]
  | cons j l ih =>
    simp only [List.cons_append, sh, ih]
    abel

theorem inverse_append (W : ι → R) (i : ι) (l : List ι) :
    inverse W (l ++ [i]) = -(inverse W l * W i) := by
  induction l with
  | nil => simp only [List.nil_append, inverse, one_mul, mul_one]
  | cons j l ih => simp only [List.cons_append, inverse, ih, neg_mul, mul_neg, mul_assoc]

/-- At the instant of an insertion its discrepancy vanishes, independently
of every earlier operation. -/
theorem at_insertion (W : ι → R) (A : List ι → R) (i : ι)
    (h : ∀ t, A (t ++ [i]) = W i * A t) (l : List ι) :
    discrepancy W A (l ++ [i]) = 0 := by
  simp only [discrepancy, sh_append, inverse_append, h, sh_neg_left, sh_mul_middle,
    neg_add_cancel]

/-- Coefficients generated by passage through one operator. -/
def layer (V W : ι → R) (K : R) : List ι → R :=
  discrepancy V (fun t ↦ K * forward W t)

/-- The one-layer recursion with possibly different incoming and outgoing
transport rules. The incoming coefficients are arbitrary. -/
theorem propagation (V W : ι → R) (K : R) (A : List ι → R) :
    discrepancy V (fun t ↦ K * A t) = sh (layer V W K) (discrepancy W A) := by
  unfold layer
  unfold discrepancy
  rw [sh_assoc]
  simp only [show sh (fun t ↦ K * forward W t) (sh (inverse W) A) =
      fun t ↦ K * A t by
    funext l
    rw [sh_mul_left, ← sh_assoc, forward_inverse, sh_empty_left, one_mul]]

/-- Sum over the possible division of the marked places between two layers. -/
theorem compose (U V W : ι → R) (L K : R) :
    sh (layer U V L) (layer V W K) = layer U W (L * K) := by
  change sh (layer U V L) (discrepancy V fun t ↦ K * forward W t) = _
  rw [← propagation]
  simp only [layer, mul_assoc]

theorem layer_nil (V W : ι → R) (K : R) : layer V W K [] = K := by
  simp only [layer, discrepancy, sh, inverse, forward, mul_one, one_mul]

/-- The earliest insertion gives the outermost commutator. -/
theorem layer_cons (V W : ι → R) (K : R) (i : ι) (l : List ι) :
    layer V W K (i :: l) = layer V W K l * W i - V i * layer V W K l := by
  simp only [layer, discrepancy, sh, inverse, forward, sh_neg_left, sh_mul_left,
    ← mul_assoc K _ (W i), sh_mul_right, sub_eq_add_neg, add_comm]

/-- A layer incurs no discrepancy if its intertwining identity
holds on all insertions. -/
theorem layer_vanishes (V W : ι → R) (K : R)
    (h : ∀ i, K * W i = V i * K) : layer V W K = empty K := by
  funext l
  induction l with
  | nil => exact layer_nil _ _ _
  | cons i l ih =>
    rw [layer_cons, ih]
    cases l <;> simp [empty, h]

end Reliability.Insertions
