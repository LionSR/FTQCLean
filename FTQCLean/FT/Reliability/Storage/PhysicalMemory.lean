/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Signs

/-!
# Reversible storage against independent phase errors

Each history of phase flips acts by a permutation in the sign basis. A history
is good if all logical basis vectors are fixed with the same final counter.
The probability bound here concerns this simultaneous event, so the set of
histories may be chosen without knowledge of the logical input.
-/

namespace Reliability.Storage

open Finset

variable {G B I : Type*} {n : ℕ}

/-- The basis permutation for a physical error pattern e. -/
def step (enc dec : B × I ≃ Pattern G × Fin n) (e : Pattern G) (z : B × I) : B × I :=
  dec.symm (flip e (enc z).1, (enc z).2)


variable [Fintype G] [DecidableEq G]

open Classical in
/-- Joint probability of failing to fix all basis vectors with the same label.
The function z gives the current image of every logical basis vector. -/
noncomputable def failure (enc dec : B × I ≃ Pattern G × Fin n) (p : ℝ) :
    ℕ → (B → B × I) → ℝ
  | 0, z => if ∃ j, ∀ b, z b = (b, j) then 0 else 1
  | t + 1, z =>
      ∑ e, productWeight (coin p) e * failure enc dec p t (fun b ↦ step enc dec e (z b))

theorem failure_le_one (enc dec : B × I ≃ Pattern G × Fin n)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) (z : B → B × I) :
    failure enc dec p t z ≤ 1 := by
  induction t generalizing z with
  | zero =>
    rw [failure]
    split <;> norm_num
  | succ t ih =>
    rw [failure]
    refine le_trans (sum_le_sum (g := productWeight (coin p)) (fun e _ ↦ ?_))
      (sum_productWeight (coin_sum p)).le
    exact mul_le_of_le_one_right (productWeight_nonneg (coin_nonneg h0 h1) e) (ih _)

namespace Frame

variable {X : Type*} [Fintype X] (F : Frame G X B)

/-- An error is flagged when the resulting pattern is not the chosen
representative of its class. -/
def bad (_ : X) (y : Pattern G) : Bool := decide (F.base (F.classOf y) ≠ y)

omit [DecidableEq G] in
/-- One unflagged noise step has the same effect on the label for every
logical basis vector. Only the pattern component of the physical state changes. -/
theorem step_good (enc dec : Label X n ≃ X × Fin n) (i : Label X n)
    (b : B) (y : Pattern G) (hy : F.bad (enc i).1 y = false) :
    step (F.arrange enc) (F.arrange dec) (flip (F.base (enc i).1) y) (b, i) =
      (b, dec.symm (F.classOf y, (enc i).2)) := by
  have he : F.base (F.classOf y) = y := by simpa [bad] using hy
  have ht (x : X) : F.print (b, x) = flip (F.word b) (F.base x) := F.translate b x
  rw [step, Equiv.symm_apply_eq]
  change (flip (flip (F.base (enc i).1) y) (F.print (b, (enc i).1)), (enc i).2) =
    (F.print (b, (dec (dec.symm (F.classOf y, (enc i).2))).1),
      (dec (dec.symm (F.classOf y, (enc i).2))).2)
  rw [Equiv.apply_symm_apply, ht, ht, he, flip_left_comm,
    flip_comm (flip _ _) (F.base _), flip_twice]

variable [DecidableEq X] {p θ δ : ℝ} {S : Finset X} {v : Pattern G → ℝ}

theorem failure_le_risk (h0 : 0 ≤ p) (h1 : p ≤ 1) (hv : ∀ y, 0 < v y)
    (hn : ∑ y, v y = 1) (hs : S.Nonempty) (θ : ℝ) (t : ℕ) (i : Label X n) :
    let A := F.allocation h0 h1 hv hn hs
    let enc := F.arrange (order (A.input θ) n)
    let dec := F.arrange (order A.output n)
    failure enc dec p t (fun b ↦ (b, i)) ≤ (A.process θ F.bad n).risk t i := by
  intro A enc dec
  induction t generalizing i with
  | zero =>
    rw [failure, Trial.risk, ite_eq_left (show ∃ j, ∀ b : B, (b, i) = (b, j) from
      ⟨i, fun _ ↦ rfl⟩)]
  | succ t ih =>
    let z := order (A.input θ) n i
    rw [failure, Trial.risk, ← Equiv.sum_comp (flip (F.base z.1))]
    refine sum_le_sum fun y _ ↦ ?_
    change productWeight (coin p) (flip (F.base z.1) y) *
      failure enc dec p t (fun b ↦ step enc dec (flip (F.base z.1) y) (b, i)) ≤
      productWeight (coin p) (flip (F.base z.1) y) *
      (if F.bad z.1 y then 1 else (A.process θ F.bad n).risk t
        ((order A.output n).symm (F.classOf y, z.2)))
    apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg (coin_nonneg h0 h1) _)
    split
    · exact failure_le_one _ _ h0 h1 _ _
    · next hy =>
      have he := fun b ↦ F.step_good (order (A.input θ) n) (order A.output n)
        i b y (Bool.eq_false_iff.mpr hy)
      exact le_trans (le_of_eq (congrArg (failure enc dec p t) (funext he))) (ih _)


/-- The probability that the final basis permutation does not fix all logical
words with a common label. All ingredients other than the phase-flip rate are
a choice of presentation, band, and positive distribution on raw sign strings. -/
theorem stored (h0 : 0 ≤ p) (h1 : p ≤ 1) (hv : ∀ y, 0 < v y)
    (hn : ∑ y, v y = 1) (hs : S.Nonempty) (hθ : 0 < θ) (ht : θ ≤ 1) (hd : 0 ≤ δ)
    (he : ∀ x ∈ S, (∑ y, F.kernel p x y * (if F.bad x y then 1 else 0)) ≤ δ)
    (hJ : 2 * Fintype.card X ≤ n) (t : ℕ) (i : Label X n) (hi : i.val = 0) :
    let A := F.allocation h0 h1 hv hn hs
    let enc := F.arrange (order (A.input θ) n)
    let dec := F.arrange (order A.output n)
    failure enc dec p t (fun b ↦ (b, i)) ≤ t * δ +
      (1 + t * (Fintype.card X : ℝ) ^ θ) * ((A.capacity θ ^ θ)⁻¹) ^ t / (n / 2 : ℝ) ^ θ := by
  intro A _ _
  exact (F.failure_le_risk h0 h1 hv hn hs θ t i).trans
    (A.fractional_moments F.bad hθ ht hd he hJ t i hi)


end Frame

end Reliability.Storage
