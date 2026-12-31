/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Walsh
import FTQCLean.Classical.CharacterSum

/-!
# Readout of repeated control bits

The physical output is an X-basis measurement of every control.
XOR within each check is the reported outcome. The number of raw
outputs per reported syndrome is exactly `2^(A-r)` where `A` is the
number of physical controls. This counts possible labels before
assigning any amplitudes.
-/

open Matrix Finset

noncomputable section

namespace PauliReadout

variable {κ : Type*} [Fintype κ] {a : κ → ℕ}

/-- The product X-basis change on a finite register. -/
def walsh (κ : Type*) [Fintype κ] : Matrix (κ → F2) (κ → F2) ℂ :=
  Matrix.of fun x y => unit (Fintype.card κ) * F2.sign ℂ (x ⬝ᵥ y)

theorem walsh_entry (x y : κ → F2) :
    walsh κ x y = ∏ j, (unit 1 * (-1 : ℂ) ^ (x j * y j).val) := by
  rw [walsh, Matrix.of_apply, sign_prod, prod_mul_distrib, prod_const, card_univ]
  simp [unit]

theorem walsh_unitary [DecidableEq κ] : (walsh κ)ᴴ * walsh κ = 1 := by
  ext x y
  have he (b : κ → F2) : star (walsh κ b x) * walsh κ b y =
      unit (Fintype.card κ) * unit (Fintype.card κ) * (-1 : ℂ) ^ (b ⬝ᵥ (x + y)).val := by
    rw [walsh, Matrix.of_apply, Matrix.of_apply, F2.sign, F2.sign, star_mul, unit_real,
      star_pow, star_neg, star_one, dotProduct_add, F2.neg_one_pow_val_add]
    ring
  have hx : x + y = 0 ↔ x = y := by
    rw [add_eq_zero_iff_eq_neg]
    have hy : -y = y := funext fun j => (eq_neg_of_add_eq_zero_left (F2.add_self (y j))).symm
    rw [hy]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, he, ← mul_sum, F2.sum_neg_one_pow_dotProduct, hx]
  split <;> simp [unit_squared]

/-- XOR all the signs belonging to one row. -/
def parity (a : κ → ℕ) (x : Wires a → F2) : κ → F2 :=
  fun j => ∑ i, x ⟨j, i⟩

theorem parity_dot (x : Wires a → F2) (b : κ → F2) :
    x ⬝ᵥ copies a b = parity a x ⬝ᵥ b := by
  simp only [dotProduct, Wires, Fintype.sum_sigma, parity, sum_mul, copies]

theorem sign_copies (x : Wires a → F2) (b : κ → F2) :
    F2.sign ℂ (x ⬝ᵥ copies a b) = F2.sign ℂ (parity a x ⬝ᵥ b) := by
  rw [F2.sign, parity_dot, F2.sign]

theorem wires_card (a : κ → ℕ) : Fintype.card (Wires a) = ∑ j, a j := by
  simp [Wires, Fintype.card_sigma]

theorem wires_ge (ha : ∀ j, 0 < a j) : Fintype.card κ ≤ Fintype.card (Wires a) :=
  Fintype.card_le_of_injective (fun j => (⟨j, ⟨0, ha j⟩⟩ : Wires a))
    (fun _ _ he => congrArg Sigma.fst he)

omit [Fintype κ] in
theorem parity_add (x y : Wires a → F2) :
    parity a (x + y) = parity a x + parity a y := by
  ext j
  simp [parity, sum_add_distrib]

omit [Fintype κ] in
theorem parity_surjective (ha : ∀ j, 0 < a j) : Function.Surjective (parity a) := by
  intro s
  refine ⟨fun u => if u.2 = ⟨0, ha u.1⟩ then s u.1 else 0, ?_⟩
  funext j
  exact Fintype.sum_ite_eq' (⟨0, ha j⟩ : Fin (a j)) (fun _ => s j)

/-- The fibers are uniformly sized because translating by a
preimage carries the zero fiber to the requested fiber. -/
theorem parity_card [DecidableEq κ] (ha : ∀ j, 0 < a j) (s : κ → F2) :
    #(univ.filter fun x => parity a x = s) = 2 ^ (Fintype.card (Wires a) - Fintype.card κ) := by
  have hu (t : κ → F2) :
      #(univ.filter fun x => parity a x = t) = #(univ.filter fun x => parity a x = s) := by
    obtain ⟨v, hv⟩ := parity_surjective ha (s - t)
    refine card_bij (fun x _ => x + v) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [parity_add, hv, (mem_filter.mp hx).2]; abel⟩
    intro y hy
    have he : parity a (y - v) + parity a v = s := by
      rw [← parity_add, sub_add_cancel, (mem_filter.mp hy).2]
    rw [hv] at he
    refine ⟨y - v, mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel y v⟩
    exact add_right_cancel (he.trans (by abel : s = t + (s - t)))
  have hh := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := parity a)
    (fun _ _ => mem_univ _)
  rw [sum_congr rfl (fun t _ => hu t), sum_const, card_univ, card_univ, Fintype.card_fun,
    Fintype.card_fun, ZMod.card, smul_eq_mul] at hh
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ Fintype.card κ)
  rw [← hh, ← pow_add, Nat.add_sub_of_le (wires_ge ha)]

end PauliReadout
