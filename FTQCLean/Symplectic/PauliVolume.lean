/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Stabilizer.Bounds.Counting
import FTQCLean.Stabilizer.CodeFamilies.EAQECC

/-!
# Pauli volumes on subsets of sites

Restricting the ambient alphabet to the support leaves weights
unchanged. A family of errors covering every syndrome must have
at least as many elements as the quotient by the normalizer.
-/

open Finset Module

namespace Symp

variable {ι : Type*} [Fintype ι]

theorem weight_supportedEquiv [DecidableEq ι] (A : Finset ι)
    (v : (supported (A : Set ι) : Submodule F2 (Symp ι F2))) :
    weight (supportedEquiv A v) = weight v.val := by
  have hm (i : A) : i ∈ support (supportedEquiv A v) ↔ i.val ∈ support v.val := by
    rw [mem_support, mem_support]
    rfl
  refine card_bij (fun i _ => i.val) (fun i hi => (hm i).1 hi)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro i hi
  let j : A := ⟨i, mem_supported_iff.1 v.property hi⟩
  exact ⟨j, (hm j).2 hi, rfl⟩

theorem card_weight_le (e : ℕ) :
    Nat.card {p : Symp ι F2 // weight p ≤ e} = hammingBallCard 4 (Fintype.card ι) e := by
  simpa only [Nat.lt_succ_iff, hammingBallCard, show 4 - 1 = 3 by rfl, mul_comm]
    using card_weight_lt (ι := ι) (e + 1)

/-- All binary errors of radius `e` on a fixed set of sites. -/
theorem card_weight_le_supported (A : Finset ι) (e : ℕ) :
    Nat.card {p : (supported (A : Set ι) : Submodule F2 (Symp ι F2)) // weight p.val ≤ e} =
      hammingBallCard 4 #A e := by
  classical
  rw [← Fintype.card_coe, ← card_weight_le]
  exact Nat.card_congr ((supportedEquiv A).toEquiv.subtypeEquiv (fun p => by
    change weight p.val ≤ e ↔ weight (supportedEquiv A p) ≤ e
    rw [weight_supportedEquiv]))

/-- A covering bound on the number of syndromes. -/
theorem pow_finrank_le_ball_of_cover {U : Submodule F2 (Symp ι F2)}
    {A : Finset ι} {e : ℕ}
    (h : ∀ p, ∃ q ∈ supported (A : Set ι), weight q ≤ e ∧ p - q ∈ dual U) :
    2 ^ finrank F2 U ≤ hammingBallCard 4 #A e := by
  let X := {p : (supported (A : Set ι) : Submodule F2 (Symp ι F2)) // weight p.val ≤ e}
  let f := fun p : X => (dual U).mkQ p.val.val
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨p, rfl⟩ := (dual U).mkQ_surjective y
    obtain ⟨q, hq, hw, hh⟩ := h p
    exact ⟨⟨⟨q, hq⟩, hw⟩, ((Submodule.Quotient.eq _).2 hh).symm⟩
  have hd : finrank F2 (Symp ι F2 ⧸ dual U) = finrank F2 U := by
    have h₁ := (dual U).finrank_quotient_add_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_sum] at h₁
    have h₂ := finrank_add_finrank_dual U
    omega
  have hcard := Nat.card_le_card_of_surjective f hf
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, hd] at hcard
  rw [← card_weight_le_supported]
  exact hcard

end Symp
