/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.Binary.F2

/-!
# Character sums over binary groups

A homomorphism `φ` from a finite group to `F2` gives the character `g ↦ (-1) ^ φ g`. Its sum
is the order of the group if `φ = 0`; otherwise a shift by an element with `φ = 1` changes the
sign of the sum, which is therefore zero.

* `F2.sum_neg_one_pow_hom`: the sum for a homomorphism `φ`.
* `F2.sum_neg_one_pow_dotProduct`: the sum over all words, `∑_b (-1)^{b · v} = 2^n [v = 0]`.
* `LinearCode.sum_neg_one_pow_dotProduct`: the sum over a linear code (Gottesman, eq. (5.11)).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 5.1.2.
-/

namespace F2

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The character sum of a homomorphism to `F2`: the order of the group if the homomorphism is
zero, and zero otherwise. -/
theorem sum_neg_one_pow_hom {G : Type*} [AddGroup G] [Fintype G] (φ : G →+ F2)
    [Decidable (φ = 0)] :
    ∑ g, (-1 : R) ^ (φ g).val = if φ = 0 then (Fintype.card G : R) else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
      by_contra! h0
      exact h (AddMonoidHom.ext h0)
    refine CharZero.eq_neg_self_iff.1 ?_
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addRight g₀) _ _ fun g => ?_
    rw [Equiv.coe_addRight, map_add, neg_one_pow_val_add, eq_one_of_ne_zero hg₀,
      show (1 : F2).val = 1 from rfl, pow_one, mul_neg_one, neg_neg]

/-- The character sum over all words: `∑_b (-1)^{b · v}` is `2^n` if `v = 0` and `0`
otherwise. -/
theorem sum_neg_one_pow_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F2) :
    ∑ b : ι → F2, (-1 : R) ^ (b ⬝ᵥ v).val = if v = 0 then (2 : R) ^ Fintype.card ι else 0 := by
  classical
  let φ : (ι → F2) →+ F2 := ⟨⟨(· ⬝ᵥ v), zero_dotProduct v⟩, fun a b => add_dotProduct a b v⟩
  have hφ : φ = 0 ↔ v = 0 :=
    ⟨fun h => funext fun i => by simpa [φ] using DFunLike.congr_fun h (Pi.single i 1),
      fun h => AddMonoidHom.ext fun b => by simp [φ, h]⟩
  have h := sum_neg_one_pow_hom (R := R) φ
  simp only [hφ, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- The signs `(-1)^{w · g}` over all words `g` add up to `2^n` if `w = 0` and to `0`
otherwise. -/
theorem sum_sign_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → F2) :
    ∑ g : ι → F2, sign R (w ⬝ᵥ g) = if w = 0 then (2 : R) ^ Fintype.card ι else 0 := by
  simp_rw [dotProduct_comm w]
  exact sum_neg_one_pow_dotProduct w

end F2

/-- **The character sum over a linear code** (Gottesman, eq. (5.11)): `∑_{v ∈ D} (-1)^{v · w}` is
`|D|` if `w ∈ D⊥` and `0` otherwise. -/
theorem LinearCode.sum_neg_one_pow_dotProduct {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : LinearCode F2 ι) [DecidablePred (· ∈ D)]
    (w : ι → F2) [Decidable (w ∈ D.dual)] :
    ∑ v with v ∈ D, (-1 : R) ^ (v ⬝ᵥ w).val = if w ∈ D.dual then (Nat.card D : R) else 0 := by
  classical
  let φ : D →+ F2 :=
    ⟨⟨fun v => (v : ι → F2) ⬝ᵥ w, zero_dotProduct w⟩, fun a b => add_dotProduct _ _ w⟩
  have hφ : φ = 0 ↔ w ∈ D.dual :=
    ⟨fun h => LinearCode.mem_dual.2 fun v hv => DFunLike.congr_fun h ⟨v, hv⟩,
      fun h => AddMonoidHom.ext fun v => LinearCode.mem_dual.1 h v v.property⟩
  have h := F2.sum_neg_one_pow_hom (R := R) φ
  simp only [hφ, ← Nat.card_eq_fintype_card] at h
  rw [← h, Finset.sum_subtype (p := (· ∈ D)) _ (by simp)]
  rfl
