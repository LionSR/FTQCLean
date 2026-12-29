/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.SLThreeDistinct

/-!
# Two-sided Cayley families at arbitrarily small fixed spectral ratio

Choose the degree once, then increase the prime. In particular both
sides use a set, with no parallel copies. We bound singular values on
the mean-zero space, so closure of the set under inversion is unnecessary.
The orders of successive groups increase by a factor of at most 512.
-/

open Finset

namespace CayleyFamily

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] {L : ℝ} {a : ι → G}

/-- Inversion of the generating labels gives the adjoint operator. -/
theorem SpectralBound.inverse (h : SpectralBound a L) (hL : 0 ≤ L) :
    SpectralBound (fun i => (a i)⁻¹) L := by
  intro w hw
  let v (g : G) := ∑ i, w (g * (a i)⁻¹)
  have hv : ∑ g, v g = 0 := by
    unfold v
    rw [sum_comm]
    simp only [sum_mul_right_eq,hw,sum_const_zero]
  have he : ∑ g, v g ^ 2 = ∑ g, w g * ∑ i, v (g * a i) := by
    have ht (g : G) : v g ^ 2 = ∑ i, w (g * (a i)⁻¹) * v g := by
      rw [← sum_mul,sq]
    simp_rw [ht,mul_sum]
    rw [sum_comm,sum_comm (s := (univ : Finset G))]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight (a i)) (fun g => w (g * (a i)⁻¹) * v g)]
    simp only [Equiv.coe_mulRight,mul_inv_cancel_right]
  have hs := (sum_mul_sq_le_sq_mul_sq univ w (fun g => ∑ i, v (g * a i))).trans
    (mul_le_mul_of_nonneg_left (h v hv) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← he,sq,← mul_assoc,mul_comm _ L] at hs
  change (∑ g, v g ^ 2) ≤ _
  rcases (sum_nonneg (s := univ) fun g _ => sq_nonneg (v g)).eq_or_lt with he'|ht
  · rw [← he']
    exact mul_nonneg hL (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right hs ht

theorem SpectralBound.toLeft (h : SpectralBound a L) (hL : 0 ≤ L) :
    LeftSpectralBound a L := leftSpectralBound_iff.mpr (h.inverse hL)

theorem SpectralBound.mono (h : SpectralBound a L) {M : ℝ} (he : L ≤ M) :
    SpectralBound a M := fun w hw => (h w hw).trans
  (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ => sq_nonneg _))

/-- Growing groups with a common degree and uniform bounds in both
multiplication directions. The set at each index consists of distinct
group elements. -/
structure FixedDegree (d : ℕ) (c : ℝ) where
  G : ℕ → Type
  [group : ∀ m, Group (G m)]
  [finite : ∀ m, Fintype (G m)]
  [dec : ∀ m, DecidableEq (G m)]
  S : ∀ m, Finset (G m)
  degree : ∀ m, (S m).card = d
  right : ∀ m, SpectralBound (fun i : S m => i.val) ((c * d) ^ 2)
  increasing : StrictMono fun m => Fintype.card (G m)
  jump : ∀ m, Fintype.card (G (m+1)) ≤ 512 * Fintype.card (G m)

attribute [instance] FixedDegree.group FixedDegree.finite FixedDegree.dec

theorem FixedDegree.left {d : ℕ} {c : ℝ} (H : FixedDegree d c) (m : ℕ) :
    LeftSpectralBound (fun i : H.S m => i.val) ((c * d) ^ 2) :=
  (H.right m).toLeft (sq_nonneg _)

end CayleyFamily

open CayleyFamily

namespace SLThree

/-- **Set-valued expanders with bounded jumps.** Every sufficiently
large degree `13^k` works, for any prescribed positive norm ratio.
No spectral hypothesis is required. -/
theorem fixed_degree {c : ℝ} (hc : 0 < c) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, Nonempty (FixedDegree (13^k) c) := by
  classical
  obtain ⟨k₀,h₀,hk⟩ := exists_length (by norm_num) spectral_nonneg spectral_lt hc
  refine ⟨k₀,h₀,fun k h => ?_⟩
  obtain ⟨q,hq,hmono,hjump⟩ := exists_prime_seq
  let p (m : ℕ) := q (m + (13^k + 1))
  have hprime (m) : Fact (p m).Prime := ⟨(hq _).1⟩
  have hp (m) : 13^k < p m :=
    lt_of_lt_of_le (by simp only [id_eq]; omega) (hmono.id_le (m + (13^k + 1)))
  choose S hS hs using fun m => distinct_set (p := p m) (hq _).2 (hp m)
  refine ⟨⟨fun m => Mat (ZMod (p m)),S,hS,fun m => (hs m).mono ?_,
    strictMono_nat_of_lt_succ fun m => ?_,fun m => ?_⟩⟩
  · simpa using hk k h
  · have hlt : p m < p (m+1) := hmono (by omega)
    simpa only [Nat.card_eq_fintype_card] using card_lt_card (p m) hlt
  · have hle : p (m+1) ≤ 2 * p m := by
      unfold p
      rw [show m + 1 + (13^k + 1) = m + (13^k + 1) + 1 by omega]
      exact hjump _
    simpa only [Nat.card_eq_fintype_card] using card_le_mul_card (p m) hle

theorem exists_fixed_degree {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ d ≥ N, Nonempty (FixedDegree d c) := by
  obtain ⟨k,hk,h⟩ := fixed_degree hc
  have ht : k + N < 13 ^ (k + N) := Nat.lt_pow_self (by decide)
  exact ⟨13 ^ (k+N),(Nat.le_add_left _ _).trans ht.le,h _ (Nat.le_add_right _ _)⟩

end SLThree
