/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.ErasureClusters

/-!
# Sparse quantum codes under unflagged faults

Only a connected set of exactly d qubits needs to be tested. If every
such set contains fewer than half faults, then the union of any two
admissible fault supports is a correctable erasure. This pair condition
is what allows a common decoder without revealing the support.

We use the fractional Peierls count of Fawzi, Grospellier and Leverrier
(arXiv:1808.03821) in the repository's bad-family formalism. Restricting
the witnesses to a single size avoids a geometric tail.
-/

open Finset SimpleGraph BadFamily

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {w l d : ℕ}

/-- All operators supported on sets avoiding F are jointly correctable. -/
def CorrectsAvoiding (S : StabCode ι) (F : BadFamily ι) : Prop :=
  ∀ E G, F.Avoiding E → F.Avoiding G → S.CorrectsErasure (E ∪ G)

/-- Exact-size witnesses, including the combinatorial prefactor.
The family is chosen independently of the noise rate. -/
theorem HasBoundedChecks.exists_avoiding (h : S.HasBoundedChecks w l)
    (hS : S.DistGE d) (hd : 1 ≤ d) :
    ∃ F : BadFamily ι, S.CorrectsAvoiding F ∧
      (∀ A ∈ F, A.card = (d + 1) / 2) ∧
      d * F.card ≤ Fintype.card ι * (Real.exp 1 * (l * ((w - 1 : ℕ) : ℝ))) ^ (d - 1) *
        (d.choose ((d + 1) / 2) : ℝ) ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → q ≤ 1 → p ≤ q ^ 2 →
        (d : ℝ) * F.enumerator (fun _ => p) ≤
          Fintype.card ι * (Real.exp 1 * (l * ((w - 1 : ℕ) : ℝ))) ^ (d - 1) * (2 * q) ^ d := by
  classical
  obtain ⟨α, _, g, hg, hr, hc⟩ := h
  let G := checkGraph g
  let 𝒞 := univ.filter fun C : Finset ι => C.card = d ∧ G.IsConnectedFinset C
  let F := kFracBad 2 𝒞
  have hs (C : Finset ι) (hC : C ∈ 𝒞) : C.card = d := (mem_filter.mp hC).2.1
  have he (C : Finset ι) (hC : C ∈ 𝒞) : fracShare 2 C.card = (d + 1) / 2 := by
    rw [hs C hC, fracShare]
    omega
  have hcount := G.mul_card_connectedFinset_le (checkGraph_degree hr hc) d
  rw [Nat.cast_mul] at hcount
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro E H hE hH
    apply hg.correctsErasure_of_no_cluster hS hd
    intro C hC hcard hcon
    have hm : C ∈ 𝒞 := mem_filter.mpr ⟨mem_univ _, hcard, hcon⟩
    have hl (A : Finset ι) (ha : F.Avoiding A) : 2 * (C ∩ A).card < C.card :=
      lt_of_not_ge fun hn => (not_avoiding_kFracBad_iff (by decide : 1 ≤ 2) 𝒞 A).mpr
        ⟨C, hm, hn⟩ ha
    have hk : C.card ≤ (C ∩ E).card + (C ∩ H).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      rw [← inter_union_distrib_left]
      exact subset_inter Subset.rfl hC
    have := hl E hE
    have := hl H hH
    omega
  · intro A hA
    obtain ⟨C, hC, hh⟩ := mem_biUnion.mp hA
    exact (mem_powersetCard.mp hh).2.trans (he C hC)
  · have hcard : F.card ≤ 𝒞.card * d.choose ((d + 1) / 2) := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun C hC => ?_
      rw [card_powersetCard, he C hC, hs C hC]
    have ht : (F.card : ℝ) ≤ (𝒞.card : ℝ) * d.choose ((d + 1) / 2) := by exact_mod_cast hcard
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
  intro p q hp hq hq' hpq
  have hl : F.enumerator (fun _ => p) ≤ 𝒞.card * (2 * q) ^ d := by
    refine (enumerator_biUnion_le 𝒞 _ (fun _ => hp)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun C hC => ?_
    exact (enumerator_powersetCard_fracShare_le (by decide : 1 ≤ 2) C hp hq hq' hpq).trans_eq
      (by rw [hs C hC])
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcount (by positivity)

/-- A length times exponential bound suitable for code families. -/
theorem HasBoundedChecks.exists_avoiding_pow (h : S.HasBoundedChecks w l)
    (hS : S.DistGE d) (hd : 1 ≤ d) {p q z : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hpq : p ≤ q ^ 2) (hz : 2 * q ≤ z)
    (hz' : Real.exp 1 * (l * ((w - 1 : ℕ) : ℝ)) * (2 * q) ≤ z) :
    ∃ F : BadFamily ι, S.CorrectsAvoiding F ∧
      F.enumerator (fun _ => p) ≤ Fintype.card ι * z ^ d := by
  obtain ⟨F, he, _, _, hm⟩ := h.exists_avoiding hS hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  refine ⟨F, he, (le_mul_of_one_le_left (F.enumerator_nonneg (fun _ => hp))
    (by exact_mod_cast hd : (1 : ℝ) ≤ ↑(t + 1 : ℕ))).trans ((hm p q hp hq hq' hpq).trans ?_)⟩
  rw [Nat.succ_sub_one, pow_succ (2 * q), pow_succ z, mul_assoc, ← mul_assoc (_ ^ t), ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hz' t) hz (by positivity)
      (pow_nonneg ((show 0 ≤ 2 * q by positivity).trans hz) _)) (by positivity)

end StabCode
