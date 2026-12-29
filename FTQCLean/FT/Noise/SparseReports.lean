/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.SharpCount
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.Nat.Log

/-!
# Fixed-length communication of a sparse set of flags

Encode an arbitrary set of reports in a word of `b` bits. For a hard
cap `t` on the number of marks the exact cost is the ceiling logarithm
of the binary Hamming ball volume. Under a local-stochastic law we may
allow a small probability of exceeding this cap. The sharp count tail
gives both a sufficient condition and a converse for arbitrary encoders.
These bounds concern reconstruction of the report itself, without help
from the syndrome. No computational cost is assumed.
-/

open Finset IsLocalStochastic

namespace SparseReports

variable {X : Type*} [Fintype X] [DecidableEq X] {n t b j : ℕ} {q ε : ℝ}

/-- Fixed-length messages. The decoder may return any set on overflow. -/
structure Code (X : Type*) (b : ℕ) where
  send : Finset X → Fin (2 ^ b)
  read : Fin (2 ^ b) → Finset X

/-- Correctness on all inputs of cardinality at most `t`. -/
def Code.Covers (C : Code X b) (t : ℕ) : Prop :=
  ∀ S, S.card ≤ t → C.read (C.send S) = S

/-- Correctness except for mass `ε` under every local-stochastic law. -/
def Code.Reliable (C : Code X b) (q ε : ℝ) : Prop :=
  ∀ w : Finset X → ℝ, IsLocalStochastic w (fun _ => q) →
    ∑ S with C.read (C.send S) ≠ S, w S ≤ ε

/-- Required bits for exact recovery up to a cap. -/
def bits (n t : ℕ) := Nat.clog 2 (hammingBallCard 2 n t)

omit [DecidableEq X] in
theorem card_masks (X : Type*) [Fintype X] (t : ℕ) :
    (univ.filter fun S : Finset X => S.card ≤ t).card =
      hammingBallCard 2 (Fintype.card X) t := by
  classical
  rw [hammingBallCard, card_eq_sum_card_fiberwise (f := Finset.card)
    (t := range (t + 1)) (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
  refine sum_congr rfl fun i hi => ?_
  have he : ((univ.filter fun S : Finset X => S.card ≤ t).filter fun S => S.card = i) =
      univ.powersetCard i := by
    ext S
    simp [mem_powersetCard]
    have := mem_range.mp hi
    omega
  rw [he, card_powersetCard, card_univ]
  simp

omit [Fintype X] [DecidableEq X] in
theorem Code.capacity (C : Code X b) (A : Finset (Finset X))
    (ha : ∀ S ∈ A, C.read (C.send S) = S) : A.card ≤ 2 ^ b := by
  classical
  have hi : Set.InjOn C.send A := fun S hs U hu e =>
    (ha S hs).symm.trans ((congrArg C.read e).trans (ha U hu))
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Exact coding cost for a cap on the number of reports. -/
theorem exists_cover_iff (X : Type*) [Fintype X] (t b : ℕ) :
    (∃ C : Code X b, C.Covers t) ↔ bits (Fintype.card X) t ≤ b := by
  classical
  let A := univ.filter fun S : Finset X => S.card ≤ t
  rw [bits, Nat.clog_le_iff_le_pow (by decide), ← card_masks]
  constructor
  · rintro ⟨C,hc⟩
    exact C.capacity A (fun S hS => hc _ (mem_filter.mp hS).2)
  · intro hb
    have hcard : Fintype.card A ≤ Fintype.card (Fin (2 ^ b)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hb
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    let : Nonempty A := ⟨⟨∅, by simp [A]⟩⟩
    refine ⟨⟨fun S => if h : S ∈ A then e ⟨S,h⟩ else ⟨0, by positivity⟩,
      fun i => (Function.invFun e i).val⟩, ?_⟩
    intro S hS
    have hs : S ∈ A := mem_filter.mpr ⟨mem_univ _,hS⟩
    simp only [dite_eq_left hs, Function.leftInverse_invFun e.injective _]

/-- A useful volume bound with a rational correction to the outer shell.
Only one binomial coefficient is needed, even at very large lengths. -/
theorem volume_mul_le (n t : ℕ) :
    (n + 1 - 2 * t) * hammingBallCard 2 n t ≤ (n + 1 - t) * n.choose t := by
  cases t with
  | zero => simp
  | succ t =>
    have he : (n - t) * hammingBallCard 2 n t ≤ (t + 1) * hammingBallCard 2 n (t + 1) := by
      unfold hammingBallCard
      simp only [show 2 - 1 = 1 by rfl, one_pow, one_mul]
      rw [sum_range_succ' _ (t+1), mul_add]
      refine le_add_right (le_refl _) |>.trans' ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h := mem_range.mp hi
      calc
        _ ≤ n.choose i * (n - i) := by rw [mul_comm]; gcongr; omega
        _ = _ := (Nat.choose_succ_right_eq _ _).symm
        _ ≤ _ := by rw [mul_comm]; gcongr; omega
    rw [hammingBallCard_succ] at he ⊢
    simp only [show 2 - 1 = 1 by rfl, one_pow, one_mul] at he ⊢
    by_cases ht : 2 * (t + 1) ≤ n + 1
    · rw [show n + 1 - 2 * (t+1) = n - t - (t + 1) by omega, Nat.sub_mul,
        show n + 1 - (t+1) = n - t by omega]
      rw [Nat.sub_le_iff_le_add, mul_add]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      simp

theorem choose_le_volume (n t : ℕ) : n.choose t ≤ hammingBallCard 2 n t := by
  unfold hammingBallCard
  simpa using single_le_sum (f := fun i => (2 - 1) ^ i * n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self t))

theorem Code.Covers.reliable {C : Code X b} (hc : C.Covers t) (hj : j ≤ t + 1)
    (he : Count.bound (Fintype.card X) (t + 1) j q ≤ ε) :
    C.Reliable q ε := by
  intro w hw
  refine le_trans ?_ ((Count.tail_le hw hj).trans he)
  exact sum_le_sum_of_subset_of_nonneg (fun S hs => mem_filter.mpr
    ⟨mem_univ _, Nat.lt_of_not_ge (fun h => (mem_filter.mp hs).2 (hc S h))⟩)
      (fun S _ _ => hw.nonneg S)

/-- If the law sometimes draws a uniform `t`-set, at most one such
set per message can be reconstructed. -/
theorem Code.Reliable.mass {C : Code X b} (hc : C.Reliable q ε)
    (ht : t ≤ Fintype.card X) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hl : IsLocalStochastic (Count.spike (X := X) t a) (fun _ => q)) :
    (a - ε) * (Fintype.card X).choose t ≤ a * (2 : ℝ) ^ b := by
  let U := (univ : Finset X).powersetCard t
  let P := fun S => C.read (C.send S) = S
  let N := (Fintype.card X).choose t
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.choose_pos ht
  have hg := C.capacity (U.filter P) (fun _ hs => (mem_filter.mp hs).2)
  have hn' : N ≤ 2 ^ b + (U.filter fun S => ¬ P S).card := by
    have he := card_filter_add_card_filter_not (s := U) P
    have eq : U.card = N := by simp [U,N]
    omega
  have he : ∑ _S ∈ U.filter (fun S => ¬ P S), a / N ≤ ε := by
    refine le_trans ?_ (hc _ hl)
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => hl.nonneg S))
    · intro S hs
      have hs' := (mem_powersetCard.mp (mem_filter.mp hs).1).2
      rw [Count.spike, ite_eq_left hs']
      refine le_add_of_nonneg_right ?_
      split <;> linarith
    · exact fun S hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hn] at he
  have hi : (N : ℝ) ≤ (2 : ℝ) ^ b + (U.filter fun S => ¬ P S).card := by exact_mod_cast hn'
  change (a - ε) * N ≤ _
  linarith only [he, mul_le_mul_of_nonneg_left hi ha]

/-- **Converse for every fixed-length code**, including ones without a
hard cap. The parameter `t` can be chosen after the code is fixed. -/
theorem Code.Reliable.necessary {C : Code X b} (hc : C.Reliable q ε)
    (ht : t ≤ Fintype.card X) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let a := Count.sharp (Fintype.card X) t q
    (a - ε) * (Fintype.card X).choose t ≤ a * (2 : ℝ) ^ b :=
  hc.mass ht (Count.bound_nonneg hq)
    (by simpa [Count.sharp, Count.bound] using Count.minimum ht hq hq' 0 (Nat.zero_le _))
    (Count.sharp_local ht hq hq')

end SparseReports
