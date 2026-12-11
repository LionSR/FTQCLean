/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.NatarajanDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Natarajan's lemma (multiclass Sauer–Shelah)

Let `H` be a class of functions `Fin n → Y`, where `|Y| = k`.  If every set N-shattered by `H`
has size at most `d`, then
`|H| ≤ Φ_K(n, d) = ∑_{i ≤ d} C(n, i) K^i` with `K = k (k - 1)`.

This gives the classical form `|H| ≤ (n + 1)^d k^{2d}`.

The proof is by induction on `n` (Haussler–Long).  Split off the first coordinate and let `T`
be the set of tails.  For each ordered pair of distinct labels `(a, b)`, let `H_{ab}` be the
tails `g` such that both `a :: g` and `b :: g` lie in `H`.  Then
* `|H| ≤ |T| + ∑_{a ≠ b} |H_{ab}|` (a tail with `ℓ` extensions has `ℓ (ℓ - 1) ≥ ℓ - 1` such
  pairs);
* `T` N-shatters no set of size `> d`, and `H_{ab}` none of size `≥ d`.  If `H_{ab}` shattered
  `S`, then `H` would shatter `S` together with the first coordinate, witnessed by `a` and `b`;
* Pascal's rule gives `Φ(n, d) + K Φ(n, d - 1) = Φ(n + 1, d)`.
-/

open Finset

namespace Natarajan

/-- The Natarajan–Sauer bound `∑_{i ≤ d} C(n, i) K^i`. -/
def Φ (K n d : ℕ) : ℕ := ∑ i ∈ range (d + 1), n.choose i * K ^ i

theorem Φ_zero_right (K n : ℕ) : Φ K n 0 = 1 := by simp [Φ]

theorem Φ_succ (K n d : ℕ) : Φ K (n + 1) (d + 1) = Φ K n (d + 1) + K * Φ K n d := by
  unfold Φ
  rw [sum_range_succ' _ (d + 1), sum_range_succ' (fun i => n.choose i * K ^ i) (d + 1), mul_sum]
  simp only [Nat.choose_zero_right, pow_zero]
  have : ∀ i ∈ range (d + 1), (n + 1).choose (i + 1) * K ^ (i + 1) =
      n.choose (i + 1) * K ^ (i + 1) + K * (n.choose i * K ^ i) := fun i _ => by
    rw [Nat.choose_succ_succ']; ring
  rw [sum_congr rfl this, sum_add_distrib]
  ring

variable {Y : Type*} [DecidableEq Y] [Fintype Y]

omit [Fintype Y] in
/-- N-shattering by the tails lifts to N-shattering by the class. -/
theorem lift_tail {n : ℕ} {H : Finset (Fin (n + 1) → Y)} {S : Finset (Fin n)}
    (h : NShatters ((H.image Fin.tail : Finset (Fin n → Y)) : Set (Fin n → Y)) S) :
    NShatters (H : Set (Fin (n + 1) → Y)) (S.map (Fin.succEmb n)) := by
  classical
  obtain ⟨f₀, f₁, hne, hT⟩ := h
  obtain ⟨g₀, hg₀, -⟩ := hT ∅ (empty_subset _)
  obtain ⟨h₀, -, -⟩ := mem_image.1 hg₀
  refine ⟨Fin.cons (h₀ 0) f₀, Fin.cons (h₀ 0) f₁, ?_, fun T' hT' => ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
    simpa using hne j hj
  · obtain ⟨g, hg, hg0, hg1⟩ := hT (S.filter fun j => Fin.succ j ∈ T') (filter_subset _ _)
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
    refine ⟨h, hh, fun x hx => ?_, fun x hx hxT => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 (hT' hx)
      have := hg0 j (mem_filter.2 ⟨hj, hx⟩)
      simpa [Fin.tail] using this
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      have := hg1 j hj fun hm => hxT (mem_filter.1 hm).2
      simpa [Fin.tail] using this

omit [Fintype Y] in
/-- If the tails extendable by both `a` and `b` N-shatter `S`, then `H` N-shatters `S` together
with the first coordinate. -/
theorem lift_pair {n : ℕ} {H : Finset (Fin (n + 1) → Y)} {a b : Y} (hab : a ≠ b)
    {S : Finset (Fin n)}
    (h : NShatters (((H.image Fin.tail).filter fun g => Fin.cons a g ∈ H ∧ Fin.cons b g ∈ H :
      Finset (Fin n → Y)) : Set (Fin n → Y)) S) :
    NShatters (H : Set (Fin (n + 1) → Y)) (Finset.cons 0 (S.map (Fin.succEmb n))
      (by simp [Fin.succ_ne_zero])) := by
  classical
  obtain ⟨f₀, f₁, hne, hT⟩ := h
  refine ⟨Fin.cons a f₀, Fin.cons b f₁, ?_, fun T' hT' => ?_⟩
  · intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · simpa using hab
    · obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      simpa using hne j hj
  · obtain ⟨g, hg, hg0, hg1⟩ := hT (S.filter fun j => Fin.succ j ∈ T') (filter_subset _ _)
    obtain ⟨-, hga, hgb⟩ := mem_filter.1 hg
    by_cases h0 : (0 : Fin (n + 1)) ∈ T'
    · refine ⟨Fin.cons a g, hga, fun x hx => ?_, fun x hx hxT => ?_⟩
      · refine Fin.cases (by simp) (fun j hj => ?_) x hx
        have hjS : j ∈ S := by
          obtain ⟨j', hj', he⟩ := mem_map.1 ((mem_cons.1 (hT' hj)).resolve_left
            (Fin.succ_ne_zero j))
          have he' : j' = j := Fin.succ_injective _ he
          exact he' ▸ hj'
        simpa using hg0 j (mem_filter.2 ⟨hjS, hj⟩)
      · refine Fin.cases (fun _ h => absurd h0 h) (fun j hj hjT => ?_) x hx hxT
        obtain ⟨j', hj', he⟩ := mem_map.1 ((mem_cons.1 hj).resolve_left (Fin.succ_ne_zero j))
        have he' : j' = j := Fin.succ_injective _ he
        subst he'
        simpa using hg1 j' hj' fun hm => hjT (mem_filter.1 hm).2
    · refine ⟨Fin.cons b g, hgb, fun x hx => ?_, fun x hx hxT => ?_⟩
      · refine Fin.cases (fun h => absurd h h0) (fun j hj => ?_) x hx
        have hjS : j ∈ S := by
          obtain ⟨j', hj', he⟩ := mem_map.1 ((mem_cons.1 (hT' hj)).resolve_left
            (Fin.succ_ne_zero j))
          have he' : j' = j := Fin.succ_injective _ he
          exact he' ▸ hj'
        simpa using hg0 j (mem_filter.2 ⟨hjS, hj⟩)
      · refine Fin.cases (fun _ _ => by simp) (fun j hj hjT => ?_) x hx hxT
        obtain ⟨j', hj', he⟩ := mem_map.1 ((mem_cons.1 hj).resolve_left (Fin.succ_ne_zero j))
        have he' : j' = j := Fin.succ_injective _ he
        subst he'
        simpa using hg1 j' hj' fun hm => hjT (mem_filter.1 hm).2

/-- The counting step: `|H| ≤ |T| + ∑_{a ≠ b} |H_{ab}|`. -/
theorem card_le_tails_add_pairs {n : ℕ} (H : Finset (Fin (n + 1) → Y)) :
    H.card ≤ (H.image Fin.tail).card + ∑ p ∈ (univ : Finset Y).offDiag,
      ((H.image Fin.tail).filter fun g => Fin.cons p.1 g ∈ H ∧ Fin.cons p.2 g ∈ H).card := by
  classical
  set T := H.image Fin.tail
  set L : (Fin n → Y) → Finset Y := fun g => univ.filter fun y => Fin.cons y g ∈ H
  -- `|H| = ∑_g |L g|`
  have h1 : H.card = ∑ g ∈ T, (L g).card := by
    rw [card_eq_sum_card_fiberwise (f := Fin.tail) (t := T) fun h hh => mem_image_of_mem _ hh]
    refine sum_congr rfl fun g _ => ?_
    refine card_bij (fun h _ => h 0) (fun h hh => ?_) (fun h₁ hh₁ h₂ hh₂ he => ?_)
      (fun y hy => ⟨Fin.cons y g, ?_, by simp⟩)
    · obtain ⟨hh, rfl⟩ := mem_filter.1 hh
      simpa [L, Fin.cons_self_tail] using hh
    · obtain ⟨-, e₁⟩ := mem_filter.1 hh₁
      obtain ⟨-, e₂⟩ := mem_filter.1 hh₂
      rw [← Fin.cons_self_tail h₁, ← Fin.cons_self_tail h₂, e₁, e₂, he]
    · exact mem_filter.2 ⟨(mem_filter.1 hy).2, by simp⟩
  -- `∑_{a ≠ b} |H_{ab}| = ∑_g |L g|(|L g| - 1)`
  have h2 : ∑ p ∈ (univ : Finset Y).offDiag,
      (T.filter fun g => Fin.cons p.1 g ∈ H ∧ Fin.cons p.2 g ∈ H).card =
      ∑ g ∈ T, (L g).offDiag.card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_filter]
    congr 1
    ext p
    simp only [L, mem_filter, mem_offDiag, mem_univ, true_and]
    tauto
  rw [h1, h2, card_eq_sum_ones T, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  rw [offDiag_card]
  generalize (L g).card = ℓ
  rcases ℓ with _ | ℓ
  · simp
  · have : (ℓ + 1) * (ℓ + 1) = ℓ * ℓ + 2 * ℓ + 1 := by ring
    rw [this]
    omega

omit [DecidableEq Y] in
/-- **Natarajan's lemma.**  A class of functions `Fin n → Y` whose N-shattered sets all have
size at most `d` has at most `∑_{i ≤ d} C(n,i) (k(k-1))^i` members, where `k = |Y|`. -/
theorem card_le_Φ : ∀ (n d : ℕ) (H : Finset (Fin n → Y)),
    (∀ S, NShatters (H : Set (Fin n → Y)) S → S.card ≤ d) →
      H.card ≤ Φ (Fintype.card Y * (Fintype.card Y - 1)) n d
  | 0, d, H, _ => by
    refine (card_le_univ H).trans ?_
    rw [Fintype.card_unique]
    unfold Φ
    rw [sum_range_succ']
    simp
  | n + 1, d, H, hd => by
    classical
    set K := Fintype.card Y * (Fintype.card Y - 1)
    set T := H.image Fin.tail
    have hT : ∀ S, NShatters (T : Set (Fin n → Y)) S → S.card ≤ d := fun S hS =>
      (card_map _).symm.le.trans (hd _ (lift_tail hS))
    have hpair : ∀ p ∈ (univ : Finset Y).offDiag, ∀ S,
        NShatters (((T.filter fun g => Fin.cons p.1 g ∈ H ∧ Fin.cons p.2 g ∈ H :
          Finset (Fin n → Y))) : Set (Fin n → Y)) S → S.card + 1 ≤ d := by
      intro p hp S hS
      have := hd _ (lift_pair (mem_offDiag.1 hp).2.2 hS)
      rwa [card_cons, card_map] at this
    refine (card_le_tails_add_pairs H).trans ?_
    cases d with
    | zero =>
      -- every pair class is empty
      have h0 : ∀ p ∈ (univ : Finset Y).offDiag,
          (T.filter fun g => Fin.cons p.1 g ∈ H ∧ Fin.cons p.2 g ∈ H).card = 0 := by
        intro p hp
        rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
        rintro ⟨g, hg⟩
        have := hpair p hp ∅ ⟨g, g, by simp, fun T' hT' => ⟨g, hg, by
          intro x hx; exact absurd (hT' hx) (notMem_empty x), by simp⟩⟩
        simp at this
      rw [sum_eq_zero h0, add_zero, Φ_zero_right]
      have := card_le_Φ n 0 T hT
      rwa [Φ_zero_right] at this
    | succ d =>
      rw [Φ_succ]
      refine add_le_add (card_le_Φ n (d + 1) T hT) ?_
      calc ∑ p ∈ (univ : Finset Y).offDiag,
            (T.filter fun g => Fin.cons p.1 g ∈ H ∧ Fin.cons p.2 g ∈ H).card
          ≤ ∑ _p ∈ (univ : Finset Y).offDiag, Φ K n d :=
            sum_le_sum fun p hp => card_le_Φ n d _ fun S hS => by
              have := hpair p hp S hS; omega
        _ = K * Φ K n d := by
            rw [sum_const, offDiag_card, card_univ, nsmul_eq_mul, Nat.cast_id]
            congr 1
            simp only [K, Nat.mul_sub_one]

end Natarajan
