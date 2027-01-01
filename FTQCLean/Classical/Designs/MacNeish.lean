/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.LatinSquares
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Factorization.Induction

/-!
# MacNeish's product construction of orthogonal Latin squares

`LatinSquares.HasMOLS n k` says that there are `k` mutually orthogonal Latin squares of order `n`.

* **Products** (`LatinSquares.HasMOLS.mul`). If `L_a` on `α` and `M_a` on `β` are `k` MOLS each,
  the squares `((x, x'), (y, y')) ↦ (L_a x y, M_a x' y')` are `k` MOLS on `α × β`.
* **Prime powers** (`LatinSquares.hasMOLS_prime_pow`). Over `GF(q)` there are `q - 1` MOLS
  (`LatinSquares.exists_complete`).
* **MacNeish's theorem** (`LatinSquares.hasMOLS_two`). For every `n ≢ 2 (mod 4)` there is a pair
  of orthogonal Latin squares of order `n`: factor `n` into prime powers, each of which is `4`,
  `8`, … or odd and at least `3`, so that `q - 1 ≥ 2`. (Euler conjectured that there is none for
  `n ≡ 2 (mod 4)`; this fails for all such `n` except `2` and `6`, by Bose, Shrikhande and
  Parker.)

## References

* H. F. MacNeish, *Euler squares*, Ann. of Math. 23 (1922).
* C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed.,
  Chapman & Hall (2007), §III.3.
-/

open Finset

namespace LatinSquares

/-- There are `k` mutually orthogonal Latin squares of order `n`. -/
def HasMOLS (n k : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (L : Fin k → α → α → α), Fintype.card α = n ∧
    (∀ a, IsLatin (L a)) ∧ ∀ a b, a ≠ b → Orthogonal (L a) (L b)

section Product

variable {α β : Type*}

/-- The product of two squares. -/
def prod (L : α → α → α) (M : β → β → β) : α × β → α × β → α × β :=
  fun x y => (L x.1 y.1, M x.2 y.2)

theorem IsLatin.prod {L : α → α → α} {M : β → β → β} (hL : IsLatin L) (hM : IsLatin M) :
    IsLatin (LatinSquares.prod L M) :=
  ⟨fun x => (hL.1 x.1).prodMap (hM.1 x.2), fun y => (hL.2 y.1).prodMap (hM.2 y.2)⟩

theorem Orthogonal.prod [Finite α] [Finite β] {L L' : α → α → α} {M M' : β → β → β}
    (hL : Orthogonal L L') (hM : Orthogonal M M') :
    Orthogonal (LatinSquares.prod L M) (LatinSquares.prod L' M') := by
  refine Finite.injective_iff_bijective.1 fun p q h => ?_
  obtain ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ := p
  obtain ⟨⟨u, u'⟩, ⟨v, v'⟩⟩ := q
  simp only [LatinSquares.prod, Prod.mk.injEq] at h
  have h1 := hL.1 (a₁ := (x, y)) (a₂ := (u, v)) (Prod.ext h.1.1 h.2.1)
  have h2 := hM.1 (a₁ := (x', y')) (a₂ := (u', v')) (Prod.ext h.1.2 h.2.2)
  simp only [Prod.mk.injEq] at h1 h2
  rw [h1.1, h1.2, h2.1, h2.2]

end Product

/-- **MacNeish's product construction.** -/
theorem HasMOLS.mul {m n k : ℕ} (hm : HasMOLS m k) (hn : HasMOLS n k) : HasMOLS (m * n) k := by
  obtain ⟨α, iα, L, hα, hL, hLo⟩ := hm
  obtain ⟨β, iβ, M, hβ, hM, hMo⟩ := hn
  refine ⟨α × β, inferInstance, fun a => prod (L a) (M a), by rw [Fintype.card_prod, hα, hβ],
    fun a => (hL a).prod (hM a), fun a b hab => (hLo a b hab).prod (hMo a b hab)⟩

theorem HasMOLS.mono {n k k' : ℕ} (h : HasMOLS n k) (hk : k' ≤ k) : HasMOLS n k' := by
  obtain ⟨α, iα, L, hα, hL, hLo⟩ := h
  refine ⟨α, iα, fun a => L (Fin.castLE hk a), hα, fun a => hL _, fun a b hab => hLo _ _ ?_⟩
  exact fun h => hab (Fin.castLE_injective hk h)

/-- Any number of "orthogonal Latin squares" of order `0` or `1`. -/
theorem hasMOLS_zero (k : ℕ) : HasMOLS 0 k :=
  ⟨Empty, inferInstance, fun _ x _ => x, rfl, fun _ => ⟨fun x => x.elim, fun y => y.elim⟩,
    fun _ _ _ => ⟨fun p => p.1.elim, fun p => p.1.elim⟩⟩

theorem hasMOLS_one (k : ℕ) : HasMOLS 1 k := by
  have hb : ∀ f : Unit → Unit, Function.Bijective f :=
    fun f => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨(), Subsingleton.elim _ _⟩⟩
  refine ⟨Unit, inferInstance, fun _ _ _ => (), rfl, fun _ => ⟨fun _ => hb _, fun _ => hb _⟩,
    fun _ _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨((), ()), Subsingleton.elim _ _⟩⟩⟩

/-- **Prime powers:** there are `q - 1` MOLS of order `q = p^e`. -/
theorem hasMOLS_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : HasMOLS (p ^ e) (p ^ e - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  obtain ⟨L, hL, hLo, hc⟩ := exists_complete (GaloisField p e)
  have hc' : Fintype.card {a : GaloisField p e // a ≠ 0} = p ^ e - 1 := by omega
  let eq := (Fintype.equivFinOfCardEq hc').symm
  refine ⟨GaloisField p e, inferInstance, fun a => L (eq a), hcard, fun a => hL _,
    fun a b hab => hLo _ _ fun h => hab (eq.injective h)⟩

theorem mod_four_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) (h : (a * b) % 4 ≠ 2) :
    a % 4 ≠ 2 := by
  intro ha
  have hb : b % 2 = 1 := by
    by_contra hb
    have h2a : 2 ∣ a := by omega
    have h2b : 2 ∣ b := by omega
    have := Nat.dvd_gcd h2a h2b
    rw [hab] at this
    omega
  apply h
  rw [Nat.mul_mod, ha]
  have : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rcases this with h' | h' <;> rw [h']

/-- **MacNeish's theorem:** for every `n ≢ 2 (mod 4)` there are two orthogonal Latin squares of
order `n`. -/
theorem hasMOLS_two (n : ℕ) (hn : n % 4 ≠ 2) : HasMOLS n 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact hasMOLS_zero 2
  | prime_pow p e hp =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa using hasMOLS_one 2
    refine (hasMOLS_prime_pow hp he.ne').mono ?_
    rcases hp.eq_two_or_odd with rfl | hodd
    · -- `e ≥ 2` since `2^1 ≡ 2 (mod 4)`
      have he2 : 2 ≤ e := by
        by_contra h
        have : e = 1 := by omega
        subst this
        exact hn rfl
      have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2
      omega
    · have h3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have : p ≤ p ^ e := Nat.le_self_pow he.ne' p
      omega
  | coprime a b ha hb hab iha ihb =>
    exact (iha (mod_four_of_coprime hab hn)).mul
      (ihb (mod_four_of_coprime hab.symm (by rwa [mul_comm])))

/-- **At most `n - 1` MOLS of order `n ≥ 2`.** -/
theorem HasMOLS.add_one_le {n k : ℕ} (h : HasMOLS n k) (hn : 2 ≤ n) : k + 1 ≤ n := by
  obtain ⟨α, iα, L, hα, hL, hLo⟩ := h
  have := card_add_one_le hL hLo (by omega)
  rwa [Fintype.card_fin, hα] at this

/-- **There is no pair of orthogonal Latin squares of order `2`.** -/
theorem not_hasMOLS_two_two : ¬ HasMOLS 2 2 := fun h => by
  have := h.add_one_le le_rfl
  omega

end LatinSquares
