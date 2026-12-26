/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Kloosterman's fourth-moment bound for exponential sums

For a finite commutative ring `A`, a primitive additive character `ψ : A → ℂ` and a finite set
`T ⊆ A`, put `S(c) = ∑_{r ∈ T} ψ (c r)`. Orthogonality of `ψ` gives the fourth-moment identity
`∑_c |S(c)|⁴ = #A · E(T)`, where `E(T)` is the additive energy of `T` (the number of solutions
of `r₁ + r₂ = r₃ + r₄` in `T`). If a set `H` of units preserves `T`, then `S` is constant on
the orbits `c H`, so for a unit `c` the single value `|S(c)|⁴` occurs `#H` times in the fourth
moment: `#H · |S(c)|⁴ ≤ #A · E(T)`.

This is Kloosterman's argument (Acta Math. 49 (1926), 407–464), which gives the elementary bound
`|K(a, b)| ≤ 3^{1/4} q^{3/4}` for the Kloosterman sum `K(a, b) = ∑_{x ≠ 0} ψ (a x + b x⁻¹)`
over a field with `q` elements, and the same bound for sums over a norm torus
`{x : x σ(x) = n}`. No input from algebraic geometry (Weil's bound) is used. These sums are the
local factors of the exponential sums in the counting argument for the norm equation
`|u|² + |t|² = 2^k` over `ℤ[ω]` (Gottesman, Theorem 15.2 (i); see
`docs/paper-gaps/thm15_2_clause_i.tex`).

## Main definitions

* `Kloosterman.expSum ψ T c`: the sum `∑_{r ∈ T} ψ (c r)`.
* `Kloosterman.kloosterman ψ a b`: the Kloosterman sum over a finite field.
* `Kloosterman.normTorus σ n`: the set `{x : x σ(x) = n}` for a ring endomorphism `σ`.

## Main statements

* `Kloosterman.sum_norm_expSum_pow_four`: the fourth-moment identity.
* `Kloosterman.card_mul_norm_expSum_pow_four_le`: the orbit bound.
* `Kloosterman.addEnergy_le_three_mul_card_sq`: `E(T) ≤ 3 #T²` when a nonzero sum of two
  elements of `T` determines the pair.
* `Kloosterman.norm_kloosterman_pow_four_le`: `|K(a, b)|⁴ ≤ 3 q² (q - 1)` for `a b ≠ 0`.
* `Kloosterman.norm_expSum_normTorus_pow_four_le`: `|∑_{x σ(x) = n} ψ (c x)|⁴ ≤ 3 #L · #H`
  for `n, c ≠ 0`, where `H` is the norm-one torus.
-/

open Finset

namespace Kloosterman

section Ring

variable {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]

/-- The exponential sum `∑_{r ∈ T} ψ (c r)` of an additive character over a finite set. -/
def expSum (ψ : AddChar A ℂ) (T : Finset A) (c : A) : ℂ :=
  ∑ r ∈ T, ψ (c * r)

omit [Fintype A] [DecidableEq A] in
theorem norm_expSum_le [Finite A] (ψ : AddChar A ℂ) (T : Finset A) (c : A) :
    ‖expSum ψ T c‖ ≤ T.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply]

omit [Fintype A] [DecidableEq A] in
theorem expSum_sq (ψ : AddChar A ℂ) (T : Finset A) (c : A) :
    expSum ψ T c ^ 2 = ∑ p ∈ T ×ˢ T, ψ (c * (p.1 + p.2)) := by
  rw [expSum, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_add, AddChar.map_add_eq_mul]

/-- **Fourth-moment identity**: `∑_c |S(c)|⁴ = #A · E(T)` for a primitive character. -/
theorem sum_norm_expSum_pow_four {ψ : AddChar A ℂ} (hψ : ψ.IsPrimitive) (T : Finset A) :
    ∑ c, ‖expSum ψ T c‖ ^ 4 = (Fintype.card A : ℝ) * (T.addEnergy T : ℝ) := by
  have key : ∀ c, ((‖expSum ψ T c‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ (T ×ˢ T) ×ˢ (T ×ˢ T), ψ (c * ((x.1.1 + x.1.2) - (x.2.1 + x.2.2))) := by
    intro c
    have h4 : ‖expSum ψ T c‖ ^ 4 = ‖expSum ψ T c ^ 2‖ ^ 2 := by rw [norm_pow]; ring
    rw [h4, Complex.ofReal_pow, ← Complex.mul_conj', expSum_sq, map_sum, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hsum : ∀ b : A, ∑ c : A, ψ (c * b) = if b = 0 then (Fintype.card A : ℂ) else 0 :=
    fun b => (AddChar.sum_mulShift b hψ).trans (by split_ifs <;> simp)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun c _ => key c, Finset.sum_comm,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [hsum, sub_eq_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.addEnergy_eq_card_filter, mul_comm]

omit [Fintype A] [DecidableEq A] in
/-- Multiplying the frequency by a unit that preserves `T` does not change the sum. -/
theorem expSum_mul_of_mem {ψ : AddChar A ℂ} {T : Finset A} {h : A} (hh : IsUnit h)
    (hT : ∀ r ∈ T, h * r ∈ T) (c : A) : expSum ψ T (c * h) = expSum ψ T c := by
  classical
  have hinj : Set.InjOn (h * ·) T := fun x _ y _ hxy => hh.mul_left_cancel hxy
  have himage : T.image (h * ·) = T :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hT)
      (by rw [Finset.card_image_of_injOn hinj])
  unfold expSum
  conv_rhs => rw [← himage]
  rw [Finset.sum_image hinj]
  simp only [mul_assoc]

/-- **Kloosterman's orbit bound**: if every element of `H` is a unit preserving `T`, then for a
unit `c` the value `|S(c)|⁴` is at most `#A · E(T) / #H`. -/
theorem card_mul_norm_expSum_pow_four_le {ψ : AddChar A ℂ} (hψ : ψ.IsPrimitive)
    {T H : Finset A} (hH : ∀ h ∈ H, IsUnit h ∧ ∀ r ∈ T, h * r ∈ T) {c : A} (hc : IsUnit c) :
    (H.card : ℝ) * ‖expSum ψ T c‖ ^ 4 ≤ Fintype.card A * (T.addEnergy T : ℝ) := by
  rw [← sum_norm_expSum_pow_four hψ T]
  have hinj : Set.InjOn (c * ·) H := fun x _ y _ hxy => hc.mul_left_cancel hxy
  calc (H.card : ℝ) * ‖expSum ψ T c‖ ^ 4 = ∑ h ∈ H, ‖expSum ψ T (c * h)‖ ^ 4 := by
        rw [Finset.sum_congr rfl fun h hh => by
          rw [expSum_mul_of_mem (hH h hh).1 (hH h hh).2], Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ H.image (c * ·), ‖expSum ψ T x‖ ^ 4 :=
        (Finset.sum_image (f := fun x => ‖expSum ψ T x‖ ^ 4) hinj).symm
    _ ≤ ∑ x, ‖expSum ψ T x‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

end Ring

/-- **Energy bound**: if a nonzero sum `a + b` of two elements of `T` determines the unordered
pair `{a, b}`, then `E(T) ≤ 3 #T²`. The pairs with nonzero sum contribute at most `2 #T²` and
the pairs `(a, -a), (c, -c)` at most `#T²`. -/
theorem addEnergy_le_three_mul_card_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset G)
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a + b = c + d → a + b ≠ 0 →
      (c = a ∧ d = b) ∨ (c = b ∧ d = a)) :
    T.addEnergy T ≤ 3 * T.card ^ 2 := by
  rw [Finset.addEnergy_eq_card_filter]
  set P := T ×ˢ T with hP
  have hsub : {x ∈ P ×ˢ P | x.1.1 + x.1.2 = x.2.1 + x.2.2} ⊆
      (P.image fun p => (p, p)) ∪ (P.image fun p => (p, p.swap)) ∪
        (P.image fun p => ((p.1, -p.1), (p.2, -p.2))) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, hP] at hx
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, hs⟩ := hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Prod.exists,
      Prod.mk.injEq, Prod.swap_prod_mk, hP]
    by_cases h0 : a + b = 0
    · right
      exact ⟨a, c, ⟨ha, hc⟩, ⟨rfl, (eq_neg_of_add_eq_zero_right h0).symm⟩, rfl,
        (eq_neg_of_add_eq_zero_right (hs ▸ h0)).symm⟩
    · rcases hT a ha b hb c hc d hd hs h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨c, d, ⟨hc, hd⟩, ⟨rfl, rfl⟩, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨d, c, ⟨hd, hc⟩, ⟨rfl, rfl⟩, rfl, rfl⟩)
  calc #{x ∈ P ×ˢ P | x.1.1 + x.1.2 = x.2.1 + x.2.2}
      ≤ #((P.image fun p => (p, p)) ∪ (P.image fun p => (p, p.swap)) ∪
          (P.image fun p => ((p.1, -p.1), (p.2, -p.2)))) := Finset.card_le_card hsub
    _ ≤ #P + #P + #P := by
        refine (Finset.card_union_le _ _).trans (add_le_add ?_ Finset.card_image_le)
        exact (Finset.card_union_le _ _).trans
          (add_le_add Finset.card_image_le Finset.card_image_le)
    _ = 3 * T.card ^ 2 := by rw [hP, Finset.card_product]; ring

section Field

variable {F : Type*} [Field F]

/-- Two pairs with the same sum and the same product agree up to order. -/
theorem eq_or_eq_of_add_eq_of_mul_eq {x₁ x₂ x₃ x₄ : F} (hs : x₁ + x₂ = x₃ + x₄)
    (hp : x₁ * x₂ = x₃ * x₄) : (x₃ = x₁ ∧ x₄ = x₂) ∨ (x₃ = x₂ ∧ x₄ = x₁) := by
  have h : (x₃ - x₁) * (x₃ - x₂) = 0 := by linear_combination (-x₃) * hs + hp
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl ⟨by linear_combination h, by linear_combination -hs - h⟩
  · exact Or.inr ⟨by linear_combination h, by linear_combination -hs - h⟩

/-- Nonzero elements with the same nonzero sum and the same sum of inverses have the same
product. -/
theorem mul_eq_mul_of_add_eq_of_inv_add_eq {x₁ x₂ x₃ x₄ : F} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0)
    (h₃ : x₃ ≠ 0) (h₄ : x₄ ≠ 0) (hs : x₁ + x₂ = x₃ + x₄) (hi : x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹)
    (h0 : x₁ + x₂ ≠ 0) : x₁ * x₂ = x₃ * x₄ := by
  have e₁ : x₁⁻¹ + x₂⁻¹ = (x₁ + x₂) / (x₁ * x₂) := by field_simp; ring
  have e₂ : x₃⁻¹ + x₄⁻¹ = (x₃ + x₄) / (x₃ * x₄) := by field_simp; ring
  rw [e₁, e₂, ← hs, div_eq_div_iff (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₄)] at hi
  exact (mul_left_cancel₀ h0 hi).symm

end Field

section Kloosterman

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The **Kloosterman sum** `K(ψ; a, b) = ∑_{x ∈ F^×} ψ (a x + b x⁻¹)`. -/
def kloosterman (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, ψ (a * x + b * ↑x⁻¹)

/-- The character `(x, y) ↦ ψ (x + y)` of the ring `F × F`. -/
def pairChar (ψ : AddChar F ℂ) : AddChar (F × F) ℂ where
  toFun z := ψ (z.1 + z.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    ring

omit [Fintype F] [DecidableEq F] in
theorem pairChar_apply (ψ : AddChar F ℂ) (z : F × F) : pairChar ψ z = ψ (z.1 + z.2) := rfl

omit [Fintype F] [DecidableEq F] in
theorem isPrimitive_pairChar {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) : (pairChar ψ).IsPrimitive := by
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 :=
    not_forall.1 fun h => hψ (DFunLike.ext _ _ fun t => by simp [h t])
  rintro ⟨a₁, a₂⟩ ha h
  have hval : ∀ z : F × F, ψ (a₁ * z.1 + a₂ * z.2) = 1 := fun z => by
    simpa [AddChar.mulShift_apply, pairChar_apply] using DFunLike.congr_fun h z
  by_cases h₁ : a₁ = 0
  · have h₂ : a₂ ≠ 0 := fun h₂ => ha (by simp [h₁, h₂])
    exact ht (by simpa [h₁, mul_inv_cancel_left₀ h₂] using hval (0, a₂⁻¹ * t))
  · exact ht (by simpa [mul_inv_cancel_left₀ h₁] using hval (a₁⁻¹ * t, 0))

/-- The graph `{(x, x⁻¹) : x ∈ F^×}` of inversion in `F × F`. -/
def invGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (F × F) :=
  univ.image fun x : Fˣ => ((x : F), ((x⁻¹ : Fˣ) : F))

omit [Fintype F] [DecidableEq F] in
theorem invGraph_injective :
    Function.Injective fun x : Fˣ => ((x : F), ((x⁻¹ : Fˣ) : F)) :=
  fun _ _ h => Units.ext (congrArg Prod.fst h)

theorem card_invGraph : (invGraph F).card = Fintype.card F - 1 := by
  rw [invGraph, Finset.card_image_of_injective _ invGraph_injective, Finset.card_univ,
    Fintype.card_units]

theorem kloosterman_eq_expSum (ψ : AddChar F ℂ) (a b : F) :
    kloosterman ψ a b = expSum (pairChar ψ) (invGraph F) (a, b) := by
  rw [expSum, invGraph, Finset.sum_image fun x _ y _ h => invGraph_injective h, kloosterman]
  rfl

theorem mul_mem_invGraph {h r : F × F} (hh : h ∈ invGraph F) (hr : r ∈ invGraph F) :
    h * r ∈ invGraph F := by
  simp only [invGraph, Finset.mem_image, Finset.mem_univ, true_and] at hh hr ⊢
  obtain ⟨x, rfl⟩ := hh
  obtain ⟨y, rfl⟩ := hr
  exact ⟨x * y, by simp [mul_comm]⟩

theorem isUnit_of_mem_invGraph {h : F × F} (hh : h ∈ invGraph F) : IsUnit h := by
  simp only [invGraph, Finset.mem_image, Finset.mem_univ, true_and] at hh
  obtain ⟨x, rfl⟩ := hh
  exact Prod.isUnit_iff.2 ⟨x.isUnit, x⁻¹.isUnit⟩

theorem addEnergy_invGraph_le : (invGraph F).addEnergy (invGraph F) ≤
    3 * (invGraph F).card ^ 2 := by
  refine addEnergy_le_three_mul_card_sq _ ?_
  intro a ha b hb c hc d hd hs h0
  simp only [invGraph, Finset.mem_image, Finset.mem_univ, true_and] at ha hb hc hd
  obtain ⟨x₁, rfl⟩ := ha
  obtain ⟨x₂, rfl⟩ := hb
  obtain ⟨x₃, rfl⟩ := hc
  obtain ⟨x₄, rfl⟩ := hd
  simp only [Prod.mk_add_mk, Prod.mk.injEq, Units.val_inv_eq_inv_val] at hs ⊢
  have hne : ((x₁ : F) + x₂) ≠ 0 := by
    intro h
    apply h0
    have h' : (x₂ : F) = -x₁ := eq_neg_of_add_eq_zero_right h
    simp [Units.val_inv_eq_inv_val, h', inv_neg]
  have hp := mul_eq_mul_of_add_eq_of_inv_add_eq x₁.ne_zero x₂.ne_zero x₃.ne_zero x₄.ne_zero
    hs.1 hs.2 hne
  rcases eq_or_eq_of_add_eq_of_mul_eq hs.1 hp with ⟨e₃, e₄⟩ | ⟨e₃, e₄⟩
  · exact Or.inl ⟨⟨e₃, by rw [e₃]⟩, e₄, by rw [e₄]⟩
  · exact Or.inr ⟨⟨e₃, by rw [e₃]⟩, e₄, by rw [e₄]⟩

/-- **Kloosterman's bound** (Kloosterman 1926): for a nontrivial additive character `ψ` of a
field with `q` elements and `a b ≠ 0`, `|K(ψ; a, b)|⁴ ≤ 3 q² (q - 1)`, so
`|K(ψ; a, b)| ≤ 3^{1/4} q^{3/4}`. -/
theorem norm_kloosterman_pow_four_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ‖kloosterman ψ a b‖ ^ 4 ≤ 3 * (Fintype.card F : ℝ) ^ 2 * (Fintype.card F - 1) := by
  have hc : IsUnit ((a, b) : F × F) := Prod.isUnit_iff.2 ⟨ha.isUnit, hb.isUnit⟩
  have h := card_mul_norm_expSum_pow_four_le (isPrimitive_pairChar hψ)
    (H := invGraph F) (fun h hh => ⟨isUnit_of_mem_invGraph hh,
      fun r hr => mul_mem_invGraph hh hr⟩) hc
  have hE : ((invGraph F).addEnergy (invGraph F) : ℝ) ≤ 3 * ((invGraph F).card : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_invGraph_le
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard : ((invGraph F).card : ℝ) = Fintype.card F - 1 := by
    rw [card_invGraph, Nat.cast_sub hq, Nat.cast_one]
  have hq1 : (0 : ℝ) < Fintype.card F - 1 := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    rw [sub_pos]
    exact_mod_cast this
  rw [kloosterman_eq_expSum]
  rw [hcard, Fintype.card_prod] at h
  rw [hcard] at hE
  push_cast at h
  have h' : (Fintype.card F - 1 : ℝ) * ‖expSum (pairChar ψ) (invGraph F) (a, b)‖ ^ 4 ≤
      (Fintype.card F - 1 : ℝ) * (3 * (Fintype.card F : ℝ) ^ 2 * (Fintype.card F - 1)) := by
    calc _ ≤ _ := h
      _ ≤ (Fintype.card F : ℝ) * Fintype.card F * (3 * (Fintype.card F - 1) ^ 2) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h' hq1

end Kloosterman

section Torus

variable {L : Type*} [Field L] [Fintype L] [DecidableEq L]

/-- The **norm torus** `{x : x σ(x) = n}` of a ring endomorphism `σ`. For the conjugation of a
quadratic extension of finite fields these are the elements of norm `n`. -/
def normTorus (σ : L →+* L) (n : L) : Finset L :=
  univ.filter fun x => x * σ x = n

theorem mem_normTorus {σ : L →+* L} {n x : L} : x ∈ normTorus σ n ↔ x * σ x = n := by
  simp [normTorus]

theorem ne_zero_of_mem_normTorus {σ : L →+* L} {n x : L} (hn : n ≠ 0)
    (hx : x ∈ normTorus σ n) : x ≠ 0 := by
  rintro rfl
  exact hn (by simpa using (mem_normTorus.1 hx).symm)

theorem mul_mem_normTorus {σ : L →+* L} {n m x y : L} (hx : x ∈ normTorus σ n)
    (hy : y ∈ normTorus σ m) : x * y ∈ normTorus σ (n * m) := by
  rw [mem_normTorus] at hx hy ⊢
  rw [map_mul, ← hx, ← hy]
  ring

theorem addEnergy_normTorus_le (σ : L →+* L) {n : L} (hn : n ≠ 0) :
    (normTorus σ n).addEnergy (normTorus σ n) ≤ 3 * (normTorus σ n).card ^ 2 := by
  refine addEnergy_le_three_mul_card_sq _ ?_
  intro a ha b hb c hc d hd hs h0
  have hσ : ∀ x ∈ normTorus σ n, σ x = n * x⁻¹ := fun x hx => by
    have hx0 := ne_zero_of_mem_normTorus hn hx
    rw [← mem_normTorus.1 hx, mul_comm x, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  have hi : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹ := by
    have h := congrArg σ hs
    rw [map_add, map_add, hσ a ha, hσ b hb, hσ c hc, hσ d hd, ← mul_add, ← mul_add] at h
    exact mul_left_cancel₀ hn h
  exact eq_or_eq_of_add_eq_of_mul_eq hs
    (mul_eq_mul_of_add_eq_of_inv_add_eq (ne_zero_of_mem_normTorus hn ha)
      (ne_zero_of_mem_normTorus hn hb) (ne_zero_of_mem_normTorus hn hc)
      (ne_zero_of_mem_normTorus hn hd) hs hi h0)

/-- A nonempty norm torus is a coset of the norm-one torus, so it is no larger. -/
theorem card_normTorus_le (σ : L →+* L) {n : L} (hn : n ≠ 0) :
    (normTorus σ n).card ≤ (normTorus σ 1).card := by
  rcases (normTorus σ n).eq_empty_or_nonempty with h | ⟨r, hr⟩
  · simp [h]
  have hr0 := ne_zero_of_mem_normTorus hn hr
  refine Finset.card_le_card_of_injOn (· * r⁻¹) (fun x hx => ?_) ?_
  · rw [Finset.mem_coe, mem_normTorus] at hx ⊢
    rw [map_mul, map_inv₀, mul_mul_mul_comm, hx, ← mul_inv, mem_normTorus.1 hr,
      mul_inv_cancel₀ hn]
  · intro x _ y _ h
    exact mul_right_cancel₀ (inv_ne_zero hr0) h

/-- **Kloosterman's bound for norm tori**: for a nontrivial additive character `ψ` of a finite
field `L`, a ring endomorphism `σ`, `n ≠ 0` and `c ≠ 0`,
`|∑_{x σ(x) = n} ψ (c x)|⁴ ≤ 3 #L · #{x : x σ(x) = 1}`. For a quadratic extension of a field
with `q` elements and `σ` its conjugation the norm-one torus has `q + 1` elements, so the sum is
at most `3^{1/4} q^{1/2} (q + 1)^{1/4}`. -/
theorem norm_expSum_normTorus_pow_four_le {ψ : AddChar L ℂ} (hψ : ψ ≠ 1) (σ : L →+* L)
    {n c : L} (hn : n ≠ 0) (hc : c ≠ 0) :
    ‖expSum ψ (normTorus σ n) c‖ ^ 4 ≤
      3 * (Fintype.card L : ℝ) * (normTorus σ 1).card := by
  have h := card_mul_norm_expSum_pow_four_le (AddChar.IsPrimitive.of_ne_one hψ)
    (T := normTorus σ n) (H := normTorus σ 1)
    (fun h hh => ⟨(ne_zero_of_mem_normTorus one_ne_zero hh).isUnit,
      fun r hr => by simpa using mul_mem_normTorus hh hr⟩) hc.isUnit
  have hE : ((normTorus σ n).addEnergy (normTorus σ n) : ℝ) ≤
      3 * ((normTorus σ n).card : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_normTorus_le σ hn
  have hT : ((normTorus σ n).card : ℝ) ≤ (normTorus σ 1).card := by
    exact_mod_cast card_normTorus_le σ hn
  have hH : (0 : ℝ) < (normTorus σ 1).card := by
    have : (1 : L) ∈ normTorus σ 1 := by simp [mem_normTorus]
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have h' : ((normTorus σ 1).card : ℝ) * ‖expSum ψ (normTorus σ n) c‖ ^ 4 ≤
      (normTorus σ 1).card * (3 * (Fintype.card L : ℝ) * (normTorus σ 1).card) := by
    calc _ ≤ _ := h
      _ ≤ (Fintype.card L : ℝ) * (3 * ((normTorus σ n).card : ℝ) ^ 2) := by gcongr
      _ ≤ (Fintype.card L : ℝ) * (3 * ((normTorus σ 1).card : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h' hH

end Torus

end Kloosterman
