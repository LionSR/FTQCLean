/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Divisor sums over the ideals of a Dedekind domain

For a nonzero ideal `𝔫` of a Dedekind domain, `Ideal.divisors 𝔫` is the finite set of ideals
dividing `𝔫`, and `Ideal.divisorsAntidiagonal 𝔫` the finite set of pairs `(𝔡, 𝔢)` with
`𝔡 𝔢 = 𝔫`. Sums over divisors split over coprime factors (`Ideal.sum_divisors_mul`), run over
the powers `𝔭ʲ` for a prime power (`Ideal.sum_divisors_prime_pow`), and are invariant under the
exchange `𝔡 ↔ 𝔫 / 𝔡` (`Ideal.sum_divisorsAntidiagonal_swap`). Properties that are stable under
coprime products follow from their prime power case (`Ideal.induction_on_coprime`).
-/

namespace Ideal

open Finset

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem sup_eq_top_of_isRelPrime {𝔞 𝔟 : Ideal R} (h : IsRelPrime 𝔞 𝔟) : 𝔞 ⊔ 𝔟 = ⊤ :=
  Ideal.isUnit_iff.1 (h (Ideal.dvd_iff_le.2 le_sup_left) (Ideal.dvd_iff_le.2 le_sup_right))

/-- **Coprime induction** on the nonzero ideals of a Dedekind domain. -/
theorem induction_on_coprime {P : Ideal R → Prop} (h1 : P ⊤)
    (hpr : ∀ (𝔭 : Ideal R) (e : ℕ), 𝔭.IsPrime → 𝔭 ≠ ⊥ → P (𝔭 ^ e))
    (hcp : ∀ 𝔞 𝔟 : Ideal R, 𝔞 ⊔ 𝔟 = ⊤ → 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → P 𝔞 → P 𝔟 → P (𝔞 * 𝔟))
    (𝔫 : Ideal R) (h𝔫 : 𝔫 ≠ ⊥) :
    P 𝔫 := by
  have key : ∀ 𝔪 : Ideal R, 𝔪 ≠ ⊥ → P 𝔪 := by
    intro 𝔪
    induction 𝔪 using UniqueFactorizationMonoid.induction_on_coprime with
    | h0 => exact fun h => (h rfl).elim
    | h1 hx => exact fun _ => (Ideal.isUnit_iff.1 hx) ▸ h1
    | hpr i hp =>
      exact fun _ => hpr _ i ((Ideal.prime_iff_isPrime hp.ne_zero).1 hp) hp.ne_zero
    | hcp hxy hx hy =>
      intro h
      have hx0 : _ ≠ ⊥ := left_ne_zero_of_mul h
      have hy0 : _ ≠ ⊥ := right_ne_zero_of_mul h
      exact hcp _ _ (sup_eq_top_of_isRelPrime hxy) hx0 hy0 (hx hx0) (hy hy0)
  exact key 𝔫 h𝔫

theorem finite_setOf_dvd {𝔫 : Ideal R} (h𝔫 : 𝔫 ≠ ⊥) : {𝔡 : Ideal R | 𝔡 ∣ 𝔫}.Finite := by
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd 𝔫 h𝔫
  exact Set.toFinite _

open Classical in
/-- The finite set of divisors of a nonzero ideal (empty for `⊥`). -/
noncomputable def divisors (𝔫 : Ideal R) : Finset (Ideal R) :=
  if h : 𝔫 = ⊥ then ∅ else (finite_setOf_dvd h).toFinset

theorem mem_divisors {𝔫 𝔡 : Ideal R} : 𝔡 ∈ divisors 𝔫 ↔ 𝔡 ∣ 𝔫 ∧ 𝔫 ≠ ⊥ := by
  unfold divisors
  split_ifs with h
  · simp [h]
  · simp [h]

theorem mem_divisors_of_ne_bot {𝔫 𝔡 : Ideal R} (h𝔫 : 𝔫 ≠ ⊥) : 𝔡 ∈ divisors 𝔫 ↔ 𝔡 ∣ 𝔫 := by
  rw [mem_divisors]
  exact ⟨fun h => h.1, fun h => ⟨h, h𝔫⟩⟩

theorem divisors_top : divisors (⊤ : Ideal R) = {⊤} := by
  ext 𝔡
  rw [mem_divisors_of_ne_bot top_ne_bot, Finset.mem_singleton, Ideal.dvd_iff_le, top_le_iff]

/-- The pairs `(𝔡, 𝔢)` with `𝔡 𝔢 = 𝔫`. -/
noncomputable def divisorsAntidiagonal (𝔫 : Ideal R) : Finset (Ideal R × Ideal R) := by
  classical
  exact (divisors 𝔫 ×ˢ divisors 𝔫).filter fun p => p.1 * p.2 = 𝔫

theorem mem_divisorsAntidiagonal {𝔫 : Ideal R} {p : Ideal R × Ideal R} :
    p ∈ divisorsAntidiagonal 𝔫 ↔ p.1 * p.2 = 𝔫 ∧ 𝔫 ≠ ⊥ := by
  classical
  unfold divisorsAntidiagonal
  rw [mem_filter, mem_product, mem_divisors, mem_divisors]
  constructor
  · rintro ⟨⟨⟨_, h⟩, _⟩, hp⟩
    exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨⟨⟨p.2, hp.symm⟩, h⟩, ⟨p.1, by rw [mul_comm]; exact hp.symm⟩, h⟩, hp⟩

/-- Exchanging the two factors. -/
theorem sum_divisorsAntidiagonal_swap {M : Type*} [AddCommMonoid M] (𝔫 : Ideal R)
    (f : Ideal R × Ideal R → M) :
    ∑ p ∈ divisorsAntidiagonal 𝔫, f p.swap = ∑ p ∈ divisorsAntidiagonal 𝔫, f p := by
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro p hp
    rw [mem_divisorsAntidiagonal] at hp ⊢
    exact ⟨by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.1, hp.2⟩
  · intro p hp
    rw [mem_divisorsAntidiagonal] at hp ⊢
    exact ⟨by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.1, hp.2⟩

open Classical in
/-- The cofactor `𝔫 / 𝔡` of a divisor `𝔡 ∣ 𝔫` (`⊥` if `𝔡 ∤ 𝔫`). -/
noncomputable def cofactor (𝔫 𝔡 : Ideal R) : Ideal R :=
  if h : 𝔡 ∣ 𝔫 then Classical.choose h else ⊥

omit [IsDedekindDomain R] in
theorem eq_mul_cofactor {𝔫 𝔡 : Ideal R} (h : 𝔡 ∣ 𝔫) : 𝔫 = 𝔡 * cofactor 𝔫 𝔡 := by
  simp only [cofactor, h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem cofactor_eq {𝔫 𝔡 𝔢 : Ideal R} (h𝔫 : 𝔫 ≠ ⊥) (h : 𝔫 = 𝔡 * 𝔢) : cofactor 𝔫 𝔡 = 𝔢 := by
  have hd : 𝔡 ∣ 𝔫 := ⟨𝔢, h⟩
  have h0 : 𝔡 ≠ ⊥ := fun h0 => h𝔫 (by rw [h, h0, Submodule.bot_mul])
  exact mul_left_cancel₀ h0 ((eq_mul_cofactor hd).symm.trans h)

/-- A sum over the divisors is a sum over the factorizations `𝔫 = 𝔡 𝔢`. -/
theorem sum_divisorsAntidiagonal_fst {M : Type*} [AddCommMonoid M] (𝔫 : Ideal R)
    (f : Ideal R → M) :
    ∑ p ∈ divisorsAntidiagonal 𝔫, f p.1 = ∑ 𝔡 ∈ divisors 𝔫, f 𝔡 := by
  refine Finset.sum_nbij' Prod.fst (fun 𝔡 => (𝔡, cofactor 𝔫 𝔡)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [mem_divisorsAntidiagonal] at hp
    rw [mem_divisors]
    exact ⟨⟨p.2, hp.1.symm⟩, hp.2⟩
  · intro 𝔡 h𝔡
    rw [mem_divisors] at h𝔡
    rw [mem_divisorsAntidiagonal]
    exact ⟨(eq_mul_cofactor h𝔡.1).symm, h𝔡.2⟩
  · intro p hp
    rw [mem_divisorsAntidiagonal] at hp
    exact Prod.ext rfl (cofactor_eq hp.2 hp.1.symm)
  · intro _ _
    rfl

/-- The divisors of a product of coprime ideals are the products of their divisors. -/
theorem sum_divisors_mul {M : Type*} [AddCommMonoid M] {𝔞 𝔟 : Ideal R} (h : 𝔞 ⊔ 𝔟 = ⊤)
    (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (f : Ideal R → M) :
    ∑ 𝔡 ∈ divisors (𝔞 * 𝔟), f 𝔡 = ∑ 𝔡₁ ∈ divisors 𝔞, ∑ 𝔡₂ ∈ divisors 𝔟, f (𝔡₁ * 𝔡₂) := by
  have hab : 𝔞 * 𝔟 ≠ ⊥ := mul_ne_zero h𝔞 h𝔟
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 * p.2) (fun 𝔡 => (𝔡 ⊔ 𝔞, 𝔡 ⊔ 𝔟)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨𝔡₁, 𝔡₂⟩ hp
    rw [mem_product, mem_divisors_of_ne_bot h𝔞, mem_divisors_of_ne_bot h𝔟] at hp
    rw [mem_divisors_of_ne_bot hab]
    exact mul_dvd_mul hp.1 hp.2
  · intro 𝔡 h𝔡
    rw [mem_divisors_of_ne_bot hab] at h𝔡
    rw [mem_product, mem_divisors_of_ne_bot h𝔞, mem_divisors_of_ne_bot h𝔟]
    exact ⟨Ideal.dvd_iff_le.2 le_sup_right, Ideal.dvd_iff_le.2 le_sup_right⟩
  · rintro ⟨𝔡₁, 𝔡₂⟩ hp
    rw [mem_product, mem_divisors_of_ne_bot h𝔞, mem_divisors_of_ne_bot h𝔟] at hp
    have h1 : 𝔞 ≤ 𝔡₁ := Ideal.dvd_iff_le.1 hp.1
    have h2 : 𝔟 ≤ 𝔡₂ := Ideal.dvd_iff_le.1 hp.2
    have hc2 : 𝔡₂ ⊔ 𝔞 = ⊤ := eq_top_iff.2 (h ▸ sup_le le_sup_right (h2.trans le_sup_left))
    have hc1 : 𝔡₁ ⊔ 𝔟 = ⊤ := eq_top_iff.2 (h ▸ sup_le (h1.trans le_sup_left) le_sup_right)
    refine Prod.ext ?_ ?_
    · change 𝔡₁ * 𝔡₂ ⊔ 𝔞 = 𝔡₁
      refine le_antisymm (sup_le Ideal.mul_le_left h1) ?_
      calc 𝔡₁ = 𝔡₁ * (𝔡₂ ⊔ 𝔞) := by rw [hc2, Ideal.mul_top]
        _ = 𝔡₁ * 𝔡₂ ⊔ 𝔡₁ * 𝔞 := Ideal.mul_sup _ _ _
        _ ≤ 𝔡₁ * 𝔡₂ ⊔ 𝔞 := sup_le_sup_left Ideal.mul_le_right _
    · change 𝔡₁ * 𝔡₂ ⊔ 𝔟 = 𝔡₂
      refine le_antisymm (sup_le Ideal.mul_le_right h2) ?_
      calc 𝔡₂ = (𝔡₁ ⊔ 𝔟) * 𝔡₂ := by rw [hc1, Ideal.top_mul]
        _ = 𝔡₁ * 𝔡₂ ⊔ 𝔟 * 𝔡₂ := Ideal.sup_mul _ _ _
        _ ≤ 𝔡₁ * 𝔡₂ ⊔ 𝔟 := sup_le_sup_left Ideal.mul_le_left _
  · intro 𝔡 h𝔡
    rw [mem_divisors_of_ne_bot hab] at h𝔡
    have hle : 𝔞 * 𝔟 ≤ 𝔡 := Ideal.dvd_iff_le.1 h𝔡
    change (𝔡 ⊔ 𝔞) * (𝔡 ⊔ 𝔟) = 𝔡
    refine le_antisymm ?_ ?_
    · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
        (sup_le Ideal.mul_le_right hle)
    · calc 𝔡 = 𝔡 * (𝔞 ⊔ 𝔟) := by rw [h, Ideal.mul_top]
        _ = 𝔡 * 𝔞 ⊔ 𝔡 * 𝔟 := Ideal.mul_sup _ _ _
        _ ≤ (𝔡 ⊔ 𝔞) * (𝔡 ⊔ 𝔟) := by
          refine sup_le ?_ ?_
          · calc 𝔡 * 𝔞 = 𝔞 * 𝔡 := mul_comm _ _
              _ ≤ (𝔡 ⊔ 𝔞) * (𝔡 ⊔ 𝔟) := Ideal.mul_mono le_sup_right le_sup_left
          · exact Ideal.mul_mono le_sup_left le_sup_right

/-- The divisors of a power of a nonzero prime ideal are its powers. -/
theorem sum_divisors_prime_pow {M : Type*} [AddCommMonoid M] {𝔭 : Ideal R} (hp : 𝔭.IsPrime)
    (hp0 : 𝔭 ≠ ⊥) (e : ℕ) (f : Ideal R → M) :
    ∑ 𝔡 ∈ divisors (𝔭 ^ e), f 𝔡 = ∑ j ∈ range (e + 1), f (𝔭 ^ j) := by
  have hpr : Prime 𝔭 := Ideal.prime_of_isPrime hp0 hp
  have hpe : 𝔭 ^ e ≠ ⊥ := pow_ne_zero _ hp0
  have hinj : Set.InjOn (fun j : ℕ => 𝔭 ^ j) (range (e + 1)) := by
    intro i _ j _ hij
    exact pow_injective_of_not_isUnit hpr.not_isUnit hp0 hij
  symm
  rw [← Finset.sum_image (f := f) hinj]
  congr 1
  ext 𝔡
  rw [mem_image, mem_divisors_of_ne_bot hpe, dvd_prime_pow hpr]
  simp only [mem_range, associated_iff_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

end Ideal
