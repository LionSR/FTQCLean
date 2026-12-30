/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.PowerGrid
import Mathlib.FieldTheory.Finite.Extension

/-!
# A finite check budget for quantum codes from unions of grids

Choose an extension degree `m` and a divisor `r ≥ 2`. A multiplier from
the degree-`r` subfield, outside the alphabet, lets us skip every
positive exponent divisible by `q^r`. The resulting code is in
Hilbert space on `n` registers of dimension `q`.
-/

open Module Finset

namespace QCode.PowerChecks

variable {q r t m d b D n k u : ℕ}

/-- Positive powers paid for, with exponent zero accounted for separately. -/
def paid (q r t : ℕ) := {j ∈ Icc 1 (2 * t - 1) | ¬q ^ r ∣ j}

/-- Number of extension-field checks. -/
def count (q r t : ℕ) := 2 * t - 1 - (2 * t - 1) / q ^ r

theorem card_paid (hq : 1 < q) (r t : ℕ) : #(paid q r t) = count q r t := by
  let N := 2 * t - 1
  let a := q ^ r
  have ha : 0 < a := by unfold a; positivity
  have he : {j ∈ Icc 1 N | a ∣ j} = (Icc 1 (N / a)).image (· * a) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hj,hN⟩,l,rfl⟩
      rw [mul_comm] at hj hN ⊢
      exact ⟨l,⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hj),
        (Nat.le_div_iff_mul_le ha).mpr hN⟩,rfl⟩
    · rintro ⟨l,⟨hl,hN⟩,rfl⟩
      exact ⟨⟨hl.trans (Nat.le_mul_of_pos_right _ ha),
        (Nat.le_div_iff_mul_le ha).mp hN⟩,dvd_mul_left _ _⟩
  have hc := card_filter_add_card_filter_not (s := Icc 1 N) (a ∣ ·)
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel ha h),
    Nat.card_Icc,Nat.card_Icc] at hc
  change #{j ∈ Icc 1 N | ¬a ∣ j} = N - N / a
  simp only [Nat.add_sub_cancel] at hc
  exact (Nat.sub_eq_of_eq_add (hc.symm.trans (Nat.add_comm _ _))).symm

section Field

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]

private theorem frobenius_iterate (r : ℕ) (x : L) :
    (FiniteField.frobeniusAlgHom K L ^ r) x = x ^ (Fintype.card K ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',AlgHom.mul_apply,ih,FiniteField.frobeniusAlgHom_apply,← pow_mul,pow_succ]

theorem covers_paid (hr : 2 ≤ r) {α : L} (hα : α ^ (Fintype.card K ^ r) = α) (t : ℕ) :
    Covers K α (paid (Fintype.card K) r t) (2 * t) := by
  intro j hj ht
  by_cases h : Fintype.card K ^ r ∣ j
  · right
    refine ⟨j / Fintype.card K ^ r,?_,FiniteField.frobeniusAlgHom K L ^ r,
      (frobenius_iterate (K := K) _ α).trans hα,fun y => ?_⟩
    · exact Nat.div_lt_self hj (Nat.one_lt_pow (by omega) Fintype.one_lt_card)
    rw [frobenius_iterate,← pow_mul,Nat.div_mul_cancel h]
  exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,by omega⟩,h⟩)

/-- A multiplier can be taken in a prescribed proper extension
of the alphabet inside the ambient field. -/
theorem exists_multiplier [Finite L] (hr : 2 ≤ r) (hd : r ∣ finrank K L) :
    ∃ α : L, α ∉ Set.range (algebraMap K L) ∧ α ^ (Fintype.card K ^ r) = α := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists K
  have : NeZero p := ⟨CharP.char_ne_zero_of_finite K p⟩
  have : Fact p.Prime := CharP.char_is_prime_of_pos K p
  have : NeZero r := ⟨by omega⟩
  let E := FiniteField.Extension K p r
  let _ : Fintype E := Fintype.ofFinite _
  have hf : finrank K E = r := FiniteField.finrank_extension K p r
  obtain ⟨σ⟩ : Nonempty (E →ₐ[K] L) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (hf.symm ▸ hd)
  have he : Fintype.card E = Fintype.card K ^ r := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := K),hf]
  obtain ⟨x,hx⟩ : ∃ x : E, x ∉ Set.range (algebraMap K E) := by
    by_contra! h
    have hc := Fintype.card_le_of_surjective (algebraMap K E) h
    rw [he] at hc
    have hlt := Nat.pow_lt_pow_right (Fintype.one_lt_card (α := K)) (show 1 < r by omega)
    rw [pow_one] at hlt
    exact hlt.not_ge hc
  refine ⟨σ x,?_,?_⟩
  · rintro ⟨y,hy⟩
    exact hx ⟨y,σ.injective ((σ.commutes y).trans hy)⟩
  rw [← he,← map_pow,FiniteField.pow_card]

end Field


private theorem width (K : Type) [Field K] [Fintype K] (hu : u = 2 ∨ u = Fintype.card K) :
    ∃ (B : Type) (_ : Fintype B) (_ : B ↪ K) (a : B → K),
      Fintype.card B = u ∧ (∑ z, a z) = 0 ∧ ∀ z, a z ≠ 0 := by
  rcases hu with rfl | rfl
  · let e : Bool ↪ K := ⟨fun i => if i then 1 else 0,by
      intro i j h
      cases i <;> cases j <;> simp_all⟩
    refine ⟨Bool,inferInstance,e,fun z => if z then -1 else 1,rfl,?_,?_⟩
    · simp
    · intro z
      cases z <;> simp
  · refine ⟨K,inferInstance,Function.Embedding.refl K,fun _ => 1,rfl,?_,fun _ => one_ne_zero⟩
    simp [Nat.cast_card_eq_zero]

/-- **Finite grid bound.** Use `b` grids with `d` dimensions and
side length either two or the alphabet size. The extension degree
`m` may be chosen freely subject to the address and subfield conditions.
Only natural number arithmetic and a bounded digit test remain. -/
theorem of_blocks (hq : IsPrimePow q) (hu : u = 2 ∨ u = q) (hr : 2 ≤ r) (hrm : r ∣ m)
    (hD : ∀ j ∈ paid q r t, (q.digits j).sum ≤ D) (hD' : D + D + 1 ≤ d)
    (hd : d ≤ m) (hb : b ≤ q ^ (m - d)) (hn : b * u ^ d ≤ n)
    (hk : k ≤ b * u ^ d - (2 + count q r t * m)) : Feasible q n k t := by
  obtain ⟨p,l,hp,hl,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero m := ⟨by omega⟩
  let K := GaloisField p l
  let _ : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = p ^ l := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p l hl.ne']
  let L := FiniteField.Extension K p m
  have hL : finrank K L = m := FiniteField.finrank_extension K p m
  obtain ⟨α,hα,hpα⟩ := exists_multiplier (K := K) (L := L) hr (by rwa [hL])
  obtain ⟨B,_,v,a,hB,ha,ha'⟩ := width (u := u) K (by rwa [hK])
  rw [← hK] at hD hb hk ⊢
  exact grid_feasible hα (covers_paid hr hpα t) hD hD' v a ha ha'
    (s := m - d) (by rw [hL,Nat.sub_add_cancel hd]) hb
    (by rwa [hB]) (by rwa [hB,card_paid Fintype.one_lt_card,Nat.sub_add_cancel hd])

/-- Sufficient redundancy including the fixed registers in the last
partial grid. -/
def cost (q r t m u d n : ℕ) := n % u ^ d + (2 + count q r t * m)

theorem optimal_le_cost (hq : IsPrimePow q) (hu : u = 2 ∨ u = q) (hr : 2 ≤ r)
    (hrm : r ∣ m) (hD : ∀ j ∈ paid q r t, (q.digits j).sum ≤ D)
    (hD' : D + D + 1 ≤ d) (hd : d ≤ m) (hb : n / u ^ d ≤ q ^ (m - d)) :
    Redundancy.optimal q n t ≤ cost q r t m u d n := by
  have h := of_blocks hq hu hr hrm hD hD' hd hb (Nat.div_mul_le_self n (u ^ d)) le_rfl
  have hlo := Redundancy.minimal ((Nat.sub_le _ _).trans (Nat.div_mul_le_self _ _)) h
  have he := Nat.mod_add_div' n (u ^ d)
  refine hlo.trans ?_
  rw [cost,Nat.sub_le_iff_le_add,Nat.add_assoc]
  exact he.ge.trans (Nat.add_le_add_left (Nat.sub_le_iff_le_add'.mp le_rfl) _)

end QCode.PowerChecks
