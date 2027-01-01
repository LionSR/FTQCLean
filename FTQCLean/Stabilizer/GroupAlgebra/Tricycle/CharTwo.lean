/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.CharTwo.KleinFour

/-!
# Tricycle codes in characteristic two and on `ℤ₂ × ℤ₂`

Menon et al., *Magic tricycles*, arXiv:2508.10714v2; see
`docs/paper-gaps/menon25_tricycle_codes_scope.tex`.

## Main statements

* For a field `K` of characteristic two and a finite abelian group `N`, distributivity over
  `K[N]` holds iff `N` has at most two elements of order dividing two, iff `K[N]` is a
  principal ideal ring
  (`Tricycle.distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two`,
  `Tricycle.distributivity_addMonoidAlgebra_charTwo_iff_isPrincipalIdealRing`).
* A kernel element of `H_Z` with a unit block forces the triple to be principal
  (`Tricycle.isPrincipalTriple_of_ker_hZ_isUnit`).
* `d_Z ≤ 2` for non-principal triples on `ℤ₂ × ℤ₂`, hence `d_Z ≤ d_X` for all abelian groups of
  order at most seven (`Tricycle.zDistance_le_two_of_not_isPrincipalTriple_v4`,
  `Tricycle.zDistance_le_xDistance_of_card_le_seven`).
* `d_Z ≤ d_X` whenever `d_X ≤ 2`, and on 2-groups whenever `d_X ≤ 3`
  (`Tricycle.zDistance_le_xDistance_of_xDistance_le_two`,
  `Tricycle.zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three`).
-/

open Finset Matrix Module
open scoped Kronecker

namespace Tricycle

/-! ### Part 4: Weight-2 `X`-to-`Z` reduction and 2-group `d_X ≤ 3` theorem -/

section WeightTwoUniversal

/-- Pure-ring single-block Koszul reduction under 2-periodic annihilators:
in any commutative ring `R` of characteristic `2`, if `u, N ∈ R` satisfy `N * u = 0`,
`N * N = N ∨ N * N = 0`, `Ann(u) = (N)`, and `Ann(N) = (u)`, then any single-block Koszul cycle
`(u, 0, 0)` (i.e. `b * u = 0`, `c * u = 0`) whose `zOfX` images `(0, 0, u)` and `(0, u, 0)` both
lie in `im H_Zᵀ` must already lie in `im H_Xᵀ` (`u = a * μ`, `0 = b * μ`, `0 = c * μ`). -/
theorem mem_im_hXTranspose_single_of_periodic_ann {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {a b c u N : R}
    (hNu : N * u = 0) (hNN : N * N = N ∨ N * N = 0)
    (hAnn_u : ∀ y : R, y * u = 0 → ∃ y' : R, y = N * y')
    (hAnn_N : ∀ y : R, y * N = 0 → ∃ q : R, y = u * q)
    (hbu : b * u = 0) (hcu : c * u = 0)
    (hz1 : ∃ u₁ v₁ w₁ : R,
      0 = c * u₁ + b * w₁ ∧ 0 = c * v₁ + a * w₁ ∧ u = a * u₁ + b * v₁)
    (hz2 : ∃ u₂ v₂ w₂ : R,
      0 = c * u₂ + b * w₂ ∧ u = c * v₂ + a * w₂ ∧ 0 = a * u₂ + b * v₂) :
    ∃ μ : R, u = a * μ ∧ 0 = b * μ ∧ 0 = c * μ := by
  obtain ⟨b', hb⟩ := hAnn_u b hbu
  obtain ⟨c', hc⟩ := hAnn_u c hcu
  obtain ⟨u₁, v₁, w₁, hz1_0, hz1_1, hz1_2⟩ := hz1
  obtain ⟨u₂, v₂, w₂, hz2_0, hz2_1, hz2_2⟩ := hz2
  have haw2 : a * w₂ = u + c * v₂ := by
    apply eq_of_add_eq_zero_of_two_eq_zero h2
    grind
  rcases hNN with hIdem | hNil
  · have h1N : (1 + N) * N = 0 := by
      grind
    refine ⟨(1 + N) * w₂, ?_, ?_, ?_⟩
    · calc
        u = u + N * u + ((1 + N) * N) * (c' * v₂) := by rw [hNu, h1N, zero_mul, add_zero, add_zero]
        _ = (1 + N) * (u + N * c' * v₂) := by ring
        _ = (1 + N) * (a * w₂) := by rw [← hc, ← haw2]
        _ = a * ((1 + N) * w₂) := by ring
    · calc
        0 = ((1 + N) * N) * (b' * w₂) := by rw [h1N, zero_mul]
        _ = (N * b') * ((1 + N) * w₂) := by ring
        _ = b * ((1 + N) * w₂) := by rw [← hb]
    · calc
        0 = ((1 + N) * N) * (c' * w₂) := by rw [h1N, zero_mul]
        _ = (N * c') * ((1 + N) * w₂) := by ring
        _ = c * ((1 + N) * w₂) := by rw [← hc]
  · have hN_q : (c' * u₂ + b' * w₂) * N = 0 := by
      grind
    obtain ⟨q, hq⟩ := hAnn_N (c' * u₂ + b' * w₂) hN_q
    have hbw2 : b' * w₂ = c' * u₂ + u * q := by
      apply eq_of_add_eq_zero_of_two_eq_zero h2
      grind
    have hNbv2 : N * b' * v₂ = a * u₂ := by
      rw [← hb]
      exact (eq_of_add_eq_zero_of_two_eq_zero h2 hz2_2.symm).symm
    have hbu_q : (b' + a * q) * u = 0 := by
      have h1 : b' * u = a * u * q := by
        grind
      grind
    obtain ⟨r, hr⟩ := hAnn_u (b' + a * q) hbu_q
    have hb_eq : b' = a * q + N * r := by
      apply eq_of_add_eq_zero_of_two_eq_zero h2
      grind
    have hb_a : b = a * (N * q) := by
      grind
    have hN_p : (c' * u₁ + b' * w₁) * N = 0 := by
      grind
    obtain ⟨p, hp⟩ := hAnn_N (c' * u₁ + b' * w₁) hN_p
    have hcu1 : c' * u₁ = b' * w₁ + u * p := by
      apply eq_of_add_eq_zero_of_two_eq_zero h2
      grind
    have hNcv1 : N * c' * v₁ = a * w₁ := by
      rw [← hc]
      exact eq_of_add_eq_zero_of_two_eq_zero h2 hz1_1.symm
    have hcu_p : (c' + a * p) * u = 0 := by
      have h1 : c' * u = a * u * p := by
        grind
      grind
    obtain ⟨t, ht⟩ := hAnn_u (c' + a * p) hcu_p
    have hc_eq : c' = a * p + N * t := by
      apply eq_of_add_eq_zero_of_two_eq_zero h2
      grind
    have hc_a : c = a * (N * p) := by
      grind
    refine ⟨w₂ + N * p * v₂, ?_, ?_, ?_⟩
    · calc
        u = c * v₂ + a * w₂ := hz2_1
        _ = (a * (N * p)) * v₂ + a * w₂ := by rw [hc_a]
        _ = a * (w₂ + N * p * v₂) := by ring
    · calc
        0 = (N * u) * q + (N * N) * (c' * q * v₂) + (N * N) * (a * q * p * v₂) := by
          rw [hNu, hNil, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
        _ = (N * q) * (u + N * c' * v₂) + (N * N) * (a * q * p * v₂) := by ring
        _ = (N * q) * (a * w₂) + (N * N) * (a * q * p * v₂) := by rw [← hc, ← haw2]
        _ = (a * (N * q)) * (w₂ + N * p * v₂) := by ring
        _ = b * (w₂ + N * p * v₂) := by rw [← hb_a]
    · calc
        0 = (N * u) * p + (N * N) * (c' * p * v₂) + (N * N) * (a * p * p * v₂) := by
          rw [hNu, hNil, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
        _ = (N * p) * (u + N * c' * v₂) + (N * N) * (a * p * p * v₂) := by ring
        _ = (N * p) * (a * w₂) + (N * N) * (a * p * p * v₂) := by rw [← hc, ← haw2]
        _ = (a * (N * p)) * (w₂ + N * p * v₂) := by ring
        _ = c * (w₂ + N * p * v₂) := by rw [← hc_a]

section CyclicNorm

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The element `1 + δ_s` in `𝔽₂[G]`. -/
noncomputable def oneAdd (s : G) : AddMonoidAlgebra F2 G :=
  1 + AddMonoidAlgebra.single s (1 : F2)

/-- The cyclic-subgroup norm `∑_{k < ord(s)} δ_{k • s}` in `𝔽₂[G]`. -/
noncomputable def cyclicNorm (s : G) : AddMonoidAlgebra F2 G :=
  ∑ k : Fin (addOrderOf s), AddMonoidAlgebra.single ((k : ℕ) • s) (1 : F2)

private theorem coeff_single_one_mul (g : G) (r : AddMonoidAlgebra F2 G) (x : G) :
    (AddMonoidAlgebra.single g (1 : F2) * r).coeff x = r.coeff (x - g) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hr := AddMonoidAlgebra.sum_coeff_single r
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hr
  conv_lhs => rw [← hr, Finset.mul_sum]
  simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (x - g)]
  · rw [add_sub_cancel, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro y _ hy
    have hne : g + y ≠ x := fun h => hy (by rw [← h, add_sub_cancel_left])
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
  · simp

private theorem single_mul_cyclicNorm (s : G) :
    AddMonoidAlgebra.single s (1 : F2) * cyclicNorm s = cyclicNorm s := by
  have hm : 0 < addOrderOf s := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite s)
  let m := addOrderOf s
  let e : Fin m ≃ Fin m :=
    { toFun := fun k => ⟨((k : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun k => ⟨((k : ℕ) + (m - 1)) % m, Nat.mod_lt _ hm⟩
      left_inv := fun k => by
        ext
        change (((k : ℕ) + 1) % m + (m - 1)) % m = (k : ℕ)
        rw [Nat.mod_add_mod]
        have h1 : (k : ℕ) + 1 + (m - 1) = (k : ℕ) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun k => by
        ext
        change (((k : ℕ) + (m - 1)) % m + 1) % m = (k : ℕ)
        rw [Nat.mod_add_mod]
        have h1 : (k : ℕ) + (m - 1) + 1 = (k : ℕ) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
  dsimp only [cyclicNorm]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun k => ?_
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  have hmod : (((k : ℕ) + 1) % m) • s = ((k : ℕ) + 1) • s := by
    have hdiv := Nat.div_add_mod ((k : ℕ) + 1) m
    have h0 : m • s = 0 := addOrderOf_nsmul_eq_zero s
    calc
      (((k : ℕ) + 1) % m) • s
          = (((k : ℕ) + 1) / m) • (m • s) + (((k : ℕ) + 1) % m) • s := by
            rw [h0, smul_zero, zero_add]
      _ = (m * (((k : ℕ) + 1) / m) + ((k : ℕ) + 1) % m) • s := by
            rw [← mul_nsmul, add_nsmul]
      _ = ((k : ℕ) + 1) • s := by rw [hdiv]
  change s + (k : ℕ) • s = (((k : ℕ) + 1) % m) • s
  rw [hmod, succ_nsmul']

private theorem single_nsmul_mul_cyclicNorm (s : G) (n : ℕ) :
    AddMonoidAlgebra.single (n • s) (1 : F2) * cyclicNorm s = cyclicNorm s := by
  induction n with
  | zero =>
    rw [zero_nsmul, ← AddMonoidAlgebra.one_def, one_mul]
  | succ k ih =>
    rw [succ_nsmul', ← mul_one (1 : F2), ← AddMonoidAlgebra.single_mul_single,
      mul_assoc, ih, single_mul_cyclicNorm]

/-- `cyclicNorm s * oneAdd s = 0` in `𝔽₂[G]` for every element `s` of a finite abelian group. -/
theorem cyclicNorm_mul_oneAdd (s : G) : cyclicNorm s * oneAdd s = 0 := by
  rw [oneAdd, mul_add, mul_one, mul_comm (cyclicNorm s), single_mul_cyclicNorm]
  exact add_self_of_two_eq_zero two_eq_zero_addMonoidAlgebra _

/-- `cyclicNorm s` is either idempotent (`Odd (addOrderOf s)`) or square-zero
(`Even (addOrderOf s)`). -/
theorem cyclicNorm_mul_self (s : G) :
    cyclicNorm s * cyclicNorm s = cyclicNorm s ∨ cyclicNorm s * cyclicNorm s = 0 := by
  have hsq : cyclicNorm s * cyclicNorm s =
      ((addOrderOf s : ℕ) : F2) • cyclicNorm s := by
    conv_lhs => arg 1; rw [cyclicNorm]
    rw [Finset.sum_mul,
      Finset.sum_congr rfl fun (k : Fin (addOrderOf s)) _ =>
        single_nsmul_mul_cyclicNorm s (k : ℕ)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext g
    change ((addOrderOf s : ℕ) • cyclicNorm s).coeff g =
      (((addOrderOf s : ℕ) : F2) • cyclicNorm s).coeff g
    have hsmul : (((addOrderOf s : ℕ) : F2) • cyclicNorm s).coeff g =
        ((addOrderOf s : ℕ) : F2) * (cyclicNorm s).coeff g := rfl
    rw [hsmul]
    have hcast : ∀ (n : ℕ) (x : AddMonoidAlgebra F2 G),
        (n • x).coeff g = (n : F2) * x.coeff g := fun n x => by
      induction n with
      | zero => rw [zero_nsmul, Nat.cast_zero, zero_mul]; rfl
      | succ k ih =>
        rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
        change (k • x).coeff g + x.coeff g = (k : F2) * x.coeff g + x.coeff g
        rw [ih]
    exact hcast (addOrderOf s) (cyclicNorm s)
  rw [hsq]
  rcases F2.eq_zero_or_eq_one ((addOrderOf s : ℕ) : F2) with h0 | h1
  · right; rw [h0, zero_smul]
  · left; rw [h1, one_smul]

private theorem nsmul_mod_addOrderOf_eq_zsmul (s : G) (z : ℤ) :
    ((z % (addOrderOf s : ℤ)).toNat) • s = z • s := by
  have hm : 0 < addOrderOf s := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite s)
  have hmZ : (0 : ℤ) < (addOrderOf s : ℤ) := Int.natCast_pos.2 hm
  have hnonneg : 0 ≤ z % (addOrderOf s : ℤ) := Int.emod_nonneg z (ne_of_gt hmZ)
  have hcast : (((z % (addOrderOf s : ℤ)).toNat : ℕ) : ℤ) = z % (addOrderOf s : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  have hdiv : (addOrderOf s : ℤ) * (z / (addOrderOf s : ℤ)) + z % (addOrderOf s : ℤ) = z :=
    Int.mul_ediv_add_emod z (addOrderOf s : ℤ)
  have h0 : (addOrderOf s : ℤ) • s = 0 := by
    rw [natCast_zsmul]; exact addOrderOf_nsmul_eq_zero s
  calc
    ((z % (addOrderOf s : ℤ)).toNat) • s
        = (z % (addOrderOf s : ℤ)) • s := by rw [← natCast_zsmul, hcast]
    _ = ((z / (addOrderOf s : ℤ)) * (addOrderOf s : ℤ)) • s +
          (z % (addOrderOf s : ℤ)) • s := by
          rw [mul_zsmul, h0, smul_zero, zero_add]
    _ = ((addOrderOf s : ℤ) * (z / (addOrderOf s : ℤ)) + z % (addOrderOf s : ℤ)) • s := by
          rw [mul_comm, add_zsmul]
    _ = z • s := by rw [hdiv]

omit [Finite G] in
private theorem nsmul_inj_fin_addOrderOf (s : G) {k₁ k₂ : Fin (addOrderOf s)}
    (h : (k₁ : ℕ) • s = (k₂ : ℕ) • s) : k₁ = k₂ := by
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h0 : ((k₂ : ℕ) - (k₁ : ℕ)) • s = 0 := by
      have hadd : (k₁ : ℕ) • s + ((k₂ : ℕ) - (k₁ : ℕ)) • s = (k₁ : ℕ) • s := by
        rw [← add_nsmul, Nat.add_sub_of_le (le_of_lt hlt), h]
      exact add_left_cancel (hadd.trans (add_zero _).symm)
    have hle := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
    omega
  · have h0 : ((k₁ : ℕ) - (k₂ : ℕ)) • s = 0 := by
      have hadd : (k₂ : ℕ) • s + ((k₁ : ℕ) - (k₂ : ℕ)) • s = (k₂ : ℕ) • s := by
        rw [← add_nsmul, Nat.add_sub_of_le (le_of_lt hlt), h.symm]
      exact add_left_cancel (hadd.trans (add_zero _).symm)
    have hle := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
    omega

private theorem exists_unique_coset_idx (s : G) (x : G) :
    ∃! k : Fin (addOrderOf s),
      x = Quotient.out (QuotientAddGroup.mk x : G ⧸ AddSubgroup.zmultiples s) + (k : ℕ) • s := by
  let H := AddSubgroup.zmultiples s
  let r := Quotient.out (QuotientAddGroup.mk x : G ⧸ H)
  have hr : (QuotientAddGroup.mk r : G ⧸ H) = QuotientAddGroup.mk x := Quotient.out_eq _
  have hmem : -r + x ∈ H := QuotientAddGroup.eq.1 hr
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  have hm : 0 < addOrderOf s := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite s)
  have hmZ : (0 : ℤ) < (addOrderOf s : ℤ) := Int.natCast_pos.2 hm
  have hlt : (z % (addOrderOf s : ℤ)).toNat < addOrderOf s := by
    have := Int.emod_lt_of_pos z hmZ
    have := Int.emod_nonneg z (ne_of_gt hmZ)
    omega
  refine ⟨⟨(z % (addOrderOf s : ℤ)).toNat, hlt⟩, ?_, ?_⟩
  · change x = r + ((z % (addOrderOf s : ℤ)).toNat) • s
    rw [nsmul_mod_addOrderOf_eq_zsmul, hz]
    abel
  · intro k hk
    have heq : (k : ℕ) • s = ((z % (addOrderOf s : ℤ)).toNat) • s := by
      have h1 : r + (k : ℕ) • s = r + ((z % (addOrderOf s : ℤ)).toNat) • s := by
        rw [← hk, nsmul_mod_addOrderOf_eq_zsmul, hz]; abel
      exact add_left_cancel h1
    exact nsmul_inj_fin_addOrderOf s heq

/-- Annihilator of `1 + δ_s` in `𝔽₂[G]`: `y * (1 + δ_s) = 0` implies
`y = cyclicNorm s * y'` for some `y' ∈ 𝔽₂[G]`. -/
theorem exists_eq_cyclicNorm_mul_of_mul_oneAdd_eq_zero (s : G) {y : AddMonoidAlgebra F2 G}
    (hy : y * oneAdd s = 0) : ∃ y' : AddMonoidAlgebra F2 G, y = cyclicNorm s * y' := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hstep : ∀ x : G, y.coeff (x - s) = y.coeff x := fun x => by
    have hx := congrArg (fun r : AddMonoidAlgebra F2 G => r.coeff x) hy
    rw [oneAdd, mul_add, mul_one, mul_comm y] at hx
    change y.coeff x + (AddMonoidAlgebra.single s (1 : F2) * y).coeff x = 0 at hx
    rw [coeff_single_one_mul] at hx
    exact (eq_of_add_eq_zero_of_two_eq_zero (by decide) hx).symm
  have hinv_add : ∀ (n : ℕ) (x : G), y.coeff (x + n • s) = y.coeff x := fun n => by
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 := hstep (x + (k + 1) • s)
      have hsub : x + (k + 1) • s - s = x + k • s := by rw [succ_nsmul]; abel
      rw [hsub, ih x] at h1
      exact h1.symm
  let H := AddSubgroup.zmultiples s
  let rep : G → G := fun x => Quotient.out (QuotientAddGroup.mk x : G ⧸ H)
  let y' : AddMonoidAlgebra F2 G :=
    toAlg (fun g => if g = rep g then y.coeff g else 0)
  refine ⟨y', ?_⟩
  ext x
  rw [cyclicNorm, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single_one_mul]
  obtain ⟨k₀, hk₀, huniq⟩ := exists_unique_coset_idx s x
  rw [Finset.sum_eq_single k₀]
  · have hsub : x - (k₀ : ℕ) • s = rep x := by
      have hk₀' : x = rep x + (k₀ : ℕ) • s := hk₀
      grind
    have hrep_idem : rep (rep x) = rep x := by
      dsimp only [rep]
      congr 1
      exact Quotient.out_eq _
    rw [hsub, coeff_toAlg, ite_eq_left_iff.2 fun h => absurd hrep_idem.symm h]
    change y.coeff x = y.coeff (rep x)
    conv_lhs => rw [hk₀]
    exact hinv_add (k₀ : ℕ) (rep x)
  · intro k _ hkne
    rw [coeff_toAlg]
    split_ifs with heq
    · exfalso
      have hsame_q : (QuotientAddGroup.mk (x - (k : ℕ) • s) : G ⧸ H) =
          QuotientAddGroup.mk x := by
        rw [QuotientAddGroup.eq]
        have : -(x - (k : ℕ) • s) + x = (k : ℕ) • s := by abel
        rw [this]
        exact AddSubgroup.nsmul_mem H (AddSubgroup.mem_zmultiples s) (k : ℕ)
      have hrep_eq : rep (x - (k : ℕ) • s) = rep x := by
        dsimp only [rep]; rw [hsame_q]
      rw [hrep_eq] at heq
      have hx_eq : x = rep x + (k : ℕ) • s := by
        rw [← heq, sub_add_cancel]
      exact hkne (huniq k hx_eq)
    · rfl
  · simp

/-- Annihilator of `cyclicNorm s` in `𝔽₂[G]`: `y * cyclicNorm s = 0` implies
`y = oneAdd s * q` for some `q ∈ 𝔽₂[G]`. -/
theorem exists_eq_oneAdd_mul_of_mul_cyclicNorm_eq_zero (s : G) {y : AddMonoidAlgebra F2 G}
    (hy : y * cyclicNorm s = 0) : ∃ q : AddMonoidAlgebra F2 G, y = oneAdd s * q := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hm : 0 < addOrderOf s := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite s)
  let m := addOrderOf s
  have hsum_zero : ∀ r : G, ∑ j ∈ Finset.range m, y.coeff (r + j • s) = 0 := fun r => by
    have hcoeff := congrArg (fun t : AddMonoidAlgebra F2 G => t.coeff r) hy
    rw [mul_comm y, cyclicNorm, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at hcoeff
    simp_rw [coeff_single_one_mul] at hcoeff
    have heq_sum : ∑ j ∈ Finset.range m, y.coeff (r + j • s) =
        ∑ k : Fin m, y.coeff (r - (k : ℕ) • s) := by
      rw [← Fin.sum_univ_eq_sum_range]
      let eNeg : Fin m ≃ Fin m :=
        { toFun := fun k => ⟨(m - (k : ℕ)) % m, Nat.mod_lt _ hm⟩
          invFun := fun k => ⟨(m - (k : ℕ)) % m, Nat.mod_lt _ hm⟩
          left_inv := fun k => by
            ext
            change (m - (m - (k : ℕ)) % m) % m = (k : ℕ)
            by_cases hk0 : (k : ℕ) = 0
            · simp [hk0]
            · have hlt : m - (k : ℕ) < m := by omega
              rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self (le_of_lt k.isLt),
                Nat.mod_eq_of_lt k.isLt]
          right_inv := fun k => by
            ext
            change (m - (m - (k : ℕ)) % m) % m = (k : ℕ)
            by_cases hk0 : (k : ℕ) = 0
            · simp [hk0]
            · have hlt : m - (k : ℕ) < m := by omega
              rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self (le_of_lt k.isLt),
                Nat.mod_eq_of_lt k.isLt] }
      refine Fintype.sum_equiv eNeg _ _ fun k => ?_
      congr 1
      change r + (k : ℕ) • s = r - ((m - (k : ℕ)) % m) • s
      by_cases hk0 : (k : ℕ) = 0
      · simp [hk0]
      · have hlt : m - (k : ℕ) < m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsum : (k : ℕ) • s + (m - (k : ℕ)) • s = 0 := by
          rw [← add_nsmul, Nat.add_sub_of_le (le_of_lt k.isLt)]
          exact addOrderOf_nsmul_eq_zero s
        have hneg : -((m - (k : ℕ)) • s) = (k : ℕ) • s := by
          grind
        rw [sub_eq_add_neg, hneg]
    rw [heq_sum]
    exact hcoeff
  let H := AddSubgroup.zmultiples s
  let rep : G → G := fun x => Quotient.out (QuotientAddGroup.mk x : G ⧸ H)
  let idx : G → Fin m := fun x => (exists_unique_coset_idx s x).choose
  have hidx_eq : ∀ x : G, x = rep x + ((idx x : ℕ)) • s := fun x =>
    (exists_unique_coset_idx s x).choose_spec.1
  have hidx_uniq : ∀ (x : G) (k : Fin m), x = rep x + (k : ℕ) • s → k = idx x := fun x k hk =>
    (exists_unique_coset_idx s x).choose_spec.2 k hk
  let q : AddMonoidAlgebra F2 G :=
    toAlg (fun x => ∑ j ∈ Finset.range ((idx x : ℕ) + 1), y.coeff (rep x + j • s))
  refine ⟨q, ?_⟩
  ext x
  rw [oneAdd, add_mul, one_mul]
  change y.coeff x = q.coeff x + (AddMonoidAlgebra.single s (1 : F2) * q).coeff x
  rw [coeff_single_one_mul, coeff_toAlg, coeff_toAlg]
  have hrep_sub : rep (x - s) = rep x := by
    dsimp only [rep]
    congr 1
    rw [QuotientAddGroup.eq]
    have : -(x - s) + x = s := by abel
    rw [this]
    exact AddSubgroup.mem_zmultiples s
  cases h : (idx x : ℕ) with
  | zero =>
    have hx_rep : x = rep x := by
      have h1 := hidx_eq x
      rw [h, zero_nsmul, add_zero] at h1
      exact h1
    have hsub_idx : idx (x - s) = ⟨m - 1, by omega⟩ := by
      symm
      apply hidx_uniq (x - s) ⟨m - 1, by omega⟩
      rw [hrep_sub, ← hx_rep]
      have hms : m • s = 0 := addOrderOf_nsmul_eq_zero s
      have h1 : (m - 1) • s + s = 0 := by
        rw [← succ_nsmul, Nat.sub_add_cancel hm]; exact hms
      grind
    rw [hrep_sub, hsub_idx]
    change y.coeff x = (∑ j ∈ Finset.range 1, y.coeff (rep x + j • s)) +
      (∑ j ∈ Finset.range (m - 1 + 1), y.coeff (rep x + j • s))
    rw [Nat.sub_add_cancel hm, hsum_zero (rep x), add_zero, Finset.sum_range_one, zero_nsmul,
      add_zero, ← hx_rep]
  | succ k =>
    have hk_lt : k < m := by have := (idx x).isLt; omega
    have hsub_idx : idx (x - s) = ⟨k, hk_lt⟩ := by
      symm
      apply hidx_uniq (x - s) ⟨k, hk_lt⟩
      rw [hrep_sub]
      have h1 := hidx_eq x
      rw [h, succ_nsmul] at h1
      grind
    rw [hrep_sub, hsub_idx]
    change y.coeff x =
      (∑ j ∈ Finset.range (k + 1 + 1), y.coeff (rep x + j • s)) +
      (∑ j ∈ Finset.range (k + 1), y.coeff (rep x + j • s))
    rw [Finset.sum_range_succ, add_assoc]
    have hself : y.coeff (rep x + (k + 1) • s) +
        (∑ j ∈ Finset.range (k + 1), y.coeff (rep x + j • s)) =
        (∑ j ∈ Finset.range (k + 1), y.coeff (rep x + j • s)) +
        y.coeff (rep x + (k + 1) • s) := add_comm _ _
    have hcancel : (∑ j ∈ Finset.range (k + 1), y.coeff (rep x + j • s)) +
        (y.coeff (rep x + (k + 1) • s) +
          (∑ j ∈ Finset.range (k + 1), y.coeff (rep x + j • s))) =
        y.coeff (rep x + (k + 1) • s) := by
      rw [hself, ← add_assoc, F2.add_self, zero_add]
    rw [hcancel]
    have hx_eq := hidx_eq x
    rw [h] at hx_eq
    rw [← hx_eq]

end CyclicNorm

section WeightTwoDistance

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem toAlg_eq_single_mul_oneAdd_of_hammingNorm_eq_two {v : G → F2}
    (hv : hammingNorm v = 2) :
    ∃ g s : G, toAlg v = AddMonoidAlgebra.single g (1 : F2) * oneAdd s := by
  classical
  have hcard : (Finset.univ.filter fun g : G => v g ≠ 0).card = 2 := by
    simpa [hammingNorm] using hv
  obtain ⟨g₁, g₂, hg12, hset⟩ := Finset.card_eq_two.1 hcard
  refine ⟨g₁, g₂ - g₁, ?_⟩
  rw [oneAdd, mul_add, mul_one, AddMonoidAlgebra.single_mul_single, mul_one, add_sub_cancel]
  ext g
  rw [coeff_toAlg]
  change v g = (AddMonoidAlgebra.single g₁ (1 : F2)).coeff g +
    (AddMonoidAlgebra.single g₂ (1 : F2)).coeff g
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : g₁ = g
  · subst h1
    have hmem : g₁ ∈ Finset.univ.filter (fun x : G => v x ≠ 0) := by rw [hset]; simp
    have hval : v g₁ = 1 := (F2.eq_zero_or_eq_one (v g₁)).resolve_left (Finset.mem_filter.1 hmem).2
    simp [hval, Ne.symm hg12]
  · by_cases h2 : g₂ = g
    · subst h2
      have hmem : g₂ ∈ Finset.univ.filter (fun x : G => v x ≠ 0) := by rw [hset]; simp
      have hval : v g₂ = 1 :=
        (F2.eq_zero_or_eq_one (v g₂)).resolve_left (Finset.mem_filter.1 hmem).2
      simp [hval, h1]
    · have hnot : g ∉ Finset.univ.filter (fun x : G => v x ≠ 0) := by
        rw [hset]; simp [Ne.symm h1, Ne.symm h2]
      have hval : v g = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ g, hne⟩)
      simp [h1, h2, hval]

private theorem mem_im_hXTranspose_single_weight_two {a b c : AddMonoidAlgebra F2 G}
    {v : G → F2} (hv : hammingNorm v = 2)
    (hbv : b * toAlg v = 0) (hcv : c * toAlg v = 0)
    (hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
      0 = c * u₁ + b * w₁ ∧ 0 = c * v₁ + a * w₁ ∧ toAlg v = a * u₁ + b * v₁)
    (hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
      0 = c * u₂ + b * w₂ ∧ toAlg v = c * v₂ + a * w₂ ∧ 0 = a * u₂ + b * v₂) :
    ∃ μ : AddMonoidAlgebra F2 G, toAlg v = a * μ ∧ 0 = b * μ ∧ 0 = c * μ := by
  obtain ⟨g, s, hvg⟩ := toAlg_eq_single_mul_oneAdd_of_hammingNorm_eq_two hv
  let e : AddMonoidAlgebra F2 G := AddMonoidAlgebra.single g (1 : F2)
  let eInv : AddMonoidAlgebra F2 G := AddMonoidAlgebra.single (-g) (1 : F2)
  have he_inv : eInv * e = 1 := by
    dsimp only [e, eInv]
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
    exact AddMonoidAlgebra.one_def.symm
  have hbu : b * oneAdd s = 0 := by
    grind
  have hcu : c * oneAdd s = 0 := by
    grind
  obtain ⟨u₁, v₁, w₁, h10, h11, h12⟩ := hz1
  obtain ⟨u₂, v₂, w₂, h20, h21, h22⟩ := hz2
  have hz1' : ∃ u₁' v₁' w₁' : AddMonoidAlgebra F2 G,
      0 = c * u₁' + b * w₁' ∧ 0 = c * v₁' + a * w₁' ∧ oneAdd s = a * u₁' + b * v₁' := by
    refine ⟨eInv * u₁, eInv * v₁, eInv * w₁, ?_, ?_, ?_⟩
    · calc
        0 = eInv * (c * u₁ + b * w₁) := by rw [← h10, mul_zero]
        _ = c * (eInv * u₁) + b * (eInv * w₁) := by ring
    · calc
        0 = eInv * (c * v₁ + a * w₁) := by rw [← h11, mul_zero]
        _ = c * (eInv * v₁) + a * (eInv * w₁) := by ring
    · calc
        oneAdd s = (eInv * e) * oneAdd s := by rw [he_inv, one_mul]
        _ = eInv * toAlg v := by rw [hvg, mul_assoc]
        _ = eInv * (a * u₁ + b * v₁) := by rw [h12]
        _ = a * (eInv * u₁) + b * (eInv * v₁) := by ring
  have hz2' : ∃ u₂' v₂' w₂' : AddMonoidAlgebra F2 G,
      0 = c * u₂' + b * w₂' ∧ oneAdd s = c * v₂' + a * w₂' ∧ 0 = a * u₂' + b * v₂' := by
    refine ⟨eInv * u₂, eInv * v₂, eInv * w₂, ?_, ?_, ?_⟩
    · calc
        0 = eInv * (c * u₂ + b * w₂) := by rw [← h20, mul_zero]
        _ = c * (eInv * u₂) + b * (eInv * w₂) := by ring
    · calc
        oneAdd s = (eInv * e) * oneAdd s := by rw [he_inv, one_mul]
        _ = eInv * toAlg v := by rw [hvg, mul_assoc]
        _ = eInv * (c * v₂ + a * w₂) := by rw [h21]
        _ = c * (eInv * v₂) + a * (eInv * w₂) := by ring
    · calc
        0 = eInv * (a * u₂ + b * v₂) := by rw [← h22, mul_zero]
        _ = a * (eInv * u₂) + b * (eInv * v₂) := by ring
  obtain ⟨μ₀, hμa, hμb, hμc⟩ :=
    mem_im_hXTranspose_single_of_periodic_ann two_eq_zero_addMonoidAlgebra
      (cyclicNorm_mul_oneAdd s) (cyclicNorm_mul_self s)
      (fun _ hy => exists_eq_cyclicNorm_mul_of_mul_oneAdd_eq_zero s hy)
      (fun _ hy => exists_eq_oneAdd_mul_of_mul_cyclicNorm_eq_zero s hy)
      hbu hcu hz1' hz2'
  refine ⟨e * μ₀, ?_, ?_, ?_⟩
  · calc
      toAlg v = e * oneAdd s := hvg
      _ = e * (a * μ₀) := by rw [hμa]
      _ = a * (e * μ₀) := by ring
  · calc
      0 = e * (b * μ₀) := by rw [← hμb, mul_zero]
      _ = b * (e * μ₀) := by ring
  · calc
      0 = e * (c * μ₀) := by rw [← hμc, mul_zero]
      _ = c * (e * μ₀) := by ring

/-- Single-block weight-`2` `zOfX` theorem (all finite abelian groups `G`):
if `x ∈ C_Z.dual \ C_X` has total Hamming weight `2` concentrated in a single sector (the other
two sectors are zero), then at least one of its three `zOfX` images is a nontrivial `Z`-logical
of Hamming weight `≤ 2`. -/
theorem exists_zLogical_of_single_block_weight_two [DecidableEq G] {a b c : G → F2}
    {x : Fin 3 × G → F2}
    (hx : x ∈ (groupCode a b c).C_Z.dual) (hnot : x ∉ (groupCode a b c).C_X)
    (hsingle : (hammingNorm (blk x 0) = 2 ∧ blk x 1 = 0 ∧ blk x 2 = 0) ∨
      (blk x 0 = 0 ∧ hammingNorm (blk x 1) = 2 ∧ blk x 2 = 0) ∨
      (blk x 0 = 0 ∧ blk x 1 = 0 ∧ hammingNorm (blk x 2) = 2)) :
    ∃ j : Fin 3,
      zOfX x j ∈ (groupCode a b c).C_X.dual ∧
      zOfX x j ∉ (groupCode a b c).C_Z ∧
      hammingNorm (zOfX x j) + hammingNorm (blk x j) = hammingNorm x := by
  have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
    simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] using hx
  have hker := (hZ_mulVec_eq_zero_iff (circMatrix a) (circMatrix b) (circMatrix c) x).1 hxZ
  by_contra hnone
  push Not at hnone
  have hall : ∀ j : Fin 3, zOfX x j ∈ (groupCode a b c).C_Z := fun j => by
    have hmemX : zOfX x j ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck]
      exact hX_mulVec_zOfX a b c hxZ j
    by_contra hjnot
    exact hnone j hmemX hjnot (hammingNorm_zOfX_add x j)
  have hconv : ∀ (j : Fin 3),
      ∃ u v w : AddMonoidAlgebra F2 G,
        toAlg (rev (blk (zOfX x j) 0)) = toAlg c * u + toAlg b * w ∧
        toAlg (rev (blk (zOfX x j) 1)) = toAlg c * v + toAlg a * w ∧
        toAlg (rev (blk (zOfX x j) 2)) = toAlg a * u + toAlg b * v := fun j => by
    have hj := hall j
    rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hj
    obtain ⟨u, v, w, h0, h1, h2⟩ := hj
    refine ⟨toAlg (rev u), toAlg (rev v), toAlg (rev w), ?_, ?_, ?_⟩
    · have := congrArg (fun t => toAlg (rev t)) h0
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · have := congrArg (fun t => toAlg (rev t)) h1
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
    · have := congrArg (fun t => toAlg (rev t)) h2
      simpa [rev_add, rev_circMatrix_transpose_mulVec, toAlg_circMatrix_mulVec] using this
  have hfinish : (∃ μ : AddMonoidAlgebra F2 G,
      toAlg (blk x 0) = toAlg a * μ ∧
      toAlg (blk x 1) = toAlg b * μ ∧
      toAlg (blk x 2) = toAlg c * μ) → False := by
    rintro ⟨μ, hμ0, hμ1, hμ2⟩
    apply hnot
    rw [groupCode, code, CSSCode.ofCheck_C_X, mem_ofGenerator_hX_iff]
    refine ⟨toAlg.symm μ, ?_, ?_, ?_⟩
    · apply toAlg.injective
      rw [toAlg_circMatrix_mulVec, LinearEquiv.apply_symm_apply]; exact hμ0
    · apply toAlg.injective
      rw [toAlg_circMatrix_mulVec, LinearEquiv.apply_symm_apply]; exact hμ1
    · apply toAlg.injective
      rw [toAlg_circMatrix_mulVec, LinearEquiv.apply_symm_apply]; exact hμ2
  rcases hsingle with ⟨hw0, hx1, hx2⟩ | ⟨hx0, hw1, hx2⟩ | ⟨hx0, hx1, hw2⟩
  · have hcx0 : toAlg c * toAlg (blk x 0) = 0 := by
      have h := congrArg toAlg hker.1
      simpa [hx2, toAlg_circMatrix_mulVec] using h
    have hbx0 : toAlg b * toAlg (blk x 0) = 0 := by
      have h := congrArg toAlg hker.2.2
      simpa [hx1, toAlg_circMatrix_mulVec] using h
    have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₁ + toAlg b * w₁ ∧
        0 = toAlg c * v₁ + toAlg a * w₁ ∧
        toAlg (blk x 0) = toAlg a * u₁ + toAlg b * v₁ := by
      simpa [zOfX, hx2] using hconv 1
    have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₂ + toAlg b * w₂ ∧
        toAlg (blk x 0) = toAlg c * v₂ + toAlg a * w₂ ∧
        0 = toAlg a * u₂ + toAlg b * v₂ := by
      simpa [zOfX, hx1] using hconv 2
    obtain ⟨μ, h0, h1, h2⟩ := mem_im_hXTranspose_single_weight_two hw0 hbx0 hcx0 hz1 hz2
    exact hfinish ⟨μ, h0, by rw [hx1, map_zero]; exact h1, by rw [hx2, map_zero]; exact h2⟩
  · have hcx1 : toAlg c * toAlg (blk x 1) = 0 := by
      have h := congrArg toAlg hker.2.1
      simpa [hx2, toAlg_circMatrix_mulVec] using h
    have hax1 : toAlg a * toAlg (blk x 1) = 0 := by
      have h := congrArg toAlg hker.2.2
      simpa [hx0, toAlg_circMatrix_mulVec] using h
    have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₁ + toAlg a * w₁ ∧
        0 = toAlg c * v₁ + toAlg b * w₁ ∧
        toAlg (blk x 1) = toAlg b * u₁ + toAlg a * v₁ := by
      obtain ⟨u₀, v₀, w₀, h0, h1, h2⟩ := hconv 0
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx2, map_zero] at h0 h1 h2
      exact ⟨v₀, u₀, w₀, h1, h0, by rw [h2]; ring⟩
    have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
        0 = toAlg c * u₂ + toAlg a * w₂ ∧
        toAlg (blk x 1) = toAlg c * v₂ + toAlg b * w₂ ∧
        0 = toAlg b * u₂ + toAlg a * v₂ := by
      obtain ⟨u₂, v₂, w₂, h0, h1, h2⟩ := hconv 2
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx0, map_zero] at h0 h1 h2
      exact ⟨v₂, u₂, w₂, h1, h0, by rw [h2]; ring⟩
    obtain ⟨μ, h1, h0, h2⟩ := mem_im_hXTranspose_single_weight_two hw1 hax1 hcx1 hz1 hz2
    exact hfinish ⟨μ, by rw [hx0, map_zero]; exact h0, h1, by rw [hx2, map_zero]; exact h2⟩
  · have hax2 : toAlg a * toAlg (blk x 2) = 0 := by
      have h := congrArg toAlg hker.1
      simpa [hx0, toAlg_circMatrix_mulVec] using h
    have hbx2 : toAlg b * toAlg (blk x 2) = 0 := by
      have h := congrArg toAlg hker.2.1
      simpa [hx1, toAlg_circMatrix_mulVec] using h
    have hz1 : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
        0 = toAlg a * u₁ + toAlg b * w₁ ∧
        0 = toAlg a * v₁ + toAlg c * w₁ ∧
        toAlg (blk x 2) = toAlg c * u₁ + toAlg b * v₁ := by
      obtain ⟨u₁, v₁, w₁, h0, h1, h2⟩ := hconv 1
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx0, map_zero] at h0 h1 h2
      exact ⟨u₁, w₁, v₁, h2, by rw [h1]; ring, h0⟩
    have hz2 : ∃ u₂ v₂ w₂ : AddMonoidAlgebra F2 G,
        0 = toAlg a * u₂ + toAlg b * w₂ ∧
        toAlg (blk x 2) = toAlg a * v₂ + toAlg c * w₂ ∧
        0 = toAlg c * u₂ + toAlg b * v₂ := by
      obtain ⟨u₀, v₀, w₀, h0, h1, h2⟩ := hconv 0
      simp only [zOfX, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, rev_zero, rev_rev,
        hx1, map_zero] at h0 h1 h2
      exact ⟨u₀, w₀, v₀, h2, by rw [h1]; ring, h0⟩
    obtain ⟨μ, h2, h1, h0⟩ := mem_im_hXTranspose_single_weight_two hw2 hbx2 hax2 hz1 hz2
    exact hfinish ⟨μ, by rw [hx0, map_zero]; exact h0, by rw [hx1, map_zero]; exact h1, h2⟩

/-- `d_X ≤ 2 ⇒ d_Z ≤ d_X` across all finite abelian groups `G` (Menon et al.
arXiv:2508.10714v2, Theorem `thm::dzdx`, with no restriction on `|G|`, `|G[2]|`, or principality):
for every finite abelian group `G` and every `a, b, c : G → F2`, if
`(groupCode a b c).xDistance ≤ 2`, then `(groupCode a b c).zDistance ≤ (groupCode a b c).xDistance`.
-/
theorem zDistance_le_xDistance_of_xDistance_le_two [DecidableEq G] {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have h1le : (1 : ℕ∞) ≤ (groupCode a b c).xDistance := by
    rw [CSSCode.xDistance, le_iInf_iff]
    rintro ⟨x, _, hnot⟩
    have hxne : x ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
    exact_mod_cast hammingNorm_pos_iff.2 hxne
  have hcases : (groupCode a b c).xDistance = 1 ∨ (groupCode a b c).xDistance = 2 := by
    cases hd : (groupCode a b c).xDistance with
    | top => rw [hd] at hxle; exact absurd hxle (by decide)
    | coe d =>
      rw [hd] at h1le hxle
      have h1 : 1 ≤ d := by exact_mod_cast h1le
      have h2 : d ≤ 2 := by exact_mod_cast hxle
      have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  rcases hcases with hx1 | hx2
  · exact zDistance_le_xDistance_of_xDistance_eq_one hx1
  · have hex : ∃ x : Fin 3 × G → F2,
        x ∈ (groupCode a b c).C_Z.dual ∧ x ∉ (groupCode a b c).C_X ∧ hammingNorm x = 2 := by
      by_contra hnone
      push Not at hnone
      have hge3 : (3 : ℕ∞) ≤ (groupCode a b c).xDistance := by
        rw [CSSCode.xDistance, le_iInf_iff]
        rintro ⟨x, hx, hnot⟩
        have hle2 : (2 : ℕ∞) ≤ hammingNorm x := hx2 ▸ CSSCode.xDistance_le hx hnot
        have h2le : 2 ≤ hammingNorm x := by exact_mod_cast hle2
        have hne2 : hammingNorm x ≠ 2 := hnone x hx hnot
        exact_mod_cast (by omega : 3 ≤ hammingNorm x)
      rw [hx2] at hge3
      exact absurd hge3 (by decide)
    obtain ⟨x, hx, hnot, hwx⟩ := hex
    have hxZ : hZ (circMatrix a) (circMatrix b) (circMatrix c) *ᵥ x = 0 := by
      simpa [groupCode, code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] using hx
    have hsum := hammingNorm_eq_sum_blk x
    rw [hwx] at hsum
    by_cases h1 : hammingNorm (blk x 0) = 1 ∨ hammingNorm (blk x 1) = 1 ∨
        hammingNorm (blk x 2) = 1
    · rcases h1 with hw | hw | hw
      · exact zDistance_le_xDistance_of_isPrincipalTriple
          (isPrincipalTriple_of_ker_hZ_weight_one hxZ 0 hw)
      · exact zDistance_le_xDistance_of_isPrincipalTriple
          (isPrincipalTriple_of_ker_hZ_weight_one hxZ 1 hw)
      · exact zDistance_le_xDistance_of_isPrincipalTriple
          (isPrincipalTriple_of_ker_hZ_weight_one hxZ 2 hw)
    · push Not at h1
      have hsingle : (hammingNorm (blk x 0) = 2 ∧ blk x 1 = 0 ∧ blk x 2 = 0) ∨
          (blk x 0 = 0 ∧ hammingNorm (blk x 1) = 2 ∧ blk x 2 = 0) ∨
          (blk x 0 = 0 ∧ blk x 1 = 0 ∧ hammingNorm (blk x 2) = 2) := by
        have hsplit : (hammingNorm (blk x 0) = 2 ∧ hammingNorm (blk x 1) = 0 ∧
              hammingNorm (blk x 2) = 0) ∨
            (hammingNorm (blk x 0) = 0 ∧ hammingNorm (blk x 1) = 2 ∧
              hammingNorm (blk x 2) = 0) ∨
            (hammingNorm (blk x 0) = 0 ∧ hammingNorm (blk x 1) = 0 ∧
              hammingNorm (blk x 2) = 2) := by omega
        rcases hsplit with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
        · exact Or.inl ⟨a0, hammingNorm_eq_zero.1 a1, hammingNorm_eq_zero.1 a2⟩
        · exact Or.inr (Or.inl ⟨hammingNorm_eq_zero.1 a0, a1, hammingNorm_eq_zero.1 a2⟩)
        · exact Or.inr (Or.inr ⟨hammingNorm_eq_zero.1 a0, hammingNorm_eq_zero.1 a1, a2⟩)
      obtain ⟨j, hjX, hjnot, hjw⟩ :=
        exists_zLogical_of_single_block_weight_two hx hnot hsingle
      have hle : (groupCode a b c).zDistance ≤ (hammingNorm (zOfX x j) : ℕ∞) :=
        CSSCode.zDistance_le hjX hjnot
      have hwj_le : hammingNorm (zOfX x j) ≤ 2 := by omega
      rw [hx2]
      exact hle.trans (by exact_mod_cast hwj_le)

/-- Under `d_X ≤ 2` over any finite abelian group `G`, the overall distance equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_xDistance_le_two [DecidableEq G] {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_of_xDistance_le_two hxle)]

/-- Any hypothetical abelian tricycle counterexample to `d_Z ≤ d_X` must have `3 ≤ d_X`
(strictly separating abelian tricycle codes from general commuting-matrix tricycle codes, which
fail already at `d_X = 1 < 2 = d_Z`). -/
theorem three_le_xDistance_of_xDistance_lt_zDistance [DecidableEq G] {a b c : G → F2}
    (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    (3 : ℕ∞) ≤ (groupCode a b c).xDistance := by
  by_contra hnot
  have hle2 : (groupCode a b c).xDistance ≤ 2 := by
    cases hd : (groupCode a b c).xDistance with
    | top => rw [hd] at hnot; exact absurd le_top hnot
    | coe d =>
      rw [hd] at hnot
      have : ¬ 3 ≤ d := fun h => hnot (by exact_mod_cast h)
      exact_mod_cast (by omega : d ≤ 2)
  exact not_lt_of_ge (zDistance_le_xDistance_of_xDistance_le_two hle2) hlt

/-- `d_X ≤ 3 ⇒ d_Z ≤ d_X` on every finite abelian 2-group `G`:
combining `d_X ≤ 2 ⇒ d_Z ≤ d_X` with the 2-group odd-`d_X` theorem shows that every
tricycle code with `d_X ≤ 3` on any finite abelian 2-group satisfies `d_Z ≤ d_X`. -/
theorem zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h2 : (groupCode a b c).xDistance ≤ 2
  · exact zDistance_le_xDistance_of_xDistance_le_two h2
  · have h3 : (groupCode a b c).xDistance = 3 := by
      cases hd : (groupCode a b c).xDistance with
      | top => rw [hd] at hxle; exact absurd hxle (by decide)
      | coe d =>
        rw [hd] at hxle h2
        have hle3 : d ≤ 3 := by exact_mod_cast hxle
        have hnot2 : ¬ d ≤ 2 := fun h => h2 (by exact_mod_cast h)
        have hd3 : d = 3 := by omega
        exact_mod_cast hd3
    exact (zDistance_le_xDistance_of_twoGroup_of_xDistance_odd hexp h3 ⟨1, rfl⟩).2

/-- Under `d_X ≤ 3` on any finite abelian 2-group `G`, the overall distance equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_twoGroup_of_xDistance_le_three [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hxle : (groupCode a b c).xDistance ≤ 3) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode,
    min_eq_right (zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three hexp hxle)]

/-- Any hypothetical counterexample to `d_Z ≤ d_X` on a finite abelian 2-group must have
even `X`-distance `d_X ≥ 4`. -/
theorem four_le_xDistance_of_twoGroup_of_xDistance_lt_zDistance [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hlt : (groupCode a b c).xDistance < (groupCode a b c).zDistance) :
    (4 : ℕ∞) ≤ (groupCode a b c).xDistance ∧
      ∀ d : ℕ, (groupCode a b c).xDistance = d → Even d := by
  constructor
  · by_contra hnot
    have hle3 : (groupCode a b c).xDistance ≤ 3 := by
      cases hd : (groupCode a b c).xDistance with
      | top => rw [hd] at hnot; exact absurd le_top hnot
      | coe d =>
        rw [hd] at hnot
        have : ¬ 4 ≤ d := fun h => hnot (by exact_mod_cast h)
        exact_mod_cast (by omega : d ≤ 3)
    exact not_lt_of_ge (zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three hexp hle3) hlt
  · intro d hd
    by_contra hnotEv
    have hodd : Odd d := Nat.not_even_iff_odd.1 hnotEv
    exact not_lt_of_ge (zDistance_le_xDistance_of_twoGroup_of_xDistance_odd hexp hd hodd).2 hlt

end WeightTwoDistance

end WeightTwoUniversal

end Tricycle
