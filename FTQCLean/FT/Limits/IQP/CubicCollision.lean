/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.IQP.XEB
import Mathlib.Algebra.Order.Chebyshev

/-!
# Second moments of random `{CCZ, CZ, Z}` IQP circuits

Bluvstein et al., arXiv:2312.03982, Methods, *Classically hard circuits with [[8,3,2]] codes*:
IQP circuits "with randomly applied `{CCZ, CZ, Z}` gates (random degree-3 polynomials)", whose
ideal XEB is "the uniform-IQP value of 2"; arXiv:2404.19005, App. *Statistical model for second
moment quantities of IQP circuits*, Corollary `cor:bremner anticoncentration`.

`FT/Limits/IQP/Collision.lean` computes the average collision probability of uniformly random
degree-2 IQP circuits. Here the cubic part `c` is arbitrary and fixed and only the degree-≤2 part
`(a, b)` is averaged: the result is the same, because the cubic sums `∑_i z_{ik} z_{il} z_{im}`
vanish on every quadruple that survives the degree-2 average (all bit columns of such a
quadruple lie in one of the planes `z₁ = z₂, z₃ = z₄`, … , on which bits come in equal pairs).

## Main statements

* `IQP.cubicSum_eq_zero_of_goodQuad`: on surviving quadruples the cubic sums vanish.
* `IQP.avgCollisionCubic_eq`: for every fixed cubic part `c`,
  `E_{a,b} ∑_x p(x)² = 3·2^{-n} − 2^{-2n+1}`.
* `IQP.avgCollision3_eq`: the same for uniformly random degree-3 polynomials (uniformly random
  `{CCZ, CZ, Z}` circuits).
* `IQP.avgIdealXEB3_eq`: their average ideal XEB is `2 − 2^{1−N}` (the "uniform-IQP value of
  2").
* `IQP.avgProb_eq`, `IQP.avgProbSq_eq`: the first and second moments of a single output
  probability, `E p(x) = 2^{-n}` and `E p(x)² = 2^{-n}(3·2^{-n} − 2^{-2n+1})`, for every `x`.
* `IQP.paleyZygmund`, `IQP.anticoncentration`: by the Paley–Zygmund inequality, for every fixed
  cubic part, output `x` and `0 ≤ θ ≤ 1`, at least a fraction `(1 − θ)² / (3 − 2^{1−n})` of the
  degree-≤2 parts give `p(x) > θ 2^{-n}`.
* `IQP.xeb_mix_uniform`: under global white noise `q = F p + (1 − F) u` the XEB is `F` times its
  ideal value.

The source's anticoncentration evidence for the *hypercube* ensemble (ED Fig. 8a) is numerical,
and its convergence to the uniform ensemble is cited from Kalinowski et al.; neither is
formalized. The statements here are for the uniform ensembles.
-/

open Finset

namespace IQP

variable {n : ℕ}

/-- The degree-3 monomials `z_k z_l z_m` of `z`. -/
def cub (z : Fin n → F2) : Fin n × Fin n × Fin n → F2 := fun p => z p.1 * z p.2.1 * z p.2.2

/-- `cubicPhase` in terms of `cub`. -/
theorem cubicPhase_eq (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2)
    (b : Fin n × Fin n → F2) (z : Fin n → F2) :
    cubicPhase c a b z = c ⬝ᵥ cub z + phase a b z :=
  rfl

/-- Triple products of columns in one of the three planes sum to zero (finite check). -/
private theorem p1_cub : ∀ u v w : Fin 4 → F2, P1 u → P1 v → P1 w →
    ∑ i, u i * v i * w i = 0 := by decide

/-- Triple products of columns in the second plane sum to zero (finite check). -/
private theorem p2_cub : ∀ u v w : Fin 4 → F2, P2 u → P2 v → P2 w →
    ∑ i, u i * v i * w i = 0 := by decide

/-- Triple products of columns in the third plane sum to zero (finite check). -/
private theorem p3_cub : ∀ u v w : Fin 4 → F2, P3 u → P3 v → P3 w →
    ∑ i, u i * v i * w i = 0 := by decide

/-- **The cubic sums vanish on surviving quadruples**: if `∑ z_i = 0` and
`∑_i z_{ik} z_{il} = 0` for all `k, l`, then `∑_i z_{ik} z_{il} z_{im} = 0` for all `k, l, m`. -/
theorem cubicSum_eq_zero_of_goodQuad {Z : Fin 4 → Fin n → F2} (hZ : GoodQuad Z) :
    ∑ i, cub (Z i) = 0 := by
  funext p
  simp only [Finset.sum_apply, cub, Pi.zero_apply]
  rcases (goodQuad_iff_planes Z).1 hZ with h | h | h
  · exact p1_cub _ _ _ (h p.1) (h p.2.1) (h p.2.2)
  · exact p2_cub _ _ _ (h p.1) (h p.2.1) (h p.2.2)
  · exact p3_cub _ _ _ (h p.1) (h p.2.1) (h p.2.2)

/-- The average collision probability over the degree-≤2 part `(a, b)` of IQP circuits with
the fixed cubic part `c`. -/
noncomputable def avgCollisionCubic (c : Fin n × Fin n × Fin n → F2) : ℝ :=
  ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ *
    ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, ∑ x : Fin n → F2,
      probOf (cubicPhase c a b) x ^ 2

/-- The phase sum of a quadruple. -/
private theorem sum_cubicPhase (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2)
    (b : Fin n × Fin n → F2) (x : Fin n → F2) (Z : Fin 4 → Fin n → F2) :
    ∑ i, (cubicPhase c a b (Z i) + x ⬝ᵥ Z i) =
      c ⬝ᵥ (∑ i, cub (Z i)) + b ⬝ᵥ (∑ i, quad (Z i)) + a ⬝ᵥ (∑ i, Z i) +
        x ⬝ᵥ (∑ i, Z i) := by
  simp only [cubicPhase_eq, phase, dotProduct_sum, Finset.sum_add_distrib]
  ring

/-- **Collision probability with a fixed cubic part** (arXiv:2404.19005, Corollary
`cor:bremner anticoncentration`, extended to a fixed `CCZ` layer): for every cubic part `c`,
`E_{a,b} ∑_x p(x)² = 3·2^{-n} − 2^{-2n+1}`, where `a ∈ F₂^n`, `b ∈ F₂^{n×n}` are uniform. -/
theorem avgCollisionCubic_eq (c : Fin n × Fin n × Fin n → F2) :
    avgCollisionCubic c = 3 / 2 ^ n - 2 / 2 ^ (2 * n) := by
  classical
  have hx4 : ∀ (a : Fin n → F2) (b : Fin n × Fin n → F2) (x : Fin n → F2),
      probOf (cubicPhase c a b) x ^ 2 = ((2 : ℝ) ^ n)⁻¹ ^ 4 *
      ∑ Z : Fin 4 → Fin n → F2, sgn (c ⬝ᵥ (∑ i, cub (Z i))) *
        sgn (b ⬝ᵥ (∑ i, quad (Z i))) * sgn (a ⬝ᵥ (∑ i, Z i)) * sgn (x ⬝ᵥ (∑ i, Z i)) := by
    intro a b x
    rw [probOf, ampOf, ← pow_mul, mul_pow, sum_pow', Fintype.piFinset_univ]
    congr 1
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← sgn_sum, sum_cubicPhase, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
  have hsx : ∀ (a : Fin n → F2) (b : Fin n × Fin n → F2),
      ∑ x : Fin n → F2, ∑ Z : Fin 4 → Fin n → F2, sgn (c ⬝ᵥ (∑ i, cub (Z i))) *
        sgn (b ⬝ᵥ (∑ i, quad (Z i))) * sgn (a ⬝ᵥ (∑ i, Z i)) * sgn (x ⬝ᵥ (∑ i, Z i)) =
      ∑ Z : Fin 4 → Fin n → F2, sgn (c ⬝ᵥ (∑ i, cub (Z i))) * sgn (a ⬝ᵥ (∑ i, Z i)) *
        (sgn (b ⬝ᵥ (∑ i, quad (Z i))) * (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) := by
    intro a b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finset.mul_sum, sum_sgn_dotProduct, Fintype.card_fin]
    ring
  have hsb : ∀ a : Fin n → F2,
      ∑ b : Fin n × Fin n → F2, ∑ Z : Fin 4 → Fin n → F2, sgn (c ⬝ᵥ (∑ i, cub (Z i))) *
        sgn (a ⬝ᵥ (∑ i, Z i)) *
        (sgn (b ⬝ᵥ (∑ i, quad (Z i))) * (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) =
      ∑ Z : Fin 4 → Fin n → F2, sgn (c ⬝ᵥ (∑ i, cub (Z i))) * sgn (a ⬝ᵥ (∑ i, Z i)) *
        ((if ∑ i, quad (Z i) = 0 then (2 : ℝ) ^ (n * n) else 0) *
          (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_sgn_dotProduct, Fintype.card_prod,
      Fintype.card_fin]
  have hsa : ∑ a : Fin n → F2, ∑ Z : Fin 4 → Fin n → F2, sgn (c ⬝ᵥ (∑ i, cub (Z i))) *
        sgn (a ⬝ᵥ (∑ i, Z i)) *
        ((if ∑ i, quad (Z i) = 0 then (2 : ℝ) ^ (n * n) else 0) *
          (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0)) =
      ∑ Z : Fin 4 → Fin n → F2,
        if GoodQuad Z then (2 : ℝ) ^ n * (2 ^ (n * n) * 2 ^ n) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ => ?_
    simp_rw [mul_comm (sgn (c ⬝ᵥ (∑ i, cub (Z i)))), mul_assoc]
    rw [← Finset.sum_mul, sum_sgn_dotProduct, Fintype.card_fin]
    by_cases hZ : GoodQuad Z
    · simp only [hZ, ↓reduceIte]
      rw [cubicSum_eq_zero_of_goodQuad hZ, dotProduct_zero, AddChar.map_zero_eq_one]
      obtain ⟨h1, h2⟩ := hZ
      simp [h1, h2]
    · simp only [hZ, ↓reduceIte]
      unfold GoodQuad at hZ
      split_ifs <;> simp_all
  have hcard := card_goodQuad_add n
  have hcard' : ((univ.filter (GoodQuad (n := n))).card : ℝ) = 3 * 4 ^ n - 2 * 2 ^ n := by
    have : ((univ.filter (GoodQuad (n := n))).card : ℝ) + 2 * 2 ^ n = 3 * 4 ^ n := by
      exact_mod_cast hcard
    linarith
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2n : (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [avgCollisionCubic]
  simp_rw [hx4, ← Finset.mul_sum, hsx, hsb]
  rw [hsa, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    hcard', h4, h2n]
  have ht : (0 : ℝ) < 2 ^ n := by positivity
  have hs : (0 : ℝ) < 2 ^ (n * n) := by positivity
  field_simp

/-- The average collision probability of uniformly random degree-3 IQP circuits, i.e. of
circuits of uniformly random `{CCZ, CZ, Z}` gates (arXiv:2312.03982, Methods). -/
noncomputable def avgCollision3 (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (n * n * n))⁻¹ * ∑ c : Fin n × Fin n × Fin n → F2, avgCollisionCubic c

/-- **Collision probability of uniformly random degree-3 IQP circuits** (arXiv:2312.03982,
Methods, "random degree-3 polynomials"; arXiv:2404.19005, Corollary
`cor:bremner anticoncentration`): `E_f ∑_x p_f(x)² = 3·2^{-n} − 2^{-2n+1}`. -/
theorem avgCollision3_eq (n : ℕ) : avgCollision3 n = 3 / 2 ^ n - 2 / 2 ^ (2 * n) := by
  rw [avgCollision3]
  simp_rw [avgCollisionCubic_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  have : (0 : ℝ) < 2 ^ (n * n * n) := by positivity
  rw [show n * (n * n) = n * n * n by ring]
  field_simp

/-- **The average ideal XEB of uniformly random `{CCZ, CZ, Z}` IQP circuits** is
`2 − 2^{1−N}` (arXiv:2312.03982, Methods: the ideal XEB approaches "the uniform-IQP value of
2"). -/
theorem avgIdealXEB3_eq (n : ℕ) :
    ((2 : ℝ) ^ (n * n * n))⁻¹ * ∑ c : Fin n × Fin n × Fin n → F2,
      ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ * ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2,
        xeb (probOf (cubicPhase c a b)) (probOf (cubicPhase c a b)) =
      2 - 2 / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h2' : (0 : ℝ) < 2 ^ (n * n) := by positivity
  have hc : ∀ c : Fin n × Fin n × Fin n → F2,
      ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ * ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2,
        xeb (probOf (cubicPhase c a b)) (probOf (cubicPhase c a b)) = 2 - 2 / 2 ^ n := by
    intro c
    have hcol := avgCollisionCubic_eq c
    rw [avgCollisionCubic] at hcol
    generalize hS : ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, ∑ x : Fin n → F2,
      probOf (cubicPhase c a b) x ^ 2 = S at hcol
    have hsum : ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2,
        xeb (probOf (cubicPhase c a b)) (probOf (cubicPhase c a b)) =
        2 ^ n * S - 2 ^ n * 2 ^ (n * n) := by
      simp only [xeb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← hS, ← sq]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      push_cast
      ring
    rw [hsum]
    have hS' : S = (3 / 2 ^ n - 2 / 2 ^ (2 * n)) * (2 ^ n * 2 ^ (n * n)) := by
      rw [← hcol]; field_simp
    rw [hS', show (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n by rw [two_mul, pow_add]]
    field_simp
    ring
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  rw [show n * (n * n) = n * n * n by ring]
  have : (0 : ℝ) < 2 ^ (n * n * n) := by positivity
  field_simp

/-! ### Moments of one output probability -/

/-- Shifting the linear part by `x` moves the output `x` to `0`. -/
theorem probOf_cubicPhase_add (c : Fin n × Fin n × Fin n → F2) (a : Fin n → F2)
    (b : Fin n × Fin n → F2) (x : Fin n → F2) :
    probOf (cubicPhase c a b) x = probOf (cubicPhase c (a + x) b) 0 := by
  simp only [probOf, ampOf, cubicPhase_eq, phase, add_dotProduct, zero_dotProduct, add_zero,
    dotProduct_comm x]
  congr 3
  funext z
  ring_nf

/-- The average over the linear part of a function of `p(x)` does not depend on `x`. -/
theorem sum_probOf_eq_sum_zero (c : Fin n × Fin n × Fin n → F2) (b : Fin n × Fin n → F2)
    (h : ℝ → ℝ) (x : Fin n → F2) :
    ∑ a : Fin n → F2, h (probOf (cubicPhase c a b) x) =
      ∑ a : Fin n → F2, h (probOf (cubicPhase c a b) 0) := by
  simp_rw [probOf_cubicPhase_add c _ b x]
  exact Fintype.sum_equiv (Equiv.addRight x) _ _ fun a => rfl

/-- **First moment of one output probability** (arXiv:2404.19005, App. *Statistical model*):
for every cubic part `c` and every output `x`, `E_{a,b} p(x) = 2^{-n}`. -/
theorem avgProb_eq (c : Fin n × Fin n × Fin n → F2) (x : Fin n → F2) :
    ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ *
      ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, probOf (cubicPhase c a b) x =
      (2 ^ n)⁻¹ := by
  have key : ∀ b : Fin n × Fin n → F2,
      (2 : ℝ) ^ n * ∑ a : Fin n → F2, probOf (cubicPhase c a b) x = 2 ^ n := by
    intro b
    have hshift : ∀ y, ∑ a : Fin n → F2, probOf (cubicPhase c a b) y =
        ∑ a : Fin n → F2, probOf (cubicPhase c a b) 0 := fun y =>
      sum_probOf_eq_sum_zero c b id y
    have hcard : ((Fintype.card (Fin n → F2) : ℕ) : ℝ) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; push_cast; ring
    rw [hshift x]
    calc (2 : ℝ) ^ n * ∑ a : Fin n → F2, probOf (cubicPhase c a b) 0
        = ∑ y : Fin n → F2, ∑ a : Fin n → F2, probOf (cubicPhase c a b) 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ∑ y : Fin n → F2, ∑ a : Fin n → F2, probOf (cubicPhase c a b) y :=
          Finset.sum_congr rfl fun y _ => (hshift y).symm
      _ = ∑ a : Fin n → F2, ∑ y : Fin n → F2, probOf (cubicPhase c a b) y := Finset.sum_comm
      _ = ∑ a : Fin n → F2, (1 : ℝ) := Finset.sum_congr rfl fun a _ => sum_probOf _
      _ = 2 ^ n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h2' : (0 : ℝ) < 2 ^ (n * n) := by positivity
  rw [Finset.sum_comm]
  have : ∑ b : Fin n × Fin n → F2, ∑ a : Fin n → F2, probOf (cubicPhase c a b) x =
      ∑ b : Fin n × Fin n → F2, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have := key b
    field_simp at this ⊢
    linarith
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one]
  push_cast
  field_simp

/-- **Second moment of one output probability** (arXiv:2404.19005, App. *Statistical model*):
for every cubic part `c` and every output `x`,
`E_{a,b} p(x)² = 2^{-n} (3·2^{-n} − 2^{-2n+1})`. -/
theorem avgProbSq_eq (c : Fin n × Fin n × Fin n → F2) (x : Fin n → F2) :
    ((2 : ℝ) ^ n * 2 ^ (n * n))⁻¹ *
      ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, probOf (cubicPhase c a b) x ^ 2 =
      (2 ^ n)⁻¹ * (3 / 2 ^ n - 2 / 2 ^ (2 * n)) := by
  have hcol := avgCollisionCubic_eq c
  rw [avgCollisionCubic] at hcol
  have hx : ∀ y : Fin n → F2, ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2,
      probOf (cubicPhase c a b) y ^ 2 =
      ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, probOf (cubicPhase c a b) 0 ^ 2 := by
    intro y
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => sum_probOf_eq_sum_zero c b (· ^ 2) y
  have hall : ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, ∑ y : Fin n → F2,
      probOf (cubicPhase c a b) y ^ 2 =
      2 ^ n * ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, probOf (cubicPhase c a b) x ^ 2 := by
    have : ∑ a : Fin n → F2, ∑ b : Fin n × Fin n → F2, ∑ y : Fin n → F2,
        probOf (cubicPhase c a b) y ^ 2 = ∑ y : Fin n → F2, ∑ a : Fin n → F2,
          ∑ b : Fin n × Fin n → F2, probOf (cubicPhase c a b) y ^ 2 := by
      calc _ = ∑ a : Fin n → F2, ∑ y : Fin n → F2, ∑ b : Fin n × Fin n → F2,
            probOf (cubicPhase c a b) y ^ 2 := Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [this, Finset.sum_congr rfl fun y _ => hx y, hx x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  rw [hall] at hcol
  rw [← hcol]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  field_simp

/-! ### Anticoncentration -/

/-- **Paley–Zygmund inequality** for a uniform average over a finite set: for
`0 ≤ t` with `|Ω| t ≤ ∑ X`, `(∑ X − |Ω| t)² ≤ |{X > t}| · ∑ X²`. -/
theorem paleyZygmund {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : (Fintype.card Ω : ℝ) * t ≤ ∑ ω, X ω) :
    (∑ ω, X ω - Fintype.card Ω * t) ^ 2 ≤
      (univ.filter fun ω => t < X ω).card * ∑ ω, X ω ^ 2 := by
  classical
  set A := univ.filter fun ω => t < X ω
  have h1 : ∑ ω, X ω ≤ Fintype.card Ω * t + ∑ ω ∈ A, X ω := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun ω => t < X ω)]
    have hB : ∑ ω ∈ univ.filter (fun ω => ¬ t < X ω), X ω ≤ Fintype.card Ω * t := by
      calc ∑ ω ∈ univ.filter (fun ω => ¬ t < X ω), X ω
          ≤ ∑ ω ∈ univ.filter (fun ω => ¬ t < X ω), t :=
            Finset.sum_le_sum fun ω hω => not_lt.1 (Finset.mem_filter.1 hω).2
        _ ≤ ∑ ω : Ω, t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => ht0
        _ = Fintype.card Ω * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have h2 : (∑ ω ∈ A, X ω) ^ 2 ≤ A.card * ∑ ω, X ω ^ 2 := by
    calc (∑ ω ∈ A, X ω) ^ 2 ≤ A.card * ∑ ω ∈ A, X ω ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ A.card * ∑ ω, X ω ^ 2 := by
        gcongr
        exact Finset.subset_univ _
  calc (∑ ω, X ω - Fintype.card Ω * t) ^ 2 ≤ (∑ ω ∈ A, X ω) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ ≤ _ := h2

/-- **Anticoncentration of IQP circuits with a fixed cubic part** (arXiv:2312.03982, Methods
and ED Fig. 8a, "anti-concentration"; arXiv:2404.19005, Corollary
`cor:bremner anticoncentration`; Bremner–Montanaro–Shepherd, Quantum 1, 8 (2017)): for every
cubic part `c`, output `x` and `0 ≤ θ ≤ 1`, the fraction of degree-≤2 parts `(a, b)` with
`p(x) > θ 2^{-n}` is at least `(1 − θ)² / (3 − 2^{1−n})`, written without division. -/
theorem anticoncentration (c : Fin n × Fin n × Fin n → F2) (x : Fin n → F2) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (2 ^ n * 2 ^ (n * n)) ≤
      (3 - 2 / 2 ^ n) * (univ.filter fun ab : (Fin n → F2) × (Fin n × Fin n → F2) =>
        θ / 2 ^ n < probOf (cubicPhase c ab.1 ab.2) x).card := by
  set N : ℝ := 2 ^ n * 2 ^ (n * n) with hN
  set m : ℝ := 2 ^ n with hm
  have hm0 : 0 < m := by positivity
  have hN0 : 0 < N := by positivity
  have hcard : (Fintype.card ((Fin n → F2) × (Fin n × Fin n → F2)) : ℝ) = N := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, ZMod.card]
    push_cast
    rfl
  have hs1 : ∑ ab : (Fin n → F2) × (Fin n × Fin n → F2),
      probOf (cubicPhase c ab.1 ab.2) x = N / m := by
    rw [Fintype.sum_prod_type]
    have := avgProb_eq c x
    rw [← hN, ← hm] at this
    field_simp at this ⊢
    linarith
  have hs2 : ∑ ab : (Fin n → F2) × (Fin n × Fin n → F2),
      probOf (cubicPhase c ab.1 ab.2) x ^ 2 = N / m * (3 / m - 2 / m ^ 2) := by
    rw [Fintype.sum_prod_type]
    have := avgProbSq_eq c x
    rw [← hN, ← hm, show (2 : ℝ) ^ (2 * n) = m ^ 2 by rw [hm, ← pow_mul, mul_comm]] at this
    field_simp at this ⊢
    linarith
  have hpz := paleyZygmund (fun ab : (Fin n → F2) × (Fin n × Fin n → F2) =>
    probOf (cubicPhase c ab.1 ab.2) x) (t := θ / m)
    (div_nonneg hθ0 hm0.le) (by
      rw [hcard, hs1, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) hm0.le)
  rw [hcard, hs1, hs2] at hpz
  set A : ℝ := ((univ.filter fun ab : (Fin n → F2) × (Fin n × Fin n → F2) =>
    θ / m < probOf (cubicPhase c ab.1 ab.2) x).card : ℝ)
  have hlhs : (N / m - N * (θ / m)) ^ 2 = N / m * (N * (1 - θ) ^ 2 / m) := by
    field_simp
  have hrhs : A * (N / m * (3 / m - 2 / m ^ 2)) = N / m * ((3 - 2 / m) * A / m) := by
    field_simp
  rw [hlhs, hrhs] at hpz
  have hpz' := le_of_mul_le_mul_left hpz (by positivity)
  rw [div_le_div_iff_of_pos_right hm0] at hpz'
  linarith

/-! ### XEB under global white noise -/

/-- **XEB is linear in the measured distribution**: for a mixture `q = F p' + (1 − F) u` of a
distribution `p'` with the uniform distribution `u`,
`XEB(p, q) = F · XEB(p, p')` when `∑ p = 1` (arXiv:2312.03982, Methods: "if noise overwhelms the
circuit, the measured distribution will be uniform, and the measured XEB will be 0"; with
`p' = p` the normalized XEB `XEB(p, q) / XEB(p, p)` is the weight `F`). -/
theorem xeb_mix_uniform (p p' : (Fin n → F2) → ℝ) (hp : ∑ x, p x = 1) (F : ℝ) :
    xeb p (fun x => F * p' x + (1 - F) * ((2 : ℝ) ^ n)⁻¹) = F * xeb p p' := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsplit : ∑ x, p x * (F * p' x + (1 - F) * ((2 : ℝ) ^ n)⁻¹) =
      F * ∑ x, p x * p' x + (1 - F) * ((2 : ℝ) ^ n)⁻¹ := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, hp, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [xeb, xeb, hsplit]
  field_simp
  ring

end IQP
