/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.GF4
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Quotient

/-!
# `𝔽₄` and the group algebra of `ℤ₂ × ℤ₂`

The field with four elements and the `2 × 2` linear algebra of the augmentation ideal of `K[V₄]`.
Used for tricycle codes on `ℤ₂ × ℤ₂ × ℤ₃`.
-/

open Finset Matrix

namespace Tricycle

/-! ### Part 1: Finite field `𝔽₄` and `2 × 2` algebra of `K[V₄]` -/

section FieldF4AndV4

def omegaPow : ZMod 3 → GF4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => GF4.ω
  | ⟨2, _⟩ => GF4.ω ^ 2

theorem omegaPow_zero : omegaPow 0 = 1 := rfl

theorem omegaPow_add (x y : ZMod 3) :
    omegaPow (x + y) = omegaPow x * omegaPow y := by
  fin_cases x <;> fin_cases y <;> rfl

theorem omegaPow_ne_zero (x : ZMod 3) : omegaPow x ≠ 0 := by
  fin_cases x <;> decide

private theorem exists_omegaPow_eq {c : GF4} (hc : c ≠ 0) : ∃ k : ZMod 3, omegaPow k = c :=
  (by decide : ∀ c : GF4, c ≠ 0 → ∃ k : ZMod 3, omegaPow k = c) c hc

theorem exists_omegaPow_mul_add_zero {a b : GF4} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ k : ZMod 3, a + b * omegaPow k = 0 := by
  obtain ⟨k, hk⟩ := exists_omegaPow_eq (c := a * b⁻¹) (fun h => by
    rcases mul_eq_zero.1 h with rfl | hinv
    · exact ha rfl
    · have := mul_inv_cancel₀ hb; rw [hinv,
        mul_zero] at this; exact (by decide : (0 : GF4) ≠ 1) this)
  refine ⟨k, ?_⟩
  rw [hk]
  have h1 : b * (a * b⁻¹) = a := by
    calc b * (a * b⁻¹) = a * (b * b⁻¹) := by ring
      _ = a * 1 := by rw [mul_inv_cancel₀ hb]
      _ = a := mul_one a
  rw [h1]
  exact CharTwo.add_self_eq_zero a

def f2ToF4 : F2 →+* GF4 where
  toFun c := if c = 0 then 0 else 1
  map_one' := by decide
  map_mul' x y := by rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;> decide
  map_zero' := by decide
  map_add' x y := by rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;> decide

abbrev V4Z3 := V4 × ZMod 3

theorem zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  revert t; decide

theorem sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

noncomputable def coordV4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) : K × K :=
  (r.coeff (1, 0) + r.coeff (1, 1), r.coeff (0, 1) + r.coeff (1, 1))

def det2 {K : Type*} [CommRing K] (p q : K × K) : K :=
  p.1 * q.2 + p.2 * q.1

noncomputable def socleV4 (K : Type*) [CommRing K] : AddMonoidAlgebra K V4 :=
  v4Alg (1, 1, 1, 1)

theorem coeff_socleV4 {K : Type*} [CommRing K] (v : V4) :
    (socleV4 K).coeff v = 1 := by
  rcases v4_cases v with rfl | rfl | rfl | rfl <;> simp [socleV4]

theorem augHom_socleV4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    augHom (socleV4 K) = 0 := by
  have h4 : (1 : K) + 1 + 1 + 1 = 0 := by linear_combination 2 * h2
  rw [socleV4, augHom_v4Alg]; exact h4

theorem sq_v4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (r : AddMonoidAlgebra K V4) :
    r * r = AddMonoidAlgebra.single (0, 0) (augHom r * augHom r) := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  rw [v4Alg_mul, single_eq_v4Alg, augHom_v4Alg]
  congr 1
  simp only [v4Conv, Prod.mk.injEq]
  grind

theorem mul_self_eq_zero_of_augV4_zero {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {r : AddMonoidAlgebra K V4} (hr : augHom r = 0) : r * r = 0 := by
  rw [sq_v4 h2, hr, zero_mul, AddMonoidAlgebra.single_zero]

theorem mul_inv_v4_f2 {r : AddMonoidAlgebra F2 V4} (hr : augHom r ≠ 0) :
    r * r = 1 := by
  have h1 : augHom r = 1 := (f2_eq_zero_or_one _).resolve_left hr
  rw [sq_v4 (CharTwo.two_eq_zero : (2 : F2) = 0), h1, mul_one, AddMonoidAlgebra.one_def]; rfl

theorem mul_inv_v4_f4 {r : AddMonoidAlgebra GF4 V4} (hr : augHom r ≠ 0) :
    r * (augHom r • r) = 1 := by
  have h3 : ∀ c : GF4, c ≠ 0 → c * (c * c) = 1 := by decide
  rw [mul_smul_comm, sq_v4 (CharTwo.two_eq_zero : (2 : GF4) = 0), AddMonoidAlgebra.smul_single,
    smul_eq_mul, h3 _ hr, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

theorem mul_socleV4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) :
    r * socleV4 K = augHom r • socleV4 K := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  rw [socleV4, v4Alg_mul, smul_v4Alg, augHom_v4Alg]
  congr 1
  simp only [v4Conv, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  grind

theorem mul_eq_det_smul_socleV4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {r s : AddMonoidAlgebra K V4} (hr : augHom r = 0) (hs : augHom s = 0) :
    r * s = det2 (coordV4 r) (coordV4 s) • socleV4 K := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  obtain ⟨y, rfl⟩ := exists_v4Alg_eq s
  rw [augHom_v4Alg] at hr hs
  rw [socleV4, v4Alg_mul, smul_v4Alg]
  congr 1
  simp only [v4Conv, det2, coordV4, coeff_v4Alg_10, coeff_v4Alg_01, coeff_v4Alg_11,
    Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
  grind

theorem coordV4_zero {K : Type*} [CommRing K] :
    coordV4 (0 : AddMonoidAlgebra K V4) = (0, 0) := by
  simp [coordV4]

theorem coordV4_add {K : Type*} [CommRing K] (r s : AddMonoidAlgebra K V4) :
    coordV4 (r + s) = ((coordV4 r).1 + (coordV4 s).1, (coordV4 r).2 + (coordV4 s).2) := by
  ext <;> simp only [coordV4, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] <;> ring

theorem coordV4_smul {K : Type*} [CommRing K] (c : K) (r : AddMonoidAlgebra K V4) :
    coordV4 (c • r) = (c * (coordV4 r).1, c * (coordV4 r).2) := by
  ext <;> simp only [coordV4, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] <;>
    ring

theorem coordV4_socleV4 {K : Type*} [CommRing K] (h2 : (2 : K) = 0) :
    coordV4 (socleV4 K) = (0, 0) := by
  ext <;> simp only [coordV4, coeff_socleV4, add_self_of_two_eq_zero h2]

theorem coordV4_single_00 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (0 : ZMod 2)) c) = (0, 0) := by
  simp +decide [coordV4, AddMonoidAlgebra.coeff_single]

theorem coordV4_single_10 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((1 : ZMod 2), (0 : ZMod 2)) c) = (c, 0) := by
  simp +decide [coordV4, AddMonoidAlgebra.coeff_single]

theorem coordV4_single_01 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) c) = (0, c) := by
  simp +decide [coordV4, AddMonoidAlgebra.coeff_single]

theorem coordV4_single_11 {K : Type*} [CommRing K] (c : K) :
    coordV4 (AddMonoidAlgebra.single ((1 : ZMod 2), (1 : ZMod 2)) c) = (c, c) := by
  simp +decide [coordV4, AddMonoidAlgebra.coeff_single]

theorem mul_single_zero_v4 {K : Type*} [CommRing K] (r : AddMonoidAlgebra K V4) (c : K) :
    r * AddMonoidAlgebra.single (0, 0) c = c • r := by
  rw [mul_comm, Algebra.smul_def]
  rfl

theorem coordV4_mul {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {r : AddMonoidAlgebra K V4} (hr : augHom r = 0) (u : AddMonoidAlgebra K V4) :
    coordV4 (r * u) = (augHom u * (coordV4 r).1, augHom u * (coordV4 r).2) := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  obtain ⟨y, rfl⟩ := exists_v4Alg_eq u
  rw [augHom_v4Alg] at hr
  simp only [v4Alg_mul, augHom_v4Alg, v4Conv, coordV4, coeff_v4Alg_10, coeff_v4Alg_01,
    coeff_v4Alg_11, Prod.mk.injEq]
  grind

theorem eq_smul_socleV4_of_augV4_zero_of_coordV4_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) {r : AddMonoidAlgebra K V4} (hr : augHom r = 0)
    (hc : coordV4 r = (0, 0)) : r = r.coeff (1, 1) • socleV4 K := by
  obtain ⟨x, rfl⟩ := exists_v4Alg_eq r
  rw [augHom_v4Alg] at hr
  simp only [coordV4, coeff_v4Alg_10, coeff_v4Alg_01, coeff_v4Alg_11, Prod.mk.injEq] at hc ⊢
  rw [socleV4, smul_v4Alg]
  congr 1
  simp only [Prod.smul_mk, smul_eq_mul, mul_one]
  ext <;> grind

theorem det2_self {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (p : K × K) :
    det2 p p = 0 := by
  dsimp only [det2]
  rw [mul_comm p.2 p.1, add_self_of_two_eq_zero h2]

theorem det2_comm {K : Type*} [CommRing K] (p q : K × K) :
    det2 p q = det2 q p := by
  dsimp only [det2]; ring

/-- Characterization of non-principal triples in `K[V₄]` (for `K = 𝔽₂` or `K = 𝔽₄`). -/
private theorem not_isPrincipalTriple_v4_of_det_ne_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0)
    {a b c : AddMonoidAlgebra K V4}
    (ha : augHom a = 0) (hb : augHom b = 0) (hc : augHom c = 0)
    (hdet : det2 (coordV4 a) (coordV4 b) ≠ 0 ∨ det2 (coordV4 a) (coordV4 c) ≠ 0 ∨
      det2 (coordV4 b) (coordV4 c) ≠ 0) :
    ¬ IsPrincipalTriple a b c := by
  rintro ⟨g, a', b', c', u, v, w, hga, hgb, hgc, hbez⟩
  have hg : augHom g = 0 := by
    rw [← hbez, map_add, map_add, map_mul, map_mul, map_mul, ha, hb, hc]
    simp only [zero_mul, add_zero]
  have hca := coordV4_mul h2 hg a'
  have hcb := coordV4_mul h2 hg b'
  have hcc := coordV4_mul h2 hg c'
  rw [← hga] at hca; rw [← hgb] at hcb; rw [← hgc] at hcc
  have hscale : ∀ α β : K, det2 (α * (coordV4 g).1, α * (coordV4 g).2)
      (β * (coordV4 g).1, β * (coordV4 g).2) = 0 := fun α β => by
    dsimp only [det2]
    grind
  rcases hdet with hd | hd | hd
  · rw [hca, hcb] at hd; exact hd (hscale _ _)
  · rw [hca, hcc] at hd; exact hd (hscale _ _)
  · rw [hcb, hcc] at hd; exact hd (hscale _ _)

/-- Converse: if `(a, b, c)` is non-principal in `K[V₄]`, then `augHom a = augHom b = augHom c = 0`
and at least one of the three `2 × 2` determinants of `coordV4` is nonzero. -/
theorem augV4_zero_and_exists_det_ne_zero_of_not_isPrincipalTriple_v4
    {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (hmul0 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    (hinv : ∀ c : K, c ≠ 0 → ∃ d : K, c * d = 1)
    (hunit : ∀ r : AddMonoidAlgebra K V4, augHom r ≠ 0 → ∃ ri, r * ri = 1)
    {a b c : AddMonoidAlgebra K V4}
    (hnotP : ¬ IsPrincipalTriple a b c) :
    augHom a = 0 ∧ augHom b = 0 ∧ augHom c = 0 ∧
      (det2 (coordV4 a) (coordV4 b) ≠ 0 ∨ det2 (coordV4 a) (coordV4 c) ≠ 0 ∨
        det2 (coordV4 b) (coordV4 c) ≠ 0) := by
  have ha : augHom a = 0 := by
    by_contra hne
    obtain ⟨ai, hai⟩ := hunit a hne
    exact hnotP ⟨a, 1, b * ai, c * ai, 1, 0, 0, by ring,
      by calc b = b * (a * ai) := by rw [hai, mul_one]
              _ = a * (b * ai) := by ring,
      by calc c = c * (a * ai) := by rw [hai, mul_one]
              _ = a * (c * ai) := by ring, by ring⟩
  have hb : augHom b = 0 := by
    by_contra hne
    obtain ⟨bi, hbi⟩ := hunit b hne
    exact hnotP ⟨b, a * bi, 1, c * bi, 0, 1, 0,
      by calc a = a * (b * bi) := by rw [hbi, mul_one]
              _ = b * (a * bi) := by ring, by ring,
      by calc c = c * (b * bi) := by rw [hbi, mul_one]
              _ = b * (c * bi) := by ring, by ring⟩
  have hc : augHom c = 0 := by
    by_contra hne
    obtain ⟨ci, hci⟩ := hunit c hne
    exact hnotP ⟨c, a * ci, b * ci, 1, 0, 0, 1,
      by calc a = a * (c * ci) := by rw [hci, mul_one]
              _ = c * (a * ci) := by ring,
      by calc b = b * (c * ci) := by rw [hci, mul_one]
              _ = c * (b * ci) := by ring, by ring, by ring⟩
  refine ⟨ha, hb, hc, ?_⟩
  by_contra hdet
  push Not at hdet
  rcases hdet with ⟨hab, hac, hbc⟩
  apply hnotP
  -- Helper: if g ∈ m has coordV4 g ≠ 0 and det2(coordV4 g, coordV4 h) = 0, then g divides h.
  have hdvd : ∀ g h : AddMonoidAlgebra K V4, augHom g = 0 → augHom h = 0 →
      coordV4 g ≠ (0, 0) → det2 (coordV4 g) (coordV4 h) = 0 → ∃ q, h = g * q := by
    intro g h hg hh hcg hdg
    -- Find α : K with coordV4 h = α • coordV4 g, and v ∈ m with g * v = socleV4 K.
    have hex_sc : ∃ α : K, coordV4 h = (α * (coordV4 g).1, α * (coordV4 g).2) := by
      by_cases hg1 : (coordV4 g).1 ≠ 0
      · obtain ⟨d, hd⟩ := hinv (coordV4 g).1 hg1
        refine ⟨(coordV4 h).1 * d, ?_⟩
        ext
        · calc (coordV4 h).1 = (coordV4 h).1 * ((coordV4 g).1 * d) := by rw [hd, mul_one]
            _ = (coordV4 h).1 * d * (coordV4 g).1 := by ring
        · dsimp only [det2] at hdg ⊢
          grind
      · push Not at hg1
        have hg2 : (coordV4 g).2 ≠ 0 := fun h2' => hcg (Prod.ext hg1 h2')
        obtain ⟨d, hd⟩ := hinv (coordV4 g).2 hg2
        refine ⟨(coordV4 h).2 * d, ?_⟩
        ext
        · dsimp only [det2] at hdg
          rw [hg1, zero_mul, zero_add] at hdg
          have hh1 : (coordV4 h).1 = 0 := (hmul0 _ _ hdg).resolve_left hg2
          rw [hh1, hg1, mul_zero]
        · calc (coordV4 h).2 = (coordV4 h).2 * ((coordV4 g).2 * d) := by rw [hd, mul_one]
            _ = (coordV4 h).2 * d * (coordV4 g).2 := by ring
    obtain ⟨α, hα⟩ := hex_sc
    have hdiff_aug : augHom (h + α • g) = 0 := by
      rw [map_add, hh, zero_add]
      rw [map_smul, hg, smul_zero]
    have hdiff_coord : coordV4 (h + α • g) = (0, 0) := by
      rw [coordV4_add, coordV4_smul, hα]
      ext <;> exact add_self_of_two_eq_zero h2 _
    have hdiff_soc := eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 hdiff_aug hdiff_coord
    -- Find v with augHom v = 0 and g * v = socleV4 K.
    have hex_v : ∃ v : AddMonoidAlgebra K V4, g * v = socleV4 K := by
      by_cases hg1 : (coordV4 g).1 ≠ 0
      · obtain ⟨d, hd⟩ := hinv (coordV4 g).1 hg1
        let v : AddMonoidAlgebra K V4 :=
          AddMonoidAlgebra.single (0, 0) d + AddMonoidAlgebra.single (0, 1) d
        have hv : augHom v = 0 := by
          dsimp only [v]; rw [map_add, augHom_single, augHom_single, add_self_of_two_eq_zero h2]
        have hcv : coordV4 v = (0, d) := by
          dsimp only [v]
          rw [coordV4_add, coordV4_single_00, coordV4_single_01]; simp
        refine ⟨v, ?_⟩
        rw [mul_eq_det_smul_socleV4 h2 hg hv, hcv, det2, mul_zero, add_zero, hd, one_smul]
      · push Not at hg1
        have hg2 : (coordV4 g).2 ≠ 0 := fun h2' => hcg (Prod.ext hg1 h2')
        obtain ⟨d, hd⟩ := hinv (coordV4 g).2 hg2
        let v : AddMonoidAlgebra K V4 :=
          AddMonoidAlgebra.single (0, 0) d + AddMonoidAlgebra.single (1, 0) d
        have hv : augHom v = 0 := by
          dsimp only [v]; rw [map_add, augHom_single, augHom_single, add_self_of_two_eq_zero h2]
        have hcv : coordV4 v = (d, 0) := by
          dsimp only [v]
          rw [coordV4_add, coordV4_single_00, coordV4_single_10]; simp
        refine ⟨v, ?_⟩
        rw [mul_eq_det_smul_socleV4 h2 hg hv, hcv, det2, mul_zero, zero_add, hd, one_smul]
    obtain ⟨v, hv⟩ := hex_v
    let β := (h + α • g).coeff (1, 1)
    refine ⟨AddMonoidAlgebra.single (0, 0) α + β • v, ?_⟩
    rw [mul_add, mul_smul_comm, hv, mul_single_zero_v4, ← hdiff_soc]
    ext w
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    grind
  by_cases hca : coordV4 a ≠ (0, 0)
  · obtain ⟨b', hb'⟩ := hdvd a b ha hb hca hab
    obtain ⟨c', hc'⟩ := hdvd a c ha hc hca hac
    exact ⟨a, 1, b', c', 1, 0, 0, by ring, hb', hc', by ring⟩
  · push Not at hca
    by_cases hcb : coordV4 b ≠ (0, 0)
    · obtain ⟨a', ha'⟩ := hdvd b a hb ha hcb (by rw [det2_comm]; exact hab)
      obtain ⟨c', hc'⟩ := hdvd b c hb hc hcb hbc
      exact ⟨b, a', 1, c', 0, 1, 0, ha', by ring, hc', by ring⟩
    · push Not at hcb
      by_cases hcc : coordV4 c ≠ (0, 0)
      · obtain ⟨a', ha'⟩ := hdvd c a hc ha hcc (by rw [det2_comm]; exact hac)
        obtain ⟨b', hb'⟩ := hdvd c b hc hb hcc (by rw [det2_comm]; exact hbc)
        exact ⟨c, a', b', 1, 0, 0, 1, ha', hb', by ring, by ring⟩
      · push Not at hcc
        let cA := a.coeff (1, 1)
        let cB := b.coeff (1, 1)
        let cC := c.coeff (1, 1)
        have haS : a = cA • socleV4 K :=
          eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 ha hca
        have hbS : b = cB • socleV4 K :=
          eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 hb hcb
        have hcS : c = cC • socleV4 K :=
          eq_smul_socleV4_of_augV4_zero_of_coordV4_zero h2 hc hcc
        by_cases ha0 : cA ≠ 0
        · obtain ⟨d, hd⟩ := hinv cA ha0
          refine ⟨a, 1, AddMonoidAlgebra.single (0, 0) (cB * d),
            AddMonoidAlgebra.single (0, 0) (cC * d), 1, 0, 0, by ring, ?_, ?_, by ring⟩
          · rw [hbS, haS, mul_comm, mul_smul_comm, mul_socleV4, augHom_single, smul_smul]
            congr 1
            calc cB = cB * (cA * d) := by rw [hd, mul_one]
              _ = cA * (cB * d) := by ring
          · rw [hcS, haS, mul_comm, mul_smul_comm, mul_socleV4, augHom_single, smul_smul]
            congr 1
            calc cC = cC * (cA * d) := by rw [hd, mul_one]
              _ = cA * (cC * d) := by ring
        · push Not at ha0
          rw [ha0, zero_smul] at haS
          by_cases hb0 : cB ≠ 0
          · obtain ⟨d, hd⟩ := hinv cB hb0
            refine ⟨b, 0, 1, AddMonoidAlgebra.single (0, 0) (cC * d),
              0, 1, 0, by rw [haS, mul_zero], by ring, ?_, by ring⟩
            rw [hcS, hbS, mul_comm, mul_smul_comm, mul_socleV4, augHom_single, smul_smul]
            congr 1
            calc cC = cC * (cB * d) := by rw [hd, mul_one]
              _ = cB * (cC * d) := by ring
          · push Not at hb0
            rw [hb0, zero_smul] at hbS
            exact ⟨c, 0, 0, 1, 0, 0, 1, by rw [haS, mul_zero], by rw [hbS, mul_zero],
              by ring, by ring⟩

/-- Rule 1 (`im H_Zᵀ` augmentation rule): when `a, b, c ∈ m_K`, every coordinate of
`im H_Zᵀ(K[V₄])` has `augHom = 0`. -/
theorem augV4_eq_zero_of_im_hZ_v4 {K : Type*} [CommRing K]
    {a b c z0 z1 z2 : AddMonoidAlgebra K V4}
    (ha : augHom a = 0) (hb : augHom b = 0) (hc : augHom c = 0)
    (him : ∃ u v w : AddMonoidAlgebra K V4,
      z0 = c * u + b * w ∧ z1 = c * v + a * w ∧ z2 = a * u + b * v) :
    augHom z0 = 0 ∧ augHom z1 = 0 ∧ augHom z2 = 0 := by
  obtain ⟨u, v, w, h0, h1, h2⟩ := him
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, map_add, map_mul, map_mul, hc, hb, zero_mul, zero_mul, add_zero]
  · rw [h1, map_add, map_mul, map_mul, hc, ha, zero_mul, zero_mul, add_zero]
  · rw [h2, map_add, map_mul, map_mul, ha, hb, zero_mul, zero_mul, add_zero]

/-- Rule 2 (`im H_Zᵀ` 2-block rule when `det2 (coordV4 a) (coordV4 b) ≠ 0`):
any `(z0, z1, 0) ∈ im H_Zᵀ(K[V₄])` satisfies `coordV4 z0 = λ • coordV4 b` and
`coordV4 z1 = λ • coordV4 a` for a single scalar `λ : K`. -/
theorem coordV4_of_im_hZ_v4_zero_two {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (hmul0 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    {a b c z0 z1 : AddMonoidAlgebra K V4}
    (ha : augHom a = 0) (hb : augHom b = 0) (hc : augHom c = 0)
    (hdet : det2 (coordV4 a) (coordV4 b) ≠ 0)
    (him : ∃ u v w : AddMonoidAlgebra K V4,
      z0 = c * u + b * w ∧ z1 = c * v + a * w ∧ (0 : AddMonoidAlgebra K V4) = a * u + b * v) :
    ∃ l : K, coordV4 z0 = (l * (coordV4 b).1, l * (coordV4 b).2) ∧
      coordV4 z1 = (l * (coordV4 a).1, l * (coordV4 a).2) := by
  obtain ⟨u, v, w, h0, h1, h2'⟩ := him
  have hc2 := congrArg coordV4 h2'
  rw [coordV4_zero, coordV4_add, coordV4_mul h2 ha, coordV4_mul h2 hb] at hc2
  have he1 : 0 = augHom u * (coordV4 a).1 + augHom v * (coordV4 b).1 := by
    simpa using congrArg Prod.fst hc2
  have he2 : 0 = augHom u * (coordV4 a).2 + augHom v * (coordV4 b).2 := by
    simpa using congrArg Prod.snd hc2
  have hu : augHom u = 0 := by
    have hmul : augHom u * det2 (coordV4 a) (coordV4 b) = 0 := by
      dsimp only [det2]
      grind
    exact (hmul0 _ _ hmul).resolve_right hdet
  have hv : augHom v = 0 := by
    have hmul : augHom v * det2 (coordV4 a) (coordV4 b) = 0 := by
      dsimp only [det2]
      grind
    exact (hmul0 _ _ hmul).resolve_right hdet
  refine ⟨augHom w, ?_, ?_⟩
  · rw [h0, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 hb, hu]
    ext <;> simp
  · rw [h1, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 ha, hv]
    ext <;> simp

/-- Rule 3 (`im H_Zᵀ` single-block rule on block 2): for any non-principal `(a, b, c)` in
`K[V₄]` with `coordV4 c ≠ (0, 0)`, no `(0, 0, z2)` with `coordV4 z2 = coordV4 c` lies in
`im H_Zᵀ(K[V₄])`. -/
theorem not_im_hZ_v4_block_two_of_coord_eq {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (hmul0 : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
    {a b c z2 : AddMonoidAlgebra K V4}
    (ha : augHom a = 0) (hb : augHom b = 0) (hc : augHom c = 0)
    (hdet : det2 (coordV4 a) (coordV4 b) ≠ 0 ∨ det2 (coordV4 a) (coordV4 c) ≠ 0 ∨
      det2 (coordV4 b) (coordV4 c) ≠ 0)
    (hcc : coordV4 c ≠ (0, 0)) (hz2 : coordV4 z2 = coordV4 c)
    (him : ∃ u v w : AddMonoidAlgebra K V4,
      (0 : AddMonoidAlgebra K V4) = c * u + b * w ∧
      (0 : AddMonoidAlgebra K V4) = c * v + a * w ∧ z2 = a * u + b * v) : False := by
  obtain ⟨u, v, w, h0, h1, h2'⟩ := him
  have hc0 := congrArg coordV4 h0
  have hc1 := congrArg coordV4 h1
  have hc2 := congrArg coordV4 h2'
  rw [coordV4_zero, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 hb] at hc0
  rw [coordV4_zero, coordV4_add, coordV4_mul h2 hc, coordV4_mul h2 ha] at hc1
  rw [hz2, coordV4_add, coordV4_mul h2 ha, coordV4_mul h2 hb] at hc2
  by_cases hw : augHom w = 0
  · rw [hw] at hc0 hc1
    simp only [zero_mul, add_zero] at hc0 hc1
    have hu : augHom u = 0 := by
      by_contra hu0
      apply hcc
      ext
      · exact (hmul0 _ _ (congrArg Prod.fst hc0).symm).resolve_left hu0
      · exact (hmul0 _ _ (congrArg Prod.snd hc0).symm).resolve_left hu0
    have hv : augHom v = 0 := by
      by_contra hv0
      apply hcc
      ext
      · exact (hmul0 _ _ (congrArg Prod.fst hc1).symm).resolve_left hv0
      · exact (hmul0 _ _ (congrArg Prod.snd hc1).symm).resolve_left hv0
    rw [hu, hv] at hc2
    simp only [zero_mul, add_zero] at hc2
    exact hcc hc2
  · have hdbc : det2 (coordV4 b) (coordV4 c) = 0 := by
      have e1 := congrArg Prod.fst hc0
      have e2 := congrArg Prod.snd hc0
      have hm : augHom w * det2 (coordV4 b) (coordV4 c) = 0 := by
        dsimp only [det2] at e1 e2 ⊢
        grind
      exact (hmul0 _ _ hm).resolve_left hw
    have hdac : det2 (coordV4 a) (coordV4 c) = 0 := by
      have e1 := congrArg Prod.fst hc1
      have e2 := congrArg Prod.snd hc1
      have hm : augHom w * det2 (coordV4 a) (coordV4 c) = 0 := by
        dsimp only [det2] at e1 e2 ⊢
        grind
      exact (hmul0 _ _ hm).resolve_left hw
    have hdab : det2 (coordV4 a) (coordV4 b) = 0 := by
      have h1' : (coordV4 c).1 * det2 (coordV4 a) (coordV4 b) = 0 := by
        dsimp only [det2] at hdac hdbc ⊢
        grind
      have h2' : (coordV4 c).2 * det2 (coordV4 a) (coordV4 b) = 0 := by
        dsimp only [det2] at hdac hdbc ⊢
        grind
      rcases hmul0 _ _ h1' with h | h
      · rcases hmul0 _ _ h2' with h' | h'
        · exact absurd (Prod.ext h h') hcc
        · exact h'
      · exact h
    rcases hdet with h | h | h
    · exact h hdab
    · exact h hdac
    · exact h hdbc

end FieldF4AndV4

end Tricycle
