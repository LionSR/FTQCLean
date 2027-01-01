/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.CharTwo

/-!
# Unconditional tricycle distance `d_Z ≤ d_X` on `ℤ₂^m`, `ℤ₂ × ℤ₄`, and all groups of order `≤ 11`

This module advances Menon et al., *Magic tricycles*, arXiv:2508.10714v2, Theorem `thm::dzdx`
(`d_Z ≤ d_X` and `d = d_Z`, see `docs/paper-gaps/menon25_tricycle_codes_scope.tex`) well into the
non-principal-ideal regime (`|G[2]| > 2`), where both Menon et al.'s distributivity lemma and the
direct `zOfX` map fail:

1. **Universal 2-group socle & local-ring reduction (all finite abelian 2-groups `G`):**
   * In `𝔽₂[G]` for any finite abelian 2-group `G`, the all-ones socle element `J = ∑_{g : G} δ_g`
     lies in every nonzero principal ideal `(r)` (`Tricycle.socleAlg_mem_ideal_of_ne_zero`).
   * A local-ring Nakayama argument shows that for any even-weight triple `(a, b, c)` over a
     2-group with `a, b ∉ {0, J}`, if both `(a + ε_a J, 0, 0)` and `(0, b + ε_b J, 0)` lie in the
     Koszul image `im H_Zᵀ*`, then `(a, b, c)` is already a principal triple
     (`Tricycle.isPrincipalTriple_of_two_mem_im_hZTranspose_twoGroup`).

2. **Universal `d_Z ≤ |G| / 2` for every elementary abelian 2-group `ℤ₂^m` (`∀ g, g + g = 0`):**
   * Every non-principal tricycle code on *any* elementary abelian 2-group `G` (`|G| = 2^m`)
     satisfies `d_Z ≤ |G| / 2`
     (`Tricycle.zDistance_le_half_card_of_elemTwoGroup_of_not_isPrincipalTriple`).
   * Combined with the universal 2-group theorem `d_X ≤ 3 ⇒ d_Z ≤ d_X` from
     `Stabilizer/GroupAlgebra/Tricycle/CharTwo.lean`, this proves unconditional `d_Z ≤ d_X` and
     `d = d_Z` for every elementary abelian 2-group of order `≤ 8`—in particular `ℤ₂³` (`24` qubits,
     the exact group where `k = 3 · dim(ker A ∩ ker B ∩ ker C)` fails!)
     (`Tricycle.zDistance_le_xDistance_of_elemTwoGroup_of_card_le_eight`,
     `Tricycle.zDistance_le_xDistance_z2Cube`, `Tricycle.distance_toStabCode_eq_zDistance_z2Cube`).

3. **Unconditional `d_Z ≤ 4` and `d_Z ≤ d_X` on `ℤ₂ × ℤ₄` (`|G| = 8`):**
   * Whenever `a ∈ I(ℤ₂ × ℤ₄)` has `a² ≠ 0`, quotienting via `π : 𝔽₂[ℤ₂ × ℤ₄] → 𝔽₂[ℤ₄]` (a
     chain ring in which `π(a)` generates the maximal ideal and `π(a)³ ≠ 0`) proves that
     `(rev(a³), 0, 0)` is an explicit weight-`4` `Z`-logical
     (`Tricycle.not_mem_im_hZTranspose_cube_z2z4`, `Tricycle.hammingNorm_cube_z2z4`).
   * When `a² = b² = c² = 0`, Part 1 gives `d_Z ≤ 4` directly; hence every non-principal tricycle
     code on `ℤ₂ × ℤ₄` has `d_Z ≤ 4` (`Tricycle.zDistance_le_four_of_not_isPrincipalTriple_z2z4`),
     yielding unconditional `d_Z ≤ d_X` and `d = d_Z` on `ℤ₂ × ℤ₄`
     (`Tricycle.zDistance_le_xDistance_z2z4`, `Tricycle.distance_toStabCode_eq_zDistance_z2z4`).

4. **Unconditional Theorem `thm::dzdx` for every finite abelian group of order `≤ 11`:**
   * Classifying all finite abelian groups of order `≤ 11` (all have `|G[2]| ≤ 2` except
     `ℤ₂ × ℤ₂`, `ℤ₂ × ℤ₄`, and `ℤ₂³`) proves `d_Z ≤ d_X` and `d = d_Z` unconditionally for every
     finite abelian group `G` with `Fintype.card G ≤ 11`
     (`Tricycle.zDistance_le_xDistance_of_card_le_eleven`,
     `Tricycle.distance_toStabCode_eq_zDistance_of_card_le_eleven`).
-/

open Finset Matrix Module

namespace Tricycle

private theorem f2_cases' : ∀ c : F2, c = 0 ∨ c = 1 := by decide

private theorem add_self_alg {G : Type*} [AddCommGroup G] (r : AddMonoidAlgebra F2 G) :
    r + r = 0 := by
  rw [← two_mul, two_eq_zero_addMonoidAlgebra, zero_mul]

private theorem eq_of_add_eq_zero_alg {G : Type*} [AddCommGroup G]
    {r s : AddMonoidAlgebra F2 G} (h : r + s = 0) : r = s := by
  calc
    r = r + (s + s) := by rw [add_self_alg, add_zero]
    _ = (r + s) + s := by ring
    _ = s := by rw [h, zero_add]

/-! ### Part 1: Universal 2-group socle & local-ring reduction -/

section TwoGroupLocal

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The all-ones socle element `J = ∑ g : G, δ_g` in `𝔽₂[G]`. -/
noncomputable def socleAlg (G : Type*) [AddCommGroup G] [Fintype G] : AddMonoidAlgebra F2 G :=
  toAlg (fun _ : G => (1 : F2))

/-- The augmentation `∑ g : G, r.coeff g : F2` of an element `r ∈ 𝔽₂[G]`. -/
noncomputable def augAlg (r : AddMonoidAlgebra F2 G) : F2 := ∑ g : G, r.coeff g

/-- Every coefficient of the socle element `socleAlg G` equals `1`. -/
theorem coeff_socleAlg (g : G) : (socleAlg G).coeff g = 1 := by
  simp [socleAlg, coeff_toAlg]

private theorem augAlg_zero : augAlg (0 : AddMonoidAlgebra F2 G) = 0 := by
  simp [augAlg]

private theorem augAlg_one : augAlg (1 : AddMonoidAlgebra F2 G) = 1 := by
  classical
  dsimp only [augAlg]
  rw [AddMonoidAlgebra.one_def, Finset.sum_eq_single (0 : G)]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro g _ hg
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg]
  · simp

private theorem augAlg_add (r s : AddMonoidAlgebra F2 G) :
    augAlg (r + s) = augAlg r + augAlg s := by
  dsimp only [augAlg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => rfl

private theorem augAlg_mul (r s : AddMonoidAlgebra F2 G) :
    augAlg (r * s) = augAlg r * augAlg s := by
  have hmul := toAlg_circMatrix_mulVec (toAlg.symm r) (toAlg.symm s)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hmul
  dsimp only [augAlg]
  have hcoeff : ∀ x : G, (r * s).coeff x = ∑ y : G, r.coeff (x - y) * s.coeff y := fun x => by
    have hx := congrArg (fun u : AddMonoidAlgebra F2 G => u.coeff x) hmul.symm
    rw [coeff_toAlg] at hx
    simpa [Matrix.mulVec, dotProduct, circMatrix] using hx
  simp_rw [hcoeff]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  let e : G ≃ G := Equiv.subRight y
  exact Fintype.sum_equiv e (fun x => r.coeff (x - y)) (fun z => r.coeff z) (fun _ => rfl)

private theorem augAlg_smul (c : F2) (r : AddMonoidAlgebra F2 G) :
    augAlg (c • r) = c * augAlg r := by
  rcases f2_cases' c with rfl | rfl
  · simp [augAlg_zero]
  · simp

private theorem augAlg_oneAdd (s : G) : augAlg (oneAdd s) = 0 := by
  classical
  rw [oneAdd, augAlg_add, augAlg_one]
  have hs : augAlg (AddMonoidAlgebra.single s (1 : F2)) = 1 := by
    dsimp only [augAlg]
    rw [Finset.sum_eq_single s]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro g _ hg
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg]
    · simp
  rw [hs, F2.add_self]

private theorem socleAlg_mul (r : AddMonoidAlgebra F2 G) :
    socleAlg G * r = augAlg r • socleAlg G := by
  have hcoeff : ∀ x : G, (socleAlg G * r).coeff x = augAlg r := fun x => by
    have hmul := toAlg_circMatrix_mulVec (fun _ : G => (1 : F2)) (toAlg.symm r)
    rw [LinearEquiv.apply_symm_apply] at hmul
    have hx := congrArg (fun t : AddMonoidAlgebra F2 G => t.coeff x) hmul.symm
    rw [coeff_toAlg] at hx
    dsimp only [socleAlg]
    rw [hx]
    change ∑ y : G, circMatrix (fun _ : G => (1 : F2)) x y * r.coeff y = ∑ y : G, r.coeff y
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [circMatrix]
  ext x
  rw [hcoeff x]
  change augAlg r = augAlg r * (socleAlg G).coeff x
  rw [coeff_socleAlg, mul_one]

/-- Right multiplication by `socleAlg G` scales `socleAlg G` by the augmentation. -/
theorem mul_socleAlg (r : AddMonoidAlgebra F2 G) :
    r * socleAlg G = augAlg r • socleAlg G := by
  rw [mul_comm, socleAlg_mul]

private theorem augAlg_eq_zero_of_not_isUnit_twoGroup {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {r : AddMonoidAlgebra F2 G}
    (hnotU : ¬ IsUnit r) : augAlg r = 0 := by
  rcases f2_cases' (augAlg r) with h0 | h1
  · exact h0
  · exfalso
    apply hnotU
    have hv := toAlg.apply_symm_apply r
    rw [← hv]
    apply isUnit_toAlg_of_odd_hammingNorm_of_twoGroup hexp
    rw [← sum_eq_one_iff_odd_hammingNorm]
    simpa [augAlg, hv] using h1

/-- Over any finite abelian 2-group `G`, every element with augmentation `1` is a unit. -/
theorem isUnit_of_augAlg_eq_one_twoGroup {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {r : AddMonoidAlgebra F2 G}
    (h1 : augAlg r = 1) : IsUnit r := by
  have hv := toAlg.apply_symm_apply r
  rw [← hv]
  apply isUnit_toAlg_of_odd_hammingNorm_of_twoGroup hexp
  rw [← sum_eq_one_iff_odd_hammingNorm]
  simpa [augAlg, hv] using h1

/-- Over any finite abelian 2-group `G` of exponent dividing `2^e`, every element with
augmentation `0` satisfies `r ^ (2^e) = 0`. -/
theorem pow_two_pow_eq_zero_of_augAlg_eq_zero {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {r : AddMonoidAlgebra F2 G}
    (h0 : augAlg r = 0) : r ^ (2 ^ e) = 0 := by
  have hpow := toAlg_pow_two_pow_of_twoGroup hexp (toAlg.symm r)
  rw [LinearEquiv.apply_symm_apply] at hpow
  have hsum : (∑ g : G, (toAlg.symm r) g) = 0 := by
    simpa [augAlg] using h0
  rw [hpow, hsum]
  simp

/-- **Socle theorem for finite abelian 2-group algebras**: in `𝔽₂[G]` for any finite abelian
2-group `G`, the all-ones element `socleAlg G` belongs to every nonzero principal ideal `(r)`. -/
theorem socleAlg_mem_ideal_of_ne_zero {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {r : AddMonoidAlgebra F2 G} (hr : r ≠ 0) :
    ∃ q : AddMonoidAlgebra F2 G, r * q = socleAlg G := by
  classical
  have : Fintype (AddMonoidAlgebra F2 G) := Fintype.ofEquiv (G → F2) toAlg.toEquiv
  let idealCard : AddMonoidAlgebra F2 G → ℕ := fun y =>
    (Finset.univ.filter fun z : AddMonoidAlgebra F2 G => ∃ t, z = y * t).card
  have hex : ∃ n : ℕ, ∃ y : AddMonoidAlgebra F2 G,
      y ≠ 0 ∧ (∃ q, y = r * q) ∧ idealCard y = n :=
    ⟨idealCard r, r, hr, ⟨1, (mul_one r).symm⟩, rfl⟩
  let n := Nat.find hex
  obtain ⟨y, hy0, ⟨q, hq⟩, hycard⟩ := Nat.find_spec hex
  have hy_ann : ∀ g : G, y * oneAdd g = 0 := fun g => by
    by_contra hne
    have hsub : (Finset.univ.filter fun z : AddMonoidAlgebra F2 G =>
        ∃ t, z = (y * oneAdd g) * t) ⊂
        (Finset.univ.filter fun z : AddMonoidAlgebra F2 G => ∃ t, z = y * t) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, ⟨1, (mul_one y).symm⟩⟩, ?_⟩
        intro hmem
        obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hmem).2
        have hiter : ∀ k : ℕ, y = y * (oneAdd g * t) ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            calc
              y = y * (oneAdd g * t) ^ k := ih
              _ = (y * oneAdd g * t) * (oneAdd g * t) ^ k := by conv_lhs => rw [ht]
              _ = y * (oneAdd g * t) ^ (k + 1) := by rw [pow_succ']; ring
        have haug0 : augAlg (oneAdd g * t) = 0 := by
          rw [augAlg_mul, augAlg_oneAdd, zero_mul]
        have hpow0 := pow_two_pow_eq_zero_of_augAlg_eq_zero hexp haug0
        have hyz := hiter (2 ^ e)
        rw [hpow0, mul_zero] at hyz
        exact hy0 hyz
      · intro z hz
        obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hz).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ z, ⟨oneAdd g * t, by rw [ht, mul_assoc]⟩⟩
    have hlt : idealCard (y * oneAdd g) < n := by
      dsimp only [n]
      rw [← hycard]
      exact Finset.card_lt_card hsub
    exact Nat.find_min hex hlt ⟨y * oneAdd g, hne, ⟨q * oneAdd g, by rw [hq, mul_assoc]⟩, rfl⟩
  have hcoeff_single : ∀ (g x : G),
      (AddMonoidAlgebra.single g (1 : F2) * y).coeff x = y.coeff (x - g) := fun g x => by
    have hmul := toAlg_circMatrix_mulVec (toAlg.symm (AddMonoidAlgebra.single g (1 : F2)))
      (toAlg.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hmul
    have hx := congrArg (fun t : AddMonoidAlgebra F2 G => t.coeff x) hmul.symm
    rw [coeff_toAlg] at hx
    rw [hx]
    change ∑ z : G, (AddMonoidAlgebra.single g (1 : F2)).coeff (x - z) * y.coeff z = y.coeff (x - g)
    rw [Finset.sum_eq_single (x - g)]
    · rw [sub_sub_cancel, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul]
    · intro z _ hz
      have hne : x - z ≠ g := fun h => hz (by rw [← h, sub_sub_cancel])
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, zero_mul]
    · simp
  have hconst : ∀ g : G, y.coeff g = y.coeff 0 := fun g => by
    have h0 := congrArg (fun u : AddMonoidAlgebra F2 G => u.coeff g) (hy_ann g)
    rw [oneAdd, mul_add, mul_one, mul_comm y] at h0
    change y.coeff g + (AddMonoidAlgebra.single g (1 : F2) * y).coeff g = 0 at h0
    rw [hcoeff_single g g, sub_self] at h0
    rcases f2_cases' (y.coeff g) with hg | hg <;> rcases f2_cases' (y.coeff 0) with h0' | h0'
    · rw [hg, h0']
    · rw [hg, h0', zero_add] at h0; exact absurd h0 one_ne_zero
    · rw [hg, h0', add_zero] at h0; exact absurd h0 one_ne_zero
    · rw [hg, h0']
  have hc1 : y.coeff 0 = 1 := by
    rcases f2_cases' (y.coeff 0) with h0 | h1
    · exfalso; apply hy0; ext g; rw [hconst g, h0]; rfl
    · exact h1
  refine ⟨q, ?_⟩
  rw [← hq]
  ext g
  rw [hconst g, hc1, coeff_socleAlg]

/-- In any finite abelian 2-group, every non-principal triple `(a, b, c)` has at least two entries
outside `{0, socleAlg G}`. -/
theorem exists_two_ne_zero_ne_socle_of_not_isPrincipalTriple {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : AddMonoidAlgebra F2 G}
    (hnotP : ¬ IsPrincipalTriple a b c) :
    ((a ≠ 0 ∧ a ≠ socleAlg G) ∧ (b ≠ 0 ∧ b ≠ socleAlg G)) ∨
    ((a ≠ 0 ∧ a ≠ socleAlg G) ∧ (c ≠ 0 ∧ c ≠ socleAlg G)) ∨
    ((b ≠ 0 ∧ b ≠ socleAlg G) ∧ (c ≠ 0 ∧ c ≠ socleAlg G)) := by
  have htwo : ∀ x y z : AddMonoidAlgebra F2 G,
      (x = 0 ∨ x = socleAlg G) → (y = 0 ∨ y = socleAlg G) → IsPrincipalTriple x y z := by
    intro x y z hx hy
    by_cases hz : z = 0
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ⟨0, 0, 0, 0, 0, 0, 0, by ring, by ring, by rw [hz]; ring, by ring⟩
      · exact ⟨socleAlg G, 0, 1, 0, 0, 1, 0, by ring, by ring, by rw [hz]; ring, by ring⟩
      · exact ⟨socleAlg G, 1, 0, 0, 1, 0, 0, by ring, by ring, by rw [hz]; ring, by ring⟩
      · exact ⟨socleAlg G, 1, 1, 0, 1, 0, 0, by ring, by ring, by rw [hz]; ring, by ring⟩
    · obtain ⟨qz, hqz⟩ := socleAlg_mem_ideal_of_ne_zero hexp hz
      have hxd : ∃ x', x = z * x' := by
        rcases hx with rfl | rfl
        · exact ⟨0, by ring⟩
        · exact ⟨qz, hqz.symm⟩
      have hyd : ∃ y', y = z * y' := by
        rcases hy with rfl | rfl
        · exact ⟨0, by ring⟩
        · exact ⟨qz, hqz.symm⟩
      obtain ⟨x', hx'⟩ := hxd
      obtain ⟨y', hy'⟩ := hyd
      exact ⟨z, x', y', 1, 0, 0, 1, hx', hy', by ring, by ring⟩
  by_contra hnone
  by_cases ha : a = 0 ∨ a = socleAlg G
  · by_cases hb : b = 0 ∨ b = socleAlg G
    · exact hnotP (htwo a b c ha hb)
    · have hb' : b ≠ 0 ∧ b ≠ socleAlg G := not_or.1 hb
      have hc : c = 0 ∨ c = socleAlg G := by
        by_contra hnc; exact hnone (Or.inr (Or.inr ⟨hb', not_or.1 hnc⟩))
      obtain ⟨g, b', c', a', u, v, w, h1, h2, h3, h4⟩ := htwo a c b ha hc
      exact hnotP ⟨g, b', a', c', u, w, v, h1, h3, h2, by rw [← h4]; ring⟩
  · have ha' : a ≠ 0 ∧ a ≠ socleAlg G := not_or.1 ha
    have hb : b = 0 ∨ b = socleAlg G := by
      by_contra hnb; exact hnone (Or.inl ⟨ha', not_or.1 hnb⟩)
    have hc : c = 0 ∨ c = socleAlg G := by
      by_contra hnc; exact hnone (Or.inr (Or.inl ⟨ha', not_or.1 hnc⟩))
    obtain ⟨g, b', c', a', u, v, w, h1, h2, h3, h4⟩ := htwo b c a hb hc
    exact hnotP ⟨g, a', b', c', w, u, v, h3, h1, h2, by rw [← h4]; ring⟩

/-- **Universal 2-group local-ring Koszul criterion**: over any finite abelian 2-group `G`, if
`a, b ∉ {0, socleAlg G}` and both `(a + ε_a J, 0, 0)` and `(0, b + ε_b J, 0)` lie in the Koszul
image `im H_Zᵀ*` for some `ε_a, ε_b ∈ F2`, then `(a, b, c)` is a principal triple. -/
theorem isPrincipalTriple_of_two_mem_im_hZTranspose_twoGroup {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : AddMonoidAlgebra F2 G}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hbJ : b ≠ socleAlg G) (εa εb : F2)
    (hzA : ∃ u₀ v₀ w₀ : AddMonoidAlgebra F2 G,
      a + εa • socleAlg G = c * u₀ + b * w₀ ∧
      0 = c * v₀ + a * w₀ ∧
      0 = a * u₀ + b * v₀)
    (hzB : ∃ u₁ v₁ w₁ : AddMonoidAlgebra F2 G,
      0 = c * u₁ + b * w₁ ∧
      b + εb • socleAlg G = c * v₁ + a * w₁ ∧
      0 = a * u₁ + b * v₁) :
    IsPrincipalTriple a b c := by
  obtain ⟨u₀, v₀, w₀, hA0, hA1, _⟩ := hzA
  obtain ⟨u₁, v₁, w₁, _, hB1, _⟩ := hzB
  rcases f2_cases' (augAlg w₀) with hw0 | hw1
  · have haug_unit : augAlg (1 + w₀ * w₁) = 1 := by
      rw [augAlg_add, augAlg_one, augAlg_mul, hw0, zero_mul, add_zero]
    obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.1 (isUnit_of_augAlg_eq_one_twoGroup hexp haug_unit)
    have haug_t : augAlg t = 1 := by
      have h1 := congrArg augAlg ht
      rw [augAlg_mul, haug_unit, one_mul, augAlg_one] at h1
      exact h1
    have ha_eq : a = c * u₀ + b * w₀ + εa • socleAlg G := by
      apply eq_of_add_eq_zero_alg
      calc
        a + (c * u₀ + b * w₀ + εa • socleAlg G)
            = (a + εa • socleAlg G) + (c * u₀ + b * w₀) := by ring
        _ = (c * u₀ + b * w₀) + (c * u₀ + b * w₀) := by rw [hA0]
        _ = 0 := add_self_alg _
    have hb_rel : b * (1 + w₀ * w₁) =
        c * (v₁ + u₀ * w₁) + (εb + εa * augAlg w₁) • socleAlg G := by
      have hJw1 : (εa • socleAlg G) * w₁ = (εa * augAlg w₁) • socleAlg G := by
        rw [smul_mul_assoc, socleAlg_mul, smul_smul]
      have hsub : b + εb • socleAlg G =
          c * (v₁ + u₀ * w₁) + b * (w₀ * w₁) + (εa * augAlg w₁) • socleAlg G := by
        calc
          b + εb • socleAlg G = c * v₁ + (c * u₀ + b * w₀ + εa • socleAlg G) * w₁ := by
            rw [hB1, ha_eq]
          _ = c * (v₁ + u₀ * w₁) + b * (w₀ * w₁) + (εa • socleAlg G) * w₁ := by ring
          _ = c * (v₁ + u₀ * w₁) + b * (w₀ * w₁) + (εa * augAlg w₁) • socleAlg G := by rw [hJw1]
      apply eq_of_add_eq_zero_alg
      calc
        b * (1 + w₀ * w₁) + (c * (v₁ + u₀ * w₁) + (εb + εa * augAlg w₁) • socleAlg G)
            = (b + εb • socleAlg G) +
                (c * (v₁ + u₀ * w₁) + b * (w₀ * w₁) + (εa * augAlg w₁) • socleAlg G) := by
              rw [add_smul]; ring
        _ = 0 := by rw [hsub, add_self_alg]
    by_cases hc0 : c = 0
    · exfalso
      rw [hc0, zero_mul, zero_add] at hb_rel
      have hbt := congrArg (· * t) hb_rel
      rw [mul_assoc, ht, mul_one, smul_mul_assoc, socleAlg_mul, haug_t, one_smul] at hbt
      rcases f2_cases' (εb + εa * augAlg w₁) with h0 | h1
      · rw [h0, zero_smul] at hbt; exact hb0 hbt
      · rw [h1, one_smul] at hbt; exact hbJ hbt
    · obtain ⟨qc, hqc⟩ := socleAlg_mem_ideal_of_ne_zero hexp hc0
      have hb_div : b = c * ((v₁ + u₀ * w₁ + (εb + εa * augAlg w₁) • qc) * t) := by
        calc
          b = b * ((1 + w₀ * w₁) * t) := by rw [ht, mul_one]
          _ = (b * (1 + w₀ * w₁)) * t := by ring
          _ = (c * (v₁ + u₀ * w₁) + (εb + εa * augAlg w₁) • (c * qc)) * t := by
            rw [hb_rel, hqc]
          _ = c * ((v₁ + u₀ * w₁ + (εb + εa * augAlg w₁) • qc) * t) := by
            rw [← mul_smul_comm]; ring
      let b' := (v₁ + u₀ * w₁ + (εb + εa * augAlg w₁) • qc) * t
      have ha_div : a = c * (u₀ + b' * w₀ + εa • qc) := by
        calc
          a = c * u₀ + (c * b') * w₀ + εa • (c * qc) := by rw [ha_eq, ← hb_div, hqc]
          _ = c * (u₀ + b' * w₀ + εa • qc) := by
            rw [← mul_smul_comm]; ring
      exact ⟨c, u₀ + b' * w₀ + εa • qc, b', 1, 0, 0, 1, ha_div, hb_div, by ring, by ring⟩
  · obtain ⟨wi, hwi⟩ := isUnit_iff_exists_inv.1 (isUnit_of_augAlg_eq_one_twoGroup hexp hw1)
    have ha_w0 : a * w₀ = c * v₀ := (eq_of_add_eq_zero_alg hA1.symm).symm
    have ha_div : a = c * (v₀ * wi) := by
      calc
        a = a * (w₀ * wi) := by rw [hwi, mul_one]
        _ = (a * w₀) * wi := by ring
        _ = c * (v₀ * wi) := by rw [ha_w0]; ring
    have hc0 : c ≠ 0 := fun hc => ha0 (by rw [ha_div, hc, zero_mul])
    obtain ⟨qc, hqc⟩ := socleAlg_mem_ideal_of_ne_zero hexp hc0
    have hb_w0 : b * w₀ = a + εa • socleAlg G + c * u₀ := by
      apply eq_of_add_eq_zero_alg
      calc
        b * w₀ + (a + εa • socleAlg G + c * u₀)
            = (a + εa • socleAlg G) + (c * u₀ + b * w₀) := by ring
        _ = 0 := by rw [hA0, add_self_alg]
    have hb_div : b = c * ((v₀ * wi + εa • qc + u₀) * wi) := by
      calc
        b = b * (w₀ * wi) := by rw [hwi, mul_one]
        _ = (b * w₀) * wi := by ring
        _ = (c * (v₀ * wi) + εa • (c * qc) + c * u₀) * wi := by
          rw [hb_w0, ← ha_div, hqc]
        _ = c * ((v₀ * wi + εa • qc + u₀) * wi) := by
          rw [← mul_smul_comm]; ring
    exact ⟨c, v₀ * wi, (v₀ * wi + εa • qc + u₀) * wi, 1, 0, 0, 1, ha_div, hb_div,
      by ring, by ring⟩

/-- Weight-complementing trim vector: `v` if `hammingNorm v ≤ |G| / 2`, else `v + 1`. -/
def trimVec (v : G → F2) : G → F2 :=
  if hammingNorm v ≤ Fintype.card G / 2 then v else fun g => v g + 1

omit [AddCommGroup G] in
private theorem hammingNorm_add_one (v : G → F2) :
    hammingNorm v + hammingNorm (fun g => v g + 1) = Fintype.card G := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun g : G => v g ≠ 0)
      (Finset.univ.filter fun g : G => v g + 1 ≠ 0) := by
    rw [Finset.disjoint_filter]
    intro g _ h1 h2
    rcases f2_cases' (v g) with h | h
    · exact h1 h
    · rw [h, F2.add_self] at h2; exact h2 rfl
  have hunion : (Finset.univ.filter fun g : G => v g ≠ 0) ∪
      (Finset.univ.filter fun g : G => v g + 1 ≠ 0) = Finset.univ := by
    ext g
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases f2_cases' (v g) with h | h
    · right; rw [h, zero_add]; exact one_ne_zero
    · left; rw [h]; exact one_ne_zero
  dsimp only [hammingNorm]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

omit [AddCommGroup G] in
/-- `trimVec v` always has Hamming weight at most `|G| / 2`. -/
theorem hammingNorm_trimVec_le (v : G → F2) :
    hammingNorm (trimVec v) ≤ Fintype.card G / 2 := by
  dsimp only [trimVec]
  split_ifs with h
  · exact h
  · have hsum := hammingNorm_add_one v
    omega

/-- In `𝔽₂[G]`, `trimVec v` differs from `v` by a scalar multiple of the socle `socleAlg G`. -/
theorem toAlg_trimVec (v : G → F2) :
    ∃ ε : F2, toAlg (trimVec v) = toAlg v + ε • socleAlg G := by
  dsimp only [trimVec]
  split_ifs with h
  · exact ⟨0, by simp⟩
  · refine ⟨1, ?_⟩
    rw [one_smul]
    ext g
    rw [coeff_toAlg]
    change v g + 1 = (toAlg v).coeff g + (socleAlg G).coeff g
    rw [coeff_toAlg, coeff_socleAlg]

/-- Over any finite abelian 2-group `G`, if `(a, b, c)` is non-principal and `a² = b² = c² = 0`,
then `(groupCode a b c).zDistance ≤ |G| / 2`. -/
theorem single_block_zLogical_of_sq_zero_twoGroup [DecidableEq G] {e : ℕ}
    (hexp : ∀ g : G, (2 ^ e) • g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c))
    (ha_sq : toAlg a * toAlg a = 0) (hb_sq : toAlg b * toAlg b = 0)
    (hc_sq : toAlg c * toAlg c = 0) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  have haugA : augAlg (toAlg a) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup hexp fun hu => by
      obtain ⟨ai, hai⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg a, 1, toAlg b * ai, toAlg c * ai, 1, 0, 0, by ring,
        by calc toAlg b = toAlg b * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg b * ai) := by ring,
        by calc toAlg c = toAlg c * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg c * ai) := by ring, by ring⟩
  have haugB : augAlg (toAlg b) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup hexp fun hu => by
      obtain ⟨bi, hbi⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg b, toAlg a * bi, 1, toAlg c * bi, 0, 1, 0,
        by calc toAlg a = toAlg a * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg a * bi) := by ring, by ring,
        by calc toAlg c = toAlg c * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg c * bi) := by ring, by ring⟩
  have haugC : augAlg (toAlg c) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup hexp fun hu => by
      obtain ⟨ci, hci⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg c, toAlg a * ci, toAlg b * ci, 1, 0, 0, 1,
        by calc toAlg a = toAlg a * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg a * ci) := by ring,
        by calc toAlg b = toAlg b * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg b * ci) := by ring, by ring, by ring⟩
  have hker_of : ∀ (f : G → F2), augAlg (toAlg f) = 0 → toAlg f * toAlg f = 0 →
      (circMatrix f)ᵀ *ᵥ rev (trimVec f) = 0 := fun f haugf hsqf => by
    obtain ⟨ε, hε⟩ := toAlg_trimVec f
    have hrev : rev ((circMatrix f)ᵀ *ᵥ rev (trimVec f)) = rev 0 := by
      apply toAlg.injective
      rw [rev_zero, map_zero, rev_circMatrix_transpose_mulVec, rev_rev, toAlg_circMatrix_mulVec,
        hε, mul_add, hsqf, zero_add, mul_smul_comm, mul_socleAlg, haugf, zero_smul, smul_zero]
    rw [← rev_rev ((circMatrix f)ᵀ *ᵥ rev (trimVec f)), hrev, rev_rev]
  have hzA_memX : ofBlks (rev (trimVec a)) 0 0 ∈ (groupCode a b c).C_X.dual := by
    rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      hX_mulVec_eq_zero_iff]
    simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero,
      hker_of a haugA ha_sq]
  have hzB_memX : ofBlks 0 (rev (trimVec b)) 0 ∈ (groupCode a b c).C_X.dual := by
    rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      hX_mulVec_eq_zero_iff]
    simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero,
      hker_of b haugB hb_sq]
  have hzC_memX : ofBlks 0 0 (rev (trimVec c)) ∈ (groupCode a b c).C_X.dual := by
    rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
      hX_mulVec_eq_zero_iff]
    simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, zero_add,
      hker_of c haugC hc_sq]
  have hnorm_le : ∀ v : G → F2, hammingNorm (rev (trimVec v)) ≤ Fintype.card G / 2 := fun v => by
    rw [hammingNorm_rev]; exact hammingNorm_trimVec_le v
  by_cases hAnot : ofBlks (rev (trimVec a)) 0 0 ∉ (groupCode a b c).C_Z
  · exact (CSSCode.zDistance_le hzA_memX hAnot).trans (by
      rw [hammingNorm_eq_sum_blk]
      simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_zero, add_zero]
      exact_mod_cast hnorm_le a)
  · by_cases hBnot : ofBlks 0 (rev (trimVec b)) 0 ∉ (groupCode a b c).C_Z
    · exact (CSSCode.zDistance_le hzB_memX hBnot).trans (by
        rw [hammingNorm_eq_sum_blk]
        simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_zero, zero_add,
          add_zero]
        exact_mod_cast hnorm_le b)
    · by_cases hCnot : ofBlks 0 0 (rev (trimVec c)) ∉ (groupCode a b c).C_Z
      · exact (CSSCode.zDistance_le hzC_memX hCnot).trans (by
          rw [hammingNorm_eq_sum_blk]
          simp only [blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_zero, zero_add]
          exact_mod_cast hnorm_le c)
      · exfalso
        push Not at hAnot hBnot hCnot
        obtain ⟨εa, hεa⟩ := toAlg_trimVec a
        obtain ⟨εb, hεb⟩ := toAlg_trimVec b
        obtain ⟨εc, hεc⟩ := toAlg_trimVec c
        have hz_alg : ∀ {x₀ x₁ x₂ : G → F2},
            ofBlks (rev x₀) (rev x₁) (rev x₂) ∈ (groupCode a b c).C_Z →
            ∃ u v w : AddMonoidAlgebra F2 G,
              toAlg x₀ = toAlg c * u + toAlg b * w ∧
              toAlg x₁ = toAlg c * v + toAlg a * w ∧
              toAlg x₂ = toAlg a * u + toAlg b * v := by
          intro x₀ x₁ x₂ hmem
          rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem
          obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
          refine ⟨toAlg (rev u), toAlg (rev v), toAlg (rev w), ?_, ?_, ?_⟩
          · have := congrArg (fun t => toAlg (rev t)) h0
            simpa [blk_ofBlks_zero, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
              toAlg_circMatrix_mulVec] using this
          · have := congrArg (fun t => toAlg (rev t)) h1
            simpa [blk_ofBlks_one, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
              toAlg_circMatrix_mulVec] using this
          · have := congrArg (fun t => toAlg (rev t)) h2
            simpa [blk_ofBlks_two, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
              toAlg_circMatrix_mulVec] using this
        have hAalg : ∃ u v w : AddMonoidAlgebra F2 G,
            toAlg a + εa • socleAlg G = toAlg c * u + toAlg b * w ∧
            0 = toAlg c * v + toAlg a * w ∧ 0 = toAlg a * u + toAlg b * v := by
          have hmem : ofBlks (rev (trimVec a)) (rev 0) (rev 0) ∈ (groupCode a b c).C_Z := by
            simpa [rev_zero] using hAnot
          simpa [hεa] using hz_alg hmem
        have hBalg : ∃ u v w : AddMonoidAlgebra F2 G,
            0 = toAlg c * u + toAlg b * w ∧
            toAlg b + εb • socleAlg G = toAlg c * v + toAlg a * w ∧
            0 = toAlg a * u + toAlg b * v := by
          have hmem : ofBlks (rev 0) (rev (trimVec b)) (rev 0) ∈ (groupCode a b c).C_Z := by
            simpa [rev_zero] using hBnot
          simpa [hεb] using hz_alg hmem
        have hCalg : ∃ u v w : AddMonoidAlgebra F2 G,
            0 = toAlg c * u + toAlg b * w ∧
            0 = toAlg c * v + toAlg a * w ∧
            toAlg c + εc • socleAlg G = toAlg a * u + toAlg b * v := by
          have hmem : ofBlks (rev 0) (rev 0) (rev (trimVec c)) ∈ (groupCode a b c).C_Z := by
            simpa [rev_zero] using hCnot
          simpa [hεc] using hz_alg hmem
        rcases exists_two_ne_zero_ne_socle_of_not_isPrincipalTriple hexp hnotP with
            ⟨⟨ha0, _⟩, ⟨hb0, hbJ⟩⟩ | ⟨⟨ha0, _⟩, ⟨hc0, hcJ⟩⟩ | ⟨⟨hb0, _⟩, ⟨hc0, hcJ⟩⟩
        · exact hnotP (isPrincipalTriple_of_two_mem_im_hZTranspose_twoGroup hexp ha0 hb0 hbJ
            εa εb hAalg hBalg)
        · have hA' : ∃ u v w : AddMonoidAlgebra F2 G,
              toAlg a + εa • socleAlg G = toAlg b * u + toAlg c * w ∧
              0 = toAlg b * v + toAlg a * w ∧ 0 = toAlg a * u + toAlg c * v := by
            obtain ⟨u, v, w, h0, h1, h2⟩ := hAalg
            exact ⟨w, v, u, by rw [h0]; ring, by rw [h2]; ring, by rw [h1]; ring⟩
          have hC' : ∃ u v w : AddMonoidAlgebra F2 G,
              0 = toAlg b * u + toAlg c * w ∧
              toAlg c + εc • socleAlg G = toAlg b * v + toAlg a * w ∧
              0 = toAlg a * u + toAlg c * v := by
            obtain ⟨u, v, w, h0, h1, h2⟩ := hCalg
            exact ⟨w, v, u, by rw [h0]; ring, by rw [h2]; ring, by rw [h1]; ring⟩
          obtain ⟨g, a', c', b', u, v, w, h1, h2, h3, h4⟩ :=
            isPrincipalTriple_of_two_mem_im_hZTranspose_twoGroup hexp ha0 hc0 hcJ εa εc hA' hC'
          exact hnotP ⟨g, a', b', c', u, w, v, h1, h3, h2, by rw [← h4]; ring⟩
        · have hB' : ∃ u v w : AddMonoidAlgebra F2 G,
              toAlg b + εb • socleAlg G = toAlg a * u + toAlg c * w ∧
              0 = toAlg a * v + toAlg b * w ∧ 0 = toAlg b * u + toAlg c * v := by
            obtain ⟨u, v, w, h0, h1, h2⟩ := hBalg
            exact ⟨w, u, v, by rw [h1]; ring, h2, by rw [h0]; ring⟩
          have hC' : ∃ u v w : AddMonoidAlgebra F2 G,
              0 = toAlg a * u + toAlg c * w ∧
              toAlg c + εc • socleAlg G = toAlg a * v + toAlg b * w ∧
              0 = toAlg b * u + toAlg c * v := by
            obtain ⟨u, v, w, h0, h1, h2⟩ := hCalg
            exact ⟨w, u, v, by rw [h1]; ring, h2, by rw [h0]; ring⟩
          obtain ⟨g, b', c', a', u, v, w, h1, h2, h3, h4⟩ :=
            isPrincipalTriple_of_two_mem_im_hZTranspose_twoGroup hexp hb0 hc0 hcJ εb εc hB' hC'
          exact hnotP ⟨g, a', b', c', w, u, v, h3, h1, h2, by rw [← h4]; ring⟩

end TwoGroupLocal

/-! ### Part 2: Universal `d_Z ≤ |G| / 2` for elementary abelian 2-groups `ℤ₂^m` and `ℤ₂³` -/

section ElemTwoGroup

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Universal half-order `Z`-distance bound for every elementary abelian 2-group `ℤ₂^m`**:
for *any* finite abelian group `G` of exponent `2` (`∀ g : G, g + g = 0`, any order `2^m`) and
any non-principal triple `(a, b, c)` over `𝔽₂[G]`, `(groupCode a b c).zDistance ≤ |G| / 2`. -/
theorem zDistance_le_half_card_of_elemTwoGroup_of_not_isPrincipalTriple [DecidableEq G]
    (helem : ∀ g : G, g + g = 0) {a b c : G → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ (Fintype.card G / 2 : ℕ) := by
  have hexp : ∀ g : G, (2 ^ 1) • g = 0 := fun g => by rw [pow_one, two_nsmul]; exact helem g
  have hsq_of_aug0 : ∀ f : G → F2, augAlg (toAlg f) = 0 → toAlg f * toAlg f = 0 := fun f h0 => by
    have hpow := pow_two_pow_eq_zero_of_augAlg_eq_zero hexp h0
    simpa [pow_one, sq] using hpow
  have haugA : augAlg (toAlg a) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup hexp fun hu => by
      obtain ⟨ai, hai⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg a, 1, toAlg b * ai, toAlg c * ai, 1, 0, 0, by ring,
        by calc toAlg b = toAlg b * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg b * ai) := by ring,
        by calc toAlg c = toAlg c * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg c * ai) := by ring, by ring⟩
  have haugB : augAlg (toAlg b) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup hexp fun hu => by
      obtain ⟨bi, hbi⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg b, toAlg a * bi, 1, toAlg c * bi, 0, 1, 0,
        by calc toAlg a = toAlg a * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg a * bi) := by ring, by ring,
        by calc toAlg c = toAlg c * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg c * bi) := by ring, by ring⟩
  have haugC : augAlg (toAlg c) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup hexp fun hu => by
      obtain ⟨ci, hci⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg c, toAlg a * ci, toAlg b * ci, 1, 0, 0, 1,
        by calc toAlg a = toAlg a * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg a * ci) := by ring,
        by calc toAlg b = toAlg b * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg b * ci) := by ring, by ring, by ring⟩
  exact single_block_zLogical_of_sq_zero_twoGroup hexp hnotP
    (hsq_of_aug0 a haugA) (hsq_of_aug0 b haugB) (hsq_of_aug0 c haugC)

/-- **Unconditional Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every elementary abelian
2-group of order `≤ 8`** (including `ℤ₂`, `ℤ₂ × ℤ₂`, and `ℤ₂³`). -/
theorem zDistance_le_xDistance_of_elemTwoGroup_of_card_le_eight [DecidableEq G]
    (helem : ∀ g : G, g + g = 0) (hcard : Fintype.card G ≤ 8) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have hexp : ∀ g : G, (2 ^ 1) • g = 0 := fun g => by rw [pow_one, two_nsmul]; exact helem g
  by_cases hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)
  · exact zDistance_le_xDistance_of_isPrincipalTriple hP
  · by_cases h3 : (groupCode a b c).xDistance ≤ 3
    · exact zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three hexp h3
    · have h4le : (4 : ℕ∞) ≤ (groupCode a b c).xDistance := by
        cases hd : (groupCode a b c).xDistance with
        | top => exact le_top
        | coe d =>
          rw [hd] at h3
          have : ¬ d ≤ 3 := fun h => h3 (by exact_mod_cast h)
          exact_mod_cast (by omega : 4 ≤ d)
      have hdz := zDistance_le_half_card_of_elemTwoGroup_of_not_isPrincipalTriple helem hP
      have hhalf : (Fintype.card G / 2 : ℕ) ≤ 4 := by omega
      exact (hdz.trans (by exact_mod_cast hhalf)).trans h4le

/-- **Unconditional `d_Z ≤ d_X` on `G = ℤ₂³` (`24` qubits)**—the exact group where
`k = 3 · dim(ker A ∩ ker B ∩ ker C)` fails
(`Tricycle.Counterexample.nonprincipal_numLogical_ne_three_mul_commonKer`). -/
theorem zDistance_le_xDistance_z2Cube (a b c : ZMod 2 × ZMod 2 × ZMod 2 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_elemTwoGroup_of_card_le_eight
    (fun ⟨x, y, z⟩ => by fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
    (by decide) a b c

/-- On `G = ℤ₂³`, the overall distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_z2Cube (a b c : ZMod 2 × ZMod 2 × ZMod 2 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_z2Cube a b c)]

end ElemTwoGroup

/-! ### Part 3: Unconditional `d_Z ≤ 4` and `d_Z ≤ d_X` on `G = ℤ₂ × ℤ₄` -/

section Z2Z4Code

private abbrev Z2Z4 := ZMod 2 × ZMod 4

private theorem sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ i : ZMod 2, f i) = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem sum_zmod4 {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    (∑ i : ZMod 4, f i) = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private theorem z2z4_exp (g : Z2Z4) : (2 ^ 2) • g = 0 := by
  rcases g with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

private theorem zmod4_exp (g : ZMod 4) : (2 ^ 2) • g = 0 := by
  fin_cases g <;> decide

private noncomputable def projZ4 :
    AddMonoidAlgebra F2 Z2Z4 →+* AddMonoidAlgebra F2 (ZMod 4) :=
  AddMonoidAlgebra.mapDomainRingHom F2 (AddMonoidHom.snd (ZMod 2) (ZMod 4))

private theorem coeff_projZ4 (r : AddMonoidAlgebra F2 Z2Z4) (j : ZMod 4) :
    (projZ4 r).coeff j = r.coeff (0, j) + r.coeff (1, j) := by
  classical
  have hr := AddMonoidAlgebra.sum_coeff_single r
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hr
  conv_lhs => rw [← hr, map_sum]
  have hterm : ∀ g : Z2Z4, projZ4 (AddMonoidAlgebra.single g (r.coeff g)) =
      AddMonoidAlgebra.single g.2 (r.coeff g) := fun g => by
    simp [projZ4, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  simp_rw [hterm]
  have hsum_coeff : ∀ (s : Finset Z2Z4) (f : Z2Z4 → AddMonoidAlgebra F2 (ZMod 4)),
      (∑ x ∈ s, f x).coeff j = ∑ x ∈ s, (f x).coeff j := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hsum_coeff, Fintype.sum_prod_type, sum_zmod2]
  have hinner : ∀ i : ZMod 2,
      (∑ k : ZMod 4, (AddMonoidAlgebra.single k (r.coeff (i, k))).coeff j) = r.coeff (i, j) :=
    fun i => by
      rw [Finset.sum_eq_single j]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro k _ hk
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hk.symm]
      · simp
  rw [hinner 0, hinner 1]

private theorem augAlg_projZ4 (r : AddMonoidAlgebra F2 Z2Z4) :
    augAlg (projZ4 r) = augAlg r := by
  dsimp only [augAlg]
  simp_rw [coeff_projZ4]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact (sum_zmod2 (fun i : ZMod 2 => ∑ j : ZMod 4, r.coeff (i, j))).symm

private theorem zmod4_ideal_and_cube {r : AddMonoidAlgebra F2 (ZMod 4)}
    (haug : augAlg r = 0) (hr2 : r * r ≠ 0) :
    r * r * r ≠ 0 ∧ ∀ s : AddMonoidAlgebra F2 (ZMod 4), augAlg s = 0 →
      ∃ q : AddMonoidAlgebra F2 (ZMod 4), s = r * q := by
  have hord : addOrderOf (1 : ZMod 4) = 4 := by
    rw [addOrderOf_eq_iff (by omega)]
    refine ⟨by decide, fun m hm4 hm0 => ?_⟩
    interval_cases m <;> decide
  have hcy_eq : cyclicNorm (1 : ZMod 4) = socleAlg (ZMod 4) := by
    ext j
    rw [cyclicNorm]
    have hsc : (∑ k : Fin (addOrderOf (1 : ZMod 4)),
        AddMonoidAlgebra.single ((k : ℕ) • (1 : ZMod 4)) (1 : F2)).coeff j =
        ∑ k : Fin (addOrderOf (1 : ZMod 4)),
          (AddMonoidAlgebra.single ((k : ℕ) • (1 : ZMod 4)) (1 : F2)).coeff j := by
      have hgen : ∀ (s : Finset (Fin (addOrderOf (1 : ZMod 4))))
          (f : Fin (addOrderOf (1 : ZMod 4)) → AddMonoidAlgebra F2 (ZMod 4)),
          (∑ x ∈ s, f x).coeff j = ∑ x ∈ s, (f x).coeff j := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      exact hgen _ _
    rw [hsc, coeff_socleAlg]
    let k0 : Fin (addOrderOf (1 : ZMod 4)) := ⟨j.val, by rw [hord]; exact j.val_lt⟩
    rw [Finset.sum_eq_single k0]
    · have hk0 : (k0 : ℕ) • (1 : ZMod 4) = j := by
        simp [k0, nsmul_eq_mul, mul_one]
      rw [hk0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro k _ hk
      have hne : j ≠ (k : ℕ) • (1 : ZMod 4) := by
        intro heq
        apply hk
        apply Fin.ext
        have hk4 : k.val < 4 := by have := k.isLt; omega
        have hval := congrArg ZMod.val heq
        simp only [nsmul_eq_mul, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hk4] at hval
        exact hval.symm
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
    · simp
  have hmul_cy_zero : ∀ u : AddMonoidAlgebra F2 (ZMod 4),
      augAlg u = 0 → u * cyclicNorm (1 : ZMod 4) = 0 := fun u hu => by
    rw [hcy_eq, mul_socleAlg, hu, zero_smul]
  obtain ⟨r', hr'⟩ := exists_eq_oneAdd_mul_of_mul_cyclicNorm_eq_zero (1 : ZMod 4)
    (hmul_cy_zero r haug)
  have hY4 : oneAdd (1 : ZMod 4) ^ 4 = 0 :=
    pow_two_pow_eq_zero_of_augAlg_eq_zero (e := 2) zmod4_exp (augAlg_oneAdd 1)
  have hr'_aug : augAlg r' = 1 := by
    rcases f2_cases' (augAlg r') with h0 | h1
    · exfalso
      obtain ⟨r'', hr''⟩ := exists_eq_oneAdd_mul_of_mul_cyclicNorm_eq_zero (1 : ZMod 4)
        (hmul_cy_zero r' h0)
      apply hr2
      calc
        r * r = (oneAdd (1 : ZMod 4) ^ 4) * (r'' * r'') := by rw [hr', hr'']; ring
        _ = 0 := by rw [hY4, zero_mul]
    · exact h1
  obtain ⟨ri, hri⟩ := isUnit_iff_exists_inv.1 (isUnit_of_augAlg_eq_one_twoGroup zmod4_exp hr'_aug)
  have hY3_ne : oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : AddMonoidAlgebra F2 (ZMod 4) => u.coeff 0) h0
    have hexpY3 : oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) =
        (1 : AddMonoidAlgebra F2 (ZMod 4)) + AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2) +
          AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2) +
          AddMonoidAlgebra.single (3 : ZMod 4) (1 : F2) := by
      have hsq : oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) =
          (1 : AddMonoidAlgebra F2 (ZMod 4)) + AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2) := by
        rw [oneAdd]
        calc
          ((1 : AddMonoidAlgebra F2 (ZMod 4)) + AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2)) *
              ((1 : AddMonoidAlgebra F2 (ZMod 4)) +
                AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2))
              = (1 : AddMonoidAlgebra F2 (ZMod 4)) +
                (AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2) +
                  AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2)) +
                AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2) *
                  AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2) := by ring
          _ = (1 : AddMonoidAlgebra F2 (ZMod 4)) +
                AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2) := by
            rw [add_self_alg, add_zero, AddMonoidAlgebra.single_mul_single, mul_one]
            rfl
      rw [hsq, oneAdd, add_mul, mul_add, mul_add, one_mul, mul_one,
        AddMonoidAlgebra.single_mul_single, mul_one]
      have h21 : (2 : ZMod 4) + 1 = 3 := by decide
      rw [h21]; ring
    rw [hexpY3] at hc
    have hval : ((1 : AddMonoidAlgebra F2 (ZMod 4)) +
        AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2) +
        AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2) +
        AddMonoidAlgebra.single (3 : ZMod 4) (1 : F2)).coeff 0 = 1 := by
      change (1 : AddMonoidAlgebra F2 (ZMod 4)).coeff 0 +
        (AddMonoidAlgebra.single (1 : ZMod 4) (1 : F2)).coeff 0 +
        (AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2)).coeff 0 +
        (AddMonoidAlgebra.single (3 : ZMod 4) (1 : F2)).coeff 0 = 1
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0 : ZMod 4) ≠ 1 by decide),
        Finsupp.single_eq_of_ne (show (0 : ZMod 4) ≠ 2 by decide),
        Finsupp.single_eq_of_ne (show (0 : ZMod 4) ≠ 3 by decide)]
      decide
    rw [hval] at hc
    exact one_ne_zero hc
  constructor
  · intro hcube
    apply hY3_ne
    calc
      oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4)
          = (oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4) * oneAdd (1 : ZMod 4)) *
              ((r' * ri) * (r' * ri) * (r' * ri)) := by rw [hri, mul_one, mul_one, mul_one]
      _ = (r * r * r) * (ri * ri * ri) := by rw [hr']; ring
      _ = 0 := by rw [hcube, zero_mul]
  · intro s hs
    obtain ⟨s', hs'⟩ := exists_eq_oneAdd_mul_of_mul_cyclicNorm_eq_zero (1 : ZMod 4)
      (hmul_cy_zero s hs)
    refine ⟨ri * s', ?_⟩
    calc
      s = oneAdd (1 : ZMod 4) * s' := hs'
      _ = oneAdd (1 : ZMod 4) * ((r' * ri) * s') := by rw [hri, one_mul]
      _ = (oneAdd (1 : ZMod 4) * r') * (ri * s') := by ring
      _ = r * (ri * s') := by rw [← hr']

private theorem z2z4_sq_eq (a : Z2Z4 → F2) (haug : augAlg (toAlg a) = 0)
    (ha2 : toAlg a * toAlg a ≠ 0) :
    toAlg a * toAlg a = oneAdd ((0, 2) : Z2Z4) := by
  have hsq : toAlg a * toAlg a =
      ∑ g : Z2Z4, AddMonoidAlgebra.single (2 • g) (a g) := by
    have hto : toAlg a = ∑ g : Z2Z4, AddMonoidAlgebra.single g (a g) := by
      have h := AddMonoidAlgebra.sum_coeff_single (toAlg a)
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
      conv_lhs => rw [← h]
      refine Finset.sum_congr rfl fun g _ => by rw [coeff_toAlg]
    have hsum_sq : ∀ (s : Finset Z2Z4) (f : Z2Z4 → AddMonoidAlgebra F2 Z2Z4),
        (∑ g ∈ s, f g) ^ 2 = ∑ g ∈ s, (f g) ^ 2 := fun s f => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        calc
          (f x + ∑ g ∈ s, f g) ^ 2 = f x ^ 2 + (f x * ∑ g ∈ s, f g + f x * ∑ g ∈ s, f g) +
              (∑ g ∈ s, f g) ^ 2 := by ring
          _ = f x ^ 2 + (∑ g ∈ s, f g) ^ 2 := by rw [add_self_alg, add_zero]
    rw [← sq, hto, hsum_sq]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sq, AddMonoidAlgebra.single_mul_single, two_nsmul]
    have hmul : a g * a g = a g := by rcases f2_cases' (a g) with h | h <;> rw [h] <;> rfl
    rw [hmul]
  have hcoeff : ∀ x : Z2Z4, (toAlg a * toAlg a).coeff x =
      ∑ g : Z2Z4, (AddMonoidAlgebra.single (2 • g) (a g)).coeff x := fun x => by
    rw [hsq]
    have hgen : ∀ (s : Finset Z2Z4) (f : Z2Z4 → AddMonoidAlgebra F2 Z2Z4),
        (∑ g ∈ s, f g).coeff x = ∑ g ∈ s, (f g).coeff x := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert y s hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, ← ih]; rfl
    exact hgen _ _
  have hsum8 : ∀ f : Z2Z4 → F2, (∑ g : Z2Z4, f g) =
      f (0, 0) + f (0, 1) + f (0, 2) + f (0, 3) +
      f (1, 0) + f (1, 1) + f (1, 2) + f (1, 3) := fun f => by
    rw [Fintype.sum_prod_type, sum_zmod2]
    simp_rw [sum_zmod4]
    ring
  have hev_eq : a (0, 0) + a (0, 2) + a (1, 0) + a (1, 2) =
      a (0, 1) + a (0, 3) + a (1, 1) + a (1, 3) := by
    have hsum0 : a (0, 0) + a (0, 1) + a (0, 2) + a (0, 3) +
        a (1, 0) + a (1, 1) + a (1, 2) + a (1, 3) = 0 := by
      have h := haug
      dsimp only [augAlg] at h
      simp_rw [coeff_toAlg] at h
      rw [hsum8] at h
      exact h
    have hpair : (a (0, 0) + a (0, 2) + a (1, 0) + a (1, 2)) +
        (a (0, 1) + a (0, 3) + a (1, 1) + a (1, 3)) = 0 := by
      calc
        _ = a (0, 0) + a (0, 1) + a (0, 2) + a (0, 3) +
            a (1, 0) + a (1, 1) + a (1, 2) + a (1, 3) := by ring
        _ = 0 := hsum0
    rcases f2_cases' (a (0, 0) + a (0, 2) + a (1, 0) + a (1, 2)) with h1 | h1 <;>
      rcases f2_cases' (a (0, 1) + a (0, 3) + a (1, 1) + a (1, 3)) with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, zero_add] at hpair; exact absurd hpair one_ne_zero
    · rw [h1, h2, add_zero] at hpair; exact absurd hpair one_ne_zero
    · rw [h1, h2]
  have h00_val : (toAlg a * toAlg a).coeff (0, 0) =
      a (0, 0) + a (0, 2) + a (1, 0) + a (1, 2) := by
    rw [hcoeff, hsum8]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have d0 : (2 : ℕ) • ((0 : ZMod 2), (0 : ZMod 4)) = (0, 0) := by decide
    have d1 : (2 : ℕ) • ((0 : ZMod 2), (1 : ZMod 4)) ≠ (0, 0) := by decide
    have d2 : (2 : ℕ) • ((0 : ZMod 2), (2 : ZMod 4)) = (0, 0) := by decide
    have d3 : (2 : ℕ) • ((0 : ZMod 2), (3 : ZMod 4)) ≠ (0, 0) := by decide
    have d4 : (2 : ℕ) • ((1 : ZMod 2), (0 : ZMod 4)) = (0, 0) := by decide
    have d5 : (2 : ℕ) • ((1 : ZMod 2), (1 : ZMod 4)) ≠ (0, 0) := by decide
    have d6 : (2 : ℕ) • ((1 : ZMod 2), (2 : ZMod 4)) = (0, 0) := by decide
    have d7 : (2 : ℕ) • ((1 : ZMod 2), (3 : ZMod 4)) ≠ (0, 0) := by decide
    simp only [d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte]; ring
  have h02_val : (toAlg a * toAlg a).coeff (0, 2) =
      a (0, 1) + a (0, 3) + a (1, 1) + a (1, 3) := by
    rw [hcoeff, hsum8]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have d0 : (2 : ℕ) • ((0 : ZMod 2), (0 : ZMod 4)) ≠ (0, 2) := by decide
    have d1 : (2 : ℕ) • ((0 : ZMod 2), (1 : ZMod 4)) = (0, 2) := by decide
    have d2 : (2 : ℕ) • ((0 : ZMod 2), (2 : ZMod 4)) ≠ (0, 2) := by decide
    have d3 : (2 : ℕ) • ((0 : ZMod 2), (3 : ZMod 4)) = (0, 2) := by decide
    have d4 : (2 : ℕ) • ((1 : ZMod 2), (0 : ZMod 4)) ≠ (0, 2) := by decide
    have d5 : (2 : ℕ) • ((1 : ZMod 2), (1 : ZMod 4)) = (0, 2) := by decide
    have d6 : (2 : ℕ) • ((1 : ZMod 2), (2 : ZMod 4)) ≠ (0, 2) := by decide
    have d7 : (2 : ℕ) • ((1 : ZMod 2), (3 : ZMod 4)) = (0, 2) := by decide
    simp only [d0, d1, d2, d3, d4, d5, d6, d7, ↓reduceIte]; ring
  have h2range : ∀ g : Z2Z4, (2 : ℕ) • g = (0, 0) ∨ (2 : ℕ) • g = (0, 2) := fun ⟨i', j'⟩ => by
    fin_cases i' <;> fin_cases j' <;> decide
  have hother : ∀ x : Z2Z4, x ≠ (0, 0) → x ≠ (0, 2) → (toAlg a * toAlg a).coeff x = 0 := by
    intro x hx0 hx2
    rw [hcoeff]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hne : x ≠ (2 : ℕ) • g := by
      rcases h2range g with h | h <;> rw [h]
      · exact hx0
      · exact hx2
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  have hsum1 : a (0, 0) + a (0, 2) + a (1, 0) + a (1, 2) = 1 := by
    rcases f2_cases' (a (0, 0) + a (0, 2) + a (1, 0) + a (1, 2)) with h0 | h1
    · exfalso; apply ha2; ext x
      by_cases hx0 : x = (0, 0)
      · subst hx0; rw [h00_val, h0]; rfl
      · by_cases hx2 : x = (0, 2)
        · subst hx2; rw [h02_val, ← hev_eq, h0]; rfl
        · rw [hother x hx0 hx2]; rfl
    · exact h1
  have h0eq : (0 : Z2Z4) = (0, 0) := rfl
  ext x
  by_cases hx0 : x = (0, 0)
  · subst hx0
    rw [h00_val, hsum1, oneAdd]
    change (1 : F2) = (1 : AddMonoidAlgebra F2 Z2Z4).coeff (0, 0) +
      (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2)).coeff (0, 0)
    rw [AddMonoidAlgebra.one_def, h0eq, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show ((0, 0) : Z2Z4) ≠ (0, 2) by decide)]
    decide
  · by_cases hx2 : x = (0, 2)
    · subst hx2
      rw [h02_val, ← hev_eq, hsum1, oneAdd]
      change (1 : F2) = (1 : AddMonoidAlgebra F2 Z2Z4).coeff (0, 2) +
        (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2)).coeff (0, 2)
      rw [AddMonoidAlgebra.one_def, h0eq, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (show ((0, 2) : Z2Z4) ≠ (0, 0) by decide),
        Finsupp.single_eq_same]
      decide
    · rw [hother x hx0 hx2, oneAdd]
      change (0 : F2) = (1 : AddMonoidAlgebra F2 Z2Z4).coeff x +
        (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2)).coeff x
      rw [AddMonoidAlgebra.one_def, h0eq, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hx2,
        add_zero]

/-- On `ℤ₂ × ℤ₄`, any even-weight `a` with `a² ≠ 0` has `hammingNorm (a³) = 4`. -/
theorem hammingNorm_cube_z2z4 (a : Z2Z4 → F2) (haug : augAlg (toAlg a) = 0)
    (ha2 : toAlg a * toAlg a ≠ 0) :
    hammingNorm (toAlg.symm (toAlg a * toAlg a * toAlg a)) = 4 := by
  have hsq := z2z4_sq_eq a haug ha2
  have hcoeff_shift : ∀ g : Z2Z4,
      (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2) * toAlg a).coeff g = a (g - (0, 2)) :=
    fun g => by
      have hmul := toAlg_circMatrix_mulVec
        (toAlg.symm (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2))) a
      rw [LinearEquiv.apply_symm_apply] at hmul
      have hx := congrArg (fun t : AddMonoidAlgebra F2 Z2Z4 => t.coeff g) hmul.symm
      rw [coeff_toAlg] at hx
      rw [hx]
      change ∑ y : Z2Z4, (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2)).coeff (g - y) * a y =
        a (g - (0, 2))
      rw [Finset.sum_eq_single (g - (0, 2))]
      · rw [sub_sub_cancel, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul]
      · intro y _ hy
        have hne : g - y ≠ (0, 2) := fun h => hy (by rw [← h, sub_sub_cancel])
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, zero_mul]
      · simp
  have hcube_coeff : ∀ g : Z2Z4,
      (toAlg.symm (toAlg a * toAlg a * toAlg a)) g = a g + a (g - (0, 2)) := fun g => by
    change (toAlg a * toAlg a * toAlg a).coeff g = a g + a (g - (0, 2))
    rw [hsq, oneAdd, add_mul, one_mul]
    change (toAlg a).coeff g + (AddMonoidAlgebra.single ((0, 2) : Z2Z4) (1 : F2) * toAlg a).coeff g
      = a g + a (g - (0, 2))
    rw [hcoeff_shift, coeff_toAlg]
  have hsum8 : ∀ f : Z2Z4 → F2, (∑ g : Z2Z4, f g) =
      f (0, 0) + f (0, 1) + f (0, 2) + f (0, 3) +
      f (1, 0) + f (1, 1) + f (1, 2) + f (1, 3) := fun f => by
    rw [Fintype.sum_prod_type, sum_zmod2]
    simp_rw [sum_zmod4]
    ring
  have hproj_sq : projZ4 (toAlg a) * projZ4 (toAlg a) =
      1 + AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2) := by
    rw [← map_mul, hsq, oneAdd, map_add, map_one]
    simp [projZ4, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  have h00_1 : (a (0, 0) + a (0, 2)) + (a (1, 0) + a (1, 2)) = 1 := by
    have hc := congrArg (fun u : AddMonoidAlgebra F2 (ZMod 4) => u.coeff 0) hproj_sq
    have hlhs : (projZ4 (toAlg a) * projZ4 (toAlg a)).coeff 0 =
        (a (0, 0) + a (0, 2)) + (a (1, 0) + a (1, 2)) := by
      have hmul := toAlg_circMatrix_mulVec (toAlg.symm (projZ4 (toAlg a)))
        (toAlg.symm (projZ4 (toAlg a)))
      rw [LinearEquiv.apply_symm_apply] at hmul
      have hx := congrArg (fun t : AddMonoidAlgebra F2 (ZMod 4) => t.coeff 0) hmul.symm
      rw [coeff_toAlg] at hx
      rw [hx]
      change ∑ y : ZMod 4, (projZ4 (toAlg a)).coeff (0 - y) * (projZ4 (toAlg a)).coeff y = _
      rw [sum_zmod4]
      simp only [zero_sub, coeff_projZ4, coeff_toAlg]
      have hneg1 : -(1 : ZMod 4) = 3 := by decide
      have hneg2 : -(2 : ZMod 4) = 2 := by decide
      have hneg3 : -(3 : ZMod 4) = 1 := by decide
      rw [neg_zero, hneg1, hneg2, hneg3]
      have hf2_sq : ∀ x : F2, x * x = x := by decide
      have hf2_dbl : ∀ x y : F2, x * y + y * x = 0 := by decide
      set p0 := a (0, 0) + a (1, 0)
      set p1 := a (0, 1) + a (1, 1)
      set p2 := a (0, 2) + a (1, 2)
      set p3 := a (0, 3) + a (1, 3)
      calc
        p0 * p0 + p3 * p1 + p2 * p2 + p1 * p3
            = p0 * p0 + p2 * p2 + (p3 * p1 + p1 * p3) := by ring
        _ = p0 + p2 + 0 := by rw [hf2_sq, hf2_sq, hf2_dbl]
        _ = (a (0, 0) + a (0, 2)) + (a (1, 0) + a (1, 2)) := by simp only [p0, p2]; ring
    have hrhs : ((1 : AddMonoidAlgebra F2 (ZMod 4)) +
        AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2)).coeff 0 = 1 := by
      change (1 : AddMonoidAlgebra F2 (ZMod 4)).coeff 0 +
        (AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2)).coeff 0 = 1
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : ZMod 4) ≠ 2 by decide)]
      decide
    rw [hlhs, hrhs] at hc
    exact hc
  have h01_1 : (a (0, 1) + a (0, 3)) + (a (1, 1) + a (1, 3)) = 1 := by
    have h0 := haug
    dsimp only [augAlg] at h0
    simp_rw [coeff_toAlg] at h0
    rw [hsum8] at h0
    have hpair : ((a (0, 0) + a (0, 2)) + (a (1, 0) + a (1, 2))) +
        ((a (0, 1) + a (0, 3)) + (a (1, 1) + a (1, 3))) = 0 := by
      calc
        _ = a (0, 0) + a (0, 1) + a (0, 2) + a (0, 3) +
            a (1, 0) + a (1, 1) + a (1, 2) + a (1, 3) := by ring
        _ = 0 := h0
    rw [h00_1] at hpair
    rcases f2_cases' ((a (0, 1) + a (0, 3)) + (a (1, 1) + a (1, 3))) with h | h
    · rw [h, add_zero] at hpair; exact absurd hpair one_ne_zero
    · exact h
  have hnorm_sum : ∀ v : Z2Z4 → F2, hammingNorm v =
      ∑ g : Z2Z4, if v g = 0 then 0 else 1 := fun v => by
    dsimp only [hammingNorm]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ => by split_ifs <;> simp_all
  rw [hnorm_sum]
  simp_rw [hcube_coeff]
  rw [Fintype.sum_prod_type, sum_zmod2]
  simp_rw [sum_zmod4]
  have s00 : ((0 : ZMod 2), (0 : ZMod 4)) - (0, 2) = (0, 2) := by decide
  have s01 : ((0 : ZMod 2), (1 : ZMod 4)) - (0, 2) = (0, 3) := by decide
  have s02 : ((0 : ZMod 2), (2 : ZMod 4)) - (0, 2) = (0, 0) := by decide
  have s03 : ((0 : ZMod 2), (3 : ZMod 4)) - (0, 2) = (0, 1) := by decide
  have s10 : ((1 : ZMod 2), (0 : ZMod 4)) - (0, 2) = (1, 2) := by decide
  have s11 : ((1 : ZMod 2), (1 : ZMod 4)) - (0, 2) = (1, 3) := by decide
  have s12 : ((1 : ZMod 2), (2 : ZMod 4)) - (0, 2) = (1, 0) := by decide
  have s13 : ((1 : ZMod 2), (3 : ZMod 4)) - (0, 2) = (1, 1) := by decide
  rw [s00, s01, s02, s03, s10, s11, s12, s13]
  have hcomm1 : a (0, 2) + a (0, 0) = a (0, 0) + a (0, 2) := add_comm _ _
  have hcomm2 : a (0, 3) + a (0, 1) = a (0, 1) + a (0, 3) := add_comm _ _
  have hcomm3 : a (1, 2) + a (1, 0) = a (1, 0) + a (1, 2) := add_comm _ _
  have hcomm4 : a (1, 3) + a (1, 1) = a (1, 1) + a (1, 3) := add_comm _ _
  rw [hcomm1, hcomm2, hcomm3, hcomm4]
  generalize a (0, 0) + a (0, 2) = p0 at h00_1 ⊢
  generalize a (1, 0) + a (1, 2) = p1 at h00_1 ⊢
  generalize a (0, 1) + a (0, 3) = q0 at h01_1 ⊢
  generalize a (1, 1) + a (1, 3) = q1 at h01_1 ⊢
  rcases f2_cases' p0 with rfl | rfl <;> rcases f2_cases' p1 with rfl | rfl <;>
    rcases f2_cases' q0 with rfl | rfl <;> rcases f2_cases' q1 with rfl | rfl <;>
    simp_all

/-- **Chain-ring quotient obstruction on `ℤ₂ × ℤ₄`**: for any even-weight triple `(a, b, c)` over
`𝔽₂[ℤ₂ × ℤ₄]` with `a² ≠ 0`, `(rev(a³), 0, 0)` is never in `im H_Zᵀ` (and therefore is a
weight-`4` `Z`-logical). -/
theorem not_mem_im_hZTranspose_cube_z2z4 {a b c : Z2Z4 → F2}
    (ha : augAlg (toAlg a) = 0) (hb : augAlg (toAlg b) = 0) (hc : augAlg (toAlg c) = 0)
    (ha2 : toAlg a * toAlg a ≠ 0) :
    ofBlks (rev (toAlg.symm (toAlg a * toAlg a * toAlg a))) 0 0 ∉ (groupCode a b c).C_Z := by
  intro hmem
  rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem
  obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
  have ha0 : toAlg a * toAlg a * toAlg a =
      toAlg c * toAlg (rev u) + toAlg b * toAlg (rev w) := by
    have := congrArg (fun t => toAlg (rev t)) h0
    simpa [blk_ofBlks_zero, rev_rev, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec] using this
  have ha1 : (0 : AddMonoidAlgebra F2 Z2Z4) =
      toAlg c * toAlg (rev v) + toAlg a * toAlg (rev w) := by
    have := congrArg (fun t => toAlg (rev t)) h1
    simpa [blk_ofBlks_one, rev_zero, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec] using this
  have ha2' : (0 : AddMonoidAlgebra F2 Z2Z4) =
      toAlg a * toAlg (rev u) + toAlg b * toAlg (rev v) := by
    have := congrArg (fun t => toAlg (rev t)) h2
    simpa [blk_ofBlks_two, rev_zero, rev_add, rev_circMatrix_transpose_mulVec,
      toAlg_circMatrix_mulVec] using this
  have hpa_sq : projZ4 (toAlg a) * projZ4 (toAlg a) ≠ 0 := by
    rw [← map_mul, z2z4_sq_eq a ha ha2, oneAdd, map_add, map_one]
    intro hzero
    have hc0 := congrArg (fun t : AddMonoidAlgebra F2 (ZMod 4) => t.coeff 0) hzero
    simp only [projZ4, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single] at hc0
    change ((1 : AddMonoidAlgebra F2 (ZMod 4)) +
      AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2)).coeff 0 = 0 at hc0
    have hval : ((1 : AddMonoidAlgebra F2 (ZMod 4)) +
        AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2)).coeff 0 = 1 := by
      change (1 : AddMonoidAlgebra F2 (ZMod 4)).coeff 0 +
        (AddMonoidAlgebra.single (2 : ZMod 4) (1 : F2)).coeff 0 = 1
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : ZMod 4) ≠ 2 by decide)]
      decide
    rw [hval] at hc0
    exact one_ne_zero hc0
  have hpa_aug : augAlg (projZ4 (toAlg a)) = 0 := by rw [augAlg_projZ4, ha]
  have hpb_aug : augAlg (projZ4 (toAlg b)) = 0 := by rw [augAlg_projZ4, hb]
  have hpc_aug : augAlg (projZ4 (toAlg c)) = 0 := by rw [augAlg_projZ4, hc]
  obtain ⟨hcube_ne, hdvd⟩ := zmod4_ideal_and_cube hpa_aug hpa_sq
  obtain ⟨b₁, hb₁⟩ := hdvd (projZ4 (toAlg b)) hpb_aug
  obtain ⟨c₁, hc₁⟩ := hdvd (projZ4 (toAlg c)) hpc_aug
  have hp0 := congrArg projZ4 ha0
  have hp1 := congrArg projZ4 ha1
  have hp2 := congrArg projZ4 ha2'
  simp only [map_mul, map_add, map_zero] at hp0 hp1 hp2
  have hpw : projZ4 (toAlg a) * projZ4 (toAlg (rev w)) =
      projZ4 (toAlg c) * projZ4 (toAlg (rev v)) := (eq_of_add_eq_zero_alg hp1.symm).symm
  have hpu : projZ4 (toAlg a) * projZ4 (toAlg (rev u)) =
      projZ4 (toAlg b) * projZ4 (toAlg (rev v)) := eq_of_add_eq_zero_alg hp2.symm
  apply hcube_ne
  calc
    projZ4 (toAlg a) * projZ4 (toAlg a) * projZ4 (toAlg a)
        = projZ4 (toAlg c) * projZ4 (toAlg (rev u)) +
            projZ4 (toAlg b) * projZ4 (toAlg (rev w)) := hp0
    _ = c₁ * (projZ4 (toAlg a) * projZ4 (toAlg (rev u))) +
          b₁ * (projZ4 (toAlg a) * projZ4 (toAlg (rev w))) := by rw [hc₁, hb₁]; ring
    _ = c₁ * (projZ4 (toAlg b) * projZ4 (toAlg (rev v))) +
          b₁ * (projZ4 (toAlg c) * projZ4 (toAlg (rev v))) := by rw [hpu, hpw]
    _ = (projZ4 (toAlg a) * b₁ * c₁ * projZ4 (toAlg (rev v))) +
          (projZ4 (toAlg a) * b₁ * c₁ * projZ4 (toAlg (rev v))) := by rw [hb₁, hc₁]; ring
    _ = 0 := add_self_alg _

/-- Every non-principal tricycle code on `ℤ₂ × ℤ₄` satisfies `d_Z ≤ 4`. -/
theorem zDistance_le_four_of_not_isPrincipalTriple_z2z4 {a b c : Z2Z4 → F2}
    (hnotP : ¬ IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)) :
    (groupCode a b c).zDistance ≤ 4 := by
  have haugA : augAlg (toAlg a) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup z2z4_exp fun hu => by
      obtain ⟨ai, hai⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg a, 1, toAlg b * ai, toAlg c * ai, 1, 0, 0, by ring,
        by calc toAlg b = toAlg b * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg b * ai) := by ring,
        by calc toAlg c = toAlg c * (toAlg a * ai) := by rw [hai, mul_one]
                _ = toAlg a * (toAlg c * ai) := by ring, by ring⟩
  have haugB : augAlg (toAlg b) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup z2z4_exp fun hu => by
      obtain ⟨bi, hbi⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg b, toAlg a * bi, 1, toAlg c * bi, 0, 1, 0,
        by calc toAlg a = toAlg a * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg a * bi) := by ring, by ring,
        by calc toAlg c = toAlg c * (toAlg b * bi) := by rw [hbi, mul_one]
                _ = toAlg b * (toAlg c * bi) := by ring, by ring⟩
  have haugC : augAlg (toAlg c) = 0 :=
    augAlg_eq_zero_of_not_isUnit_twoGroup z2z4_exp fun hu => by
      obtain ⟨ci, hci⟩ := isUnit_iff_exists_inv.1 hu
      exact hnotP ⟨toAlg c, toAlg a * ci, toAlg b * ci, 1, 0, 0, 1,
        by calc toAlg a = toAlg a * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg a * ci) := by ring,
        by calc toAlg b = toAlg b * (toAlg c * ci) := by rw [hci, mul_one]
                _ = toAlg c * (toAlg b * ci) := by ring, by ring, by ring⟩
  have hker_cube : ∀ f : Z2Z4 → F2, augAlg (toAlg f) = 0 →
      (circMatrix f)ᵀ *ᵥ rev (toAlg.symm (toAlg f * toAlg f * toAlg f)) = 0 := fun f haugf => by
    have hrev : rev ((circMatrix f)ᵀ *ᵥ rev (toAlg.symm (toAlg f * toAlg f * toAlg f))) =
        rev 0 := by
      apply toAlg.injective
      rw [rev_zero, map_zero, rev_circMatrix_transpose_mulVec, rev_rev, toAlg_circMatrix_mulVec,
        LinearEquiv.apply_symm_apply]
      have h4 : toAlg f * (toAlg f * toAlg f * toAlg f) = (toAlg f) ^ (2 ^ 2) := by ring
      rw [h4]
      exact pow_two_pow_eq_zero_of_augAlg_eq_zero z2z4_exp haugf
    rw [← rev_rev ((circMatrix f)ᵀ *ᵥ rev (toAlg.symm (toAlg f * toAlg f * toAlg f))), hrev,
      rev_rev]
  by_cases ha2 : toAlg a * toAlg a ≠ 0
  · let z := ofBlks (rev (toAlg.symm (toAlg a * toAlg a * toAlg a))) 0 0
    have hzX : z ∈ (groupCode a b c).C_X.dual := by
      rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
        hX_mulVec_eq_zero_iff]
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero, add_zero,
        hker_cube a haugA]
    have hznot : z ∉ (groupCode a b c).C_Z :=
      not_mem_im_hZTranspose_cube_z2z4 haugA haugB haugC ha2
    refine (CSSCode.zDistance_le hzX hznot).trans ?_
    rw [hammingNorm_eq_sum_blk]
    simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_rev,
      hammingNorm_zero, add_zero, hammingNorm_cube_z2z4 a haugA ha2]
    rfl
  · by_cases hb2 : toAlg b * toAlg b ≠ 0
    · let z := ofBlks 0 (rev (toAlg.symm (toAlg b * toAlg b * toAlg b))) 0
      have hzX : z ∈ (groupCode a b c).C_X.dual := by
        rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
          LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff]
        simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero,
          add_zero, hker_cube b haugB]
      have hznot : z ∉ (groupCode a b c).C_Z := fun hmem => by
        apply not_mem_im_hZTranspose_cube_z2z4 (a := b) (b := a) (c := c) haugB haugA haugC hb2
        rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem ⊢
        obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
        exact ⟨v, u, w, by simpa [z, blk_ofBlks_one] using h1,
          by simpa [z, blk_ofBlks_zero] using h0,
          by rw [add_comm]; simpa [z, blk_ofBlks_two] using h2⟩
      refine (CSSCode.zDistance_le hzX hznot).trans ?_
      rw [hammingNorm_eq_sum_blk]
      simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_rev,
        hammingNorm_zero, zero_add, add_zero, hammingNorm_cube_z2z4 b haugB hb2]
      rfl
    · by_cases hc2 : toAlg c * toAlg c ≠ 0
      · let z := ofBlks 0 0 (rev (toAlg.symm (toAlg c * toAlg c * toAlg c)))
        have hzX : z ∈ (groupCode a b c).C_X.dual := by
          rw [groupCode, code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
            LinearCode.mem_ofCheck, hX_mulVec_eq_zero_iff]
          simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, Matrix.mulVec_zero,
            zero_add, hker_cube c haugC]
        have hznot : z ∉ (groupCode a b c).C_Z := fun hmem => by
          apply not_mem_im_hZTranspose_cube_z2z4 (a := c) (b := b) (c := a) haugC haugB haugA hc2
          rw [groupCode, code, CSSCode.ofCheck_C_Z, mem_ofGenerator_hZ_iff] at hmem ⊢
          obtain ⟨u, v, w, h0, h1, h2⟩ := hmem
          exact ⟨u, w, v, by simpa [z, blk_ofBlks_two] using h2,
            by rw [add_comm]; simpa [z, blk_ofBlks_one] using h1,
            by simpa [z, blk_ofBlks_zero] using h0⟩
        refine (CSSCode.zDistance_le hzX hznot).trans ?_
        rw [hammingNorm_eq_sum_blk]
        simp only [z, blk_ofBlks_zero, blk_ofBlks_one, blk_ofBlks_two, hammingNorm_rev,
          hammingNorm_zero, zero_add, hammingNorm_cube_z2z4 c haugC hc2]
        rfl
      · push Not at ha2 hb2 hc2
        have hle := single_block_zLogical_of_sq_zero_twoGroup z2z4_exp hnotP ha2 hb2 hc2
        have hcard : Fintype.card Z2Z4 / 2 = 4 := by decide
        simpa [hcard] using hle

/-- **Unconditional Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) on `G = ℤ₂ × ℤ₄` (`24` qubits)**.
-/
theorem zDistance_le_xDistance_z2z4 (a b c : ZMod 2 × ZMod 4 → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases hP : IsPrincipalTriple (toAlg a) (toAlg b) (toAlg c)
  · exact zDistance_le_xDistance_of_isPrincipalTriple hP
  · by_cases h3 : (groupCode a b c).xDistance ≤ 3
    · exact zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three z2z4_exp h3
    · have h4le : (4 : ℕ∞) ≤ (groupCode a b c).xDistance := by
        cases hd : (groupCode a b c).xDistance with
        | top => exact le_top
        | coe d =>
          rw [hd] at h3
          have : ¬ d ≤ 3 := fun h => h3 (by exact_mod_cast h)
          exact_mod_cast (by omega : 4 ≤ d)
      exact (zDistance_le_four_of_not_isPrincipalTriple_z2z4 hP).trans h4le

/-- On `G = ℤ₂ × ℤ₄`, the overall code distance of every tricycle code equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_z2z4 (a b c : ZMod 2 × ZMod 4 → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode, min_eq_right (zDistance_le_xDistance_z2z4 a b c)]

end Z2Z4Code

/-! ### Part 4: Unconditional `d_Z ≤ d_X` for every finite abelian group of order `≤ 11` -/

section SmallOrderEleven

private noncomputable def addEquivZ2Z4OfOrderFour {G : Type*} [AddCommGroup G] [Fintype G]
    (hcardG8 : Fintype.card G = 8) {s y : G}
    (hs2 : s + s = 0) (hs0 : s ≠ 0) (hsy : s ≠ y + y) (hy2 : y + y ≠ 0) (h4y : (4 : ℕ) • y = 0) :
    ZMod 2 × ZMod 4 ≃+ G := by
  have h2s : (2 : ℕ) • s = 0 := by rw [two_nsmul]; exact hs2
  have hmod_s : ∀ n : ℕ, (n % 2) • s = n • s := fun n => by
    have hdiv := Nat.div_add_mod n 2
    calc
      (n % 2) • s = (n / 2) • ((2 : ℕ) • s) + (n % 2) • s := by rw [h2s, smul_zero, zero_add]
      _ = (2 * (n / 2) + n % 2) • s := by rw [← mul_nsmul, add_nsmul]
      _ = n • s := by rw [hdiv]
  have hmod_y : ∀ n : ℕ, (n % 4) • y = n • y := fun n => by
    have hdiv := Nat.div_add_mod n 4
    calc
      (n % 4) • y = (n / 4) • ((4 : ℕ) • y) + (n % 4) • y := by rw [h4y, smul_zero, zero_add]
      _ = (4 * (n / 4) + n % 4) • y := by rw [← mul_nsmul, add_nsmul]
      _ = n • y := by rw [hdiv]
  let φ : ZMod 2 × ZMod 4 →+ G :=
    { toFun := fun p => p.1.val • s + p.2.val • y
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.1 + q.1).val • s + (p.2 + q.2).val • y =
          (p.1.val • s + p.2.val • y) + (q.1.val • s + q.2.val • y)
        rw [ZMod.val_add, ZMod.val_add, hmod_s, hmod_y, add_nsmul, add_nsmul]
        abel }
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hdiff : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    suffices hpq0 : p - q = 0 from sub_eq_zero.1 hpq0
    rcases h : p - q with ⟨i, j⟩
    rw [h] at hdiff
    change i.val • s + j.val • y = 0 at hdiff
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h1 : (0 : ℕ) • s + (1 : ℕ) • y = 0 := hdiff
      simp only [zero_nsmul, one_nsmul, zero_add] at h1
      exact hy2 (by rw [h1, add_zero])
    · exfalso
      have h1 : (0 : ℕ) • s + (2 : ℕ) • y = 0 := hdiff
      simp only [zero_nsmul, zero_add, two_nsmul] at h1
      exact hy2 h1
    · exfalso
      have h1 : (0 : ℕ) • s + (3 : ℕ) • y = 0 := hdiff
      simp only [zero_nsmul, zero_add] at h1
      have hy0 : y = 0 := by
        calc
          y = (3 : ℕ) • y + y := by rw [h1, zero_add]
          _ = (4 : ℕ) • y := by rw [← succ_nsmul]
          _ = 0 := h4y
      exact hy2 (by rw [hy0, add_zero])
    · exfalso
      have h1 : (1 : ℕ) • s + (0 : ℕ) • y = 0 := hdiff
      simp only [one_nsmul, zero_nsmul, add_zero] at h1
      exact hs0 h1
    · exfalso
      have h1 : (1 : ℕ) • s + (1 : ℕ) • y = 0 := hdiff
      simp only [one_nsmul] at h1
      have h2h : (s + y) + (s + y) = 0 := by rw [h1, add_zero]
      have hyy : y + y = 0 := by
        calc
          y + y = (s + s) + (y + y) := by rw [hs2, zero_add]
          _ = (s + y) + (s + y) := by abel
          _ = 0 := h2h
      exact hy2 hyy
    · exfalso
      have h1 : (1 : ℕ) • s + (2 : ℕ) • y = 0 := hdiff
      simp only [one_nsmul, two_nsmul] at h1
      have hseq : s = y + y := by
        calc
          s = s + ((y + y) + (y + y)) := by
            have : (y + y) + (y + y) = (4 : ℕ) • y := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul]
            rw [this, h4y, add_zero]
          _ = (s + (y + y)) + (y + y) := by abel
          _ = y + y := by rw [h1, zero_add]
      exact hsy hseq
    · exfalso
      have h1 : (1 : ℕ) • s + (3 : ℕ) • y = 0 := hdiff
      simp only [one_nsmul] at h1
      have h2h : (s + (3 : ℕ) • y) + (s + (3 : ℕ) • y) = 0 := by rw [h1, add_zero]
      have hyy : y + y = 0 := by
        have h6 : (3 : ℕ) • y + (3 : ℕ) • y = (4 : ℕ) • y + (y + y) := by
          rw [← add_nsmul, show 3 + 3 = 4 + 2 by rfl, add_nsmul, two_nsmul]
        calc
          y + y = (s + s) + ((4 : ℕ) • y + (y + y)) := by rw [hs2, h4y, zero_add, zero_add]
          _ = (s + (3 : ℕ) • y) + (s + (3 : ℕ) • y) := by rw [← h6]; abel
          _ = 0 := h2h
      exact hy2 hyy
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, by rw [hcardG8]; decide⟩
  exact AddEquiv.ofBijective φ hbij

/-- **Unconditional Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for EVERY finite abelian group
`G` of order `≤ 11`**: every such group either has `|G[2]| ≤ 2`, has order `≤ 7` (`ℤ₂ × ℤ₂`), is
elementary abelian of order `8` (`ℤ₂³`), or is isomorphic to `ℤ₂ × ℤ₄`. -/
theorem zDistance_le_xDistance_of_card_le_eleven {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G ≤ 11) (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  by_cases h2 : Fintype.card {g : G // g + g = 0} ≤ 2
  · exact zDistance_le_xDistance_of_twoTorsion_le_two h2 a b c
  · by_cases h7 : Fintype.card G ≤ 7
    · exact zDistance_le_xDistance_of_card_le_seven h7 a b c
    · let T : AddSubgroup G :=
        { carrier := {g : G | g + g = 0}
          zero_mem' := add_zero 0
          add_mem' := fun {x y} hx hy => by
            change (x + y) + (x + y) = 0
            calc
              (x + y) + (x + y) = (x + x) + (y + y) := by abel
              _ = 0 := by rw [hx, hy, add_zero]
          neg_mem' := fun {x} hx => by
            change (-x) + (-x) = 0
            calc
              (-x) + (-x) = -(x + x) := by abel
              _ = 0 := by rw [hx, neg_zero] }
      let sm : F2 → T → T := fun k x => if k = 0 then 0 else x
      let : Module F2 T :=
        { smul := sm
          one_smul := fun x => by change sm 1 x = x; simp [sm]
          mul_smul := fun r s x => by
            change sm (r * s) x = sm r (sm s x)
            rcases f2_cases' r with rfl | rfl <;> rcases f2_cases' s with rfl | rfl <;> simp [sm]
          smul_zero := fun r => by
            change sm r 0 = 0
            rcases f2_cases' r with rfl | rfl <;> simp [sm]
          smul_add := fun r x y => by
            change sm r (x + y) = sm r x + sm r y
            rcases f2_cases' r with rfl | rfl <;> simp [sm]
          add_smul := fun r s x => by
            change sm (r + s) x = sm r x + sm s x
            rcases f2_cases' r with rfl | rfl <;> rcases f2_cases' s with rfl | rfl
            · simp [sm]
            · simp [sm]
            · simp [sm]
            · simp only [F2.add_self, sm, ↓reduceIte, one_ne_zero]
              exact Subtype.ext x.property.symm
          zero_smul := fun x => by change sm 0 x = 0; simp [sm] }
      have hcardT_pow : Fintype.card T = 2 ^ Module.finrank F2 T := by
        have eB := (Module.finBasis F2 T).equivFun
        rw [Fintype.card_congr eB.toEquiv, Fintype.card_fun, Fintype.card_fin,
          show Fintype.card F2 = 2 by decide]
      have hdvd : Fintype.card T ∣ Fintype.card G :=
        ⟨T.index, by
          rw [mul_comm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          exact T.index_mul_card.symm⟩
      have hcardT_le : Fintype.card T ≤ 11 :=
        (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
      have hcardT_eq : Fintype.card T = Fintype.card {g : G // g + g = 0} := rfl
      have hdim_cases : Module.finrank F2 T = 2 ∨ Module.finrank F2 T = 3 := by
        have hgt1 : 1 < Module.finrank F2 T := by
          by_contra hle1
          have : 2 ^ Module.finrank F2 T ≤ 2 := by
            calc
              2 ^ Module.finrank F2 T ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 2 := by norm_num
          omega
        have hlt4 : Module.finrank F2 T < 4 := by
          by_contra hge4
          have : 16 ≤ 2 ^ Module.finrank F2 T := by
            calc
              16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ Module.finrank F2 T := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        omega
      rcases hdim_cases with hdim2 | hdim3
      · have hcardT4 : Fintype.card T = 4 := by rw [hcardT_pow, hdim2]; norm_num
        have hcardG8 : Fintype.card G = 8 := by
          obtain ⟨k, hk⟩ := hdvd
          rw [hcardT4] at hk
          omega
        have hex_y : ∃ y : G, y + y ≠ 0 := by
          by_contra hall
          push Not at hall
          have him : (Finset.univ.image (Subtype.val : T → G)) = Finset.univ := by
            ext g
            simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
            exact ⟨⟨g, hall g⟩, rfl⟩
          have hc := congrArg Finset.card him
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
            Finset.card_univ, hcardT4, hcardG8] at hc
          omega
        obtain ⟨y, hy2⟩ := hex_y
        have hord_dvd : addOrderOf y ∣ 8 := by
          rw [← hcardG8]; exact addOrderOf_dvd_card
        have hord_ne1 : addOrderOf y ≠ 1 := fun h => hy2 (by
          have hy0 : y = 0 := by simpa [h] using addOrderOf_nsmul_eq_zero y
          rw [hy0, add_zero])
        have hord_ne2 : addOrderOf y ≠ 2 := fun h => hy2 (by
          have := addOrderOf_nsmul_eq_zero y
          rw [h, two_nsmul] at this
          exact this)
        have hord_ne8 : addOrderOf y ≠ 8 := fun h => h2 (by
          have hcyc : IsAddCyclic G := ⟨⟨y, fun g => by
            let H := AddSubgroup.zmultiples y
            have hHcard : Fintype.card H = 8 := by
              rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples, h]
            have him : (Finset.univ.image (Subtype.val : H → G)) = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
                hHcard, hcardG8]
            have hmem : g ∈ Finset.univ.image (Subtype.val : H → G) := by rw [him]; simp
            obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 hmem
            exact AddSubgroup.mem_zmultiples_iff.1 hx⟩⟩
          exact twoTorsion_le_two_of_isAddCyclic)
        have hord4 : addOrderOf y = 4 := by
          have hle8 : addOrderOf y ≤ 8 := Nat.le_of_dvd (by omega) hord_dvd
          have hpos : 0 < addOrderOf y := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite y)
          interval_cases h : addOrderOf y <;> simp_all
        have h4y : (4 : ℕ) • y = 0 := by rw [← hord4]; exact addOrderOf_nsmul_eq_zero y
        have h2y_mem : y + y ∈ T := by
          change (y + y) + (y + y) = 0
          have : (y + y) + (y + y) = (4 : ℕ) • y := by rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul,
            two_nsmul]
          rw [this, h4y]
        have hex_s : ∃ s : G, s + s = 0 ∧ s ≠ 0 ∧ s ≠ y + y := by
          let S2 : Finset T := {0, ⟨y + y, h2y_mem⟩}
          have hcardS2 : S2.card ≤ 2 := Finset.card_le_two
          have hne : (Finset.univ \ S2).Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty]
            intro hemp
            have hsub : (Finset.univ : Finset T) ⊆ S2 := Finset.sdiff_eq_empty_iff_subset.1 hemp
            have := Finset.card_le_card hsub
            rw [Finset.card_univ, hcardT4] at this
            omega
          obtain ⟨s, hs⟩ := hne
          have hs' := (Finset.mem_sdiff.1 hs).2
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hs'
          exact ⟨s.val, s.property, fun h => hs'.1 (Subtype.ext h), fun h => hs'.2 (Subtype.ext h)⟩
        obtain ⟨s, hs2, hs0, hsy⟩ := hex_s
        let e : ZMod 2 × ZMod 4 ≃+ G :=
          addEquivZ2Z4OfOrderFour hcardG8 hs2 hs0 hsy hy2 h4y
        exact zDistance_le_xDistance_of_addEquiv e a b c
          (zDistance_le_xDistance_z2z4 (a ∘ e) (b ∘ e) (c ∘ e))
      · have hcardT8 : Fintype.card T = 8 := by rw [hcardT_pow, hdim3]; norm_num
        have hcardG8 : Fintype.card G = 8 := by
          obtain ⟨k, hk⟩ := hdvd
          rw [hcardT8] at hk
          have hkpos : 0 < k := by
            have := Fintype.card_pos (α := G)
            omega
          omega
        have hallT : ∀ g : G, g + g = 0 := fun g => by
          have him : (Finset.univ.image (Subtype.val : T → G)) = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
              hcardT8, hcardG8]
          have hmem : g ∈ Finset.univ.image (Subtype.val : T → G) := by rw [him]; simp
          obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.1 hmem
          exact hx
        exact zDistance_le_xDistance_of_elemTwoGroup_of_card_le_eight hallT (by omega) a b c

/-- For every finite abelian group `G` of order at most `11`, the overall code distance of every
tricycle code on `G` equals `d_Z`. -/
theorem distance_toStabCode_eq_zDistance_of_card_le_eleven {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G ≤ 11) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  rw [CSSCode.distance_toStabCode,
    min_eq_right (zDistance_le_xDistance_of_card_le_eleven hcard a b c)]

end SmallOrderEleven

end Tricycle
