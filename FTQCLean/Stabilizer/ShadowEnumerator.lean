/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.MacWilliams

/-!
# The Rains shadow enumerator and linear programming bounds for stabilizer codes

For a stabilizer `S` on `n` qubits with `r` independent generators and `k = n - r` encoded qubits,
the symplectic weight modulo `2`, `Symp.weightMod2 v = ∑ i, (x_i + z_i + x_i z_i)`, satisfies the
polarization identity `weightMod2 (v + w) = weightMod2 v + weightMod2 w + form v w`. On the
isotropic subspace `S.hat` it is therefore an `F2`-linear functional. By nondegeneracy of the
symplectic form, the *shadow*

`S.shadow = {v : Symp ι F2 | ∀ w ∈ S.hat, Symp.form v w = (Symp.weight w : F2)}`

is a nonempty coset of the dual space `Symp.dual S.hat`. When every element of `S` has even weight
(Type II), `S.shadow = Symp.dual S.hat`; when `S` contains an odd-weight element (Type I),
`S.shadow` is disjoint from `Symp.dual S.hat`.

The shadow weight enumerator coefficients `S_j = |{v ∈ S.shadow | weight v = j}|` are manifestly
nonnegative integers summing to `2 ^ (n + k)` and satisfy the Rains shadow MacWilliams identity:

* Krawtchouk form: `2 ^ r * S_j = ∑ i ≤ n, (-1) ^ i * A_i * K_j(i)`,
* Bivariate form: `2 ^ r * S(x, y) = A(x + 3 y, y - x)`,
* Dual bivariate form: `2 ^ n * S(x, y) = B(3 y - x, x + y)`.

For a stabilizer state (`k = 0`), `S(-x, y) = S(x, y)`, which forces `S_j = 0` whenever
`j % 2 ≠ n % 2` (Rains parity theorem).

Combining `A_j ≤ B_j`, `B_j = A_j` for `0 < j < d`, the quantum MacWilliams identity, and shadow
nonnegativity `0 ≤ S_j` yields the Rains shadow linear programming bound
(`StabCode.not_distGE_of_shadowLP`). Applying this bound with explicit dual certificates rules out
quantum stabilizer codes (even degenerate ones) with parameters `[[3, ≥1, 3]]`, `[[4, ≥1, 3]]`,
`[[7, ≥2, 3]]`, `[[7, ≥1, 4]]`, `[[8, ≥1, 4]]`, `[[9, ≥1, 4]]`, and `[[10, ≥1, 5]]`; the last five
are allowed by the quantum Singleton and Hamming bounds, and `[[7, ≥2, 3]]`, `[[8, ≥1, 4]]`,
`[[9, ≥1, 4]]`, and `[[10, ≥1, 5]]` are even allowed by the MacWilliams-only linear program without
the shadow constraint.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 7.4.3, pp. 120-122; E. M. Rains, *Quantum shadow enumerators*, IEEE Trans. Inform.
Theory 45 (1999), 2361-2366 (`quant-ph/9611001`).

## Main definitions

* `Symp.weightMod2`: the symplectic weight modulo `2` on `Symp ι F2`.
* `Symp.weightMod2Linear`: `Symp.weightMod2` as a linear functional on an isotropic subspace.
* `StabCode.shadow`: the shadow coset `{v | ∀ w ∈ S.hat, Symp.form v w = (Symp.weight w : F2)}`.
* `StabCode.shadowCount`: the shadow weight enumerator coefficient `S_j`.
* `StabCode.shadowEnumerator`: the homogeneous shadow enumerator `S(x, y)`.
* `StabCode.shadowLPWeight`: the dual-polynomial weight at index `i` for a Rains shadow LP
  certificate `(wB, wS)`.

## Main statements

* `Symp.weightMod2_eq_natCast_weight`, `Symp.weightMod2_add`: `weightMod2` equals the weight mod
  `2` and polarizes to `Symp.form`.
* `StabCode.shadow_nonempty`, `StabCode.shadow_eq_coset`: `S.shadow` is a nonempty coset of
  `Symp.dual S.hat`.
* `StabCode.shadow_eq_dual_iff`, `StabCode.disjoint_shadow_dual_iff`: Type II (even) vs Type I
  (odd) characterization of the shadow coset.
* `StabCode.sum_shadowCount`, `StabCode.shadowCount_nonneg`: `∑ S_j = 2 ^ (n + k)` and `0 ≤ S_j`.
* `StabCode.shadow_macWilliams`, `StabCode.shadow_macWilliams_enumerator`,
  `StabCode.shadow_macWilliams_dual_enumerator`, `StabCode.shadow_macWilliams_dual`: the Rains
  shadow MacWilliams identities in Krawtchouk and bivariate forms.
* `StabCode.shadowCount_eq_zero_of_parity`: Rains shadow parity theorem for `k = 0`.
* `StabCode.not_distGE_of_shadowLP`, `StabCode.not_distGE_of_shadowLP_le`: the general Rains
  shadow linear programming obstruction theorem.
* `StabCode.not_distGE_three_of_card_three`, `StabCode.not_distGE_three_of_card_four`,
  `StabCode.not_distGE_three_of_card_seven`, `StabCode.not_distGE_four_of_card_seven`,
  `StabCode.not_distGE_four_of_card_eight`, `StabCode.not_distGE_four_of_card_nine`,
  `StabCode.not_distGE_five_of_card_ten`: explicit non-existence theorems for stabilizer codes
  (including degenerate codes).
-/

open Finset Module Polynomial

/-! ### Symplectic weight modulo 2 and polarization -/

namespace Symp

variable {ι : Type*} [Fintype ι]

/-- The symplectic weight modulo `2` of a binary symplectic vector `(x | z)`:
`∑ i, (x_i + z_i + x_i * z_i)` in `F2`. -/
def weightMod2 (v : Symp ι F2) : F2 :=
  ∑ i : ι, (Symp.x v i + Symp.z v i + Symp.x v i * Symp.z v i)

/-- On one qubit, `a + b + a * b` in `F2` equals `1` if `a ≠ 0 ∨ b ≠ 0` and `0` otherwise. -/
private theorem bit_or_eq_ite (a b : F2) :
    a + b + a * b = if a ≠ 0 ∨ b ≠ 0 then 1 else 0 := by
  revert a b; decide

/-- `Symp.weightMod2 v` equals `(Symp.weight v : F2)`. -/
theorem weightMod2_eq_natCast_weight (v : Symp ι F2) :
    weightMod2 v = (weight v : F2) := by
  rw [weightMod2, weight_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := bit_or_eq_ite (Symp.x v i) (Symp.z v i)
  simp only [Symp.x_apply, Symp.z_apply] at h ⊢
  rw [h]
  by_cases hcond : v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0 <;> simp [hcond]

/-- A natural number casts to `0` in `F2` iff it is even. -/
private theorem natCast_f2_eq_zero_iff_even (n : ℕ) : (n : F2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- A natural number casts to `1` in `F2` iff it is odd. -/
private theorem natCast_f2_eq_one_iff_odd (n : ℕ) : (n : F2) = 1 ↔ Odd n := by
  have h01 : ∀ a : F2, a = 1 ↔ a ≠ 0 := by decide
  rw [h01, ne_eq, natCast_f2_eq_zero_iff_even, Nat.not_even_iff_odd]

/-- `Symp.weightMod2 v = 0` iff `Symp.weight v` is even. -/
theorem weightMod2_eq_zero_iff_even {v : Symp ι F2} :
    weightMod2 v = 0 ↔ Even (weight v) := by
  rw [weightMod2_eq_natCast_weight, natCast_f2_eq_zero_iff_even]

/-- `Symp.weightMod2 v = 1` iff `Symp.weight v` is odd. -/
theorem weightMod2_eq_one_iff_odd {v : Symp ι F2} :
    weightMod2 v = 1 ↔ Odd (weight v) := by
  rw [weightMod2_eq_natCast_weight, natCast_f2_eq_one_iff_odd]

@[simp] theorem weightMod2_zero : weightMod2 (0 : Symp ι F2) = 0 := by
  simp [weightMod2]

@[simp] theorem weightMod2_smul (c : F2) (v : Symp ι F2) :
    weightMod2 (c • v) = c * weightMod2 v := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl <;> simp

/-- Polarization identity for `Symp.weightMod2`:
`weightMod2 (v + w) = weightMod2 v + weightMod2 w + form v w`. -/
theorem weightMod2_add (v w : Symp ι F2) :
    weightMod2 (v + w) = weightMod2 v + weightMod2 w + form v w := by
  rw [weightMod2, weightMod2, weightMod2, form_eq_add, dotProduct, dotProduct,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_add, Pi.add_apply]
  ring

/-- On any isotropic subspace `V` of `Symp ι F2`, `Symp.weightMod2` is an `F2`-linear functional. -/
def weightMod2Linear {V : Submodule F2 (Symp ι F2)} (hV : IsIsotropic V) : V →ₗ[F2] F2 where
  toFun v := weightMod2 v.val
  map_add' v w := by
    rw [Submodule.coe_add, weightMod2_add, isIsotropic_iff.1 hV v.val v.property w.val w.property,
      add_zero]
  map_smul' c v := by
    simp [weightMod2_smul]

@[simp] theorem weightMod2Linear_apply {V : Submodule F2 (Symp ι F2)} (hV : IsIsotropic V)
    (v : V) : weightMod2Linear hV v = weightMod2 v.val := rfl

end Symp

/-! ### The shadow coset of a stabilizer code -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The shadow of a stabilizer code `S`: the set of symplectic vectors `v` satisfying
`Symp.form v w = (Symp.weight w : F2)` for every `w ∈ S.hat` (Gottesman, Section 7.4.3;
Rains, `quant-ph/9611001`). -/
def shadow (S : StabCode ι) : Set (Symp ι F2) :=
  {v : Symp ι F2 | ∀ w ∈ S.hat, Symp.form v w = (Symp.weight w : F2)}

theorem mem_shadow {S : StabCode ι} {v : Symp ι F2} :
    v ∈ S.shadow ↔ ∀ w ∈ S.hat, Symp.form v w = (Symp.weight w : F2) :=
  Iff.rfl

theorem mem_shadow_iff_weightMod2 {S : StabCode ι} {v : Symp ι F2} :
    v ∈ S.shadow ↔ ∀ w ∈ S.hat, Symp.form v w = Symp.weightMod2 w := by
  simp only [mem_shadow, Symp.weightMod2_eq_natCast_weight]

theorem mem_shadow_iff_pauli {S : StabCode ι} {v : Symp ι F2} :
    v ∈ S.shadow ↔ ∀ P ∈ S, Symp.form v P.toSymp = (P.weight : F2) := by
  rw [mem_shadow]
  constructor
  · intro h P hP
    exact h P.toSymp (toSymp_mem_hat hP)
  · rintro h _ ⟨P, hP, rfl⟩
    exact h P hP

/-- Conjugation by a Pauli operator does not change the shadow. -/
@[simp] theorem shadow_conj (E : Pauli ι) (S : StabCode ι) : (S.conj E).shadow = S.shadow := by
  rw [shadow, hat_conj, shadow]

/-- The shadow of any stabilizer code is nonempty: `Symp.weightMod2` is linear on the isotropic
subspace `S.hat`, extends to a linear form on `Symp ι F2`, and is represented by a vector via the
nondegenerate symplectic form. -/
theorem shadow_nonempty (S : StabCode ι) : S.shadow.Nonempty := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (Symp.weightMod2Linear S.isIsotropic_hat)
  refine ⟨(Symp.form.toDual Symp.form_nondegenerate).symm g, ?_⟩
  rw [mem_shadow_iff_weightMod2]
  intro w hw
  have h1 : Symp.form ((Symp.form.toDual Symp.form_nondegenerate).symm g) w = g w := by
    rw [← LinearMap.BilinForm.toDual_def Symp.form_nondegenerate, LinearEquiv.apply_symm_apply]
  rw [h1]
  exact LinearMap.congr_fun hg ⟨w, hw⟩

/-- Translating a shadow element `v₀` stays in `S.shadow` iff the translation lies in the dual
`Symp.dual S.hat`. -/
theorem add_mem_shadow_iff {S : StabCode ι} {v₀ u : Symp ι F2} (hv₀ : v₀ ∈ S.shadow) :
    v₀ + u ∈ S.shadow ↔ u ∈ Symp.dual S.hat := by
  rw [mem_shadow, Symp.mem_dual']
  refine forall₂_congr fun w hw => ?_
  rw [map_add, LinearMap.add_apply, hv₀ w hw]
  simp

/-- The sum (equivalently difference) of any two elements of `S.shadow` lies in
`Symp.dual S.hat`. -/
theorem add_mem_dual_of_mem_shadow {S : StabCode ι} {v w : Symp ι F2}
    (hv : v ∈ S.shadow) (hw : w ∈ S.shadow) : v + w ∈ Symp.dual S.hat := by
  rw [← add_mem_shadow_iff hv]
  have hcancel : v + (v + w) = w := by
    funext j
    simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rwa [hcancel]

/-- Given any element `v₀ ∈ S.shadow`, the shadow equals the coset `v₀ + Symp.dual S.hat`. -/
theorem shadow_eq_coset_of_mem {S : StabCode ι} {v₀ : Symp ι F2} (hv₀ : v₀ ∈ S.shadow) :
    S.shadow = {v₀ + u | u ∈ Symp.dual S.hat} := by
  ext v
  constructor
  · intro hv
    refine ⟨v₀ + v, add_mem_dual_of_mem_shadow hv₀ hv, ?_⟩
    funext j
    simp only [Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rintro ⟨u, hu, rfl⟩
    exact (add_mem_shadow_iff hv₀).2 hu

/-- `S.shadow` is a nonempty coset of the symplectic dual `Symp.dual S.hat`. -/
theorem shadow_eq_coset (S : StabCode ι) :
    ∃ v₀ ∈ S.shadow, S.shadow = {v₀ + u | u ∈ Symp.dual S.hat} := by
  obtain ⟨v₀, hv₀⟩ := S.shadow_nonempty
  exact ⟨v₀, hv₀, shadow_eq_coset_of_mem hv₀⟩

/-- `0 ∈ S.shadow` iff every vector in `S.hat` has even weight. -/
theorem zero_mem_shadow_iff (S : StabCode ι) :
    (0 : Symp ι F2) ∈ S.shadow ↔ ∀ w ∈ S.hat, Even (Symp.weight w) := by
  rw [mem_shadow_iff_weightMod2]
  refine forall₂_congr fun w _ => ?_
  rw [map_zero, LinearMap.zero_apply, eq_comm, Symp.weightMod2_eq_zero_iff_even]

/-- Type II characterization: `S.shadow = Symp.dual S.hat` iff every vector in `S.hat` has even
weight. -/
theorem shadow_eq_dual_iff (S : StabCode ι) :
    S.shadow = (Symp.dual S.hat : Set (Symp ι F2)) ↔ ∀ w ∈ S.hat, Even (Symp.weight w) := by
  constructor
  · intro h
    rw [← zero_mem_shadow_iff, h]
    exact zero_mem _
  · intro h
    ext v
    rw [mem_shadow_iff_weightMod2, SetLike.mem_coe, Symp.mem_dual']
    refine forall₂_congr fun w hw => ?_
    rw [Symp.weightMod2_eq_zero_iff_even.2 (h w hw)]

/-- If every element of `S` has even weight, then `S.shadow = Symp.dual S.hat`. -/
theorem shadow_eq_dual_of_forall_even {S : StabCode ι} (h : ∀ P ∈ S, Even P.weight) :
    S.shadow = (Symp.dual S.hat : Set (Symp ι F2)) := by
  rw [shadow_eq_dual_iff]
  rintro _ ⟨P, hP, rfl⟩
  exact h P hP

/-- Type I characterization: `S.shadow` is disjoint from `Symp.dual S.hat` iff `S.hat` contains an
odd-weight vector. -/
theorem disjoint_shadow_dual_iff (S : StabCode ι) :
    Disjoint S.shadow (Symp.dual S.hat : Set (Symp ι F2)) ↔
      ∃ w ∈ S.hat, Odd (Symp.weight w) := by
  constructor
  · intro hdisj
    by_contra hall
    push Not at hall
    have heven : ∀ w ∈ S.hat, Even (Symp.weight w) := hall
    exact Set.disjoint_left.1 hdisj ((zero_mem_shadow_iff S).2 heven) (zero_mem _)
  · rintro ⟨w, hw, hodd⟩
    refine Set.disjoint_left.2 fun v hvS hvD => ?_
    have h1 : Symp.form v w = 1 := by
      rw [mem_shadow_iff_weightMod2] at hvS
      rw [hvS w hw, Symp.weightMod2_eq_one_iff_odd.2 hodd]
    have h0 : Symp.form v w = 0 := Symp.mem_dual'.1 hvD w hw
    rw [h0] at h1
    exact absurd h1 (by decide)

/-- If `S.hat` contains an odd-weight vector, then `S.shadow` is disjoint from `Symp.dual S.hat`. -/
theorem disjoint_shadow_dual_of_exists_odd {S : StabCode ι}
    (h : ∃ w ∈ S.hat, Odd (Symp.weight w)) :
    Disjoint S.shadow (Symp.dual S.hat : Set (Symp ι F2)) :=
  (disjoint_shadow_dual_iff S).2 h

/-- The shadow coset has the same cardinality `2 ^ (n + k)` as `Symp.dual S.hat`. -/
theorem ncard_shadow (S : StabCode ι) :
    S.shadow.ncard = 2 ^ (Fintype.card ι + S.numLogical) := by
  obtain ⟨v₀, _, hcos⟩ := S.shadow_eq_coset
  rw [hcos]
  change ((fun u => v₀ + u) '' (Symp.dual S.hat : Set (Symp ι F2))).ncard = _
  rw [Set.ncard_image_of_injective _ (add_right_injective v₀), Set.ncard_def]
  change Nat.card (Symp.dual S.hat) = _
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, finrank_dual_hat]

/-! ### Shadow weight enumerator coefficients and polynomials -/

/-- The shadow weight enumerator coefficient `S_j`: the number of vectors in `S.shadow` of
symplectic weight `j` (Gottesman, Section 7.4.3; Rains, `quant-ph/9611001`). -/
noncomputable def shadowCount (S : StabCode ι) (j : ℕ) : ℕ :=
  {v : Symp ι F2 | v ∈ S.shadow ∧ Symp.weight v = j}.ncard

/-- The homogeneous shadow weight enumerator `S(x, y) = ∑ j ≤ n, S_j * x ^ (n - j) * y ^ j`
(Gottesman, Section 7.4.3; Rains, `quant-ph/9611001`). -/
noncomputable def shadowEnumerator {R : Type*} [Semiring R] (S : StabCode ι) (x y : R) : R :=
  ∑ j ∈ range (Fintype.card ι + 1), (S.shadowCount j : R) * x ^ (Fintype.card ι - j) * y ^ j

/-- Shadow nonnegativity: every shadow weight enumerator coefficient `S_j` is nonnegative
(Rains, `quant-ph/9611001`; Gottesman, Section 7.4.3). -/
theorem shadowCount_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (S : StabCode ι) (j : ℕ) : (0 : R) ≤ (S.shadowCount j : R) :=
  Nat.cast_nonneg _

/-- `S_j = 0` iff `S.shadow` has no vector of weight `j`. -/
theorem shadowCount_eq_zero_iff {S : StabCode ι} {j : ℕ} :
    S.shadowCount j = 0 ↔ ∀ v ∈ S.shadow, Symp.weight v ≠ j := by
  rw [shadowCount, Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

/-- `0 < S_j` iff `S.shadow` contains a vector of weight `j`. -/
theorem shadowCount_pos_iff {S : StabCode ι} {j : ℕ} :
    0 < S.shadowCount j ↔ ∃ v ∈ S.shadow, Symp.weight v = j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, shadowCount_eq_zero_iff]
  push Not
  rfl

/-- There are no shadow elements of weight greater than the number of qubits. -/
theorem shadowCount_eq_zero_of_card_lt (S : StabCode ι) {j : ℕ} (hj : Fintype.card ι < j) :
    S.shadowCount j = 0 :=
  shadowCount_eq_zero_iff.2 fun v _ hv => (hj.trans_le (hv ▸ Symp.weight_le_card v)).false

/-- Conjugation by a Pauli operator does not change `S_j`. -/
@[simp] theorem shadowCount_conj (E : Pauli ι) (S : StabCode ι) (j : ℕ) :
    (S.conj E).shadowCount j = S.shadowCount j := by
  rw [shadowCount, shadow_conj, shadowCount]

/-- `S_0 = 1` iff every vector in `S.hat` has even weight. -/
theorem shadowCount_zero_eq_one_iff (S : StabCode ι) :
    S.shadowCount 0 = 1 ↔ ∀ w ∈ S.hat, Even (Symp.weight w) := by
  rw [← zero_mem_shadow_iff]
  constructor
  · intro h
    obtain ⟨v, hv, hw⟩ := shadowCount_pos_iff.1 (h ▸ Nat.one_pos)
    rwa [Symp.weight_eq_zero.1 hw] at hv
  · intro h0
    rw [shadowCount]
    have hset : {v : Symp ι F2 | v ∈ S.shadow ∧ Symp.weight v = 0} = {0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Symp.weight_eq_zero, Set.mem_singleton_iff,
        and_iff_right_iff_imp]
      rintro rfl
      exact h0
    rw [hset, Set.ncard_singleton]

/-- `S_0 = 0` iff `S.hat` contains an odd-weight vector. -/
theorem shadowCount_zero_eq_zero_iff (S : StabCode ι) :
    S.shadowCount 0 = 0 ↔ ∃ w ∈ S.hat, Odd (Symp.weight w) := by
  rw [shadowCount_eq_zero_iff]
  have h1 : (∀ v ∈ S.shadow, Symp.weight v ≠ 0) ↔ (0 : Symp ι F2) ∉ S.shadow := by
    constructor
    · intro h h0
      exact h 0 h0 Symp.weight_zero
    · intro h0 v hv hw
      exact h0 (Symp.weight_eq_zero.1 hw ▸ hv)
  rw [h1, zero_mem_shadow_iff]
  push Not
  rfl

/-- For every stabilizer code, `S_0 ≤ 1`. -/
theorem shadowCount_zero_le_one (S : StabCode ι) : S.shadowCount 0 ≤ 1 := by
  by_cases h : ∀ w ∈ S.hat, Even (Symp.weight w)
  · rw [(shadowCount_zero_eq_one_iff S).2 h]
  · push Not at h
    have hodd : ∃ w ∈ S.hat, Odd (Symp.weight w) := by
      obtain ⟨w, hw, hne⟩ := h
      exact ⟨w, hw, hne⟩
    rw [(shadowCount_zero_eq_zero_iff S).2 hodd]
    exact Nat.zero_le 1

/-- If every element of `S` has even weight, then `S_j = B_j` for all `j`. -/
theorem shadowCount_eq_dualWeightCount_of_forall_even {S : StabCode ι}
    (h : ∀ P ∈ S, Even P.weight) (j : ℕ) : S.shadowCount j = S.dualWeightCount j := by
  rw [shadowCount, shadow_eq_dual_of_forall_even h, dualWeightCount]
  rfl

/-- If every element of `S` has even weight, then `S(x, y) = B(x, y)`. -/
theorem shadowEnumerator_eq_dualWeightEnumerator_of_forall_even {R : Type*} [Semiring R]
    {S : StabCode ι} (h : ∀ P ∈ S, Even P.weight) (x y : R) :
    S.shadowEnumerator x y = S.dualWeightEnumerator x y := by
  refine sum_congr rfl fun j _ => ?_
  rw [shadowCount_eq_dualWeightCount_of_forall_even h j]

/-! ### Transport to words over `F2 × F2` and the sum of shadow counts -/

/-- The additive equivalence identifying a symplectic vector `(x | z)` on `ι` with a word
`i ↦ (x i, z i)` over `F2 × F2`. -/
private def shadowSympToWord (ι : Type*) : Symp ι F2 ≃+ (ι → F2 × F2) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun f := Symp.mk (fun i => (f i).1) (fun i => (f i).2)
  left_inv v := funext fun x => by cases x <;> rfl
  right_inv _ := funext fun _ => rfl
  map_add' _ _ := funext fun _ => rfl

omit [Fintype ι] in
@[simp] private theorem shadowSympToWord_apply (v : Symp ι F2) (i : ι) :
    shadowSympToWord ι v i = (v (Sum.inl i), v (Sum.inr i)) := rfl

/-- The symplectic weight equals the Hamming weight over `F2 × F2`. -/
private theorem hammingNorm_shadowSympToWord (v : Symp ι F2) :
    hammingNorm (shadowSympToWord ι v) = Symp.weight v := by
  simp only [hammingNorm, Symp.weight, Symp.support]
  congr 1
  ext i
  by_cases h1 : v (Sum.inl i) = 0 <;> simp [shadowSympToWord, h1]

/-- Transporting a set of symplectic vectors along `shadowSympToWord` preserves weight counts. -/
private theorem weightCount_image_shadowSympToWord (A : Set (Symp ι F2)) (j : ℕ) :
    ClassicalCode.weightCount (shadowSympToWord ι '' A) j =
      {v : Symp ι F2 | v ∈ A ∧ Symp.weight v = j}.ncard := by
  rw [ClassicalCode.weightCount]
  have h : {x : ι → F2 × F2 | x ∈ shadowSympToWord ι '' A ∧ hammingNorm x = j} =
      shadowSympToWord ι '' {v : Symp ι F2 | v ∈ A ∧ Symp.weight v = j} := by
    ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hw⟩
      exact ⟨v, ⟨hv, hammingNorm_shadowSympToWord v ▸ hw⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hw⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, by rw [hammingNorm_shadowSympToWord, hw]⟩
  rw [h, Set.ncard_image_of_injective _ (shadowSympToWord ι).injective]

/-- The shadow weight counts sum to `2 ^ (n + k)`. -/
theorem sum_shadowCount (S : StabCode ι) :
    ∑ j ∈ range (Fintype.card ι + 1), S.shadowCount j =
      2 ^ (Fintype.card ι + S.numLogical) := by
  have h := ClassicalCode.sum_weightCount (shadowSympToWord ι '' S.shadow)
  simp only [weightCount_image_shadowSympToWord] at h
  simpa only [shadowCount, Set.ncard_image_of_injective _ (shadowSympToWord ι).injective,
    ncard_shadow] using h

/-- Evaluating the shadow enumerator at `(1, 1)` gives `2 ^ (n + k)`. -/
@[simp] theorem shadowEnumerator_one_one {R : Type*} [Semiring R] (S : StabCode ι) :
    S.shadowEnumerator (1 : R) 1 = 2 ^ (Fintype.card ι + S.numLogical) := by
  simp only [shadowEnumerator, one_pow, mul_one, ← Nat.cast_sum, sum_shadowCount, Nat.cast_pow,
    Nat.cast_ofNat]

/-! ### The Rains shadow MacWilliams identity -/

/-- The nontrivial additive character of `F2` taking values `±1` in `ℤ`. -/
private def shadowSignChar : AddChar F2 ℤ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := by decide
  map_add_eq_mul' := by decide

private theorem shadowSignChar_eq_one_iff (a : F2) : shadowSignChar a = 1 ↔ a = 0 := by
  revert a; decide

private theorem shadowSignChar_natCast (n : ℕ) : shadowSignChar (n : F2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [shadowSignChar]
  | succ n ih =>
    rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, pow_succ]
    rfl

/-- The one-qubit commutation sign pairing on `F2 × F2`. -/
private def shadowSympPairing (a b : F2 × F2) : ℤ :=
  shadowSignChar (a.1 * b.2 + a.2 * b.1)

private theorem shadowSympPairing_zero_left (b : F2 × F2) : shadowSympPairing 0 b = 1 := by
  revert b; decide

private theorem shadowSympPairing_zero_right (a : F2 × F2) : shadowSympPairing a 0 = 1 := by
  revert a; decide

private theorem sum_shadowSympPairing (a : F2 × F2) (ha : a ≠ 0) :
    ∑ b : F2 × F2, shadowSympPairing a b = 0 := by
  revert a ha; decide

private theorem prod_shadowSympPairing (v w : Symp ι F2) :
    ∏ k : ι, shadowSympPairing (shadowSympToWord ι v k) (shadowSympToWord ι w k) =
      shadowSignChar (Symp.form v w) := by
  simp only [shadowSympPairing, ← AddChar.map_sum_eq_prod]
  congr 1
  rw [Symp.form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp [shadowSympToWord, mul_comm]

/-- The one-qubit shadow kernel `(a, b) ↦ (-1) ^ (form(a, b) + wt(a))` on `F2 × F2`. -/
private def shadowKernel (a b : F2 × F2) : ℤ :=
  shadowSignChar (a.1 * b.2 + a.2 * b.1 + (a.1 + a.2 + a.1 * a.2))

private theorem prod_shadowKernel (w v : Symp ι F2) :
    ∏ k : ι, shadowKernel (shadowSympToWord ι w k) (shadowSympToWord ι v k) =
      shadowSignChar (Symp.form v w + Symp.weightMod2 w) := by
  simp only [shadowKernel, ← AddChar.map_sum_eq_prod]
  congr 1
  rw [Symp.form_comm v w, Symp.form_eq_add, dotProduct, dotProduct, Symp.weightMod2,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [shadowSympToWord_apply, Symp.x_apply, Symp.z_apply]
  ring

private theorem shadowKernel_zero_right (a : F2 × F2) :
    shadowKernel a (0, 0) = if a = 0 then 1 else -1 := by
  revert a; decide

private theorem sum_shadowKernel_nonzero (a : F2 × F2) :
    shadowKernel a (1, 0) + shadowKernel a (0, 1) + shadowKernel a (1, 1) =
      if a = 0 then 3 else 1 := by
  revert a; decide

/-- The one-qubit shadow kernel sum over `F2 × F2`: `x + 3 * y` at `a = 0` and `y - x` at
`a ≠ 0`. -/
private theorem sum_shadowKernel_ite {R : Type*} [CommRing R] (x y : R) (a : F2 × F2) :
    ∑ b : F2 × F2, (shadowKernel a b : R) * (if b = 0 then x else y) =
      if a = 0 then x + 3 * y else y - x := by
  have huniv : (univ : Finset (F2 × F2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [huniv]
  have h1 : (0, 0) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (F2 × F2)) := by decide
  have h2 : (1, 0) ∉ ({(0, 1), (1, 1)} : Finset (F2 × F2)) := by decide
  have h3 : (0, 1) ∉ ({(1, 1)} : Finset (F2 × F2)) := by decide
  rw [sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton]
  have hnz1 : ((1, 0) : F2 × F2) ≠ 0 := by decide
  have hnz2 : ((0, 1) : F2 × F2) ≠ 0 := by decide
  have hnz3 : ((1, 1) : F2 × F2) ≠ 0 := by decide
  simp only [Prod.mk_eq_zero, and_self, ite_true, hnz1, hnz2, hnz3, ite_false]
  have hcomb :
      (shadowKernel a (0, 0) : R) * x +
        ((shadowKernel a (1, 0) : R) * y +
          ((shadowKernel a (0, 1) : R) * y + (shadowKernel a (1, 1) : R) * y)) =
      (shadowKernel a (0, 0) : R) * x +
        ((shadowKernel a (1, 0) + shadowKernel a (0, 1) + shadowKernel a (1, 1) : ℤ) : R) * y := by
    push_cast; ring
  rw [hcomb, shadowKernel_zero_right, sum_shadowKernel_nonzero]
  split_ifs <;> push_cast <;> ring

/-- The additive character `w ↦ (-1) ^ (form(v, w) + wt(w))` on the isotropic subspace `S.hat`. -/
private def shadowChar (S : StabCode ι) (v : Symp ι F2) : AddChar S.hat ℤ where
  toFun w := shadowSignChar (Symp.form v w.val + Symp.weightMod2 w.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' w₁ w₂ := by
    simp only [Submodule.coe_add, map_add, Symp.weightMod2_add,
      Symp.isIsotropic_iff.1 S.isIsotropic_hat w₁.val w₁.property w₂.val w₂.property, add_zero]
    rw [show Symp.form v w₁.val + Symp.form v w₂.val +
        (Symp.weightMod2 w₁.val + Symp.weightMod2 w₂.val) =
      (Symp.form v w₁.val + Symp.weightMod2 w₁.val) +
        (Symp.form v w₂.val + Symp.weightMod2 w₂.val) by ring,
      AddChar.map_add_eq_mul]

/-- Summing `shadowChar S v` over `S.hat` detects membership in `S.shadow`. -/
private theorem sum_shadowChar (S : StabCode ι) (v : Symp ι F2) [Fintype S.hat]
    [Decidable (v ∈ S.shadow)] :
    ∑ w : S.hat, shadowChar S v w = if v ∈ S.shadow then (2 ^ S.rank : ℤ) else 0 := by
  have hcard : (Fintype.card S.hat : ℤ) = (2 ^ S.rank : ℤ) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod, rank]
    norm_cast
  split_ifs with hv
  · rw [← hcard]
    refine AddChar.sum_eq_card_of_eq_one ?_
    ext w
    change shadowSignChar (Symp.form v w.val + Symp.weightMod2 w.val) = 1
    rw [shadowSignChar_eq_one_iff, (mem_shadow_iff_weightMod2.1 hv) w.val w.property,
      CharTwo.add_self_eq_zero]
  · refine AddChar.sum_eq_zero_of_ne_one fun h => hv ?_
    rw [mem_shadow_iff_weightMod2]
    intro w hw
    have hw1 : shadowSignChar (Symp.form v w + Symp.weightMod2 w) = 1 :=
      congrArg (fun ψ : AddChar S.hat ℤ => ψ ⟨w, hw⟩) h
    have h0 := (shadowSignChar_eq_one_iff _).1 hw1
    calc Symp.form v w = Symp.form v w + (Symp.weightMod2 w + Symp.weightMod2 w) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (Symp.form v w + Symp.weightMod2 w) + Symp.weightMod2 w := by rw [add_assoc]
      _ = Symp.weightMod2 w := by rw [h0, zero_add]

/-- The Rains shadow MacWilliams identity in `ℤ` (Krawtchouk form). -/
private theorem shadow_macWilliams_int (S : StabCode ι) (j : ℕ) :
    (2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : ℤ) ^ i * (S.weightCount i : ℤ) * krawtchouk 3 (Fintype.card ι) j i := by
  classical
  have hcomm := Finset.sum_comm (s := (univ : Finset S.hat))
    (t := {v : Symp ι F2 | Symp.weight v = j}) (f := fun w v => shadowChar S v w)
  have hlhs : ∑ v : Symp ι F2 with Symp.weight v = j, ∑ w : S.hat, shadowChar S v w =
      (2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ) := by
    simp_rw [sum_shadowChar]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcnt : #((univ.filter fun v : Symp ι F2 => Symp.weight v = j).filter
        fun v => v ∈ S.shadow) = S.shadowCount j := by
      rw [shadowCount, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [and_comm]
    exact_mod_cast hcnt
  have hinner : ∀ w : S.hat,
      ∑ v : Symp ι F2 with Symp.weight v = j, shadowChar S v w =
        (-1 : ℤ) ^ Symp.weight w.val * krawtchouk 3 (Fintype.card ι) j (Symp.weight w.val) := by
    intro w
    have hterm : ∀ v : Symp ι F2,
        shadowChar S v w =
          (-1 : ℤ) ^ Symp.weight w.val *
            ∏ k : ι, shadowSympPairing (shadowSympToWord ι w.val k) (shadowSympToWord ι v k) := by
      intro v
      change shadowSignChar (Symp.form v w.val + Symp.weightMod2 w.val) = _
      rw [AddChar.map_add_eq_mul, mul_comm, Symp.weightMod2_eq_natCast_weight,
        shadowSignChar_natCast, Symp.form_comm v w.val, prod_shadowSympPairing]
    simp_rw [hterm, ← mul_sum]
    congr 1
    have hbij : ∑ v : Symp ι F2 with Symp.weight v = j,
          ∏ k : ι, shadowSympPairing (shadowSympToWord ι w.val k) (shadowSympToWord ι v k) =
        ∑ y : ι → F2 × F2 with hammingNorm y = j,
          ∏ k : ι, shadowSympPairing (shadowSympToWord ι w.val k) (y k) := by
      refine sum_nbij (shadowSympToWord ι) ?_ ?_ ?_ fun _ _ => rfl
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        rwa [hammingNorm_shadowSympToWord]
      · exact (shadowSympToWord ι).injective.injOn
      · intro y hy
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hy
        refine ⟨(shadowSympToWord ι).symm y, ?_, (shadowSympToWord ι).apply_symm_apply y⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        rw [← hammingNorm_shadowSympToWord, (shadowSympToWord ι).apply_symm_apply, hy]
    rw [hbij, sum_prod_eq_krawtchouk shadowSympPairing shadowSympPairing_zero_left
      shadowSympPairing_zero_right sum_shadowSympPairing, hammingNorm_shadowSympToWord]
    have hA : Fintype.card (F2 × F2) - 1 = 3 := by decide
    rw [hA, Int.cast_id]
  rw [hlhs] at hcomm
  rw [← hcomm]
  simp_rw [hinner]
  rw [← sum_subtype (univ.filter fun w : Symp ι F2 => w ∈ S.hat) (by simp)
      (fun w => (-1 : ℤ) ^ Symp.weight w * krawtchouk 3 (Fintype.card ι) j (Symp.weight w)),
    ← sum_fiberwise_of_maps_to (g := Symp.weight) (t := range (Fintype.card ι + 1))
      fun w _ => mem_range.2 (Nat.lt_succ_of_le (Symp.weight_le_card w))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, nsmul_eq_mul]
  have hcnt : #((univ.filter fun w : Symp ι F2 => w ∈ S.hat).filter fun w => Symp.weight w = i) =
      S.weightCount i := by
    rw [weightCount, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  rw [hcnt]
  ring

/-- The Rains shadow MacWilliams identity in Krawtchouk form over any commutative ring `R`:
`2 ^ r * S_j = ∑ i ≤ n, (-1) ^ i * A_i * K_j(i)`
(Gottesman, Section 7.4.3; Rains, `quant-ph/9611001`). -/
theorem shadow_macWilliams {R : Type*} [CommRing R] (S : StabCode ι) (j : ℕ) :
    (2 ^ S.rank : R) * (S.shadowCount j : R) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : R) ^ i * (S.weightCount i : R) * (krawtchouk 3 (Fintype.card ι) j i : R) := by
  have h := congrArg (Int.cast : ℤ → R) (shadow_macWilliams_int S j)
  push_cast at h
  exact h

/-- The Rains shadow MacWilliams identity over `ℚ`:
`S_j = (2 ^ r)⁻¹ * ∑ i ≤ n, (-1) ^ i * A_i * K_j(i)`. -/
theorem shadow_macWilliams_rat (S : StabCode ι) (j : ℕ) :
    (S.shadowCount j : ℚ) =
      (2 ^ S.rank : ℚ)⁻¹ *
        ∑ i ∈ range (Fintype.card ι + 1),
          (-1 : ℚ) ^ i * (S.weightCount i : ℚ) * (krawtchouk 3 (Fintype.card ι) j i : ℚ) := by
  rw [← S.shadow_macWilliams (R := ℚ) j, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- Expressing `x ^ (n - wt v) * y ^ (wt v)` as a coordinatewise product over `ι`. -/
private theorem pow_weight_eq_prod {R : Type*} [CommSemiring R] (x y : R) (v : Symp ι F2) :
    x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v =
      ∏ k : ι, if shadowSympToWord ι v k = 0 then x else y := by
  classical
  rw [prod_ite, prod_const, prod_const]
  have hne : #{k : ι | ¬ shadowSympToWord ι v k = 0} = Symp.weight v := by
    rw [← hammingNorm_shadowSympToWord, hammingNorm]
  have heq : #{k : ι | shadowSympToWord ι v k = 0} = Fintype.card ι - Symp.weight v := by
    rw [← hne]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun k => shadowSympToWord ι v k = 0)
    rw [card_univ] at hsum
    omega
  rw [heq, hne]

/-- The Rains shadow MacWilliams identity in homogeneous bivariate form over any commutative ring
`R`: `2 ^ r * S(x, y) = A(x + 3 y, y - x)`
(Gottesman, Section 7.4.3; Rains, `quant-ph/9611001`). -/
theorem shadow_macWilliams_enumerator {R : Type*} [CommRing R] (S : StabCode ι) (x y : R) :
    (2 ^ S.rank : R) * S.shadowEnumerator x y = S.weightEnumerator (x + 3 * y) (y - x) := by
  classical
  have hcomm := Finset.sum_comm (s := (univ : Finset S.hat)) (t := (univ : Finset (Symp ι F2)))
    (f := fun w v => (shadowChar S v w : R) *
      (x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v))
  have hlhs : ∑ v : Symp ι F2, ∑ w : S.hat,
        (shadowChar S v w : R) * (x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v) =
      (2 ^ S.rank : R) * S.shadowEnumerator x y := by
    have hsum_w : ∀ v : Symp ι F2,
        ∑ w : S.hat, (shadowChar S v w : R) =
          if v ∈ S.shadow then (2 ^ S.rank : R) else 0 := by
      intro v
      rw [← Int.cast_sum, sum_shadowChar]
      split_ifs <;> simp
    simp_rw [← sum_mul, hsum_w]
    rw [show (∑ v : Symp ι F2, (if v ∈ S.shadow then (2 ^ S.rank : R) else 0) *
        (x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v)) =
      (2 ^ S.rank : R) * ∑ v ∈ univ.filter (fun v : Symp ι F2 => v ∈ S.shadow),
        (x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v) by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> simp]
    congr 1
    rw [← sum_fiberwise_of_maps_to (g := Symp.weight) (t := range (Fintype.card ι + 1))
      fun v _ => mem_range.2 (Nat.lt_succ_of_le (Symp.weight_le_card v)), shadowEnumerator]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul,
      ← mul_assoc]
    have hcnt : #((univ.filter fun v : Symp ι F2 => v ∈ S.shadow).filter
        fun v => Symp.weight v = j) = S.shadowCount j := by
      rw [shadowCount, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp
    rw [hcnt]
  have hrhs : ∀ w : S.hat,
      ∑ v : Symp ι F2,
        (shadowChar S v w : R) * (x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v) =
      (x + 3 * y) ^ (Fintype.card ι - Symp.weight w.val) * (y - x) ^ Symp.weight w.val := by
    intro w
    have hprod : ∀ v : Symp ι F2,
        (shadowChar S v w : R) * (x ^ (Fintype.card ι - Symp.weight v) * y ^ Symp.weight v) =
          ∏ k : ι, (shadowKernel (shadowSympToWord ι w.val k) (shadowSympToWord ι v k) : R) *
            (if shadowSympToWord ι v k = 0 then x else y) := by
      intro v
      rw [pow_weight_eq_prod, prod_mul_distrib, ← Int.cast_prod, prod_shadowKernel]
      rfl
    simp_rw [hprod]
    rw [Fintype.sum_equiv (shadowSympToWord ι).toEquiv
      (fun v => ∏ k : ι, (shadowKernel (shadowSympToWord ι w.val k) (shadowSympToWord ι v k) : R) *
        (if shadowSympToWord ι v k = 0 then x else y))
      (fun f => ∏ k : ι, (shadowKernel (shadowSympToWord ι w.val k) (f k) : R) *
        (if f k = 0 then x else y))
      (fun _ => rfl),
      ← Fintype.prod_sum fun k b =>
        (shadowKernel (shadowSympToWord ι w.val k) b : R) * (if b = 0 then x else y)]
    simp_rw [sum_shadowKernel_ite]
    rw [← pow_weight_eq_prod]
  rw [hlhs] at hcomm
  rw [← hcomm]
  simp_rw [hrhs]
  rw [← sum_subtype (univ.filter fun w : Symp ι F2 => w ∈ S.hat) (by simp)
      (fun w => (x + 3 * y) ^ (Fintype.card ι - Symp.weight w) * (y - x) ^ Symp.weight w),
    ← sum_fiberwise_of_maps_to (g := Symp.weight) (t := range (Fintype.card ι + 1))
      fun w _ => mem_range.2 (Nat.lt_succ_of_le (Symp.weight_le_card w)),
    weightEnumerator]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, nsmul_eq_mul, ← mul_assoc]
  have hcnt : #((univ.filter fun w : Symp ι F2 => w ∈ S.hat).filter
      fun w => Symp.weight w = i) = S.weightCount i := by
    rw [weightCount, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  rw [hcnt]

/-- The homogeneous Rains shadow MacWilliams identity over `ℚ`:
`S(x, y) = (2 ^ r)⁻¹ * A(x + 3 y, y - x)`. -/
theorem shadow_macWilliams_enumerator_rat (S : StabCode ι) (x y : ℚ) :
    S.shadowEnumerator x y =
      (2 ^ S.rank : ℚ)⁻¹ * S.weightEnumerator (x + 3 * y) (y - x) := by
  rw [← S.shadow_macWilliams_enumerator x y, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- The Rains shadow MacWilliams identity as a univariate polynomial identity in `R[X]`:
`2 ^ r * ∑ j ≤ n, S_j X ^ j = ∑ i ≤ n, A_i (1 + 3 X) ^ (n - i) (X - 1) ^ i`. -/
theorem shadow_macWilliams_polynomial {R : Type*} [CommRing R] (S : StabCode ι) :
    (2 ^ S.rank : R[X]) *
        ∑ j ∈ range (Fintype.card ι + 1), C (S.shadowCount j : R) * X ^ j =
      ∑ i ∈ range (Fintype.card ι + 1),
        C (S.weightCount i : R) * (1 + 3 * X) ^ (Fintype.card ι - i) * (X - 1) ^ i := by
  simpa [shadowEnumerator, weightEnumerator] using
    S.shadow_macWilliams_enumerator (1 : R[X]) X

/-! ### Dual form of the shadow MacWilliams identity and Rains parity theorem -/

/-- Homogeneity of `dualWeightEnumerator` of degree `n = Fintype.card ι`. -/
private theorem dualWeightEnumerator_mul {R : Type*} [CommRing R] (S : StabCode ι) (c x y : R) :
    S.dualWeightEnumerator (c * x) (c * y) = c ^ Fintype.card ι * S.dualWeightEnumerator x y := by
  rw [dualWeightEnumerator, dualWeightEnumerator, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ Fintype.card ι := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [mul_pow, mul_pow]
  calc (S.dualWeightCount j : R) * (c ^ (Fintype.card ι - j) * x ^ (Fintype.card ι - j)) *
        (c ^ j * y ^ j)
      = (c ^ (Fintype.card ι - j) * c ^ j) *
          ((S.dualWeightCount j : R) * x ^ (Fintype.card ι - j) * y ^ j) := by ring
    _ = c ^ Fintype.card ι * ((S.dualWeightCount j : R) * x ^ (Fintype.card ι - j) * y ^ j) := by
        rw [← pow_add, Nat.sub_add_cancel hjn]

/-- `shadowEnumerator` commutes with ring homomorphisms. -/
private theorem map_shadowEnumerator {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (f : R₁ →+* R₂) (S : StabCode ι) (x y : R₁) :
    f (S.shadowEnumerator x y) = S.shadowEnumerator (f x) (f y) := by
  simp [shadowEnumerator, map_sum, map_mul, map_pow]

/-- `dualWeightEnumerator` commutes with ring homomorphisms. -/
private theorem map_dualWeightEnumerator {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (f : R₁ →+* R₂) (S : StabCode ι) (x y : R₁) :
    f (S.dualWeightEnumerator x y) = S.dualWeightEnumerator (f x) (f y) := by
  simp [dualWeightEnumerator, map_sum, map_mul, map_pow]

/-- The dual bivariate form of the Rains shadow MacWilliams identity over any commutative ring `R`:
`2 ^ n * S(x, y) = B(3 y - x, x + y)` (Gottesman, Section 7.4.3; Rains, `quant-ph/9611001`). -/
theorem shadow_macWilliams_dual_enumerator {R : Type*} [CommRing R] (S : StabCode ι) (x y : R) :
    (2 ^ Fintype.card ι : R) * S.shadowEnumerator x y =
      S.dualWeightEnumerator (3 * y - x) (x + y) := by
  let X₀ : ℤ[X][X] := C X
  let Y₀ : ℤ[X][X] := X
  have h0 : (2 ^ Fintype.card ι : ℤ[X][X]) * S.shadowEnumerator X₀ Y₀ =
      S.dualWeightEnumerator (3 * Y₀ - X₀) (X₀ + Y₀) := by
    have h1 := S.shadow_macWilliams_enumerator X₀ Y₀
    have h2 := S.macWilliams_dual_enumerator (X₀ + 3 * Y₀) (Y₀ - X₀)
    have hpow : (2 ^ (Fintype.card ι + S.numLogical) : ℤ[X][X]) * (2 ^ S.rank : ℤ[X][X]) =
        (2 ^ Fintype.card ι : ℤ[X][X]) * (2 ^ Fintype.card ι : ℤ[X][X]) := by
      rw [← pow_add, ← pow_add, add_assoc, add_comm S.numLogical S.rank, S.rank_add_numLogical]
    have hlin1 : (X₀ + 3 * Y₀) + 3 * (Y₀ - X₀) = 2 * (3 * Y₀ - X₀) := by ring
    have hlin2 : (X₀ + 3 * Y₀) - (Y₀ - X₀) = 2 * (X₀ + Y₀) := by ring
    have hmul : (2 ^ Fintype.card ι : ℤ[X][X]) *
        ((2 ^ Fintype.card ι : ℤ[X][X]) * S.shadowEnumerator X₀ Y₀) =
        (2 ^ Fintype.card ι : ℤ[X][X]) * S.dualWeightEnumerator (3 * Y₀ - X₀) (X₀ + Y₀) := by
      calc (2 ^ Fintype.card ι : ℤ[X][X]) *
              ((2 ^ Fintype.card ι : ℤ[X][X]) * S.shadowEnumerator X₀ Y₀)
          = (2 ^ (Fintype.card ι + S.numLogical) : ℤ[X][X]) *
              ((2 ^ S.rank : ℤ[X][X]) * S.shadowEnumerator X₀ Y₀) := by
            rw [← mul_assoc, ← hpow, mul_assoc]
        _ = (2 ^ (Fintype.card ι + S.numLogical) : ℤ[X][X]) *
              S.weightEnumerator (X₀ + 3 * Y₀) (Y₀ - X₀) := by rw [h1]
        _ = S.dualWeightEnumerator (2 * (3 * Y₀ - X₀)) (2 * (X₀ + Y₀)) := by
            rw [h2, hlin1, hlin2]
        _ = (2 ^ Fintype.card ι : ℤ[X][X]) * S.dualWeightEnumerator (3 * Y₀ - X₀) (X₀ + Y₀) :=
            S.dualWeightEnumerator_mul 2 (3 * Y₀ - X₀) (X₀ + Y₀)
    exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hmul
  let φ : ℤ[X][X] →+* R := eval₂RingHom (eval₂RingHom (Int.castRingHom R) x) y
  have hφ := congrArg φ h0
  simpa only [φ, X₀, Y₀, map_mul, map_pow, map_ofNat, map_sub, map_add, map_shadowEnumerator,
    map_dualWeightEnumerator, coe_eval₂RingHom, eval₂_C, eval₂_X] using hφ

/-- Equivalent sign-flipped dual bivariate form:
`2 ^ n * S(-x, y) = B(x + 3 y, y - x)`. -/
theorem shadow_macWilliams_dual_enumerator_neg {R : Type*} [CommRing R] (S : StabCode ι)
    (x y : R) :
    (2 ^ Fintype.card ι : R) * S.shadowEnumerator (-x) y =
      S.dualWeightEnumerator (x + 3 * y) (y - x) := by
  have h := S.shadow_macWilliams_dual_enumerator (-x) y
  have h1 : 3 * y - -x = x + 3 * y := by ring
  have h2 : -x + y = y - x := by ring
  rwa [h1, h2] at h

/-- The dual Krawtchouk form of the Rains shadow MacWilliams identity over any commutative ring `R`:
`2 ^ n * (-1) ^ (n - j) * S_j = ∑ i ≤ n, (-1) ^ i * B_i * K_j(i)`. -/
theorem shadow_macWilliams_dual {R : Type*} [CommRing R] (S : StabCode ι) (j : ℕ) :
    (2 ^ Fintype.card ι : R) * (-1 : R) ^ (Fintype.card ι - j) * (S.shadowCount j : R) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : R) ^ i * (S.dualWeightCount i : R) * (krawtchouk 3 (Fintype.card ι) j i : R) := by
  suffices hint : (2 ^ Fintype.card ι : ℤ) * (-1 : ℤ) ^ (Fintype.card ι - j) *
      (S.shadowCount j : ℤ) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : ℤ) ^ i * (S.dualWeightCount i : ℤ) * krawtchouk 3 (Fintype.card ι) j i by
    have h := congrArg (Int.cast : ℤ → R) hint
    push_cast at h
    exact h
  have hpoly := S.shadow_macWilliams_dual_enumerator_neg (1 : ℤ[X]) X
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff j) hpoly
  have hlhs : ((2 ^ Fintype.card ι : ℤ[X]) * S.shadowEnumerator (-1 : ℤ[X]) X).coeff j =
      (2 ^ Fintype.card ι : ℤ) * (-1 : ℤ) ^ (Fintype.card ι - j) * (S.shadowCount j : ℤ) := by
    rw [shadowEnumerator, mul_sum, finsetSum_coeff]
    have hterm : ∀ m ∈ range (Fintype.card ι + 1),
        ((2 ^ Fintype.card ι : ℤ[X]) * ((S.shadowCount m : ℤ[X]) *
            (-1 : ℤ[X]) ^ (Fintype.card ι - m) * X ^ m)).coeff j =
          if m = j then
            (2 ^ Fintype.card ι : ℤ) * (-1 : ℤ) ^ (Fintype.card ι - m) * (S.shadowCount m : ℤ)
          else 0 := by
      intro m _
      have heq : (2 ^ Fintype.card ι : ℤ[X]) * ((S.shadowCount m : ℤ[X]) *
            (-1 : ℤ[X]) ^ (Fintype.card ι - m) * X ^ m) =
          C ((2 ^ Fintype.card ι : ℤ) * (-1 : ℤ) ^ (Fintype.card ι - m) *
            (S.shadowCount m : ℤ)) * X ^ m := by
        simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, C_eq_natCast]
        ring
      rw [heq, coeff_C_mul_X_pow]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
    rw [sum_congr rfl hterm, sum_ite_eq']
    split_ifs with hj
    · rfl
    · simp only [mem_range, not_lt] at hj
      rw [S.shadowCount_eq_zero_of_card_lt (Nat.lt_of_succ_le hj)]
      simp
  have hrhs : (S.dualWeightEnumerator (1 + 3 * X : ℤ[X]) (X - 1)).coeff j =
      ∑ i ∈ range (Fintype.card ι + 1),
        (-1 : ℤ) ^ i * (S.dualWeightCount i : ℤ) * krawtchouk 3 (Fintype.card ι) j i := by
    rw [dualWeightEnumerator, finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    have heq : (S.dualWeightCount i : ℤ[X]) * (1 + 3 * X) ^ (Fintype.card ι - i) * (X - 1) ^ i =
        C ((-1 : ℤ) ^ i * (S.dualWeightCount i : ℤ)) *
          ((1 + C ((3 : ℕ) : ℤ) * X) ^ (Fintype.card ι - i) * (1 - X) ^ i) := by
      have hsub : (X - 1 : ℤ[X]) = (-1) * (1 - X) := by ring
      rw [hsub, mul_pow]
      simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, C_eq_natCast, Nat.cast_ofNat]
      ring
    rw [heq, coeff_C_mul, ← krawtchouk_eq_coeff]
  rwa [hlhs, hrhs] at hcoeff

/-! ### The Rains shadow parity theorem for stabilizer states (`k = 0`) -/

/-- For a stabilizer state (`k = 0`), the shadow enumerator is invariant under `x ↦ -x`:
`S(-x, y) = S(x, y)` (Rains, `quant-ph/9611001`, Theorem 12, for stabilizer states; Rains proves it
for every self-dual code). -/
theorem shadowEnumerator_neg_left_of_numLogical_eq_zero {R : Type*} [CommRing R]
    {S : StabCode ι} (hk : S.numLogical = 0) (x y : R) :
    S.shadowEnumerator (-x) y = S.shadowEnumerator x y := by
  have hhat : Symp.dual S.hat = S.hat := S.numLogical_eq_zero_iff.1 hk
  have hrank : S.rank = Fintype.card ι := by
    have := S.rank_add_numLogical
    omega
  have hBA : ∀ (a b : ℤ[X][X]), S.dualWeightEnumerator a b = S.weightEnumerator a b := by
    intro a b
    refine sum_congr rfl fun j _ => ?_
    rw [dualWeightCount, hhat, weightCount]
  let X₀ : ℤ[X][X] := C X
  let Y₀ : ℤ[X][X] := X
  have h0 : S.shadowEnumerator (-X₀) Y₀ = S.shadowEnumerator X₀ Y₀ := by
    refine mul_left_cancel₀ (a := (2 ^ Fintype.card ι : ℤ[X][X])) (pow_ne_zero _ two_ne_zero) ?_
    calc (2 ^ Fintype.card ι : ℤ[X][X]) * S.shadowEnumerator (-X₀) Y₀
        = S.dualWeightEnumerator (X₀ + 3 * Y₀) (Y₀ - X₀) :=
          S.shadow_macWilliams_dual_enumerator_neg X₀ Y₀
      _ = S.weightEnumerator (X₀ + 3 * Y₀) (Y₀ - X₀) := hBA _ _
      _ = (2 ^ S.rank : ℤ[X][X]) * S.shadowEnumerator X₀ Y₀ :=
          (S.shadow_macWilliams_enumerator X₀ Y₀).symm
      _ = (2 ^ Fintype.card ι : ℤ[X][X]) * S.shadowEnumerator X₀ Y₀ := by rw [hrank]
  let φ : ℤ[X][X] →+* R := eval₂RingHom (eval₂RingHom (Int.castRingHom R) x) y
  have hφ := congrArg φ h0
  simpa only [φ, X₀, Y₀, map_neg, map_shadowEnumerator, coe_eval₂RingHom, eval₂_C, eval₂_X]
    using hφ

/-- Rains shadow parity theorem: for a stabilizer state (`k = 0`), every shadow weight enumerator
coefficient `S_j` with `j % 2 ≠ n % 2` vanishes (Rains, `quant-ph/9611001`, Theorem 12, which
holds for every self-dual code, additive or not;
Gottesman, Section 7.4.3). -/
theorem shadowCount_eq_zero_of_parity {S : StabCode ι} (hk : S.numLogical = 0) {j : ℕ}
    (hj : j % 2 ≠ Fintype.card ι % 2) : S.shadowCount j = 0 := by
  by_cases hjn : Fintype.card ι < j
  · exact S.shadowCount_eq_zero_of_card_lt hjn
  push Not at hjn
  have hpoly := shadowEnumerator_neg_left_of_numLogical_eq_zero hk (1 : ℤ[X]) X
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff j) hpoly
  have heval : ∀ (c : ℤ), (S.shadowEnumerator (C c : ℤ[X]) X).coeff j =
      (S.shadowCount j : ℤ) * c ^ (Fintype.card ι - j) := by
    intro c
    rw [shadowEnumerator, finsetSum_coeff]
    have hterm : ∀ m ∈ range (Fintype.card ι + 1),
        ((S.shadowCount m : ℤ[X]) * (C c) ^ (Fintype.card ι - m) * X ^ m).coeff j =
          if m = j then (S.shadowCount m : ℤ) * c ^ (Fintype.card ι - m) else 0 := by
      intro m _
      have heq : (S.shadowCount m : ℤ[X]) * (C c) ^ (Fintype.card ι - m) * X ^ m =
          C ((S.shadowCount m : ℤ) * c ^ (Fintype.card ι - m)) * X ^ m := by
        simp only [map_mul, map_pow, C_eq_natCast]
      rw [heq, coeff_C_mul_X_pow]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, Ne.symm hmj]
    rw [sum_congr rfl hterm, sum_ite_eq']
    simp [mem_range, Nat.lt_succ_of_le hjn]
  have h1 : (-1 : ℤ[X]) = C (-1 : ℤ) := by simp
  have h2 : (1 : ℤ[X]) = C (1 : ℤ) := by simp
  rw [h1, h2, heval (-1), heval 1, one_pow, mul_one] at hcoeff
  have hodd : Odd (Fintype.card ι - j) := by
    rw [Nat.odd_iff]
    omega
  rw [hodd.neg_one_pow] at hcoeff
  omega

/-- Every vector in the shadow of a stabilizer state (`k = 0`) has weight congruent to the number
of qubits modulo `2`. -/
theorem weight_mod_two_of_mem_shadow {S : StabCode ι} (hk : S.numLogical = 0)
    {v : Symp ι F2} (hv : v ∈ S.shadow) : Symp.weight v % 2 = Fintype.card ι % 2 := by
  by_contra hne
  have h0 := shadowCount_eq_zero_of_parity hk hne
  exact shadowCount_eq_zero_iff.1 h0 v hv rfl

/-- A Type II (even-weight) stabilizer state (`k = 0`) exists only on an even number of qubits. -/
theorem even_card_of_numLogical_eq_zero_of_forall_even {S : StabCode ι}
    (hk : S.numLogical = 0) (heven : ∀ P ∈ S, Even P.weight) : Even (Fintype.card ι) := by
  have h0 : (0 : Symp ι F2) ∈ S.shadow := by
    rw [shadow_eq_dual_of_forall_even heven]
    exact zero_mem _
  have hmod := weight_mod_two_of_mem_shadow hk h0
  rw [Symp.weight_zero, Nat.zero_mod] at hmod
  exact Nat.even_iff.2 hmod.symm

/-- For an even-weight stabilizer state (`k = 0`), the shadow enumerator coincides with the
stabilizer weight enumerator (`S_j = A_j`). -/
theorem shadowCount_eq_weightCount_of_numLogical_eq_zero_of_forall_even {S : StabCode ι}
    (hk : S.numLogical = 0) (heven : ∀ P ∈ S, Even P.weight) (j : ℕ) :
    S.shadowCount j = S.weightCount j := by
  rw [shadowCount_eq_dualWeightCount_of_forall_even heven j, dualWeightCount,
    S.numLogical_eq_zero_iff.1 hk, weightCount]

/-! ### Rains shadow linear programming bound and non-existence obstructions -/

/-- The dual-polynomial coefficient at weight `i` associated with a Rains shadow linear
programming certificate `(wB, wS)` for parameters `(n, r)`:
`∑ j ≤ n, (wB j * (K_j(i) - 2 ^ r * δ_{i, j}) - wS j * (-1) ^ i * K_j(i))`. -/
def shadowLPWeight (n r : ℕ) (wB wS : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1),
    (wB j * (krawtchouk 3 n j i - if i = j then (2 ^ r : ℤ) else 0) -
      wS j * ((-1 : ℤ) ^ i * krawtchouk 3 n j i))

/-- Exact dual-primal pairing identity for the Rains shadow linear program:
`∑ i ≤ n, A_i * shadowLPWeight n r wB wS i =
  ∑ j ≤ n, wB j * (2 ^ r * (B_j - A_j)) - ∑ j ≤ n, wS j * (2 ^ r * S_j)`. -/
theorem sum_weightCount_mul_shadowLPWeight (S : StabCode ι) (wB wS : ℕ → ℤ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        (S.weightCount i : ℤ) * shadowLPWeight (Fintype.card ι) S.rank wB wS i =
      ∑ j ∈ range (Fintype.card ι + 1),
          wB j * ((2 ^ S.rank : ℤ) * ((S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ))) -
        ∑ j ∈ range (Fintype.card ι + 1),
          wS j * ((2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ)) := by
  set n := Fintype.card ι
  have hB : ∀ j ∈ range (n + 1),
      (2 ^ S.rank : ℤ) * ((S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ)) =
        ∑ i ∈ range (n + 1),
          (S.weightCount i : ℤ) *
            (krawtchouk 3 n j i - if i = j then (2 ^ S.rank : ℤ) else 0) := by
    intro j hj
    rw [mul_sub, S.macWilliams (R := ℤ) j]
    simp_rw [Int.cast_id, mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' _ j (fun i => (S.weightCount i : ℤ) * (2 ^ S.rank : ℤ)), ite_eq_left hj,
      mul_comm]
  have hS : ∀ j ∈ range (n + 1),
      (2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ) =
        ∑ i ∈ range (n + 1),
          (S.weightCount i : ℤ) * ((-1 : ℤ) ^ i * krawtchouk 3 n j i) := by
    intro j _
    rw [S.shadow_macWilliams (R := ℤ) j]
    refine sum_congr rfl fun i _ => ?_
    simp only [Int.cast_id]
    change (-1 : ℤ) ^ i * (S.weightCount i : ℤ) * krawtchouk 3 n j i = _
    ring
  calc ∑ i ∈ range (n + 1), (S.weightCount i : ℤ) * shadowLPWeight n S.rank wB wS i
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          (S.weightCount i : ℤ) *
            (wB j * (krawtchouk 3 n j i - if i = j then (2 ^ S.rank : ℤ) else 0) -
              wS j * ((-1 : ℤ) ^ i * krawtchouk 3 n j i)) :=
        sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          (wB j * ((S.weightCount i : ℤ) *
              (krawtchouk 3 n j i - if i = j then (2 ^ S.rank : ℤ) else 0)) -
            wS j * ((S.weightCount i : ℤ) * ((-1 : ℤ) ^ i * krawtchouk 3 n j i))) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1),
          (wB j * ((2 ^ S.rank : ℤ) * ((S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ))) -
            wS j * ((2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ))) := by
        refine sum_congr rfl fun j hj => ?_
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hB j hj, hS j hj]
    _ = _ := sum_sub_distrib _ _

/-- General Rains shadow linear programming obstruction (Gottesman, Section 7.4.3;
Rains, `quant-ph/9611001`): if a dual certificate `(wB, wS)` satisfies `wB j ≤ 0` for `d ≤ j ≤ n`,
`0 ≤ wS j` for `j ≤ n`, `0 < shadowLPWeight n r wB wS 0`, and `0 ≤ shadowLPWeight n r wB wS i`
for `0 < i ≤ n`, then `S` cannot have distance at least `d` (even if `S` is degenerate). -/
theorem not_distGE_of_shadowLP (S : StabCode ι) {d : ℕ} (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (h0 : 0 < shadowLPWeight (Fintype.card ι) S.rank wB wS 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ shadowLPWeight (Fintype.card ι) S.rank wB wS i) :
    ¬ S.DistGE d := by
  intro hd
  set n := Fintype.card ι
  have hle : ∑ i ∈ range (n + 1),
      (S.weightCount i : ℤ) * shadowLPWeight n S.rank wB wS i ≤ 0 := by
    rw [sum_weightCount_mul_shadowLPWeight]
    have hB_le : ∑ j ∈ range (n + 1),
        wB j * ((2 ^ S.rank : ℤ) * ((S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ))) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · by_cases hjd : j < d
        · rw [(distGE_iff_dualWeightCount_eq.1 hd) j hjpos hjd]
          simp
        · have hdiff : (0 : ℤ) ≤ (S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ) :=
            sub_nonneg.2 (Int.ofNat_le.2 (S.weightCount_le_dualWeightCount j))
          exact mul_nonpos_of_nonpos_of_nonneg (hwB j hj (Nat.le_of_not_lt hjd))
            (mul_nonneg (by positivity) hdiff)
    have hS_ge : 0 ≤ ∑ j ∈ range (n + 1),
        wS j * ((2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ)) :=
      sum_nonneg fun j hj =>
        mul_nonneg (hwS j hj) (mul_nonneg (by positivity) (S.shadowCount_nonneg j))
    linarith
  have hgt : 0 < ∑ i ∈ range (n + 1),
      (S.weightCount i : ℤ) * shadowLPWeight n S.rank wB wS i := by
    rw [sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ range n,
        (S.weightCount (k + 1) : ℤ) * shadowLPWeight n S.rank wB wS (k + 1) :=
      sum_nonneg fun k hk =>
        mul_nonneg (Int.natCast_nonneg _)
          (hpos (k + 1) (mem_range.2 (Nat.succ_lt_succ (mem_range.1 hk))) (Nat.succ_pos k))
    have hzero : (S.weightCount 0 : ℤ) * shadowLPWeight n S.rank wB wS 0 =
        shadowLPWeight n S.rank wB wS 0 := by simp
    linarith
  linarith

/-- Monotonicity of `shadowLPWeight` in the rank when `wB ≥ 0`: decreasing the rank (equivalently
increasing `numLogical`) only increases `shadowLPWeight`. -/
theorem shadowLPWeight_le_of_le {n r' r : ℕ} (hrr : r' ≤ r) {wB wS : ℕ → ℤ}
    (hwB : ∀ j ∈ range (n + 1), 0 ≤ wB j) (i : ℕ) :
    shadowLPWeight n r wB wS i ≤ shadowLPWeight n r' wB wS i := by
  refine sum_le_sum fun j hj => sub_le_sub_right ?_ _
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (hwB j hj)
  split_ifs
  · exact pow_le_pow_right₀ (by norm_num) hrr
  · exact le_rfl

/-- Rank-monotone Rains shadow LP obstruction: if `wB` is nonnegative and vanishes for `j ≥ d`,
then a dual certificate at rank `r` rules out every stabilizer code with `S.rank ≤ r`
(equivalently `n - r ≤ S.numLogical`). -/
theorem not_distGE_of_shadowLP_le (S : StabCode ι) {r d : ℕ} (hr : S.rank ≤ r) (wB wS : ℕ → ℤ)
    (hwB_nonneg : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wB j)
    (hwB_zero : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j = 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (h0 : 0 < shadowLPWeight (Fintype.card ι) r wB wS 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ shadowLPWeight (Fintype.card ι) r wB wS i) :
    ¬ S.DistGE d :=
  not_distGE_of_shadowLP S wB wS
    (fun j hj hjd => le_of_eq (hwB_zero j hj hjd))
    hwS
    (lt_of_lt_of_le h0 (shadowLPWeight_le_of_le hr hwB_nonneg 0))
    (fun i hi hi0 => le_trans (hpos i hi hi0) (shadowLPWeight_le_of_le hr hwB_nonneg i))

/-! ### Concrete non-existence obstructions for quantum stabilizer codes -/

/-- No `[[3, k, 3]]` stabilizer code with `k ≥ 1` exists (even degenerate). -/
theorem not_distGE_three_of_card_three (S : StabCode ι) (hn : Fintype.card ι = 3)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 3 := by
  have hr : S.rank ≤ 2 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 8 | 1 => 1 | 2 => 1 | _ => 0
  let wS : ℕ → ℤ := fun _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[4, k, 3]]` stabilizer code with `k ≥ 1` exists (even degenerate), showing that five
qubits is the minimum length for a distance-3 quantum stabilizer code. -/
theorem not_distGE_three_of_card_four (S : StabCode ι) (hn : Fintype.card ι = 4)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 3 := by
  have hr : S.rank ≤ 3 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 6 | 1 => 1 | 2 => 1 | _ => 0
  let wS : ℕ → ℤ := fun _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[7, k, 3]]` stabilizer code with `k ≥ 2` exists (even degenerate). This strictly beats
the quantum Singleton bound (`2 + 4 ≤ 7`), the quantum Hamming bound (`(1 + 21) * 4 = 88 ≤ 128`),
and the MacWilliams-only linear program without the Rains shadow constraint. -/
theorem not_distGE_three_of_card_seven (S : StabCode ι) (hn : Fintype.card ι = 7)
    (hk : 2 ≤ S.numLogical) : ¬ S.DistGE 3 := by
  have hr : S.rank ≤ 5 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 5 | 1 => 2 | 2 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 2 | 1 => 2 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[7, k, 4]]` stabilizer code with `k ≥ 1` exists (even degenerate). This strictly beats
both the quantum Singleton bound (`1 + 6 ≤ 7`) and the quantum Hamming bound. -/
theorem not_distGE_four_of_card_seven (S : StabCode ι) (hn : Fintype.card ι = 7)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 4 := by
  have hr : S.rank ≤ 6 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 13 | 1 => 7 | 2 => 3 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 8 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[8, k, 4]]` stabilizer code with `k ≥ 1` exists (even degenerate). This strictly beats
the quantum Singleton bound (`1 + 6 ≤ 8`), the quantum Hamming bound, and the MacWilliams-only
linear program without the Rains shadow constraint. -/
theorem not_distGE_four_of_card_eight (S : StabCode ι) (hn : Fintype.card ι = 8)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 4 := by
  have hr : S.rank ≤ 7 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 8 | 1 => 5 | 2 => 2 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 1 => 4 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[9, k, 4]]` stabilizer code with `k ≥ 1` exists (even degenerate). Together with the
existence of `[[10, 1, 4]]`, this shows that ten qubits is the minimum length for a distance-4
stabilizer code encoding at least one qubit; it strictly beats the quantum Singleton bound, the
quantum Hamming bound, and the MacWilliams-only linear program without the shadow constraint. -/
theorem not_distGE_four_of_card_nine (S : StabCode ι) (hn : Fintype.card ι = 9)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 4 := by
  have hr : S.rank ≤ 8 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j => match j with | 0 => 4 | 1 => 4 | 2 => 1 | 3 => 1 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 0 => 8 | 2 => 2 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

/-- No `[[10, k, 5]]` stabilizer code with `k ≥ 1` exists (even degenerate). Together with the
existence of `[[11, 1, 5]]`, this shows that eleven qubits is the minimum length for a distance-5
stabilizer code encoding at least one qubit; it strictly beats the quantum Singleton bound
(`1 + 8 ≤ 10`), the quantum Hamming bound (`(1 + 30 + 405) * 2 = 872 ≤ 1024`), and the
MacWilliams-only linear program without the shadow constraint. -/
theorem not_distGE_five_of_card_ten (S : StabCode ι) (hn : Fintype.card ι = 10)
    (hk : 1 ≤ S.numLogical) : ¬ S.DistGE 5 := by
  have hr : S.rank ≤ 9 := by have := S.rank_add_numLogical; omega
  let wB : ℕ → ℤ := fun j =>
    match j with | 0 => 390 | 1 => 128 | 2 => 88 | 3 => 33 | 4 => 13 | _ => 0
  let wS : ℕ → ℤ := fun j => match j with | 2 => 16 | 3 => 12 | _ => 0
  refine not_distGE_of_shadowLP_le S hr wB wS ?_ ?_ ?_ ?_ ?_ <;>
    rw [hn] <;> decide

end StabCode
