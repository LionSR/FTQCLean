/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Fintype.FinThree
import FTQCLean.FT.Decoding.RG.CubicCore
import FTQCLean.FT.Decoding.RG.ToricCode

/-!
# The renormalization group decoder on Haah's cubic code

Haah's cubic code (arXiv:1101.1962, code 1; Bravyi and Haah, arXiv:1112.3252, Section "3D Cubic
Code Hamiltonian") on the periodic lattice `(ℤ / L) ^ 3`, with two qubits at every site, is the code
for which Bravyi and Haah designed their decoder. This file proves that its `X` errors, detected by
the `Z` generators, form a topological stabilizer code in the sense of Bravyi and Haah
(arXiv:1112.3252, Definition 1) at the scale `L / 3`, for every `L ≥ 6`. The universal threshold
theorem of `RGDecoder.Threshold` then applies, with the exponent `log_6 3`.

* `H`: the syndrome. The generator `G^Z` at the elementary cube with the upper corner `c` acts on
  the first qubit at the corners `c - δ` with at most one `1` in `δ`, and on the second qubit at the
  corners `c` and `c - 1 + e_j` (Fig. 1 of arXiv:1112.3252).
* `stab`, `S`: the `X` generators `G^X` and the group they generate. `G^X` at the cube with the
  lower corner `n` acts on the first qubit at `n + δ` for `δ` the exponents of
  `1 + x y + y z + z x`, and on the second at those of `1 + x + y + z`.
* `tqo_one`, `tqo_two`: conditions (1) and (2) of the topological order, for cubes of side `Lt`
  with `3 Lt ≤ L`. The source cites Haah for them, at the scale `L / 2`. The proof is the cleaning
  lemma of `RGDecoder.CubicCore`, applied in each of the three directions (`shrink`), with the
  symmetry of the code under permutations of the axes (`H_perm`, `stab_perm`).
* `cubicData`, `cubic_prob_fail_le`: under local stochastic noise of rate `p ≤ 1 / 16384000` on the
  sites, the decoder fails with probability at most
  `L ^ 3 (16384000 p) ^ (((L / 3 - 2) / 6) ^ log_6 3)`.
* `cubic_rpow_lt_card_of_fail`: every `X` error on at most `((L / 3 - 2) / 6) ^ log_6 3` sites is
  corrected.

Not proved here: the `Z` errors (they are the mirror image, under `v ↦ -v` and the exchange of the
two qubits, and are not formalized), and the number of encoded qubits (`2 ≤ k ≤ 4 L` by the source);
the threshold theorem does not need it.
-/

open Finset CubicCore

namespace RGDecoder

namespace Cubic

variable {L : ℕ} [NeZero L]

/-- The sites. -/
abbrev V (L : ℕ) : Type := LatticeSite L 3

/-- The qubits: two at every site. -/
abbrev Q (L : ℕ) : Type := Fin 2 × V L

/-- The unit vector in the direction `j`. -/
def ee (j : Fin 3) : V L := Pi.single j 1

/-- The site of an exponent. -/
def toV (m : Fin 3 →₀ ℕ) : V L := fun j => (m j : ZMod L)

/-- The exponent of a site seen from the corner `a`. -/
noncomputable def rel (a v : V L) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => ((v - a) j).val

omit [NeZero L] in
theorem rel_apply (a v : V L) (j : Fin 3) : rel a v j = ((v - a) j).val := rfl

theorem add_toV_rel (a v : V L) : a + toV (rel a v) = v := by
  funext j
  simp [toV, rel_apply]

omit [NeZero L] in
theorem rel_add_toV {a : V L} {m : Fin 3 →₀ ℕ} (hm : ∀ j, m j < L) : rel a (a + toV m) = m := by
  ext j
  rw [rel_apply]
  simp only [add_sub_cancel_left, toV]
  exact ZMod.val_cast_of_lt (hm j)

theorem rel_lt (a v : V L) (j : Fin 3) : rel a v j < L := by
  rw [rel_apply]; exact ZMod.val_lt _

/-- The error with the polynomials `p.1` and `p.2` on the two qubits, read from the corner `a`; the
exponents at least `L` are cut off. -/
noncomputable def Y (a : V L) : B × B →ₗ[F2] (Q L → F2) where
  toFun p i := (if i.1 = 0 then p.1 else p.2).coeff (rel a i.2)
  map_add' p q := by
    funext i
    by_cases h : i.1 = 0 <;> simp [h]
  map_smul' c p := by
    funext i
    by_cases h : i.1 = 0 <;> simp [h]

omit [NeZero L] in
theorem Y_apply (a : V L) (p : B × B) (i : Q L) :
    Y a p i = (if i.1 = 0 then p.1 else p.2).coeff (rel a i.2) := rfl

/-- **The syndrome of the cubic code** for `X` errors: the generator `G^Z` at the elementary cube
with the upper corner `c` acts on the first qubit at `c` and `c - e_j`, on the second qubit at `c`
and `c - 1 + e_j` (Bravyi–Haah, arXiv:1112.3252, Fig. 1). -/
def H : (Q L → F2) →ₗ[F2] (V L → F2) where
  toFun y c := y (0, c) + ∑ j, y (0, c - ee j) + y (1, c) + ∑ j, y (1, c - 1 + ee j)
  map_add' y y' := by
    funext c
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' r y := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]

/-- The `X` generator `G^X` at the elementary cube with the lower corner `n`: the first qubit at
the corners `n + δ` with an even number of ones in `δ` (the monomials of `1 + x y + y z + z x`),
the second qubit at those with at most one (the monomials of `1 + x + y + z`). -/
noncomputable def stab (n : V L) : Q L → F2 := Y n (g3, f3)

/-- The `X` stabilizers. -/
noncomputable def S : Submodule F2 (Q L → F2) := Submodule.span F2 (Set.range stab)

theorem Y_sub {a : V L} {u : B} (hu : ∀ m, u.coeff m ≠ 0 → ∀ j, m j + 2 ≤ L)
    {n d : Fin 3 →₀ ℕ} (hn : ∀ j, n j < L) (hd : ∀ j, d j ≤ 1) :
    u.coeff (rel a (a + toV n - toV d)) = (MvPolynomial.monomial d 1 * u).coeff n := by
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs with hdn
  · rw [one_mul]
    congr 1
    ext j
    have hj : d j ≤ n j := hdn j
    rw [rel_apply]
    simp only [toV, Pi.add_apply, Pi.sub_apply, Finsupp.coe_tsub]
    have e : a j + (n j : ZMod L) - d j - a j = ((n j - d j : ℕ) : ZMod L) := by
      rw [Nat.cast_sub hj]; ring
    rw [e, ZMod.val_cast_of_lt (by have := hn j; omega)]
  · obtain ⟨j, hj⟩ : ∃ j, n j < d j := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      exact hdn hc
    have hd1 : d j = 1 := by have := hd j; omega
    have hn0 : n j = 0 := by omega
    by_contra hne
    have h1 := hu _ hne j
    rw [rel_apply] at h1
    have e : (a + toV n - toV d - a : V L) j = -1 := by
      simp [toV, hd1, hn0]
    rw [e] at h1
    have := Toric.val_neg_one_add_one (L := L)
    omega


omit [NeZero L] in
theorem Y0 (a : V L) (u w : B) (c : V L) : Y a (u, w) (0, c) = u.coeff (rel a c) := by
  simp [Y_apply]

omit [NeZero L] in
theorem Y1 (a : V L) (u w : B) (c : V L) : Y a (u, w) (1, c) = w.coeff (rel a c) := by
  simp [Y_apply]

omit [NeZero L] in
theorem ee_eq (j : Fin 3) : (ee j : V L) = toV (Finsupp.single j 1) := by
  funext t
  simp only [ee, toV, Pi.single_apply, Finsupp.single_apply, eq_comm (a := j)]
  split_ifs <;> simp

omit [NeZero L] in
theorem toV_add (m m' : Fin 3 →₀ ℕ) : (toV (m + m') : V L) = toV m + toV m' := by
  funext t
  simp [toV]

omit [NeZero L] in
theorem one_eq : (1 : V L) = ee 0 + ee 1 + ee 2 := by
  funext t
  fin_cases t <;> simp [ee]

theorem X_eq (j : Fin 3) : (MvPolynomial.X j : B) = MvPolynomial.monomial (Finsupp.single j 1) 1 :=
  rfl

theorem XX_eq (i j : Fin 3) : (MvPolynomial.X i * MvPolynomial.X j : B) =
    MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [X_eq, X_eq, MvPolynomial.monomial_mul_monomial, one_mul]

/-- **The syndrome is the polynomial `f u + g w`.** -/
theorem H_Y {a : V L} {u w : B} (hu : ∀ m, u.coeff m ≠ 0 → ∀ j, m j + 2 ≤ L)
    (hw : ∀ m, w.coeff m ≠ 0 → ∀ j, m j + 2 ≤ L) {n : Fin 3 →₀ ℕ} (hn : ∀ j, n j < L) :
    H (Y a (u, w)) (a + toV n) = (f3 * u + g3 * w).coeff n := by
  have hs1 : ∀ j, ∀ t, (Finsupp.single j 1 : Fin 3 →₀ ℕ) t ≤ 1 := fun j t => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  have hs2 : ∀ i j, ∀ t, (Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) t ≤ 1 ∨ i = j :=
    fun i j t => by
      by_cases hij : i = j
      · exact Or.inr hij
      · left
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
  have hd2 : ∀ i j, i ≠ j → ∀ t, (Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) t ≤ 1 :=
    fun i j hij t => (hs2 i j t).resolve_right hij
  have e1 : ∀ j, a + toV n - ee j = a + toV n - toV (Finsupp.single j 1) := fun j => by rw [ee_eq]
  have e2 : ∀ i j k : Fin 3, ee i + ee j + ee k = (1 : V L) →
      a + toV n - 1 + ee i = a + toV n - toV (Finsupp.single j 1 + Finsupp.single k 1) :=
    fun i j k h => by rw [toV_add, ← ee_eq, ← ee_eq, ← h]; abel
  have h1 := (one_eq (L := L)).symm
  have y1 : ∀ j, u.coeff (rel a (a + toV n - toV (Finsupp.single j 1))) =
      (MvPolynomial.monomial (Finsupp.single j 1) 1 * u).coeff n := fun j => Y_sub hu hn (hs1 j)
  have y2 : ∀ i j, i ≠ j →
      w.coeff (rel a (a + toV n - toV (Finsupp.single i 1 + Finsupp.single j 1))) =
      (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 * w).coeff n :=
    fun i j hij => Y_sub hw hn (hd2 i j hij)
  simp only [H, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Y0, Y1, e1,
    e2 0 1 2 h1, e2 1 0 2 (by rw [← h1]; abel), e2 2 0 1 (by rw [← h1]; abel), rel_add_toV hn]
  rw [y1 0, y1 1, y1 2, y2 1 2 (by decide), y2 0 2 (by decide), y2 0 1 (by decide)]
  simp only [f3, g3, add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    X_eq, MvPolynomial.monomial_mul_monomial, mul_one]
  ring


theorem g3_small {n : Fin 3 →₀ ℕ} (h : g3.coeff n ≠ 0) (j : Fin 3) : n j ≤ 1 := by
  rw [g3_coeff] at h
  split_ifs at h with hc
  · exact hc.1 j
  · exact absurd rfl h

theorem f3_small {n : Fin 3 →₀ ℕ} (h : f3.coeff n ≠ 0) (j : Fin 3) : n j ≤ 1 := by
  rw [f3_coeff] at h
  split_ifs at h with hc
  · exact hc.1 j
  · exact absurd rfl h

theorem coeff_shift {p : B} (hp : ∀ n, p.coeff n ≠ 0 → ∀ j, n j ≤ 1) {a : V L}
    {m : Fin 3 →₀ ℕ} (hm : ∀ j, m j + 2 ≤ L) (v : V L) :
    (p * MvPolynomial.monomial m 1).coeff (rel a v) = p.coeff (rel (a + toV m) v) := by
  rw [MvPolynomial.coeff_mul_monomial']
  split_ifs with hle
  · rw [mul_one]
    congr 1
    ext j
    have hj : m j ≤ rel a v j := hle j
    rw [rel_apply, Finsupp.coe_tsub, Pi.sub_apply, rel_apply]
    rw [rel_apply] at hj
    have e : (v - (a + toV m) : V L) j = (((v - a) j).val - m j : ℕ) := by
      rw [Nat.cast_sub hj, ZMod.natCast_zmod_val]
      simp only [toV, Pi.sub_apply, Pi.add_apply]
      ring
    rw [e, ZMod.val_cast_of_lt (by have := ZMod.val_lt ((v - a) j); omega)]
  · obtain ⟨j, hj⟩ : ∃ j, rel a v j < m j := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      exact hle hc
    by_contra hne
    have h1 := hp _ (Ne.symm hne) j
    rw [rel_apply] at h1 hj
    have hmL := hm j
    have e : (v - (a + toV m) : V L) j = ((L + ((v - a) j).val - m j : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val]
      simp only [toV, Pi.sub_apply, Pi.add_apply]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)] at h1
    omega

/-- **The stabilizer `(g r, f r)` of a monomial `r` is a generator.** -/
theorem Y_shift {a : V L} {m : Fin 3 →₀ ℕ} (hm : ∀ j, m j + 2 ≤ L) :
    Y a (g3 * MvPolynomial.monomial m 1, f3 * MvPolynomial.monomial m 1) = stab (a + toV m) := by
  funext i
  rw [stab, Y_apply, Y_apply]
  by_cases h : i.1 = 0
  · simp only [h, ↓reduceIte]
    exact coeff_shift (fun n hn => g3_small hn) hm i.2
  · simp only [h, ↓reduceIte]
    exact coeff_shift (fun n hn => f3_small hn) hm i.2

/-- **Every `(g r, f r)` is a stabilizer.** -/
theorem Y_mem {a : V L} {r : B} (hr : ∀ n, r.coeff n ≠ 0 → ∀ j, n j + 2 ≤ L) :
    Y a (g3 * r, f3 * r) ∈ S := by
  have e : ((g3 * r, f3 * r) : B × B) = ∑ n ∈ r.support,
      r.coeff n • (g3 * MvPolynomial.monomial n 1, f3 * MvPolynomial.monomial n 1) := by
    conv_lhs => rw [r.as_sum]
    ext1
    · simp only [Finset.mul_sum, Prod.fst_sum, Prod.smul_fst]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_smul_comm, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · simp only [Finset.mul_sum, Prod.snd_sum, Prod.smul_snd]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_smul_comm, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun n hn => ?_
  rw [map_smul, Y_shift (hr n (MvPolynomial.mem_support_iff.1 hn))]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)


theorem rel_inj {a v v' : V L} (h : rel a v = rel a v') : v = v' := by
  rw [← add_toV_rel a v, h, add_toV_rel]

/-- The polynomial of a function on the sites, read from the corner `a`. -/
noncomputable def preC (a : V L) (c : V L → F2) : B :=
  ∑ v, MvPolynomial.monomial (rel a v) (c v)

theorem coeff_preC (a : V L) (c : V L → F2) (n : Fin 3 →₀ ℕ) :
    (preC a c).coeff n = ∑ v, if rel a v = n then c v else 0 := by
  rw [preC, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [MvPolynomial.coeff_monomial]

theorem coeff_preC_rel (a : V L) (c : V L → F2) (w : V L) : (preC a c).coeff (rel a w) = c w := by
  rw [coeff_preC, Finset.sum_eq_single w]
  · simp
  · intro b _ hb
    have : rel a b ≠ rel a w := fun h => hb (rel_inj h)
    simp [this]
  · simp

/-- The pair of polynomials of an error. -/
noncomputable def pre (a : V L) (y : Q L → F2) : B × B :=
  (preC a fun v => y (0, v), preC a fun v => y (1, v))

theorem Y_pre (a : V L) (y : Q L → F2) : Y a (pre a y) = y := by
  funext i
  obtain ⟨q, w⟩ := i
  rw [Y_apply]
  fin_cases q
  · simp [pre, coeff_preC_rel]
  · simp [pre, coeff_preC_rel]

/-- An error in a box: its polynomials are in the box. -/
theorem preC_box {a : V L} {ℓ : Fin 3 → ℕ} (hℓ : ∀ j, ℓ j < L) {c : V L → F2}
    (hc : ∀ v, c v ≠ 0 → ∀ j, ∃ k ≤ ℓ j, v j = a j + k) {n : Fin 3 →₀ ℕ}
    (hn : (preC a c).coeff n ≠ 0) (j : Fin 3) : n j ≤ ℓ j := by
  rw [coeff_preC] at hn
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  split_ifs at hv with hvn
  · subst hvn
    obtain ⟨k, hk, hvk⟩ := hc v hv j
    rw [rel_apply, Pi.sub_apply, hvk, add_sub_cancel_left,
      ZMod.val_cast_of_lt (by have := hℓ j; omega)]
    exact hk
  · exact absurd rfl hv

theorem degreeOf_le_of {u : B} {ℓ : Fin 3 → ℕ} (hu : ∀ n, u.coeff n ≠ 0 → ∀ j, n j ≤ ℓ j)
    (j : Fin 3) : MvPolynomial.degreeOf j u ≤ ℓ j :=
  MvPolynomial.degreeOf_le_iff.2 fun n hn => hu n (MvPolynomial.mem_support_iff.1 hn) j

theorem coeff_syn_eq_zero {u w : B} {ℓ : Fin 3 → ℕ} (hu : ∀ n, u.coeff n ≠ 0 → ∀ j, n j ≤ ℓ j)
    (hw : ∀ n, w.coeff n ≠ 0 → ∀ j, n j ≤ ℓ j) {n : Fin 3 →₀ ℕ} {j : Fin 3}
    (hj : ℓ j + 1 < n j) : (f3 * u + g3 * w).coeff n = 0 := by
  by_contra hne
  have h1 := MvPolynomial.monomial_le_degreeOf j (MvPolynomial.mem_support_iff.2 hne)
  have h2 := MvPolynomial.degreeOf_add_le j (f3 * u) (g3 * w)
  have h3 := MvPolynomial.degreeOf_mul_le j f3 u
  have h4 := MvPolynomial.degreeOf_mul_le j g3 w
  have h5 : MvPolynomial.degreeOf j f3 ≤ 1 :=
    MvPolynomial.degreeOf_le_iff.2 fun m hm => f3_small (MvPolynomial.mem_support_iff.1 hm) j
  have h6 : MvPolynomial.degreeOf j g3 ≤ 1 :=
    MvPolynomial.degreeOf_le_iff.2 fun m hm => g3_small (MvPolynomial.mem_support_iff.1 hm) j
  have h7 := degreeOf_le_of hu j
  have h8 := degreeOf_le_of hw j
  have := le_max_iff.1 (h1.trans h2)
  omega

/-- **Cleaning an error in the direction `0`.** An error in the box with the corner `a` and the
sides `ℓ`, whose syndrome lies in the cubes `a 0 + k` with `lo ≤ k ≤ hi` in the direction `0`, is
moved by a stabilizer into the layers `lo - 1 ≤ k ≤ hi` of the box. -/
theorem shrink0 {a : V L} {ℓ : Fin 3 → ℕ} (hℓ : ∀ j, ℓ j + 2 ≤ L) {y : Q L → F2}
    (hy : ∀ i, y i ≠ 0 → ∀ j, ∃ k ≤ ℓ j, i.2 j = a j + k) {lo hi : ℕ} (hhi : hi < L)
    (hs : ∀ c, H y c ≠ 0 → ∃ k, lo ≤ k ∧ k ≤ hi ∧ c 0 = a 0 + k) :
    ∃ g ∈ (S : Submodule F2 (Q L → F2)), ∀ i : Q L, (y + g) i ≠ 0 →
      (∀ j, ∃ k ≤ ℓ j, i.2 j = a j + k) ∧
      ∃ k, lo - 1 ≤ k ∧ k ≤ hi ∧ i.2 0 = a 0 + k := by
  have hℓ' : ∀ j, ℓ j < L := fun j => by have := hℓ j; omega
  set u := preC a fun v => y (0, v) with hu_def
  set w := preC a fun v => y (1, v) with hw_def
  have hu : ∀ n, u.coeff n ≠ 0 → ∀ j, n j ≤ ℓ j := fun n hn =>
    preC_box hℓ' (fun v hv => hy _ hv) hn
  have hw : ∀ n, w.coeff n ≠ 0 → ∀ j, n j ≤ ℓ j := fun n hn =>
    preC_box hℓ' (fun v hv => hy _ hv) hn
  have hu2 : ∀ n, u.coeff n ≠ 0 → ∀ j, n j + 2 ≤ L := fun n hn j =>
    (Nat.add_le_add_right (hu n hn j) 2).trans (hℓ j)
  have hw2 : ∀ n, w.coeff n ≠ 0 → ∀ j, n j + 2 ≤ L := fun n hn j =>
    (Nat.add_le_add_right (hw n hn j) 2).trans (hℓ j)
  have hbox : ∀ {p : B}, (∀ n, p.coeff n ≠ 0 → ∀ j, n j ≤ ℓ j) → Box (ℓ 1) (ℓ 2) 0 (ℓ 0) p :=
    fun {p} hp n hn => ⟨Nat.zero_le _, hp n hn 0, hp n hn 1, hp n hn 2⟩
  have hsyn : ∀ n, (n 0 < lo ∨ hi < n 0) → (f3 * u + g3 * w).coeff n = 0 := by
    intro n hn
    by_cases hL : ∀ j, n j < L
    · have e := H_Y (a := a) hu2 hw2 hL
      have hpre : ((u, w) : B × B) = pre a y := rfl
      rw [hpre, Y_pre] at e
      rw [← e]
      by_contra hne
      obtain ⟨k, hk1, hk2, hk⟩ := hs _ hne
      have hk' : ((n 0 : ℕ) : ZMod L) = (k : ℕ) := by
        simpa [toV] using hk
      have := congrArg ZMod.val hk'
      rw [ZMod.val_cast_of_lt (hL 0), ZMod.val_cast_of_lt (by omega)] at this
      omega
    · simp only [not_forall, not_lt] at hL
      obtain ⟨j, hj⟩ := hL
      exact coeff_syn_eq_zero hu hw (j := j) (by have := hℓ j; omega)
  obtain ⟨r, hr, hu1, hw1, hu3, hw3⟩ := clean3 (hbox hu) (hbox hw) hsyn
  have hr2 : ∀ n, r.coeff n ≠ 0 → ∀ j, n j + 2 ≤ L := fun n hn j => by
    obtain ⟨-, h0, h1, h2⟩ := hr n hn
    have := hℓ j
    rcases Fin.eq_zero_or_one_or_two j with rfl | rfl | rfl <;> omega
  refine ⟨Y a (g3 * r, f3 * r), Y_mem hr2, fun i hne0 => ?_⟩
  have e : y + Y a (g3 * r, f3 * r) = Y a (u + g3 * r, w + f3 * r) := by
    conv_lhs => rw [← Y_pre a y]
    rw [← map_add]
    rfl
  rw [e, Y_apply] at hne0
  have key : ∀ {p : B}, Box (ℓ 1) (ℓ 2) 0 (ℓ 0) p → Box (ℓ 1) (ℓ 2) (lo - 1) hi p →
      p.coeff (rel a i.2) ≠ 0 → (∀ j, ∃ k ≤ ℓ j, i.2 j = a j + k) ∧
        ∃ k, lo - 1 ≤ k ∧ k ≤ hi ∧ i.2 0 = a 0 + k := fun {p} hp hp' hne => by
    have hv := add_toV_rel a i.2
    obtain ⟨-, h0, h1, h2⟩ := hp _ hne
    obtain ⟨h3, h4, -, -⟩ := hp' _ hne
    refine ⟨fun j => ⟨rel a i.2 j, ?_, (congrFun hv j).symm⟩, rel a i.2 0, h3, h4,
      (congrFun hv 0).symm⟩
    rcases Fin.eq_zero_or_one_or_two j with rfl | rfl | rfl <;> assumption
  by_cases h : i.1 = 0
  · simp only [h, ↓reduceIte] at hne0
    exact key hu1 hu3 hne0
  · simp only [h, ↓reduceIte] at hne0
    exact key hw1 hw3 hne0


/-! ### The symmetry of the code under permutations of the axes -/

/-- Permuting the axes of an error. -/
def perm (π : Equiv.Perm (Fin 3)) : (Q L → F2) →ₗ[F2] (Q L → F2) :=
  LinearMap.funLeft F2 F2 fun i => (i.1, i.2 ∘ π)

omit [NeZero L] in
theorem perm_apply (π : Equiv.Perm (Fin 3)) (y : Q L → F2) (i : Q L) :
    perm π y i = y (i.1, i.2 ∘ π) := rfl

omit [NeZero L] in
theorem ee_comp (π : Equiv.Perm (Fin 3)) (j : Fin 3) : (ee j : V L) ∘ π = ee (π.symm j) := by
  funext t
  simp only [ee, Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]

omit [NeZero L] in
theorem H_perm (π : Equiv.Perm (Fin 3)) (y : Q L → F2) (c : V L) :
    H (perm π y) c = H y (c ∘ π) := by
  simp only [H, LinearMap.coe_mk, AddHom.coe_mk, perm_apply]
  have e1 : ∀ j, (c - ee j) ∘ π = c ∘ π - ee (π.symm j) := fun j => by
    rw [← ee_comp]; rfl
  have e2 : ∀ j, (c - 1 + ee j) ∘ π = c ∘ π - 1 + ee (π.symm j) := fun j => by
    rw [← ee_comp]; rfl
  simp only [e1, e2]
  rw [Equiv.sum_comp π.symm (fun j => y (0, c ∘ π - ee j)),
    Equiv.sum_comp π.symm (fun j => y (1, c ∘ π - 1 + ee j))]

theorem coeff_perm_eq {p : B} (hp : p = g3 ∨ p = f3) (π : Equiv.Perm (Fin 3))
    {m m' : Fin 3 →₀ ℕ} (h : ∀ j, m j = m' (π j)) : p.coeff m = p.coeff m' := by
  have hs : ∑ j, m j = ∑ j, m' j := by
    simp only [h]
    exact Equiv.sum_comp π m'
  have hb : (∀ j, m j ≤ 1) ↔ (∀ j, m' j ≤ 1) := ⟨fun H j => by
    have := H (π.symm j); rwa [h, Equiv.apply_symm_apply] at this, fun H j => by rw [h]; exact H _⟩
  rcases hp with rfl | rfl
  · rw [g3_coeff, g3_coeff]; simp only [hs, hb]
  · rw [f3_coeff, f3_coeff]; simp only [hs, hb]

omit [NeZero L] in
theorem stab_perm (π : Equiv.Perm (Fin 3)) (n : V L) : perm π (stab n) = stab (n ∘ π.symm) := by
  funext i
  rw [perm_apply, stab, stab, Y_apply, Y_apply]
  have h : ∀ j, rel n (i.2 ∘ π) j = rel (n ∘ π.symm) i.2 (π j) := fun j => by
    simp [rel_apply]
  split_ifs
  · exact coeff_perm_eq (Or.inl rfl) π h
  · exact coeff_perm_eq (Or.inr rfl) π h

omit [NeZero L] in
theorem perm_mem (π : Equiv.Perm (Fin 3)) {y : Q L → F2} (hy : y ∈ S) : perm π y ∈ S := by
  have : (S : Submodule F2 (Q L → F2)) ≤ S.comap (perm π) := Submodule.span_le.2 (by
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n ∘ π.symm, (stab_perm π n).symm⟩)
  exact this hy

omit [NeZero L] in
theorem perm_swap_swap (d : Fin 3) (y : Q L → F2) :
    perm (Equiv.swap 0 d) (perm (Equiv.swap 0 d) y) = y := by
  funext i
  simp only [perm_apply]
  have : (i.2 ∘ Equiv.swap 0 d) ∘ Equiv.swap 0 d = i.2 := by
    funext t
    simp [Function.comp_apply, Equiv.swap_apply_self]
  rw [this]

/-- **Cleaning an error in any direction.** -/
theorem shrink (d : Fin 3) {a : V L} {ℓ : Fin 3 → ℕ} (hℓ : ∀ j, ℓ j + 2 ≤ L) {y : Q L → F2}
    (hy : ∀ i : Q L, y i ≠ 0 → ∀ j, ∃ k ≤ ℓ j, i.2 j = a j + k) {lo hi : ℕ} (hhi : hi < L)
    (hs : ∀ c, H y c ≠ 0 → ∃ k, lo ≤ k ∧ k ≤ hi ∧ c d = a d + k) :
    ∃ g ∈ (S : Submodule F2 (Q L → F2)), ∀ i : Q L, (y + g) i ≠ 0 →
      (∀ j, ∃ k ≤ ℓ j, i.2 j = a j + k) ∧ ∃ k, lo - 1 ≤ k ∧ k ≤ hi ∧ i.2 d = a d + k := by
  set π := Equiv.swap 0 d with hπ
  have hππ : ∀ j, π (π j) = j := fun j => Equiv.swap_apply_self _ _ _
  obtain ⟨g, hg, hsupp⟩ := shrink0 (a := a ∘ π) (ℓ := ℓ ∘ π) (y := perm π y)
    (fun j => hℓ _) (fun i hi j => by
      obtain ⟨k, hk, e⟩ := hy _ hi (π j)
      exact ⟨k, hk, by simpa [hππ] using e⟩) hhi (fun c hc => by
      rw [H_perm] at hc
      obtain ⟨k, hk1, hk2, e⟩ := hs _ hc
      refine ⟨k, hk1, hk2, ?_⟩
      simpa [hπ] using e)
  refine ⟨perm π g, perm_mem π hg, fun i hi => ?_⟩
  have e : y + perm π g = perm π (perm π y + g) := by
    rw [map_add, hπ, perm_swap_swap]
  rw [e, perm_apply] at hi
  obtain ⟨h1, k, hk1, hk2, hk⟩ := hsupp _ hi
  refine ⟨fun j => ?_, k, hk1, hk2, by simpa [hπ] using hk⟩
  obtain ⟨k', hk', e'⟩ := h1 (π j)
  refine ⟨k', by simpa [hππ] using hk', ?_⟩
  simpa [hππ] using e'


/-! ### The stabilizers have no syndrome -/

/-- The exponent `(1, 1, 1)`. -/
noncomputable def one3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm 1

omit [NeZero L] in
theorem toV_one3 : (toV one3 : V L) = 1 := by
  funext j
  simp [toV, one3]

omit [NeZero L] in
theorem small_shift {p : B} (hp : ∀ n, p.coeff n ≠ 0 → ∀ j, n j ≤ 1) (hL : 4 ≤ L) :
    ∀ n, (p * MvPolynomial.monomial one3 1).coeff n ≠ 0 → ∀ j, n j + 2 ≤ L := by
  intro n hn j
  rw [MvPolynomial.coeff_mul_monomial'] at hn
  split_ifs at hn with hle
  · rw [mul_one] at hn
    have h1 := hp _ hn j
    simp only [Finsupp.coe_tsub, Pi.sub_apply, one3, Finsupp.equivFunOnFinite_symm_apply_apply,
      Pi.one_apply] at h1
    omega
  · exact absurd rfl hn

theorem H_stab (hL : 4 ≤ L) (n : V L) : H (stab n) = 0 := by
  have hm : ∀ j, one3 j + 2 ≤ L := fun j => by
    simp only [one3, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.one_apply]; omega
  have e := Y_shift (a := n - toV one3) hm
  rw [sub_add_cancel] at e
  rw [← e]
  funext c
  rw [← add_toV_rel (n - toV one3) c, H_Y (small_shift (fun _ h => g3_small h) hL)
    (small_shift (fun _ h => f3_small h) hL) (rel_lt _ _)]
  have : f3 * (g3 * MvPolynomial.monomial one3 1) + g3 * (f3 * MvPolynomial.monomial one3 1) =
      0 := by linear_combination (f3 * g3 * MvPolynomial.monomial one3 1) * (CharTwo.two_eq_zero :
          (2 : B) = 0)
  rw [this]
  rfl

theorem H_S (hL : 4 ≤ L) {s : Q L → F2} (hs : s ∈ S) : H s = 0 := by
  have : (S : Submodule F2 (Q L → F2)) ≤ LinearMap.ker H := Submodule.span_le.2 (by
    rintro _ ⟨n, rfl⟩
    exact H_stab hL n)
  exact this hs


/-! ### Topological order -/

omit [NeZero L] in
theorem near_sub_ee (c : V L) (t j : Fin 3) :
    (c - ee t : V L) j = c j ∨ (c - ee t : V L) j = c j - 1 := by
  by_cases h : j = t
  · subst h; right; simp [ee]
  · left; simp [ee, h]

omit [NeZero L] in
theorem near_add_ee (c : V L) (t j : Fin 3) :
    (c - 1 + ee t : V L) j = c j ∨ (c - 1 + ee t : V L) j = c j - 1 := by
  by_cases h : j = t
  · subst h; left; simp [ee]
  · right; simp [ee, h]

omit [NeZero L] in
/-- A generator acts only on the corners of its cube. -/
theorem H_ne {y : Q L → F2} {c : V L} (h : H y c ≠ 0) :
    ∃ i : Q L, y i ≠ 0 ∧ ∀ j, i.2 j = c j ∨ i.2 j = c j - 1 := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have hz : ∀ i : Q L, (∀ j, i.2 j = c j ∨ i.2 j = c j - 1) → y i = 0 := fun i hi => by
    by_contra h0
    exact hc i h0 hi
  apply h
  simp only [H, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hz (0, c) (fun j => Or.inl rfl), hz (1, c) (fun j => Or.inl rfl),
    Finset.sum_eq_zero fun t _ => hz (0, c - ee t) (near_sub_ee c t),
    Finset.sum_eq_zero fun t _ => hz (1, c - 1 + ee t) (near_add_ee c t)]
  simp

omit [NeZero L] in
/-- The box with the corner `a` and the sides `ℓ`, cut in the direction `d` to the layers
`lo - 1, …, hi`, as a box. -/
theorem box_update {a v : V L} {ℓ : Fin 3 → ℕ} {d : Fin 3} {lo hi : ℕ} (hℓ : ℓ d < L)
    (hhi : hi < L) (hv : ∀ j, ∃ k ≤ ℓ j, v j = a j + k)
    (hd : ∃ k, lo - 1 ≤ k ∧ k ≤ hi ∧ v d = a d + k) :
    ∀ j, ∃ k ≤ Function.update ℓ d (min hi (ℓ d) - (lo - 1)) j,
      v j = Function.update a d (a d + ((lo - 1 : ℕ) : ZMod L)) j + k := by
  intro j
  by_cases hj : j = d
  · subst hj
    obtain ⟨k1, hk1, e1⟩ := hv j
    obtain ⟨k2, hk2, hk2', e2⟩ := hd
    have : k1 = k2 := by
      have := congrArg (fun z => (z - a j).val) (e1.symm.trans e2)
      simp only [add_sub_cancel_left] at this
      rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
    subst this
    refine ⟨k1 - (lo - 1), by simp only [Function.update_self]; omega, ?_⟩
    rw [Function.update_self, e1, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hk2]
  · simp only [Function.update_of_ne hj]
    exact hv j

/-- **Condition (1) of the topological order.** -/
theorem tqo_one {Lt : ℕ} (hL : Lt + 2 ≤ L) {a : V L} {y : Q L → F2}
    (hy : ∀ i : Q L, y i ≠ 0 → ∀ j, ∃ k ≤ Lt, i.2 j = a j + k) (h0 : H y = 0) : y ∈ S := by
  obtain ⟨g, hg, hsupp⟩ := shrink 0 (ℓ := fun _ => Lt) (lo := Lt + 2) (hi := 0) (fun _ => hL) hy
    (by omega) (fun c hc => absurd (congrFun h0 c) hc)
  have : y + g = 0 := by
    funext i
    by_contra hne
    obtain ⟨-, k, hk1, hk2, -⟩ := hsupp i hne
    omega
  rw [eq_neg_of_add_eq_zero_left this]
  exact S.neg_mem hg


/-- **Condition (2) of the topological order**: an error in a cube of side `Lt` with a nonzero
syndrome is equivalent to an error in the `1`-neighborhood of the smallest box enclosing the
syndrome. -/
theorem tqo_two {Lt : ℕ} (hLt : 2 ≤ Lt) (hL3 : 3 * Lt ≤ L) {a : V L} {y : Q L → F2}
    (hy : ∀ i : Q L, y i ≠ 0 → ∀ j, ∃ k ≤ Lt, i.2 j = a j + k) (h0 : H y ≠ 0) :
    ∃ g ∈ (S : Submodule F2 (Q L → F2)), ∀ i : Q L, (y + g) i ≠ 0 →
      i.2 ∈ boxHull Lt ((fun c => c - 1) '' {c | H y c ≠ 0}) := by
  classical
  have hL1 : Lt + 2 ≤ L := by omega
  have hL2 : 2 * Lt + 1 < L := by omega
  have hL4 : 4 ≤ L := by omega
  set D := univ.filter (H y · ≠ 0) with hDdef
  have hmemD : ∀ {c}, c ∈ D ↔ H y c ≠ 0 := by simp [hDdef]
  have hD : D.Nonempty := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h0
    exact ⟨c, hmemD.2 hc⟩
  set rv : V L → Fin 3 → ℕ := fun c j => ((c - a) j).val with hrv
  have hnear : ∀ c ∈ D, ∀ j, rv c j ≤ Lt + 1 := fun c hc j => by
    obtain ⟨i, hi, hij⟩ := H_ne (hmemD.1 hc)
    obtain ⟨k, hk, e⟩ := hy i hi j
    simp only [hrv, Pi.sub_apply]
    rcases hij j with h | h
    · rw [← h, e, add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]; omega
    · have : c j = a j + ((k + 1 : ℕ) : ZMod L) := by push_cast; linear_combination e - h
      rw [this, add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      omega
  have hrv_eq : ∀ c j, c j = a j + (rv c j : ZMod L) := fun c j => Toric.eq_add_val (c j) (a j)
  set lo : Fin 3 → ℕ := fun j => D.inf' hD (rv · j) with hlo_def
  set hi : Fin 3 → ℕ := fun j => D.sup' hD (rv · j) with hhi_def
  have hlo : ∀ c ∈ D, ∀ j, lo j ≤ rv c j := fun c hc j => Finset.inf'_le _ hc
  have hhi : ∀ c ∈ D, ∀ j, rv c j ≤ hi j := fun c hc j => Finset.le_sup' (rv · j) hc
  have hhiL : ∀ j, hi j ≤ Lt + 1 := fun j => Finset.sup'_le _ _ fun c hc => hnear c hc j
  have hlohi : ∀ j, lo j ≤ hi j := fun j => by
    obtain ⟨c, hc⟩ := hD
    exact (hlo c hc j).trans (hhi c hc j)
  have hsyn : ∀ (y' : Q L → F2), H y' = H y → ∀ (b : V L) (j : Fin 3), b j = a j →
      ∀ c, H y' c ≠ 0 → ∃ k, lo j ≤ k ∧ k ≤ hi j ∧ c j = b j + k := by
    intro y' hy' b j hb c hc
    rw [hy'] at hc
    exact ⟨rv c j, hlo c (hmemD.2 hc) j, hhi c (hmemD.2 hc) j, by rw [hb]; exact hrv_eq c j⟩
  have hHg : ∀ {y' g : Q L → F2}, g ∈ S → H (y' + g) = H y' := fun {y' g} hg => by
    rw [map_add, H_S hL4 hg, add_zero]
  -- cleaning in the direction 0
  obtain ⟨g0, hg0, hs0⟩ := shrink 0 (a := a) (ℓ := fun _ => Lt) (fun _ => hL1) hy
    (lo := lo 0) (hi := hi 0) (by have := hhiL 0; omega) (hsyn y rfl a 0 rfl)
  set a1 := Function.update a 0 (a 0 + ((lo 0 - 1 : ℕ) : ZMod L)) with ha1
  set ℓ1 := Function.update (fun _ : Fin 3 => Lt) 0 (min (hi 0) Lt - (lo 0 - 1)) with hℓ1
  have hℓ1L : ∀ j, ℓ1 j ≤ Lt := fun j => by
    rw [hℓ1]; by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hj]; rfl
  have hy1 : ∀ i : Q L, (y + g0) i ≠ 0 → ∀ j, ∃ k ≤ ℓ1 j, i.2 j = a1 j + k := fun i hi' => by
    obtain ⟨h1, h2⟩ := hs0 i hi'
    exact box_update (by omega) (by have := hhiL 0; omega) h1 h2
  -- cleaning in the direction 1
  obtain ⟨g1, hg1, hs1⟩ := shrink 1 (a := a1) (ℓ := ℓ1) (fun j => by have := hℓ1L j; omega) hy1
    (lo := lo 1) (hi := hi 1) (by have := hhiL 1; omega)
    (hsyn _ (hHg hg0) a1 1 (by rw [ha1, Function.update_of_ne (by decide)]))
  set a2 := Function.update a1 1 (a1 1 + ((lo 1 - 1 : ℕ) : ZMod L)) with ha2
  set ℓ2 := Function.update ℓ1 1 (min (hi 1) (ℓ1 1) - (lo 1 - 1)) with hℓ2
  have hℓ2L : ∀ j, ℓ2 j ≤ Lt := fun j => by
    rw [hℓ2]; by_cases hj : j = 1
    · subst hj; simp only [Function.update_self]; have := hℓ1L 1; omega
    · simp only [Function.update_of_ne hj]; exact hℓ1L j
  have hy2 : ∀ i : Q L, (y + g0 + g1) i ≠ 0 → ∀ j, ∃ k ≤ ℓ2 j, i.2 j = a2 j + k := fun i hi' => by
    obtain ⟨h1, h2⟩ := hs1 i hi'
    exact box_update (by have := hℓ1L 1; omega) (by have := hhiL 1; omega) h1 h2
  -- cleaning in the direction 2
  obtain ⟨g2, hg2, hs2⟩ := shrink 2 (a := a2) (ℓ := ℓ2) (fun j => by have := hℓ2L j; omega) hy2
    (lo := lo 2) (hi := hi 2) (by have := hhiL 2; omega)
    (hsyn _ (by rw [hHg hg1, hHg hg0]) a2 2 (by
      rw [ha2, Function.update_of_ne (by decide), ha1, Function.update_of_ne (by decide)]))
  refine ⟨g0 + g1 + g2, S.add_mem (S.add_mem hg0 hg1) hg2, fun i hi' => ?_⟩
  rw [← add_assoc, ← add_assoc] at hi'
  obtain ⟨hb2, k2, hk2, hk2', e2⟩ := hs2 i hi'
  -- the coordinates of the residual error
  have hcoord : ∀ j, ∃ k, lo j - 1 ≤ k ∧ k ≤ hi j ∧ i.2 j = a j + k := by
    intro j
    rcases Fin.eq_zero_or_one_or_two j with rfl | rfl | rfl
    · obtain ⟨k, hk, e⟩ := hb2 0
      refine ⟨lo 0 - 1 + k, by omega, ?_, ?_⟩
      · simp only [hℓ2, hℓ1, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
          Function.update_self] at hk
        have := hlohi 0
        omega
      · rw [e, ha2, Function.update_of_ne (by decide), ha1, Function.update_self]
        push_cast; ring
    · obtain ⟨k, hk, e⟩ := hb2 1
      refine ⟨lo 1 - 1 + k, by omega, ?_, ?_⟩
      · simp only [hℓ2, Function.update_self] at hk
        have := hlohi 1
        omega
      · rw [e, ha2, Function.update_self, ha1, Function.update_of_ne (by decide)]
        push_cast; ring
    · refine ⟨k2, hk2, hk2', ?_⟩
      rw [e2, ha2, Function.update_of_ne (by decide), ha1, Function.update_of_ne (by decide)]
  intro b ℓb hℓb hbox j
  obtain ⟨k, hk1, hk2, e⟩ := hcoord j
  have hb : ∀ c ∈ D, ∃ n ≤ ℓb j, c j - 1 = b j + n := fun c hc =>
    hbox (c - 1) ⟨c, hmemD.1 hc, rfl⟩ j
  obtain ⟨cmin, hcmin, hcmin'⟩ := Finset.exists_mem_eq_inf' hD (rv · j)
  obtain ⟨cmax, hcmax, hcmax'⟩ := Finset.exists_mem_eq_sup' hD (rv · j)
  have hkL : (i.2 j - a j).val = k := by
    rw [e, add_sub_cancel_left, ZMod.val_cast_of_lt (by have := hhiL j; omega)]
  by_cases hk : lo j ≤ k
  · refine Toric.arc hL2 (hℓb j) (a := a j) (w := cmin j) (v := cmax j) (hnear cmax hcmax j)
      ?_ ?_ (hb cmin hcmin) (hb cmax hcmax)
    · rw [hkL]; change rv cmin j ≤ k; rw [← hcmin']; exact hk
    · rw [hkL]; change k ≤ rv cmax j; rw [← hcmax']; exact hk2
  · obtain ⟨n, hn, en⟩ := hb cmin hcmin
    refine ⟨n, by omega, ?_⟩
    have hcm : rv cmin j = lo j := hcmin'.symm
    have : k + 1 = lo j := by omega
    rw [← en, e, hrv_eq cmin j, hcm, ← this]
    push_cast; ring


/-! ### The threshold of the cubic code -/

variable (L) in
/-- **Haah's cubic code** for `X` errors as a topological stabilizer code in the sense of Bravyi and
Haah (arXiv:1112.3252, Definition 1), with topological order at the scale `L / 3`. The generator
at the elementary cube with the lower corner `c - 1` is `G^Z_c`. -/
noncomputable def cubicData (hL : 6 ≤ L) : TorusData L 3 (Q L) (V L) where
  H := H
  S := S
  loc i := i.2
  pos c := c - 1
  Lt := L / 3
  pos_surjective x := ⟨x + 1, by simp⟩
  H_eq_zero s hs := H_S (by omega) hs
  isVertex i c h := by
    obtain ⟨i', hi', hij⟩ := H_ne h
    have hii : i' = i := by
      by_contra hne
      exact hi' (Pi.single_eq_of_ne hne _)
    subst hii
    intro j
    rcases hij j with h | h
    · right; rw [h, Pi.sub_apply, Pi.one_apply]; ring
    · left; rw [h, Pi.sub_apply, Pi.one_apply]
  three_mul_le := Nat.mul_div_le L 3
  tqo_one a y hy h0 := tqo_one (Lt := L / 3) (by omega) hy h0
  tqo_two a y hy h0 := tqo_two (Lt := L / 3) (by omega) (Nat.mul_div_le L 3) hy h0

/-- **Every `X` error on at most `((L / 3 - 2) / 6) ^ log_6 3` sites of the cubic code is
corrected** by the decoder of Bravyi and Haah: the residual error is a stabilizer. -/
theorem cubic_rpow_lt_card_of_fail (hL : 6 ≤ L) {e y : Q L → F2}
    (h : (torusCode (cubicData L hL)).Decodes e y) (hfail : y ∉ S) :
    ((((L / 3 : ℕ) : ℝ) - 2) / 6) ^ Real.logb 6 3 < #((torusCode (cubicData L hL)).sites e) :=
  torus_rpow_lt_card_of_fail (cubicData L hL) (by change 2 ≤ L / 3; omega) h hfail

open Classical in
/-- **The threshold theorem for the cubic code** under the renormalization group decoder of Bravyi
and Haah: their universal threshold theorem (arXiv:1112.3252, Theorem 2, where the exponent is
`log_10 2`) for the cubic code, here with the exponent `log_6 3`. Under local stochastic noise of
rate `p ≤ 1 / 16384000` on the sites (each site holds two qubits), the decoder fails on `X` errors
with probability at most `L ^ 3 (16384000 p) ^ (((L / 3 - 2) / 6) ^ log_6 3)`, for every `L ≥ 6`.
The source states the topological order of the cubic code with a citation of Haah; here it is proved
(`tqo_one`, `tqo_two`). -/
theorem cubic_prob_fail_le (hL : 6 ≤ L) {w : Finset (LatticeSite L 3) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 < p) (hp : 16384000 * p ≤ 1) :
    ∑ Φ with (torusCode (cubicData L hL)).Fails Φ, w Φ ≤
      (L : ℝ) ^ 3 * (16384000 * p) ^ (((((L / 3 : ℕ) : ℝ) - 2) / 6) ^ Real.logb 6 3) := by
  have hK : (2 : ℝ) ^ (4 * 3 + 5) * 5 ^ 3 = 16384000 := by norm_num
  have h1 := torus_prob_fail_le (cubicData L hL) (by change 2 ≤ L / 3; omega) h hp0
    (by rw [hK]; exact hp)
  rw [hK] at h1
  exact h1

end Cubic

end RGDecoder
