/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.SelfDualBasis
import FTQCLean.Quantum.Code.Concatenation
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.QuditCodeFamilies

/-!
# Prime-power qudit codes: GV bound, `GF(q²)`-linear codes, `GF(p)` distances, concatenation

Leftovers of Chapters 7-9 of Gottesman's book about qudits of prime-power dimension
`q = p ^ m`.

* **The quantum Gilbert-Varshamov bound for `GF(q)`** (Section 7.1, remark after eq. (7.2)): if
  `q ^ k ∑_{j < d} (n choose j) (q² - 1) ^ j ≤ q ^ n`, there is a *true* `[[n, k, ≥ d]]_q`
  stabilizer code, for odd and for even `q`. The averaging argument is done once over any finite
  field (`Symp.exists_isIsotropic_avoiding`), with the transitivity of the symplectic group on
  nonzero vectors.
* **`GF(q²)`-linear codes** (Section 8.3): the additive code over `GF(q²) = GF(q)(α)` of a
  `GF(q)` stabilizer is `GF(q²)`-linear iff the stabilizer is true and invariant under the
  transversal map `Symp.mulExt` induced by `α`; for `N(α) = α ^ (q + 1) = 1`, which some
  `α ∉ GF(q)` satisfies, that map is symplectic, a transversal Clifford symmetry. For even `q`,
  every additive code isotropic for the trace-alternating product comes from a stabilizer (the
  converse of `EvenFieldStabCode.traceStar_eq_zero_of_mem_additiveCode`).
* **The `GF(p)` distance of the true distance-two code** (Section 8.2.2, eqs. (8.60)-(8.62)):
  it is two when two exponents satisfy a relation `β_j (c e_i) + β_k (c' e_i') = 0` through the
  decomposition basis, for instance when `β_j = β_k`; without such relations it is at least
  three. **Book erratum:** over `GF(25)` an explicit choice gives a true `[[3, 1, 2]]_25` code
  whose `GF(5)` image has distance at least three, contradicting "as a `GF(p)` code, this would
  be a `[[m n, m (n - 2), 2]]_p` code".
* **Minimum-weight logical operators** (p. 133): for the distance-two code with `β_j = β_k` a
  logical operator of minimal `GF(q)` weight has `GF(p)` weight `2 m`, above the `GF(p)`
  distance.
* **Concatenation with `GF(2 ^ k₂)` codes** (Section 9.1.2): a true `[[n₁, k₁, ≥ d₁]]_{2^k₂}`
  code concatenated with any qubit code of dimension `2 ^ k₂` and distance `≥ d₂` (for
  instance an `[[n₂, k₂, ≥ d₂]]` stabilizer code) is an `((n₁ n₂, 2 ^ (k₁ k₂), ≥ d₁ d₂))` qubit
  code.
* **The `q = 5` polynomial `[[5, 1, 3]]_5` code** (Section 8.3.2): Reed-Solomon codes over all
  five points of `GF(5)`, `RS₃^⊥ = RS₂ ≤ RS₃`.
* **The polynomial `[[5, 1, 3]]_7` code is not equivalent to Table 8.1** (Section 8.3.2): no
  permutation of the registers combined with invertible single-register maps of `(x | z)` maps
  one stabilizer onto the other. The invariant is a pair of independent stabilizer elements on
  which all single-register symplectic forms vanish; Table 8.1 has none exactly when
  `t² + t - 1` has no root in `GF(q)`.
* **A nice error basis with a non-Abelian index group** (Section 8.1.3): sixteen monomial
  operators `L_k D_(s,t)` on `ℂ⁴` whose index group is `(ℤ/2)² ⋊ ℤ/4`. The book says such index
  groups occur "for large `q`"; here `q = 4` already suffices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 7.1 (remark after eq. (7.2)), Section 8.1.3 (Definition 8.5 and the remark after it),
Sections 8.2.1-8.2.2 (pp. 132-135), Section 8.3 and 8.3.2 (pp. 135-138), Section 9.1.2
(p. 145).

## Main definitions

* `Symp.mulExt`: multiplication by `α ∈ GF(q²)` on symplectic vectors.
* `EvenFieldStabCode.additiveCode`.
* `FieldDistTwo.pairWord`, `FieldDistTwo.gf25`.
* `FieldStabCode.polynomialFive`.
* `Symp.localForm`, `Symp.localMap`, `Symp.HasLocalIsotropicPair`, `Symp.LocallyEquivalent`.
* `NonAbelianNiceBasis.basis`.

## Main statements

* `Symp.exists_isIsotropic_avoiding`, `Symp.exists_isIsotropic_of_gilbertVarshamov`,
  `FieldStabCode.exists_isTrue_distGE_of_gilbertVarshamov`,
  `FieldStabCode.exists_hasParams_of_gilbertVarshamov`,
  `EvenFieldStabCode.exists_isTrue_distGE_of_gilbertVarshamov`,
  `EvenFieldStabCode.exists_hasParams_of_gilbertVarshamov`: the QGV bound over `GF(q)`.
* `Symp.form_mulExt`, `Symp.exists_pow_card_ne_and_norm_eq_one`,
  `FieldStabCode.smul_mem_additiveCode_iff`, `EvenFieldStabCode.smul_mem_additiveCode_iff`,
  `EvenFieldStabCode.exists_additiveCode_eq`, `EvenFieldStabCode.isTrue_iff_additiveCode`.
* `FieldDistTwo.distance_toQudit_eq_two_of_rel`, `FieldDistTwo.distance_toQudit_eq_two_of_eq`,
  `FieldDistTwo.distGE_three_toQudit`, `FieldDistTwo.exists_distGE_three_toQudit_galoisField`
  (erratum), `FieldDistTwo.exists_minWeight_logical_not_minWeight_toQudit`.
* `EvenFieldStabCode.exists_concat_hasParams`,
  `EvenFieldStabCode.exists_concat_hasParams_stabCode`.
* `FieldStabCode.dual_reedSolomon_three`, `FieldStabCode.numLogicalF_polynomialFive`,
  `FieldStabCode.distance_polynomialFive`, `FieldStabCode.hasParams_codeSpace_polynomialFive`.
* `FiveRegister.not_hasLocalIsotropicPair`, `FieldStabCode.hasLocalIsotropicPair_polynomialCode`,
  `FieldStabCode.not_locallyEquivalent_polynomialCode_fiveRegister`.
* `NonAbelianNiceBasis.exists_mul_ne_mul`.
-/

open Module Finset

/-! ### The quantum Gilbert-Varshamov bound over `GF(q)` (Section 7.1) -/

namespace Symp

variable {K : Type*} [Field K] [Fintype K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Field K] in
/-- The symplectic space of `n` registers over a field with `q` elements has `q ^ (2 n)`
elements. -/
theorem card_eq_pow_field :
    Fintype.card (Symp ι K) = Fintype.card K ^ (2 * Fintype.card ι) := by
  classical
  rw [Fintype.card_fun, Fintype.card_sum, two_mul]

/-- A subspace of a vector space over a field with `q` elements has `q ^ dim` elements. -/
theorem card_submodule_eq_pow {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    (W : Submodule K V) [DecidablePred (· ∈ W)] :
    #(univ.filter fun v : V => v ∈ W) = Fintype.card K ^ finrank K W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K),
    Nat.card_eq_fintype_card]

variable [DecidableEq K]

omit [DecidableEq ι] in
/-- **Counting Pauli operators over `GF(q)`**: on `n` registers of dimension `q` there are
`(n choose j) (q² - 1) ^ j` symplectic vectors of weight `j` (Gottesman, eq. (7.12), p. 111,
for `q`-dimensional registers). -/
theorem card_weight_eq_of_field (j : ℕ) :
    Nat.card {v : Symp ι K // Symp.weight v = j} =
      (Fintype.card ι).choose j * (Fintype.card K ^ 2 - 1) ^ j := by
  classical
  let e : Symp ι K ≃ (ι → K × K) :=
    { toFun := fun v i => (v (Sum.inl i), v (Sum.inr i))
      invFun := fun f => Sum.elim (fun i => (f i).1) (fun i => (f i).2)
      left_inv := fun v => funext fun x => by cases x <;> rfl
      right_inv := fun _ => funext fun _ => rfl }
  have hw : ∀ v : Symp ι K, Symp.weight v = hammingNorm (e v) := fun v => by
    simp only [Symp.weight, Symp.support, hammingNorm]
    congr 1
    ext i
    by_cases h1 : v (Sum.inl i) = 0 <;> simp [e, h1]
  have e' : {v : Symp ι K // Symp.weight v = j} ≃ {y : ι → K × K // hammingNorm y = j} :=
    Equiv.subtypeEquiv e fun v => by rw [hw v]
  rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_subtype, card_hammingNorm_eq,
    Fintype.card_prod, ← sq, mul_comm]

/-- On `n` registers of dimension `q` there are `∑ j < d, (n choose j) (q² - 1) ^ j` symplectic
vectors of weight less than `d`. -/
theorem card_weight_lt_of_field (d : ℕ) :
    #(univ.filter fun v : Symp ι K => Symp.weight v < d) =
      ∑ j ∈ range d, (Fintype.card ι).choose j * (Fintype.card K ^ 2 - 1) ^ j := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Symp.weight) (t := range d)
    (fun v hv => by simpa using hv)]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_weight_eq_of_field (ι := ι) (K := K) j, Nat.card_eq_fintype_card,
    Fintype.card_subtype, filter_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
  omega

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
/-- For every `r ≤ n` there is an isotropic subspace of dimension `r`. -/
theorem exists_isIsotropic_finrank_eq_of_le {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ V : Submodule K (Symp ι K), IsIsotropic V ∧ finrank K V = r := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin r → ι := fun j => e (Fin.castLE hr j)
  have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective hr)
  let u : Fin r → Symp ι K := fun j => Symp.mk 0 (Pi.single (f j) 1)
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc (Sum.inr (f i))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u, Symp.mk_inr] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      simp [Pi.single_eq_of_ne (hf.ne hji).symm]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  refine ⟨Submodule.span K (Set.range u), ?_, ?_⟩
  · rw [IsIsotropic, LinearMap.BilinForm.isTotallyIsotropic_span_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp [u]
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
/-- **The symplectic group is transitive on nonzero vectors**, over every field. -/
theorem exists_symplectic_apply_eq {v w : Symp ι K} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ f : Symp ι K ≃ₗ[K] Symp ι K, (∀ a b, form (f a) (f b) = form a b) ∧ f v = w := by
  classical
  have hnd := form_nondegenerate (ι := ι) (K := K)
  have halt := form_isAlt (ι := ι) (K := K)
  have mkFam : ∀ u : Symp ι K, u ≠ 0 →
      ∃ x : Symp ι K, form.IsSymplecticFamily (fun _ : Unit => x) (fun _ : Unit => u) := by
    intro u hu
    obtain ⟨x, hx⟩ := LinearMap.BilinForm.exists_forall_apply_eq hnd
      (fun _ : Unit => u) (linearIndependent_unique_iff.2 hu) (fun _ => (1 : K))
    exact ⟨x, ⟨fun _ _ => form_self x, fun _ _ => form_self u, fun _ => hx (),
      fun _ _ h => absurd rfl h⟩⟩
  obtain ⟨x, hx⟩ := mkFam v hv
  obtain ⟨y, hy⟩ := mkFam w hw
  obtain ⟨m, x', z', hfv, hcard_v⟩ := hx.exists_extend_basis hnd halt
  obtain ⟨m', y', w', hfw, hcard_w⟩ := hy.exists_extend_basis hnd halt
  have hm : m' = m := by omega
  subst m'
  have hcard : finrank K (Symp ι K) = 2 * Fintype.card (Unit ⊕ Fin m) := by
    simpa [Fintype.card_sum] using hcard_v
  let bv := hfv.basis form_isAlt hcard
  let bw := hfw.basis form_isAlt hcard
  let f : Symp ι K ≃ₗ[K] Symp ι K := bv.equiv bw (Equiv.refl _)
  have hbasis : ∀ i j, form (bw i) (bw j) = form (bv i) (bv j) := by
    rintro (i | i) (j | j)
    · simp [bv, bw, hfv.apply_x_x, hfw.apply_x_x]
    · simp [bv, bw, hfv.apply_x_z form_isAlt, hfw.apply_x_z form_isAlt]
    · simp [bv, bw, hfv.apply_z_x, hfw.apply_z_x]
    · simp [bv, bw, hfv.apply_z_z, hfw.apply_z_z]
  refine ⟨f, fun a b => ?_, ?_⟩
  · rw [← bv.sum_repr a, ← bv.sum_repr b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      f, Module.Basis.equiv_apply, Equiv.refl_apply]
    refine sum_congr rfl fun i _ => congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
    rw [hbasis j i]
  · have hv' : v = bv (Sum.inr (Sum.inl ())) := by simp [bv]
    have hw' : w = bw (Sum.inr (Sum.inl ())) := by simp [bw]
    rw [hv', hw']
    simp [f]

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
/-- A symplectic automorphism maps isotropic subspaces of dimension `r` to isotropic subspaces of
dimension `r`, the dual of the image being the image of the dual. -/
private theorem map_symplectic {f : Symp ι K ≃ₗ[K] Symp ι K}
    (hf : ∀ a b, form (f a) (f b) = form a b) (V : Submodule K (Symp ι K)) :
    (IsIsotropic V → IsIsotropic (V.map f.toLinearMap)) ∧
      (∀ u, u ∈ dual V → f u ∈ dual (V.map f.toLinearMap)) ∧
      (∀ u, f u ∈ V.map f.toLinearMap ↔ u ∈ V) := by
  refine ⟨fun hV => ?_, fun u hu => ?_, fun u => ?_⟩
  · rw [isIsotropic_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hf]
    exact isIsotropic_iff.1 hV a ha b hb
  · rintro _ ⟨a, ha, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap]
    rw [hf]
    exact hu a ha
  · constructor
    · rintro ⟨a, ha, h⟩
      rwa [← f.injective h]
    · exact fun h => ⟨u, h, rfl⟩

omit [DecidableEq K] [DecidableEq ι] in
/-- **The averaging argument of the Gilbert-Varshamov bound**, for any finite field and any set
`E` of nonzero symplectic vectors: if `|E| (q^(n+k) - q^(n-k)) < q^(2n) - 1`, some isotropic
subspace `V` of dimension `n - k` has no vector of `E` in `dual V ∖ V` (Gottesman, proof of
Theorem 7.1, p. 110, for registers of dimension `q`). Each nonzero vector lies in
`dual V ∖ V` for the same number of `V`, by transitivity of the symplectic group. -/
theorem exists_isIsotropic_avoiding {k : ℕ} (hk : k ≤ Fintype.card ι) (E : Finset (Symp ι K))
    (hE : ∀ v ∈ E, v ≠ 0)
    (hcard : #E * (Fintype.card K ^ (Fintype.card ι + k) - Fintype.card K ^ (Fintype.card ι - k))
      < Fintype.card K ^ (2 * Fintype.card ι) - 1) :
    ∃ V : Submodule K (Symp ι K), IsIsotropic V ∧ finrank K V = Fintype.card ι - k ∧
      ∀ v ∈ E, v ∈ dual V → v ∈ V := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card K
  have : Finite (Submodule K (Symp ι K)) := Finite.of_injective _ SetLike.coe_injective
  let : Fintype (Submodule K (Symp ι K)) := Fintype.ofFinite _
  let ℐ : Finset (Submodule K (Symp ι K)) :=
    univ.filter fun V => IsIsotropic V ∧ finrank K V = n - k
  have hℐ_pos : 0 < #ℐ := by
    obtain ⟨V, hViso, hVdim⟩ := exists_isIsotropic_finrank_eq_of_le (K := K) (Nat.sub_le n k)
    exact card_pos.2 ⟨V, mem_filter.2 ⟨mem_univ _, hViso, hVdim⟩⟩
  rcases E.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀E⟩
  · obtain ⟨V, hV⟩ := card_pos.1 hℐ_pos
    simp only [ℐ, mem_filter, mem_univ, true_and] at hV
    exact ⟨V, hV.1, hV.2, fun v hv => absurd hv (notMem_empty v)⟩
  have hv₀ : v₀ ≠ 0 := hE v₀ hv₀E
  let NZ : Finset (Symp ι K) := univ.erase 0
  have hNZ_card : #NZ = q ^ (2 * n) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_eq_pow_field]
  let bad : Symp ι K → Finset (Submodule K (Symp ι K)) :=
    fun v => ℐ.filter fun V => v ∈ dual V ∧ v ∉ V
  have hcount_eq : ∀ v : Symp ι K, v ≠ 0 → #(bad v) = #(bad v₀) := by
    intro v hv
    obtain ⟨f, hf, hfv⟩ := exists_symplectic_apply_eq hv hv₀
    have hfsymm : ∀ a b, form (f.symm a) (f.symm b) = form a b := fun a b => by
      rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
    refine card_nbij' (Submodule.map f.toLinearMap) (Submodule.map f.symm.toLinearMap) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [bad, ℐ, mem_coe, mem_filter, mem_univ, true_and] at hV ⊢
      obtain ⟨h1, h2, h3⟩ := map_symplectic hf V
      refine ⟨⟨h1 hV.1.1, by rw [LinearEquiv.finrank_map_eq, hV.1.2]⟩, ?_, ?_⟩
      · rw [← hfv]
        exact h2 v hV.2.1
      · rw [← hfv, h3]
        exact hV.2.2
    · intro V hV
      simp only [bad, ℐ, mem_coe, mem_filter, mem_univ, true_and] at hV ⊢
      obtain ⟨h1, h2, h3⟩ := map_symplectic hfsymm V
      have hfv' : f.symm v₀ = v := by rw [← hfv, f.symm_apply_apply]
      refine ⟨⟨h1 hV.1.1, by rw [LinearEquiv.finrank_map_eq, hV.1.2]⟩, ?_, ?_⟩
      · rw [← hfv']
        exact h2 v₀ hV.2.1
      · rw [← hfv', h3]
        exact hV.2.2
    · intro V _
      ext x
      simp
    · intro V _
      ext x
      simp
  have hfiber : ∀ V ∈ ℐ, #(NZ.filter fun v => v ∈ dual V ∧ v ∉ V) = q ^ (n + k) - q ^ (n - k) := by
    intro V hV
    simp only [ℐ, mem_filter, mem_univ, true_and] at hV
    have hV_le : V ≤ dual V := isIsotropic_iff_le_dual.1 hV.1
    have hsub : (univ.filter fun v : Symp ι K => v ∈ V) ⊆
        (univ.filter fun v : Symp ι K => v ∈ dual V) :=
      fun v hv => mem_filter.2 ⟨mem_univ _, hV_le (mem_filter.1 hv).2⟩
    have heq : (NZ.filter fun v => v ∈ dual V ∧ v ∉ V) =
        (univ.filter fun v : Symp ι K => v ∈ dual V) \ (univ.filter fun v : Symp ι K => v ∈ V) := by
      ext v
      simp only [NZ, mem_filter, mem_erase, mem_univ, and_true, true_and, mem_sdiff]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h0 => h2 (h0 ▸ zero_mem V), h1, h2⟩
    have hdual_dim : finrank K (dual V) = n + k := by
      have := finrank_add_finrank_dual V
      omega
    rw [heq, card_sdiff_of_subset hsub, card_submodule_eq_pow, card_submodule_eq_pow, hV.2,
      hdual_dim]
  have hdouble : #ℐ * (q ^ (n + k) - q ^ (n - k)) = (q ^ (2 * n) - 1) * #(bad v₀) :=
    calc #ℐ * (q ^ (n + k) - q ^ (n - k))
        = ∑ V ∈ ℐ, #(NZ.filter fun v => v ∈ dual V ∧ v ∉ V) := by
          rw [sum_congr rfl hfiber, sum_const, smul_eq_mul]
      _ = ∑ V ∈ ℐ, ∑ v ∈ NZ, if v ∈ dual V ∧ v ∉ V then 1 else 0 :=
          sum_congr rfl fun _ _ => by rw [card_filter]
      _ = ∑ v ∈ NZ, ∑ V ∈ ℐ, if v ∈ dual V ∧ v ∉ V then 1 else 0 := sum_comm
      _ = ∑ v ∈ NZ, #(bad v) := sum_congr rfl fun _ _ => by rw [← card_filter]
      _ = ∑ _v ∈ NZ, #(bad v₀) := sum_congr rfl fun v hv => hcount_eq v (mem_erase.1 hv).1
      _ = (q ^ (2 * n) - 1) * #(bad v₀) := by rw [sum_const, smul_eq_mul, hNZ_card]
  let Bad : Finset (Submodule K (Symp ι K)) := E.biUnion bad
  have hBad_le : #Bad ≤ #E * #(bad v₀) :=
    calc #Bad ≤ ∑ v ∈ E, #(bad v) := card_biUnion_le
      _ = ∑ _v ∈ E, #(bad v₀) := sum_congr rfl fun v hv => hcount_eq v (hE v hv)
      _ = #E * #(bad v₀) := by rw [sum_const, smul_eq_mul]
  have hBad_lt : #Bad < #ℐ := by
    refine Nat.lt_of_mul_lt_mul_left (a := q ^ (2 * n) - 1) ?_
    calc (q ^ (2 * n) - 1) * #Bad
        ≤ (q ^ (2 * n) - 1) * (#E * #(bad v₀)) := Nat.mul_le_mul_left _ hBad_le
      _ = #E * ((q ^ (2 * n) - 1) * #(bad v₀)) := by ring
      _ = #E * (#ℐ * (q ^ (n + k) - q ^ (n - k))) := by rw [← hdouble]
      _ = #ℐ * (#E * (q ^ (n + k) - q ^ (n - k))) := by ring
      _ < #ℐ * (q ^ (2 * n) - 1) := Nat.mul_lt_mul_of_pos_left hcard hℐ_pos
      _ = (q ^ (2 * n) - 1) * #ℐ := mul_comm _ _
  obtain ⟨V, hVℐ, hVBad⟩ := exists_mem_notMem_of_card_lt_card hBad_lt
  have hVℐ' := hVℐ
  simp only [ℐ, mem_filter, mem_univ, true_and] at hVℐ'
  refine ⟨V, hVℐ'.1, hVℐ'.2, fun v hv hvD => ?_⟩
  by_contra hvV
  exact hVBad (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨hVℐ, hvD, hvV⟩⟩)

omit [DecidableEq ι] in
/-- **The quantum Gilbert-Varshamov bound over `GF(q)`, symplectic form** (Gottesman, Section 7.1,
remark after eq. (7.2), p. 110): if `q ^ k ∑_{j < d} (n choose j) (q² - 1) ^ j ≤ q ^ n`, there
is a `GF(q)`-subspace `V` of `GF(q)^(2n)`, isotropic for the `GF(q)` symplectic form, of
dimension `n - k`, such that every vector of `dual V` of weight below `d` lies in `V`. -/
theorem exists_isIsotropic_of_gilbertVarshamov {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : Fintype.card K ^ k * ∑ j ∈ range d,
        (Fintype.card ι).choose j * (Fintype.card K ^ 2 - 1) ^ j ≤
      Fintype.card K ^ Fintype.card ι) :
    ∃ V : Submodule K (Symp ι K), IsIsotropic V ∧ finrank K V = Fintype.card ι - k ∧
      ∀ v ∈ dual V, Symp.weight v < d → v ∈ V := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card K
  have hq1 : 1 < q := Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨V, hViso, hVdim⟩ := exists_isIsotropic_finrank_eq_of_le (K := K) (le_refl n)
    have hdual : dual V = V := by
      have h1 := finrank_add_finrank_dual V
      have h2 : finrank K (dual V) = finrank K V := by omega
      exact (Submodule.eq_of_le_of_finrank_eq (isIsotropic_iff_le_dual.1 hViso) h2.symm).symm
    exact ⟨V, hViso, hVdim, fun v hv _ => hdual ▸ hv⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · obtain ⟨V, hViso, hVdim⟩ := exists_isIsotropic_finrank_eq_of_le (K := K) (Nat.sub_le n k)
    exact ⟨V, hViso, hVdim, fun v _ hw => absurd hw (Nat.not_lt_zero _)⟩
  set S_d := ∑ j ∈ range d, n.choose j * (q ^ 2 - 1) ^ j
  have hSd_pos : 1 ≤ S_d := by
    calc 1 = n.choose 0 * (q ^ 2 - 1) ^ 0 := by simp
      _ ≤ S_d := single_le_sum (f := fun j => n.choose j * (q ^ 2 - 1) ^ j)
          (fun _ _ => Nat.zero_le _) (mem_range.2 hdpos)
  let E : Finset (Symp ι K) := univ.filter fun v => v ≠ 0 ∧ Symp.weight v < d
  have hE_card : #E = S_d - 1 := by
    have hE_eq : E = (univ.filter fun v : Symp ι K => Symp.weight v < d).erase 0 := by
      ext v
      simp [E, and_comm]
    have h0_mem : (0 : Symp ι K) ∈ univ.filter fun v : Symp ι K => Symp.weight v < d := by
      simpa using hdpos
    rw [hE_eq, card_erase_of_mem h0_mem, card_weight_lt_of_field]
  have hineq : #E * (q ^ (n + k) - q ^ (n - k)) < q ^ (2 * n) - 1 := by
    rw [hE_card]
    have h1 : (S_d - 1) * (q ^ (n + k) - q ^ (n - k)) ≤ (S_d - 1) * q ^ (n + k) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (S_d - 1) * q ^ (n + k) + q ^ (n + k) = S_d * q ^ (n + k) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hSd_pos]
    have h3 : S_d * q ^ (n + k) ≤ q ^ (2 * n) :=
      calc S_d * q ^ (n + k) = q ^ n * (q ^ k * S_d) := by rw [pow_add]; ring
        _ ≤ q ^ n * q ^ n := Nat.mul_le_mul_left _ h
        _ = q ^ (2 * n) := by rw [← pow_add, two_mul]
    have h4 : 1 < q ^ (n + k) := Nat.one_lt_pow (by omega) hq1
    omega
  obtain ⟨V, hViso, hVdim, hV⟩ :=
    exists_isIsotropic_avoiding hk E (fun v hv => (mem_filter.1 hv).2.1) hineq
  refine ⟨V, hViso, hVdim, fun v hvD hw => ?_⟩
  by_cases hv0 : v = 0
  · exact hv0 ▸ zero_mem V
  · exact hV v (mem_filter.2 ⟨mem_univ _, hv0, hw⟩) hvD

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι]

/-- **The quantum Gilbert-Varshamov bound for prime-power qudits, odd characteristic**
(Gottesman, Section 7.1, remark after eq. (7.2), p. 110: "one can also prove a version of the
quantum Gilbert-Varshamov bound for qudits, at least for prime power dimensions"): if
`q ^ k ∑_{j < d} (n choose j) (q² - 1) ^ j ≤ q ^ n`, there is a true `GF(q)` stabilizer on `n`
registers of dimension `q` that encodes `k` registers of dimension `q` and has distance at least
`d`, weights counting `q`-dimensional registers. -/
theorem exists_isTrue_distGE_of_gilbertVarshamov (hp : Odd p) {k d : ℕ}
    (hk : k ≤ Fintype.card ι)
    (h : Fintype.card F ^ k * ∑ j ∈ range d,
        (Fintype.card ι).choose j * (Fintype.card F ^ 2 - 1) ^ j ≤
      Fintype.card F ^ Fintype.card ι) :
    ∃ (S : FieldStabCode p F ι) (hS : S.IsTrue), S.numLogicalF hS = k ∧ S.DistGE d := by
  obtain ⟨V, hViso, hVdim, hV⟩ := Symp.exists_isIsotropic_of_gilbertVarshamov (K := F) hk h
  refine ⟨ofIsotropicF hp V hViso, isTrue_ofIsotropicF hp V hViso, ?_, ?_⟩
  · rw [numLogicalF, rankF_ofIsotropicF, hVdim]
    omega
  · rw [distGE_iff_symp, traceDual_hat_of_isTrue _ (isTrue_ofIsotropicF hp V hViso),
      hatF_ofIsotropicF, hat_ofIsotropicF]
    exact fun v hv hw => hV v hv hw

/-- **The quantum Gilbert-Varshamov bound for prime-power qudits, Hilbert space** (odd
characteristic): under the same inequality there is an `((n, q ^ k, d))_q` stabilizer code on
`n` registers of dimension `q`. -/
theorem exists_hasParams_of_gilbertVarshamov [DecidableEq ι] (hp : Odd p) {k d : ℕ}
    (hk : k ≤ Fintype.card ι)
    (h : Fintype.card F ^ k * ∑ j ∈ range d,
        (Fintype.card ι).choose j * (Fintype.card F ^ 2 - 1) ^ j ≤
      Fintype.card F ^ Fintype.card ι) :
    ∃ S : FieldStabCode p F ι, S.IsTrue ∧
      QCode.HasParams (X := fun _ : ι => F) S.codeSpace (Fintype.card F ^ k) d := by
  obtain ⟨S, hS, hk', hd⟩ := exists_isTrue_distGE_of_gilbertVarshamov hp hk h
  exact ⟨S, hS, ⟨by rw [S.finrank_codeSpace_of_isTrue hS, hk'], distGE_codeSpace_iff.2 hd⟩⟩

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {ι : Type*}
  [Fintype ι]

/-- **The quantum Gilbert-Varshamov bound for `GF(2 ^ m)` qudits** (Gottesman, Section 7.1,
remark after eq. (7.2), p. 110): if `q ^ k ∑_{j < d} (n choose j) (q² - 1) ^ j ≤ q ^ n` with
`q = 2 ^ m`, there is a true `GF(q)` stabilizer on `n` registers of dimension `q` that encodes
`k` registers of dimension `q` and has distance at least `d`. -/
theorem exists_isTrue_distGE_of_gilbertVarshamov {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : Fintype.card F ^ k * ∑ j ∈ range d,
        (Fintype.card ι).choose j * (Fintype.card F ^ 2 - 1) ^ j ≤
      Fintype.card F ^ Fintype.card ι) :
    ∃ (S : EvenFieldStabCode F ι) (hS : S.IsTrue), S.numLogicalF hS = k ∧ S.DistGE d := by
  obtain ⟨V, hViso, hVdim, hV⟩ := Symp.exists_isIsotropic_of_gilbertVarshamov (K := F) hk h
  refine ⟨ofIsotropicF V hViso, isTrue_ofIsotropicF V hViso, ?_, ?_⟩
  · rw [numLogicalF, rankF_ofIsotropicF, hVdim]
    omega
  · rw [distGE_iff_symp, traceDual_hat_of_isTrue _ (isTrue_ofIsotropicF V hViso),
      hatF_ofIsotropicF, hat_ofIsotropicF]
    exact fun v hv hw => hV v hv hw

/-- **The quantum Gilbert-Varshamov bound for `GF(2 ^ m)` qudits, Hilbert space**: under the
same inequality there is an `((n, q ^ k, d))_q` stabilizer code on `n` registers of dimension
`q = 2 ^ m`. -/
theorem exists_hasParams_of_gilbertVarshamov [DecidableEq ι] {k d : ℕ}
    (hk : k ≤ Fintype.card ι)
    (h : Fintype.card F ^ k * ∑ j ∈ range d,
        (Fintype.card ι).choose j * (Fintype.card F ^ 2 - 1) ^ j ≤
      Fintype.card F ^ Fintype.card ι) :
    ∃ S : EvenFieldStabCode F ι, S.IsTrue ∧
      QCode.HasParams (X := fun _ : ι => F) S.codeSpace (Fintype.card F ^ k) d := by
  obtain ⟨S, hS, hk', hd⟩ := exists_isTrue_distGE_of_gilbertVarshamov hk h
  exact ⟨S, hS, ⟨by rw [S.finrank_codeSpace_of_isTrue hS, hk'], distGE_codeSpace_iff.2 hd⟩⟩

end EvenFieldStabCode

/-! ### `GF(q²)`-linear codes are true codes with an extra symmetry (Section 8.3) -/

namespace Symp

section MulExt

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}

/-- One register: `a + α b = a' + α b'` with `a, b, a', b' ∈ F` and `α ∉ F` forces `a = a'` and
`b = b'`. -/
theorem eq_of_algebraMap_add_mul_eq {α : L} (hα : α ∉ Set.range (algebraMap F L)) {a b a' b' : F}
    (h : algebraMap F L a + α * algebraMap F L b = algebraMap F L a' + α * algebraMap F L b') :
    a = a' ∧ b = b' := by
  have hinj := toExt_injective (ι := Unit) (F := F) hα
  have h' : mk (fun _ : Unit => a) (fun _ => b) = mk (fun _ : Unit => a') (fun _ => b') :=
    hinj (funext fun _ => by simpa using h)
  exact ⟨congrFun (congrArg x h') (), congrFun (congrArg z h') ()⟩

/-- Every element of a quadratic extension `L = F(α)` is `a + α b` with `a, b ∈ F`. -/
theorem exists_eq_algebraMap_add_mul [FiniteDimensional F L] (hL : finrank F L = 2) {α : L}
    (hα : α ∉ Set.range (algebraMap F L)) (c : L) :
    ∃ a b : F, c = algebraMap F L a + α * algebraMap F L b := by
  obtain ⟨v, hv⟩ := (toExt_bijective (ι := Unit) hL hα).2 fun _ => c
  exact ⟨v (Sum.inl ()), v (Sum.inr ()), by simpa using (congrFun hv ()).symm⟩

variable [FiniteDimensional F L] [Finite ι]

/-- **Multiplication by `α` on `GF(q²)`-encoded vectors**, transported to the symplectic space:
`v ↦ toExt⁻¹ (α · toExt v)`. This is the transversal map that the scalar `α ∈ GF(q²)` induces on
the symplectic representation `(x | z) ↔ x + α z` of qudit Pauli operators (Gottesman,
Section 8.3). -/
noncomputable def mulExt (hL : finrank F L = 2) {α : L} (hα : α ∉ Set.range (algebraMap F L)) :
    Symp ι F →ₗ[F] Symp ι F where
  toFun v := (toExtEquiv hL hα).symm (α • toExt α v)
  map_add' v w := by rw [map_add, smul_add, map_add]
  map_smul' c v := by
    change (toExtEquiv hL hα).symm (α • toExt α (c • v)) =
      c • (toExtEquiv hL hα).symm (α • toExt α v)
    rw [LinearMap.map_smul, smul_comm α c, LinearEquiv.map_smul]

variable {hL : finrank F L = 2} {α : L} {hα : α ∉ Set.range (algebraMap F L)}

/-- The encoding of `mulExt v` is `α` times the encoding of `v`. -/
theorem toExt_mulExt (v : Symp ι F) : toExt α (mulExt hL hα v) = α • toExt α v := by
  change toExt α ((toExtEquiv hL hα).symm (α • toExt α v)) = _
  rw [← toExtEquiv_apply hL hα, LinearEquiv.apply_symm_apply]

/-- **`mulExt` is transversal**: the image on register `j` depends only on the register `j` of
the argument, through the same map `F² → F²` for every register. -/
theorem mulExt_apply_eq_of_eq {v w : Symp ι F} {j : ι} (hx : x v j = x w j)
    (hz : z v j = z w j) :
    x (mulExt hL hα v) j = x (mulExt hL hα w) j ∧ z (mulExt hL hα v) j = z (mulExt hL hα w) j := by
  have h1 := congrFun (toExt_mulExt (hL := hL) (hα := hα) v) j
  have h2 := congrFun (toExt_mulExt (hL := hL) (hα := hα) w) j
  simp only [toExt_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [hx, hz, ← h2] at h1
  exact eq_of_algebraMap_add_mul_eq hα h1

/-- `mulExt` is invertible: its inverse is the map induced by `α⁻¹`. -/
theorem mulExt_injective : Function.Injective (mulExt (ι := ι) hL hα) := by
  intro v w h
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hα ⟨0, map_zero _⟩
  have h' := congrArg (toExt α) h
  rw [toExt_mulExt, toExt_mulExt] at h'
  exact toExt_injective hα (smul_right_injective _ hα0 h')

variable [Fintype F] [Fintype ι]

omit [FiniteDimensional F L] [Finite ι] [Fintype F] in
/-- **The alternating product scales by the norm**: for the Frobenius `σ` of `L` over
`F = GF(q)`, `(α a) * (α b) = α σ(α) (a * b)`. -/
private theorem altProd_smul (σ : L →ₐ[F] L) (a b : ι → L) :
    altProd σ α (α • a) (α • b) = α * σ α * altProd σ α a b := by
  have key : ∀ a b : ι → L, (α • a) ⬝ᵥ (fun j => σ ((α • b) j)) =
      α * σ α * (a ⬝ᵥ fun j => σ (b j)) := fun a b => by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [altProd, altProd, key, key, ← mul_sub, mul_div_assoc]

/-- **`mulExt` multiplies the symplectic form by the norm `N(α) = α ^ (q + 1)`**. -/
theorem algebraMap_form_mulExt (hq : α ^ Fintype.card F ≠ α) (v w : Symp ι F) :
    algebraMap F L (form (mulExt hL hα v) (mulExt hL hα w)) =
      α ^ (Fintype.card F + 1) * algebraMap F L (form v w) := by
  have h1 := altProd_toExt (FiniteField.frobeniusAlgHom F L) hq (mulExt hL hα v) (mulExt hL hα w)
  have h2 := altProd_toExt (FiniteField.frobeniusAlgHom F L) hq v w
  rw [toExt_mulExt, toExt_mulExt, altProd_smul, h2] at h1
  rw [← h1, FiniteField.frobeniusAlgHom_apply, pow_succ, mul_comm (α ^ _)]

/-- **For `N(α) = 1` the map `mulExt` is symplectic**: it is the symplectic action of a
transversal qudit Clifford operator (the same single-register Clifford on every register). -/
theorem form_mulExt (hq : α ^ Fintype.card F ≠ α) (hN : α ^ (Fintype.card F + 1) = 1)
    (v w : Symp ι F) : form (mulExt hL hα v) (mulExt hL hα w) = form v w := by
  have h := algebraMap_form_mulExt (hL := hL) (hα := hα) hq v w
  rw [hN, one_mul] at h
  exact (algebraMap F L).injective h

end MulExt

/-- **There is an element of norm one outside `GF(q)`**: in `GF(q²)` some `α` has `α ^ q ≠ α`
and `α ^ (q + 1) = 1`, namely `g ^ (q - 1)` for a generator `g` of the cyclic group
`GF(q²)ˣ`. -/
theorem exists_pow_card_ne_and_norm_eq_one {F L : Type*} [Field F] [Fintype F] [Field L]
    [Finite L] [Algebra F L] (hL : finrank F L = 2) :
    ∃ α : L, α ^ Fintype.card F ≠ α ∧ α ^ (Fintype.card F + 1) = 1 := by
  classical
  have := Fintype.ofFinite L
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcardL : Fintype.card L = q ^ 2 := by rw [Module.card_eq_pow_finrank (K := F), hL]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcardL]
  have hsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have := Nat.sq_sub_sq q 1
    rw [one_pow] at this
    rw [this, mul_comm]
  refine ⟨((g ^ (q - 1) : Lˣ) : L), fun h => ?_, ?_⟩
  · have h1 : ((g ^ (q - 1) : Lˣ) : L) ^ (q + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← hsq, ← hord, pow_orderOf_eq_one,
        Units.val_one]
    rw [pow_succ, h, ← Units.val_mul, ← pow_add, Units.val_eq_one] at h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hpos : 0 < q - 1 + (q - 1) := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    rw [hsq] at hle
    have : (q - 1) * 2 < (q - 1) * (q + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← hsq, ← hord, pow_orderOf_eq_one, Units.val_one]

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
  {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L] {ι : Type*} [Fintype ι]

/-- **`GF(q²)`-linear additive codes are true codes with an extra symmetry** (Gottesman,
Section 8.3: "`GF(q²)` linear codes which are weakly self-dual under the symplectic inner product
are equivalent to true `GF(q)` stabilizer codes with an additional symmetry, just as linear
`GF(4)` codes give qubit stabilizer codes with an extra symmetry"): the additive code over
`GF(q²) = F(α)` of a `GF(q)` stabilizer is `GF(q²)`-linear iff the stabilizer is true and its
symplectic image is invariant under the transversal map `mulExt` induced by `α`. For
`N(α) = 1`, which some `α ∉ GF(q)` satisfies (`Symp.exists_pow_card_ne_and_norm_eq_one`),
`mulExt` is symplectic (`Symp.form_mulExt`): a transversal Clifford symmetry, the analogue of
the `ω`-symmetry of `GF(4)`-linear qubit codes. -/
theorem smul_mem_additiveCode_iff (hL : finrank F L = 2) {α : L}
    (hα : α ∉ Set.range (algebraMap F L)) (S : FieldStabCode p F ι) :
    (∀ c : L, ∀ a ∈ S.additiveCode α, c • a ∈ S.additiveCode α) ↔
      S.IsTrue ∧ ∀ v ∈ S.hat, Symp.mulExt hL hα v ∈ S.hat := by
  have hinj := Symp.toExt_injective (ι := ι) (F := F) hα
  constructor
  · intro h
    have key : ∀ c : L, ∀ v ∈ S.hat, ∃ w ∈ S.hat, Symp.toExt α w = c • Symp.toExt α v :=
      fun c v hv => mem_additiveCode.1 (h c _ (mem_additiveCode.2 ⟨v, hv, rfl⟩))
    refine ⟨fun v hv c => ?_, fun v hv => ?_⟩
    · obtain ⟨w, hw, hwv⟩ := key (algebraMap F L c) v hv
      rwa [← hinj (hwv.trans ((algebraMap_smul L c (Symp.toExt α v)).trans
        ((Symp.toExt α).map_smul c v).symm))]
    · obtain ⟨w, hw, hwv⟩ := key α v hv
      rwa [← hinj (hwv.trans (Symp.toExt_mulExt (hL := hL) (hα := hα) v).symm)]
  · rintro ⟨hS, hT⟩ c a ha
    obtain ⟨v, hv, rfl⟩ := mem_additiveCode.1 ha
    obtain ⟨a', b', rfl⟩ := Symp.exists_eq_algebraMap_add_mul hL hα c
    refine mem_additiveCode.2 ⟨a' • v + b' • Symp.mulExt hL hα v,
      S.hat.add_mem (hS v hv a') (hS _ (hT v hv) b'), ?_⟩
    rw [map_add, map_smul, map_smul, Symp.toExt_mulExt, add_smul, ← algebraMap_smul L a',
      mul_smul, ← algebraMap_smul L b', smul_comm (algebraMap F L b') α]

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {L : Type*} [Field L] [Algebra F L]
  {ι : Type*} [Fintype ι]

/-- The additive code over `GF(q²)` of a `GF(2 ^ m)` stabilizer: the encodings `x + α z` of its
symplectic vectors (Gottesman, Section 8.3, for even `q`). -/
noncomputable def additiveCode (α : L) (S : EvenFieldStabCode F ι) : AddSubgroup (ι → L) :=
  S.hat.toAddSubgroup.map (Symp.toExt (ι := ι) (F := F) α).toAddMonoidHom

theorem mem_additiveCode {α : L} {S : EvenFieldStabCode F ι} {a : ι → L} :
    a ∈ S.additiveCode α ↔ ∃ v ∈ S.hat, Symp.toExt α v = a :=
  Iff.rfl

/-- `GF(q²)`-linear additive codes are true codes with an extra symmetry, for even `q`: the
analogue of `FieldStabCode.smul_mem_additiveCode_iff`. -/
theorem smul_mem_additiveCode_iff [FiniteDimensional F L] (hL : finrank F L = 2) {α : L}
    (hα : α ∉ Set.range (algebraMap F L)) (S : EvenFieldStabCode F ι) :
    (∀ c : L, ∀ a ∈ S.additiveCode α, c • a ∈ S.additiveCode α) ↔
      S.IsTrue ∧ ∀ v ∈ S.hat, Symp.mulExt hL hα v ∈ S.hat := by
  have hinj := Symp.toExt_injective (ι := ι) (F := F) hα
  constructor
  · intro h
    have key : ∀ c : L, ∀ v ∈ S.hat, ∃ w ∈ S.hat, Symp.toExt α w = c • Symp.toExt α v :=
      fun c v hv => mem_additiveCode.1 (h c _ (mem_additiveCode.2 ⟨v, hv, rfl⟩))
    refine ⟨fun v hv c => ?_, fun v hv => ?_⟩
    · obtain ⟨w, hw, hwv⟩ := key (algebraMap F L c) v hv
      rwa [← hinj (hwv.trans ((algebraMap_smul L c (Symp.toExt α v)).trans
        ((Symp.toExt α).map_smul c v).symm))]
    · obtain ⟨w, hw, hwv⟩ := key α v hv
      rwa [← hinj (hwv.trans (Symp.toExt_mulExt (hL := hL) (hα := hα) v).symm)]
  · rintro ⟨hS, hT⟩ c a ha
    obtain ⟨v, hv, rfl⟩ := mem_additiveCode.1 ha
    obtain ⟨a', b', rfl⟩ := Symp.exists_eq_algebraMap_add_mul hL hα c
    refine mem_additiveCode.2 ⟨a' • v + b' • Symp.mulExt hL hα v,
      S.hat.add_mem (hS v hv a') (hS _ (hT v hv) b'), ?_⟩
    rw [map_add, map_smul, map_smul, Symp.toExt_mulExt, add_smul, ← algebraMap_smul L a',
      mul_smul, ← algebraMap_smul L b', smul_comm (algebraMap F L b') α]

variable [Fintype F]

/-- The additive code of a `GF(2 ^ m)` stabilizer is isotropic for the trace-alternating
product (Gottesman, Section 8.3 with Theorem 8.3, even `q`). -/
theorem traceStar_eq_zero_of_mem_additiveCode {α : L} (hα : α ^ Fintype.card F ≠ α)
    {S : EvenFieldStabCode F ι} {a b : ι → L} (ha : a ∈ S.additiveCode α)
    (hb : b ∈ S.additiveCode α) : Symp.traceStar 2 F α a b = 0 := by
  obtain ⟨v, hv, rfl⟩ := mem_additiveCode.1 ha
  obtain ⟨w, hw, rfl⟩ := mem_additiveCode.1 hb
  rw [Symp.traceStar_toExt hα]
  exact S.trace_form_eq_zero hv hw

/-- **Every `*`-isotropic additive code over `GF(q²)` is a qudit stabilizer code, even `q`**
(Gottesman, Section 8.3): the even-characteristic converse of
`FieldStabCode.traceStar_eq_zero_of_mem_additiveCode`, completing
`FieldStabCode.exists_additiveCode_eq` (odd `q`). -/
theorem exists_additiveCode_eq [FiniteDimensional F L] (hL : finrank F L = 2) {α : L}
    (hα : α ^ Fintype.card F ≠ α) (C : AddSubgroup (ι → L))
    (hC : ∀ a ∈ C, ∀ b ∈ C, Symp.traceStar 2 F α a b = 0) :
    ∃ S : EvenFieldStabCode F ι, S.additiveCode α = C := by
  let W : Submodule (ZMod 2) (Symp ι F) :=
    AddSubgroup.toZModSubmodule 2 (C.comap (Symp.toExt (ι := ι) (F := F) α).toAddMonoidHom)
  have hmemW : ∀ v, v ∈ W ↔ Symp.toExt α v ∈ C := fun v => Iff.rfl
  have hW : W ≤ Symp.traceDual 2 W := by
    intro v hv w hw
    rw [← Symp.traceStar_toExt hα]
    exact hC _ ((hmemW w).1 hw) _ ((hmemW v).1 hv)
  refine ⟨ofIsotropic W hW, AddSubgroup.ext fun a => ?_⟩
  rw [mem_additiveCode, hat_ofIsotropic]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hmemW v).1 hv
  · intro ha
    obtain ⟨v, rfl⟩ := (Symp.toExt_bijective hL (Symp.notMem_range_of_pow_card_ne hα)).2 a
    exact ⟨v, (hmemW v).2 ha, rfl⟩

/-- True `GF(2 ^ m)` stabilizers are the `GF(q)`-linear additive codes (Gottesman,
Definition 8.7 and Section 8.3, even `q`). -/
theorem isTrue_iff_additiveCode {α : L} (hα : α ^ Fintype.card F ≠ α)
    (S : EvenFieldStabCode F ι) :
    S.IsTrue ↔ ∀ c : F, ∀ a ∈ S.additiveCode α, c • a ∈ S.additiveCode α := by
  constructor
  · intro hS c a ha
    obtain ⟨v, hv, rfl⟩ := mem_additiveCode.1 ha
    exact mem_additiveCode.2 ⟨c • v, hS v hv c, (Symp.toExt α).map_smul c v⟩
  · intro h v hv c
    obtain ⟨w, hw, hwv⟩ := mem_additiveCode.1 (h c _ (mem_additiveCode.2 ⟨v, hv, rfl⟩))
    have hwv' : Symp.toExt α w = Symp.toExt α (c • v) := by
      rw [hwv]
      exact ((Symp.toExt α).map_smul c v).symm
    rwa [← Symp.toExt_injective (Symp.notMem_range_of_pow_card_ne hα) hwv']

end EvenFieldStabCode

/-! ### The `GF(p)` distance of the true distance-two code (Section 8.2.2) -/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] (D : TraceDualBasis (ZMod p) F κ)

/-- The `GF(p)` distance is at most the `GF(p)` weight of any element of the trace dual outside
`S.hat`. -/
theorem distance_toQudit_le_weight (S : FieldStabCode p F ι) {v : Symp ι F}
    (hv : v ∈ Symp.traceDual p S.hat) (hn : v ∉ S.hat) :
    (S.toQudit D).distance ≤ Symp.weight (D.sympEquiv v) :=
  iInf_le (fun w : {w : Symp (ι × κ) (ZMod p) // w ∈ Symp.dual (S.toQudit D).hat ∧
      w ∉ (S.toQudit D).hat} => (Symp.weight w.val : ℕ∞))
    ⟨D.sympEquiv v, by rwa [mem_dual_hat_toQudit, LinearEquiv.symm_apply_apply],
      by rwa [mem_hat_toQudit, LinearEquiv.symm_apply_apply]⟩

end FieldStabCode

namespace FieldDistTwo

open LinearCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] (D : TraceDualBasis (ZMod p) F κ)

/-- The two-register word `u e_j + w e_k`. -/
def pairWord [DecidableEq ι] (j k : ι) (u w : F) : ι → F :=
  Pi.single j u + Pi.single k w

omit [Fintype κ] [DecidableEq κ] in
theorem dotProduct_pairWord [DecidableEq ι] (b : ι → F) (j k : ι) (u w : F) :
    b ⬝ᵥ pairWord j k u w = b j * u + b k * w := by
  rw [pairWord, dotProduct_add, dotProduct_single, dotProduct_single]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- A two-register word with a nonzero entry is not a multiple of a word with no zero entry, once
there is a third register. -/
theorem pairWord_notMem_span [DecidableEq ι] {a : ι → F} (ha : ∀ i, a i ≠ 0) {j k l : ι}
    {u w : F} (hu : u ≠ 0) (hjk : j ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) :
    pairWord j k u w ∉ (Submodule.span F {a} : LinearCode F ι) := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have hl := congrFun hc l
  simp only [Pi.smul_apply, smul_eq_mul, pairWord, Pi.add_apply, Pi.single_eq_of_ne hlj,
    Pi.single_eq_of_ne hlk, add_zero] at hl
  have hc0 : c = 0 := (mul_eq_zero.1 hl).resolve_right (ha l)
  have hj := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul, hc0, zero_mul, pairWord, Pi.add_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hjk, add_zero] at hj
  exact hu hj.symm

omit [Fintype κ] [DecidableEq κ] in
/-- There is a third register when `n ≥ 3`. -/
theorem exists_ne_ne (h3 : 3 ≤ Fintype.card ι) (j k : ι) : ∃ l, l ≠ j ∧ l ≠ k := by
  classical
  by_contra! h
  have hsub : (Finset.univ : Finset ι) ⊆ {j, k} := fun l _ => by
    by_cases hl : l = j
    · simp [hl]
    · simp [h l hl]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_univ] at this
  omega

variable {α β : ι → F} {hab : α ⬝ᵥ β = 0}

omit [Fintype κ] [DecidableEq κ] in
/-- Membership of an `X`-type vector in the trace dual of the true distance-two code. -/
theorem mk_mem_traceDual_iff [Finite F] {y : ι → F} :
    Symp.mk y 0 ∈ Symp.traceDual p (code (p := p) α β hab).hat ↔ β ⬝ᵥ y = 0 := by
  rw [code, FieldStabCode.mem_traceDual_hat_ofCSS, Symp.x_mk, Symp.z_mk,
    mem_dual_span_singleton]
  exact ⟨fun h => h.1, fun h => ⟨h, Submodule.zero_mem _⟩⟩

omit [Fintype κ] [DecidableEq κ] in
/-- An `X`-type vector in the stabilizer of the true distance-two code is a multiple of `α`. -/
theorem mk_mem_hat_iff {y : ι → F} :
    Symp.mk y 0 ∈ (code (p := p) α β hab).hat ↔ y ∈ (Submodule.span F {α} : LinearCode F ι) := by
  rw [code, FieldStabCode.hat_ofCSS, Submodule.restrictScalars_mem, Symp.mem_cssSubspace,
    Symp.x_mk, Symp.z_mk, dual_dual]
  exact ⟨fun h => h.1, fun h => ⟨h, Submodule.zero_mem _⟩⟩

/-- The splitting of the word `c e_i` on register `j` and `c' e_i'` on register `k` has `GF(p)`
weight at most two. -/
theorem weight_sympEquiv_pairWord_le [DecidableEq ι] (j k : ι) (i i' : κ) (c c' : ZMod p) :
    Symp.weight (D.sympEquiv (Symp.mk (pairWord j k (c • D.prim i) (c' • D.prim i')) 0)) ≤ 2 := by
  refine (Finset.card_le_card (t := {(j, i), (k, i')}) fun a ha => ?_).trans Finset.card_le_two
  obtain ⟨l, m⟩ := a
  simp only [Symp.mem_support, TraceDualBasis.sympEquiv_mk, Symp.mk_inl, Symp.mk_inr,
    TraceDualBasis.coord_apply, Pi.zero_apply, map_zero, ne_eq, not_true_eq_false,
    or_false] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  by_contra! h
  apply ha
  have h1 : (D.prim.repr ((Pi.single j (c • D.prim i) : ι → F) l)) m = 0 := by
    by_cases hl : l = j
    · subst hl
      rw [Pi.single_eq_same, map_smul, Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (h.1 rfl), smul_zero]
    · rw [Pi.single_eq_of_ne hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have h2 : (D.prim.repr ((Pi.single k (c' • D.prim i') : ι → F) l)) m = 0 := by
    by_cases hl : l = k
    · subst hl
      rw [Pi.single_eq_same, map_smul, Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (h.2 rfl), smul_zero]
    · rw [Pi.single_eq_of_ne hl, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [pairWord, Pi.add_apply, map_add, Finsupp.add_apply, h1, h2, add_zero]

omit [Fintype κ] [DecidableEq κ] in
/-- A word `y` orthogonal to a word `b` with no zero entry vanishes if its expansion in a basis
`e` of `GF(q)` over `GF(p)` has at most two nonzero coordinates, provided no relation
`b_j (c e_i) + b_k (c' e_i') = 0` with `j ≠ k` and `c ≠ 0` holds. -/
theorem eq_zero_of_card_coord_le_two [Fintype κ] (e : Basis κ (ZMod p) F) {b y : ι → F}
    (hb : ∀ l, b l ≠ 0)
    (hrel : ∀ j k, j ≠ k → ∀ (i i' : κ) (c c' : ZMod p),
      b j * (c • e i) + b k * (c' • e i') = 0 → c = 0)
    (hy : b ⬝ᵥ y = 0)
    (hw : (Finset.univ.filter fun a : ι × κ => e.repr (y a.1) a.2 ≠ 0).card ≤ 2) : y = 0 := by
  classical
  set T := Finset.univ.filter fun a : ι × κ => e.repr (y a.1) a.2 ≠ 0 with hT
  have hmemT : ∀ a, a ∈ T ↔ e.repr (y a.1) a.2 ≠ 0 := fun a => by simp [hT]
  have hcoord : ∀ l, y l ≠ 0 → ∃ i, (l, i) ∈ T := fun l hl => by
    by_contra! h
    exact hl (e.repr.injective (Finsupp.ext fun i => by
      simpa using not_not.1 ((hmemT (l, i)).not.1 (h i))))
  by_contra hy0
  obtain ⟨l₀, hl₀⟩ : ∃ l, y l ≠ 0 := by
    by_contra! h
    exact hy0 (funext h)
  obtain ⟨l₁, hl₁₀, hl₁⟩ : ∃ l, l ≠ l₀ ∧ y l ≠ 0 := by
    by_contra! h
    have hdot : b ⬝ᵥ y = b l₀ * y l₀ := by
      rw [dotProduct, Finset.sum_eq_single l₀ (fun l _ hl => by rw [h l hl, mul_zero])
        (by simp)]
    exact mul_ne_zero (hb l₀) hl₀ (hdot ▸ hy)
  obtain ⟨i₀, hi₀⟩ := hcoord l₀ hl₀
  obtain ⟨i₁, hi₁⟩ := hcoord l₁ hl₁
  have hne : (l₀, i₀) ≠ (l₁, i₁) := fun h => hl₁₀ (congrArg Prod.fst h).symm
  have hTeq : T = {(l₀, i₀), (l₁, i₁)} := by
    refine (Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hi₀
      · exact hi₁
    · rw [Finset.card_pair hne]
      exact hw
  have hzero : ∀ l i, (l, i) ≠ (l₀, i₀) → (l, i) ≠ (l₁, i₁) → e.repr (y l) i = 0 :=
    fun l i h0 h1 => by
      by_contra h
      have := (hmemT (l, i)).2 h
      rw [hTeq] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h'
      · exact h0 h'
      · exact h1 h'
  have hyl : ∀ l i, (∀ i', i' ≠ i → e.repr (y l) i' = 0) → y l = e.repr (y l) i • e i :=
    fun l i h => by
      conv_lhs => rw [← e.sum_repr (y l)]
      exact Finset.sum_eq_single i (fun i' _ hi' => by rw [h i' hi', zero_smul]) (by simp)
  have hy₀ : y l₀ = e.repr (y l₀) i₀ • e i₀ := hyl l₀ i₀ fun i' hi' =>
    hzero l₀ i' (fun h => hi' (congrArg Prod.snd h)) (fun h => hl₁₀ (congrArg Prod.fst h).symm)
  have hy₁ : y l₁ = e.repr (y l₁) i₁ • e i₁ := hyl l₁ i₁ fun i' hi' =>
    hzero l₁ i' (fun h => hl₁₀ (congrArg Prod.fst h)) (fun h => hi' (congrArg Prod.snd h))
  have hyo : ∀ l, l ≠ l₀ ∧ l ≠ l₁ → b l * y l = 0 := fun l hl => by
    have : y l = 0 := e.repr.injective (Finsupp.ext fun i => by
      rw [hzero l i (fun h => hl.1 (congrArg Prod.fst h)) (fun h => hl.2 (congrArg Prod.fst h)),
        map_zero, Finsupp.coe_zero, Pi.zero_apply])
    rw [this, mul_zero]
  have hdot := hy
  rw [dotProduct, Fintype.sum_eq_add l₀ l₁ (Ne.symm hl₁₀) hyo, hy₀, hy₁] at hdot
  exact (hmemT _).1 hi₀ (hrel l₀ l₁ (Ne.symm hl₁₀) i₀ i₁ _ _ hdot)

/-- **Without a ratio relation the `GF(p)` distance is at least three**: if no relation
`β_j (c e_i) + β_k (c' e_i') = 0` (`j ≠ k`, `c ≠ 0`) holds for the primal basis `e`, and no
relation `α_j (c f_i) + α_k (c' f_i') = 0` holds for the dual basis `f`, then every logical
operator of the true distance-two code has `GF(p)` weight at least three. Together with
`FieldDistTwo.distGE_three_toQudit_galoisField` this shows that the claim of Gottesman, p. 134,
that the `GF(p)` code is a `[[m n, m (n - 2), 2]]_p` code, depends on the choice of the
exponents and of the decomposition. -/
theorem distGE_three_toQudit [Finite F] (ha : ∀ i, α i ≠ 0) (hb : ∀ i, β i ≠ 0)
    (hrelβ : ∀ j k, j ≠ k → ∀ (i i' : κ) (c c' : ZMod p),
      β j * (c • D.prim i) + β k * (c' • D.prim i') = 0 → c = 0)
    (hrelα : ∀ j k, j ≠ k → ∀ (i i' : κ) (c c' : ZMod p),
      α j * (c • D.dual i) + α k * (c' • D.dual i') = 0 → c = 0) :
    ((code (p := p) α β hab).toQudit D).DistGE 3 := by
  classical
  rw [QuditStabCode.distGE_iff_symp]
  intro w hw hwt
  set v := D.sympEquiv.symm w with hvdef
  have hwv : w = D.sympEquiv v := by rw [hvdef, LinearEquiv.apply_symm_apply]
  have hv : v ∈ Symp.traceDual p (code (p := p) α β hab).hat :=
    (FieldStabCode.mem_dual_hat_toQudit D).1 hw
  rw [code, FieldStabCode.mem_traceDual_hat_ofCSS, mem_dual_span_singleton,
    mem_dual_span_singleton] at hv
  have hsub : ∀ (P : ι × κ → Prop) [DecidablePred P],
      (∀ a, P a → a ∈ Symp.support w) →
        (Finset.univ.filter P).card ≤ 2 := fun P _ h =>
    (Finset.card_le_card fun a ha => h a (Finset.mem_filter.1 ha).2).trans
      (by rw [← Symp.weight]; omega)
  have hx : Symp.x v = 0 := eq_zero_of_card_coord_le_two D.prim hb hrelβ hv.1
    (hsub _ fun a ha => by
      rw [hwv, Symp.mem_support, TraceDualBasis.sympEquiv_inl]
      exact Or.inl ha)
  have hz : Symp.z v = 0 := eq_zero_of_card_coord_le_two D.dual ha hrelα hv.2
    (hsub _ fun a ha => by
      rw [hwv, Symp.mem_support, TraceDualBasis.sympEquiv_inr]
      exact Or.inr ha)
  rw [hwv, Symp.eq_zero_iff.2 ⟨hx, hz⟩, map_zero]
  exact zero_mem _

variable [Finite F]

/-- **The `GF(p)` distance is exactly two under a ratio condition** (Gottesman, p. 134: "as a
`GF(p)` code, this would be a `[[m n, m (n - 2), 2]]_p` code; this is a case where the distance
is the same over `GF(p)` and `GF(q)`"): if two `Z`-exponents satisfy
`β_j (c e_i) + β_k (c' e_i') = 0` for basis vectors `e_i, e_i'` of the decomposition and
`c ≠ 0` in `GF(p)`, the operator `X^(c e_i) ⊗ X^(c' e_i')` is a logical operator of `GF(p)`
weight two. Without such a relation the `GF(p)` distance can be three
(`FieldDistTwo.distGE_three_toQudit`). -/
theorem distance_toQudit_eq_two_of_rel (ha : ∀ i, α i ≠ 0) (hb : ∀ i, β i ≠ 0)
    (h3 : 3 ≤ Fintype.card ι) {j k : ι} (hjk : j ≠ k) {i i' : κ} {c c' : ZMod p} (hc : c ≠ 0)
    (hrel : β j * (c • D.prim i) + β k * (c' • D.prim i') = 0) :
    ((code (p := p) α β hab).toQudit D).distance = 2 := by
  classical
  refine le_antisymm ?_ (QuditStabCode.le_distance_iff.2 (distGE_two_toQudit D ha hb))
  obtain ⟨l, hlj, hlk⟩ := exists_ne_ne h3 j k
  have hu : c • D.prim i ≠ 0 := smul_ne_zero hc (D.prim.ne_zero i)
  refine (FieldStabCode.distance_toQudit_le_weight D _ (v := Symp.mk
    (pairWord j k (c • D.prim i) (c' • D.prim i')) 0) ?_ ?_).trans ?_
  · rw [mk_mem_traceDual_iff, dotProduct_pairWord, hrel]
  · rw [mk_mem_hat_iff]
    exact pairWord_notMem_span ha hu hjk hlj hlk
  · exact_mod_cast weight_sympEquiv_pairWord_le D j k i i' c c'

/-- **Equal `Z`-exponents give `GF(p)` distance two**: if `β_j = β_k` for two registers (as for
`β = (1, ..., 1)`), the `GF(p)` code has distance exactly two. -/
theorem distance_toQudit_eq_two_of_eq (ha : ∀ i, α i ≠ 0) (hb : ∀ i, β i ≠ 0)
    (h3 : 3 ≤ Fintype.card ι) {j k : ι} (hjk : j ≠ k) (hβ : β j = β k) :
    ((code (p := p) α β hab).toQudit D).distance = 2 := by
  obtain ⟨i⟩ := D.prim.index_nonempty
  refine distance_toQudit_eq_two_of_rel D ha hb h3 hjk (i := i) (i' := i) (c := 1) (c' := -1)
    one_ne_zero ?_
  rw [hβ, one_smul, neg_smul, one_smul, mul_neg, add_neg_cancel]

omit [Finite F] in
/-- The splitting of `X^γ ⊗ X^(-γ)` with `γ = ∑ e_i` has `GF(p)` weight `2 m`. -/
theorem weight_sympEquiv_pairWord_sum [DecidableEq ι] {j k : ι} (hjk : j ≠ k) :
    Symp.weight (D.sympEquiv (Symp.mk (pairWord j k (∑ i, D.prim i) (-∑ i, D.prim i)) 0)) =
      2 * Fintype.card κ := by
  have hsupp : Symp.support (D.sympEquiv (Symp.mk (pairWord j k (∑ i, D.prim i)
      (-∑ i, D.prim i)) 0)) = ({j, k} : Finset ι) ×ˢ Finset.univ := by
    ext ⟨l, m⟩
    simp only [Symp.mem_support, TraceDualBasis.sympEquiv_mk, Symp.mk_inl, Symp.mk_inr,
      TraceDualBasis.coord_apply, Pi.zero_apply, map_zero, ne_eq, not_true_eq_false, or_false,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true,
      pairWord, Pi.add_apply]
    by_cases hl : l = j
    · subst hl
      simp [Pi.single_eq_of_ne hjk]
    · by_cases hlk : l = k
      · subst hlk
        simp [Pi.single_eq_of_ne hl]
      · simp [hl, hlk]
  rw [Symp.weight, hsupp, Finset.card_product, Finset.card_pair hjk, Finset.card_univ]

/-- **The `GF(q)` and `GF(p)` minimum-weight logical operators can differ** (Gottesman, p. 133:
"the lowest-weight operator in `N̂(S) ∖ Ŝ` using the `GF(q)` weight might even be a different
operator than the lowest-weight operator using the `GF(p)` weight"). For the true distance-two
code with `β_j = β_k`, the operator `X^γ ⊗ X^(-γ)` on registers `j, k`, `γ = ∑ e_i`, is a
logical operator of minimum `GF(q)` weight `2`, but its `GF(p)` weight is `2 m`, more than the
`GF(p)` distance `2` as soon as `m ≥ 2`. -/
theorem exists_minWeight_logical_not_minWeight_toQudit [DecidableEq F] (ha : ∀ i, α i ≠ 0)
    (hb : ∀ i, β i ≠ 0) (h3 : 3 ≤ Fintype.card ι) {j k : ι} (hjk : j ≠ k) (hβ : β j = β k)
    (hm : 2 ≤ Fintype.card κ) :
    ∃ v ∈ Symp.traceDual p (code (p := p) α β hab).hat, v ∉ (code (p := p) α β hab).hat ∧
      (Symp.weight v : ℕ∞) = (code (p := p) α β hab).distance ∧
      ((code (p := p) α β hab).toQudit D).distance < Symp.weight (D.sympEquiv v) := by
  classical
  obtain ⟨l, hlj, hlk⟩ := exists_ne_ne h3 j k
  have hγ : (∑ i, D.prim i) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := D.prim.index_nonempty
    have := congrArg (fun y => D.prim.repr y i) h0
    simp [map_sum, Finset.sum_apply', Finsupp.single_apply] at this
  have hmem : Symp.mk (pairWord j k (∑ i, D.prim i) (-∑ i, D.prim i)) 0 ∈
      Symp.traceDual p (code (p := p) α β hab).hat := by
    rw [mk_mem_traceDual_iff, dotProduct_pairWord, hβ, mul_neg, add_neg_cancel]
  have hnot : Symp.mk (pairWord j k (∑ i, D.prim i) (-∑ i, D.prim i)) 0 ∉
      (code (p := p) α β hab).hat := by
    rw [mk_mem_hat_iff]
    exact pairWord_notMem_span ha hγ hjk hlj hlk
  refine ⟨_, hmem, hnot, ?_, ?_⟩
  · rw [distance_eq_two ha hb h3]
    have hle : Symp.weight (Symp.mk (pairWord j k (∑ i, D.prim i) (-∑ i, D.prim i)) 0) ≤ 2 := by
      rw [FieldStabCode.weight_mk_zero_right]
      refine (Finset.card_le_card (t := {j, k}) fun l hl => ?_).trans Finset.card_le_two
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! h
      exact hl (by simp [pairWord, Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2])
    have hge : 2 ≤ Symp.weight (Symp.mk (pairWord j k (∑ i, D.prim i) (-∑ i, D.prim i)) 0) :=
      Nat.cast_le.1 (((code (p := p) α β hab).le_distance_iff.2 (distGE_two ha hb)).trans
        (FieldStabCode.distance_le_weight hmem hnot))
    have : Symp.weight (Symp.mk (pairWord j k (∑ i, D.prim i) (-∑ i, D.prim i)) 0) = 2 := by
      omega
    rw [this]
    rfl
  · rw [distance_toQudit_eq_two_of_eq D ha hb h3 hjk hβ, weight_sympEquiv_pairWord_sum D hjk]
    exact_mod_cast (show 2 < 2 * Fintype.card κ by omega)

end FieldDistTwo

/-! ### A true distance-two code over `GF(25)` whose `GF(5)` distance is three -/

namespace FieldDistTwo

/-- `5` is prime. -/
theorem fact_prime_five : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

attribute [local instance] fact_prime_five

section GF25

variable {F : Type*} [Field F] [Algebra (ZMod 5) F] {s : F}

/-- The element `u₁ + u₂ s` of `GF(25) = GF(5)(s)`, `s² = 2`. -/
def gf25 (s : F) (u : ZMod 5 × ZMod 5) : F :=
  algebraMap (ZMod 5) F u.1 + algebraMap (ZMod 5) F u.2 * s

/-- The multiplication of `GF(25) = GF(5)(√2)` in coordinates. -/
def gf25Mul (u v : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (u.1 * v.1 + 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

theorem gf25_mul (hs : s * s = algebraMap (ZMod 5) F 2) (u v : ZMod 5 × ZMod 5) :
    gf25 s u * gf25 s v = gf25 s (gf25Mul u v) := by
  simp only [gf25, gf25Mul, map_add, map_mul]
  linear_combination (algebraMap (ZMod 5) F u.2 * algebraMap (ZMod 5) F v.2) * hs

theorem gf25_add (u v : ZMod 5 × ZMod 5) : gf25 s u + gf25 s v = gf25 s (u + v) := by
  simp only [gf25, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem gf25_smul (c : ZMod 5) (u : ZMod 5 × ZMod 5) : c • gf25 s u = gf25 s (c • u) := by
  change c • (algebraMap (ZMod 5) F u.1 + algebraMap (ZMod 5) F u.2 * s) =
    algebraMap (ZMod 5) F (c * u.1) + algebraMap (ZMod 5) F (c * u.2) * s
  rw [Algebra.smul_def, map_mul, map_mul]
  ring

theorem gf25_eq_zero_iff (hs : s * s = algebraMap (ZMod 5) F 2) (hn : ¬ IsSquare (2 : ZMod 5))
    (u : ZMod 5 × ZMod 5) : gf25 s u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have key := QuadraticExt.linearIndependent_one_s hn hs
    rw [LinearIndependent.pair_iff] at key
    obtain ⟨h1, h2⟩ := key u.1 u.2 (by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      exact h)
    exact Prod.ext h1 h2
  · rintro rfl
    simp [gf25]

end GF25

/-- The `Z`-exponents of the `GF(25)` example, in coordinates: `1, 1 + s, 1 + 2 s`. -/
def gf25β : Fin 3 → ZMod 5 × ZMod 5 := ![(1, 0), (1, 1), (1, 2)]

/-- The `X`-exponents of the `GF(25)` example, in coordinates: `s, 1 + s, 3 + s`. -/
def gf25α : Fin 3 → ZMod 5 × ZMod 5 := ![(0, 1), (1, 1), (3, 1)]

/-- The basis `1, s`, in coordinates. -/
def gf25e : Fin 2 → ZMod 5 × ZMod 5 := ![(1, 0), (0, 1)]

/-- Its trace-dual basis `3 = 2⁻¹, 4 s = (2 · 2)⁻¹ s`, in coordinates. -/
def gf25f : Fin 2 → ZMod 5 × ZMod 5 := ![(3, 0), (0, 4)]

/-- The coordinate form of `∑ α_j β_j = 0`. -/
theorem gf25_dot : gf25Mul (gf25α 0) (gf25β 0) + gf25Mul (gf25α 1) (gf25β 1) +
    gf25Mul (gf25α 2) (gf25β 2) = 0 := by
  decide

/-- The coordinate form of the absence of `Z`-relations. -/
theorem gf25_relβ : ∀ j k : Fin 3, j ≠ k → ∀ (i i' : Fin 2) (c c' : ZMod 5),
    gf25Mul (gf25β j) (c • gf25e i) + gf25Mul (gf25β k) (c' • gf25e i') = 0 → c = 0 := by
  decide +kernel

/-- The coordinate form of the absence of `X`-relations. -/
theorem gf25_relα : ∀ j k : Fin 3, j ≠ k → ∀ (i i' : Fin 2) (c c' : ZMod 5),
    gf25Mul (gf25α j) (c • gf25f i) + gf25Mul (gf25α k) (c' • gf25f i') = 0 → c = 0 := by
  decide +kernel

open scoped Classical in
/-- **Book erratum: the `GF(p)` distance of the true distance-two code need not be two**
(Gottesman, p. 134: "As a `GF(p)` code, this would be a `[[m n, m (n - 2), 2]]_p` code; this is
a case where the distance is the same over `GF(p)` and `GF(q)`"). Over `GF(25) = GF(5)(s)`,
`s² = 2`, with the decomposition basis `1, s` (dual basis `3, 4 s`), the exponents
`α = (s, 1 + s, 3 + s)` and `β = (1, 1 + s, 1 + 2 s)` (`∑ α_j β_j = 0`) give a true
`[[3, 1, 2]]_25` code whose `GF(5)` image is a `[[6, 2, ≥ 3]]_5` code: no logical operator has
`GF(5)` weight two, because no `β_j / β_k` (resp. `α_j / α_k`) is a `GF(5)`-multiple of a
ratio of basis vectors (resp. dual basis vectors). The `GF(p)` distance is two only under such
a ratio relation (`FieldDistTwo.distance_toQudit_eq_two_of_rel`). -/
theorem exists_distGE_three_toQudit_galoisField :
    ∃ (D : TraceDualBasis (ZMod 5) (GaloisField 5 2) (Fin 2)) (α β : Fin 3 → GaloisField 5 2)
      (hab : α ⬝ᵥ β = 0), (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧
      (code (p := 5) α β hab).distance = 2 ∧ ((code (p := 5) α β hab).toQudit D).DistGE 3 := by
  have hF : finrank (ZMod 5) (GaloisField 5 2) = 2 := GaloisField.finrank 5 two_ne_zero
  have hn : ¬ IsSquare (2 : ZMod 5) := by
    rintro ⟨r, hr⟩
    revert r
    decide
  have h5 : Odd 5 := by decide
  obtain ⟨s, hs⟩ := QuadraticExt.exists_mul_self_eq_algebraMap h5 hF 2
  set D := QuadraticExt.traceDualOneS h5 hF hn hs
  have hprim : ∀ i, D.prim i = gf25 s (gf25e i) := fun i => by
    rw [QuadraticExt.traceDualOneS_prim]
    fin_cases i <;> simp [gf25, gf25e]
  have hdual : ∀ i, D.dual i = gf25 s (gf25f i) := fun i => by
    rw [QuadraticExt.traceDualOneS_dual]
    have h3 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    have h4 : (2 * 2 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    fin_cases i <;> simp [gf25, gf25f, h3, h4]
  have hab : (fun j => gf25 s (gf25α j)) ⬝ᵥ (fun j => gf25 s (gf25β j)) = 0 := by
    rw [dotProduct, Fin.sum_univ_three, gf25_mul hs, gf25_mul hs, gf25_mul hs, gf25_add, gf25_add,
      gf25_dot, gf25_eq_zero_iff hs hn]
  have ha : ∀ i, gf25 s (gf25α i) ≠ 0 := fun i => by
    rw [Ne, gf25_eq_zero_iff hs hn]
    revert i
    decide
  have hb : ∀ i, gf25 s (gf25β i) ≠ 0 := fun i => by
    rw [Ne, gf25_eq_zero_iff hs hn]
    revert i
    decide
  refine ⟨D, _, _, hab, ha, hb, distance_eq_two ha hb (by simp), ?_⟩
  refine distGE_three_toQudit D ha hb (fun j k hjk i i' c c' h => ?_)
    (fun j k hjk i i' c c' h => ?_)
  · rw [hprim, hprim, gf25_smul, gf25_smul, gf25_mul hs, gf25_mul hs, gf25_add,
      gf25_eq_zero_iff hs hn] at h
    exact gf25_relβ j k hjk i i' c c' h
  · rw [hdual, hdual, gf25_smul, gf25_smul, gf25_mul hs, gf25_mul hs, gf25_add,
      gf25_eq_zero_iff hs hn] at h
    exact gf25_relα j k hjk i i' c c' h

end FieldDistTwo

/-! ### Concatenating a `GF(2 ^ k₂)` code with a qubit code (Section 9.1.2) -/

namespace QCode

open Matrix

variable {n : Type*} [Fintype n] {k : Type*} [Fintype k] [DecidableEq k]

/-- A code whose dimension is the number of elements of `k` has an isometric encoder with
logical basis `k`. -/
theorem exists_isometry_range_eq_of_card (Q : QCode n) (hQ : finrank ℂ Q = Fintype.card k) :
    ∃ V : Matrix n k ℂ, Vᴴ * V = 1 ∧ LinearMap.range V.mulVecLin = Q := by
  classical
  obtain ⟨U, hU, hUQ⟩ := Submodule.exists_isometry_range_eq Q
  let e : k ≃ Fin (finrank ℂ Q) := Fintype.equivFinOfCardEq hQ.symm
  refine ⟨U.submatrix id e, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hU (e i)) (e j)
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq] at h ⊢
    rw [h]
    simp only [Matrix.one_apply, e.injective.eq_iff]
  · refine Eq.trans ?_ hUQ
    ext φ
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨ψ, rfl⟩
      refine ⟨ψ ∘ e.symm, ?_⟩
      ext x
      simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
      exact (Fintype.sum_equiv e.symm _ _ fun _ => by simp)
    · rintro ⟨ψ, rfl⟩
      refine ⟨ψ ∘ e, ?_⟩
      ext x
      simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
      exact (Fintype.sum_equiv e _ _ fun _ => rfl)

end QCode

namespace EvenFieldStabCode

open Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {ι₁ ι₂ : Type*}
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- **Concatenating a `GF(2 ^ k₂)` code with a qubit code gives a qubit code** (Gottesman,
Section 9.1.2, p. 145: "we can use an `[[n₁, k₁, d₁]]_{2^k₂}` code to get a
`[[n₁ n₂, k₁ k₂, d₁ d₂]]_2` code"). Let `S` be a true `GF(q)` stabilizer, `q = 2 ^ k₂`, on `n₁`
registers encoding `k₁` registers with distance at least `d₁`, and let `B` be any qubit code on
`n₂` qubits of dimension `q` and distance at least `d₂`. Encoding each register of dimension
`q` into `B` gives a qubit code on `n₁ n₂` qubits of dimension `q ^ k₁` and distance at least
`d₁ d₂`. -/
theorem exists_concat_hasParams (S : EvenFieldStabCode F ι₁) (hS : S.IsTrue) {k₁ d₁ d₂ : ℕ}
    (hk : S.numLogicalF hS = k₁) (hd : S.DistGE d₁) (B : QCode (ι₂ → F2))
    (hB : finrank ℂ B = Fintype.card F) (hBd : QCode.DistGE (X := fun _ : ι₂ => F2) B d₂) :
    ∃ V : Matrix (ι₂ → F2) F ℂ, Vᴴ * V = 1 ∧ LinearMap.range V.mulVecLin = B ∧
      QCode.HasParams (X := fun _ : ι₁ × ι₂ => F2) (S.codeSpace.concat V)
        (Fintype.card F ^ k₁) (d₁ * d₂) := by
  obtain ⟨V, hV, hrange⟩ := QCode.exists_isometry_range_eq_of_card B hB
  refine ⟨V, hV, hrange, ?_⟩
  have h₁ : QCode.HasParams (X := fun _ : ι₁ => F) S.codeSpace (Fintype.card F ^ k₁) d₁ :=
    ⟨by rw [S.finrank_codeSpace_of_isTrue hS, hk], distGE_codeSpace_iff.2 hd⟩
  exact h₁.concat hV (hrange ▸ hBd)

/-- **The `[[n₁ n₂, k₁ k₂, d₁ d₂]]_2` code of Section 9.1.2, stabilizer form of the inner code**:
for a true `[[n₁, k₁, ≥ d₁]]_{2^k₂}` code and a qubit stabilizer `[[n₂, k₂, ≥ d₂]]` code, the
concatenated qubit code has dimension `2 ^ (k₁ k₂)`, that is `k₁ k₂` logical qubits, and
distance at least `d₁ d₂`. -/
theorem exists_concat_hasParams_stabCode (S : EvenFieldStabCode F ι₁) (hS : S.IsTrue)
    {k₁ k₂ d₁ d₂ : ℕ} (hk₁ : S.numLogicalF hS = k₁) (hd : S.DistGE d₁) (T : StabCode ι₂)
    (hk₂ : T.numLogical = k₂) (hF : Fintype.card F = 2 ^ k₂) (hTd : T.DistGE d₂) :
    ∃ V : Matrix (ι₂ → F2) F ℂ, Vᴴ * V = 1 ∧ LinearMap.range V.mulVecLin = T.codeSpace ∧
      QCode.HasParams (X := fun _ : ι₁ × ι₂ => F2) (S.codeSpace.concat V)
        (2 ^ (k₁ * k₂)) (d₁ * d₂) := by
  obtain ⟨V, hV, hrange, hpar⟩ := exists_concat_hasParams S hS hk₁ hd T.codeSpace
    (by rw [T.finrank_codeSpace, hk₂, hF]) (StabCode.distGE_codeSpace_iff.2 hTd)
  refine ⟨V, hV, hrange, ?_⟩
  rwa [hF, ← pow_mul, mul_comm] at hpar

end EvenFieldStabCode

/-! ### The polynomial `[[5, 1, 3]]_5` code (Section 8.3.2) -/

namespace FieldStabCode

attribute [local instance] FieldDistTwo.fact_prime_five

open LinearCode Matrix

/-- The Reed-Solomon codes over all five points of `GF(5)`: `RS₂ ⊥ RS₃`, since
`∑_{x ∈ GF(5)} x ^ i = 0` for `i < 4`. -/
theorem reedSolomon_two_le_dual_three :
    reedSolomon (id : ZMod 5 → ZMod 5) 2 ≤ (reedSolomon (id : ZMod 5 → ZMod 5) 3).dual := by
  intro y hy
  rw [LinearCode.mem_dual]
  intro x hx
  rw [reedSolomon_eq_ofGenerator, mem_ofGenerator] at hx hy
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  have hG : (Matrix.of fun (i : Fin 3) (j : ZMod 5) => id j ^ (i : ℕ)) *
      (Matrix.of fun (i : Fin 2) (j : ZMod 5) => id j ^ (i : ℕ))ᵀ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, id,
      Matrix.zero_apply]
    revert i j
    decide
  rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hG, zero_mulVec, dotProduct_zero]

/-- Over all five points of `GF(5)`, `RS₃^⊥ = RS₂`. -/
theorem dual_reedSolomon_three :
    (reedSolomon (id : ZMod 5 → ZMod 5) 3).dual = reedSolomon (id : ZMod 5 → ZMod 5) 2 := by
  refine (Submodule.eq_of_le_of_finrank_eq reedSolomon_two_le_dual_three ?_).symm
  have h1 := finrank_dual_add_finrank (reedSolomon (id : ZMod 5 → ZMod 5) 3)
  rw [finrank_reedSolomon Function.injective_id (by simp)] at h1
  rw [finrank_reedSolomon Function.injective_id (by simp)]
  simp only [ZMod.card] at h1
  omega

/-- `RS₃^⊥ ≤ RS₃` over all five points of `GF(5)`. -/
theorem dual_reedSolomon_three_le :
    (reedSolomon (id : ZMod 5 → ZMod 5) 3).dual ≤ reedSolomon (id : ZMod 5 → ZMod 5) 3 :=
  dual_reedSolomon_three ▸ reedSolomon_mono id (by norm_num)

/-- **The `q = 5` variant of the polynomial `[[5, 1, 3]]_q` code** (Gottesman, Section 8.3.2,
p. 138: "There is also a variant with `q = 5`"): the polynomial codes need `n` distinct nonzero
evaluation points, of which `GF(5)` has only four (`FiveRegister.not_exists_five_nodes`); using
all five points of `GF(5)`, including `0`, the CSS code of `C₁ = C₂ = RS₃` (polynomials of
degree less than three) is self-orthogonal, `RS₃^⊥ = RS₂ ≤ RS₃`. -/
noncomputable def polynomialFive : FieldStabCode 5 (ZMod 5) (ZMod 5) :=
  ofCSS dual_reedSolomon_three_le

theorem isTrue_polynomialFive : polynomialFive.IsTrue :=
  isTrue_ofCSS dual_reedSolomon_three_le

/-- The `q = 5` polynomial code encodes one register. -/
theorem numLogicalF_polynomialFive : polynomialFive.numLogicalF isTrue_polynomialFive = 1 := by
  have h := numLogicalF_ofCSS_add (p := 5) dual_reedSolomon_three_le
  rw [finrank_reedSolomon Function.injective_id (by simp)] at h
  simp only [ZMod.card] at h
  change polynomialFive.numLogicalF isTrue_polynomialFive + 5 = 3 + 3 at h
  omega

/-- The `q = 5` polynomial code has distance at least three: the Reed-Solomon code `RS₃` of
length five has distance three. -/
theorem distGE_three_polynomialFive : polynomialFive.DistGE 3 := by
  have hX : ∀ x ∈ reedSolomon (id : ZMod 5 → ZMod 5) 3,
      x ∉ (reedSolomon (id : ZMod 5 → ZMod 5) 3).dual → 3 ≤ hammingNorm x := by
    intro x hx hxn
    have hx0 : x ≠ 0 := fun h => hxn (h ▸ Submodule.zero_mem _)
    have := card_lt_hammingNorm_add_of_mem_reedSolomon Function.injective_id hx hx0
    simp only [ZMod.card] at this
    omega
  exact distGE_ofCSS dual_reedSolomon_three_le hX hX

/-- **The `q = 5` polynomial code is a `[[5, 1, 3]]_5` code**: its distance is exactly three,
attained by `X^(x)` for the evaluations `x = (0, 0, 2, 1, 2)` of `X² - X`. -/
theorem distance_polynomialFive : polynomialFive.distance = 3 := by
  refine le_antisymm ?_ (le_distance_iff.2 distGE_three_polynomialFive)
  set x : ZMod 5 → ZMod 5 :=
    (![0, -1, 1] : Fin 3 → ZMod 5) ᵥ* Matrix.of fun (i : Fin 3) (j : ZMod 5) => id j ^ (i : ℕ)
  have hx : x ∈ reedSolomon (id : ZMod 5 → ZMod 5) 3 := by
    rw [reedSolomon_eq_ofGenerator, mem_ofGenerator]
    exact ⟨_, rfl⟩
  have hw : hammingNorm x = 3 := by decide
  have hxn : x ∉ (reedSolomon (id : ZMod 5 → ZMod 5) 3).dual := by
    rw [dual_reedSolomon_three]
    intro h
    have h0 : x ≠ 0 := fun h0 => by rw [h0, hammingNorm_zero] at hw; exact absurd hw (by norm_num)
    have := card_lt_hammingNorm_add_of_mem_reedSolomon Function.injective_id h h0
    simp only [ZMod.card] at this
    omega
  have h := distance_le_weight (S := polynomialFive) (v := Symp.mk x 0)
    ((mem_traceDual_hat_ofCSS dual_reedSolomon_three_le).2 ⟨hx, Submodule.zero_mem _⟩)
    (by
      rw [polynomialFive, hat_ofCSS, Submodule.restrictScalars_mem, Symp.mem_cssSubspace,
        Symp.x_mk]
      exact fun h => hxn h.1)
  rwa [weight_mk_zero_right, hw] at h

/-- The code space of the `q = 5` polynomial code is a `((5, 5, 3))_5` code. -/
theorem hasParams_codeSpace_polynomialFive :
    QCode.HasParams (X := fun _ : ZMod 5 => ZMod 5) polynomialFive.codeSpace 5 3 := by
  refine ⟨?_, distGE_codeSpace_iff.2 distGE_three_polynomialFive⟩
  rw [polynomialFive.finrank_codeSpace_of_isTrue isTrue_polynomialFive,
    numLogicalF_polynomialFive, ZMod.card, pow_one]

end FieldStabCode

/-! ### The polynomial `[[5, 1, 3]]_q` code is not locally equivalent to Table 8.1 -/

namespace Symp

variable {K : Type*} [Field K] {ι : Type*}

/-- The symplectic form of register `j`: `z_j x'_j - x_j z'_j`. -/
def localForm (j : ι) (v w : Symp ι K) : K :=
  z v j * x w j - x v j * z w j

/-- The local map given by a permutation `π` of the registers and a `2 × 2` matrix `M j` on
each register, acting on `(x_j | z_j)`. For invertible `M j` this is the symplectic action of
a tensor product of single-register Clifford operators (`det M j = 1`), more generally of
`GL₂` transformations, followed by a permutation of the registers. -/
def localMap (π : ι ≃ ι) (M : ι → Matrix (Fin 2) (Fin 2) K) : Symp ι K →ₗ[K] Symp ι K where
  toFun v := mk (fun j => M j 0 0 * x v (π j) + M j 0 1 * z v (π j))
    (fun j => M j 1 0 * x v (π j) + M j 1 1 * z v (π j))
  map_add' v w := by
    apply ext_xz <;> funext j <;> simp only [x_mk, z_mk, map_add, Pi.add_apply] <;> ring
  map_smul' c v := by
    apply ext_xz <;> funext j <;>
      simp only [x_mk, z_mk, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- A local map multiplies each local form by the determinant. -/
theorem localForm_localMap (π : ι ≃ ι) (M : ι → Matrix (Fin 2) (Fin 2) K) (j : ι)
    (v w : Symp ι K) :
    localForm j (localMap π M v) (localMap π M w) = (M j).det * localForm (π j) v w := by
  simp only [localForm, localMap, LinearMap.coe_mk, AddHom.coe_mk, x_mk, z_mk, Matrix.det_fin_two]
  ring

/-- `V` contains two linearly independent vectors on which every local form vanishes: the
invariant shared by all CSS codes (two independent `X`-type stabilizers). -/
def HasLocalIsotropicPair (V : Submodule K (Symp ι K)) : Prop :=
  ∃ u ∈ V, ∃ w ∈ V, LinearIndependent K ![u, w] ∧ ∀ j, localForm j u w = 0

/-- Two subspaces are **locally equivalent** when a local map with invertible blocks maps the
first onto the second. -/
def LocallyEquivalent (V W : Submodule K (Symp ι K)) : Prop :=
  ∃ (π : ι ≃ ι) (M : ι → Matrix (Fin 2) (Fin 2) K), (∀ j, (M j).det ≠ 0) ∧
    V.map (localMap π M) = W

private theorem linearIndependent_pair_of_map {f : Symp ι K →ₗ[K] Symp ι K} {u w : Symp ι K}
    (h : LinearIndependent K ![f u, f w]) : LinearIndependent K ![u, w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  exact h s t (by rw [← map_smul, ← map_smul, ← map_add, hst, map_zero])

/-- **The invariant transfers along local equivalences, in both directions.** -/
theorem LocallyEquivalent.hasLocalIsotropicPair_iff {V W : Submodule K (Symp ι K)}
    (h : LocallyEquivalent V W) : HasLocalIsotropicPair W → HasLocalIsotropicPair V := by
  obtain ⟨π, M, hM, rfl⟩ := h
  rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, hind, hform⟩
  refine ⟨u, hu, w, hw, linearIndependent_pair_of_map hind, fun j => ?_⟩
  have := hform (π.symm j)
  rw [localForm_localMap, Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (hM _)

end Symp

namespace Symp

variable {K : Type*} [Field K] {ι : Type*}

/-- A local map with invertible blocks is injective. -/
theorem localMap_injective {π : ι ≃ ι} {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hM : ∀ j, (M j).det ≠ 0) : Function.Injective (localMap π M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hj : ∀ j, x v (π j) = 0 ∧ z v (π j) = 0 := fun j => by
    have h1 := congrFun (congrArg x hv) j
    have h2 := congrFun (congrArg z hv) j
    simp only [localMap, LinearMap.coe_mk, AddHom.coe_mk, x_mk, z_mk, map_zero,
      Pi.zero_apply] at h1 h2
    have hd := hM j
    rw [Matrix.det_fin_two] at hd
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_left hd
      linear_combination M j 1 1 * h1 - M j 0 1 * h2
    · refine (mul_eq_zero.1 ?_).resolve_left hd
      linear_combination M j 0 0 * h2 - M j 1 0 * h1
  refine ext_xz (funext fun i => ?_) (funext fun i => ?_)
  · simpa using (hj (π.symm i)).1
  · simpa using (hj (π.symm i)).2

/-- The invariant transfers forward along local equivalences. -/
theorem LocallyEquivalent.hasLocalIsotropicPair {V W : Submodule K (Symp ι K)}
    (h : LocallyEquivalent V W) : HasLocalIsotropicPair V → HasLocalIsotropicPair W := by
  obtain ⟨π, M, hM, rfl⟩ := h
  rintro ⟨u, hu, w, hw, hind, hform⟩
  refine ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, ?_, fun j => ?_⟩
  · rw [LinearIndependent.pair_iff] at hind ⊢
    intro s t hst
    refine hind s t (localMap_injective (π := π) hM ?_)
    rw [map_add, map_smul, map_smul, hst, map_zero]
  · rw [localForm_localMap, hform, mul_zero]

end Symp

namespace FiveRegister

variable {K : Type*} [Field K]

theorem x_sum_smul_gen4 (a : Fin 4 → K) :
    Symp.x (∑ k, a k • gen4 K k) = ![a 0 - a 2, a 1 - a 3, a 2, a 3 - a 0, -a 1] := by
  funext j
  simp only [Fin.sum_univ_four]
  fin_cases j <;> simp [gen4, genSymp] <;> ring

theorem z_sum_smul_gen4 (a : Fin 4 → K) :
    Symp.z (∑ k, a k • gen4 K k) = ![-a 3, a 0, a 1 - a 0, a 2 - a 1, a 3 - a 2] := by
  funext j
  simp only [Fin.sum_univ_four]
  fin_cases j <;> simp [gen4, genSymp] <;> ring

/-- **Table 8.1 has no local isotropic pair when `t² + t - 1` has no root.** Writing two
stabilizer elements in the generators, `u = ∑ a_k g_k`, `w = ∑ b_k g_k`, the local forms are
`P₀₃ - P₂₃`, `P₀₁ - P₀₃`, `P₁₂ - P₀₂`, `P₂₃ + P₀₂ - P₁₃ - P₀₁`, `P₁₃ - P₁₂` in the Plücker
coordinates `P_kl = a_k b_l - a_l b_k`; with the Plücker relation they force
`P₀₁² + P₀₁ P₀₂ - P₀₂² = 0`, hence all `P_kl = 0`, and `u, w` are dependent. -/
theorem not_hasLocalIsotropicPair (hK : ∀ t : K, t * t + t - 1 ≠ 0) :
    ¬ Symp.HasLocalIsotropicPair (subspace K) := by
  rintro ⟨u, hu, w, hw, hind, hform⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  have hf : ∀ j, Symp.localForm j (∑ k, a k • gen4 K k) (∑ k, b k • gen4 K k) =
      ![-a 3, a 0, a 1 - a 0, a 2 - a 1, a 3 - a 2] j *
          ![b 0 - b 2, b 1 - b 3, b 2, b 3 - b 0, -b 1] j -
        ![a 0 - a 2, a 1 - a 3, a 2, a 3 - a 0, -a 1] j *
          ![-b 3, b 0, b 1 - b 0, b 2 - b 1, b 3 - b 2] j := fun j => by
    rw [Symp.localForm, x_sum_smul_gen4, z_sum_smul_gen4, x_sum_smul_gen4, z_sum_smul_gen4]
  have h0 : -a 3 * (b 0 - b 2) - (a 0 - a 2) * -b 3 = 0 := (hf 0).symm.trans (hform 0)
  have h1 : a 0 * (b 1 - b 3) - (a 1 - a 3) * b 0 = 0 := (hf 1).symm.trans (hform 1)
  have h2 : (a 1 - a 0) * b 2 - a 2 * (b 1 - b 0) = 0 := (hf 2).symm.trans (hform 2)
  have h4 : (a 3 - a 2) * -b 1 - -a 1 * (b 3 - b 2) = 0 := (hf 4).symm.trans (hform 4)
  set P01 := a 0 * b 1 - a 1 * b 0
  set P02 := a 0 * b 2 - a 2 * b 0
  set P03 := a 0 * b 3 - a 3 * b 0
  have hpl : P01 * P01 + P01 * P02 - P02 * P02 = 0 := by
    linear_combination P01 * h0 + (P01 + P02) * h1 + (P02 - P03) * h2 + P02 * h4
  have hP02 : P02 = 0 := by
    by_contra hne
    apply hK (P01 / P02)
    field_simp
    linear_combination hpl
  have hP01 : P01 = 0 := by
    rw [hP02] at hpl
    simp only [mul_zero, add_zero, sub_zero] at hpl
    exact mul_self_eq_zero.1 hpl
  have hP : ∀ k l : Fin 4, a k * b l = a l * b k := by
    have e03 : P03 = 0 := by linear_combination -h1 + hP01
    have e23 : a 2 * b 3 - a 3 * b 2 = 0 := by linear_combination -h0 + e03
    have e12 : a 1 * b 2 - a 2 * b 1 = 0 := by linear_combination h2 + hP02
    have e13 : a 1 * b 3 - a 3 * b 1 = 0 := by linear_combination h4 + e12
    have f01 : a 0 * b 1 = a 1 * b 0 := sub_eq_zero.1 hP01
    have f02 : a 0 * b 2 = a 2 * b 0 := sub_eq_zero.1 hP02
    have f03 : a 0 * b 3 = a 3 * b 0 := sub_eq_zero.1 e03
    have f12 : a 1 * b 2 = a 2 * b 1 := sub_eq_zero.1 e12
    have f13 : a 1 * b 3 = a 3 * b 1 := sub_eq_zero.1 e13
    have f23 : a 2 * b 3 = a 3 * b 2 := sub_eq_zero.1 e23
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | assumption | exact Eq.symm ‹_›
  rw [LinearIndependent.pair_iff] at hind
  by_cases ha : ∀ k, a k = 0
  · have := hind 1 0 (by simp [ha])
    exact one_ne_zero this.1
  · simp only [not_forall] at ha
    obtain ⟨k, hk⟩ := ha
    have hb : ∀ l, b l = b k / a k * a l := fun l => by
      field_simp
      linear_combination hP k l
    have := hind (b k / a k) (-1) (by
      rw [Finset.smul_sum, neg_one_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [smul_smul, hb l, add_neg_eq_zero])
    exact absurd this.2 (by norm_num)

end FiveRegister

namespace FieldStabCode

open LinearCode

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] {ι : Type}
  [Fintype ι]

/-- **The polynomial codes are locally CSS**: for `k₁ - k₂ ≥ 2` their stabilizer contains two
independent `X`-type elements (Gottesman, Section 8.3.2: "This code is a CSS code"). -/
theorem hasLocalIsotropicPair_polynomialCode [Finite F] {α : ι → F} (hinj : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) {k₁ k₂ : ℕ} (hk : k₂ ≤ k₁) (h2 : 2 ≤ k₁ - k₂)
    (hn : k₁ - k₂ ≤ Fintype.card ι) :
    Symp.HasLocalIsotropicPair
      ((polynomialCode (p := p) α h0 k₁ k₂ hk).hatF isTrue_polynomialCode) := by
  have hC : 1 < finrank F (lowVanishingCode α h0 k₁ k₂) := by
    rw [finrank_lowVanishingCode hinj h0 hn]
    omega
  have : Nontrivial (lowVanishingCode α h0 k₁ k₂) :=
    Module.nontrivial_of_finrank_pos (R := F) (M := lowVanishingCode α h0 k₁ k₂) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : lowVanishingCode α h0 k₁ k₂)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hC hx
  have hmem : ∀ c : lowVanishingCode α h0 k₁ k₂, Symp.mk (c : ι → F) 0 ∈
      (polynomialCode (p := p) α h0 k₁ k₂ hk).hatF isTrue_polynomialCode := fun c => by
    rw [mem_hatF, mem_hat_polynomialCode, Symp.x_mk, Symp.z_mk]
    exact ⟨c.property, Submodule.zero_mem _⟩
  refine ⟨_, hmem x, _, hmem y, ?_, fun j => ?_⟩
  · rw [LinearIndependent.pair_iff] at hxy ⊢
    intro s t hst
    refine hxy s t (Subtype.ext ?_)
    have := congrArg Symp.x hst
    simpa [Symp.smul_mk, Symp.mk_add] using this
  · simp [Symp.localForm]

/-- `7` is prime. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

attribute [local instance] fact_prime_seven

/-- The five nodes `1, 2, 3, 4, 5` of `GF(7)`. -/
def nodesSeven : Fin 5 → ZMod 7 := fun i => (i : ZMod 7) + 1

theorem nodesSeven_ne_zero : ∀ i, nodesSeven i ≠ 0 := by decide

theorem nodesSeven_injective : Function.Injective nodesSeven := by
  intro i j h
  revert i j
  decide

/-- **The polynomial `[[5, 1, 3]]_7` code is not equivalent to the code of Table 8.1**
(Gottesman, Section 8.3.2, p. 138: "Note that this code is not equivalent to the `[[5, 1, 3]]_q`
stabilizer in table 8.1"): no permutation of the registers combined with invertible
single-register transformations of `(x | z)` (in particular no local Clifford operation) maps
either stabilizer onto the other. The polynomial code contains two independent `X`-type
stabilizers, on which every single-register symplectic form vanishes; the Table 8.1 stabilizer
contains no such pair since `t² + t - 1` has no root in `GF(7)`.

**Remark:** the invariant does not separate the two codes for `q` with `t² + t - 1` reducible
(`q ≡ 0, ±1 mod 5`, for instance `q = 5, 11`); the formalization covers `q = 7`. -/
theorem not_locallyEquivalent_polynomialCode_fiveRegister :
    ¬ Symp.LocallyEquivalent (FiveRegister.subspace (ZMod 7))
        ((polynomialCode (p := 7) nodesSeven nodesSeven_ne_zero 3 1 (by norm_num)).hatF
          isTrue_polynomialCode) ∧
      ¬ Symp.LocallyEquivalent
        ((polynomialCode (p := 7) nodesSeven nodesSeven_ne_zero 3 1 (by norm_num)).hatF
          isTrue_polynomialCode) (FiveRegister.subspace (ZMod 7)) := by
  have hroot : ∀ t : ZMod 7, t * t + t - 1 ≠ 0 := by decide
  have hpair := hasLocalIsotropicPair_polynomialCode (p := 7) nodesSeven_injective
    nodesSeven_ne_zero (k₁ := 3) (k₂ := 1) (by norm_num) (by norm_num) (by simp)
  exact ⟨fun h => FiveRegister.not_hasLocalIsotropicPair hroot
      (h.hasLocalIsotropicPair_iff hpair),
    fun h => FiveRegister.not_hasLocalIsotropicPair hroot (h.hasLocalIsotropicPair hpair)⟩

end FieldStabCode

/-! ### A nice error basis with a non-Abelian index group (Section 8.1.3) -/

namespace NonAbelianNiceBasis

open Matrix

/-- The indices `(k, s, t)`: a shift `k ∈ ℤ/4` and a sign pattern `(s, t) ∈ (ℤ/2)²`. -/
abbrev Idx : Type := ZMod 4 × ZMod 2 × ZMod 2

/-- The sign functions `f_(s,t)(x) = (-1) ^ (s ⌊x / 2⌋ + t x)` on `ℤ/4`. They are not
characters of `ℤ/4` (for `s = 1`), and the shifts permute them up to sign. -/
def sgn (s t : ZMod 2) (x : ZMod 4) : ℤ :=
  if (s.val * (x.val / 2) + t.val * x.val) % 2 = 0 then 1 else -1

/-- The error operator `E_(k,s,t) = L_k D_(s,t)`, with `L_k |x⟩ = |x + k⟩` and
`D_(s,t) |x⟩ = f_(s,t)(x) |x⟩`, as an integer matrix. -/
def Eint (g : Idx) : Matrix (ZMod 4) (ZMod 4) ℤ :=
  Matrix.of fun y x => if y = x + g.1 then sgn g.2.1 g.2.2 x else 0

/-- The index of the product: `(k, s, t) (k', s', t') = (k + k', s + s', t + k' s + t')`; the shift
`L_k'` conjugates `D_(s,t)` to `± D_(s, t + k' s)`. -/
def mulIdx (g h : Idx) : Idx :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + (h.1.val : ZMod 2) * g.2.1 + h.2.2)

/-- The sign of the product. -/
def coeffInt (g h : Idx) : ℤ :=
  (Eint g * Eint h) (g.1 + h.1) 0

theorem Eint_mul : ∀ g h, Eint g * Eint h = coeffInt g h • Eint (mulIdx g h) := by
  -- Only one term of each entry of the product is nonzero; the kernel checks the entries.
  have key : ∀ (g h : Idx) (y x : ZMod 4),
      (Eint g * Eint h) y x = Eint g y (x + h.1) * Eint h (x + h.1) x := by
    intro g h y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (x + h.1)]
    · intro b _ hb
      simp [Eint, hb]
    · simp
  intro g h
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, coeffInt, key, key]
  revert g h y x
  decide +kernel

theorem transpose_Eint_mul_Eint : ∀ g, (Eint g)ᵀ * Eint g = 1 := by
  decide +kernel

theorem trace_transpose_Eint_mul : ∀ g h,
    ((Eint g)ᵀ * Eint h).trace = if g = h then 4 else 0 := by
  decide +kernel

theorem Eint_zero : Eint (0, 0, 0) = 1 := by
  decide +kernel

/-- The complex error operators. -/
noncomputable def E (g : Idx) : Matrix (ZMod 4) (ZMod 4) ℂ :=
  (Eint g).map (Int.cast : ℤ → ℂ)

theorem conjTranspose_E (g : Idx) : (E g)ᴴ = ((Eint g)ᵀ).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [E, conjTranspose_apply]

theorem conjTranspose_E_mul (g h : Idx) :
    (E g)ᴴ * E h = ((Eint g)ᵀ * Eint h).map (Int.cast : ℤ → ℂ) := by
  rw [conjTranspose_E, E]
  exact (Matrix.map_mul (L := (Eint g)ᵀ) (M := Eint h) (f := Int.castRingHom ℂ)).symm

/-- **A nice error basis on `ℂ⁴` (two qubits) with a non-Abelian index group** (Gottesman,
Section 8.1.3, p. 131: "for large `q`, there exist error groups with more exotic index groups,
including non-Abelian ones"): the sixteen operators `L_k D_(s,t)` are unitary, trace-orthogonal,
and closed under multiplication up to signs, and their index group is the semidirect product
`(ℤ/2)² ⋊ ℤ/4` in which the shift acts by `(s, t) ↦ (s, t + s)`. -/
noncomputable def basis : NiceErrorBasis Idx (ZMod 4) where
  E := E
  idx := (0, 0, 0)
  E_idx := by
    rw [E, Eint_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  mem_unitaryGroup g := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (E g)ᴴ * E g = 1
    rw [conjTranspose_E_mul, transpose_Eint_mul_Eint, Matrix.map_one _ Int.cast_zero Int.cast_one]
  trace_conjTranspose_mul g h := by
    rw [conjTranspose_E_mul]
    change (((Eint g)ᵀ * Eint h).map (Int.castAddHom ℂ)).trace = _
    rw [← AddMonoidHom.map_trace, trace_transpose_Eint_mul]
    split_ifs <;> simp
  card_eq := by simp
  mulIdx := mulIdx
  coeff g h := (coeffInt g h : ℂ)
  mul_eq g h := by
    ext i j
    have := congrFun (congrFun (Eint_mul g h) i) j
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [← Int.cast_mul, ← this, Int.cast_sum]
    simp

/-- **The index group of `basis` is not Abelian.** -/
theorem exists_mul_ne_mul : ∃ g h : basis.IndexGroup, g * h ≠ h * g :=
  ⟨basis.toIndex (1, 0, 0), basis.toIndex (0, 1, 0), by
    rw [← NiceErrorBasis.toIndex_mul, ← NiceErrorBasis.toIndex_mul]
    exact fun h => absurd (basis.toIndex.injective h) (by decide)⟩

end NonAbelianNiceBasis
