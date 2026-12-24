/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Symplectic.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Counting in the symplectic space and the Gilbert-Varshamov argument

The symplectic space `Symp ι K` over a finite field `K` with `q` elements: the number of vectors
of a given weight, the transitivity of the symplectic group on nonzero vectors, and the averaging
argument of the quantum Gilbert-Varshamov bound. The bounds for stabilizer codes on qubits, on
qudits of prime dimension and on registers of prime-power dimension are instances.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 7.1 (Theorem 7.1), pp. 109-111.

## Main statements

* `Symp.card_weight_eq_of_field`, `Symp.card_weight_lt_of_field`: the number of symplectic vectors
  of a given weight, and of weight less than `d`.
* `Symp.exists_symplectic_apply_eq`: the symplectic group is transitive on nonzero vectors.
* `Symp.exists_isIsotropic_avoiding`: the averaging argument, for any set of nonzero vectors.
* `Symp.exists_isIsotropic_of_gilbertVarshamov`: the Gilbert-Varshamov bound, symplectic form.
-/

open Module Finset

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
  have mkFam : ∀ u : Symp ι K, u ≠ 0 →
      ∃ x : Symp ι K, form.IsSymplecticFamily (fun _ : Unit => x) (fun _ : Unit => u) := by
    intro u hu
    obtain ⟨x, hx⟩ := LinearMap.BilinForm.exists_forall_apply_eq form_nondegenerate
      (fun _ : Unit => u) (linearIndependent_unique_iff.2 hu) (fun _ => (1 : K))
    exact ⟨x, ⟨fun _ _ => form_self x, fun _ _ => form_self u, fun _ => hx (),
      fun _ _ h => absurd rfl h⟩⟩
  obtain ⟨x, hx⟩ := mkFam v hv
  obtain ⟨y, hy⟩ := mkFam w hw
  obtain ⟨m, x', z', hfv, hcard_v⟩ := hx.exists_extend_basis form_nondegenerate form_isAlt
  obtain ⟨m', y', w', hfw, hcard_w⟩ := hy.exists_extend_basis form_nondegenerate form_isAlt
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
