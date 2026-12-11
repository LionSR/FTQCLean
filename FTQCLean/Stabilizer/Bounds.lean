/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Stabilizer.Distance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Bounds on stabilizers by counting

Two bounds on the parameters of stabilizer codes that are proved by counting classes of Pauli
operators, with no Hilbert space: the quantum Hamming bound for stabilizers that are not
degenerate for the errors they correct, and the quantum Gilbert-Varshamov bound, which asserts
the existence of stabilizers with given parameters. The number of classes of Pauli operators of
weight `j` on `n` qubits is `n.choose j * 3 ^ j`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 7.1 (Theorem 7.1) and Section 7.2 (Theorem 7.2), pp. 109-111.

## Main statements

* `Symp.card_weight_eq`: the number of classes of Pauli operators of a given weight.
* `StabCode.hamming_bound`: the quantum Hamming bound for stabilizers (Theorem 7.2).
* `StabCode.exists_distGE_of_gilbertVarshamov`: the quantum Gilbert-Varshamov bound
  (Theorem 7.1).
-/

open Finset

/-- On `n` qubits there are `n.choose j * 3 ^ j` classes of Pauli operators of weight `j`
(Gottesman, eq. (7.12), p. 111, for qubits). -/
theorem Symp.card_weight_eq {ι : Type*} [Fintype ι] (j : ℕ) :
    Nat.card {v : Symp ι F2 // Symp.weight v = j} = (Fintype.card ι).choose j * 3 ^ j := by
  classical
  let e : Symp ι F2 ≃ (ι → F2 × F2) :=
    { toFun := fun v i => (v (Sum.inl i), v (Sum.inr i))
      invFun := fun f => Sum.elim (fun i => (f i).1) (fun i => (f i).2)
      left_inv := fun v => funext fun x => by cases x <;> rfl
      right_inv := fun f => funext fun i => rfl }
  have hw : ∀ v : Symp ι F2, Symp.weight v = hammingNorm (e v) := fun v => by
    simp only [Symp.weight, Symp.support, hammingNorm]
    congr 1
    ext i
    by_cases h1 : v (Sum.inl i) = 0 <;> simp [e, h1]
  have e' : {v : Symp ι F2 // Symp.weight v = j} ≃ {y : ι → F2 × F2 // hammingNorm y = j} :=
    Equiv.subtypeEquiv e fun v => by rw [hw v]
  rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_subtype, card_hammingNorm_eq,
    Fintype.card_prod, ZMod.card, mul_comm]

/-- On `n` qubits there are `∑ j < d, n.choose j * 3 ^ j` classes of Pauli operators of weight
less than `d`. -/
theorem Symp.card_weight_lt {ι : Type*} [Fintype ι] (d : ℕ) :
    Nat.card {v : Symp ι F2 // Symp.weight v < d} =
      ∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := Symp.weight) (t := range d)
      (fun v hv => by simpa using hv)]
  refine sum_congr rfl fun j hj => ?_
  rw [← Symp.card_weight_eq (ι := ι) j, Nat.card_eq_fintype_card, Fintype.card_subtype,
    filter_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
  omega

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The quantum Hamming bound for stabilizers: a stabilizer on `n` qubits with `k` encoded
qubits and distance at least `2 t + 1` that is not degenerate for errors of weight at most `t`
satisfies `(∑ j ≤ t, n.choose j * 3 ^ j) * 2 ^ k ≤ 2 ^ n` (Gottesman, Theorem 7.2, p. 111, for
stabilizer codes on qubits). -/
theorem hamming_bound {S : StabCode ι} {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (hn : ¬ S.IsDegenerateFor t) :
    (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical ≤
      2 ^ Fintype.card ι := by
  classical
  obtain ⟨M, hM⟩ := S.exists_isBasis
  let f : {v : Symp ι F2 // Symp.weight v < t + 1} → (Fin S.rank → F2) :=
    fun v => Pauli.syndrome M (GenPauli.ofSymp v.val)
  have hf : Function.Injective f := fun v w hvw => by
    have hv : (GenPauli.ofSymp v.val : Pauli ι).weight ≤ t := by
      rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
      exact Nat.lt_succ_iff.1 v.property
    have hw : (GenPauli.ofSymp w.val : Pauli ι).weight ≤ t := by
      rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
      exact Nat.lt_succ_iff.1 w.property
    have hEq := syndrome_injOn_of_not_isDegenerateFor hM.isGeneratedBy hd hn hv hw hvw
    rw [GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp] at hEq
    exact Subtype.ext hEq
  have hle : ∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j ≤ 2 ^ S.rank := by
    rw [← Symp.card_weight_lt (ι := ι) (t + 1)]
    calc Nat.card {v : Symp ι F2 // Symp.weight v < t + 1}
        ≤ Nat.card (Fin S.rank → F2) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective f hf
      _ = 2 ^ S.rank := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  calc (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical
      ≤ 2 ^ S.rank * 2 ^ S.numLogical := Nat.mul_le_mul_right _ hle
    _ = 2 ^ Fintype.card ι := by rw [← pow_add, S.rank_add_numLogical]

/-- Every isotropic subspace of the symplectic space is the space of classes of some stabilizer. -/
private theorem exists_stabCode_hat_eq {V : Submodule F2 (Symp ι F2)} (hV : Symp.IsIsotropic V) :
    ∃ S : StabCode ι, S.hat = V := by
  let b := Module.finBasis F2 V
  let M : Fin (Module.finrank F2 V) → Pauli ι := fun i => Pauli.herm (b i).val
  have hH : ∀ i, (M i).IsHermitian := fun i => Pauli.isHermitian_herm _
  have hc : ∀ i j, Commute (M i) (M j) := fun i j => by
    rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
    exact Symp.isIsotropic_iff.1 hV _ (b i).property _ (b j).property
  have hfun : (fun i => (M i).toSymp) = V.subtype ∘ b := funext fun i => Pauli.toSymp_herm _
  have hi : GenPauli.IsIndependent M := by
    rw [GenPauli.isIndependent_iff, hfun]
    exact b.linearIndependent.map' V.subtype V.ker_subtype
  refine ⟨ofGenerators M hH hc hi, ?_⟩
  rw [(ofGenerators_isBasis M hH hc hi).isGeneratedBy.hat_eq, hfun, Set.range_comp,
    Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- For any `r ≤ |ι|`, there exists an isotropic subspace of `Symp ι F2` of dimension `r`. -/
private theorem exists_isIsotropic_finrank_eq {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ V : Submodule F2 (Symp ι F2), Symp.IsIsotropic V ∧ Module.finrank F2 V = r := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin r → ι := fun j => e (Fin.castLE hr j)
  have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective hr)
  let u : Fin r → Symp ι F2 := fun j => Symp.mk 0 (Pi.single (f j) 1)
  have hli : LinearIndependent F2 u := by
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
  refine ⟨Submodule.span F2 (Set.range u), ?_, ?_⟩
  · rw [Symp.IsIsotropic, LinearMap.BilinForm.isTotallyIsotropic_span_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp [u]
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- For any two nonzero vectors of `Symp ι F2`, there is a linear automorphism preserving
`Symp.form` that maps the first to the second. -/
private theorem exists_sympEquiv_apply_eq {v w : Symp ι F2} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ f : Symp ι F2 ≃ₗ[F2] Symp ι F2,
      (∀ a b, Symp.form (f a) (f b) = Symp.form a b) ∧ f v = w := by
  classical
  have mkFam : ∀ u : Symp ι F2, u ≠ 0 →
      ∃ x : Symp ι F2, Symp.form.IsSymplecticFamily (fun _ : Unit => x) (fun _ : Unit => u) := by
    intro u hu
    obtain ⟨x, hx⟩ := LinearMap.BilinForm.exists_forall_apply_eq Symp.form_nondegenerate
      (fun _ : Unit => u) (linearIndependent_unique_iff.2 hu) (fun _ => (1 : F2))
    exact ⟨x, ⟨fun _ _ => Symp.form_self x, fun _ _ => Symp.form_self u,
      fun _ => hx (), fun _ _ h => absurd rfl h⟩⟩
  obtain ⟨x, hx⟩ := mkFam v hv
  obtain ⟨y, hy⟩ := mkFam w hw
  obtain ⟨m, x', z', hfv, hcard_v⟩ :=
    hx.exists_extend_basis Symp.form_nondegenerate Symp.form_isAlt
  obtain ⟨m', y', w', hfw, hcard_w⟩ :=
    hy.exists_extend_basis Symp.form_nondegenerate Symp.form_isAlt
  have hm : m' = m := by omega
  subst m'
  have hcard : Module.finrank F2 (Symp ι F2) = 2 * Fintype.card (Unit ⊕ Fin m) := by
    simpa [Fintype.card_sum] using hcard_v
  let bv := hfv.basis Symp.form_isAlt hcard
  let bw := hfw.basis Symp.form_isAlt hcard
  let f : Symp ι F2 ≃ₗ[F2] Symp ι F2 := bv.equiv bw (Equiv.refl _)
  have hbasis : ∀ i j, Symp.form (bw i) (bw j) = Symp.form (bv i) (bv j) := by
    rintro (i | i) (j | j)
    · simp [bv, bw, hfv.apply_x_x, hfw.apply_x_x]
    · simp [bv, bw, hfv.apply_x_z Symp.form_isAlt, hfw.apply_x_z Symp.form_isAlt]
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

/-- The quantum Gilbert-Varshamov bound: if `2 ^ k * ∑ j < d, n.choose j * 3 ^ j ≤ 2 ^ n` then
some stabilizer on `n` qubits has `k` encoded qubits and distance at least `d` (Gottesman,
Theorem 7.1, p. 109).

**Book ambiguity:** the counting argument of the book divides by `4 ^ k - 1` and so needs
`1 ≤ k`. For `k = 0` the statement holds here because the distance of a stabilizer with no
encoded qubit is `⊤`. The hypothesis `k ≤ n` is needed only for `d = 0`, where the sum is
empty. -/
theorem exists_distGE_of_gilbertVarshamov {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : 2 ^ k * ∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j ≤ 2 ^ Fintype.card ι) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  classical
  set n := Fintype.card ι
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨V, hViso, hVdim⟩ := exists_isIsotropic_finrank_eq (ι := ι) (le_refl n)
    obtain ⟨S, hS⟩ := exists_stabCode_hat_eq hViso
    have hnum : S.numLogical = 0 := by
      have h1 := S.rank_add_numLogical
      rw [rank, hS, hVdim] at h1
      omega
    exact ⟨S, hnum, le_distance_iff.1 (by rw [distance_eq_top_iff.2 hnum]; exact le_top)⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · obtain ⟨V, hViso, hVdim⟩ := exists_isIsotropic_finrank_eq (ι := ι) (Nat.sub_le n k)
    obtain ⟨S, hS⟩ := exists_stabCode_hat_eq hViso
    have hnum : S.numLogical = k := by
      have h1 := S.rank_add_numLogical
      rw [rank, hS, hVdim] at h1
      omega
    exact ⟨S, hnum, distGE_zero S⟩
  have : Finite (Submodule F2 (Symp ι F2)) := Finite.of_injective _ SetLike.coe_injective
  let : Fintype (Submodule F2 (Symp ι F2)) := Fintype.ofFinite _
  let ℐ : Finset (Submodule F2 (Symp ι F2)) :=
    univ.filter fun V => Symp.IsIsotropic V ∧ Module.finrank F2 V = n - k
  have hℐ_pos : 0 < #ℐ := by
    obtain ⟨V, hViso, hVdim⟩ := exists_isIsotropic_finrank_eq (ι := ι) (Nat.sub_le n k)
    exact Finset.card_pos.2 ⟨V, mem_filter.2 ⟨mem_univ _, hViso, hVdim⟩⟩
  let NZ : Finset (Symp ι F2) := univ.erase 0
  have hNZ_card : #NZ = 2 ^ (2 * n) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, Pauli.card_symp]
  have hNZ_nonempty : NZ.Nonempty := by
    rw [← Finset.card_pos, hNZ_card]
    have : 2 ^ 2 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨v₀, hv₀_mem⟩ := hNZ_nonempty
  have hv₀ : v₀ ≠ 0 := (mem_erase.1 hv₀_mem).1
  let countV : Symp ι F2 → ℕ := fun v => #(ℐ.filter fun V => v ∈ Symp.dual V ∧ v ∉ V)
  have hcount_eq : ∀ v : Symp ι F2, v ≠ 0 → countV v = countV v₀ := by
    intro v hv
    obtain ⟨f, hf, hfv⟩ := exists_sympEquiv_apply_eq hv hv₀
    have hfsymm : ∀ a b, Symp.form (f.symm a) (f.symm b) = Symp.form a b := fun a b => by
      rw [← hf, f.apply_symm_apply, f.apply_symm_apply]
    have hmap_mem : ∀ (g : Symp ι F2 ≃ₗ[F2] Symp ι F2) (V : Submodule F2 (Symp ι F2)) x,
        x ∈ V.map g.toLinearMap ↔ g.symm x ∈ V := fun g V x => by
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa using hu
      · intro hx
        exact ⟨g.symm x, hx, g.apply_symm_apply x⟩
    have hmap_iso : ∀ (g : Symp ι F2 ≃ₗ[F2] Symp ι F2),
        (∀ a b, Symp.form (g a) (g b) = Symp.form a b) →
        ∀ V : Submodule F2 (Symp ι F2),
          Symp.IsIsotropic V → Symp.IsIsotropic (V.map g.toLinearMap) := by
      intro g hg V hV
      rw [Symp.isIsotropic_iff]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap]
      rw [hg]
      exact Symp.isIsotropic_iff.1 hV a ha b hb
    have hmap_dual : ∀ (g : Symp ι F2 ≃ₗ[F2] Symp ι F2),
        (∀ a b, Symp.form (g a) (g b) = Symp.form a b) →
        ∀ (V : Submodule F2 (Symp ι F2)) u,
          u ∈ Symp.dual V → g u ∈ Symp.dual (V.map g.toLinearMap) := by
      intro g hg V u hu
      rintro _ ⟨a, ha, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap]
      rw [hg]
      exact hu a ha
    refine card_nbij' (Submodule.map f.toLinearMap) (Submodule.map f.symm.toLinearMap) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [mem_coe, mem_filter, ℐ, mem_univ, true_and] at hV ⊢
      refine ⟨⟨hmap_iso f hf V hV.1.1, by rw [LinearEquiv.finrank_map_eq, hV.1.2]⟩, ?_, ?_⟩
      · rw [← hfv]
        exact hmap_dual f hf V v hV.2.1
      · rw [hmap_mem, ← hfv, f.symm_apply_apply]
        exact hV.2.2
    · intro V hV
      simp only [mem_coe, mem_filter, ℐ, mem_univ, true_and] at hV ⊢
      have hfv' : f.symm v₀ = v := by rw [← hfv, f.symm_apply_apply]
      refine ⟨⟨hmap_iso f.symm hfsymm V hV.1.1, by rw [LinearEquiv.finrank_map_eq, hV.1.2]⟩,
        ?_, ?_⟩
      · rw [← hfv']
        exact hmap_dual f.symm hfsymm V v₀ hV.2.1
      · rw [hmap_mem, LinearEquiv.symm_symm, hfv]
        exact hV.2.2
    · intro V _
      ext x
      simp
    · intro V _
      ext x
      simp
  have hfiber_V : ∀ V ∈ ℐ,
      #(NZ.filter fun v => v ∈ Symp.dual V ∧ v ∉ V) = 2 ^ (n + k) - 2 ^ (n - k) := by
    intro V hV
    simp only [ℐ, mem_filter, mem_univ, true_and] at hV
    have hV_le : V ≤ Symp.dual V := Symp.isIsotropic_iff_le_dual.1 hV.1
    have hsub : (univ.filter fun v : Symp ι F2 => v ∈ V) ⊆
        (univ.filter fun v : Symp ι F2 => v ∈ Symp.dual V) :=
      fun v hv => mem_filter.2 ⟨mem_univ _, hV_le (mem_filter.1 hv).2⟩
    have heq : (NZ.filter fun v => v ∈ Symp.dual V ∧ v ∉ V) =
        (univ.filter fun v : Symp ι F2 => v ∈ Symp.dual V) \
          (univ.filter fun v : Symp ι F2 => v ∈ V) := by
      ext v
      simp only [NZ, mem_filter, mem_erase, mem_univ, and_true, true_and, mem_sdiff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun h0 => h2 (h0 ▸ zero_mem V), h1, h2⟩
    rw [heq, card_sdiff_of_subset hsub]
    have hcard_sub : ∀ W : Submodule F2 (Symp ι F2),
        #(univ.filter fun v : Symp ι F2 => v ∈ W) = 2 ^ Module.finrank F2 W := fun W => by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]
    rw [hcard_sub (Symp.dual V), hcard_sub V, hV.2]
    have hdual_dim : Module.finrank F2 (Symp.dual V) = n + k := by
      have := Symp.finrank_add_finrank_dual V
      omega
    rw [hdual_dim]
  have hdouble : #ℐ * (2 ^ (n + k) - 2 ^ (n - k)) = (2 ^ (2 * n) - 1) * countV v₀ :=
    calc #ℐ * (2 ^ (n + k) - 2 ^ (n - k))
        = ∑ V ∈ ℐ, #(NZ.filter fun v => v ∈ Symp.dual V ∧ v ∉ V) := by
          rw [sum_congr rfl hfiber_V, sum_const, smul_eq_mul]
      _ = ∑ V ∈ ℐ, ∑ v ∈ NZ, if v ∈ Symp.dual V ∧ v ∉ V then 1 else 0 :=
          sum_congr rfl fun _ _ => by rw [card_filter]
      _ = ∑ v ∈ NZ, ∑ V ∈ ℐ, if v ∈ Symp.dual V ∧ v ∉ V then 1 else 0 := sum_comm
      _ = ∑ v ∈ NZ, countV v := sum_congr rfl fun _ _ => by rw [← card_filter]
      _ = ∑ _v ∈ NZ, countV v₀ := sum_congr rfl fun v hv => hcount_eq v (mem_erase.1 hv).1
      _ = (2 ^ (2 * n) - 1) * countV v₀ := by rw [sum_const, smul_eq_mul, hNZ_card]
  set S_d := ∑ j ∈ range d, n.choose j * 3 ^ j
  have hSd_pos : 1 ≤ S_d := by
    calc 1 = n.choose 0 * 3 ^ 0 := by simp
      _ ≤ S_d := Finset.single_le_sum (f := fun j => n.choose j * 3 ^ j)
          (fun _ _ => Nat.zero_le _) (mem_range.2 hdpos)
  let E : Finset (Symp ι F2) := univ.filter fun v => v ≠ 0 ∧ Symp.weight v < d
  have hE_card : #E = S_d - 1 := by
    have hE_eq : E = (univ.filter fun v : Symp ι F2 => Symp.weight v < d).erase 0 := by
      ext v
      simp [E, and_comm]
    have h0_mem : (0 : Symp ι F2) ∈ univ.filter fun v : Symp ι F2 => Symp.weight v < d := by
      simpa using hdpos
    rw [hE_eq, card_erase_of_mem h0_mem, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Symp.card_weight_lt]
  let Bad : Finset (Submodule F2 (Symp ι F2)) :=
    E.biUnion fun v => ℐ.filter fun V => v ∈ Symp.dual V ∧ v ∉ V
  have hBad_le : #Bad ≤ (S_d - 1) * countV v₀ :=
    calc #Bad
        ≤ ∑ v ∈ E, countV v := card_biUnion_le
      _ = ∑ _v ∈ E, countV v₀ := sum_congr rfl fun v hv => hcount_eq v (mem_filter.1 hv).2.1
      _ = (S_d - 1) * countV v₀ := by rw [sum_const, smul_eq_mul, hE_card]
  have hineq : (S_d - 1) * (2 ^ (n + k) - 2 ^ (n - k)) < 2 ^ (2 * n) - 1 := by
    have h1 : (S_d - 1) * (2 ^ (n + k) - 2 ^ (n - k)) ≤ (S_d - 1) * 2 ^ (n + k) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (S_d - 1) * 2 ^ (n + k) + 2 ^ (n + k) = S_d * 2 ^ (n + k) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hSd_pos]
    have h3 : S_d * 2 ^ (n + k) ≤ 2 ^ (2 * n) :=
      calc S_d * 2 ^ (n + k)
          = 2 ^ n * (2 ^ k * S_d) := by rw [pow_add]; ring
        _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ h
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    have h4 : 1 < 2 ^ (n + k) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hBad_lt : #Bad < #ℐ := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (2 * n) - 1) ?_
    calc (2 ^ (2 * n) - 1) * #Bad
        ≤ (2 ^ (2 * n) - 1) * ((S_d - 1) * countV v₀) := Nat.mul_le_mul_left _ hBad_le
      _ = (S_d - 1) * ((2 ^ (2 * n) - 1) * countV v₀) := by ring
      _ = (S_d - 1) * (#ℐ * (2 ^ (n + k) - 2 ^ (n - k))) := by rw [← hdouble]
      _ = #ℐ * ((S_d - 1) * (2 ^ (n + k) - 2 ^ (n - k))) := by ring
      _ < #ℐ * (2 ^ (2 * n) - 1) := Nat.mul_lt_mul_of_pos_left hineq hℐ_pos
      _ = (2 ^ (2 * n) - 1) * #ℐ := mul_comm _ _
  obtain ⟨V, hVℐ, hVBad⟩ := exists_mem_notMem_of_card_lt_card hBad_lt
  simp only [ℐ, mem_filter, mem_univ, true_and] at hVℐ
  obtain ⟨S, hS⟩ := exists_stabCode_hat_eq hVℐ.1
  refine ⟨S, ?_, ?_⟩
  · have h1 := S.rank_add_numLogical
    rw [rank, hS, hVℐ.2] at h1
    omega
  · rw [distGE_iff_symp, hS]
    intro v hvD hvw
    by_cases hv0 : v = 0
    · exact hv0 ▸ zero_mem V
    · by_contra hvV
      apply hVBad
      exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv0, hvw⟩,
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hVℐ⟩, hvD, hvV⟩⟩

end StabCode
