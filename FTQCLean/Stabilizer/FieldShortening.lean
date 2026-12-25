/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumMDSPure

/-!
# Shortening pure stabilizer codes

The third propagation rule of Calderbank, Rains, Shor and Sloane (*Quantum error correction via
codes over GF(4)*, Theorem 6(b)), over any finite field: a **pure** `[[n + m, k, d]]_q` code with
`d > m` gives a pure `[[n, k + m, d - m]]_q` code (`FieldStabCode.exists_shorten`,
`EvenFieldStabCode.exists_shorten`). For `m = 1` this is the rule
`[[n, k, d]] → [[n - 1, k + 1, d - 1]]`.

**Construction** (`Symp.exists_shorten`). Let `V ⊆ Symp (ι ⊕ κ)` be the stabilizer, with every
nonzero vector of `D = V^⊥` of weight at least `d > |κ|`. Keep the stabilizer elements that are
trivial on `κ` and restrict them to `ι`: `V' = fst (V ∩ ker snd)`.

* `fst` is injective on `V ∩ ker snd`, so `dim V' ≥ dim V - 2|κ|`.
* `fst` is injective on `D` as well: a vector of `D` supported on `κ` has weight at most `|κ| < d`,
  so it is `0`. And `fst (D) ⊆ V'^⊥`. Comparing dimensions, `dim V' = dim V - 2|κ|` and
  `fst (D) = V'^⊥`.
* So a nonzero `w ∈ V'^⊥` is `fst u` for some nonzero `u ∈ D`, and
  `weight w ≥ weight u - |κ| ≥ d - |κ|`.

With Rains' theorem (`Symp.weight_ge_of_mds`), shortening a quantum MDS code
`[[n, n - 2d + 2, d]]_q` with `k ≥ 1` gives a quantum MDS code `[[n - 1, n - 2d + 3, d - 1]]_q`
(`FieldStabCode.exists_shorten_mds`).
-/

open Module

namespace Symp

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq K]

omit [DecidableEq K] [Fintype ι] [Fintype κ] in
theorem finrank_map_of_injOn [Finite ι] [Finite κ] (f : Symp (ι ⊕ κ) K →ₗ[K] Symp ι K)
    (P : Submodule K (Symp (ι ⊕ κ) K)) (hf : ∀ u ∈ P, f u = 0 → u = 0) :
    finrank K (P.map f) = finrank K P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  have hker : LinearMap.ker (f.domRestrict P) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Subtype.ext (hf x.val x.property hx)
  rw [hker, finrank_bot, add_zero, LinearMap.range_domRestrict] at h
  exact h

/-- **Shortening.** If `V ⊆ Symp (ι ⊕ κ)` is isotropic and every nonzero vector of `V^⊥` has
weight at least `d > |κ|`, then the restriction to `ι` of the vectors of `V` trivial on `κ` is
isotropic of dimension `dim V - 2|κ|`, and every nonzero vector of its dual has weight at least
`d - |κ|`. -/
theorem exists_shorten {V : Submodule K (Symp (ι ⊕ κ) K)} (hV : IsIsotropic V) {d : ℕ}
    (hd : Fintype.card κ < d) (hpure : ∀ u ∈ dual V, u ≠ 0 → d ≤ weight u) :
    ∃ V' : Submodule K (Symp ι K), IsIsotropic V' ∧
      finrank K V' + 2 * Fintype.card κ = finrank K V ∧
      ∀ w ∈ dual V', w ≠ 0 → d ≤ weight w + Fintype.card κ := by
  set V₀ := V ⊓ LinearMap.ker (snd (ι := ι) (κ := κ) (K := K)) with hV₀
  set V' := V₀.map (fst (ι := ι) (κ := κ) (K := K)) with hV'
  have hfst0 : ∀ u : Symp (ι ⊕ κ) K, fst u = 0 → u = sumElim 0 (snd u) := fun u hu => by
    conv_lhs => rw [← sumElim_fst_snd u]
    rw [hu]
  -- `dim V' = dim V₀ ≥ dim V - 2|κ|`
  have hV'dim : finrank K V' = finrank K V₀ := by
    refine finrank_map_of_injOn _ _ fun u hu h0 => ?_
    rw [hfst0 u h0, (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hu).2)]
    funext j
    rcases j with (j | j) | (j | j) <;> rfl
  have hsnd : finrank K (LinearMap.ker (snd (ι := ι) (κ := κ) (K := K))) = 2 * Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker (snd (ι := ι) (κ := κ) (K := K))
    rw [LinearMap.range_eq_top.2 fun w => ⟨sumElim 0 w, snd_sumElim 0 w⟩, finrank_top,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_sum] at h
    omega
  have hV₀dim : finrank K V + 2 * Fintype.card ι ≤ finrank K V₀ + 2 * (Fintype.card ι +
      Fintype.card κ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V
      (LinearMap.ker (snd (ι := ι) (κ := κ) (K := K)))
    have h2 := Submodule.finrank_le (V ⊔ LinearMap.ker (snd (ι := ι) (κ := κ) (K := K)))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sum] at h2
    rw [← hV₀, hsnd] at h1
    omega
  -- `fst` maps `V^⊥` injectively into `V'^⊥`
  have hD : (dual V).map (fst (ι := ι) (κ := κ) (K := K)) ≤ dual V' := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_dual]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvV, hv0⟩ := Submodule.mem_inf.1 hv
    have h := form_eq_fst_snd v u
    rw [LinearMap.mem_ker.1 hv0, map_zero, LinearMap.zero_apply, add_zero,
      (mem_dual.1 hu) v hvV] at h
    exact h.symm
  have hinjD : ∀ u ∈ dual V, fst u = 0 → u = 0 := by
    intro u hu h0
    by_contra hne
    have h1 := hpure u hu hne
    have h2 := weight_sumElim (0 : Symp ι K) (snd u)
    rw [← hfst0 u h0, weight_zero, zero_add] at h2
    have h3 := weight_le_card (snd u)
    omega
  have hDdim := finrank_map_of_injOn _ _ hinjD
  have h1 := finrank_add_finrank_dual V
  have h2 := finrank_add_finrank_dual V'
  have h3 := Submodule.finrank_mono hD
  rw [Fintype.card_sum] at h1
  have hdim : finrank K V' + 2 * Fintype.card κ = finrank K V := by omega
  have hDeq : (dual V).map (fst (ι := ι) (κ := κ) (K := K)) = dual V' :=
    Submodule.eq_of_le_of_finrank_eq hD (by omega)
  refine ⟨V', ?_, hdim, ?_⟩
  · rw [isIsotropic_iff]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
    obtain ⟨hvV, hv0⟩ := Submodule.mem_inf.1 hv
    obtain ⟨hv'V, -⟩ := Submodule.mem_inf.1 hv'
    have h := form_eq_fst_snd v v'
    rw [LinearMap.mem_ker.1 hv0, map_zero, LinearMap.zero_apply, add_zero,
      (isIsotropic_iff.1 hV) v hvV v' hv'V] at h
    exact h.symm
  · intro w hw hw0
    rw [← hDeq] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    have hu0 : u ≠ 0 := fun h => hw0 (by rw [h, map_zero])
    have h1 := hpure u hu hu0
    have h2 := weight_sumElim (fst u) (snd u)
    rw [sumElim_fst_snd] at h2
    have h3 := weight_le_card (snd u)
    omega

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Shortening a pure `GF(q)` stabilizer code.** A true pure `[[n + m, k, d]]_q` code with
`d > m` (here `m = |κ|`) gives a true pure `[[n, k + m, d - m]]_q` code. -/
theorem exists_shorten (hp : Odd p) (S : FieldStabCode p F (ι ⊕ κ)) (hS : S.IsTrue) {d : ℕ}
    (hd : Fintype.card κ < d)
    (hpure : ∀ v ∈ Symp.traceDual p S.hat, v ≠ 0 → d ≤ Symp.weight v) :
    ∃ (U : FieldStabCode p F ι) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS + Fintype.card κ ∧
      (∀ v ∈ Symp.traceDual p U.hat, v ≠ 0 → d ≤ Symp.weight v + Fintype.card κ) ∧
      U.DistGE (d - Fintype.card κ) := by
  obtain ⟨V', hV', hdim, hpure'⟩ := Symp.exists_shorten (S.isIsotropic_hatF hS) hd
    fun u hu hu0 => hpure u (by rw [traceDual_hat_of_isTrue S hS]; exact hu) hu0
  have hT := isTrue_ofIsotropicF hp V' hV'
  have hpureU : ∀ v ∈ Symp.traceDual p (ofIsotropicF hp V' hV').hat, v ≠ 0 →
      d ≤ Symp.weight v + Fintype.card κ := by
    intro v hv hv0
    rw [traceDual_hat_of_isTrue _ hT, hatF_ofIsotropicF] at hv
    exact hpure' v hv hv0
  refine ⟨ofIsotropicF hp V' hV', hT, ?_, hpureU, ?_⟩
  · have h1 := (ofIsotropicF hp V' hV').rankF_add_numLogicalF hT
    rw [rankF_ofIsotropicF] at h1
    have h2 := S.rankF_add_numLogicalF hS
    rw [rankF, Fintype.card_sum] at h2
    omega
  · rw [distGE_iff_symp]
    intro v hv hw
    by_contra hvS
    have hv0 : v ≠ 0 := fun h => hvS (h ▸ Submodule.zero_mem _)
    have := hpureU v hv hv0
    omega

/-- **Shortening quantum MDS codes.** A true `[[n + 1, k, d]]_q` code with `k ≥ 1`, `d ≥ 2`,
`k + 2d = n + 3` and distance at least `d` gives a true pure `[[n, k + 1, d - 1]]_q` code, again
quantum MDS. -/
theorem exists_shorten_mds (hp : Odd p) (S : FieldStabCode p F (ι ⊕ Unit)) (hS : S.IsTrue)
    {d : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ S.numLogicalF hS)
    (hmds : S.numLogicalF hS + 2 * d = Fintype.card (ι ⊕ Unit) + 2) (h : S.DistGE d) :
    ∃ (U : FieldStabCode p F ι) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS + 1 ∧
      (∀ v ∈ Symp.traceDual p U.hat, v ≠ 0 → d ≤ Symp.weight v + 1) ∧ U.DistGE (d - 1) := by
  have hpure := (S.pure_of_mds hS hk hmds h).1
  have := exists_shorten hp S hS (d := d) (by rw [Fintype.card_unit]; omega) hpure
  simpa only [Fintype.card_unit] using this

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Shortening a pure `GF(2^m)` stabilizer code.** -/
theorem exists_shorten (S : EvenFieldStabCode F (ι ⊕ κ)) (hS : S.IsTrue) {d : ℕ}
    (hd : Fintype.card κ < d)
    (hpure : ∀ v ∈ Symp.traceDual 2 S.hat, v ≠ 0 → d ≤ Symp.weight v) :
    ∃ (U : EvenFieldStabCode F ι) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS + Fintype.card κ ∧
      (∀ v ∈ Symp.traceDual 2 U.hat, v ≠ 0 → d ≤ Symp.weight v + Fintype.card κ) ∧
      U.DistGE (d - Fintype.card κ) := by
  obtain ⟨V', hV', hdim, hpure'⟩ := Symp.exists_shorten (S.isIsotropic_hatF hS) hd
    fun u hu hu0 => hpure u (by rw [traceDual_hat_of_isTrue S hS]; exact hu) hu0
  have hT := isTrue_ofIsotropicF V' hV'
  have hpureU : ∀ v ∈ Symp.traceDual 2 (ofIsotropicF V' hV').hat, v ≠ 0 →
      d ≤ Symp.weight v + Fintype.card κ := by
    intro v hv hv0
    rw [traceDual_hat_of_isTrue _ hT, hatF_ofIsotropicF] at hv
    exact hpure' v hv hv0
  refine ⟨ofIsotropicF V' hV', hT, ?_, hpureU, ?_⟩
  · have h1 := (ofIsotropicF V' hV').rankF_add_numLogicalF hT
    rw [rankF_ofIsotropicF] at h1
    have h2 := S.rankF_add_numLogicalF hS
    rw [rankF, Fintype.card_sum] at h2
    omega
  · rw [distGE_iff_symp]
    intro v hv hw
    by_contra hvS
    have hv0 : v ≠ 0 := fun h => hvS (h ▸ Submodule.zero_mem _)
    have := hpureU v hv hv0
    omega

/-- **Shortening quantum MDS `GF(2^m)` codes.** -/
theorem exists_shorten_mds (S : EvenFieldStabCode F (ι ⊕ Unit)) (hS : S.IsTrue)
    {d : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ S.numLogicalF hS)
    (hmds : S.numLogicalF hS + 2 * d = Fintype.card (ι ⊕ Unit) + 2) (h : S.DistGE d) :
    ∃ (U : EvenFieldStabCode F ι) (hU : U.IsTrue),
      U.numLogicalF hU = S.numLogicalF hS + 1 ∧
      (∀ v ∈ Symp.traceDual 2 U.hat, v ≠ 0 → d ≤ Symp.weight v + 1) ∧ U.DistGE (d - 1) := by
  have hpure := (S.pure_of_mds hS hk hmds h).1
  have := exists_shorten S hS (d := d) (by rw [Fintype.card_unit]; omega) hpure
  simpa only [Fintype.card_unit] using this

end EvenFieldStabCode
