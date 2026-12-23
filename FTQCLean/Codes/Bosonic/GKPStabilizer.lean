/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPDistance
import FTQCLean.Stabilizer.Distance

/-!
# GKP codes from qubit stabilizer codes

Concatenating a qubit stabilizer code on `n` qubits with the square GKP qubit code on each of
`n` modes gives a GKP code on `n` modes. Its stabilizer lattice is obtained from the
symplectic subspace `V = S.hat ⊆ F₂^{2n}` of the stabilizer by "Construction A":

`Λ(V) = { v / √2 : v ∈ ℤ^{2n}, v mod 2 ∈ V }`

(arXiv:quant-ph/0008040v3, §V; Harrington, PhD thesis, Caltech 2004, §4.3; Conrad, Eisert,
Seifert, arXiv:2109.14645v2, §4.1, eq. (52)). The lattice contains `√2 ℤ^{2n}`, the stabilizer
lattice of the `n` single-mode square codes, and lies in `ℤ^{2n} / √2`.

We prove, for any symplectic subspace `V`:

* `Λ(V)` is symplectically integral when `V` is isotropic, and `Λ(V)^⊥ = Λ(V^⊥)`;
* `[Λ(V^⊥) : Λ(V)] = 2^{dim V^⊥ - dim V}`; for a stabilizer code with `k` logical qubits this is
  `4^k = (2^k)²`, so the concatenated code encodes `k` qubits;
* every vector of `Λ(V^⊥) \ Λ(V)` has squared length at least `w/2`, where `w` is the least weight
  of an element of `V^⊥ \ V`; for a stabilizer code of distance at least `d` the GKP code has
  distance at least `√(d/2)`, so the concatenated code corrects every shift of length below
  `√(d/2)/2`.

## Main definitions

* `GKP.reduceMod2`, `GKP.embedHalf`: reduction of an integer vector mod 2 and the scaling
  `v ↦ v/√2` into phase space.
* `GKP.constructionA V`: the lattice `Λ(V)`.

## Main statements

* `GKP.constructionA_isIntegral`: for isotropic `V`, `ω(x, y) ∈ ℤ` on `Λ(V)`.
* `GKP.symplecticDual_constructionA`: `Λ(V)^⊥ = Λ(V^⊥)`.
* `GKP.relIndex_constructionA`: `[Λ(W) : Λ(V)] = 2^{dim W - dim V}` for `V ≤ W`.
* `GKP.StabCode.relIndex_gkp`: `[Λ(S.hat)^⊥ : Λ(S.hat)] = (2^k)²`.
* `GKP.StabCode.distGE_gkp`: if `S.DistGE d` then the GKP code has distance at least `√(d/2)`.
-/

open Module

namespace GKP

variable {ι : Type*}

/-! ## Integer vectors, their reduction mod 2, and their scaling into phase space -/

/-- Reduction of an integer symplectic vector mod 2. -/
def reduceMod2 : Symp ι ℤ →+ Symp ι F2 where
  toFun v i := (v i : F2)
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp

@[simp] theorem reduceMod2_apply (v : Symp ι ℤ) (i : ι ⊕ ι) : reduceMod2 v i = (v i : F2) := rfl

theorem reduceMod2_surjective : Function.Surjective (reduceMod2 (ι := ι)) := by
  intro w
  refine ⟨fun i => (w i).val, ?_⟩
  funext i
  simp

/-- The scaling `v ↦ v / √2` of an integer vector into phase space. -/
noncomputable def embedHalf : Symp ι ℤ →+ Symp ι ℝ where
  toFun v i := (v i : ℝ) / Real.sqrt 2
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp [add_div]

@[simp] theorem embedHalf_apply (v : Symp ι ℤ) (i : ι ⊕ ι) :
    embedHalf v i = (v i : ℝ) / Real.sqrt 2 := rfl

theorem sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)

theorem embedHalf_injective : Function.Injective (embedHalf (ι := ι)) := by
  intro u v h
  funext i
  have := congrFun h i
  simp only [embedHalf_apply] at this
  exact_mod_cast (div_left_inj₀ sqrt_two_pos.ne').1 this

/-! ## Construction A -/

/-- Construction A: the lattice `Λ(V) = {v/√2 : v ∈ ℤ^{2n}, v mod 2 ∈ V}` of a subspace
`V ⊆ F₂^{2n}` (arXiv:2109.14645v2, eq. (52)). -/
noncomputable def constructionA (V : Submodule F2 (Symp ι F2)) : Submodule ℤ (Symp ι ℝ) :=
  ((V.toAddSubgroup.comap reduceMod2).map embedHalf).toIntSubmodule

theorem mem_constructionA {V : Submodule F2 (Symp ι F2)} {y : Symp ι ℝ} :
    y ∈ constructionA V ↔ ∃ v : Symp ι ℤ, reduceMod2 v ∈ V ∧ embedHalf v = y := by
  change y ∈ (V.toAddSubgroup.comap reduceMod2).map embedHalf ↔ _
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup]

theorem embedHalf_mem_constructionA {V : Submodule F2 (Symp ι F2)} {v : Symp ι ℤ}
    (hv : reduceMod2 v ∈ V) : embedHalf v ∈ constructionA V :=
  mem_constructionA.2 ⟨v, hv, rfl⟩

theorem embedHalf_mem_constructionA_iff {V : Submodule F2 (Symp ι F2)} {v : Symp ι ℤ} :
    embedHalf v ∈ constructionA V ↔ reduceMod2 v ∈ V := by
  rw [mem_constructionA]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [← embedHalf_injective h]
  · exact fun h => ⟨v, h, rfl⟩

theorem constructionA_mono {V W : Submodule F2 (Symp ι F2)} (h : V ≤ W) :
    constructionA V ≤ constructionA W := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_constructionA.1 hy
  exact embedHalf_mem_constructionA (h hv)

/-- `Λ(V)` contains `√2 ℤ^{2n}`: the scaled vector `2 v / √2` of every integer vector. -/
theorem embedHalf_two_smul_mem (V : Submodule F2 (Symp ι F2)) (v : Symp ι ℤ) :
    embedHalf ((2 : ℤ) • v) ∈ constructionA V := by
  apply embedHalf_mem_constructionA
  have : reduceMod2 ((2 : ℤ) • v) = 0 := by
    funext i
    simp only [reduceMod2_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Pi.zero_apply]
    rw [show ((2 : ℤ) : F2) = 0 from rfl, zero_mul]
  rw [this]
  exact V.zero_mem

/-- The scaled vector `2 e_i / √2` is `√2 e_i`. -/
theorem embedHalf_two_smul_single [DecidableEq ι] (i : ι ⊕ ι) :
    embedHalf ((2 : ℤ) • (Pi.single i 1 : Symp ι ℤ)) = Pi.single i (Real.sqrt 2) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [embedHalf_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    push_cast
    exact Real.div_sqrt
  · simp [Pi.single_eq_of_ne h]

/-! ## Forms -/

variable [Fintype ι]

/-- The symplectic form of two scaled integer vectors is half the integer form. -/
theorem form_embedHalf (u v : Symp ι ℤ) :
    Symp.form (embedHalf u) (embedHalf v) = (Symp.form u v : ℝ) / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hab : ∀ a b : ℝ, a / Real.sqrt 2 * (b / Real.sqrt 2) = a * b / 2 := by
    intro a b; rw [div_mul_div_comm, h2]
  simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, embedHalf_apply, hab]
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div, sub_div]

/-- The form over `F₂` of reduced vectors is the reduction of the integer form. -/
theorem form_reduceMod2 (u v : Symp ι ℤ) :
    Symp.form (reduceMod2 u) (reduceMod2 v) = ((Symp.form u v : ℤ) : F2) := by
  simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, reduceMod2_apply]
  push_cast
  rfl

/-- The form of two scaled integer vectors is an integer exactly when the form of their
reductions vanishes. -/
theorem exists_form_embedHalf_eq_iff (u v : Symp ι ℤ) :
    (∃ k : ℤ, Symp.form (embedHalf u) (embedHalf v) = k) ↔
      Symp.form (reduceMod2 u) (reduceMod2 v) = 0 := by
  rw [form_embedHalf, form_reduceMod2, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (Symp.form u v : ℝ) = 2 * k := by linarith [hk]
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]; push_cast; ring

/-- For an isotropic subspace `V` the lattice `Λ(V)` is symplectically integral: the
displacements by `Λ(V)` commute. -/
theorem constructionA_isIntegral {V : Submodule F2 (Symp ι F2)} (hV : Symp.IsIsotropic V)
    {x y : Symp ι ℝ} (hx : x ∈ constructionA V) (hy : y ∈ constructionA V) :
    ∃ k : ℤ, Symp.form x y = k := by
  obtain ⟨u, hu, rfl⟩ := mem_constructionA.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_constructionA.1 hy
  exact (exists_form_embedHalf_eq_iff u v).2 (Symp.isIsotropic_iff.1 hV _ hu _ hv)

/-- For an isotropic subspace, `Λ(V) ≤ Λ(V)^⊥`. -/
theorem constructionA_le_symplecticDual {V : Submodule F2 (Symp ι F2)}
    (hV : Symp.IsIsotropic V) : constructionA V ≤ symplecticDual (constructionA V) :=
  fun _ hy _ hx => constructionA_isIntegral hV hx hy

/-- **Duality.** `Λ(V)^⊥ = Λ(V^⊥)` for every subspace `V` (arXiv:2109.14645v2, §4.1). -/
theorem symplecticDual_constructionA (V : Submodule F2 (Symp ι F2)) :
    symplecticDual (constructionA V) = constructionA (Symp.dual V) := by
  classical
  apply le_antisymm
  · intro y hy
    -- `√2 y` has integer coordinates, from the form with the vectors `√2 e_j ∈ Λ(V)`
    have hcoord : ∀ i : ι ⊕ ι, ∃ k : ℤ, y i * Real.sqrt 2 = k := by
      intro i
      rcases i with j | j
      · have hmem := embedHalf_two_smul_mem V (Pi.single (Sum.inr j) 1)
        rw [embedHalf_two_smul_single] at hmem
        obtain ⟨k, hk⟩ := hy _ hmem
        rw [form_single_inr] at hk
        exact ⟨k, by rw [mul_comm]; exact hk⟩
      · have hmem := embedHalf_two_smul_mem V (Pi.single (Sum.inl j) 1)
        rw [embedHalf_two_smul_single] at hmem
        obtain ⟨k, hk⟩ := hy _ hmem
        rw [form_single_inl] at hk
        exact ⟨-k, by push_cast; linarith⟩
    choose v hv using hcoord
    have hy' : y = embedHalf v := by
      funext i
      rw [embedHalf_apply, ← hv i, mul_div_cancel_right₀ _ sqrt_two_pos.ne']
    subst hy'
    rw [embedHalf_mem_constructionA_iff, Symp.mem_dual]
    intro w hw
    obtain ⟨u, rfl⟩ := reduceMod2_surjective w
    exact (exists_form_embedHalf_eq_iff u v).1 (hy _ (embedHalf_mem_constructionA hw))
  · intro y hy x hx
    obtain ⟨v, hv, rfl⟩ := mem_constructionA.1 hy
    obtain ⟨u, hu, rfl⟩ := mem_constructionA.1 hx
    exact (exists_form_embedHalf_eq_iff u v).2 ((Symp.mem_dual.1 hv) _ hu)

/-! ## The index -/

omit [Fintype ι] in
/-- The index of a subgroup of a finite vector space over `F₂` in a larger one. -/
theorem relIndex_toAddSubgroup_F2 [Finite ι] {V W : Submodule F2 (Symp ι F2)} (h : V ≤ W) :
    V.toAddSubgroup.relIndex W.toAddSubgroup = 2 ^ (finrank F2 W - finrank F2 V) := by
  classical
  cases nonempty_fintype ι
  have h1 := AddSubgroup.relIndex_mul_index (H := V.toAddSubgroup) (K := W.toAddSubgroup) h
  have h2 := AddSubgroup.card_mul_index V.toAddSubgroup
  have h3 := AddSubgroup.card_mul_index W.toAddSubgroup
  have hcard : ∀ U : Submodule F2 (Symp ι F2), Nat.card U.toAddSubgroup = 2 ^ finrank F2 U := by
    intro U
    change Nat.card U = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2) (V := U), ZMod.card]
  rw [hcard] at h2 h3
  have hWi : W.toAddSubgroup.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have hle : finrank F2 V ≤ finrank F2 W := Submodule.finrank_mono h
  have key : 2 ^ finrank F2 V * V.toAddSubgroup.relIndex W.toAddSubgroup =
      2 ^ finrank F2 V * 2 ^ (finrank F2 W - finrank F2 V) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hWi)
    rw [mul_assoc, h1, h2, h3]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key

omit [Fintype ι] in
theorem toAddSubgroup_constructionA (V : Submodule F2 (Symp ι F2)) :
    (constructionA V).toAddSubgroup = (V.toAddSubgroup.comap reduceMod2).map embedHalf := by
  simp [constructionA]

omit [Fintype ι] in
/-- **Index.** For `V ≤ W`, `[Λ(W) : Λ(V)] = 2^{dim W - dim V}`. -/
theorem relIndex_constructionA [Finite ι] {V W : Submodule F2 (Symp ι F2)} (h : V ≤ W) :
    (constructionA V).toAddSubgroup.relIndex (constructionA W).toAddSubgroup =
      2 ^ (finrank F2 W - finrank F2 V) := by
  rw [toAddSubgroup_constructionA, toAddSubgroup_constructionA,
    AddSubgroup.relIndex_map_map_of_injective _ _ embedHalf_injective,
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective reduceMod2_surjective]
  exact relIndex_toAddSubgroup_F2 h

/-! ## Distance -/

/-- The squared length of `v/√2` is at least half the number of nonzero coordinates of `v mod 2`,
hence at least half the weight of `v mod 2`. -/
theorem weight_le_two_mul_pnorm_sq (v : Symp ι ℤ) :
    (Symp.weight (reduceMod2 v) : ℝ) ≤ 2 * pnorm (embedHalf v) ^ 2 := by
  classical
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [pnorm_sq]
  simp only [embedHalf_apply, div_pow, h2]
  rw [← Finset.sum_div, mul_div_cancel₀ _ (two_ne_zero)]
  -- each site of the support contributes at least `1` to `∑ (v i)²`
  rw [Fintype.sum_sum_type]
  have hsite : ∀ j : ι, (if j ∈ Symp.support (reduceMod2 v) then (1 : ℝ) else 0) ≤
      (v (Sum.inl j) : ℝ) ^ 2 + (v (Sum.inr j) : ℝ) ^ 2 := by
    intro j
    split_ifs with hj
    · rw [Symp.mem_support] at hj
      rcases hj with hj | hj
      · have : v (Sum.inl j) ≠ 0 := fun h0 => hj (by simp [h0])
        have : (1 : ℝ) ≤ (v (Sum.inl j) : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ v (Sum.inl j) ^ 2 := by
            nlinarith [Int.one_le_abs this, sq_abs (v (Sum.inl j))]
          exact_mod_cast this
        nlinarith [sq_nonneg (v (Sum.inr j) : ℝ)]
      · have : v (Sum.inr j) ≠ 0 := fun h0 => hj (by simp [h0])
        have : (1 : ℝ) ≤ (v (Sum.inr j) : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ v (Sum.inr j) ^ 2 := by
            nlinarith [Int.one_le_abs this, sq_abs (v (Sum.inr j))]
          exact_mod_cast this
        nlinarith [sq_nonneg (v (Sum.inl j) : ℝ)]
    · positivity
  calc (Symp.weight (reduceMod2 v) : ℝ)
      = ∑ j, (if j ∈ Symp.support (reduceMod2 v) then (1 : ℝ) else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
    _ ≤ ∑ j, ((v (Sum.inl j) : ℝ) ^ 2 + (v (Sum.inr j) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun j _ => hsite j
    _ = _ := by rw [Finset.sum_add_distrib]

/-- **Distance.** If every element of `W \ V` has weight at least `d`, every vector of
`Λ(W) \ Λ(V)` has length at least `√(d/2)`. -/
theorem distGE_constructionA {V W : Submodule F2 (Symp ι F2)} {d : ℕ}
    (hd : ∀ w ∈ W, w ∉ V → d ≤ Symp.weight w) {y : Symp ι ℝ} (hyW : y ∈ constructionA W)
    (hyV : y ∉ constructionA V) : Real.sqrt (d / 2) ≤ pnorm y := by
  obtain ⟨v, hv, rfl⟩ := mem_constructionA.1 hyW
  have hvV : reduceMod2 v ∉ V := fun h => hyV (embedHalf_mem_constructionA h)
  have h1 : (d : ℝ) ≤ Symp.weight (reduceMod2 v) := by exact_mod_cast hd _ hv hvV
  have h2 := weight_le_two_mul_pnorm_sq v
  rw [Real.sqrt_le_left (pnorm_nonneg _)]
  linarith

end GKP

/-! ## GKP codes from stabilizer codes -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The stabilizer lattice of the GKP code obtained by concatenating the stabilizer code `S`
with the square GKP qubit code on every mode (arXiv:2109.14645v2, §4.1). -/
noncomputable def gkp (S : StabCode ι) : Submodule ℤ (Symp ι ℝ) := GKP.constructionA S.hat

/-- The displacements of `S.gkp` commute. -/
theorem gkp_isIntegral (S : StabCode ι) {x y : Symp ι ℝ} (hx : x ∈ S.gkp) (hy : y ∈ S.gkp) :
    ∃ k : ℤ, Symp.form x y = k :=
  GKP.constructionA_isIntegral S.isIsotropic_hat hx hy

theorem gkp_le_symplecticDual (S : StabCode ι) : S.gkp ≤ GKP.symplecticDual S.gkp :=
  GKP.constructionA_le_symplecticDual S.isIsotropic_hat

/-- The logical operators of `S.gkp` are the lifts of the normalizer: `S.gkp^⊥ = Λ(S.hat^⊥)`. -/
theorem symplecticDual_gkp (S : StabCode ι) :
    GKP.symplecticDual S.gkp = GKP.constructionA (Symp.dual S.hat) :=
  GKP.symplecticDual_constructionA S.hat

/-- The concatenated GKP code encodes `k` qubits: `[S.gkp^⊥ : S.gkp] = (2^k)²`. -/
theorem relIndex_gkp (S : StabCode ι) :
    S.gkp.toAddSubgroup.relIndex (GKP.symplecticDual S.gkp).toAddSubgroup =
      (2 ^ S.numLogical) ^ 2 := by
  rw [symplecticDual_gkp, gkp, GKP.relIndex_constructionA S.hat_le_dual]
  have h := Symp.finrank_add_finrank_dual S.hat
  have hk := S.rank_add_numLogical
  rw [rank] at hk
  rw [← pow_mul]
  congr 1
  omega

/-- **Distance of the concatenated code.** If `S` has distance at least `d`, every nontrivial
logical vector of `S.gkp` has length at least `√(d/2)`; in quadrature units, `√(π d)`
(arXiv:2109.14645v2, §4.1). -/
theorem distGE_gkp {S : StabCode ι} {d : ℕ} (hS : S.DistGE d) :
    GKP.DistGE S.gkp (Real.sqrt (d / 2)) := by
  intro y hy hyL
  rw [symplecticDual_gkp] at hy
  refine GKP.distGE_constructionA (V := S.hat) (W := Symp.dual S.hat) (fun w hw hwV => ?_) hy hyL
  by_contra hlt
  exact hwV ((distGE_iff_symp.1 hS) w hw (not_le.1 hlt))

/-- The concatenated code corrects every shift of length below `√(d/2)/2`. -/
theorem sub_mem_gkp_of_distGE {S : StabCode ι} {d : ℕ} (hS : S.DistGE d) {e e' : Symp ι ℝ}
    (he : GKP.pnorm e < Real.sqrt (d / 2) / 2) (he' : GKP.pnorm e' < Real.sqrt (d / 2) / 2)
    (hsyn : e - e' ∈ GKP.symplecticDual S.gkp) : e - e' ∈ S.gkp :=
  GKP.sub_mem_of_distGE (distGE_gkp hS) he he' hsyn

end StabCode
