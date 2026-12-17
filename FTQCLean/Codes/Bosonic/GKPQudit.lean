/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPStabilizer
import FTQCLean.Stabilizer.Qudit

/-!
# GKP codes from qudit stabilizer codes

The qudit version of `FTQCLean.Codes.Bosonic.GKPStabilizer`. Concatenating a stabilizer code on
`n` qudits of prime dimension `p` with the square GKP qudit code of dimension `p` on each of `n`
modes gives a GKP code on `n` modes, whose stabilizer lattice is obtained from the symplectic
subspace `V = S.hat ⊆ (ℤ/p)^{2n}` by Construction A:

`Λ_p(V) = { v / √p : v ∈ ℤ^{2n}, v mod p ∈ V }`

(arXiv:quant-ph/0008040v3, §V; Conrad, Eisert, Seifert, arXiv:2109.14645v2, §4.1). The lattice
contains `√p ℤ^{2n}`, the stabilizer lattice of `n` single-mode square codes with `p` levels.

We prove, for any symplectic subspace `V` over `ZMod p`:

* `Λ_p(V)` is symplectically integral when `V` is isotropic, and `Λ_p(V)^⊥ = Λ_p(V^⊥)`;
* `[Λ_p(W) : Λ_p(V)] = p^{dim W - dim V}` for `V ≤ W`; for a qudit stabilizer code with `k`
  logical qudits this gives `[Λ^⊥ : Λ] = (p^k)²`, so the concatenated code has `p^k` levels;
* every vector of `Λ_p(V^⊥) \ Λ_p(V)` has squared length at least `w/p`, where `w` is the least
  weight of an element of `V^⊥ \ V`; for a qudit stabilizer code of distance at least `d` the GKP
  code has distance at least `√(d/p)`.

## Main definitions

* `GKP.reduceModP p`, `GKP.embedSqrt p`: reduction of an integer vector mod `p` and the scaling
  `v ↦ v/√p`.
* `GKP.quditConstructionA p V`: the lattice `Λ_p(V)`.
* `QuditStabCode.gkp`: the stabilizer lattice of the concatenated code.

## Main statements

* `GKP.symplecticDual_quditConstructionA`: `Λ_p(V)^⊥ = Λ_p(V^⊥)`.
* `GKP.relIndex_quditConstructionA`: `[Λ_p(W) : Λ_p(V)] = p^{dim W - dim V}`.
* `QuditStabCode.relIndex_gkp`: `[S.gkp^⊥ : S.gkp] = (p^k)²`.
* `QuditStabCode.distGE_gkp`: if `S.DistGE d` then the GKP code has distance at least `√(d/p)`.
-/

open Module

namespace GKP

variable {ι : Type*} (p : ℕ) [Fact p.Prime]

/-! ## Integer vectors, their reduction mod `p`, and their scaling into phase space -/

/-- Reduction of an integer symplectic vector mod `p`. -/
def reduceModP : Symp ι ℤ →+ Symp ι (ZMod p) where
  toFun v i := (v i : ZMod p)
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp

@[simp] theorem reduceModP_apply (v : Symp ι ℤ) (i : ι ⊕ ι) :
    reduceModP p v i = (v i : ZMod p) := rfl

theorem reduceModP_surjective : Function.Surjective (reduceModP (ι := ι) p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro w
  refine ⟨fun i => (w i).val, ?_⟩
  funext i
  simp

theorem sqrt_prime_pos : 0 < Real.sqrt p :=
  Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

/-- The scaling `v ↦ v / √p` of an integer vector into phase space. -/
noncomputable def embedSqrt : Symp ι ℤ →+ Symp ι ℝ where
  toFun v i := (v i : ℝ) / Real.sqrt p
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp [add_div]

omit [Fact p.Prime] in
@[simp] theorem embedSqrt_apply (v : Symp ι ℤ) (i : ι ⊕ ι) :
    embedSqrt p v i = (v i : ℝ) / Real.sqrt p := rfl

theorem embedSqrt_injective : Function.Injective (embedSqrt (ι := ι) p) := by
  intro u v h
  funext i
  have := congrFun h i
  simp only [embedSqrt_apply] at this
  exact_mod_cast (div_left_inj₀ (sqrt_prime_pos p).ne').1 this

/-! ## Construction A over `ZMod p` -/

/-- Construction A: the lattice `Λ_p(V) = {v/√p : v ∈ ℤ^{2n}, v mod p ∈ V}` of a subspace
`V ⊆ (ℤ/p)^{2n}` (arXiv:2109.14645v2, §4.1). -/
noncomputable def quditConstructionA (V : Submodule (ZMod p) (Symp ι (ZMod p))) :
    Submodule ℤ (Symp ι ℝ) :=
  ((V.toAddSubgroup.comap (reduceModP p)).map (embedSqrt p)).toIntSubmodule

variable {p}

theorem mem_quditConstructionA {V : Submodule (ZMod p) (Symp ι (ZMod p))} {y : Symp ι ℝ} :
    y ∈ quditConstructionA p V ↔ ∃ v : Symp ι ℤ, reduceModP p v ∈ V ∧ embedSqrt p v = y := by
  change y ∈ (V.toAddSubgroup.comap (reduceModP p)).map (embedSqrt p) ↔ _
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup]

theorem embedSqrt_mem_quditConstructionA {V : Submodule (ZMod p) (Symp ι (ZMod p))}
    {v : Symp ι ℤ} (hv : reduceModP p v ∈ V) : embedSqrt p v ∈ quditConstructionA p V :=
  mem_quditConstructionA.2 ⟨v, hv, rfl⟩

theorem embedSqrt_mem_quditConstructionA_iff {V : Submodule (ZMod p) (Symp ι (ZMod p))}
    {v : Symp ι ℤ} : embedSqrt p v ∈ quditConstructionA p V ↔ reduceModP p v ∈ V := by
  rw [mem_quditConstructionA]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [← embedSqrt_injective p h]
  · exact fun h => ⟨v, h, rfl⟩

theorem quditConstructionA_mono {V W : Submodule (ZMod p) (Symp ι (ZMod p))} (h : V ≤ W) :
    quditConstructionA p V ≤ quditConstructionA p W := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_quditConstructionA.1 hy
  exact embedSqrt_mem_quditConstructionA (h hv)

/-- `Λ_p(V)` contains `√p ℤ^{2n}`: the scaled vector `p v / √p` of every integer vector. -/
theorem embedSqrt_prime_smul_mem (V : Submodule (ZMod p) (Symp ι (ZMod p))) (v : Symp ι ℤ) :
    embedSqrt p ((p : ℤ) • v) ∈ quditConstructionA p V := by
  apply embedSqrt_mem_quditConstructionA
  have : reduceModP p ((p : ℤ) • v) = 0 := by
    funext i
    simp
  rw [this]
  exact V.zero_mem

omit [Fact p.Prime] in
/-- The scaled vector `p e_i / √p` is `√p e_i`. -/
theorem embedSqrt_prime_smul_single [DecidableEq ι] (i : ι ⊕ ι) :
    embedSqrt p ((p : ℤ) • (Pi.single i 1 : Symp ι ℤ)) = Pi.single i (Real.sqrt p) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [embedSqrt_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    push_cast
    exact Real.div_sqrt
  · simp [Pi.single_eq_of_ne h]

/-! ## Forms -/

variable [Fintype ι]

omit [Fact p.Prime] in
/-- The symplectic form of two scaled integer vectors is the integer form divided by `p`. -/
theorem form_embedSqrt (u v : Symp ι ℤ) :
    Symp.form (embedSqrt p u) (embedSqrt p v) = (Symp.form u v : ℝ) / p := by
  have hp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hab : ∀ a b : ℝ, a / Real.sqrt p * (b / Real.sqrt p) = a * b / p := by
    intro a b; rw [div_mul_div_comm, hp]
  simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, embedSqrt_apply, hab]
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div, sub_div]

/-- The form over `ZMod p` of reduced vectors is the reduction of the integer form. -/
theorem form_reduceModP (u v : Symp ι ℤ) :
    Symp.form (reduceModP p u) (reduceModP p v) = ((Symp.form u v : ℤ) : ZMod p) := by
  simp only [Symp.form_apply, dotProduct, Symp.x_apply, Symp.z_apply, reduceModP_apply]
  push_cast
  rfl

/-- The form of two scaled integer vectors is an integer exactly when the form of their
reductions vanishes. -/
theorem exists_form_embedSqrt_eq_iff (u v : Symp ι ℤ) :
    (∃ k : ℤ, Symp.form (embedSqrt p u) (embedSqrt p v) = k) ↔
      Symp.form (reduceModP p u) (reduceModP p v) = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [form_embedSqrt, form_reduceModP, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (Symp.form u v : ℝ) = p * k := by
      rw [div_eq_iff hp.ne'] at hk; linarith [hk]
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]; push_cast; field_simp

/-- For an isotropic subspace `V` the lattice `Λ_p(V)` is symplectically integral. -/
theorem quditConstructionA_isIntegral {V : Submodule (ZMod p) (Symp ι (ZMod p))}
    (hV : Symp.IsIsotropic V) {x y : Symp ι ℝ} (hx : x ∈ quditConstructionA p V)
    (hy : y ∈ quditConstructionA p V) : ∃ k : ℤ, Symp.form x y = k := by
  obtain ⟨u, hu, rfl⟩ := mem_quditConstructionA.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_quditConstructionA.1 hy
  exact (exists_form_embedSqrt_eq_iff u v).2 (Symp.isIsotropic_iff.1 hV _ hu _ hv)

/-- For an isotropic subspace, `Λ_p(V) ≤ Λ_p(V)^⊥`. -/
theorem quditConstructionA_le_symplecticDual {V : Submodule (ZMod p) (Symp ι (ZMod p))}
    (hV : Symp.IsIsotropic V) :
    quditConstructionA p V ≤ symplecticDual (quditConstructionA p V) :=
  fun _ hy _ hx => quditConstructionA_isIntegral hV hx hy

/-- **Duality.** `Λ_p(V)^⊥ = Λ_p(V^⊥)` for every subspace `V` (arXiv:2109.14645v2, §4.1). -/
theorem symplecticDual_quditConstructionA (V : Submodule (ZMod p) (Symp ι (ZMod p))) :
    symplecticDual (quditConstructionA p V) = quditConstructionA p (Symp.dual V) := by
  classical
  apply le_antisymm
  · intro y hy
    -- `√p y` has integer coordinates, from the form with the vectors `√p e_j ∈ Λ_p(V)`
    have hcoord : ∀ i : ι ⊕ ι, ∃ k : ℤ, y i * Real.sqrt p = k := by
      intro i
      rcases i with j | j
      · have hmem := embedSqrt_prime_smul_mem V (Pi.single (Sum.inr j) 1)
        rw [embedSqrt_prime_smul_single] at hmem
        obtain ⟨k, hk⟩ := hy _ hmem
        rw [form_single_inr] at hk
        exact ⟨k, by rw [mul_comm]; exact hk⟩
      · have hmem := embedSqrt_prime_smul_mem V (Pi.single (Sum.inl j) 1)
        rw [embedSqrt_prime_smul_single] at hmem
        obtain ⟨k, hk⟩ := hy _ hmem
        rw [form_single_inl] at hk
        exact ⟨-k, by push_cast; linarith⟩
    choose v hv using hcoord
    have hy' : y = embedSqrt p v := by
      funext i
      rw [embedSqrt_apply, ← hv i, mul_div_cancel_right₀ _ (sqrt_prime_pos p).ne']
    subst hy'
    rw [embedSqrt_mem_quditConstructionA_iff, Symp.mem_dual]
    intro w hw
    obtain ⟨u, rfl⟩ := reduceModP_surjective p w
    exact (exists_form_embedSqrt_eq_iff u v).1 (hy _ (embedSqrt_mem_quditConstructionA hw))
  · intro y hy x hx
    obtain ⟨v, hv, rfl⟩ := mem_quditConstructionA.1 hy
    obtain ⟨u, hu, rfl⟩ := mem_quditConstructionA.1 hx
    exact (exists_form_embedSqrt_eq_iff u v).2 ((Symp.mem_dual.1 hv) _ hu)

/-! ## The index -/

omit [Fintype ι] in
/-- The index of a subgroup of a finite vector space over `ZMod p` in a larger one. -/
theorem relIndex_toAddSubgroup_zmod [Finite ι] {V W : Submodule (ZMod p) (Symp ι (ZMod p))}
    (h : V ≤ W) :
    V.toAddSubgroup.relIndex W.toAddSubgroup = p ^ (finrank (ZMod p) W - finrank (ZMod p) V) := by
  classical
  cases nonempty_fintype ι
  have hp := (Fact.out : p.Prime).pos
  have h1 := AddSubgroup.relIndex_mul_index (H := V.toAddSubgroup) (K := W.toAddSubgroup) h
  have h2 := AddSubgroup.card_mul_index V.toAddSubgroup
  have h3 := AddSubgroup.card_mul_index W.toAddSubgroup
  have hcard : ∀ U : Submodule (ZMod p) (Symp ι (ZMod p)),
      Nat.card U.toAddSubgroup = p ^ finrank (ZMod p) U := by
    intro U
    change Nat.card U = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := U), ZMod.card]
  rw [hcard] at h2 h3
  have hWi : W.toAddSubgroup.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have hle : finrank (ZMod p) V ≤ finrank (ZMod p) W := Submodule.finrank_mono h
  have key : p ^ finrank (ZMod p) V * V.toAddSubgroup.relIndex W.toAddSubgroup =
      p ^ finrank (ZMod p) V * p ^ (finrank (ZMod p) W - finrank (ZMod p) V) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hWi)
    rw [mul_assoc, h1, h2, h3]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key

omit [Fintype ι] in
theorem toAddSubgroup_quditConstructionA (V : Submodule (ZMod p) (Symp ι (ZMod p))) :
    (quditConstructionA p V).toAddSubgroup =
      (V.toAddSubgroup.comap (reduceModP p)).map (embedSqrt p) := by
  simp [quditConstructionA]

omit [Fintype ι] in
/-- **Index.** For `V ≤ W`, `[Λ_p(W) : Λ_p(V)] = p^{dim W - dim V}`. -/
theorem relIndex_quditConstructionA [Finite ι] {V W : Submodule (ZMod p) (Symp ι (ZMod p))}
    (h : V ≤ W) :
    (quditConstructionA p V).toAddSubgroup.relIndex (quditConstructionA p W).toAddSubgroup =
      p ^ (finrank (ZMod p) W - finrank (ZMod p) V) := by
  rw [toAddSubgroup_quditConstructionA, toAddSubgroup_quditConstructionA,
    AddSubgroup.relIndex_map_map_of_injective _ _ (embedSqrt_injective p),
    AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self_of_surjective (reduceModP_surjective p)]
  exact relIndex_toAddSubgroup_zmod h

/-! ## Distance -/

/-- The squared length of `v/√p` is at least `1/p` times the weight of `v mod p`. -/
theorem weight_le_prime_mul_pnorm_sq (v : Symp ι ℤ) :
    (Symp.weight (reduceModP p v) : ℝ) ≤ p * pnorm (embedSqrt p v) ^ 2 := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : Real.sqrt p ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  rw [pnorm_sq]
  simp only [embedSqrt_apply, div_pow, hp]
  rw [← Finset.sum_div, mul_div_cancel₀ _ hp0]
  -- each site of the support contributes at least `1` to `∑ (v i)²`
  rw [Fintype.sum_sum_type]
  have hsite : ∀ j : ι, (if j ∈ Symp.support (reduceModP p v) then (1 : ℝ) else 0) ≤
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
  calc (Symp.weight (reduceModP p v) : ℝ)
      = ∑ j, (if j ∈ Symp.support (reduceModP p v) then (1 : ℝ) else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
    _ ≤ ∑ j, ((v (Sum.inl j) : ℝ) ^ 2 + (v (Sum.inr j) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun j _ => hsite j
    _ = _ := by rw [Finset.sum_add_distrib]

/-- **Distance.** If every element of `W \ V` has weight at least `d`, every vector of
`Λ_p(W) \ Λ_p(V)` has length at least `√(d/p)`. -/
theorem distGE_quditConstructionA {V W : Submodule (ZMod p) (Symp ι (ZMod p))} {d : ℕ}
    (hd : ∀ w ∈ W, w ∉ V → d ≤ Symp.weight w) {y : Symp ι ℝ}
    (hyW : y ∈ quditConstructionA p W) (hyV : y ∉ quditConstructionA p V) :
    Real.sqrt (d / p) ≤ pnorm y := by
  obtain ⟨v, hv, rfl⟩ := mem_quditConstructionA.1 hyW
  have hvV : reduceModP p v ∉ V := fun h => hyV (embedSqrt_mem_quditConstructionA h)
  have h1 : (d : ℝ) ≤ Symp.weight (reduceModP p v) := by exact_mod_cast hd _ hv hvV
  have h2 := weight_le_prime_mul_pnorm_sq (p := p) v
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Real.sqrt_le_left (pnorm_nonneg _), div_le_iff₀ hp]
  linarith

end GKP

/-! ## GKP codes from qudit stabilizer codes -/

namespace QuditStabCode

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- The stabilizer lattice of the GKP code obtained by concatenating the qudit stabilizer code
`S` with the square GKP code of dimension `p` on every mode (arXiv:2109.14645v2, §4.1). -/
noncomputable def gkp (S : QuditStabCode p ι) : Submodule ℤ (Symp ι ℝ) :=
  GKP.quditConstructionA p S.hat

/-- The displacements of `S.gkp` commute. -/
theorem gkp_isIntegral (S : QuditStabCode p ι) {x y : Symp ι ℝ} (hx : x ∈ S.gkp)
    (hy : y ∈ S.gkp) : ∃ k : ℤ, Symp.form x y = k :=
  GKP.quditConstructionA_isIntegral S.isIsotropic_hat hx hy

theorem gkp_le_symplecticDual (S : QuditStabCode p ι) : S.gkp ≤ GKP.symplecticDual S.gkp :=
  GKP.quditConstructionA_le_symplecticDual S.isIsotropic_hat

/-- The logical operators of `S.gkp` are the lifts of the normalizer: `S.gkp^⊥ = Λ_p(S.hat^⊥)`. -/
theorem symplecticDual_gkp (S : QuditStabCode p ι) :
    GKP.symplecticDual S.gkp = GKP.quditConstructionA p (Symp.dual S.hat) :=
  GKP.symplecticDual_quditConstructionA S.hat

/-- The concatenated GKP code has `p^k` levels: `[S.gkp^⊥ : S.gkp] = (p^k)²`. -/
theorem relIndex_gkp (S : QuditStabCode p ι) :
    S.gkp.toAddSubgroup.relIndex (GKP.symplecticDual S.gkp).toAddSubgroup =
      (p ^ S.numLogical) ^ 2 := by
  rw [symplecticDual_gkp, gkp, GKP.relIndex_quditConstructionA S.hat_le_dual]
  have h := Symp.finrank_add_finrank_dual S.hat
  have hk := S.rank_add_numLogical
  rw [rank] at hk
  rw [← pow_mul]
  congr 1
  omega

/-- **Distance of the concatenated code.** If `S` has distance at least `d`, every nontrivial
logical vector of `S.gkp` has length at least `√(d/p)` (arXiv:2109.14645v2, §4.1). -/
theorem distGE_gkp {S : QuditStabCode p ι} {d : ℕ} (hS : S.DistGE d) :
    GKP.DistGE S.gkp (Real.sqrt (d / p)) := by
  intro y hy hyL
  rw [symplecticDual_gkp] at hy
  refine GKP.distGE_quditConstructionA (V := S.hat) (W := Symp.dual S.hat)
    (fun w hw hwV => ?_) hy hyL
  by_contra hlt
  exact hwV ((distGE_iff_symp.1 hS) w hw (not_le.1 hlt))

/-- The concatenated code corrects every shift of length below `√(d/p)/2`. -/
theorem sub_mem_gkp_of_distGE {S : QuditStabCode p ι} {d : ℕ} (hS : S.DistGE d)
    {e e' : Symp ι ℝ} (he : GKP.pnorm e < Real.sqrt (d / p) / 2)
    (he' : GKP.pnorm e' < Real.sqrt (d / p) / 2)
    (hsyn : e - e' ∈ GKP.symplecticDual S.gkp) : e - e' ∈ S.gkp :=
  GKP.sub_mem_of_distGE (distGE_gkp hS) he he' hsyn

end QuditStabCode
