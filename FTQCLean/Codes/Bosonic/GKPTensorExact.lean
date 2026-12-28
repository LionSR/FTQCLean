/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPConcat
import FTQCLean.Codes.Bosonic.GKPStabilizer
import FTQCLean.Codes.Bosonic.GKPDualBounds
import FTQCLean.Stabilizer.CSS

/-!
# Exact GKP concatenation distances, minimum-energy decoding, glued lattices, and tensor products

This module formalizes four results from Conrad, Eisert, and Arzani,
*Gottesman–Kitaev–Preskill codes: A lattice perspective*, arXiv:2109.14645v3 (Quantum 6, 648, 2022):

1. **Exact concatenation distance for CSS codes and the hexagonal code (§5, after eq. (65)).**
   For a CSS code `C` concatenated with the square GKP code (`C.toStabCode.gkp`), every
   minimum-weight logical operator splits into a pure-`X` or pure-`Z` logical operator, yielding an
   explicit logical shift of length `√(d/2) = √d · Δ_sq` (`CSSCode.exists_gkp_logical_of_weight`),
   matching the lower bound `StabCode.distGE_gkp`. For any qubit stabilizer code `S` concatenated
   with the hexagonal GKP code (`S.gkpConcat GKP.hexCode`), all three nontrivial Pauli classes of
   `hexCode` have minimal length `3^{-1/4}`, so every weight-`d` logical operator lifts to a
   logical shift of exact length `√d · 3^{-1/4}` (`StabCode.exists_hexConcat_logical_of_weight`),
   matching `StabCode.distGE_hexConcat`.
2. **Nearest-dual-vector / minimum-energy decoding (§6).**
   Finding a shortest shift `ê` in the syndrome coset `e + L^⊥` is equivalent to finding a nearest
   dual lattice vector `u ∈ L^⊥` to any syndrome representative `e₀ ∈ e + L^⊥`
   (`GKP.isNearestDual_iff_isMinEnergyShift`). Such a minimizer always exists for every full-rank
   lattice (`GKP.exists_isNearestDual`, `GKP.exists_isMinEnergyShift`), and recovers `e` up to a
   stabilizer whenever `pnorm e < δ / 2` (`GKP.sub_mem_of_isMinEnergyShift`,
   `GKP.sub_mem_of_isNearestDual`).
3. **Determinant and code dimension of a glued lattice (§7.1).**
   If `L₁ ≤ L₂` are full-rank lattices (so `L₂` is obtained by gluing `L₁` by the finite abelian
   glue group `L₂ / L₁`, not assumed cyclic), then `|det L₁| = |det L₂| · [L₂ : L₁]`
   (`GKP.Lattice.abs_det_eq_mul_relIndex`, `GKP.Lattice.abs_det_glued`), and for GKP codes
   `C₂.numLevels * [C₂ : C₁] = C₁.numLevels` (`GKP.Code.numLevels_mul_relIndex_eq`).
4. **Tensor product GKP codes `C₁ ⊗ L₂` and Theorem 6 upper bound (§7.2, Theorem 6).**
   For a one-mode GKP code `C₁` and an integral Euclidean lattice `L₂` with generator matrix `M₂`
   and Gram matrix `G₂ = M₂ M₂ᵀ`, the tensor product code `GKP.tensorCode` has generator matrix
   `M₁ ⊗ M₂`, Gram matrix `A₁ ⊗ G₂`, dual generator matrix `M₁^⊥ ⊗ M₂⁻¹ᵀ`
   (`GKP.tensorCode_dualGen`), symplectic dual `L₁^⊥ ⊗ L₂*` (`GKP.tensorCode_symplecticDual`), and
   `C₁.numLevels ^ |κ| * |det G₂|` logical levels (`GKP.tensorCode_numLevels`). Finally, we prove
   the upper bound `Δ_⊗ ≤ Δ₁ Δ₂` of Theorem 6 both under a non-integer pairing hypothesis
   (`GKP.le_mul_of_distGE_tensorLattice_of_pairing`) and **unconditionally** for any shortest
   vector `w ∈ L₂* \ L₂` and any `x ∈ L₁^⊥ \ L₁` (`GKP.le_mul_of_distGE_tensorCode`), closing the
   gap in the printed proof where `ω(x, x') (w · w')` can accidentally be an integer.
-/

open Matrix Module

/-! ## Section 1: Exact concatenation distance for CSS codes and the hexagonal code -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- Every logical symplectic vector of a CSS code has either its `X`-part or its `Z`-part
nontrivial in the normalizer, with weight at most the original weight. -/
theorem exists_pure_logical_of_mem_dual (C : CSSCode ι) {w : Symp ι F2}
    (hw : w ∈ Symp.dual C.toStabCode.hat) (hwS : w ∉ C.toStabCode.hat) :
    ∃ u ∈ Symp.dual C.toStabCode.hat, u ∉ C.toStabCode.hat ∧
      Symp.weight u ≤ Symp.weight w ∧ (Symp.z u = 0 ∨ Symp.x u = 0) := by
  have ⟨hwx, hwz⟩ := mem_dual_hat_toStabCode.1 hw
  by_cases hx : Symp.x w ∈ C.C_X
  · have hz : Symp.z w ∉ C.C_Z := fun hz => hwS (mem_hat_toStabCode.2 ⟨hx, hz⟩)
    refine ⟨Symp.mk 0 (Symp.z w), mem_dual_hat_toStabCode.2 ⟨C.C_Z.dual.zero_mem, hwz⟩,
      fun h => hz (mem_hat_toStabCode.1 h).2, ?_, Or.inr rfl⟩
    refine Finset.card_le_card fun j hj => ?_
    simp only [Symp.mem_support, Symp.mk_inl, Symp.mk_inr, Pi.zero_apply, ne_eq,
      not_true_eq_false, false_or] at hj ⊢
    exact Or.inr hj
  · refine ⟨Symp.mk (Symp.x w) 0, mem_dual_hat_toStabCode.2 ⟨hwx, C.C_X.dual.zero_mem⟩,
      fun h => hx (mem_hat_toStabCode.1 h).1, ?_, Or.inl rfl⟩
    refine Finset.card_le_card fun j hj => ?_
    simp only [Symp.mem_support, Symp.mk_inl, Symp.mk_inr, Pi.zero_apply, ne_eq,
      not_true_eq_false, or_false] at hj ⊢
    exact Or.inl hj

/-- **Exact concatenation distance for CSS codes** (arXiv:2109.14645v3, §5, after eq. (65)):
if a CSS code has distance `d` (witnessed by a weight-`d` logical operator `w`), then its
concatenation `C.toStabCode.gkp` with the square GKP code has a nontrivial logical vector of
exact length `√(d / 2)`, matching the lower bound `StabCode.distGE_gkp`. -/
theorem exists_gkp_logical_of_weight {C : CSSCode ι} {d : ℕ}
    (hdist : C.toStabCode.DistGE d) {w : Symp ι F2}
    (hw : w ∈ Symp.dual C.toStabCode.hat) (hwS : w ∉ C.toStabCode.hat)
    (hwt : Symp.weight w = d) :
    ∃ y ∈ GKP.symplecticDual C.toStabCode.gkp, y ∉ C.toStabCode.gkp ∧
      GKP.pnorm y = Real.sqrt (d / 2) := by
  classical
  obtain ⟨u, hu, huS, hule, hpure⟩ := C.exists_pure_logical_of_mem_dual hw hwS
  have hu_ge : d ≤ Symp.weight u := by
    by_contra hlt
    exact huS ((StabCode.distGE_iff_symp.1 hdist) u hu (not_le.1 hlt))
  have hu_eq : Symp.weight u = d := le_antisymm (hule.trans hwt.le) hu_ge
  let v : Symp ι ℤ := fun i => if u i = 0 then 0 else 1
  have hred : GKP.reduceModP 2 v = u := by
    funext i
    simp only [GKP.reduceModP_apply, v]
    by_cases h : u i = 0
    · simp [h]
    · have h1 : u i = 1 := by
        have hv := ZMod.val_lt (u i)
        have hne : (u i).val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero _).1 h0)
        have hv1 : (u i).val = 1 := by omega
        rw [← ZMod.natCast_zmod_val (u i), hv1]; simp
      simp [h1]
  refine ⟨GKP.embedSqrt 2 v, ?_, ?_, ?_⟩
  · rw [StabCode.symplecticDual_gkp]
    exact GKP.embedSqrt_mem_quditConstructionA (by rwa [hred])
  · rw [StabCode.gkp, GKP.embedSqrt_mem_quditConstructionA_iff, hred]
    exact huS
  · have hsq : GKP.pnorm (GKP.embedSqrt 2 v) ^ 2 = (d : ℝ) / 2 := by
      rw [GKP.pnorm_sq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      have hterm : ∀ j : ι,
          (GKP.embedSqrt 2 v (Sum.inl j)) ^ 2 + (GKP.embedSqrt 2 v (Sum.inr j)) ^ 2 =
            if j ∈ Symp.support u then (1 : ℝ) / 2 else 0 := by
        intro j
        simp only [GKP.embedSqrt_apply, v, Symp.mem_support]
        rcases hpure with hz0 | hx0
        · have hzj : u (Sum.inr j) = 0 := congrFun hz0 j
          by_cases hxj : u (Sum.inl j) = 0
          · simp [hxj, hzj]
          · simp [hxj, hzj, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · have hxj : u (Sum.inl j) = 0 := congrFun hx0 j
          by_cases hzj : u (Sum.inr j) = 0
          · simp [hxj, hzj]
          · simp [hxj, hzj, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      change (Symp.weight u : ℝ) * (1 / 2) = (d : ℝ) / 2
      rw [hu_eq, mul_one_div]
    have hnonneg : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    rw [← Real.sq_sqrt hnonneg] at hsq
    exact (pow_left_inj₀ (GKP.pnorm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 hsq

end CSSCode

namespace GKP

/-- Minimal-length representatives of the four Pauli classes in `hexCode^⊥`:
`(0, 0) ↦ 0`, `(1, 0) ↦ (c/2, 0)`, `(0, 1) ↦ (c/4, c√3/4)`, `(1, 1) ↦ (c/4, -c√3/4)`.
Every nonzero class has exact length `3^{-1/4}`. -/
noncomputable def hexRep (x z : F2) : Symp Unit ℝ :=
  if x = 0 then
    if z = 0 then 0 else mode (hexScale / 4) (hexScale * Real.sqrt 3 / 4)
  else
    if z = 0 then mode (hexScale / 2) 0 else mode (hexScale / 4) (-(hexScale * Real.sqrt 3 / 4))

private theorem hexScale_sq_mul_sqrt_three : hexScale ^ 2 * Real.sqrt 3 = 4 := by
  rw [hexScale_sq]; field_simp [sqrt_three_pos.ne']

private theorem f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  by_cases h : x = 0
  · exact Or.inl h
  · right
    have hv := ZMod.val_lt x
    have hne : x.val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero x).1 h0)
    have hv1 : x.val = 1 := by omega
    rw [← ZMod.natCast_zmod_val x, hv1]; simp

theorem hexRep_mem_symplecticDual (x z : F2) :
    hexRep x z ∈ symplecticDual hexCode.carrier := by
  have hcs := hexScale_sq_mul_sqrt_three
  rcases f2_eq_zero_or_one x with rfl | rfl <;> rcases f2_eq_zero_or_one z with rfl | rfl
  · simp [hexRep]
  · rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    rintro (⟨⟩ | ⟨⟩)
    · refine ⟨-1, ?_⟩
      change Symp.form (hexGen (Sum.inl ())) _ = _
      simp only [hexRep, hexGen, Sum.elim_inl, form_mode, ↓reduceIte, one_ne_zero, Int.cast_neg,
        Int.cast_one]
      nlinarith [hcs]
    · refine ⟨0, ?_⟩
      change Symp.form (hexGen (Sum.inr ())) _ = _
      simp only [hexRep, hexGen, Sum.elim_inr, form_mode, ↓reduceIte, one_ne_zero, Int.cast_zero]
      ring
  · rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    rintro (⟨⟩ | ⟨⟩)
    · refine ⟨0, ?_⟩
      change Symp.form (hexGen (Sum.inl ())) _ = _
      simp [hexRep, hexGen]
    · refine ⟨1, ?_⟩
      change Symp.form (hexGen (Sum.inr ())) _ = _
      simp only [hexRep, hexGen, Sum.elim_inr, form_mode, one_ne_zero, ↓reduceIte, Int.cast_one]
      nlinarith [hcs]
  · rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    rintro (⟨⟩ | ⟨⟩)
    · refine ⟨1, ?_⟩
      change Symp.form (hexGen (Sum.inl ())) _ = _
      simp only [hexRep, hexGen, Sum.elim_inl, form_mode, one_ne_zero, ↓reduceIte, Int.cast_one]
      nlinarith [hcs]
    · refine ⟨1, ?_⟩
      change Symp.form (hexGen (Sum.inr ())) _ = _
      simp only [hexRep, hexGen, Sum.elim_inr, form_mode, one_ne_zero, ↓reduceIte, Int.cast_one]
      nlinarith [hcs]

private theorem hexCode_syn_eq (y : Symp Unit ℝ) (i : Unit ⊕ Unit) {k : ℤ}
    (hk : Symp.form (hexGen i) y = k) :
    hexCode.syn i y = k := by
  change ⌊Symp.form (hexGen i) y⌋ = k
  rw [hk, Int.floor_intCast]

theorem hexRep_syn (x z : F2) :
    ((hexCode.syn (Sum.inr ()) (hexRep x z) : ℤ) : F2) = x ∧
      ((-hexCode.syn (Sum.inl ()) (hexRep x z) : ℤ) : F2) = z := by
  have hcs := hexScale_sq_mul_sqrt_three
  rcases f2_eq_zero_or_one x with rfl | rfl <;> rcases f2_eq_zero_or_one z with rfl | rfl
  · have h0 : hexRep 0 0 = 0 := by simp [hexRep]
    simp [h0, Code.syn_zero]
  · have h1 : hexCode.syn (Sum.inl ()) (hexRep 0 1) = -1 := by
      refine hexCode_syn_eq _ (Sum.inl ()) ?_
      simp only [hexRep, hexGen, Sum.elim_inl, form_mode, ↓reduceIte, one_ne_zero, Int.cast_neg,
        Int.cast_one]
      nlinarith [hcs]
    have h2 : hexCode.syn (Sum.inr ()) (hexRep 0 1) = 0 := by
      refine hexCode_syn_eq _ (Sum.inr ()) ?_
      simp only [hexRep, hexGen, Sum.elim_inr, form_mode, ↓reduceIte, one_ne_zero, Int.cast_zero]
      ring
    simp [h1, h2]
  · have h1 : hexCode.syn (Sum.inl ()) (hexRep 1 0) = 0 := by
      refine hexCode_syn_eq _ (Sum.inl ()) ?_
      simp [hexRep, hexGen]
    have h2 : hexCode.syn (Sum.inr ()) (hexRep 1 0) = 1 := by
      refine hexCode_syn_eq _ (Sum.inr ()) ?_
      simp only [hexRep, hexGen, Sum.elim_inr, form_mode, one_ne_zero, ↓reduceIte, Int.cast_one]
      nlinarith [hcs]
    simp [h1, h2]
  · have h1 : hexCode.syn (Sum.inl ()) (hexRep 1 1) = 1 := by
      refine hexCode_syn_eq _ (Sum.inl ()) ?_
      simp only [hexRep, hexGen, Sum.elim_inl, form_mode, one_ne_zero, ↓reduceIte, Int.cast_one]
      nlinarith [hcs]
    have h2 : hexCode.syn (Sum.inr ()) (hexRep 1 1) = 1 := by
      refine hexCode_syn_eq _ (Sum.inr ()) ?_
      simp only [hexRep, hexGen, Sum.elim_inr, form_mode, one_ne_zero, ↓reduceIte, Int.cast_one]
      nlinarith [hcs]
    simp [h1, h2]

theorem pnorm_hexRep_sq (x z : F2) :
    pnorm (hexRep x z) ^ 2 = if x ≠ 0 ∨ z ≠ 0 then (Real.sqrt 3)⁻¹ else 0 := by
  have hs := sqrt_three_pos
  have hs2 := sq_sqrt_three
  rcases f2_eq_zero_or_one x with rfl | rfl <;> rcases f2_eq_zero_or_one z with rfl | rfl
  · simp [hexRep, pnorm_sq]
  · simp only [hexRep, ↓reduceIte, one_ne_zero, ne_eq, not_true_eq_false, not_false_eq_true,
      or_true, pnorm_sq_mode]
    have : (hexScale / 4) ^ 2 + (hexScale * Real.sqrt 3 / 4) ^ 2 = hexScale ^ 2 / 4 := by
      nlinarith [hs2]
    rw [this, hexScale_sq]
    field_simp [hs.ne']
  · simp only [hexRep, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false,
      or_false, pnorm_sq_mode]
    rw [zero_pow two_ne_zero, add_zero, div_pow, hexScale_sq]
    field_simp [hs.ne']
    norm_num
  · simp only [hexRep, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, or_self, pnorm_sq_mode]
    have : (hexScale / 4) ^ 2 + (-(hexScale * Real.sqrt 3 / 4)) ^ 2 = hexScale ^ 2 / 4 := by
      nlinarith [hs2]
    rw [this, hexScale_sq]
    field_simp [hs.ne']

end GKP

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- **Exact concatenation distance for the hexagonal GKP code** (arXiv:2109.14645v3, §5, after
eq. (65)): for any qubit stabilizer code `S` (not necessarily CSS) and any weight-`d` logical
vector `w ∈ S.hat^⊥ \ S.hat`, the concatenation `S.gkpConcat GKP.hexCode` has a nontrivial
logical shift of exact length `√d · 3^{-1/4}`, matching `StabCode.distGE_hexConcat`. -/
theorem exists_hexConcat_logical_of_weight (S : StabCode ι) {w : Symp ι F2}
    (hw : w ∈ Symp.dual S.hat) (hwS : w ∉ S.hat) :
    ∃ y ∈ GKP.symplecticDual (S.gkpConcat GKP.hexCode), y ∉ S.gkpConcat GKP.hexCode ∧
      GKP.pnorm y = Real.sqrt (Symp.weight w) * (Real.sqrt (Real.sqrt 3))⁻¹ := by
  classical
  let y : Symp ι ℝ := GKP.glue fun j => GKP.hexRep (Symp.x w j) (Symp.z w j)
  have hcomp : ∀ j, GKP.comp j y ∈ GKP.symplecticDual GKP.hexCode.carrier := fun j => by
    rw [GKP.comp_glue]; exact GKP.hexRep_mem_symplecticDual _ _
  have hcls : GKP.classVec GKP.hexCode 2 y = w := by
    funext k
    rcases k with j | j
    · simp only [GKP.classVec, Sum.elim_inl, GKP.comp_glue, y]
      exact (GKP.hexRep_syn (Symp.x w j) (Symp.z w j)).1
    · simp only [GKP.classVec, Sum.elim_inr, GKP.comp_glue, y]
      exact (GKP.hexRep_syn (Symp.x w j) (Symp.z w j)).2
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [symplecticDual_gkpConcat GKP.hexCode_numLevels, GKP.mem_concat]
    exact ⟨hcomp, hcls.symm ▸ hw⟩
  · rw [gkpConcat, GKP.mem_concat]
    rintro ⟨_, h⟩
    exact hwS (hcls ▸ h)
  · have hsq : GKP.pnorm y ^ 2 =
        (Real.sqrt (Symp.weight w) * (Real.sqrt (Real.sqrt 3))⁻¹) ^ 2 := by
      rw [GKP.pnorm_sq_eq_sum_comp]
      have hterm : ∀ j : ι, GKP.pnorm (GKP.comp j y) ^ 2 =
          if j ∈ Symp.support w then (Real.sqrt 3)⁻¹ else 0 := fun j => by
        rw [GKP.comp_glue, GKP.pnorm_hexRep_sq]
        by_cases h : w (Sum.inl j) ≠ 0 ∨ w (Sum.inr j) ≠ 0
        · simp [Symp.mem_support, h]
        · simp [Symp.mem_support, h]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_pow,
        Real.sq_sqrt GKP.sqrt_three_pos.le]
      rfl
    exact (pow_left_inj₀ (GKP.pnorm_nonneg _) (by positivity) two_ne_zero).1 hsq

end StabCode

/-! ## Section 2: Nearest-dual-vector / minimum-energy decoding (CEA §6) -/

namespace GKP

variable {ι : Type*} [Fintype ι]

/-- `ê` is a minimum-energy (shortest) shift consistent with the syndrome of `e`
(arXiv:2109.14645v3, §6). -/
def IsMinEnergyShift (L : Submodule ℤ (Symp ι ℝ)) (e ê : Symp ι ℝ) : Prop :=
  ê - e ∈ symplecticDual L ∧ ∀ e', e' - e ∈ symplecticDual L → pnorm ê ≤ pnorm e'

/-- `u` is a nearest vector in the dual lattice `L^⊥` to `e₀` (arXiv:2109.14645v3, §6). -/
def IsNearestDual (L : Submodule ℤ (Symp ι ℝ)) (e₀ u : Symp ι ℝ) : Prop :=
  u ∈ symplecticDual L ∧ ∀ v ∈ symplecticDual L, pnorm (e₀ - u) ≤ pnorm (e₀ - v)

/-- **Equivalence of minimum-energy and nearest-dual-vector decoding** (arXiv:2109.14645v3, §6):
for any syndrome representative `e₀ ∈ e + L^⊥`, `u` is a nearest dual vector to `e₀` if and only
if `e₀ - u` is a minimum-energy shift in the syndrome coset `e + L^⊥`. -/
theorem isNearestDual_iff_isMinEnergyShift {L : Submodule ℤ (Symp ι ℝ)} {e e₀ u : Symp ι ℝ}
    (h0 : e₀ - e ∈ symplecticDual L) :
    IsNearestDual L e₀ u ↔ IsMinEnergyShift L e (e₀ - u) := by
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨?_, fun e' he' => ?_⟩
    · have hsub : (e₀ - u) - e = (e₀ - e) - u := by abel
      rw [hsub]
      exact sub_mem h0 hu
    · have hv : e₀ - e' ∈ symplecticDual L := by
        have hsub : e₀ - e' = (e₀ - e) - (e' - e) := by abel
        rw [hsub]
        exact sub_mem h0 he'
      have h := hmin (e₀ - e') hv
      simpa using h
  · rintro ⟨hsub, hmin⟩
    have hu : u ∈ symplecticDual L := by
      have heq : u = (e₀ - e) - ((e₀ - u) - e) := by abel
      rw [heq]
      exact sub_mem h0 hsub
    refine ⟨hu, fun v hv => hmin (e₀ - v) ?_⟩
    have heq : (e₀ - v) - e = (e₀ - e) - v := by abel
    rw [heq]
    exact sub_mem h0 hv

/-- Minimum-energy decoding succeeds whenever `pnorm e < δ / 2`. -/
theorem sub_mem_of_isMinEnergyShift {L : Submodule ℤ (Symp ι ℝ)} {δ : ℝ} (hL : DistGE L δ)
    {e ê : Symp ι ℝ} (he : pnorm e < δ / 2) (hmin : IsMinEnergyShift L e ê) :
    e - ê ∈ L := by
  have hle : pnorm ê ≤ pnorm e := hmin.2 e (by rw [sub_self]; exact zero_mem _)
  have hsyn : e - ê ∈ symplecticDual L := by
    have : e - ê = -(ê - e) := by abel
    rw [this]; exact neg_mem hmin.1
  exact sub_mem_of_distGE hL he (lt_of_le_of_lt hle he) hsyn

/-- Nearest-dual-vector decoding succeeds whenever `pnorm e < δ / 2`. -/
theorem sub_mem_of_isNearestDual {L : Submodule ℤ (Symp ι ℝ)} {δ : ℝ} (hL : DistGE L δ)
    {e e₀ u : Symp ι ℝ} (he : pnorm e < δ / 2) (h0 : e₀ - e ∈ symplecticDual L)
    (hnear : IsNearestDual L e₀ u) : e - (e₀ - u) ∈ L :=
  sub_mem_of_isMinEnergyShift hL he ((isNearestDual_iff_isMinEnergyShift h0).1 hnear)

variable [DecidableEq ι]

/-- **Existence of a nearest dual lattice vector** (arXiv:2109.14645v3, §6): for every full-rank
lattice `L` and every `e₀ ∈ ℝ^{2n}`, a nearest vector in `L^⊥` exists. -/
theorem exists_isNearestDual (L : Lattice ι) (e₀ : Symp ι ℝ) :
    ∃ u, IsNearestDual L.carrier e₀ u := by
  classical
  -- Express `v ∈ L^⊥` in the dual basis `L.dualGen`, where `k i = Symp.form (L.gen i) v`.
  let R : ℝ := ∑ i, pnorm (L.gen i)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => pnorm_nonneg _
  let B : ℤ := Int.ceil (2 * R * pnorm e₀)
  let box : Finset (ι ⊕ ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
  have h0B : 0 ≤ B := Int.ceil_nonneg (by positivity [pnorm_nonneg e₀])
  have hzero_mem : (0 : ι ⊕ ι → ℤ) ∈ box :=
    Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨by simp only [Pi.zero_apply]; omega, h0B⟩
  let toVec : (ι ⊕ ι → ℤ) → Symp ι ℝ := fun k => ∑ i, (k i : ℝ) • L.dualGen i
  have htoVec_mem : ∀ k, toVec k ∈ symplecticDual L.carrier := fun k => by
    rw [L.symplecticDual_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨k₀, hk₀, hmin⟩ := box.exists_min_image (fun k => pnorm (e₀ - toVec k)) ⟨0, hzero_mem⟩
  refine ⟨toVec k₀, htoVec_mem k₀, fun v hv => ?_⟩
  by_cases hfar : pnorm e₀ < pnorm (e₀ - v)
  · have hle0 := hmin 0 hzero_mem
    have htv0 : toVec 0 = 0 := by simp [toVec]
    rw [htv0, sub_zero] at hle0
    exact hle0.trans hfar.le
  · push Not at hfar
    have hv_bound : pnorm v ≤ 2 * pnorm e₀ := by
      have heq : v = e₀ - (e₀ - v) := by abel
      rw [heq]
      linarith [pnorm_sub_le e₀ (e₀ - v)]
    have hcoeff : ∀ i, ∃ c : ℤ, Symp.form (L.gen i) v = c :=
      L.mem_symplecticDual_carrier.1 hv
    choose c hc using hcoeff
    have hvc : toVec c = v := by
      conv_rhs => rw [L.eq_sum_form_smul_dualGen v]
      exact Finset.sum_congr rfl fun i _ => by rw [hc i]
    have hc_mem : c ∈ box := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h1 : |(c i : ℝ)| ≤ pnorm (L.gen i) * pnorm v := by
        rw [← hc i]; exact abs_form_le _ _
      have h2 : pnorm (L.gen i) ≤ R :=
        Finset.single_le_sum (fun j _ => pnorm_nonneg _) (Finset.mem_univ i)
      have h3 : |(c i : ℝ)| ≤ 2 * R * pnorm e₀ := by
        calc |(c i : ℝ)| ≤ pnorm (L.gen i) * pnorm v := h1
          _ ≤ R * (2 * pnorm e₀) := mul_le_mul h2 hv_bound (pnorm_nonneg v) hR0
          _ = 2 * R * pnorm e₀ := by ring
      have h4 : |(c i : ℝ)| ≤ (B : ℝ) := h3.trans (Int.le_ceil _)
      have h5 := abs_le.1 h4
      exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    have hle := hmin c hc_mem
    rwa [hvc] at hle

/-- **Existence of a minimum-energy shift** (arXiv:2109.14645v3, §6). -/
theorem exists_isMinEnergyShift (L : Lattice ι) (e : Symp ι ℝ) :
    ∃ ê, IsMinEnergyShift L.carrier e ê := by
  obtain ⟨u, hu⟩ := exists_isNearestDual L e
  exact ⟨e - u, (isNearestDual_iff_isMinEnergyShift (by rw [sub_self]; exact zero_mem _)).1 hu⟩

end GKP

/-! ## Section 3: Determinant and code dimension of a glued lattice (CEA §7.1) -/

namespace GKP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Lattice

/-- **Determinant of a glued lattice** (arXiv:2109.14645v3, §7.1): if `L₁.carrier ≤ L₂.carrier`,
so `L₂` is obtained from `L₁` by adjoining cosets from the finite abelian glue group `L₂ / L₁`
(not assumed cyclic), then `|det L₁| = |det L₂| · [L₂ : L₁]`. -/
theorem abs_det_eq_mul_relIndex (L₁ L₂ : Lattice ι) (hle : L₁.carrier ≤ L₂.carrier) :
    |L₁.gen.det| = |L₂.gen.det| *
      ((L₁.carrier.toAddSubgroup).relIndex L₂.carrier.toAddSubgroup : ℝ) := by
  let b₁ : Basis (ι ⊕ ι) ℤ L₁.carrier.toAddSubgroup.toIntSubmodule :=
    L₁.basis.map (LinearEquiv.ofEq _ _ (Submodule.toAddSubgroup_toIntSubmodule _).symm)
  let b₂ : Basis (ι ⊕ ι) ℤ L₂.carrier.toAddSubgroup.toIntSubmodule :=
    L₂.basis.map (LinearEquiv.ofEq _ _ (Submodule.toAddSubgroup_toIntSubmodule _).symm)
  have hb₁ (i : ι ⊕ ι) : (b₁ i : Symp ι ℝ) = L₁.gen i := by
    simp only [b₁, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Lattice.basis_apply]
  have hb₂ (i : ι ⊕ ι) : (b₂ i : Symp ι ℝ) = L₂.gen i := by
    simp only [b₂, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Lattice.basis_apply]
  let incl : L₁.carrier.toAddSubgroup.toIntSubmodule →ₗ[ℤ]
      L₂.carrier.toAddSubgroup.toIntSubmodule :=
    Submodule.inclusion hle
  let B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := b₂.toMatrix (fun j => incl (b₁ j))
  have hrel : (L₁.carrier.toAddSubgroup).relIndex L₂.carrier.toAddSubgroup = B.det.natAbs := by
    rw [AddSubgroup.relIndex_eq_natAbs_det _ _ hle b₁ b₂, Basis.det_apply]
    rfl
  have hmat : L₁.gen = (Bᵀ.map (Int.cast : ℤ → ℝ)) * L₂.gen := by
    ext j k
    have hsum := b₂.sum_repr (incl (b₁ j))
    have hcoe := congrArg (fun x : L₂.carrier.toAddSubgroup.toIntSubmodule => (x : Symp ι ℝ) k) hsum
    rw [Submodule.coe_sum, Finset.sum_apply] at hcoe
    have hlhs : ((incl (b₁ j) : L₂.carrier.toAddSubgroup.toIntSubmodule) : Symp ι ℝ) k =
        L₁.gen j k := by
      change (b₁ j : Symp ι ℝ) k = _
      rw [hb₁]
    rw [hlhs] at hcoe
    rw [← hcoe, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Submodule.coe_smul, Pi.smul_apply, hb₂, Matrix.map_apply, Matrix.transpose_apply,
      zsmul_eq_mul, B, Basis.toMatrix_apply]
  rw [hrel, hmat, Matrix.det_mul, abs_mul]
  have hdetB : (Bᵀ.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := by
    have h := (Int.castRingHom ℝ).map_det Bᵀ
    simp only [eq_intCast, Matrix.det_transpose] at h
    exact h.symm
  rw [hdetB, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, mul_comm]

/-- Equivalently, `|det L₂| = |det L₁| / [L₂ : L₁]`. -/
theorem abs_det_glued (L₁ L₂ : Lattice ι) (hle : L₁.carrier ≤ L₂.carrier) :
    |L₂.gen.det| = |L₁.gen.det| /
      ((L₁.carrier.toAddSubgroup).relIndex L₂.carrier.toAddSubgroup : ℝ) := by
  have h := abs_det_eq_mul_relIndex L₁ L₂ hle
  have hne : ((L₁.carrier.toAddSubgroup).relIndex L₂.carrier.toAddSubgroup : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact L₁.det_ne_zero (abs_eq_zero.1 h)
  rw [h, mul_div_cancel_right₀ _ hne]

end Lattice

namespace Code

/-- **Code dimension of a glued GKP code** (arXiv:2109.14645v3, §7.1): gluing `C₁` into an
integral superlattice `C₂` divides the number of logical levels by the order `[C₂ : C₁]` of the
glue group `C₂ / C₁`. -/
theorem numLevels_mul_relIndex_eq (C₁ C₂ : Code ι) (hle : C₁.carrier ≤ C₂.carrier) :
    C₂.numLevels * (C₁.carrier.toAddSubgroup).relIndex C₂.carrier.toAddSubgroup = C₁.numLevels := by
  have h := Lattice.abs_det_eq_mul_relIndex C₁.toLattice C₂.toLattice hle
  rw [← C₁.numLevels_eq_abs_det, ← C₂.numLevels_eq_abs_det] at h
  exact_mod_cast h.symm

end Code

end GKP

/-! ## Section 4: Tensor product GKP codes `C₁ ⊗ L₂` and Theorem 6 upper bound (CEA §7.2) -/

namespace GKP

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The block generator matrix `M₁ ⊗ M₂` of a tensor product of a one-mode lattice `M₁` with a
`κ`-dimensional Euclidean lattice `M₂` (arXiv:2109.14645v3, §7.2). -/
def tensorGen (M₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) (M₂ : Matrix κ κ ℝ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  Matrix.fromBlocks
    (M₁ (Sum.inl ()) (Sum.inl ()) • M₂) (M₁ (Sum.inl ()) (Sum.inr ()) • M₂)
    (M₁ (Sum.inr ()) (Sum.inl ()) • M₂) (M₁ (Sum.inr ()) (Sum.inr ()) • M₂)

/-- The integer symplectic Gram matrix `A₁ ⊗ G₂` of a tensor product code
(arXiv:2109.14645v3, §7.2). -/
def tensorGramInt (A₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ) (G₂ : Matrix κ κ ℤ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ :=
  Matrix.fromBlocks
    (A₁ (Sum.inl ()) (Sum.inl ()) • G₂) (A₁ (Sum.inl ()) (Sum.inr ()) • G₂)
    (A₁ (Sum.inr ()) (Sum.inl ()) • G₂) (A₁ (Sum.inr ()) (Sum.inr ()) • G₂)

omit [Fintype κ] [DecidableEq κ] in
theorem tensorGen_row_inl (M₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) (M₂ : Matrix κ κ ℝ) (i : κ) :
    tensorGen M₁ M₂ (Sum.inl i) = tensor (M₁ (Sum.inl ())) (M₂ i) := by
  funext j
  rcases j with j | j <;> simp [tensorGen, tensor]

omit [Fintype κ] [DecidableEq κ] in
theorem tensorGen_row_inr (M₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) (M₂ : Matrix κ κ ℝ) (i : κ) :
    tensorGen M₁ M₂ (Sum.inr i) = tensor (M₁ (Sum.inr ())) (M₂ i) := by
  funext j
  rcases j with j | j <;> simp [tensorGen, tensor]

/-- Determinant of a 2×2 scalar-block matrix `[[a I, b I], [c I, d I]]`. -/
private theorem det_fromBlocks_smul_one {m : Type*} [Fintype m] [DecidableEq m] (a b c d : ℝ) :
    (Matrix.fromBlocks (a • (1 : Matrix m m ℝ)) (b • (1 : Matrix m m ℝ))
      (c • (1 : Matrix m m ℝ)) (d • (1 : Matrix m m ℝ))).det =
      (a * d - b * c) ^ Fintype.card m := by
  by_cases ha : a = 0
  · subst ha
    have hfac : Matrix.fromBlocks ((0 : ℝ) • (1 : Matrix m m ℝ)) (b • (1 : Matrix m m ℝ))
        (c • (1 : Matrix m m ℝ)) (d • (1 : Matrix m m ℝ)) =
        J m ℝ * Matrix.fromBlocks (c • (1 : Matrix m m ℝ)) (d • (1 : Matrix m m ℝ))
          0 ((-b) • (1 : Matrix m m ℝ)) := by
      rw [J, Matrix.fromBlocks_multiply]
      congr 1 <;> simp
    rw [hfac, Matrix.det_mul, Matrix.det_J, one_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one, ← mul_pow]
    congr 1; ring
  · have hfac : Matrix.fromBlocks (a • (1 : Matrix m m ℝ)) (b • (1 : Matrix m m ℝ))
        (c • (1 : Matrix m m ℝ)) (d • (1 : Matrix m m ℝ)) =
        Matrix.fromBlocks (1 : Matrix m m ℝ) 0 ((c / a) • (1 : Matrix m m ℝ)) 1 *
        Matrix.fromBlocks (a • (1 : Matrix m m ℝ)) (b • (1 : Matrix m m ℝ))
          0 ((d - b * c / a) • (1 : Matrix m m ℝ)) := by
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp
      · simp only [smul_mul, one_mul, mul_zero, add_zero, smul_smul]
        congr 1; field_simp [ha]
      · simp only [smul_mul, one_mul, smul_smul, ← add_smul]
        congr 1; field_simp [ha]; ring
    rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, one_mul, Matrix.det_smul, Matrix.det_smul, Matrix.det_one,
      mul_one, mul_one, ← mul_pow]
    congr 1; field_simp [ha]

theorem det_unit_sum (M₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    M₁.det = M₁ (Sum.inl ()) (Sum.inl ()) * M₁ (Sum.inr ()) (Sum.inr ()) -
      M₁ (Sum.inl ()) (Sum.inr ()) * M₁ (Sum.inr ()) (Sum.inl ()) := by
  have heq : M₁ = Matrix.fromBlocks
      (M₁ (Sum.inl ()) (Sum.inl ()) • (1 : Matrix Unit Unit ℝ))
      (M₁ (Sum.inl ()) (Sum.inr ()) • (1 : Matrix Unit Unit ℝ))
      (M₁ (Sum.inr ()) (Sum.inl ()) • (1 : Matrix Unit Unit ℝ))
      (M₁ (Sum.inr ()) (Sum.inr ()) • (1 : Matrix Unit Unit ℝ)) := by
    ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;> simp
  conv_lhs => rw [heq]
  rw [det_fromBlocks_smul_one]
  simp

/-- `det (M₁ ⊗ M₂) = (det M₁)^{|κ|} · (det M₂)²`. -/
theorem det_tensorGen (M₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) (M₂ : Matrix κ κ ℝ) :
    (tensorGen M₁ M₂).det = M₁.det ^ Fintype.card κ * M₂.det ^ 2 := by
  have hfac : tensorGen M₁ M₂ =
      Matrix.fromBlocks
        (M₁ (Sum.inl ()) (Sum.inl ()) • (1 : Matrix κ κ ℝ))
        (M₁ (Sum.inl ()) (Sum.inr ()) • (1 : Matrix κ κ ℝ))
        (M₁ (Sum.inr ()) (Sum.inl ()) • (1 : Matrix κ κ ℝ))
        (M₁ (Sum.inr ()) (Sum.inr ()) • (1 : Matrix κ κ ℝ)) *
      Matrix.fromBlocks M₂ 0 0 M₂ := by
    rw [tensorGen, Matrix.fromBlocks_multiply]
    congr 1 <;> simp
  rw [hfac, Matrix.det_mul, det_fromBlocks_smul_one, ← det_unit_sum,
    Matrix.det_fromBlocks_zero₂₁, sq]

omit [DecidableEq κ] in
/-- The symplectic Gram matrix of `tensorGen C₁.gen M₂` is `tensorGramInt C₁.gramInt G₂`
(`A₁ ⊗ G₂`, arXiv:2109.14645v3, §7.2). -/
theorem form_tensorGen (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (G₂ : Matrix κ κ ℤ)
    (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) (a b : κ ⊕ κ) :
    Symp.form (tensorGen C₁.gen M₂ a) (tensorGen C₁.gen M₂ b) =
      (tensorGramInt C₁.gramInt G₂ a b : ℝ) := by
  have hdot : ∀ i j : κ, M₂ i ⬝ᵥ M₂ j = (G₂ i j : ℝ) := fun i j => by
    have h := congrFun (congrFun hG₂ i) j
    simpa [Matrix.mul_apply, dotProduct] using h
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [tensorGen_row_inl, tensorGen_row_inr, form_tensor, C₁.form_gen, hdot,
      tensorGramInt, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
      Int.cast_mul]

/-- The tensor product GKP code `C₁ ⊗ L₂` of a one-mode GKP code `C₁` and an integral Euclidean
lattice with generator matrix `M₂` and Gram matrix `G₂ = M₂ M₂ᵀ` (arXiv:2109.14645v3, §7.2). -/
noncomputable def tensorCode (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) : Code κ where
  gen := tensorGen C₁.gen M₂
  det_ne_zero := by
    rw [det_tensorGen]
    exact mul_ne_zero (pow_ne_zero _ C₁.det_ne_zero) (pow_ne_zero _ hM₂)
  gramInt := tensorGramInt C₁.gramInt G₂
  gram_eq := by
    ext a b
    rw [Lattice.gram_apply, Matrix.map_apply]
    exact form_tensorGen C₁ M₂ G₂ hG₂ a b

/-- The stabilizer lattice of `tensorCode` is `GKP.tensorLattice C₁.carrier L₂`. -/
theorem tensorCode_carrier (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) :
    (tensorCode C₁ M₂ hM₂ G₂ hG₂).carrier =
      tensorLattice C₁.carrier (Submodule.span ℤ (Set.range M₂)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    change tensorGen C₁.gen M₂ a ∈ _
    rcases a with i | i
    · rw [tensorGen_row_inl]
      exact Submodule.subset_span ⟨C₁.gen (Sum.inl ()), Submodule.subset_span ⟨Sum.inl (), rfl⟩,
        M₂ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    · rw [tensorGen_row_inr]
      exact Submodule.subset_span ⟨C₁.gen (Sum.inr ()), Submodule.subset_span ⟨Sum.inr (), rfl⟩,
        M₂ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have haddL : ∀ (x₁ x₂ : Symp Unit ℝ) (w : κ → ℝ),
        tensor (x₁ + x₂) w = tensor x₁ w + tensor x₂ w := fun x₁ x₂ w => by
      funext j; rcases j with j | j <;> simp [tensor, add_mul]
    have hsmulL : ∀ (c : ℤ) (x : Symp Unit ℝ) (w : κ → ℝ),
        tensor (c • x) w = c • tensor x w := fun c x w => by
      funext j; rcases j with j | j <;> simp [tensor, zsmul_eq_mul, mul_assoc]
    have haddR : ∀ (x : Symp Unit ℝ) (w₁ w₂ : κ → ℝ),
        tensor x (w₁ + w₂) = tensor x w₁ + tensor x w₂ := fun x w₁ w₂ => by
      funext j; rcases j with j | j <;> simp [tensor]
    have hsmulR : ∀ (c : ℤ) (x : Symp Unit ℝ) (w : κ → ℝ),
        tensor x (c • w) = c • tensor x w := fun c x w => by
      funext j; rcases j with j | j <;> simp [tensor, zsmul_eq_mul, mul_left_comm]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        rcases a with ⟨⟩ | ⟨⟩
        · rw [← tensorGen_row_inl C₁.gen M₂ i]
          exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        · rw [← tensorGen_row_inr C₁.gen M₂ i]
          exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
      | zero =>
        have h0 : tensor (C₁.gen a) (0 : κ → ℝ) = 0 := by
          funext j; rcases j with j | j <;> simp [tensor]
        rw [h0]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [haddR]; exact add_mem ih₁ ih₂
      | smul c w _ ih => rw [hsmulR]; exact Submodule.smul_mem _ c ih
    | zero =>
      have h0 : tensor (0 : Symp Unit ℝ) w = 0 := by
        funext j; rcases j with j | j <;> simp [tensor]
      rw [h0]; exact zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [haddL]; exact add_mem ih₁ ih₂
    | smul c x _ ih => rw [hsmulL]; exact Submodule.smul_mem _ c ih

/-- **Number of logical levels of a tensor product code** (arXiv:2109.14645v3, §7.2):
`d_⊗ = d₁^{|κ|} · |det G₂| = d₁^{|κ|} · (det M₂)²`. -/
theorem tensorCode_numLevels (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) :
    (tensorCode C₁ M₂ hM₂ G₂ hG₂).numLevels =
      C₁.numLevels ^ Fintype.card κ * G₂.det.natAbs := by
  have h1 := (tensorCode C₁ M₂ hM₂ G₂ hG₂).numLevels_eq_abs_det
  change ((tensorCode C₁ M₂ hM₂ G₂ hG₂).numLevels : ℝ) = |(tensorGen C₁.gen M₂).det| at h1
  rw [det_tensorGen, abs_mul, abs_pow, ← C₁.numLevels_eq_abs_det] at h1
  have hdetG : (G₂.det.natAbs : ℝ) = |M₂.det ^ 2| := by
    have h := congrArg Matrix.det hG₂
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h
    have hcast : (G₂.map (Int.cast : ℤ → ℝ)).det = (G₂.det : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det G₂).symm
    rw [hcast] at h
    rw [Nat.cast_natAbs, Int.cast_abs, ← h]
  rw [← hdetG] at h1
  exact_mod_cast h1

/-- **Dual generator matrix of a tensor product code** (arXiv:2109.14645v3, §7.2):
`(M₁ ⊗ M₂)^⊥ = M₁^⊥ ⊗ M₂⁻¹ᵀ`. -/
theorem tensorCode_dualGen (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) :
    (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.dualGen =
      tensorGen C₁.toLattice.dualGen M₂⁻¹ᵀ := by
  have hinv : M₂ * M₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂ (isUnit_iff_ne_zero.2 hM₂)
  have hdot : ∀ i j : κ, M₂ i ⬝ᵥ M₂⁻¹ᵀ j = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hinv i) j
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h
  have hform : ∀ a b : κ ⊕ κ,
      Symp.form ((tensorCode C₁ M₂ hM₂ G₂ hG₂).gen a)
        (tensorGen C₁.toLattice.dualGen M₂⁻¹ᵀ b) = if a = b then 1 else 0 := by
    intro a b
    change Symp.form (tensorGen C₁.gen M₂ a) (tensorGen C₁.toLattice.dualGen M₂⁻¹ᵀ b) = _
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [tensorGen_row_inl, tensorGen_row_inr, form_tensor, hdot,
        C₁.toLattice.form_dualGen, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;>
      split_ifs <;> simp
  ext b c
  have hrec := (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.eq_sum_form_smul_dualGen
    (tensorGen C₁.toLattice.dualGen M₂⁻¹ᵀ b)
  have hsum : ∑ a, Symp.form ((tensorCode C₁ M₂ hM₂ G₂ hG₂).gen a)
      (tensorGen C₁.toLattice.dualGen M₂⁻¹ᵀ b) •
        (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.dualGen a =
      (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.dualGen b := by
    rw [Finset.sum_eq_single b]
    · simp [hform b b]
    · intro a _ hab; simp [hform a b, hab]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hsum] at hrec
  exact (congrFun hrec c).symm

/-- The Euclidean dual of `span ℤ (range M₂)` is `span ℤ (range M₂⁻¹ᵀ)`. -/
theorem euclideanDual_span_range (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0) :
    euclideanDual (Submodule.span ℤ (Set.range M₂)) = Submodule.span ℤ (Set.range M₂⁻¹ᵀ) := by
  have hinv : M₂ * M₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂ (isUnit_iff_ne_zero.2 hM₂)
  have hinvL : M₂⁻¹ * M₂ = 1 := Matrix.nonsing_inv_mul M₂ (isUnit_iff_ne_zero.2 hM₂)
  have hdot : ∀ i j : κ, M₂ i ⬝ᵥ M₂⁻¹ᵀ j = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hinv i) j
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h
  apply le_antisymm
  · intro y hy
    have hk : ∀ i, ∃ k : ℤ, M₂ i ⬝ᵥ y = k := fun i =>
      hy (M₂ i) (Submodule.subset_span ⟨i, rfl⟩)
    choose k hk using hk
    have hy_eq : y = ∑ i, (k i : ℝ) • M₂⁻¹ᵀ i := by
      have hmul : M₂ *ᵥ y = fun i => (k i : ℝ) := funext fun i => by
        simpa [Matrix.mulVec, dotProduct] using hk i
      have hy' : y = M₂⁻¹ *ᵥ (fun i => (k i : ℝ)) := by
        rw [← hmul, Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
      funext j
      rw [hy', Matrix.mulVec, dotProduct, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hy_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩ x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨if i = j then 1 else 0, by rw [hdot]; split_ifs <;> simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ h₁ h₂ =>
      obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
      exact ⟨a + b, by rw [add_dotProduct, ha, hb, Int.cast_add]⟩
    | smul c x _ h =>
      obtain ⟨a, ha⟩ := h
      exact ⟨c * a, by rw [smul_dotProduct, ha, zsmul_eq_mul, Int.cast_mul]⟩

/-- **Symplectic dual of a tensor product code** (arXiv:2109.14645v3, §7.2):
`(L₁ ⊗ L₂)^⊥ = L₁^⊥ ⊗ L₂*`. -/
theorem tensorCode_symplecticDual (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) :
    symplecticDual (tensorCode C₁ M₂ hM₂ G₂ hG₂).carrier =
      tensorLattice (symplecticDual C₁.carrier)
        (euclideanDual (Submodule.span ℤ (Set.range M₂))) := by
  rw [(tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.symplecticDual_eq,
    C₁.toLattice.symplecticDual_eq, euclideanDual_span_range M₂ hM₂]
  change Submodule.span ℤ (Set.range (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.dualGen) =
    tensorLattice (Submodule.span ℤ (Set.range C₁.toLattice.dualGen))
      (Submodule.span ℤ (Set.range M₂⁻¹ᵀ))
  rw [tensorCode_dualGen]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rcases a with i | i
    · rw [tensorGen_row_inl]
      exact Submodule.subset_span ⟨C₁.toLattice.dualGen (Sum.inl ()),
        Submodule.subset_span ⟨Sum.inl (), rfl⟩, M₂⁻¹ᵀ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    · rw [tensorGen_row_inr]
      exact Submodule.subset_span ⟨C₁.toLattice.dualGen (Sum.inr ()),
        Submodule.subset_span ⟨Sum.inr (), rfl⟩, M₂⁻¹ᵀ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have haddL : ∀ (x₁ x₂ : Symp Unit ℝ) (w : κ → ℝ),
        tensor (x₁ + x₂) w = tensor x₁ w + tensor x₂ w := fun x₁ x₂ w => by
      funext j; rcases j with j | j <;> simp [tensor, add_mul]
    have hsmulL : ∀ (c : ℤ) (x : Symp Unit ℝ) (w : κ → ℝ),
        tensor (c • x) w = c • tensor x w := fun c x w => by
      funext j; rcases j with j | j <;> simp [tensor, zsmul_eq_mul, mul_assoc]
    have haddR : ∀ (x : Symp Unit ℝ) (w₁ w₂ : κ → ℝ),
        tensor x (w₁ + w₂) = tensor x w₁ + tensor x w₂ := fun x w₁ w₂ => by
      funext j; rcases j with j | j <;> simp [tensor]
    have hsmulR : ∀ (c : ℤ) (x : Symp Unit ℝ) (w : κ → ℝ),
        tensor x (c • w) = c • tensor x w := fun c x w => by
      funext j; rcases j with j | j <;> simp [tensor, zsmul_eq_mul, mul_left_comm]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        rcases a with ⟨⟩ | ⟨⟩
        · rw [← tensorGen_row_inl C₁.toLattice.dualGen M₂⁻¹ᵀ i]
          exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
        · rw [← tensorGen_row_inr C₁.toLattice.dualGen M₂⁻¹ᵀ i]
          exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
      | zero =>
        have h0 : tensor (C₁.toLattice.dualGen a) (0 : κ → ℝ) = 0 := by
          funext j; rcases j with j | j <;> simp [tensor]
        rw [h0]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [haddR]; exact add_mem ih₁ ih₂
      | smul c w _ ih => rw [hsmulR]; exact Submodule.smul_mem _ c ih
    | zero =>
      have h0 : tensor (0 : Symp Unit ℝ) w = 0 := by
        funext j; rcases j with j | j <;> simp [tensor]
      rw [h0]; exact zero_mem _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [haddL]; exact add_mem ih₁ ih₂
    | smul c x _ ih => rw [hsmulL]; exact Submodule.smul_mem _ c ih

omit [DecidableEq κ] in
/-- `pnorm (tensor x w) = pnorm x * √(w · w)`. -/
theorem pnorm_tensor (x : Symp Unit ℝ) (w : κ → ℝ) :
    pnorm (tensor x w) = pnorm x * Real.sqrt (w ⬝ᵥ w) := by
  have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hsq : pnorm (tensor x w) ^ 2 = (pnorm x * Real.sqrt (w ⬝ᵥ w)) ^ 2 := by
    rw [pnorm_tensor_sq, mul_pow, Real.sq_sqrt hw0]
  exact (pow_left_inj₀ (pnorm_nonneg _) (mul_nonneg (pnorm_nonneg _) (Real.sqrt_nonneg _))
    two_ne_zero).1 hsq

omit [DecidableEq κ] in
/-- **Theorem 6 upper bound under a non-integer pairing** (arXiv:2109.14645v3, Theorem 6):
if `x ∈ L₁^⊥` and `w ∈ L₂*` have dual witnesses `x' ∈ L₁^⊥`, `w' ∈ L₂*` whose product pairing
`ω(x, x') (w · w')` is not an integer (in particular, if it lies in `(0, 1)`), then
`tensor x w ∈ (L₁ ⊗ L₂)^⊥ \ (L₁ ⊗ L₂)`, hence `Δ_⊗ ≤ |x| · |w|`. -/
theorem le_mul_of_distGE_tensorLattice_of_pairing
    {L₁ : Submodule ℤ (Symp Unit ℝ)} {L₂ : Submodule ℤ (κ → ℝ)} {δ : ℝ}
    (hdist : DistGE (tensorLattice L₁ L₂) δ)
    {x : Symp Unit ℝ} (hx : x ∈ symplecticDual L₁)
    {w : κ → ℝ} (hw : w ∈ euclideanDual L₂)
    {x' : Symp Unit ℝ} (hx' : x' ∈ symplecticDual L₁)
    {w' : κ → ℝ} (hw' : w' ∈ euclideanDual L₂)
    (hpair : ∀ k : ℤ, Symp.form x x' * (w ⬝ᵥ w') ≠ k) :
    δ ≤ pnorm x * Real.sqrt (w ⬝ᵥ w) := by
  have hmem : tensor x w ∈ symplecticDual (tensorLattice L₁ L₂) :=
    tensor_mem_symplecticDual hx hw
  have hnot : tensor x w ∉ tensorLattice L₁ L₂ := by
    intro h
    obtain ⟨k, hk⟩ := tensor_mem_symplecticDual hx' hw' (tensor x w) h
    rw [form_tensor] at hk
    exact hpair k hk
  simpa [pnorm_tensor] using hdist (tensor x w) hmem hnot

/-- Rational coordinate extraction for a vector `w ∈ L₂*` of an integral Euclidean lattice. -/
private theorem exists_rat_coords_euclideanDual (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ))
    {w : κ → ℝ} (hw : w ∈ euclideanDual (Submodule.span ℤ (Set.range M₂))) :
    ∃ v : κ → ℚ, w = ∑ j, (v j : ℝ) • M₂ j := by
  have hdetG : G₂.det ≠ 0 := by
    have h := congrArg Matrix.det hG₂
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h
    have hcast : (G₂.map (Int.cast : ℤ → ℝ)).det = (G₂.det : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det G₂).symm
    intro h0
    rw [h0, Int.cast_zero] at hcast
    exact hM₂ (sq_eq_zero_iff.1 (h.trans hcast))
  have hK : ∀ i, ∃ K : ℤ, M₂ i ⬝ᵥ w = K := fun i =>
    hw (M₂ i) (Submodule.subset_span ⟨i, rfl⟩)
  choose K hK using hK
  let Gq : Matrix κ κ ℚ := G₂.map (Int.cast : ℤ → ℚ)
  have hGq_det : Gq.det ≠ 0 := by
    have h : Gq.det = (G₂.det : ℚ) := by
      simpa [Gq] using ((Int.castRingHom ℚ).map_det G₂).symm
    rw [h]; exact_mod_cast hdetG
  let v : κ → ℚ := Gq⁻¹ *ᵥ fun i => (K i : ℚ)
  refine ⟨v, ?_⟩
  have hGv : Gq *ᵥ v = fun i => (K i : ℚ) := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Gq (isUnit_iff_ne_zero.2 hGq_det),
      Matrix.one_mulVec]
  have hMv : M₂ *ᵥ (∑ j, (v j : ℝ) • M₂ j) = M₂ *ᵥ w := by
    funext i
    have h1 : (M₂ *ᵥ w) i = (K i : ℝ) := by
      simpa [Matrix.mulVec, dotProduct] using hK i
    have h2 : (M₂ *ᵥ (∑ j, (v j : ℝ) • M₂ j)) i = ∑ j, (G₂ i j : ℝ) * (v j : ℝ) := by
      rw [Matrix.mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul, mul_comm]
      have hij := congrFun (congrFun hG₂ i) j
      simpa [Matrix.mul_apply, dotProduct] using congrArg (· * (v j : ℝ)) hij
    have h3 : (∑ j, (G₂ i j : ℚ) * v j) = (K i : ℚ) := by
      simpa [Matrix.mulVec, dotProduct, Gq] using congrFun hGv i
    rw [h1, h2]
    exact_mod_cast h3
  have hinvL := Matrix.nonsing_inv_mul M₂ (isUnit_iff_ne_zero.2 hM₂)
  have h := congrArg (M₂⁻¹ *ᵥ ·) hMv
  simpa [Matrix.mulVec_mulVec, hinvL] using h.symm

/-- Rational coordinate extraction for a vector `x ∈ C₁.carrier^⊥` of a one-mode GKP code. -/
private theorem exists_rat_coords_symplecticDual (C₁ : Code Unit)
    {x : Symp Unit ℝ} (hx : x ∈ symplecticDual C₁.carrier) :
    ∃ u : Unit ⊕ Unit → ℚ, x = ∑ a, (u a : ℝ) • C₁.gen a := by
  have hdetA : C₁.gramInt.det ≠ 0 := by
    intro h0
    have h := C₁.natAbs_det_gramInt
    rw [h0, Int.natAbs_zero, Nat.cast_zero] at h
    exact C₁.det_ne_zero (sq_eq_zero_iff.1 h.symm)
  have hK : ∀ a, ∃ K : ℤ, Symp.form (C₁.gen a) x = K :=
    C₁.toLattice.mem_symplecticDual_carrier.1 hx
  choose K hK using hK
  let Aq : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℚ := C₁.gramInt.map (Int.cast : ℤ → ℚ)
  have hAq_det : Aq.det ≠ 0 := by
    have h : Aq.det = (C₁.gramInt.det : ℚ) := by
      simpa [Aq] using ((Int.castRingHom ℚ).map_det C₁.gramInt).symm
    rw [h]; exact_mod_cast hdetA
  let u : Unit ⊕ Unit → ℚ := Aq⁻¹ *ᵥ fun a => (K a : ℚ)
  refine ⟨u, ?_⟩
  have hAu : Aq *ᵥ u = fun a => (K a : ℚ) := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aq (isUnit_iff_ne_zero.2 hAq_det),
      Matrix.one_mulVec]
  have hform : ∀ b, Symp.form (C₁.gen b) (∑ a, (u a : ℝ) • C₁.gen a) = Symp.form (C₁.gen b) x := by
    intro b
    rw [map_sum, hK b]
    have hsum : ∑ a, Symp.form (C₁.gen b) ((u a : ℝ) • C₁.gen a) =
        ∑ a, (C₁.gramInt b a : ℝ) * (u a : ℝ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, C₁.form_gen, mul_comm]
    have hq : ∑ a, (C₁.gramInt b a : ℚ) * u a = (K b : ℚ) := by
      simpa [Matrix.mulVec, dotProduct, Aq] using congrFun hAu b
    rw [hsum]
    exact_mod_cast hq
  conv_lhs => rw [C₁.toLattice.eq_sum_form_smul_dualGen x]
  conv_rhs => rw [C₁.toLattice.eq_sum_form_smul_dualGen (∑ a, (u a : ℝ) • C₁.gen a)]
  exact Finset.sum_congr rfl fun b _ => by rw [hform b]

omit [DecidableEq κ] in
/-- If `w = ∑ j, (v j) • M₂ j ∈ L₂*` and a prime `p` divides every numerator `(v j).num`
(hence divides no denominator `(v j).den`), then `(p : ℝ)⁻¹ • w ∈ L₂*`. -/
private theorem inv_prime_smul_mem_euclideanDual (M₂ : Matrix κ κ ℝ) (G₂ : Matrix κ κ ℤ)
    (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) {w : κ → ℝ}
    (hw : w ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)))
    {v : κ → ℚ} (hwv : w = ∑ j, (v j : ℝ) • M₂ j)
    {p : ℕ} (hp : p.Prime) (hp_num : ∀ j, (p : ℤ) ∣ (v j).num) :
    (p : ℝ)⁻¹ • w ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp_not_den : ∀ j, ¬ p ∣ (v j).den := by
    intro j hdiv
    have hnat : p ∣ (v j).num.natAbs := Int.natCast_dvd.1 (hp_num j)
    have := Nat.dvd_gcd hnat hdiv
    rw [(v j).reduced] at this
    exact hp.not_dvd_one this
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨K, hK⟩ := hw (M₂ i) (Submodule.subset_span ⟨i, rfl⟩)
    have hK_eq : (K : ℚ) = ∑ j, (G₂ i j : ℚ) * v j := by
      have hdot : M₂ i ⬝ᵥ w = ∑ j, (G₂ i j : ℝ) * (v j : ℝ) := by
        rw [hwv, dotProduct_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dotProduct_smul, smul_eq_mul, mul_comm]
        have hij := congrFun (congrFun hG₂ i) j
        simpa [Matrix.mul_apply, dotProduct] using congrArg (· * (v j : ℝ)) hij
      exact_mod_cast hK.symm.trans hdot
    let D : ℕ := ∏ j : κ, (v j).den
    have hD_not : ¬ p ∣ D := by
      have aux : ∀ s : Finset κ, (∀ j ∈ s, ¬ p ∣ (v j).den) → ¬ p ∣ ∏ j ∈ s, (v j).den := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _ h1; exact hp.not_dvd_one (by simpa using h1)
        | cons a s ha ih =>
          intro hall hdiv
          rw [Finset.prod_cons] at hdiv
          rcases hp.dvd_mul.1 hdiv with h1 | h2
          · exact hall a (Finset.mem_cons_self a s) h1
          · exact ih (fun j hj => hall j (Finset.mem_cons_of_mem hj)) h2
      exact aux Finset.univ (fun j _ => hp_not_den j)
    have hDK : (p : ℤ) ∣ (D : ℤ) * K := by
      have hsum_eq : (D : ℤ) * K =
          ∑ j : κ, G₂ i j * (v j).num * ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℤ) := by
        have hq : (D : ℚ) * (K : ℚ) =
            ∑ j : κ, (G₂ i j : ℚ) * ((v j).num : ℚ) *
              ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℚ) := by
          rw [hK_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hDsplit : (D : ℚ) = ((v j).den : ℚ) *
              ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℚ) := by
            have hprod := Finset.mul_prod_erase Finset.univ (fun k => (v k).den) (Finset.mem_univ j)
            exact_mod_cast hprod.symm
          have hdnz : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).den_nz
          calc (D : ℚ) * ((G₂ i j : ℚ) * v j)
              = ((v j).den : ℚ) * ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℚ) *
                  ((G₂ i j : ℚ) * (((v j).num : ℚ) / ((v j).den : ℚ))) := by
                rw [hDsplit, Rat.num_div_den]
            _ = (G₂ i j : ℚ) * ((v j).num : ℚ) *
                  ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℚ) := by
                field_simp [hdnz]
        exact_mod_cast hq
      rw [hsum_eq]
      refine Finset.dvd_sum fun j _ => ?_
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_num j) _) _
    have hpK : (p : ℤ) ∣ K :=
      (hpZ.dvd_or_dvd hDK).resolve_left fun h => hD_not (Int.natCast_dvd_natCast.1 h)
    obtain ⟨K', hK'⟩ := hpK
    refine ⟨K', ?_⟩
    simp only [dotProduct_smul, smul_eq_mul, hK, hK', Int.cast_mul, Int.cast_natCast]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hp0]
  | zero => exact ⟨0, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
    exact ⟨a + b, by rw [add_dotProduct, ha, hb, Int.cast_add]⟩
  | smul c y _ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨c * a, by rw [smul_dotProduct, ha, zsmul_eq_mul, Int.cast_mul]⟩

/-- If `x ∈ L₁^⊥ \ L₁` and `w ∈ L₂* \ L₂` is a shortest vector of `L₂* \ L₂`, then
`tensor x w ∉ L₁ ⊗ L₂` unconditionally (prime-denominator divisibility gives `w / p ∈ L₂* \ L₂`). -/
theorem tensor_not_mem_tensorCode (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ))
    {x : Symp Unit ℝ} (hx : x ∈ symplecticDual C₁.carrier) (hxL : x ∉ C₁.carrier)
    {w : κ → ℝ} (hw : w ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)))
    (hwL : w ∉ Submodule.span ℤ (Set.range M₂))
    (hwmin : ∀ w' ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)),
      w' ∉ Submodule.span ℤ (Set.range M₂) → w ⬝ᵥ w ≤ w' ⬝ᵥ w') :
    tensor x w ∉ (tensorCode C₁ M₂ hM₂ G₂ hG₂).carrier := by
  intro hmem
  obtain ⟨u, hxu⟩ := exists_rat_coords_symplecticDual C₁ hx
  obtain ⟨v, hwv⟩ := exists_rat_coords_euclideanDual M₂ hM₂ G₂ hG₂ hw
  -- Expand `tensor x w` in the basis `tensorGen C₁.gen M₂`.
  have htexp : tensor x w =
      ∑ i, ((u (Sum.inl ()) * v i : ℚ) : ℝ) • tensorGen C₁.gen M₂ (Sum.inl i) +
      ∑ i, ((u (Sum.inr ()) * v i : ℚ) : ℝ) • tensorGen C₁.gen M₂ (Sum.inr i) := by
    have haddL : ∀ (x₁ x₂ : Symp Unit ℝ) (w : κ → ℝ),
        tensor (x₁ + x₂) w = tensor x₁ w + tensor x₂ w := fun x₁ x₂ w => by
      funext j; rcases j with j | j <;> simp [tensor, add_mul]
    have hsmulL : ∀ (c : ℝ) (x : Symp Unit ℝ) (w : κ → ℝ),
        tensor (c • x) w = c • tensor x w := fun c x w => by
      funext j; rcases j with j | j <;> simp [tensor, mul_assoc]
    have hsumR : ∀ (x : Symp Unit ℝ) (f : κ → κ → ℝ),
        tensor x (∑ i, f i) = ∑ i, tensor x (f i) := by
      intro x f; funext j; rcases j with j | j <;> simp [tensor, Finset.sum_apply, Finset.mul_sum]
    have hsmulR : ∀ (c : ℝ) (x : Symp Unit ℝ) (w : κ → ℝ),
        tensor x (c • w) = c • tensor x w := fun c x w => by
      funext j; rcases j with j | j <;> simp [tensor, mul_left_comm]
    rw [hxu, hwv, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Finset.sum_singleton, haddL, hsmulL, hsmulL, hsumR, hsumR, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [hsmulR, smul_smul, tensorGen_row_inl, Rat.cast_mul]
    · rw [hsmulR, smul_smul, tensorGen_row_inr, Rat.cast_mul]
  -- Integer coordinates of `tensor x w` in the basis `(tensorCode ...).toLattice.gen`.
  obtain ⟨m, hm⟩ : ∃ m : κ ⊕ κ → ℤ, tensor x w = ∑ idx, (m idx : ℝ) • tensorGen C₁.gen M₂ idx := by
    let c := (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.basis.repr ⟨tensor x w, hmem⟩
    refine ⟨c, ?_⟩
    have hs := (tensorCode C₁ M₂ hM₂ G₂ hG₂).toLattice.basis.sum_repr ⟨tensor x w, hmem⟩
    have hcoe := congrArg Subtype.val hs
    rw [Submodule.coe_sum] at hcoe
    refine hcoe.symm.trans (Finset.sum_congr rfl fun idx _ => ?_)
    simp only [c, Submodule.coe_smul, Lattice.basis_apply, Int.cast_smul_eq_zsmul]
    rfl
  -- Comparing coordinates via linear independence of `tensorGen C₁.gen M₂`.
  have hli : LinearIndependent ℝ (tensorGen C₁.gen M₂) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := tensorGen C₁.gen M₂)).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
        (tensorCode C₁ M₂ hM₂ G₂ hG₂).det_ne_zero))
  have hcoord : ∀ (a : Unit ⊕ Unit) (i : κ), ∃ k : ℤ, u a * v i = k := by
    have h1 : ∑ idx, (Sum.elim (fun i => ((u (Sum.inl ()) * v i : ℚ) : ℝ))
        (fun i => ((u (Sum.inr ()) * v i : ℚ) : ℝ)) idx) • tensorGen C₁.gen M₂ idx =
        ∑ idx, (m idx : ℝ) • tensorGen C₁.gen M₂ idx := by
      rw [Fintype.sum_sum_type]
      simpa using htexp.symm.trans hm
    have heq := Fintype.linearIndependent_iff.1 hli
      (fun idx => Sum.elim (fun i => ((u (Sum.inl ()) * v i : ℚ) : ℝ))
        (fun i => ((u (Sum.inr ()) * v i : ℚ) : ℝ)) idx - (m idx : ℝ))
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
    intro a i
    rcases a with ⟨⟩ | ⟨⟩
    · refine ⟨m (Sum.inl i), ?_⟩
      have h := sub_eq_zero.1 (heq (Sum.inl i))
      simp only [Sum.elim_inl] at h
      exact_mod_cast h
    · refine ⟨m (Sum.inr i), ?_⟩
      have h := sub_eq_zero.1 (heq (Sum.inr i))
      simp only [Sum.elim_inr] at h
      exact_mod_cast h
  -- Since `x ∉ C₁.carrier`, some `u a` is non-integral, so `(u a).den` has a prime factor `p`.
  have hex_den : ∃ a, (u a).den ≠ 1 := by
    by_contra! hall
    apply hxL
    rw [hxu]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hnum : (u a : ℝ) = ((u a).num : ℝ) := by
      have hq : u a = ((u a).num : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den (u a)]
        rw [hall a, Nat.cast_one, div_one]
      exact_mod_cast hq
    rw [hnum, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨a₀, ha₀⟩ := hex_den
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd ha₀
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  -- `p` divides every numerator `(v j).num` and does not divide any denominator `(v j).den`.
  have hp_num : ∀ j, (p : ℤ) ∣ (v j).num := by
    intro j
    obtain ⟨k, hk⟩ := hcoord a₀ j
    have hmul : (u a₀).num * (v j).num = k * ((u a₀).den : ℤ) * ((v j).den : ℤ) := by
      have hq : ((u a₀).num : ℚ) * ((v j).num : ℚ) =
          (k : ℚ) * ((u a₀).den : ℚ) * ((v j).den : ℚ) := by
        have h1 : u a₀ = (u a₀).num / (u a₀).den := (Rat.num_div_den _).symm
        have h2 : v j = (v j).num / (v j).den := (Rat.num_div_den _).symm
        rw [h1, h2] at hk
        have hd1 : ((u a₀).den : ℚ) ≠ 0 := by exact_mod_cast (u a₀).den_nz
        have hd2 : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).den_nz
        field_simp [hd1, hd2] at hk
        linarith
      exact_mod_cast hq
    have hdvd_prod : (p : ℤ) ∣ (u a₀).num * (v j).num := by
      rw [hmul]
      obtain ⟨t, ht⟩ := hpdvd
      exact ⟨k * (t : ℤ) * ((v j).den : ℤ), by rw [ht]; push_cast; ring⟩
    have hnot_u : ¬ (p : ℤ) ∣ (u a₀).num := by
      intro hdiv
      have hnat : p ∣ (u a₀).num.natAbs := Int.natCast_dvd.1 hdiv
      have hcop := (u a₀).reduced
      have := Nat.dvd_gcd hnat hpdvd
      rw [hcop] at this
      exact hp.not_dvd_one this
    exact (hpZ.dvd_or_dvd hdvd_prod).resolve_left hnot_u
  -- Therefore `w' = (p : ℝ)⁻¹ • w` lies in `L₂* \ L₂` and is strictly shorter than `w`.
  let w' : κ → ℝ := (p : ℝ)⁻¹ • w
  have hw'_dual : w' ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)) :=
    inv_prime_smul_mem_euclideanDual M₂ G₂ hG₂ hw hwv hp hp_num
  have hw'_not : w' ∉ Submodule.span ℤ (Set.range M₂) := by
    intro h
    apply hwL
    have heq : w = (p : ℤ) • w' := by
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      change w = (p : ℤ) • ((p : ℝ)⁻¹ • w)
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ h
  have hw_ne : w ≠ 0 := fun h0 => hwL (h0 ▸ zero_mem _)
  have hw_pos : 0 < w ⬝ᵥ w := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    exact lt_of_lt_of_le (mul_self_pos.2 hj)
      (Finset.single_le_sum (f := fun i => w i * w i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ j))
  have hle := hwmin w' hw'_dual hw'_not
  have hdot' : w' ⬝ᵥ w' = ((p : ℝ) ^ 2)⁻¹ * (w ⬝ᵥ w) := by
    simp only [w', smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [sq, mul_inv]; ring
  rw [hdot'] at hle
  have hp2 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith
  have hinv_lt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith
  nlinarith

/-- **Unconditional upper bound of Theorem 6** (arXiv:2109.14645v3, Theorem 6):
for any one-mode GKP code `C₁` and any integral Euclidean lattice `L₂` (generator matrix `M₂`,
Gram matrix `G₂`), if `x ∈ L₁^⊥ \ L₁` and `w` is a shortest vector of `L₂* \ L₂`, then
`Δ_⊗ ≤ |x| · |w|`, with no extra pairing hypothesis. -/
theorem le_mul_of_distGE_tensorCode (C₁ : Code Unit) (M₂ : Matrix κ κ ℝ) (hM₂ : M₂.det ≠ 0)
    (G₂ : Matrix κ κ ℤ) (hG₂ : M₂ * M₂ᵀ = G₂.map (Int.cast : ℤ → ℝ)) {δ : ℝ}
    (hdist : (tensorCode C₁ M₂ hM₂ G₂ hG₂).DistGE δ)
    {x : Symp Unit ℝ} (hx : x ∈ symplecticDual C₁.carrier) (hxL : x ∉ C₁.carrier)
    {w : κ → ℝ} (hw : w ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)))
    (hwL : w ∉ Submodule.span ℤ (Set.range M₂))
    (hwmin : ∀ w' ∈ euclideanDual (Submodule.span ℤ (Set.range M₂)),
      w' ∉ Submodule.span ℤ (Set.range M₂) → w ⬝ᵥ w ≤ w' ⬝ᵥ w') :
    δ ≤ pnorm x * Real.sqrt (w ⬝ᵥ w) := by
  have hmem : tensor x w ∈ symplecticDual (tensorCode C₁ M₂ hM₂ G₂ hG₂).carrier := by
    rw [tensorCode_carrier]
    exact tensor_mem_symplecticDual hx hw
  have hnot := tensor_not_mem_tensorCode C₁ M₂ hM₂ G₂ hG₂ hx hxL hw hwL hwmin
  simpa [pnorm_tensor] using hdist (tensor x w) hmem hnot

end GKP
