/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPOptimal

/-!
# Logical operators of single-mode GKP codes

On one mode the symplectic dual of a GKP stabilizer lattice `L = ℤ g₁ + ℤ g₂` is the lattice
itself scaled by `1/Δ`, where `Δ = ω(g₁, g₂)` and `|Δ| = d` is the number of levels:
`L^⊥ = Δ⁻¹ L`. This is Cramer's rule on the plane, `Δ y = ω(g₁, y) g₂ - ω(g₂, y) g₁`. The logical
group `L^⊥ / L` is `ℤ_d × ℤ_d`, the Pauli group of a `d`-level qudit modulo phases: the class of a
logical vector `y` is read off from the syndromes `ω(g₁, y), ω(g₂, y) mod d`
(arXiv:quant-ph/0008040v3, §III, where the code with `d` levels has logical operators `X̄, Z̄` of
order `d`).

## Main statements

* `GKP.Code.delta_smul_eq`: Cramer's rule `Δ y = ω(g₁, y) g₂ - ω(g₂, y) g₁`.
* `GKP.Code.mem_symplecticDual_iff`: `y ∈ L^⊥ ↔ Δ y ∈ L`.
* `GKP.Code.form_mul_delta`: the form of two dual vectors from their syndromes,
  `ω(z, z') Δ = s₁(z) s₂(z') - s₂(z) s₁(z')`.
* `GKP.Code.logicalEquiv`: `L^⊥ / L ≃ ℤ_d × ℤ_d`.
-/

open Matrix

namespace GKP

namespace Code

variable (C : Code Unit)

/-- **Cramer's rule on the plane**: `Δ y = ω(g₁, y) g₂ - ω(g₂, y) g₁`. -/
theorem delta_smul_eq (y : Symp Unit ℝ) :
    C.delta • y = Symp.form (C.gen (Sum.inl ())) y • C.gen (Sum.inr ()) -
      Symp.form (C.gen (Sum.inr ())) y • C.gen (Sum.inl ()) := by
  funext k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, delta, form_eq_coord]
  rcases k with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> ring

/-- The entry `A₁₂ = Δ` divides every entry of the integer Gram matrix. -/
theorem gramInt_dvd (i j : Unit ⊕ Unit) :
    C.gramInt (Sum.inl ()) (Sum.inr ()) ∣ C.gramInt i j := by
  rw [gramInt_eq_smul_J]
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [J, Matrix.smul_apply]

/-- On the lattice, the symplectic form takes values in `Δ ℤ`. -/
theorem exists_form_eq_delta_mul {x y : Symp Unit ℝ} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    ∃ k : ℤ, Symp.form x y = C.delta * k := by
  obtain ⟨k, hk⟩ := C.exists_form_eq_mul_of_dvd _ C.gramInt_dvd hx hy
  exact ⟨k, by rw [hk, delta_eq]⟩

/-- The combination `a g₁ + b g₂` as an explicit vector. -/
theorem comb_eq (a b : ℤ) :
    C.comb a b = (a : ℝ) • C.gen (Sum.inl ()) + (b : ℝ) • C.gen (Sum.inr ()) := rfl

/-- **The dual of a single-mode lattice is the lattice scaled by `1/Δ`**: `y ∈ L^⊥ ↔ Δ y ∈ L`. -/
theorem mem_symplecticDual_iff {y : Symp Unit ℝ} :
    y ∈ symplecticDual C.carrier ↔ C.delta • y ∈ C.carrier := by
  have hΔ := C.delta_ne_zero
  constructor
  · intro hy
    rw [Code.carrier, Lattice.mem_symplecticDual_carrier] at hy
    obtain ⟨k₁, hk₁⟩ := hy (Sum.inl ())
    obtain ⟨k₂, hk₂⟩ := hy (Sum.inr ())
    change Symp.form (C.gen (Sum.inl ())) y = k₁ at hk₁
    change Symp.form (C.gen (Sum.inr ())) y = k₂ at hk₂
    rw [delta_smul_eq, hk₁, hk₂]
    convert C.comb_mem (-k₂) k₁ using 1
    rw [comb_eq]
    push_cast
    rw [neg_smul]
    abel
  · intro hy
    rw [Code.carrier, Lattice.mem_symplecticDual_carrier]
    intro i
    have hgi : C.gen i ∈ C.carrier := Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := C.exists_form_eq_delta_mul hgi hy
    refine ⟨k, ?_⟩
    rw [map_smul, smul_eq_mul] at hk
    exact mul_left_cancel₀ hΔ hk

/-! ### The logical group `ℤ_d × ℤ_d` -/

/-- The integer syndrome `ω(gᵢ, y)` of a vector of the dual lattice. -/
noncomputable def syn (i : Unit ⊕ Unit) (y : Symp Unit ℝ) : ℤ := ⌊Symp.form (C.gen i) y⌋

theorem syn_spec {y : Symp Unit ℝ} (hy : y ∈ symplecticDual C.carrier) (i : Unit ⊕ Unit) :
    (C.syn i y : ℝ) = Symp.form (C.gen i) y := by
  rw [Code.carrier, Lattice.mem_symplecticDual_carrier] at hy
  obtain ⟨k, hk⟩ := hy i
  rw [syn, hk, Int.floor_intCast]

theorem syn_add {x y : Symp Unit ℝ} (hx : x ∈ symplecticDual C.carrier)
    (hy : y ∈ symplecticDual C.carrier) (i : Unit ⊕ Unit) :
    C.syn i (x + y) = C.syn i x + C.syn i y := by
  have h := C.syn_spec ((symplecticDual C.carrier).add_mem hx hy) i
  rw [map_add, ← C.syn_spec hx, ← C.syn_spec hy] at h
  exact_mod_cast h

/-- The syndromes mod `d`, as a homomorphism from the dual lattice to `ℤ_d × ℤ_d`. -/
noncomputable def synMod :
    (symplecticDual C.carrier).toAddSubgroup →+ ZMod C.numLevels × ZMod C.numLevels where
  toFun y := ((C.syn (Sum.inl ()) y : ZMod C.numLevels), (C.syn (Sum.inr ()) y : ZMod C.numLevels))
  map_zero' := by
    simp [syn]
  map_add' x y := by
    simp only [AddSubgroup.coe_add, C.syn_add x.property y.property, Int.cast_add, Prod.mk_add_mk]

/-- `d` divides an integer exactly when `Δ = ±d` does. -/
theorem numLevels_dvd_iff (k : ℤ) :
    (C.numLevels : ℤ) ∣ k ↔ C.gramInt (Sum.inl ()) (Sum.inr ()) ∣ k := by
  have hanti := congrFun (congrFun C.gramInt_transpose (Sum.inl ())) (Sum.inr ())
  simp only [transpose_apply, Matrix.neg_apply] at hanti
  rw [numLevels_eq_natAbs, hanti, Int.natAbs_neg, Int.natCast_natAbs, abs_dvd]

/-- A dual vector is in the lattice exactly when its syndromes vanish mod `d`. -/
theorem mem_carrier_iff_dvd {y : Symp Unit ℝ} (hy : y ∈ symplecticDual C.carrier) :
    y ∈ C.carrier ↔ (C.numLevels : ℤ) ∣ C.syn (Sum.inl ()) y ∧
      (C.numLevels : ℤ) ∣ C.syn (Sum.inr ()) y := by
  have hΔ := C.delta_ne_zero
  rw [numLevels_dvd_iff, numLevels_dvd_iff]
  constructor
  · intro hL
    have hgi : ∀ i, C.gen i ∈ C.carrier := fun i => Submodule.subset_span ⟨i, rfl⟩
    have h := fun i => C.exists_form_eq_delta_mul (hgi i) hL
    obtain ⟨k₁, hk₁⟩ := h (Sum.inl ())
    obtain ⟨k₂, hk₂⟩ := h (Sum.inr ())
    rw [← C.syn_spec hy, delta_eq] at hk₁ hk₂
    exact ⟨⟨k₁, by exact_mod_cast hk₁⟩, ⟨k₂, by exact_mod_cast hk₂⟩⟩
  · rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    -- `Δ y = Δ (m₁ g₂ - m₂ g₁)`
    have hcr := C.delta_smul_eq y
    rw [← C.syn_spec hy, ← C.syn_spec hy, hm₁, hm₂] at hcr
    push_cast at hcr
    rw [← delta_eq] at hcr
    have : y = C.comb (-m₂) m₁ := by
      funext k
      have hk := congrFun hcr k
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hk
      rw [comb_apply]
      push_cast at hk ⊢
      apply mul_left_cancel₀ hΔ
      linarith
    rw [this]
    exact C.comb_mem _ _

theorem ker_synMod : C.synMod.ker =
    C.carrier.toAddSubgroup.addSubgroupOf (symplecticDual C.carrier).toAddSubgroup := by
  ext ⟨y, hy⟩
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
    C.mem_carrier_iff_dvd hy]
  simp only [synMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem comb_one_zero : C.comb 1 0 = C.gen (Sum.inl ()) := by simp [comb]

theorem comb_zero_one : C.comb 0 1 = C.gen (Sum.inr ()) := by simp [comb]

theorem syn_zero (i : Unit ⊕ Unit) : C.syn i 0 = 0 := by simp [syn]

theorem syn_zsmul {y : Symp Unit ℝ} (hy : y ∈ symplecticDual C.carrier) (c : ℤ)
    (i : Unit ⊕ Unit) : C.syn i (c • y) = c * C.syn i y := by
  have h := C.syn_spec ((symplecticDual C.carrier).smul_mem c hy) i
  rw [map_zsmul, ← C.syn_spec hy] at h
  exact_mod_cast h.trans (zsmul_eq_mul _ _)

/-- **The form from the syndromes** (a Plücker relation on the plane): for dual vectors,
`ω(z, z') Δ = s₁(z) s₂(z') - s₂(z) s₁(z')`. -/
theorem form_mul_delta {z z' : Symp Unit ℝ} (hz : z ∈ symplecticDual C.carrier)
    (hz' : z' ∈ symplecticDual C.carrier) :
    Symp.form z z' * C.delta = ((C.syn (Sum.inl ()) z * C.syn (Sum.inr ()) z' -
      C.syn (Sum.inr ()) z * C.syn (Sum.inl ()) z' : ℤ) : ℝ) := by
  push_cast
  rw [C.syn_spec hz, C.syn_spec hz, C.syn_spec hz', C.syn_spec hz', delta]
  simp only [form_eq_coord]
  ring

/-- Every pair of syndromes is attained by a dual vector. -/
theorem exists_syn_eq (A B : ℤ) : ∃ z ∈ symplecticDual C.carrier,
    C.syn (Sum.inl ()) z = A ∧ C.syn (Sum.inr ()) z = B := by
  have hΔ := C.delta_ne_zero
  set z : Symp Unit ℝ := C.delta⁻¹ • C.comb (-B) A
  have h1 : Symp.form (C.gen (Sum.inl ())) z = A := by
    rw [← comb_one_zero, map_smul, form_comb, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h2 : Symp.form (C.gen (Sum.inr ())) z = B := by
    rw [← comb_zero_one, map_smul, form_comb, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hz : z ∈ symplecticDual C.carrier := by
    rw [mem_symplecticDual_iff, smul_smul, mul_inv_cancel₀ hΔ, one_smul]
    exact C.comb_mem _ _
  refine ⟨z, hz, ?_, ?_⟩
  · have := C.syn_spec hz (Sum.inl ())
    rw [h1] at this
    exact_mod_cast this
  · have := C.syn_spec hz (Sum.inr ())
    rw [h2] at this
    exact_mod_cast this

theorem synMod_surjective : Function.Surjective C.synMod := by
  rintro ⟨a, b⟩
  have : NeZero C.numLevels := ⟨by have := C.one_le_numLevels; omega⟩
  obtain ⟨z, hz, e1, e2⟩ := C.exists_syn_eq (a.val : ℤ) (b.val : ℤ)
  refine ⟨⟨z, hz⟩, ?_⟩
  simp only [synMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e1, e2, Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- **The logical group of a single-mode GKP code with `d` levels is `ℤ_d × ℤ_d`**, the Pauli
group of a `d`-level qudit modulo phases. -/
noncomputable def logicalEquiv :
    (symplecticDual C.carrier).toAddSubgroup ⧸
        C.carrier.toAddSubgroup.addSubgroupOf (symplecticDual C.carrier).toAddSubgroup ≃+
      ZMod C.numLevels × ZMod C.numLevels :=
  (QuotientAddGroup.quotientAddEquivOfEq C.ker_synMod.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective C.synMod C.synMod_surjective)

end Code

end GKP
