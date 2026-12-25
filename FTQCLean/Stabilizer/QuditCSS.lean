/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSSSubspace
import FTQCLean.Stabilizer.PrimePowerCodes

/-!
# Which qudit codes of Section 8.2.2 are CSS codes

Gottesman, Section 8.3, p. 135: "the example distance 2 codes in the last section had some
generators that were all `Z`'s and some generators that were all `X`'s, whereas the 5-qudit code
had a mix of `X` and `Z` in each generator. This is because those distance 2 codes are qudit CSS
codes, whereas the 5-qudit code is not."

A qudit stabilizer code is a CSS code when its stabilizer subspace is CSS (`Symp.IsCSS`, in
`FTQCLean.Stabilizer.CSSSubspace`): it is spanned by vectors that are all `X` or all `Z`.
Equivalently (`Symp.isCSS_iff_exists_cssSubspace`), it is the subspace
`{(η | γ) : η ∈ C₂^⊥, γ ∈ C₁^⊥}` of the CSS construction (Section 8.3.1, `Symp.cssSubspace`) for
some linear codes `C₁, C₂`.

* **Codes of the CSS construction are CSS**: `QuditStabCode.isCSS_hat_ofCSS` (prime dimension)
  and `FieldStabCode.isCSS_hatF_ofCSS` (Theorem 8.7).
* **The distance-two codes are CSS.** The stabilizer subspace of the `[[n, n - 2, 2]]_p` code is
  spanned by `M₁ = ⊗ X^(a_i)` and `M₂ = ⊗ Z^(b_i)` (`QuditDistTwo.hat_code`) and is CSS
  (`QuditDistTwo.isCSS_hat_code`); likewise the true `[[n, n - 2, 2]]_q` code, spanned over
  `GF(q)` by `M₁(1)` and `M₂(1)` (`FieldDistTwo.hatF_code`, `FieldDistTwo.isCSS_hatF_code`), and
  the `[[3, 1, 2]]_3` code with generators `X ⊗ X ⊗ X` and `Z ⊗ Z ⊗ Z`
  (`Qutrit312.isCSS_hat_code`).
* **The five-qudit code is not CSS.** Over every field, no nonzero element of the stabilizer of
  Table 8.1 is all `X` or all `Z` (`FiveRegister.eq_zero_of_mem_subspace_of_z_eq_zero`,
  `FiveRegister.eq_zero_of_mem_subspace_of_x_eq_zero`), so every generator of every generating
  set mixes `X` and `Z`, and the subspace is not CSS (`FiveRegister.not_isCSS_subspace`). Hence
  neither the `[[5, 1, 3]]_p` code (`FiveQudit513.not_isCSS_hat_code`) nor the true
  `[[5, 1, 3]]_q` codes for odd and even `q` (`FieldStabCode.not_isCSS_hatF_fiveRegister`,
  `EvenFieldStabCode.not_isCSS_hatF_fiveRegister`) is a CSS code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2.2 (eqs. (8.55), (8.56), (8.60), (8.61) and Table 8.1, pp. 133-135) and
Section 8.3 (p. 135).
-/

namespace Symp

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- **A subspace is CSS exactly when it is the subspace `{(η | γ) : η ∈ C₂^⊥, γ ∈ C₁^⊥}` of the
CSS construction** for some linear codes `C₁, C₂` (Gottesman, Section 8.3.1, p. 135). -/
theorem isCSS_iff_exists_cssSubspace {V : Submodule F (Symp ι F)} :
    IsCSS V ↔ ∃ C₁ C₂ : LinearCode F ι, V = cssSubspace C₁ C₂ := by
  constructor
  · intro h
    refine ⟨LinearCode.dual (V.map z), LinearCode.dual (V.map x),
      le_antisymm (fun v hv => ?_) (fun v hv => ?_)⟩
    · rw [mem_cssSubspace, LinearCode.dual_dual, LinearCode.dual_dual]
      exact ⟨Submodule.mem_map_of_mem hv, Submodule.mem_map_of_mem hv⟩
    · rw [mem_cssSubspace, LinearCode.dual_dual, LinearCode.dual_dual] at hv
      obtain ⟨⟨u, hu, hux⟩, ⟨w, hw, hwz⟩⟩ := hv
      have e : v = mk (x u) 0 + mk 0 (z w) := by
        rw [mk_add, add_zero, zero_add, hux, hwz, mk_x_z]
      rw [e]
      exact V.add_mem (isCSS_iff.1 h u hu) ((h.mem_iff w).1 hw).2
  · rintro ⟨C₁, C₂, rfl⟩
    refine isCSS_iff.2 fun v hv => ?_
    rw [mem_cssSubspace] at hv ⊢
    rw [x_mk, z_mk]
    exact ⟨hv.1, Submodule.zero_mem _⟩

end Symp

/-! ### Codes of the CSS construction -/

namespace QuditStabCode

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- A qudit CSS code of prime dimension (Gottesman, Section 8.3.1, eq. (8.63)) is CSS. -/
theorem isCSS_hat_ofCSS {C_X C_Z : LinearCode (ZMod p) ι} (h : C_X ≤ C_Z.dual) :
    Symp.IsCSS (ofCSS h).hat :=
  Symp.isCSS_iff.2 fun v hv => by
    rw [mem_hat_ofCSS] at hv ⊢
    rw [Symp.x_mk, Symp.z_mk]
    exact ⟨hv.1, Submodule.zero_mem _⟩

end QuditStabCode

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι]

/-- A `GF(q)` CSS code (Gottesman, Theorem 8.7) is CSS. -/
theorem isCSS_hatF_ofCSS {C₁ C₂ : LinearCode F ι} (h : C₁.dual ≤ C₂) :
    Symp.IsCSS ((ofCSS (p := p) h).hatF (isTrue_ofCSS h)) :=
  Symp.isCSS_iff_exists_cssSubspace.2 ⟨C₁, C₂, hatF_ofCSS h⟩

end FieldStabCode

/-! ### The distance-two codes are CSS -/

namespace QuditDistTwo

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {a b : ι → ZMod p} {hab : a ⬝ᵥ b = 0}

/-- The stabilizer subspace of the `[[n, n - 2, 2]]_p` code is spanned by the images of its
generators `M₁ = ⊗ X^(a_i)` and `M₂ = ⊗ Z^(b_i)` (Gottesman, eqs. (8.55), (8.56), p. 133). -/
theorem hat_code :
    (code a b hab).hat = Submodule.span (ZMod p) {Symp.mk a 0, Symp.mk 0 b} := by
  ext v
  rw [code, QuditStabCode.mem_hat_ofCSS, Submodule.mem_span_pair, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨c, d, ?_⟩
    rw [Symp.smul_mk, Symp.smul_mk, Symp.mk_add, smul_zero, smul_zero, add_zero, zero_add, hc, hd,
      Symp.mk_x_z]
  · rintro ⟨c, d, rfl⟩
    exact ⟨⟨c, by simp [Symp.smul_mk]⟩, ⟨d, by simp [Symp.smul_mk]⟩⟩

/-- **The `[[n, n - 2, 2]]_p` code is a qudit CSS code** (Gottesman, Section 8.3, p. 135: "those
distance 2 codes are qudit CSS codes"). -/
theorem isCSS_hat_code : Symp.IsCSS (code a b hab).hat :=
  QuditStabCode.isCSS_hat_ofCSS _

end QuditDistTwo

namespace Qutrit312

/-- **The `[[3, 1, 2]]_3` code with generators `X ⊗ X ⊗ X` and `Z ⊗ Z ⊗ Z` is a qudit CSS code**
(Gottesman, Section 8.2.2, p. 134, and Section 8.3, p. 135). -/
theorem isCSS_hat_code : Symp.IsCSS code.hat :=
  QuditStabCode.isCSS_hat_ofCSS _

end Qutrit312

namespace FieldDistTwo

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ι : Type*}
  [Fintype ι] {α β : ι → F} {hab : α ⬝ᵥ β = 0}

/-- The stabilizer subspace of the true `[[n, n - 2, 2]]_q` code is the `GF(q)`-span of the images
of `M₁(1) = ⊗ X^(α_i)` and `M₂(1) = ⊗ Z^(β_i)` (Gottesman, eqs. (8.60), (8.61), p. 134). -/
theorem hatF_code : (code (p := p) α β hab).hatF isTrue_code =
    Submodule.span F {Symp.mk α 0, Symp.mk 0 β} := by
  have e : (code (p := p) α β hab).hatF isTrue_code =
      Symp.cssSubspace (LinearCode.dual (Submodule.span F {β}))
        (LinearCode.dual (Submodule.span F {α})) :=
    FieldStabCode.hatF_ofCSS (dual_le hab)
  rw [e]
  ext v
  rw [Symp.mem_cssSubspace, LinearCode.dual_dual, LinearCode.dual_dual, Submodule.mem_span_pair,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨c, d, ?_⟩
    rw [Symp.smul_mk, Symp.smul_mk, Symp.mk_add, smul_zero, smul_zero, add_zero, zero_add, hc, hd,
      Symp.mk_x_z]
  · rintro ⟨c, d, rfl⟩
    exact ⟨⟨c, by simp [Symp.smul_mk]⟩, ⟨d, by simp [Symp.smul_mk]⟩⟩

/-- **The true `[[n, n - 2, 2]]_q` code is a qudit CSS code** (Gottesman, Section 8.3, p. 135:
"those distance 2 codes are qudit CSS codes"). -/
theorem isCSS_hatF_code : Symp.IsCSS ((code (p := p) α β hab).hatF isTrue_code) :=
  FieldStabCode.isCSS_hatF_ofCSS (dual_le hab)

end FieldDistTwo

/-! ### The five-qudit code is not CSS -/

namespace FiveRegister

variable {K : Type*} [Field K]

/-- **No nonzero element of the stabilizer of Table 8.1 is all `X`**, over every field. -/
theorem eq_zero_of_mem_subspace_of_z_eq_zero {v : Symp (Fin 5) K} (hv : v ∈ subspace K)
    (hz : Symp.z v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
  rw [z_sum_smul_gen4] at hz
  have h0 : -a 3 = 0 := by simpa using congrFun hz 0
  have h1 : a 0 = 0 := by simpa using congrFun hz 1
  have h2 : a 1 - a 0 = 0 := by simpa using congrFun hz 2
  have h3 : a 2 - a 1 = 0 := by simpa using congrFun hz 3
  have e1 : a 1 = 0 := by linear_combination h2 + h1
  have e2 : a 2 = 0 := by linear_combination h3 + h2 + h1
  have e3 : a 3 = 0 := by linear_combination -h0
  simp [Fin.sum_univ_four, h1, e1, e2, e3]

/-- **No nonzero element of the stabilizer of Table 8.1 is all `Z`**, over every field. -/
theorem eq_zero_of_mem_subspace_of_x_eq_zero {v : Symp (Fin 5) K} (hv : v ∈ subspace K)
    (hx : Symp.x v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
  rw [x_sum_smul_gen4] at hx
  have h0 : a 0 - a 2 = 0 := by simpa using congrFun hx 0
  have h1 : a 1 - a 3 = 0 := by simpa using congrFun hx 1
  have h2 : a 2 = 0 := by simpa using congrFun hx 2
  have h4 : -a 1 = 0 := by simpa using congrFun hx 4
  have e0 : a 0 = 0 := by linear_combination h0 + h2
  have e1 : a 1 = 0 := by linear_combination -h4
  have e3 : a 3 = 0 := by linear_combination -h1 - h4
  simp [Fin.sum_univ_four, e0, e1, h2, e3]

/-- **The stabilizer subspace of Table 8.1 is not CSS**, over every field (Gottesman, Section 8.3,
p. 135: "the 5-qudit code is not"). -/
theorem not_isCSS_subspace : ¬ Symp.IsCSS (subspace K) :=
  Symp.not_isCSS_of_forall_z_eq_zero (genSymp_mem_subspace K 0)
    (fun h => by simpa [genSymp] using congrFun h 0)
    fun _ hw hz => eq_zero_of_mem_subspace_of_z_eq_zero hw hz

end FiveRegister

namespace FiveQudit513

variable {p : ℕ} [Fact p.Prime]

/-- The stabilizer subspace of the `[[5, 1, 3]]_p` code is that of Table 8.1 over `GF(p)`. -/
theorem subspace_eq : subspace p = FiveRegister.subspace (ZMod p) :=
  rfl

/-- **The `[[5, 1, 3]]_p` code of Table 8.1 is not a qudit CSS code** (Gottesman, Section 8.3,
p. 135: "the 5-qudit code is not"). -/
theorem not_isCSS_hat_code (hp : Odd p) : ¬ Symp.IsCSS (code p hp).hat := by
  rw [hat_code, subspace_eq]
  exact FiveRegister.not_isCSS_subspace

end FiveQudit513

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] [Finite F]

/-- **The true `[[5, 1, 3]]_q` code for odd `q` is not a qudit CSS code** (Gottesman,
Section 8.3, p. 135: "the 5-qudit code is not"). -/
theorem not_isCSS_hatF_fiveRegister (hp : Odd p) :
    ¬ Symp.IsCSS ((fiveRegister (F := F) hp).hatF (isTrue_fiveRegister hp)) := by
  have e : (fiveRegister (F := F) hp).hatF (isTrue_fiveRegister hp) = FiveRegister.subspace F :=
    hatF_ofIsotropicF hp _ _
  rw [e]
  exact FiveRegister.not_isCSS_subspace

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

/-- **The true `[[5, 1, 3]]_q` code for even `q` is not a qudit CSS code** (Gottesman,
Section 8.3, p. 135: "the 5-qudit code is not"). -/
theorem not_isCSS_hatF_fiveRegister :
    ¬ Symp.IsCSS ((fiveRegister (F := F)).hatF isTrue_fiveRegister) := by
  have e : (fiveRegister (F := F)).hatF isTrue_fiveRegister = FiveRegister.subspace F :=
    hatF_ofIsotropicF _ _
  rw [e]
  exact FiveRegister.not_isCSS_subspace

end EvenFieldStabCode
