/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS

/-!
# CSS subspaces: one notion of a CSS code over every field

A subspace `V` of the symplectic space `GF(q)^(2n)` is **CSS** (`Symp.IsCSS`) when it has a
generating set whose members are all `X` or all `Z`, that is, generators of the form
`(0 | A; B | 0)` (Gottesman, Definition 5.1). A stabilizer code, of qubits or of qudits of any
prime or prime-power dimension, is a CSS code when its stabilizer subspace is. This is the one
notion of a CSS code used across the library; the subspaces of the qudit CSS construction are
treated in `FTQCLean.Stabilizer.Qudit.CSS`.

* Characterizations: `V` contains the `X` part `(x | 0)` of each of its vectors
  (`Symp.isCSS_iff`), `v ∈ V` exactly when its `X` and `Z` parts are (`Symp.IsCSS.mem_iff`), and
  `V` is spanned by its own vectors that are all `X` or all `Z` (`Symp.isCSS_iff_span`). The dual
  of a CSS subspace is CSS (`Symp.IsCSS.dual`).
* Qubits: the stabilizer subspace of a `CSSCode` is CSS (`CSSCode.isCSS_hat`), and every
  isotropic CSS subspace of `GF(2)^(2n)` is the stabilizer subspace of a `CSSCode`
  (`Symp.IsCSS.exists_cssCode`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 5.1.1 (Definition 5.1 and Theorem 5.1, pp. 77-78) and Section 8.3 (p. 135).
-/

namespace Symp

variable {F : Type*} [Field F] {ι : Type*}

/-- A subspace of the symplectic space is **CSS** when it has a generating set whose members are
all `X` (of the form `(b | 0)`) or all `Z` (of the form `(0 | a)`) (Gottesman, Definition 5.1,
p. 77: "a stabilizer code is a CSS code if there is a choice of generators" of the form
`(0 | A; B | 0)`; Section 8.3, p. 135, for qudits). -/
def IsCSS (V : Submodule F (Symp ι F)) : Prop :=
  ∃ s : Set (Symp ι F), (∀ v ∈ s, x v = 0 ∨ z v = 0) ∧ Submodule.span F s = V

/-- A vector is the sum of its `X` part `(x | 0)` and its `Z` part `(0 | z)`. -/
theorem mk_x_zero_add_mk_zero_z (v : Symp ι F) : mk (x v) 0 + mk 0 (z v) = v := by
  rw [mk_add, add_zero, zero_add, mk_x_z]

/-- The span of vectors each of which is all `X` or all `Z` is CSS. -/
theorem isCSS_span {s : Set (Symp ι F)} (hs : ∀ v ∈ s, x v = 0 ∨ z v = 0) :
    IsCSS (Submodule.span F s) :=
  ⟨s, hs, rfl⟩

/-- **A subspace is CSS exactly when it contains the `X` part `(x | 0)` of each of its
vectors.** -/
theorem isCSS_iff {V : Submodule F (Symp ι F)} : IsCSS V ↔ ∀ v ∈ V, mk (x v) 0 ∈ V := by
  constructor
  · rintro ⟨s, hs, rfl⟩ v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hs v hv with h | h
      · rw [h, mk_zero]
        exact Submodule.zero_mem _
      · have e : mk (x v) 0 = v := by rw [← h, mk_x_z]
        rw [e]
        exact Submodule.subset_span hv
    | zero => simp
    | add u w _ _ hu hw =>
      have e : mk (x (u + w)) 0 = mk (x u) 0 + mk (x w) 0 := by rw [map_add, mk_add, add_zero]
      rw [e]
      exact Submodule.add_mem _ hu hw
    | smul c u _ hu =>
      have e : mk (x (c • u)) 0 = c • mk (x u) 0 := by rw [map_smul, smul_mk, smul_zero]
      rw [e]
      exact Submodule.smul_mem _ c hu
  · intro h
    refine ⟨{v | v ∈ V ∧ (x v = 0 ∨ z v = 0)}, fun v hv => hv.2,
      le_antisymm (Submodule.span_le.2 fun v hv => hv.1) fun v hv => ?_⟩
    have hZ : mk 0 (z v) ∈ V := by
      have e : mk 0 (z v) = v - mk (x v) 0 := ext_xz (by simp) (by simp)
      rw [e]
      exact V.sub_mem hv (h v hv)
    rw [← mk_x_zero_add_mk_zero_z v]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨h v hv, Or.inr (z_mk _ _)⟩)
      (Submodule.subset_span ⟨hZ, Or.inl (x_mk _ _)⟩)

/-- A vector lies in a CSS subspace exactly when its `X` part and its `Z` part do. -/
theorem IsCSS.mem_iff {V : Submodule F (Symp ι F)} (h : IsCSS V) (v : Symp ι F) :
    v ∈ V ↔ mk (x v) 0 ∈ V ∧ mk 0 (z v) ∈ V := by
  refine ⟨fun hv => ⟨isCSS_iff.1 h v hv, ?_⟩, fun hv => ?_⟩
  · have e : mk 0 (z v) = v - mk (x v) 0 := ext_xz (by simp) (by simp)
    rw [e]
    exact V.sub_mem hv (isCSS_iff.1 h v hv)
  · rw [← mk_x_zero_add_mk_zero_z v]
    exact V.add_mem hv.1 hv.2

/-- **A subspace is CSS exactly when it is spanned by its own vectors that are all `X` or all
`Z`** (Gottesman, Section 8.3, p. 135: the CSS codes have "some generators that were all `Z`'s
and some generators that were all `X`'s"). -/
theorem isCSS_iff_span {V : Submodule F (Symp ι F)} :
    IsCSS V ↔ Submodule.span F {v | v ∈ V ∧ (x v = 0 ∨ z v = 0)} = V := by
  refine ⟨fun h => le_antisymm (Submodule.span_le.2 fun v hv => hv.1) fun v hv => ?_,
    fun h => ⟨{v | v ∈ V ∧ (x v = 0 ∨ z v = 0)}, fun v hv => hv.2, h⟩⟩
  obtain ⟨hX, hZ⟩ := (h.mem_iff v).1 hv
  rw [← mk_x_zero_add_mk_zero_z v]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨hX, Or.inr (z_mk _ _)⟩)
    (Submodule.subset_span ⟨hZ, Or.inl (x_mk _ _)⟩)

/-- The dual of a CSS subspace is CSS. -/
theorem IsCSS.dual [Fintype ι] {V : Submodule F (Symp ι F)} (h : IsCSS V) :
    IsCSS (Symp.dual V) := by
  refine isCSS_iff.2 fun w hw => Symp.mem_dual.2 fun v hv => ?_
  have h0 := Symp.mem_dual.1 hw _ ((h.mem_iff v).1 hv).2
  rw [form_apply, x_mk, z_mk, zero_dotProduct, sub_zero] at h0
  rw [form_apply, x_mk, z_mk, dotProduct_zero, sub_zero]
  exact h0

/-- A subspace with a vector that is not all `Z`, but with no nonzero vector that is all `X`, is
not CSS. -/
theorem not_isCSS_of_forall_z_eq_zero {V : Submodule F (Symp ι F)} {v : Symp ι F} (hv : v ∈ V)
    (hx : x v ≠ 0) (hV : ∀ w ∈ V, z w = 0 → w = 0) : ¬ IsCSS V := fun h =>
  hx (mk_eq_zero.1 (hV _ (isCSS_iff.1 h v hv) (z_mk _ _))).1

/-- **Every isotropic CSS subspace of `GF(2)^(2n)` is the stabilizer subspace of a qubit CSS
code** (Gottesman, Definition 5.1 and Theorem 5.1, pp. 77-78). -/
theorem IsCSS.exists_cssCode [Fintype ι] {V : Submodule F2 (Symp ι F2)} (h : IsCSS V)
    (hV : IsIsotropic V) : ∃ C : CSSCode ι, C.toStabCode.hat = V := by
  have hX : ∀ η ∈ V.map x, mk η 0 ∈ V := by
    rintro _ ⟨u, hu, rfl⟩
    exact isCSS_iff.1 h u hu
  have hZ : ∀ γ ∈ V.map z, mk 0 γ ∈ V := by
    rintro _ ⟨u, hu, rfl⟩
    exact ((h.mem_iff u).1 hu).2
  refine ⟨⟨V.map x, V.map z, fun η hη => LinearCode.mem_dual.2 fun γ hγ => ?_⟩, ?_⟩
  · have h0 := isIsotropic_iff.1 hV _ (hZ γ hγ) _ (hX η hη)
    rwa [form_mk, zero_dotProduct, sub_zero] at h0
  · ext v
    rw [CSSCode.mem_hat_toStabCode]
    refine ⟨fun hv => ?_, fun hv => ⟨Submodule.mem_map_of_mem hv, Submodule.mem_map_of_mem hv⟩⟩
    rw [← mk_x_zero_add_mk_zero_z v]
    exact V.add_mem (hX _ hv.1) (hZ _ hv.2)

end Symp

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **The stabilizer subspace of a qubit CSS code is CSS** (Gottesman, Definition 5.1 and
Theorem 5.1, pp. 77-78). -/
theorem isCSS_hat (C : CSSCode ι) : Symp.IsCSS C.toStabCode.hat :=
  Symp.isCSS_iff.2 fun v hv => by
    rw [mem_hat_toStabCode] at hv ⊢
    rw [Symp.x_mk, Symp.z_mk]
    exact ⟨hv.1, Submodule.zero_mem _⟩

end CSSCode
