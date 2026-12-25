/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Encoding
import FTQCLean.Stabilizer.CSS

/-!
# Encoding operations of CSS codes with logical `Z` operators of `Z` type

`CSSCode.exists_encoder`: for a CSS code with at least `k` logical qubits there are a Clifford
operation and `k` qubits, such that the operation maps the `Z` operators on these qubits to
independent logical operators of `Z` type, and maps `Z` operators off these qubits to all
stabilizers of `X` type and of `Z` type. So it encodes a state of the `k` qubits, the others being
in `|0⟩`, and the measurement of all qubits of the code in the `Z` basis gives the outcomes of the
`k` qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.4.1 (encoding circuits) and Section 5.1 (CSS codes).
-/

open Matrix

namespace CSSCode

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem exists_logicalZ (C : CSSCode Q) {k : ℕ} (hk : k ≤ C.toStabCode.numLogical) :
    ∃ g : Fin k → Q → F2, (∀ i, g i ∈ C.C_X.dual) ∧
      LinearIndependent F2 (Submodule.Quotient.mk (p := C.C_Z) ∘ g) := by
  have h1 := (C.C_X.dual.map C.C_Z.mkQ).finrank_quotient_add_finrank
  have h2 := C.numLogical_toStabCode_add
  have h3 := LinearCode.finrank_dual_add_finrank C.C_X
  have h4 := LinearMap.finrank_range_add_finrank_ker (C.C_Z.mkQ.domRestrict C.C_X.dual)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h4
  have h5 : Module.finrank F2 (C.C_Z.comap C.C_X.dual.subtype) ≤ Module.finrank F2 C.C_Z :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (C.C_X.dual.subtype).restrict (p := C.C_Z.comap C.C_X.dual.subtype) (q := C.C_Z)
        fun _ h => h) fun a b h => by
      have h := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h)
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (R := F2) (M := C.C_X.dual.map C.C_Z.mkQ) (n := k) (by omega)
  choose g hg hfg using fun i => Submodule.mem_map.1 (f i).property
  refine ⟨g, hg, ?_⟩
  have h4 := hf.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  convert h4 using 1
  funext i
  exact hfg i

/-- A Clifford operation that maps some `Z` operators to given independent commuting operators of
`X` and `Z` type. -/
theorem exists_aut_of_types {ρ σ : Type} [Fintype ρ] [Fintype σ] {a : ρ → Q → F2}
    {b : σ → Q → F2} (ha : LinearIndependent F2 a) (hb : LinearIndependent F2 b)
    (hab : ∀ i j, b j ⬝ᵥ a i = 0) (hc : Fintype.card ρ + Fintype.card σ ≤ Fintype.card Q) :
    ∃ (φ : PauliAut Q) (e : ρ ⊕ σ ↪ Q), (∀ i, φ (Pauli.Z (e (.inl i))) = Pauli.ofX (a i)) ∧
      ∀ j, φ (Pauli.Z (e (.inr j))) = Pauli.ofZ (b j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ρ ⊕ σ) (β := Q)
    (by rwa [Fintype.card_sum])
  have hxz : ∀ i j, Commute (Pauli.ofX (a i) : Pauli Q) (Pauli.ofZ (b j)) := fun i j =>
    (CSSCode.commute_ofX_ofZ_iff _ _).2 (by rw [dotProduct_comm]; exact hab i j)
  have h0 : ∀ v : Q → F2, v + v = 0 := fun v => funext fun q => CharTwo.add_self_eq_zero _
  obtain ⟨φ, hφ⟩ := PauliAut.exists_apply_Z_eq
    (Sum.elim (fun i => Pauli.ofX (a i)) fun j => Pauli.ofZ (b j)) (by
      rintro (i | i)
      · exact GenPauli.isHermitian_iff_mul_self.2 (by
          rw [Sum.elim_inl, ← GenPauli.ofX_add, h0, GenPauli.ofX_zero])
      · exact GenPauli.isHermitian_iff_mul_self.2 (by
          rw [Sum.elim_inr, ← GenPauli.ofZ_add, h0, GenPauli.ofZ_zero])) (by
      rintro (i | i) (j | j)
      · exact (GenPauli.ofX_add _ _).symm.trans ((congrArg _ (add_comm _ _)).trans
          (GenPauli.ofX_add _ _))
      · exact hxz i j
      · exact (hxz j i).symm
      · exact (GenPauli.ofZ_add _ _).symm.trans ((congrArg _ (add_comm _ _)).trans
          (GenPauli.ofZ_add _ _))) (by
      rw [Fintype.linearIndependent_iff] at ha hb ⊢
      intro c hc'
      rw [Fintype.sum_sum_type] at hc'
      have h1 := ha (fun i => c (.inl i)) (by simpa using congrArg Symp.x hc')
      have h2 := hb (fun i => c (.inr i)) (by simpa using congrArg Symp.z hc')
      rintro (i | i)
      exacts [h1 i, h2 i]) e
  exact ⟨φ, e, fun i => hφ (.inl i), fun i => hφ (.inr i)⟩

theorem exists_ofZ_of_mem_span {ρ : Type} {T : (Q → F2) → Pauli Q} (hT0 : T 0 = 1)
    (hT : ∀ x y, T (x + y) = T x * T y) {φ : PauliAut Q} {a : ρ → Q → F2} {q : ρ → Q}
    (h : ∀ i, φ (Pauli.Z (q i)) = T (a i)) {x : Q → F2}
    (hx : x ∈ Submodule.span F2 (Set.range a)) :
    ∃ w : Q → F2, (∀ r, (∀ i, q i ≠ r) → w r = 0) ∧ φ (Pauli.ofZ w) = T x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Pi.single (q i) 1, fun r hr => Pi.single_eq_of_ne (hr i).symm _, h i⟩
  | zero => exact ⟨0, fun _ _ => rfl, by simp [hT0]⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, h1⟩ := hx
    obtain ⟨w', hw', h2⟩ := hy
    exact ⟨w + w', fun r hr => by rw [Pi.add_apply, hw r hr, hw' r hr, add_zero], by
      rw [GenPauli.ofZ_add, map_mul, h1, h2, hT]⟩
  | smul c x _ hx =>
    obtain ⟨w, hw, h1⟩ := hx
    obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
    · exact ⟨0, fun _ _ => rfl, by simp [hT0]⟩
    · exact ⟨w, hw, by rw [one_smul, h1]⟩

omit [Fintype Q] [DecidableEq Q] in
theorem exists_span_eq [Finite Q] (V : LinearCode F2 Q) : ∃ a : Fin (Module.finrank F2 V) → V,
    LinearIndependent F2 a ∧ Submodule.span F2 (Set.range fun i => (a i : Q → F2)) = V := by
  let b := Module.finBasis F2 V
  refine ⟨b, b.linearIndependent, ?_⟩
  have h := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h

/-- **Encoding circuits of CSS codes.** -/
theorem exists_encoder (C : CSSCode Q) {k : ℕ} (hk : k ≤ C.toStabCode.numLogical) :
    ∃ (φ : PauliAut Q) (l : Fin k ↪ Q) (g : Fin k → Q → F2), (∀ i, g i ∈ C.C_X.dual) ∧
      (∀ i, φ (Pauli.Z (l i)) = Pauli.ofZ (g i)) ∧
      (∀ x ∈ C.C_X, ∃ w : Q → F2, (∀ i, w (l i) = 0) ∧ φ (Pauli.ofZ w) = Pauli.ofX x) ∧
      ∀ z ∈ C.C_Z, ∃ w : Q → F2, (∀ i, w (l i) = 0) ∧ φ (Pauli.ofZ w) = Pauli.ofZ z := by
  obtain ⟨g, hg, hli⟩ := C.exists_logicalZ hk
  obtain ⟨bX, hX, hX'⟩ := exists_span_eq C.C_X
  obtain ⟨bZ, hZ, hZ'⟩ := exists_span_eq C.C_Z
  obtain ⟨φ, e, h1, h2⟩ := exists_aut_of_types (Q := Q) (a := fun i => (bX i : Q → F2))
    (b := Sum.elim (fun i => (bZ i : Q → F2)) g)
    (hX.map' _ (Submodule.ker_subtype _))
    (LinearIndependent.sumElim_of_quotient hZ g hli) (by
      rintro i (j | j)
      · exact C.dotProduct_eq_zero' (bX i).property (bZ j).property
      · rw [dotProduct_comm]
        exact LinearCode.mem_dual.1 (hg j) _ (bX i).property) (by
      have h2 := C.numLogical_toStabCode_add
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
  refine ⟨φ, ⟨fun i => e (.inr (.inr i)), fun i j h => by simpa using h⟩, g, hg,
    fun i => h2 (.inr i), fun x hx => ?_, fun z hz => ?_⟩
  · rw [← hX'] at hx
    obtain ⟨w, hw, h⟩ := exists_ofZ_of_mem_span (T := Pauli.ofX) GenPauli.ofX_zero
      GenPauli.ofX_add h1 hx
    exact ⟨w, fun i => hw _ fun j h => by simpa using e.injective h, h⟩
  · rw [← hZ'] at hz
    obtain ⟨w, hw, h⟩ := exists_ofZ_of_mem_span (T := Pauli.ofZ) GenPauli.ofZ_zero
      GenPauli.ofZ_add (fun i => h2 (.inl i)) hz
    exact ⟨w, fun i => hw _ fun j h => by simpa using e.injective h, h⟩

end CSSCode
