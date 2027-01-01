/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Asymptotic

/-!
# Check matrices of quantum Tanner codes

The quantum Tanner code `QuantumTanner.code CA CB` is defined by the ranges of the check maps.
For the fault-tolerance framework we need explicit check matrices. The rows of the `X`-check
matrix are the placements of a basis of `C_A ⊗ C_B` at the vertices of types `00` and `11`. The
rows of the `Z`-check matrix are the placements of a basis of `C_A^⊥ ⊗ C_B^⊥` at the vertices of
types `10` and `01`.

## Main results

* `QuantumTanner.chkMat`: the check matrix of a pair of vertex types and a local code.
* `QuantumTanner.ofGenerator_chkMat`: its rows generate the range of the check map.
* `QuantumTanner.hammingNorm_row_chkMat_le`: every check has weight at most `|A| |B|`.
* `QuantumTanner.hammingNorm_col_chkMat_le`: every qubit is in at most `2 dim P` checks.
* `QuantumTanner.hX`, `QuantumTanner.hZ`, `QuantumTanner.ofGenerator_hX`,
  `QuantumTanner.ofGenerator_hZ`: the two check matrices of the quantum Tanner code.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

omit [Group G] in
/-- A placed array has the weight of the array. -/
theorem hammingNorm_place {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (h : G) (c : A × B → F2) : hammingNorm (place L h c) = hammingNorm c := by
  have e := hammingNorm_sub_place hs h 0 c
  have h0 : view s h (0 : Sq A B → F2) = 0 := rfl
  rw [h0, zero_sub, zero_sub, hammingNorm_neg, hammingNorm_neg] at e
  simpa using e

omit [Group G] in
theorem hammingNorm_place_le {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (h : G) (c : A × B → F2) : hammingNorm (place L h c) ≤ A.card * B.card := by
  rw [hammingNorm_place hs]
  calc hammingNorm c ≤ Fintype.card (A × B) := by
        unfold hammingNorm; exact Finset.card_le_univ _
    _ = A.card * B.card := by simp

variable (L L' : Sq A B → G) (P : LinearCode F2 (A × B))

/-- Placement at a vertex of the type `L` (`false`) or `L'` (`true`). -/
def placeAt (t : Bool × G) : (A × B → F2) →ₗ[F2] (Sq A B → F2) :=
  bif t.1 then place L' t.2 else place L t.2

section WithBasis

variable (bas : Module.Basis (Fin (Module.finrank F2 P)) F2 P)

/-- **The check matrix** of the vertex types `L`, `L'` with local code `P`: row `(t, i)` is the
`i`-th basis vector of `P` placed at the vertex `t`. -/
noncomputable def chkMatWith :
    Matrix ((Bool × G) × Fin (Module.finrank F2 P)) (Sq A B) F2 :=
  fun r => placeAt L L' r.1 (bas r.2 : A × B → F2)

omit [Group G] [Fintype G] in
theorem chkMatWith_row (r : (Bool × G) × Fin (Module.finrank F2 P)) :
    (chkMatWith L L' P bas).row r =
      placeAt L L' r.1 (bas r.2 : A × B → F2) :=
  rfl

omit [Group G] in
/-- The rows of the check matrix generate the range of the check map. -/
theorem ofGenerator_chkMatWith :
    LinearCode.ofGenerator (chkMatWith L L' P bas) = LinearMap.range (checkMap L L' P) := by
  apply le_antisymm
  · rw [LinearCode.ofGenerator, Submodule.span_le]
    rintro _ ⟨⟨⟨b, h⟩, i⟩, rfl⟩
    rw [chkMatWith_row]
    cases b
    · refine ⟨(Pi.single h (bas i), 0), ?_⟩
      rw [checkMap_apply, Finset.sum_eq_single h
        (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh']) (by simp)]
      simp [placeAt]
    · refine ⟨(0, Pi.single h (bas i)), ?_⟩
      rw [checkMap_apply, Finset.sum_eq_single (s := Finset.univ) (f := fun h' =>
          place L' h' ((Pi.single h (bas i) : G → P) h' : A × B → F2)) h
          (fun h' _ hh' => by simp [Pi.single_eq_of_ne hh']) (by simp)]
      simp [placeAt]
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    rw [checkMap_apply]
    have key : ∀ (b : Bool) (h : G) (p : P),
        placeAt L L' (b, h) (p : A × B → F2) ∈ LinearCode.ofGenerator (chkMatWith L L' P bas) := by
      intro b h p
      rw [← bas.sum_repr p]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨((b, h), i), rfl⟩)
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun h _ => ?_)
      (Submodule.sum_mem _ fun h _ => ?_)
    · exact key false h (u h)
    · exact key true h (v h)

omit [Group G] in
/-- A basis weight bound is also a bound for all the placed checks. -/
theorem hammingNorm_row_chkMatWith_le {s s' : G → A × B → Sq A B} (hs : IsChart L s)
    (hs' : IsChart L' s') {w : ℕ} (hw : ∀ i, hammingNorm (bas i : A × B → F2) ≤ w)
    (r : (Bool × G) × Fin (Module.finrank F2 P)) :
    hammingNorm ((chkMatWith L L' P bas).row r) ≤ w := by
  rw [chkMatWith_row]
  rcases r with ⟨⟨_ | _, h⟩, i⟩
  · exact (hammingNorm_place hs h _).le.trans (hw i)
  · exact (hammingNorm_place hs' h _).le.trans (hw i)

omit [Group G] in
/-- Every qubit is in at most `2 dim P` checks. -/
theorem hammingNorm_col_chkMatWith_le (q : Sq A B) :
    hammingNorm ((chkMatWith L L' P bas).col q) ≤ 2 * Module.finrank F2 P := by
  unfold hammingNorm
  calc #{r | (chkMatWith L L' P bas).col q r ≠ 0}
      ≤ #(({(false, L q), (true, L' q)} : Finset (Bool × G)) ×ˢ
          (Finset.univ : Finset (Fin (Module.finrank F2 P)))) := by
        refine Finset.card_le_card fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases r with ⟨⟨_ | _, h⟩, i⟩
        · have : L q = h := by
            by_contra hne
            exact hr (by simp [Matrix.col, chkMatWith, placeAt, place_apply, hne])
          simp [this]
        · have : L' q = h := by
            by_contra hne
            exact hr (by simp [Matrix.col, chkMatWith, placeAt, place_apply, hne])
          simp [this]
    _ ≤ 2 * Module.finrank F2 P := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Finset.card_le_two)

end WithBasis

/-- **The check matrix** of the vertex types `L`, `L'` with local code `P`: row `(t, i)` is the
`i`-th basis vector of `P` placed at the vertex `t`. -/
noncomputable def chkMat : Matrix ((Bool × G) × Fin (Module.finrank F2 P)) (Sq A B) F2 :=
  fun r => placeAt L L' r.1 ((Module.finBasis F2 P r.2 : P) : A × B → F2)

omit [Group G] in
theorem chkMat_row (r : (Bool × G) × Fin (Module.finrank F2 P)) :
    (chkMat L L' P).row r = placeAt L L' r.1 ((Module.finBasis F2 P r.2 : P) : A × B → F2) :=
  rfl

omit [Group G] in
/-- The rows of the check matrix generate the range of the check map. -/
theorem ofGenerator_chkMat :
    LinearCode.ofGenerator (chkMat L L' P) = LinearMap.range (checkMap L L' P) := by
  exact ofGenerator_chkMatWith L L' P (Module.finBasis F2 P)

omit [Group G] in
/-- Every check has weight at most `|A| |B|`. -/
theorem hammingNorm_row_chkMat_le {s s' : G → A × B → Sq A B} (hs : IsChart L s)
    (hs' : IsChart L' s') (r : (Bool × G) × Fin (Module.finrank F2 P)) :
    hammingNorm ((chkMat L L' P).row r) ≤ A.card * B.card := by
  rw [chkMat_row]
  rcases r with ⟨⟨_ | _, h⟩, i⟩
  · exact hammingNorm_place_le hs h _
  · exact hammingNorm_place_le hs' h _

omit [Group G] in
/-- Every qubit is in at most `2 dim P` checks. -/
theorem hammingNorm_col_chkMat_le (q : Sq A B) :
    hammingNorm ((chkMat L L' P).col q) ≤ 2 * Module.finrank F2 P := by
  exact hammingNorm_col_chkMatWith_le L L' P (Module.finBasis F2 P) q

omit [Group G] [DecidableEq G] in
theorem card_rows (P : LinearCode F2 (A × B)) :
    Fintype.card ((Bool × G) × Fin (Module.finrank F2 P)) =
      2 * Fintype.card G * Module.finrank F2 P := by
  simp [Fintype.card_prod]

/-! ### The two check matrices of the quantum Tanner code -/

variable (CA : LinearCode F2 A) (CB : LinearCode F2 B)

/-- The `X`-check matrix: a basis of `C_A ⊗ C_B` at the vertices of types `00` and `11`. -/
noncomputable abbrev hX := chkMat (L00 A B) (L11 A B) (productCode CA CB)

/-- The `Z`-check matrix: a basis of `C_A^⊥ ⊗ C_B^⊥` at the vertices of types `10` and `01`. -/
noncomputable abbrev hZ := chkMat (L10 A B) (L01 A B) (productCode CA.dual CB.dual)

theorem ofGenerator_hX : LinearCode.ofGenerator (hX CA CB) = (code CA CB).C_X :=
  ofGenerator_chkMat _ _ _

theorem ofGenerator_hZ : LinearCode.ofGenerator (hZ CA CB) = (code CA CB).C_Z :=
  ofGenerator_chkMat _ _ _

end QuantumTanner
