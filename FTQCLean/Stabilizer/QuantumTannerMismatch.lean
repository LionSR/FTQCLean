/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerChecks

/-!
# The mismatch vector of the quantum Tanner decoder

A bit-flip error `e` on the squares is seen by the `Z`-checks. The `Z`-checks at a check vertex
`v` (types `10` and `01`) are the words of `C_A^⊥ ⊗ C_B^⊥` placed there. They determine the local
view `e_v` modulo `(C_A^⊥ ⊗ C_B^⊥)^⊥ = C_A ⊞ C_B`, that is, its class in the quotient by the dual
tensor code. The first step of the Leverrier–Zémor decoder picks, at every check vertex, a
minimum-weight word `ε_v` of this class, and sums the placed words into the **mismatch**
`Z = ∑_v ε_v`.

Each square lies at exactly one vertex of each check type, so the placed local views of `e` sum to
zero and `Z = ∑_v (ε_v - e_v)`, a sum of placed dual-tensor codewords. Minimality gives
`|ε_v - e_v| ≤ 2 |e_v|`, so `|Z| ≤ 4 |e|` (Leverrier–Zémor, decoder paper, Lemma 17).

## Main results

* `QuantumTanner.placeC`: placement at a check vertex.
* `QuantumTanner.sum_placeC_chkView`: the placed local views at the check vertices sum to zero.
* `QuantumTanner.minRep`: a minimum-weight representative of a class modulo the dual tensor code.
* `QuantumTanner.mismatch`: the mismatch of a family of local syndromes.
* `QuantumTanner.mismatch_eq_sum`: `Z(e) = ∑_v (ε_v - e_v)` placed, with `ε_v - e_v ∈ C_A ⊞ C_B`.
* `QuantumTanner.hammingNorm_mismatch_le`: `|Z(e)| ≤ 4 |e|`.
* `QuantumTanner.locSyn_add_of_mem_dual_C_Z`: the local syndromes do not change when a word of
  `C_Z^⊥` is added to the error.

## References

* A. Leverrier and G. Zémor, *Decodable quantum LDPC codes beyond the √n distance barrier using
  high dimensional expanders*, arXiv:2208.05537, Algorithm 1 and Lemma 17.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### Placement at the check vertices -/

/-- Placing an array at a check vertex: type `10` for `false`, type `01` for `true`. -/
def placeC (v : Bool × G) : (A × B → F2) →ₗ[F2] (Sq A B → F2) :=
  bif v.1 then place (L01 A B) v.2 else place (L10 A B) v.2

theorem sum_placeC (u : Bool × G → A × B → F2) :
    ∑ v, placeC v (u v) =
      ∑ h, place (L10 A B) h (u (false, h)) + ∑ h, place (L01 A B) h (u (true, h)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [placeC, Bool.cond_true, Bool.cond_false]
  abel

/-- The placed local views at the check vertices sum to zero (each square is at one vertex of
each check type, and `x + x = 0` over `F₂`). -/
theorem sum_placeC_chkView (x : Sq A B → F2) : ∑ v, placeC v (chkView x v) = 0 := by
  rw [sum_placeC]
  simp only [chkView, Bool.cond_true, Bool.cond_false]
  rw [sum_place_view isChart_10, sum_place_view isChart_01, two_mul_eq_zero]

theorem hammingNorm_placeC (v : Bool × G) (c : A × B → F2) :
    hammingNorm (placeC v c) = hammingNorm c := by
  rcases v with ⟨_ | _, h⟩
  · exact hammingNorm_place isChart_10 h c
  · exact hammingNorm_place isChart_01 h c

/-! ### Minimum-weight representatives -/

variable (CA : LinearCode F2 A) (CB : LinearCode F2 B)

/-- The local syndrome space: arrays modulo the dual tensor code. -/
abbrev LocSyn := (A × B → F2) ⧸ dualTensor CA CB

omit [Group G] [Fintype G] [DecidableEq G] in
theorem exists_minRep (s : LocSyn CA CB) :
    ∃ ε : A × B → F2, Submodule.Quotient.mk ε = s ∧
      ∀ ε' : A × B → F2, Submodule.Quotient.mk ε' = s → hammingNorm ε ≤ hammingNorm ε' := by
  classical
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ s
  set S : Finset (A × B → F2) :=
    Finset.univ.filter fun ε => (Submodule.Quotient.mk ε : LocSyn CA CB) = Submodule.Quotient.mk y
  have hS : S.Nonempty := ⟨y, by simp [S]⟩
  obtain ⟨ε, hε, hmin⟩ := S.exists_min_image hammingNorm hS
  refine ⟨ε, (Finset.mem_filter.1 hε).2, fun ε' hε' => hmin ε' ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hε'⟩

/-- A minimum-weight representative of a local syndrome. -/
noncomputable def minRep (s : LocSyn CA CB) : A × B → F2 := (exists_minRep CA CB s).choose

omit [Group G] [Fintype G] [DecidableEq G] in
theorem mk_minRep (s : LocSyn CA CB) : Submodule.Quotient.mk (minRep CA CB s) = s :=
  (exists_minRep CA CB s).choose_spec.1

omit [Group G] [Fintype G] [DecidableEq G] in
theorem hammingNorm_minRep_le (s : LocSyn CA CB) {ε' : A × B → F2}
    (h : Submodule.Quotient.mk ε' = s) : hammingNorm (minRep CA CB s) ≤ hammingNorm ε' :=
  (exists_minRep CA CB s).choose_spec.2 ε' h

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The local correction differs from the local view by a dual-tensor codeword. -/
theorem minRep_sub_mem (y : A × B → F2) :
    minRep CA CB (Submodule.Quotient.mk y) - y ∈ dualTensor CA CB := by
  rw [← Submodule.Quotient.eq]
  exact mk_minRep CA CB _

omit [Group G] [Fintype G] [DecidableEq G] in
/-- `|ε_v - e_v| ≤ 2 |e_v|`. -/
theorem hammingNorm_minRep_sub_le (y : A × B → F2) :
    hammingNorm (minRep CA CB (Submodule.Quotient.mk y) - y) ≤ 2 * hammingNorm y := by
  have h1 := hammingNorm_minRep_le CA CB (Submodule.Quotient.mk y) (ε' := y) rfl
  have h2 := hammingNorm_sub_le (minRep CA CB (Submodule.Quotient.mk y)) y
  omega

/-! ### The mismatch -/

/-- The local syndromes of a bit-flip error at the check vertices. -/
def locSyn (e : Sq A B → F2) (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (chkView e v)

/-- **The mismatch** of a family of local syndromes: the sum of the placed minimum-weight local
corrections. -/
noncomputable def mismatch (σ : Bool × G → LocSyn CA CB) : Sq A B → F2 :=
  ∑ v, placeC v (minRep CA CB (σ v))

/-- The local dual-tensor codewords `x_v = ε_v - e_v` whose placements sum to the mismatch. -/
noncomputable def mismatchPart (e : Sq A B → F2) (v : Bool × G) : A × B → F2 :=
  minRep CA CB (locSyn CA CB e v) - chkView e v

omit [Fintype G] [DecidableEq G] in
theorem mismatchPart_mem (e : Sq A B → F2) (v : Bool × G) :
    mismatchPart CA CB e v ∈ dualTensor CA CB :=
  minRep_sub_mem CA CB _

/-- `Z(e) = ∑_v x_v` placed, with `x_v ∈ C_A ⊞ C_B`. -/
theorem mismatch_eq_sum (e : Sq A B → F2) :
    mismatch CA CB (locSyn CA CB e) = ∑ v, placeC v (mismatchPart CA CB e v) := by
  simp only [mismatch, mismatchPart, map_sub, Finset.sum_sub_distrib, sum_placeC_chkView,
    sub_zero]

omit [DecidableEq G] in
theorem sum_hammingNorm_mismatchPart_le (e : Sq A B → F2) :
    ∑ v, hammingNorm (mismatchPart CA CB e v) ≤ 4 * hammingNorm e := by
  calc ∑ v, hammingNorm (mismatchPart CA CB e v) ≤ ∑ v, 2 * hammingNorm (chkView e v) :=
        Finset.sum_le_sum fun v _ => hammingNorm_minRep_sub_le CA CB _
    _ = 2 * ∑ v, hammingNorm (chkView e v) := by rw [Finset.mul_sum]
    _ = 4 * hammingNorm e := by rw [sum_hammingNorm_chkView]; ring

/-- **The mismatch is small**: `|Z(e)| ≤ 4 |e|` (Leverrier–Zémor, decoder paper, Lemma 17). -/
theorem hammingNorm_mismatch_le (e : Sq A B → F2) :
    hammingNorm (mismatch CA CB (locSyn CA CB e)) ≤ 4 * hammingNorm e := by
  rw [mismatch_eq_sum]
  calc hammingNorm (∑ v, placeC v (mismatchPart CA CB e v))
      ≤ ∑ v, hammingNorm (placeC v (mismatchPart CA CB e v)) := hammingNorm_sum_le _ _
    _ = ∑ v, hammingNorm (mismatchPart CA CB e v) := by
        simp only [hammingNorm_placeC]
    _ ≤ 4 * hammingNorm e := sum_hammingNorm_mismatchPart_le CA CB e

/-- The local syndromes depend only on the error modulo `C_Z^⊥`'s local constraints: adding a
word of `C_Z^⊥` to the error does not change them. -/
theorem locSyn_add_of_mem_dual_C_Z (e : Sq A B → F2) {z : Sq A B → F2}
    (hz : z ∈ (code CA CB).C_Z.dual) : locSyn CA CB (e + z) = locSyn CA CB e := by
  funext v
  simp only [locSyn]
  rw [Submodule.Quotient.eq]
  have : chkView (e + z) v - chkView e v = chkView z v := by
    rcases v with ⟨_ | _, h⟩ <;> (funext p; simp [chkView, view])
  rw [this]
  rcases v with ⟨_ | _, h⟩
  · exact ((mem_dual_C_Z_iff z).1 hz h).1
  · exact ((mem_dual_C_Z_iff z).1 hz h).2

end QuantumTanner
