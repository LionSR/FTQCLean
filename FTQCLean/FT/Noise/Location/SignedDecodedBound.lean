/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.SignedWitnessUnion

/-!
# Unscaled signed deviation on the decoded output

Each good hybrid must agree on the specified *decoded* output, not
on the raw syndrome transcript. The exact unscaled ideal mass is one,
so the difference of outputs is the signed bad sum without a trace
renormalization term.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.SignedExpansion

section Decoded

variable {Loc R : Type} [Fintype Loc] [DecidableEq Loc] [CommRing R]
  {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module R (Slot l)]
  {W V : Type} [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]

theorem familyMass_one (good : Finset (Finset Loc)) (h : ∅ ∈ good) :
    familyMass (R := R) (fun _ => (1 : R)) good = 1 := by
  unfold familyMass
  rw [sum_eq_single ∅]
  · simp
  · intro F _ hF
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hF
    refine prod_eq_zero (mem_univ i) ?_
    simp [hi]
  · exact fun hn => (hn h).elim

/-- A bad mask contains a physical witness. Every submask of a
non-witnessed mask is also non-witnessed. -/
def witnessFree (ws : List (Finset Loc)) : Finset (Finset Loc) :=
  univ.filter fun F => ¬ ∃ w ∈ ws, w ⊆ F

@[simp]
theorem mem_witnessFree (ws : List (Finset Loc)) (F : Finset Loc) :
    F ∈ witnessFree ws ↔ ¬ ∃ w ∈ ws, w ⊆ F := by
  simp [witnessFree]

theorem witnessFree_down (ws : List (Finset Loc)) {F S : Finset Loc}
    (hF : F ∈ witnessFree ws) (hSF : S ⊆ F) : S ∈ witnessFree ws := by
  rw [mem_witnessFree] at hF ⊢
  exact fun ⟨w, hw, h⟩ => hF ⟨w, hw, h.trans hSF⟩

theorem badOperator_eq_sum_compl_witnessFree (E : Finset Loc → W) (ws : List (Finset Loc)) :
    badOperator E ws = ∑ F ∈ (witnessFree ws)ᶜ, E F := by
  rw [badOperator, ← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext F
  simp

/-- Exact agreement of all witness-free actual/ideal hybrids cancels the
unscaled good part except at the empty mask. Agreement is tested after
the same decoder in every hybrid. -/
theorem observe_sub_ideal_eq_bad (eval : MultilinearMap (RingHom.id R) Slot W)
    (observe : W →ₗ[R] V) (ideal actual : ∀ l, Slot l)
    (ws : List (Finset Loc)) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws,
      observe (eval (F.piecewise actual ideal)) = observe (eval ideal)) :
    observe (eval actual) - observe (eval ideal) =
      observe (badOperator (fun F => eval (markedInput (fun _ => (1 : R)) ideal actual F)) ws) := by
  have hEmpty : ∅ ∈ witnessFree ws := by simpa using h0
  have h := observe_eq_good_add_bad eval observe (fun _ => (1 : R)) ideal actual (witnessFree ws)
    (observe (eval ideal)) (fun _ hF _ hSF => witnessFree_down ws hF hSF) hgood
  rw [familyMass_one (R := R) _ hEmpty, one_smul, ← badOperator_eq_sum_compl_witnessFree] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

end Decoded

section Chronological

variable {W V : Type} [SeminormedRing W] [NormOneClass W] [Algebra ℝ W]
    [SeminormedAddCommGroup V] [Module ℝ V] {n : ℕ}

local notation "chronological" => MultilinearMap.mkPiAlgebraFin ℝ n W

/-- Local deviation costs are those of the actual-minus-ideal operators.
No extra trace-normalization term is introduced at the decoded output. -/
theorem norm_observe_sub_ideal_le
    (observe : W →ₗ[ℝ] V) (ideal actual : Fin n → W) (ε : Fin n → ℝ)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws,
      observe (chronological (F.piecewise actual ideal)) = observe (chronological ideal))
    (hObs : ∀ x, ‖observe x‖ ≤ ‖x‖)
    (hAct : ∀ i, ‖actual i‖ ≤ 1) (hDev : ∀ i, ‖actual i - ideal i‖ ≤ ε i) :
    ‖observe (chronological actual) - observe (chronological ideal)‖ ≤
      ∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i := by
  rw [observe_sub_ideal_eq_bad chronological observe ideal actual ws h0 hgood]
  exact (hObs _).trans (norm_badOperator_chronological_le (fun _ => (1 : ℝ)) ε ideal actual
    hAct (fun i => by simpa only [one_smul] using hDev i) ws)

/-- The source-facing special case in which the compared object is the
whole map on the decoded output space, not a scalar marginal. -/
theorem norm_decoded_sub_ideal_le
    (decode : W →ₗ[ℝ] V) (ideal actual : Fin n → W) (ε : Fin n → ℝ)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws, decode (chronological (F.piecewise actual ideal)) =
      decode (chronological ideal))
    (hDecode : ∀ x, ‖decode x‖ ≤ ‖x‖)
    (hAct : ∀ i, ‖actual i‖ ≤ 1) (hDev : ∀ i, ‖actual i - ideal i‖ ≤ ε i) :
    ‖decode (chronological actual - chronological ideal)‖ ≤
      ∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i := by
  rw [map_sub]
  exact norm_observe_sub_ideal_le decode ideal actual ε ws h0 hgood hDecode hAct hDev

end Chronological

end FTQCLean.SignedExpansion
