/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.Fintype.BigOperators

/-!
# Distance for concatenated phase maps

Each row phase has one effect on the retained bits and another on the
fresh bits read at the end. On concatenation the fresh bits of the
last map are checked separately at every old site. Under this rule the
distance for a change on the retained bits multiplies. We describe the
maps in the direction in which a row error acts on the sign.
-/

open Finset

namespace Reliability.PhaseDistance

noncomputable section

/-- The two parts of the pulled back sign, as additive maps on the
vector of erroneous row phases. -/
structure Reading (K I X Y : Type*) [AddCommGroup K] [AddCommGroup Y] where
  kept : (I → K) →+ (X → K)
  fresh : (I → K) →+ Y

variable {K I X Y J U Z : Type*} [AddCommGroup K] [AddCommGroup Y] [AddCommGroup Z]

/-- Every old site gets a separate fresh register at the new level.
The old fresh registers are also retained, one per old copy. -/
def compose (A : Reading K I X Y) (B : Reading K J U Z) :
    Reading K (I × J) (U × X) ((I → Z) × (U → Y)) where
  kept := {
    toFun e := fun ux ↦ A.kept (fun i ↦ B.kept (fun j ↦ e (i, j)) ux.1) ux.2
    map_zero' := by
      funext ux
      change A.kept (fun _ ↦ B.kept 0 ux.1) ux.2 = 0
      rw [map_zero B.kept]
      exact congrFun (map_zero A.kept) ux.2
    map_add' e f := by
      funext ux
      have h (i : I) : (fun j ↦ (e + f) (i, j)) =
          (fun j ↦ e (i, j)) + fun j ↦ f (i, j) := rfl
      simp only [h, map_add]
      exact congrFun (map_add A.kept (fun i ↦ B.kept (fun j ↦ e (i, j)) ux.1)
        (fun i ↦ B.kept (fun j ↦ f (i, j)) ux.1)) ux.2 }
  fresh := {
    toFun e := (fun i ↦ B.fresh (fun j ↦ e (i, j)),
      fun u ↦ A.fresh (fun i ↦ B.kept (fun j ↦ e (i, j)) u))
    map_zero' := by
      apply Prod.ext
      · funext i
        exact map_zero B.fresh
      funext u
      change A.fresh (fun _ ↦ B.kept 0 u) = 0
      rw [map_zero B.kept]
      exact map_zero A.fresh
    map_add' e f := by
      have h (i : I) : (fun j ↦ (e + f) (i, j)) =
          (fun j ↦ e (i, j)) + fun j ↦ f (i, j) := rfl
      apply Prod.ext
      · funext i
        exact map_add B.fresh (fun j ↦ e (i, j)) (fun j ↦ f (i, j))
      funext u
      change A.fresh (fun i ↦ B.kept (fun j ↦ (e + f) (i, j)) u) = _
      simp only [h, map_add]
      exact map_add A.fresh (fun i ↦ B.kept (fun j ↦ e (i, j)) u)
        (fun i ↦ B.kept (fun j ↦ f (i, j)) u) }

variable [DecidableEq K] [Fintype I] [Fintype J] {d b : ℕ}

/-- An undetected change of the output must cost at least d rows. -/
def Distance (A : Reading K I X Y) (d : ℕ) : Prop :=
  ∀ e, A.fresh e = 0 → A.kept e ≠ 0 → d ≤ hammingNorm e

theorem Distance.correct {A : Reading K I X Y} (h : Distance A d) {e f : I → K}
    (hs : A.fresh e = A.fresh f) (hw : hammingNorm e + hammingNorm f < d) :
    A.kept e = A.kept f := by
  by_contra hn
  have he := h (e - f) (by rwa [map_sub, sub_eq_zero]) (by rwa [map_sub, sub_ne_zero])
  exact (not_le_of_gt hw) (he.trans (hammingNorm_sub_le e f))

theorem Distance.compose {A : Reading K I X Y} {B : Reading K J U Z}
    (ha : Distance A d) (hb : Distance B b) :
    Distance (compose A B) (d * b) := by
  intro e hf hk
  let row : I → J → K := fun i j ↦ e (i, j)
  let v : U → I → K := fun u i ↦ B.kept (row i) u
  have hf₁ (i : I) : B.fresh (row i) = 0 := congrFun (congrArg Prod.fst hf) i
  have hf₂ (u : U) : A.fresh (v u) = 0 := congrFun (congrArg Prod.snd hf) u
  obtain ⟨u, hu⟩ : ∃ u, A.kept (v u) ≠ 0 := by
    by_contra! h
    apply hk
    funext ux
    exact congrFun (h ux.1) ux.2
  apply (Nat.mul_le_mul_right b (ha _ (hf₂ u) hu)).trans
  rw [hammingNorm, card_filter, Finset.sum_mul, hammingNorm, card_filter,
    Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  by_cases hn : v u i = 0
  · simp [hn]
  have hne : B.kept (row i) ≠ 0 := fun h ↦ hn (congrFun h u)
  have hr := hb _ (hf₁ i) hne
  rw [hammingNorm, card_filter] at hr
  rw [ite_eq_left hn, one_mul]
  exact hr

/-- A direct tensor product can have much smaller distance. On the
indicator of the diagonal the pulled back sign is the Gram matrix.
The calculation works over any field. -/
theorem tensor_diagonal {F : Type*} [Field F] [DecidableEq F]
    (G : I → X → F) :
    ∃ e : I × I → F, hammingNorm e = Fintype.card I ∧
      ∀ x y, (∑ a : I × I, e a * (G a.1 x * G a.2 y)) = ∑ i, G i x * G i y := by
  classical
  let e := fun a : I × I ↦ if a.1 = a.2 then (1 : F) else 0
  refine ⟨e, ?_, ?_⟩
  · rw [hammingNorm, card_filter, Fintype.sum_prod_type]
    simp [e]
  · intro x y
    rw [Fintype.sum_prod_type]
    simp [e]

end

end Reliability.PhaseDistance
