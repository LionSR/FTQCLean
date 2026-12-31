/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Circuits.SpaceDistance
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Transport of errors across a line transform

An array of inner codewords v has the form M e + f. If the graph
of M has distance and the inner code satisfies the subspace estimate,
then its label array has the form M U + V with few nonzero rows of U
and V. The bound is uniform in the number of columns.
-/

open Finset

namespace Reliability.SpaceLabels

noncomputable section

variable {F V X L : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup X] [Module F X] [AddCommGroup L] [Module F L]
  {I J : Type} [Fintype I] [Fintype J]

/-- Linear combinations of a fixed array of rows. -/
def combine (F : Type) [Field F] [Module F V] (v : J → V) : (J → F) →ₗ[F] V where
  toFun x := ∑ j, x j • v j
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

variable (M : J → J → F)

/-- Apply a matrix on row indices over an arbitrary vector alphabet. -/
def along (M : J → J → F) (e : J → V) : J → V :=
  fun i ↦ combine F e (M i)

theorem along_apply (e : J → V) (i : J) : along M e i = ∑ j, M i j • e j := rfl

variable [DecidableEq J]

theorem combine_one (e : J → V) (i : J) :
    combine F e (Pi.single i (1 : F)) = e i := by
  change ∑ j, (Pi.single i (1 : F) : J → F) j • e j = e i
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem on_rows (P : (J → F) →ₗ[F] V) (x : J → F) :
    P x = combine F (fun j ↦ P (Pi.single j 1)) x := by
  have he : x = ∑ j, x j • Pi.single j (1 : F) := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  conv_lhs => rw [he]
  rw [map_sum]
  simp [combine]

private def graph (M : J → J → F) : J ⊕ J → J → F :=
  Sum.elim (fun i ↦ Pi.single i 1) M

omit [DecidableEq J] in
private theorem split_mass [DecidableEq V] (a : J ⊕ J → V) :
    hammingNorm a = hammingNorm (fun i ↦ a (.inl i)) +
      hammingNorm (fun i ↦ a (.inr i)) := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type]

variable [DecidableEq F] {q B R : ℕ}

/-- The ordinary scalar graph code is of relative distance at least 1/q. -/
def GraphDistance (M : J → J → F) (q : ℕ) : Prop :=
  ∀ x : J → F, x ≠ 0 → 2 * Fintype.card J ≤ q * (hammingNorm x + hammingNorm (along M x))

private theorem graph_spread (hg : GraphDistance M q) : Spread F q (graph M) := by
  intro P x hx
  let z : J → F := fun j ↦ P (Pi.single j 1)
  have hz : z ≠ 0 := by
    intro he
    apply hx
    rw [on_rows]
    change combine F z x = 0
    simp [he, combine]
  rw [Fintype.card_sum, ← two_mul, split_mass]
  have hr : (fun i ↦ P (graph M (.inr i))) = along M z :=
    funext fun i ↦ on_rows P (M i)
  rw [hr]
  exact hg z hz

omit [DecidableEq J] in
/-- The nonzero input and output rows needed to explain a codeword.
The two arrays may be chosen jointly, including at arbitrarily large
total cost. -/
theorem transport [Nonempty J] [DecidableEq L]
    {w : Weight F V} {C : Submodule F V} {p : V →ₗ[F] L}
    (hc : Controls (J → F) (J ⊕ J) w C q B)
    (hd : Separated w C p R) (hg : GraphDistance M q)
    (e f v : J → V) (hv : ∀ j, v j ∈ C) (he : v = along M e + f) :
    ∃ U V' : J → L, readRows p J v = along M U + V' ∧
      w.size * (hammingNorm U + hammingNorm V') ≤
        R * ((1 + 3 * R) * B + 1) * ((w.blocks J).mass e + (w.blocks J).mass f) := by
  classical
  let c : J ⊕ J → V := Sum.elim 0 v
  have hc' (i : J ⊕ J) : c i ∈ C := by
    cases i with
    | inl => exact C.zero_mem
    | inr j => exact hv j
  obtain ⟨P, hp⟩ := hc.predict hd _ (graph_spread M hg) (combine F e) c hc'
  let U : J → L := fun i ↦ P (Pi.single i 1)
  let V' := readRows p J v - along M U
  refine ⟨U, V', by dsimp [V']; abel, ?_⟩
  have hl : (fun i ↦ P (graph M (.inl i)) - p (c (.inl i))) = U := by
    funext j
    change U j - p 0 = U j
    simp
  have hr : (fun i ↦ P (graph M (.inr i)) - p (c (.inr i))) = -V' := by
    funext j
    change P (M j) - p (v j) = -(p (v j) - along M U j)
    rw [on_rows P, neg_sub]
    rfl
  have h₁ (i : J) :
      w.mass (combine F e (graph M (.inl i)) - c (.inl i)) = w.mass (e i) := by
    change w.mass (combine F e (Pi.single i 1) - 0) = w.mass (e i)
    rw [combine_one, sub_zero]
  have h₂ (i : J) :
      w.mass (combine F e (graph M (.inr i)) - c (.inr i)) = w.mass (f i) := by
    change w.mass (along M e i - v i) = w.mass (f i)
    rw [he, Pi.add_apply, show along M e i - (along M e i + f i) = -f i by abel, w.neg]
  rw [split_mass, hl, hr, hammingNorm_neg, Fintype.sum_sum_type] at hp
  simp_rw [h₁, h₂] at hp
  exact hp

end

end Reliability.SpaceLabels
