/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.UnivTower

/-!
# Lemma 15.7 for the amplitudes of the scheduled tower with injected magic states

The fault-path operators of a level of the tower `QHam.jlevelW` are grouped by their bad set at
the level below: a fault at a wait is attributed to the last location before it on its qubit,
and the attributed faults are reduced by `QHam.jbad`. Local boundedness passes from a level to
the level below with two rates: the rate of the ordinary locations is squared, up to a constant,
and the rate of the first locations on the register qubits grows by a multiple of the rate of
the ordinary locations. At the level `0` the waits of the circuit are attributed to its
locations; every location then has at most `N` attributed locations, `N` the size of the level
`0` with its waits, which costs a factor `N` on the doubly exponentially small rate.

The constants are not made explicit: the statements assert that constants exist for which the
bounds hold in every tower.

## Main statements

* `QHam.isLocallyBounded_image_rate`: local boundedness of the images of the fault paths under a
  map of the locations, with a rate for every location.
* `QHam.exists_rates_nextW`: one level.
* `QHam.exists_rates_jpushW`: all the levels, down to the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.6 (p. 309) and Lemma 15.7 (p. 312), with the counting of Section 14.3.
-/

open Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

section Image

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {E : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of `∏ a ∈ T, ρ a` over the nonempty subsets `T` of `X` is `∏ a ∈ X, (1 + ρ a) - 1`. -/
theorem sum_powerset_nonempty_prod {α : Type*} (X : Finset α) (ρ : α → ℝ) :
    ∑ T ∈ X.powerset with T.Nonempty, ∏ a ∈ T, ρ a = ∏ a ∈ X, (1 + ρ a) - 1 := by
  have h := sum_filter_add_sum_filter_not X.powerset (fun T : Finset α => T.Nonempty)
    fun T => ∏ a ∈ T, ρ a
  rw [filter_not_nonempty_powerset, sum_singleton, prod_empty] at h
  rw [prod_one_add, ← h]
  ring

omit [Fintype Y] in
/-- The induction behind `QHam.isLocallyBounded_image_rate`: the fault paths containing `S₀`
whose image contains `S`, for `S₀` outside the fibres of `S`. -/
theorem norm_sum_subset_image_le_rate (f : X → Y) {W : Finset X → E} {ρ : X → ℝ}
    (hW : IsLocallyBounded W ρ) :
    ∀ (S : Finset Y) (S₀ : Finset X), (∀ a ∈ S₀, f a ∉ S) →
      ‖∑ Φ with S₀ ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤
        (∏ a ∈ S₀, ρ a) * ∏ b ∈ S, ((∏ a with f a = b, (1 + ρ a)) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro S₀ _
    simpa using hW S₀
  | @insert b S hb ih =>
    intro S₀ hS₀
    set F : Finset X := {a | f a = b} with hF
    have hid : ∑ Φ with S₀ ⊆ Φ ∧ insert b S ⊆ Φ.image f, W Φ =
        ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ := by
      have hR : ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ =
          ∑ Φ, ∑ T ∈ F.powerset with T.Nonempty, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [sum_filter, smul_sum]
      rw [hR, sum_filter]
      refine sum_congr rfl fun Φ _ => ?_
      have hb' : b ∈ Φ.image f ↔ (F ∩ Φ).Nonempty := by
        simp only [mem_image, hF]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, by simp [ha]⟩
        · rintro ⟨a, ha⟩
          simp only [mem_inter, mem_filter, mem_univ, true_and] at ha
          exact ⟨a, ha.2, ha.1⟩
      by_cases h12 : S₀ ⊆ Φ ∧ S ⊆ Φ.image f
      · have hc : ∀ T : Finset X, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) =
            (if T ⊆ Φ then (-1 : ℝ) ^ (#T + 1) else 0) • W Φ := by
          intro T
          by_cases h3 : T ⊆ Φ <;> simp [union_subset_iff, h12, h3]
        simp_rw [hc]
        rw [← sum_smul, ← sum_filter, filter_filter]
        have hfil : (F.powerset.filter fun T => T.Nonempty ∧ T ⊆ Φ) =
            (F ∩ Φ).powerset.filter fun T => T.Nonempty := by
          ext T
          simp only [mem_filter, mem_powerset, subset_inter_iff]
          tauto
        rw [hfil, sum_powerset_nonempty_neg_one_pow]
        by_cases hn : (F ∩ Φ).Nonempty
        · simp [hn, h12, insert_subset_iff, hb'.mpr hn]
        · simp [hn, insert_subset_iff, hb', h12]
      · have hc : ∀ T : Finset X, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) = 0 := by
          intro T
          simp only [smul_eq_zero]
          right
          exact ite_eq_right_iff.mpr fun h => absurd ⟨(union_subset_iff.mp h.1).1, h.2⟩ h12
        simp_rw [hc, sum_const_zero]
        exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, (insert_subset_iff.mp h.2).2⟩ h12
    rw [hid]
    set g : Y → ℝ := fun b => (∏ a with f a = b, (1 + ρ a)) - 1 with hg
    have hT : ∀ T ∈ F.powerset.filter (fun T : Finset X => T.Nonempty),
        ‖(-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤
          (∏ a ∈ S₀, ρ a) * (∏ b ∈ S, g b) * ∏ a ∈ T, ρ a := by
      intro T hT
      have hTF : T ⊆ F := mem_powerset.mp (mem_filter.mp hT).1
      have hfT : ∀ a ∈ T, f a = b := fun a ha => by simpa [hF] using hTF ha
      have hdisj : Disjoint S₀ T := by
        rw [disjoint_left]
        intro a ha haT
        exact hS₀ a ha (by rw [hfT a haT]; exact mem_insert_self b S)
      have h := ih (S₀ ∪ T) fun a ha => by
        rcases mem_union.mp ha with ha | ha
        · exact fun h => hS₀ a ha (mem_insert_of_mem h)
        · rw [hfT a ha]; exact hb
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine h.trans (le_of_eq ?_)
      rw [prod_union hdisj]
      ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hT).trans (le_of_eq ?_))
    rw [← mul_sum, sum_powerset_nonempty_prod, prod_insert hb]
    ring

/-- **Images of locally bounded fault paths, with a rate for every location.** If a weight on
the fault paths of `X` is locally bounded with the rates `ρ ≥ 0`, the weight of the images of the
fault paths under `f : X → Y` is locally bounded with the rate `∏ (1 + ρ a) - 1` over the fibre
of every location. -/
theorem isLocallyBounded_image_rate (f : X → Y) {W : Finset X → E} {ρ : X → ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (fun Ω : Finset Y => ∑ Φ with Φ.image f = Ω, W Φ)
      fun b => (∏ a with f a = b, (1 + ρ a)) - 1 := by
  have _ := hρ
  exact NonMarkovianLevel.isLocallyBounded_levelWeight (bad := fun Φ : Finset X => Φ.image f)
      (AddMonoidHom.id E) (fun _ => le_rfl) fun S => by
        simpa using norm_sum_subset_image_le_rate f hW S ∅ (by simp)

end Image

universe u

-- SKEL unit=g15.univ_rates size=L route=image under wattr with card_fibre_nextW_le, then jbad
/-- **Lemma 15.7 for one level of the scheduled tower with magic states.** There are constants
`a, b ≥ 1` such that, in every tower, if the fault-path operators of the level `n + 1` are
locally bounded with the rate `c` at the ordinary locations and `ω` at the first locations on
the register qubits, with `a c ≤ 1`, the operators grouped at the level `n` are locally bounded
with the rates `a c²` and `(1 + ω) (1 + b c) - 1`. -/
theorem exists_rates_nextW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → a * c ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω) →
      IsLocallyBounded
        (fun Ω : Finset (jlevelW M n).B.L =>
          ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
        (rate2 (jlevelW M n) (a * c ^ 2) ((1 + ω) * (1 + b * c) - 1)) := by
  sorry

-- SKEL unit=g15.univ_rates size=L route=induction on n with exists_rates_nextW, image at level 0
/-- **Lemma 15.7 for the scheduled tower with magic states, concatenated.** There are constants
`a, b ≥ 1` such that, in every tower with `N` locations at the level `0` with its waits, if the
fault-path operators of the level `n` are locally bounded with the rates `c` and `ω ≤ 1`,
`a c ≤ 1` and `N (a c) ^ (2 ^ n) ≤ 1`, the operators grouped by their bad set in the circuit
are locally bounded with the rate `N (a c) ^ (2 ^ n)` at the ordinary locations and
`b (ω + c + N (a c) ^ (2 ^ n))` at the first locations on the register qubits. -/
theorem exists_rates_jpushW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → ω ≤ 1 → a * c ≤ 1 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlevel M 0) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n)
          (b * (ω + c + (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n))) := by
  sorry

end QHam
