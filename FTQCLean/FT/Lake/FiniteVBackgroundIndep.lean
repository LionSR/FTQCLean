/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteVBackground
import FTQCLean.FT.Lake.GacsM
import FTQCLean.FT.Lake.BackgroundIndep

/-!
# The background at finite speed, with independent faults

The finite-`v` analogue of `LakeInf.background_decoded` (`FTQCLean.FT.Lake.BackgroundIndep`). The
deterministic input is `LakeFin.iterate_eq_empty_of_islandsV'` (`FiniteVBackground`), which needs
erosion as the explicit hypothesis `LakeFin.ErosionV` (Lake, arXiv:2506.03266 v4, Cor. 4.6, in
1D). The island construction is `LakeInf.GacsM`, the Gács hierarchy with isolation `μ Q^k`, where
`μ = LakeFin.μV v C C₀`.

Not proved here: `ErosionV` itself. Every theorem below that uses it takes it as a hypothesis, and
that hypothesis is false as stated (`LakeFin.not_erosionV`, for uncapped messages and the original
feedback rule), so those theorems are vacuous; see `docs/research/lake_erosion_stale.md`.
-/

open Finset

namespace LakeFin

open LakeInf

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- A run from no messages is `runFrom` the state with zero messages. -/
theorem run_eq_runFrom (v : ℕ) (E : Finset ℤ) (t : ℕ) :
    run v E t = runFrom v ⟨E, fun _ => 0, fun _ => 0⟩ t := by
  unfold run runFrom; rfl


/-- The union bound, with the decidability instances unified from the goal, not synthesized. -/
theorem sum_filter_exists_le' {α β : Type*} [Fintype β] (w : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (s : Finset α) (A : α → β → Prop) {_ : ∀ a, DecidablePred (A a)}
    {_ : DecidablePred fun b => ∃ a ∈ s, A a b} :
    ∑ b with (∃ a ∈ s, A a b), w b ≤ ∑ a ∈ s, ∑ b with A a b, w b :=
  sum_filter_exists_le w hw s A

/-- The union bound over witness sets, for any event forcing a survivor at level `K + 1`. -/
theorem sum_bad_le (f : Loc ↪ ℤ) {Q μ : ℕ} (hQ2 : 2 * μ + 3 ≤ Q) {q : Loc → ℝ} {p : ℝ}
    (hq0 : ∀ l, 0 ≤ q l) (hqp : ∀ l, q l ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ)
    (Bad : Finset Loc → Prop) [DecidablePred Bad]
    (hmono : ∀ Φ : Finset Loc, Bad Φ →
      ∃ l ∈ (univ : Finset Loc), ∃ S ∈ GacsM.Trees Q μ (K + 1) (f l), S ⊆ Φ.map f) :
    ∑ Φ with Bad Φ, faultWeight q Φ ≤
      Fintype.card Loc * ((2 * μ + 3) * Q * p) ^ (2 ^ (K + 1)) := by
  have hQ0 : 1 ≤ Q := by omega
  have hw : ∀ Φ, 0 ≤ faultWeight q Φ :=
    faultWeight_nonneg hq0 fun l => (hqp l).trans hp1
  calc ∑ Φ with Bad Φ, faultWeight q Φ
      ≤ ∑ Φ with (∃ l ∈ (univ : Finset Loc), ∃ S ∈ GacsM.Trees Q μ (K + 1) (f l),
          S ⊆ Φ.map f), faultWeight q Φ :=
        sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun Φ _ h => hmono Φ h)
          (fun Φ _ _ => hw Φ)
    _ ≤ ∑ l ∈ (univ : Finset Loc), ∑ Φ with (∃ S ∈ GacsM.Trees Q μ (K + 1) (f l),
          S ⊆ Φ.map f), faultWeight q Φ :=
          sum_filter_exists_le' _ hw _ _
    _ ≤ ∑ l ∈ (univ : Finset Loc), ∑ S ∈ GacsM.Trees Q μ (K + 1) (f l),
          ∑ Φ with S ⊆ Φ.map f, faultWeight q Φ :=
        sum_le_sum fun l _ => sum_filter_exists_le' _ hw _ _
    _ ≤ ∑ l ∈ (univ : Finset Loc), ∑ _S ∈ GacsM.Trees Q μ (K + 1) (f l), p ^ (2 ^ (K + 1)) := by
        refine sum_le_sum fun l _ => sum_le_sum fun S hS => ?_
        rw [← (GacsM.tree_props hQ2 hS).2]
        exact sum_faultWeight_subset_map_le f hq0 hqp hp0 S
    _ ≤ ∑ _l ∈ (univ : Finset Loc),
          (((2 * μ + 3) * Q : ℕ) : ℝ) ^ (2 ^ (K + 1)) * p ^ (2 ^ (K + 1)) := by
        refine sum_le_sum fun l _ => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := (GacsM.card_trees_le (μ := μ) hQ0 (K + 1) (f l)).trans
          (GacsM.NN_le (μ := μ) hQ0 (K + 1))
        exact_mod_cast this
    _ = Fintype.card Loc * ((2 * μ + 3) * Q * p) ^ (2 ^ (K + 1)) := by
        rw [sum_const, nsmul_eq_mul, card_univ, mul_pow]
        push_cast
        ring

open Classical in
/-- **Background decoded alone at speed `v`, given erosion.** Let erosion hold at speed `v` with
constants `C, C₀` (`LakeFin.ErosionV`, Lake's Cor. 4.6 in 1D), `μ = μV v C C₀`,
`Q ≥ max (2C + 2) (2μ + 3)` and `T = 2 · BV C C₀ · Q^K`. Every location `l` is faulty independently
with probability `q l ≤ p` and then carries an error on the edge `f l`. Except with probability at
most `|Loc| ((2μ + 3) Q p)^(2^(K+1))`, the decoder at speed `v`, run from no messages, has two
properties: no anyon is left at time `T`, and at every time `t ≤ T` every anyon has another within
`2 T + 1`. -/
theorem background_decodedV (f : Loc ↪ ℤ) {v C C₀ Q : ℕ} (hE : ErosionV v C C₀)
    (hQ1 : 2 * C + 2 ≤ Q) (hQ2 : 2 * μV v C C₀ + 3 ≤ Q) {q : Loc → ℝ} {p : ℝ}
    (hq0 : ∀ l, 0 ≤ q l) (hqp : ∀ l, q l ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    ∑ Φ with ¬ ((∀ t ≤ 2 * BV C C₀ * Q ^ K, HasPartner (run v (Φ.map f) t).E
          (2 * (2 * BV C C₀ * Q ^ K : ℕ) + 1)) ∧
        anyons (run v (Φ.map f) (2 * BV C C₀ * Q ^ K)).E = ∅), faultWeight q Φ ≤
      Fintype.card Loc * ((2 * μV v C C₀ + 3) * Q * p) ^ (2 ^ (K + 1)) := by
  set μ := μV v C C₀
  set T := 2 * BV C C₀ * Q ^ K
  have hQ0 : 1 ≤ Q := by omega
  have hmono : ∀ Φ : Finset Loc, ¬ ((∀ t ≤ T, HasPartner (run v (Φ.map f) t).E (2 * (T : ℕ) + 1))
      ∧ anyons (run v (Φ.map f) T).E = ∅) →
      ∃ l ∈ (univ : Finset Loc), ∃ S ∈ GacsM.Trees Q μ (K + 1) (f l), S ⊆ Φ.map f := by
    intro Φ hbad
    by_contra hno
    have hR : GacsM.R Q μ (Φ.map f) (K + 1) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hxE : x ∈ Φ.map f := GacsM.R_antitone _ (Nat.zero_le _) hx
      obtain ⟨l, -, rfl⟩ := mem_map.1 hxE
      exact hno ⟨l, mem_univ _, GacsM.exists_tree hQ0 hx⟩
    have hdec : (run v (Φ.map f) T).E = ∅ := by
      rw [run_eq_runFrom]
      exact iterate_eq_empty_of_islandsV' hE hQ1
        (GacsM.islands hQ0 (Φ.map f)) (GacsM.levels hR) (GacsM.cover hR) le_rfl
    have hdec' : anyons (run v (Φ.map f) T).E = ∅ := by rw [hdec, anyons_empty]
    refine hbad ⟨fun t ht x hx => ?_, hdec'⟩
    obtain ⟨y, hy, hyx, hxy⟩ := (localRule_run v (Φ.map f)).hasPartner hdec' ht x hx
    refine ⟨y, hy, hyx, hxy.trans ?_⟩
    have : ((T - t : ℕ) : ℤ) ≤ T := by exact_mod_cast Nat.sub_le T t
    omega
  exact @sum_bad_le _ _ _ f Q μ hQ2 q p hq0 hqp hp0 hp1 K _ _ hmono

end LakeFin
