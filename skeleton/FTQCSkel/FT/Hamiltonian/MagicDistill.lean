/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.MagicRates

/-!
# The fault paths of the level `0` with distillation factories

At the level `0` of the tower of a circuit whose magic states come from `r` rounds of 15-to-1
distillation (`DistillTower.comp`), a fault path is harmless unless it contains a malignant set
(`DistillTower.malSet`): a location other than an input wait of a raw magic state, or a
malignant set of leaves of a factory. A set of leaves of an `r`-round factory is malignant when
at least two of its fifteen sub-factories have a malignant set; hence, for fault-path operators
locally bounded with the rate `ω` at the leaves, the malignant part of a factory has amplitude
at most `malCost r ω`, where `malCost 0 ω = ω` and
`malCost (j + 1) ω = 105 (malCost j ω) ^ 2 (1 + malCost j ω) ^ 13`: doubly exponentially small
in `r` when `210 ω ≤ 1`.

## Main definitions

* `QHam.malCost`: the amplitude of the malignant sets of leaves of an `r`-round factory.

## Main statements

* `QHam.malCost_le`: `malCost r ω ≤ (210 ω) ^ (2 ^ r) / 210`.
* `QHam.hasRepW_mal`: the amplitude representation of the malignant indicator of a factory.
* `QHam.norm_sum_malSet_le`: the fault paths of the level `0` that contain a malignant set have
  total norm at most `(1 + c) ^ |locations| (1 + malCost r ω) ^ |magic qubits| - 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.4-13.5 (magic-state distillation, concatenated) and Section 15.8.2, Lemma 15.6
(p. 309).
-/

open Matrix Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj DistillTower AmplitudeRep

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- **The amplitude of the malignant sets of leaves of an `r`-round factory** at the leaf rate
`ω`: at least two of fifteen sub-factories are malignant. -/
noncomputable def malCost : ℕ → ℝ → ℝ
  | 0, ω => ω
  | j + 1, ω => 105 * malCost j ω ^ 2 * (1 + malCost j ω) ^ 13

/-- The amplitude of the malignant sets is nonnegative. -/
theorem malCost_nonneg : ∀ (r : ℕ) {ω : ℝ}, 0 ≤ ω → 0 ≤ malCost r ω
  | 0, _, hω => hω
  | r + 1, _, hω => by
    have := malCost_nonneg r hω
    simp only [malCost]
    positivity

/-- The amplitude of the malignant sets is monotone in the leaf rate. -/
theorem malCost_mono : ∀ (r : ℕ) {ω ω' : ℝ}, 0 ≤ ω → ω ≤ ω' → malCost r ω ≤ malCost r ω'
  | 0, _, _, _, h => h
  | r + 1, _, _, hω, h => by
    have h0 := malCost_nonneg r hω
    have h1 := malCost_mono r hω h
    simp only [malCost]
    gcongr

/-- **The amplitude of the malignant sets decreases doubly exponentially** with the number of
rounds: `malCost r ω ≤ (210 ω) ^ (2 ^ r) / 210` when `210 ω ≤ 1`. -/
theorem malCost_le : ∀ (r : ℕ) {ω : ℝ}, 0 ≤ ω → 210 * ω ≤ 1 →
    malCost r ω ≤ (210 * ω) ^ (2 ^ r) / 210
  | 0, ω, _, _ => by simp [malCost]
  | r + 1, ω, hω, h => by
    have h0 := malCost_nonneg r hω
    have ih := malCost_le r hω h
    have hp : (210 * ω) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by positivity) h
    have hx : malCost r ω ≤ 1 / 210 := ih.trans (by linarith)
    have h13 : (1 + malCost r ω) ^ 13 ≤ 2 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : 1 + malCost r ω ≤ 1 + 1 / 210) 13).trans
        (by norm_num)
    calc malCost (r + 1) ω = 105 * malCost r ω ^ 2 * (1 + malCost r ω) ^ 13 := rfl
      _ ≤ 105 * malCost r ω ^ 2 * 2 := by gcongr
      _ ≤ 210 * ((210 * ω) ^ (2 ^ r) / 210) ^ 2 := by nlinarith [pow_le_pow_left₀ h0 ih 2]
      _ = (210 * ω) ^ (2 ^ (r + 1)) / 210 := by rw [pow_succ 2, pow_mul]; ring

/-- The number of magic inputs of the distillation gadget. -/
theorem card_Q15 : Fintype.card Q15 = 15 := by
  rw [← Fintype.card_congr DistillCircuit.ptE, Fintype.card_fin]

/-- **The malignant sets of one more round, read on a fault path**: a fault path contains the
image of a malignant set of the next round iff at least two of the fifteen copies have a
malignant set of the previous round whose image it contains. -/
theorem exists_stepMal_iff (F : Fac) {Loc : Type} [DecidableEq Loc] (emb : Q15 × F.Lv ↪ Loc)
    (Φ : Finset Loc) :
    (∃ S ∈ stepMal F, S.map emb ⊆ Φ) ↔
      2 ≤ #{p : Q15 | ∃ S ∈ F.mal, S.map ((pe p).trans emb) ⊆ Φ} := by
  have hmap : ∀ (p : Q15) (S : Finset F.Lv), (S.map (pe p)).map emb = S.map ((pe p).trans emb) :=
    fun p S => map_map _ _ _
  constructor
  · rintro ⟨S, hS, hΦ⟩
    simp only [stepMal, mem_biUnion, mem_image, mem_product] at hS
    obtain ⟨pp, hpp, ⟨S1, S2⟩, ⟨h1, h2⟩, rfl⟩ := hS
    have hne : pp.1 ≠ pp.2 := fun e => by
      simp only [pairsQ, mem_filter, mem_univ, true_and, e] at hpp
      exact lt_irrefl _ hpp
    rw [map_union, union_subset_iff, hmap, hmap] at hΦ
    refine one_lt_card.mpr ⟨pp.1, ?_, pp.2, ?_, hne⟩
    · exact mem_filter.mpr ⟨mem_univ _, S1, h1, hΦ.1⟩
    · exact mem_filter.mpr ⟨mem_univ _, S2, h2, hΦ.2⟩
  · intro h
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp h
    obtain ⟨-, S1, h1, hΦ1⟩ := mem_filter.mp hp
    obtain ⟨-, S2, h2, hΦ2⟩ := mem_filter.mp hq
    rcases lt_or_gt_of_ne (fun e => hpq (idx_injective e)) with hlt | hlt
    · refine ⟨S1.map (pe p) ∪ S2.map (pe q), ?_, ?_⟩
      · exact mem_biUnion.mpr ⟨(p, q), mem_filter.mpr ⟨mem_univ _, hlt⟩,
          mem_image.mpr ⟨(S1, S2), mem_product.mpr ⟨h1, h2⟩, rfl⟩⟩
      · rw [map_union, union_subset_iff, hmap, hmap]
        exact ⟨hΦ1, hΦ2⟩
    · refine ⟨S2.map (pe q) ∪ S1.map (pe p), ?_, ?_⟩
      · exact mem_biUnion.mpr ⟨(q, p), mem_filter.mpr ⟨mem_univ _, hlt⟩,
          mem_image.mpr ⟨(S2, S1), mem_product.mpr ⟨h2, h1⟩, rfl⟩⟩
      · rw [map_union, union_subset_iff, hmap, hmap]
        exact ⟨hΦ2, hΦ1⟩

/-- **The malignant indicator of a factory has a representation of cost `malCost r ω`.** For
leaves embedded in a set of locations with rates at most `ω` on the leaves, the indicator that a
fault path contains a malignant set of leaves of the `r`-round factory has an amplitude
representation supported on the leaves of cost `malCost r ω`. -/
theorem hasRepW_mal : ∀ (r : ℕ) {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    (emb : (Fac.depth r).Lv ↪ Loc) {ρ : Loc → ℝ} {ω : ℝ}, (∀ l, 0 ≤ ρ l) →
    (∀ x, ρ (emb x) ≤ ω) →
    HasRepW ρ (univ.map emb)
      (fun Φ => if ∃ S ∈ (Fac.depth r).mal, S.map emb ⊆ Φ then 1 else 0) (malCost r ω)
  | 0, Loc, _, _, emb, ρ, ω, hρ0, hρ => by
    refine ((hasRepW_mem ρ (emb ())).congr fun Φ => ?_).mono
      (singleton_subset_iff.mpr (mem_map_of_mem _ (mem_univ _))) (hρ ())
    have key : (∃ S ∈ (Fac.depth 0).mal, S.map emb ⊆ Φ) ↔ emb () ∈ Φ := by
      change (∃ S ∈ ({{()}} : Finset (Finset Unit)), S.map emb ⊆ Φ) ↔ _
      simp only [mem_singleton, exists_eq_left]
      refine ⟨fun h => h (mem_map_of_mem emb (mem_singleton_self _)), fun h x hx => ?_⟩
      obtain ⟨u, -, rfl⟩ := mem_map.mp hx
      exact h
    simp only [key]
  | r + 1, Loc, _, _, emb, ρ, ω, hρ0, hρ => by
    let F := Fac.depth r
    let e : Q15 × F.Lv ↪ Loc := emb
    have ih : ∀ p : Q15, HasRepW ρ (univ.map ((pe p).trans e))
        (fun Φ => if ∃ S ∈ F.mal, S.map ((pe p).trans e) ⊆ Φ then 1 else 0) (malCost r ω) :=
      fun p => hasRepW_mal r ((pe p).trans e) hρ0 fun x => hρ (p, x)
    have h0 := (ih (DistillCircuit.ptE 0)).cost_nonneg hρ0
    have h2 := hasRepW_two_le (univ : Finset Q15) h0 (fun p _ => ih p)
      (fun p _ Φ => by split_ifs <;> simp) ?_ hρ0
    · refine (h2.congr fun Φ => ?_).mono ?_ (le_of_eq ?_)
      · have key : (∃ S ∈ (Fac.depth (r + 1)).mal, S.map emb ⊆ Φ) ↔
            2 ≤ #{p : Q15 | ∃ S ∈ F.mal, S.map ((pe p).trans e) ⊆ Φ} :=
          exists_stepMal_iff F e Φ
        simp only [key]
        congr 3
        ext p
        simp
      · intro l hl
        obtain ⟨p, -, hl⟩ := mem_biUnion.mp hl
        obtain ⟨x, -, rfl⟩ := mem_map.mp hl
        exact mem_map.mpr ⟨(p, x), mem_univ _, rfl⟩
      · rw [card_univ, card_Q15]
        simp only [malCost, Nat.choose_two_right]
        norm_num
    · intro p _ q _ hpq
      refine disjoint_left.mpr fun l hl hl' => ?_
      obtain ⟨x, -, rfl⟩ := mem_map.mp hl
      obtain ⟨y, -, hy⟩ := mem_map.mp hl'
      exact hpq (congrArg Prod.fst (e.injective hy)).symm

section Level0

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

-- SKEL unit=g15.magic_distill size=M route=hasRepW_one_sub_prod over locations and magic qubits
/-- **The malignant fault paths of the level `0` with distillation factories.** If the
fault-path operators of the level `0` are locally bounded with the rate `ω` at the input waits
of the raw magic states and `c` at the other locations, the fault paths that contain a malignant
set have total norm at most `(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, `N` the number of locations
of the composite of the circuit and its factories and `K` the number of magic qubits. -/
theorem norm_sum_malSet_le (r : ℕ) {W₀ : Finset (compW A M (Fac.depth r)).C.L → E} {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hW : IsLocallyBounded W₀ (rate2 (jlevel (compMagic A M (Fac.depth r)) 0) c ω)) :
    ‖∑ Φ with ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ, W₀ Φ‖ ≤
      (1 + c) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
        (1 + malCost r ω) ^ Fintype.card Rm - 1 := by
  sorry

end Level0

end QHam
