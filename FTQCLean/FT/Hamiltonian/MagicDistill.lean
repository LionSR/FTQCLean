/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicRates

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

/-- **At least one of several `{0, 1}`-valued events**: `1 - ∏ (1 - G i)` is the indicator
that some `G i` is `1`. -/
theorem one_sub_prod_one_sub_eq_ite {ι : Type*} [Fintype ι] (G : ι → ℝ)
    (hG : ∀ i, G i = 0 ∨ G i = 1) [Decidable (∃ i, G i = 1)] :
    1 - ∏ i, (1 - G i) = if ∃ i, G i = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by rw [hi, sub_self]), sub_zero]
  · push Not at h
    rw [prod_eq_one fun i _ => by rw [(hG i).resolve_right (h i), sub_zero], sub_self]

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
  set F := Fac.depth r
  let ρ : (compW A M F).C.L → ℝ := rate2 (jlevel (compMagic A M F) 0) c ω
  have hρl : ∀ y, ρ (Sum.inl y) = ω := fun y => by
    simp only [ρ, rate2]
    exact ite_eq_left ⟨y, rfl⟩
  have hρr : ∀ l, ρ (Sum.inr l) = c := fun l => by
    simp only [ρ, rate2]
    refine ite_eq_right ?_
    rintro ⟨k, hk⟩
    exact Sum.inl_ne_inr hk
  have hρ0 : ∀ l, 0 ≤ ρ l := by
    rintro (y | l)
    · rw [hρl]; exact hω
    · rw [hρr]; exact hc
  let embk : Rm → F.Lv ↪ (compW A M F).C.L := fun k =>
    ⟨fun x => (Sum.inl (k, x) : (compW A M F).C.L), fun _ _ h =>
      (Prod.mk.inj (Sum.inl_injective h)).2⟩
  let inr' : (comp A M F).C.L → (compW A M F).C.L := Sum.inr
  let ι := (comp A M F).C.L ⊕ Rm
  let Cs : ι → Finset (compW A M F).C.L :=
    Sum.elim (fun l : (comp A M F).C.L => {inr' l})
      fun k => univ.map (embk k)
  let Gs : ι → Finset (compW A M F).C.L → ℝ :=
    Sum.elim (fun (l : (comp A M F).C.L) (Φ : Finset (compW A M F).C.L) =>
      if inr' l ∈ Φ then 1 else 0)
      fun k (Φ : Finset (compW A M F).C.L) => if ∃ S ∈ F.mal, S.map (embk k) ⊆ Φ then 1 else 0
  let κs : ι → ℝ := Sum.elim (fun _ => c) fun _ => malCost r ω
  have hrep : ∀ i ∈ (univ : Finset ι), HasRepW ρ (Cs i) (Gs i) (κs i) := by
    rintro (l | k) -
    · have h1 := hasRepW_mem ρ (inr' l)
      rwa [show ρ (inr' l) = c from hρr l] at h1
    · exact hasRepW_mal r (embk k) hρ0 fun x => (hρl (k, x)).le
  have hdis : ((univ : Finset ι) : Set ι).PairwiseDisjoint Cs := by
    rintro (l | k) - (l' | k') - hne <;> refine disjoint_left.mpr fun a ha ha' => ?_ <;>
      simp only [Cs, Sum.elim_inl, Sum.elim_inr, mem_singleton, mem_map, mem_univ,
        true_and] at ha ha'
    · exact hne (by rw [← Sum.inr_injective (ha.symm.trans ha')])
    · obtain ⟨x, hx⟩ := ha'
      exact Sum.inl_ne_inr (hx.trans ha)
    · obtain ⟨x, hx⟩ := ha
      exact Sum.inl_ne_inr (hx.trans ha')
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, hy⟩ := ha'
      exact hne (by rw [(Prod.mk.inj (Sum.inl_injective hy)).1])
  have h := hasRepW_one_sub_prod univ hrep hdis hρ0
  have hval : ∀ i Φ, Gs i Φ = 0 ∨ Gs i Φ = 1 := by
    rintro (l | k) Φ <;> simp only [Gs, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  have hG : ∀ Φ, (1 - ∏ i ∈ univ, (1 - Gs i Φ)) =
      if ∃ S ∈ malSet A M F, S ⊆ Φ then 1 else 0 := by
    intro Φ
    rw [one_sub_prod_one_sub_eq_ite _ fun i => hval i Φ]
    refine if_congr ?_ rfl rfl
    simp only [malSet, mem_union, mem_image, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨l | k, hi⟩
      · refine ⟨{Sum.inr l}, Or.inl ⟨l, rfl⟩, ?_⟩
        simp only [Gs, Sum.elim_inl, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hi
        exact singleton_subset_iff.mpr hi
      · simp only [Gs, Sum.elim_inr, ite_eq_left_iff, zero_ne_one, imp_false,
          not_not] at hi
        obtain ⟨S, hS, hΦ⟩ := hi
        exact ⟨S.map (embk k), Or.inr ⟨k, S, hS, rfl⟩, hΦ⟩
    · rintro ⟨S, ⟨l, rfl⟩ | ⟨k, S', hS', rfl⟩, hΦ⟩
      · exact ⟨Sum.inl l, ite_eq_left (singleton_subset_iff.mp hΦ)⟩
      · exact ⟨Sum.inr k, by simpa [Gs] using ⟨S', hS', hΦ⟩⟩
  have hcost : ∏ i ∈ (univ : Finset ι), (1 + κs i) - 1 =
      (1 + c) ^ Fintype.card (comp A M F).C.L * (1 + malCost r ω) ^ Fintype.card Rm - 1 := by
    rw [Fintype.prod_sum_type]
    simp [κs, prod_const, card_univ]
  have key := norm_sum_smul_le_of_hasRepW hW ((h.congr hG).mono (subset_univ _) hcost.le)
  convert key using 2
  rw [sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  split_ifs <;> simp

end Level0

end QHam
