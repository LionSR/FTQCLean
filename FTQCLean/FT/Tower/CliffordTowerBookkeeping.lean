/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QuantumTowerBookkeeping
import FTQCLean.FT.Tower.MagicTower

/-!
# Bookkeeping for the Clifford, adaptive and magic towers

`FTQCLean.FT.Tower.QuantumTowerBookkeeping` draws from the Born-rule CSS tower `CSSTower.towerQ`
the consequences that the book states alongside Theorem 10.4: the polylogarithmic overhead, the
threshold surface of Section 10.3, and the threshold of eq. (14.61) with a refined count of
malignant pairs. This file proves the same statements for the three towers that go beyond CSS
circuits:

* the **Clifford tower** `STower.towerS` (`FTQCLean.FT.Tower.PhaseThreshold`: preparations,
  `CNOT`, Hadamard and phase gates, waits, measurements);
* the **adaptive tower** `ATower.level` (`FTQCLean.FT.Tower.AdaptiveThreshold`: Hadamard and
  phase gates chosen by classical feed-forward on the decoded logical record);
* the **magic tower** `MTower.ilevel` (`FTQCLean.FT.Tower.MagicTower`: Clifford + `T` by injection
  of magic states, the magic states entering as a noiseless input encoded `l` times).

## Main statements

1. **The refined malignant family for all three towers** (`STower.refineLR`,
   `STower.levelReductionSR`, `ATower.levelReductionAR`, `MTower.ilevelReductionR`): the level
   reductions of the three towers have the bad locations of Procedure 14.1 of the Steane tower,
   so the family `CSSTower.refinedPairs` of `CSSTower.exists_disjoint_witness_refined` (pairs of
   locations of an exRec not both in the EC gadget of one output link) is a family of witnesses
   for them, with at most `295425` pairs per location. Each tower therefore tolerates every rate
   below `1 / 295425` (`STower.towerS_born_toleratesRate_refined`,
   `ATower.adaptive_toleratesRate_refined`, `MTower.magic_toleratesRate_refined`), stated with
   the threshold of eq. (14.61) for `M_2 = 295425`, and the accuracy of level `l` is
   `T (295425 p) ^ (2 ^ l) / 295425` (`STower.towerS_born_statDist_le_refined`,
   `ATower.adaptive_statDist_le_refined`, `MTower.magic_statDist_le_refined`).
2. **Theorem 10.4 with its overhead** (`exists_level_statDist_le_and_card_le_pow_nine`,
   `STower.towerS_born_exists_level_card_le_pow_nine`,
   `ATower.adaptive_exists_level_card_le_pow_nine`,
   `MTower.magic_exists_level_card_le_pow_nine`): for `0 < p < 1 / 295425` and `ε > 0`, some level
   of each tower is `ε`-accurate under every adversarial local stochastic Pauli noise of rate `p`
   and has at most `450 x ^ 9 T` locations,
   `x = max 1 (log (T / (295425 ε)) / log (1 / (295425 p)))`: size `O(T polylog (T / ε))`.
3. **The threshold surface of Section 10.3 for the three towers.** A location of a Clifford circuit
   has a kind (`STower.Circuit.skindAt`): the kind of its operation, a Hadamard or phase gate
   (a flagged wait) being a gate (`STower.promoteKind`). In the adaptive and magic towers a
   location is a gate if it is a Hadamard or phase gate for some logical record
   (`ATower.Level.akindAt`, `MTower.ILevel.mkindAt`). An exRec of each tower has, counted with the
   rates, at most `weightedRate r = 189 r_P + 432 r_G + 90 r_W + 189 r_M`
   (`STower.sum_exRec_promote_le`: the gadget of a Hadamard or phase gate has 7 gates and 83
   waits), so every level maps the profile `r` to the constant profile `w(r) ^ 2 / 2`
   (`STower.towerS_profileReduces`, `ATower.adaptive_profileReduces`,
   `MTower.magic_profileReduces`), and every nonnegative profile with `w(r) < 1 / 450` is
   tolerated (`STower.towerS_born_toleratesProfile`, `ATower.adaptive_toleratesProfile`,
   `MTower.magic_toleratesProfile`). For the Clifford tower: the half-space
   `STower.halfSpace_subset_thresholdRegion_towerS`, the box
   `STower.box_subset_thresholdRegion_towerS`, and a wait rate `1 / 50000` alone is tolerated
   (`STower.toleratesProfile_wait_towerS`), five times the scalar threshold.

## Restrictions

* The noise is adversarial local stochastic **Pauli** noise, fixed in advance or depending on the
  logical record, as in the three towers; CP faults are not covered.
* The magic tower takes its magic states as a noiseless input encoded `l` times
  (`MTower.encIn`); its threshold and overhead do not count a magic state factory.
* The malignant family is still syntactic: the refined pairs are those that Procedure 14.1 with the
  count of Definition 14.4 may use as witnesses; the semantic minimal malignant sets of
  Definition 14.7 are not used here (see `FTQCLean.FT.Tower.CliffordMalignant`).
* As for the CSS tower, the per-kind counts bound the gadget of a location by the largest count of
  each kind over the gadget types.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definition 10.1, Section 10.3, Section 14.3.2, Theorem 14.7 and
eq. (14.61), Section 14.7.6.
-/

open Finset

/-! ### The polylogarithmic overhead for an abstract tower -/

section Overhead

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **Theorem 10.4 with an explicit polylogarithmic overhead, for an abstract tower** (Gottesman,
Theorem 10.4 and Section 14.3.2): if every level reduces the rate `q ≤ p` to `c q ^ 2`, multiplies
the number of locations by at most `450`, and `0 < p < 1 / c`, then for every `ε > 0` some level
is `ε`-accurate under every adversarial local stochastic noise of rate `p` and has at most
`450 x ^ 9 T` locations, `x = max 1 (log (T / (c ε)) / log (1 / (c p)))`. -/
theorem exists_level_statDist_le_and_card_le_pow_nine [∀ k, Fintype (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp : p < 1 / c)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2))
    (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ 450 * Fintype.card (Loc k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out (N 0).ideal
        ≤ ε) ∧
      (Fintype.card (Loc l) : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p))) ^ 9 *
          Fintype.card (Loc 0) := by
  obtain ⟨l, h1, h2⟩ := exists_level_totalVariationDistance_le_and_card_le N hc hp0 hp hred (B :=
      450)
    (by norm_num) hB hε
  refine ⟨l, h1, h2.trans ?_⟩
  set x := max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)))
  have hx : 1 ≤ x := le_max_left _ _
  have hpow : x ^ Real.logb 2 ((450 : ℕ) : ℝ) ≤ x ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    have := CSSTower.logb_two_450_le_nine
    push_cast
    exact_mod_cast this
  push_cast at hpow ⊢
  gcongr

end Overhead

namespace STower

open CSSTower HTower

/-! ### The refined malignant family for any level reduction with the Steane bad locations -/

section Refine

variable {Out Out' : Type} [Fintype Out] {D : CSSTower.Circuit Out'}
  {N₁ : NoisyCircuit (Site D.prog) Out} {N₀ : NoisyCircuit D.L Out}

/-- **The refined malignant family for a level reduction whose bad locations are those of the
Steane tower**: the same simulation, with the malignant pairs of `CSSTower.refinedPairs` (pairs of
locations of an exRec not both in the EC gadget of one output link), which are witnesses for the
bad locations of Procedure 14.1 (`CSSTower.exists_disjoint_witness_refined`). -/
noncomputable def refineLR (R : LevelReduction N₁ N₀) (hR : ∀ Φ, R.bad Φ = badX D.nodup Φ) :
    LevelReduction N₁ N₀ where
  bad := R.bad
  malignant := refinedPairs D
  sim := R.sim
  exists_disjoint_witness Φ := by
    rw [hR]
    exact exists_disjoint_witness_refined D Φ

theorem refineLR_malignant (R : LevelReduction N₁ N₀) (hR : ∀ Φ, R.bad Φ = badX D.nodup Φ) :
    (refineLR R hR).malignant = refinedPairs D := rfl

theorem card_two_of_mem_refineLR (R : LevelReduction N₁ N₀) (hR : ∀ Φ, R.bad Φ = badX D.nodup Φ)
    {j : D.L} {S : Finset (Site D.prog)} (hS : S ∈ (refineLR R hR).malignant j) : #S = 2 :=
  (mem_powersetCard.mp (mem_refinedPairs.mp hS).1).2

/-- The enumerator of the refined family is at most `295425 q ^ 2`. -/
theorem enumerator_refineLR_le (R : LevelReduction N₁ N₀) (hR : ∀ Φ, R.bad Φ = badX D.nodup Φ)
    (j : D.L) (q : ℝ) : (refineLR R hR).enumerator j q ≤ 295425 * q ^ 2 := by
  rw [(refineLR R hR).enumerator_eq_card_mul (t := 1)
    fun S hS => card_two_of_mem_refineLR R hR hS]
  have h : (#(refinedPairs D j) : ℝ) ≤ 295425 := by
    exact_mod_cast card_refinedPairs_le D j
  change (#(refinedPairs D j) : ℝ) * q ^ 2 ≤ _
  gcongr

theorem levelReduces_refineLR {I : Type} [Fintype I] (R : LevelReduction N₁ N₀)
    (hR : ∀ Φ, R.bad Φ = badX D.nodup Φ) (q : ℝ) :
    LevelReduces I N₁ N₀ q (295425 * q ^ 2) :=
  (refineLR R hR).levelReduces fun j => enumerator_refineLR_le R hR j q

end Refine

/-! ### Kinds of locations of Clifford circuits -/

section Kind

/-- **The kind of a possibly flagged location**: a wait flagged as a Hadamard or phase gate is a
gate (Gottesman, Definition 10.1); the other kinds are unchanged. -/
def promoteKind : Bool → LocKind → LocKind
  | true, .wait => .gate
  | _, κ => κ

@[simp]
theorem promoteKind_false (κ : LocKind) : promoteKind false κ = κ := by
  cases κ <;> rfl

/-- The gate flags of the gadget of a location: its transversal locations, if `b`. -/
def gadFlag (b : Bool) : HLoc → Bool
  | Sum.inr (false, _) => b
  | _ => false

@[simp]
theorem gadFlag_false (h : HLoc) : gadFlag false h = false := by
  rcases h with p | ⟨_ | _, i⟩ <;> rfl

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem ftHad_gad (P : List (L × Op Q)) (g : L → Bool) (l : L) (h : HLoc) :
    ftHad P g (Sum.inr ⟨l, h⟩) = gadFlag (isHAt P g l) h := by
  rcases h with p | ⟨_ | _, i⟩ <;> rfl

theorem ftHad_ec (P : List (L × Op Q)) (g : L → Bool) (k : Lnk P) (a : Bool × HLoc) :
    ftHad P g (Sum.inl (k, a)) = false := rfl

open scoped Classical in
/-- **The flags of `FT(C)` commute with an existential over the flags**: a site of `FT(C)` is
flagged for some choice of the flags iff it is flagged for the flags "flagged for some choice". -/
theorem ftHad_exists {α : Type*} (P : List (L × Op Q)) (f : α → L → Bool) (s : Site P) :
    decide (∃ a, ftHad P (f a) s = true) = ftHad P (fun l => decide (∃ a, f a l = true)) s := by
  rcases s with ⟨k, a⟩ | ⟨l, (p | ⟨_ | _, i⟩)⟩
  · simp [ftHad]
  · simp [ftHad]
  · simp only [ftHad, isHAt]
    rcases Bool.eq_false_or_eq_true (P.any fun x => decide (x.1 = l) && opWait x.2) with h | h <;>
      simp [h]
  · simp [ftHad]

/-- The gadget of a location of kind `κ`, its transversal locations being gates if `b` (only for
waits), has, counted with the rates, at most 21 preparations, 48 gates, 90 waits and 21
measurements. -/
theorem sum_gad_promote_le {r : LocKind → ℝ} (hr : 0 ≤ r) (κ : LocKind) (b : Bool)
    (hb : b = true → κ = .wait) :
    ∑ h : HLoc, r (promoteKind (gadFlag b h) (gadKind κ h)) ≤
      21 * r .prep + 48 * r .gate + 90 * r .wait + 21 * r .meas := by
  cases b with
  | false =>
    simp only [gadFlag_false, promoteKind_false]
    exact sum_gadKind_le hr κ
  | true =>
    obtain rfl := hb rfl
    have h1 : 0 ≤ r .prep := hr .prep
    have h2 : 0 ≤ r .gate := hr .gate
    have h3 : 0 ≤ r .wait := hr .wait
    have h4 : 0 ≤ r .meas := hr .meas
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, gadKind, gadFlag, promoteKind]
    linarith

variable {Out : Type}

/-- A flagged location of `D` is a wait. -/
theorem kindAt_of_isHAt (D : CSSTower.Circuit Out) (g : D.L → Bool) {j : D.L}
    (h : isHAt D.prog g j = true) : D.kindAt j = .wait := by
  obtain ⟨⟨j', op⟩, hmem, hj⟩ := List.mem_map.mp (D.complete j)
  simp only at hj
  subst hj
  rw [isHAt_of_mem D.nodup g hmem] at h
  rw [Circuit.kindAt_eq hmem]
  cases op <;> simp_all [opWait, Op.kind]

/-- **The kinds of an exRec of `FT(D)` with flagged gates, counted with the rates**: if the
transversal locations of the gadgets of the flagged waits of `D` are gates, the total rate of the
locations of the exRec of `j` is at most `weightedRate r`; the gadget of a flagged wait has 7 gates
and 83 waits, within the 48 gates and 90 waits allowed for a gadget. -/
theorem sum_exRec_promote_le (o : Bool) (D : CSSTower.Circuit Out) (g : D.L → Bool) (j : D.L)
    {r : LocKind → ℝ} (hr : 0 ≤ r) :
    ∑ x ∈ (wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j (fun _ => false),
      r (promoteKind (ftHad D.prog g x) ((ft o D).kindAt x)) ≤ weightedRate r := by
  classical
  set W := wir D.nodup
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j ∨ W.prod k = j with hK
  set U₁ : Finset (Site D.prog) := (K ×ˢ (univ : Finset (Bool × HLoc))).map
    ⟨fun p => DagExRec.Site.ec p.1 p.2, fun p q h => by
      obtain ⟨h1, h2⟩ := DagExRec.Site.ec_injective2 h
      exact Prod.ext h1 h2⟩
  set U₂ : Finset (Site D.prog) := (univ : Finset HLoc).map
    ⟨DagExRec.Site.gad (Lk := Lnk D.prog) (Le := Bool × HLoc) (Lg := fun _ => HLoc) j,
      DagExRec.Site.gad_injective j⟩
  set f : Site D.prog → ℝ := fun x => r (promoteKind (ftHad D.prog g x) ((ft o D).kindAt x))
  have hf : ∀ x, 0 ≤ f x := fun x => hr _
  have hsub : W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j (fun _ => false) ⊆ U₁ ∪ U₂ := by
    rintro (⟨k, a⟩ | ⟨j', a⟩) hx <;> rw [DagExRec.Wiring.mem_exRec] at hx
    · rw [show (Sum.inl (k, a) : Site D.prog) = DagExRec.Site.ec k a from rfl,
        DagExRec.Wiring.inExRec_ec] at hx
      exact mem_union_left _ (mem_map.mpr ⟨(k, a), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hx.imp_right And.left⟩, mem_univ _⟩, rfl⟩)
    · rw [show (Sum.inr ⟨j', a⟩ : Site D.prog) = DagExRec.Site.gad j' a from rfl,
        DagExRec.Wiring.inExRec_gad] at hx
      subst hx
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  have hU₁ : ∑ x ∈ U₁, f x = #K * (2 * (21 * r .prep + 48 * r .gate + 21 * r .meas)) := by
    rw [sum_map, sum_product]
    have hin : ∀ k : Lnk D.prog, ∑ a : Bool × HLoc, f (DagExRec.Site.ec k a) =
        2 * (21 * r .prep + 48 * r .gate + 21 * r .meas) := by
      intro k
      change ∑ a : Bool × HLoc, r (promoteKind (ftHad D.prog g (Sum.inl (k, a)))
        ((ft o D).kindAt (Sum.inl (k, a)))) = _
      simp_rw [ftHad_ec, promoteKind_false, kindAt_ft_ec]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_hKind]
      ring
    calc _ = ∑ _k ∈ K, 2 * (21 * r .prep + 48 * r .gate + 21 * r .meas) :=
          sum_congr rfl fun k _ => hin k
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hU₂ : ∑ x ∈ U₂, f x ≤ 21 * r .prep + 48 * r .gate + 90 * r .wait + 21 * r .meas := by
    rw [sum_map]
    simp only [Function.Embedding.coeFn_mk, f]
    change ∑ h : HLoc, r (promoteKind (ftHad D.prog g (Sum.inr ⟨j, h⟩))
      ((ft o D).kindAt (Sum.inr ⟨j, h⟩))) ≤ _
    simp_rw [ftHad_gad, kindAt_ft_gad]
    exact sum_gad_promote_le hr _ _ fun h => kindAt_of_isHAt D g h
  have hdeg : #K ≤ 4 := BitTower.deg_wiring_le (nodup_skel' D.nodup) j
  have hdeg' : (#K : ℝ) ≤ 4 := by exact_mod_cast hdeg
  have h0 : 0 ≤ 21 * r .prep + 48 * r .gate + 21 * r .meas := by
    have h1 : 0 ≤ r .prep := hr .prep
    have h2 : 0 ≤ r .gate := hr .gate
    have h4 : 0 ≤ r .meas := hr .meas
    positivity
  calc ∑ x ∈ W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j (fun _ => false), f x
      ≤ ∑ x ∈ U₁ ∪ U₂, f x := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x
    _ ≤ ∑ x ∈ U₁, f x + ∑ x ∈ U₂, f x := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => hf x)
    _ ≤ 4 * (2 * (21 * r .prep + 48 * r .gate + 21 * r .meas)) +
        (21 * r .prep + 48 * r .gate + 90 * r .wait + 21 * r .meas) := by
        rw [hU₁]
        exact add_le_add (mul_le_mul_of_nonneg_right hdeg' (by positivity)) hU₂
    _ = weightedRate r := by unfold weightedRate; ring

/-- The rate after reduction of a location of `D`, for a level reduction whose malignant sets are
the pairs of the exRec of `D` and with flagged gates in `FT(D)`, is at most
`weightedRate r ^ 2 / 2`. -/
theorem sum_pairs_promote_le (o : Bool) (D : CSSTower.Circuit Out) (g : D.L → Bool) (j : D.L)
    {r : LocKind → ℝ} (hr : 0 ≤ r) :
    ∑ S ∈ ((wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        fun _ => false).powersetCard 2,
      ∏ x ∈ S, r (promoteKind (ftHad D.prog g x) ((ft o D).kindAt x)) ≤
      weightedRate r ^ 2 / 2 := by
  refine (sum_powersetCard_two_le_sq _ _).trans ?_
  have h := sum_exRec_promote_le o D g j hr
  have h0 : 0 ≤ ∑ x ∈ (wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      (fun _ => false), r (promoteKind (ftHad D.prog g x) ((ft o D).kindAt x)) :=
    sum_nonneg fun x _ => hr _
  gcongr

/-- **The kind of a location of a Clifford circuit** (Gottesman, Definition 10.1): the kind of its
operation, a Hadamard or phase gate (a flagged wait) being a gate. -/
def Circuit.skindAt (C : Circuit Out) (l : C.L) : LocKind :=
  promoteKind (C.gates l) (C.toHCircuit.toCircuit.kindAt l)

/-- The kinds of the locations of `FT(D)`. -/
theorem skindAt_sft (D : Circuit Out) (s : (sft D).L) :
    (sft D).skindAt s =
      promoteKind (ftHad D.prog D.gates s) ((ft false D.toHCircuit.toCircuit).kindAt s) := by
  have e : (sft D).gates s = ftHad D.prog D.gates s := ftHad_or D.prog D.had D.ph s
  unfold Circuit.skindAt
  rw [e]
  rfl

end Kind

/-! ### The Clifford tower -/

section CliffordTower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Level reduction for Clifford circuits with the refined malignant family.** -/
noncomputable def levelReductionSR (D : Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog) :
    LevelReduction (snoisy (sft D.fixC)) (snoisy D) :=
  refineLR (D := D.fixC.toHCircuit.toCircuit) (levelReductionS D hD) fun _ => rfl

/-- **Every level of the Clifford tower reduces the rate `q` to `295425 q ^ 2`.** -/
theorem towerS_levelReduces (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ)
    (q : ℝ) : LevelReduces I (snoisy (towerS C (k + 1))) (snoisy (towerS C k)) q
      (295425 * q ^ 2) :=
  levelReduces_refineLR (D := (towerS C k).fixC.toHCircuit.toCircuit)
    (levelReductionS (towerS C k) (prepFirstH_towerS C hC k)) (fun _ => rfl) q

/-- **The Clifford tower with the refined count** (Gottesman, Theorem 14.7, `M_2 ≤ 295425`): for
`0 ≤ p ≤ 1 / 295425` and every adversarial local stochastic Pauli noise of rate at most `p` on the
level `l`, the Born-rule outcome distribution is within `T (295425 p) ^ (2 ^ l) / 295425` of the
ideal one. -/
theorem towerS_born_statDist_le_refined (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 295425) (l : ℕ) (ν : AdvNoise (snoisy (towerS C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (snoisy C).ideal ≤ Fintype.card C.L * ((295425 * p) ^ (2 ^ l) /
        295425) :=
  totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (towerS C k).L)
    (fun k => snoisy (towerS C k)) (by norm_num) hp0 hp
    (fun k q _ _ => towerS_levelReduces C hC k q) l ν hν

/-- **Theorem 14.7 with the threshold of eq. (14.61) for the Clifford tower, refined counts**:
every rate below the threshold of (14.61) for `M_2 = 295425` is tolerated. -/
theorem towerS_born_toleratesRate_refined (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 295425) 1 2) :
    ToleratesRate (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k)) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold (Loc := fun k => (towerS C k).L)
    (fun k => snoisy (towerS C k))
    (fun k => levelReductionSR (towerS C k) (prepFirstH_towerS C hC k)) (ι := Unit)
    (fun _ => pairCountsOf 295425) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1) (A := 2)
    le_rfl (fun k L S hS => (card_two_of_mem_refineLR _ _ hS).ge)
    (fun k L => ⟨(), fun q _ => by
      rw [poly_pairCountsOf]
      exact enumerator_refineLR_le (D := (towerS C k).fixC.toHCircuit.toCircuit)
        (levelReductionS _ _) (fun _ => rfl) L q⟩)
    hp0 fun _ => hp

/-- **The refined threshold of the Clifford tower**: every `0 < p < 1 / 295425` is tolerated. -/
theorem towerS_born_toleratesRate_of_lt_refined (C : Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 295425) :
    ToleratesRate (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k)) p :=
  towerS_born_toleratesRate_refined C hC hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **Theorem 10.4 with its overhead, for the Clifford tower** (Gottesman, Theorem 10.4, p. 173):
for `0 < p < 1 / 295425` and `ε > 0`, some level `l` of the tower of a Clifford circuit `C` with
`T` locations has a Born-rule outcome distribution within `ε` of the ideal one under every
adversarial local stochastic Pauli noise of rate `p`, and has at most `450 x ^ 9 T` locations,
`x = max 1 (log (T / (295425 ε)) / log (1 / (295425 p)))`: `O(T polylog (T / ε))`. -/
theorem towerS_born_exists_level_card_le_pow_nine (C : Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 295425) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (snoisy (towerS C l)) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (snoisy C).ideal ≤ ε) ∧
      (Fintype.card (towerS C l).L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card C.L / (295425 * ε)) / Real.log (1 / (295425 * p))) ^ 9 *
          Fintype.card C.L :=
  exists_level_statDist_le_and_card_le_pow_nine (Loc := fun k => (towerS C k).L)
    (fun k => snoisy (towerS C k)) (by norm_num) hp0 hp
    (fun k q _ _ => towerS_levelReduces C hC k q)
    (fun k => card_sft_le ((towerS C k).fixC)) hε

/-- The rate after reduction of every location of `D`, computed with the profile `r` on the kinds
of `FT(D')`, is at most `weightedRate r ^ 2 / 2`. -/
theorem rate_levelReductionS_le (D : Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog)
    {r : LocKind → ℝ} (hr : 0 ≤ r) (j : D.L) :
    (levelReductionS D hD).rate (fun l => r ((sft D.fixC).skindAt l)) j ≤
      weightedRate r ^ 2 / 2 := by
  unfold LevelReduction.rate
  simp_rw [skindAt_sft]
  exact sum_pairs_promote_le false D.fixC.toHCircuit.toCircuit D.fixC.gates j hr

/-- **Level reduction with rate profiles for the Clifford tower** (Gottesman, Section 10.3 and
Theorem 14.6 with rates depending on the kind of location, Hadamard and phase gates being gates):
every level maps the profile `r ≥ 0` to the profile `profileStep r`. -/
theorem towerS_profileReduces (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ)
    {r : LocKind → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (snoisy (towerS C (k + 1))) (snoisy (towerS C k))
      (towerS C (k + 1)).skindAt (towerS C k).skindAt r (profileStep r) :=
  (levelReductionS (towerS C k) (prepFirstH_towerS C hC k)).profileReduces fun L =>
    rate_levelReductionS_le (towerS C k) (prepFirstH_towerS C hC k) hr L

/-- **The Clifford tower tolerates every rate profile with `weightedRate r < 1 / 450`**
(Gottesman, Section 10.3): if `189 r_P + 432 r_G + 90 r_W + 189 r_M < 1 / 450`, the rate of a
location of kind `κ` (Hadamard and phase gates being gates) being at most `r κ`, every accuracy is
reached by all high levels of the tower. -/
theorem towerS_born_toleratesProfile (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {r : LocKind → ℝ} (hr : 0 ≤ r) (hw : weightedRate r < 1 / 450) :
    ToleratesProfile (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k))
      (fun k => (towerS C k).skindAt) r :=
  toleratesProfile_of_insideThresholdSurface (Loc := fun k => (towerS C k).L)
    mapsTo_profileStep (fun k _ hr' => towerS_profileReduces C hC k hr') hr
    (insideThresholdSurface_profileStep hr hw)

/-- **A half-space inside the threshold region of the Clifford tower.** -/
theorem halfSpace_subset_thresholdRegion_towerS (C : Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) :
    {r : LocKind → ℝ | 0 ≤ r ∧ weightedRate r < 1 / 450} ⊆
      thresholdRegion (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k))
        (fun k => (towerS C k).skindAt) :=
  fun _ hr => ⟨hr.1, towerS_born_toleratesProfile C hC hr.1 hr.2⟩

/-- **The box around the noiseless point inside the threshold region of the Clifford tower**:
every nonnegative profile with all rates below `1 / 295425`. -/
theorem box_subset_thresholdRegion_towerS (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) :
    {r : LocKind → ℝ | 0 ≤ r ∧ ∀ κ, r κ < 1 / 295425} ⊆
      thresholdRegion (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k))
        (fun k => (towerS C k).skindAt) := by
  intro r hr
  have : Nonempty LocKind := ⟨.prep⟩
  obtain ⟨κ₀, hκ₀⟩ := Finite.exists_max r
  have hp0 : 0 < max (r κ₀) (1 / 600000) := lt_max_of_lt_right (by norm_num)
  have hp : max (r κ₀) (1 / 600000) < 1 / 295425 := max_lt (hr.2 κ₀) (by norm_num)
  exact ⟨hr.1, ToleratesRate.toleratesProfile
    (towerS_born_toleratesRate_of_lt_refined C hC hp0 hp)
    fun κ => (hκ₀ κ).trans (le_max_left _ _)⟩

/-- **The threshold region of the Clifford tower is not a box**: the profile with wait rate
`1 / 50000` and no other faults is tolerated, although `1 / 50000` exceeds five times the scalar
threshold `1 / 295425` of the tower. -/
theorem toleratesProfile_wait_towerS (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) :
    5 * (1 / 295425 : ℝ) < 1 / 50000 ∧
      ToleratesProfile (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k))
        (fun k => (towerS C k).skindAt) fun κ => if κ = .wait then 1 / 50000 else 0 := by
  refine ⟨by norm_num, towerS_born_toleratesProfile C hC ?_ ?_⟩
  · intro κ
    change (0 : ℝ) ≤ if κ = .wait then 1 / 50000 else 0
    split_ifs <;> norm_num
  · simp [weightedRate]
    norm_num

end CliffordTower

end STower

/-! ### The adaptive tower -/

namespace ATower

open CSSTower HTower STower

variable {Out : Type} {A : ACircuit Out}

namespace Level

open scoped Classical in
/-- **A location of a level is a gate if it is a Hadamard or phase gate for some logical
record.** -/
noncomputable def anyGate (lv : Level A) (s : lv.B.L) : Bool :=
  decide (∃ κ, (lv.hadK κ s || lv.phK κ s) = true)

/-- **The kind of a location of a level of the adaptive tower**: the kind of its operation, a wait
that is a Hadamard or phase gate for some logical record being a gate. -/
noncomputable def akindAt (lv : Level A) (s : lv.B.L) : LocKind :=
  promoteKind (lv.anyGate s) (lv.B.toHCircuit.toCircuit.kindAt s)

theorem anyGate_next (lv : Level A) (s : lv.next.B.L) :
    lv.next.anyGate s = ftHad lv.B.fixC.prog lv.anyGate s := by
  have e : ∀ κ, (lv.next.hadK κ s || lv.next.phK κ s) =
      ftHad lv.B.fixC.prog (fun l => lv.hadK κ l || lv.phK κ l) s := fun κ =>
    ftHad_or lv.B.fixC.prog (lv.hadK κ) (lv.phK κ) s
  unfold anyGate
  simp_rw [e]
  convert ftHad_exists lv.B.fixC.prog (fun κ l => lv.hadK κ l || lv.phK κ l) s using 2
  exact congrArg (fun f => ftHad _ f s) (funext fun l => decide_eq_decide.mpr Iff.rfl)

/-- The kinds of the locations of the next level. -/
theorem akindAt_next (lv : Level A) (s : lv.next.B.L) :
    lv.next.akindAt s = promoteKind (ftHad lv.B.fixC.prog lv.anyGate s)
      ((ft false lv.B.fixC.toHCircuit.toCircuit).kindAt s) := by
  unfold akindAt
  rw [anyGate_next]
  rfl

end Level

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Level reduction with feed-forward and the refined malignant family.** -/
noncomputable def levelReductionAR (lv : Level A) (hg : Good A lv) :
    LevelReduction (anoisy lv.next hg.next) (anoisy lv hg) :=
  refineLR (D := lv.B.fixC.toHCircuit.toCircuit) (levelReductionA lv hg) fun _ => rfl

/-- **Every level of the adaptive tower reduces the rate `q` to `295425 q ^ 2`.** -/
theorem adaptive_levelReduces (k : ℕ) (q : ℝ) :
    LevelReduces I (anoisy (level A (k + 1)) (good_level (k + 1)))
      (anoisy (level A k) (good_level k)) q (295425 * q ^ 2) :=
  levelReduces_refineLR (D := (level A k).B.fixC.toHCircuit.toCircuit)
    (levelReductionA (level A k) (good_level k)) (fun _ => rfl) q

/-- **The adaptive tower with the refined count**: for `0 ≤ p ≤ 1 / 295425` and every adversarial
local stochastic Pauli noise of rate at most `p` on the level `l` (fault patterns that may depend
on the logical record), the outcome distribution is within `|L| (295425 p) ^ (2 ^ l) / 295425` of
the adaptive Born law of the circuit. -/
theorem adaptive_statDist_le_refined {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 295425) (l : ℕ)
    (ν : AdvNoise (anoisy (level A l) (good_level l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤ Fintype.card A.C.L * ((295425 * p) ^ (2 ^ l) /
        295425) := by
  rw [← anoisy_level_zero_ideal]
  exact totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (level A k).B.L)
    (fun k => anoisy (level A k) (good_level k)) (by norm_num) hp0 hp
    (fun k q _ _ => adaptive_levelReduces k q) l ν hν

/-- **Theorem 14.7 with the threshold of eq. (14.61) for the adaptive tower, refined counts.** -/
theorem adaptive_toleratesRate_refined {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 295425) 1 2) :
    ToleratesRate (Loc := fun k => (level A k).B.L) I
      (fun k => anoisy (level A k) (good_level k)) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold (Loc := fun k => (level A k).B.L)
    (fun k => anoisy (level A k) (good_level k))
    (fun k => levelReductionAR (level A k) (good_level k)) (ι := Unit)
    (fun _ => pairCountsOf 295425) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1) (A := 2)
    le_rfl (fun k L S hS => (card_two_of_mem_refineLR _ _ hS).ge)
    (fun k L => ⟨(), fun q _ => by
      rw [poly_pairCountsOf]
      exact enumerator_refineLR_le (D := (level A k).B.fixC.toHCircuit.toCircuit)
        (levelReductionA _ _) (fun _ => rfl) L q⟩)
    hp0 fun _ => hp

/-- **The refined threshold of the adaptive tower**: every `0 < p < 1 / 295425` is tolerated. -/
theorem adaptive_toleratesRate_of_lt_refined {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 295425) :
    ToleratesRate (Loc := fun k => (level A k).B.L) I
      (fun k => anoisy (level A k) (good_level k)) p :=
  adaptive_toleratesRate_refined hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **Theorem 10.4 with its overhead, for Clifford circuits with feed-forward**: for
`0 < p < 1 / 295425` and `ε > 0`, some level of the adaptive tower is within `ε` of the adaptive
Born law under every adversarial local stochastic Pauli noise of rate `p` (fault patterns that may
depend on the logical record), and has at most `450 x ^ 9 T` locations,
`x = max 1 (log (T / (295425 ε)) / log (1 / (295425 p)))`. -/
theorem adaptive_exists_level_card_le_pow_nine {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 295425)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (anoisy (level A l) (good_level l)) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out A.bornLaw ≤ ε) ∧
      (Fintype.card (level A l).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card A.C.L / (295425 * ε)) / Real.log (1 / (295425 * p))) ^ 9 *
          Fintype.card A.C.L := by
  obtain ⟨l, h1, h2⟩ := exists_level_statDist_le_and_card_le_pow_nine
    (Loc := fun k => (level A k).B.L) (I := I) (fun k => anoisy (level A k) (good_level k))
    (by norm_num) hp0 hp (fun k q _ _ => adaptive_levelReduces k q)
    (fun k => card_sft_le ((level A k).B.fixC)) hε
  refine ⟨l, fun ν hν => ?_, h2⟩
  rw [← anoisy_level_zero_ideal]
  exact h1 ν hν

/-- The rate after reduction of every location of a level, computed with the profile `r` on the
kinds of the next level, is at most `weightedRate r ^ 2 / 2`. -/
theorem rate_levelReductionA_le (lv : Level A) (hg : Good A lv) {r : LocKind → ℝ} (hr : 0 ≤ r)
    (j : lv.B.L) :
    (levelReductionA lv hg).rate (fun l => r (lv.next.akindAt l)) j ≤ weightedRate r ^ 2 / 2 := by
  unfold LevelReduction.rate
  simp_rw [Level.akindAt_next]
  exact sum_pairs_promote_le false lv.B.fixC.toHCircuit.toCircuit lv.anyGate j hr

/-- **Level reduction with rate profiles for the adaptive tower**: every level maps the profile
`r ≥ 0` to `profileStep r`, a location being a gate if it is a Hadamard or phase gate for some
logical record. -/
theorem adaptive_profileReduces (k : ℕ) {r : LocKind → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (anoisy (level A (k + 1)) (good_level (k + 1)))
      (anoisy (level A k) (good_level k)) (level A (k + 1)).akindAt (level A k).akindAt r
      (profileStep r) :=
  (levelReductionA (level A k) (good_level k)).profileReduces fun L =>
    rate_levelReductionA_le (level A k) (good_level k) hr L

/-- **The adaptive tower tolerates every rate profile with `weightedRate r < 1 / 450`**
(Gottesman, Section 10.3, for Clifford circuits with feed-forward). -/
theorem adaptive_toleratesProfile {r : LocKind → ℝ} (hr : 0 ≤ r) (hw : weightedRate r < 1 / 450) :
    ToleratesProfile (Loc := fun k => (level A k).B.L) I
      (fun k => anoisy (level A k) (good_level k)) (fun k => (level A k).akindAt) r :=
  toleratesProfile_of_insideThresholdSurface (Loc := fun k => (level A k).B.L)
    mapsTo_profileStep (fun k _ hr' => adaptive_profileReduces k hr') hr
    (insideThresholdSurface_profileStep hr hw)

end ATower

/-! ### The magic tower -/

namespace MTower

open CSSTower HTower STower ATower

variable {Out : Type} {A : FCircuit Out}

namespace ILevel

open scoped Classical in
/-- **A location of a level is a gate if it is a Hadamard or phase gate for some logical
record.** -/
noncomputable def anyGate (lv : ILevel A) (s : lv.B.L) : Bool :=
  decide (∃ κ, (lv.hadK κ s || lv.phK κ s) = true)

/-- **The kind of a location of a level of the magic tower**: the kind of its operation, a wait
that is a Hadamard or phase gate for some logical record being a gate. -/
noncomputable def mkindAt (lv : ILevel A) (s : lv.B.L) : LocKind :=
  promoteKind (lv.anyGate s) (lv.B.toHCircuit.toCircuit.kindAt s)

theorem anyGate_next (lv : ILevel A) (s : lv.next.B.L) :
    lv.next.anyGate s = ftHad lv.B.prog lv.anyGate s := by
  have e : ∀ κ, (lv.next.hadK κ s || lv.next.phK κ s) =
      ftHad lv.B.prog (fun l => lv.hadK κ l || lv.phK κ l) s := fun κ =>
    ftHad_or lv.B.prog (lv.hadK κ) (lv.phK κ) s
  unfold anyGate
  simp_rw [e]
  convert ftHad_exists lv.B.prog (fun κ l => lv.hadK κ l || lv.phK κ l) s using 2
  exact congrArg (fun f => ftHad _ f s) (funext fun l => decide_eq_decide.mpr Iff.rfl)

/-- The kinds of the locations of the next level. -/
theorem mkindAt_next (lv : ILevel A) (s : lv.next.B.L) :
    lv.next.mkindAt s = promoteKind (ftHad lv.B.prog lv.anyGate s)
      ((ft false lv.B.toHCircuit.toCircuit).kindAt s) := by
  unfold mkindAt
  rw [anyGate_next]
  rfl

end ILevel

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]
  {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}

/-- **Level reduction on encoded inputs with the refined malignant family.** -/
noncomputable def ilevelReductionR (lv : ILevel A) (hg : IGood A lv) :
    LevelReduction (anoisyI lv.next hg.next) (anoisyI lv hg) :=
  refineLR (D := lv.B.toHCircuit.toCircuit) (ilevelReduction lv hg) fun _ => rfl

/-- **Every level of the magic tower reduces the rate `q` to `295425 q ^ 2`.** -/
theorem magic_levelReduces (hρ : IsDensity ρ) (k : ℕ) (q : ℝ) :
    LevelReduces I (anoisyI (ilevel A ρ (k + 1)) (igood_level hρ (k + 1)))
      (anoisyI (ilevel A ρ k) (igood_level hρ k)) q (295425 * q ^ 2) :=
  levelReduces_refineLR (D := (ilevel A ρ k).B.toHCircuit.toCircuit)
    (ilevelReduction (ilevel A ρ k) (igood_level hρ k)) (fun _ => rfl) q

/-- **The magic tower with the refined count**: for `0 ≤ p ≤ 1 / 295425` and every adversarial
local stochastic Pauli noise of rate at most `p` on the level `l`, the outcome distribution on the
input encoded `l` times is within `|L| (295425 p) ^ (2 ^ l) / 295425` of the adaptive Born law of
the circuit on its input. -/
theorem magic_statDist_le_refined (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 295425)
    (l : ℕ) (ν : AdvNoise (anoisyI (ilevel A ρ l) (igood_level hρ l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (A.adaptLaw ρ) ≤ Fintype.card A.C.L * ((295425 * p) ^ (2 ^ l) /
        295425) := by
  rw [← anoisyI_level_zero_ideal hρ]
  exact totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (ilevel A ρ k).B.L)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) (by norm_num) hp0 hp
    (fun k q _ _ => magic_levelReduces hρ k q) l ν hν

/-- **Theorem 14.7 with the threshold of eq. (14.61) for the magic tower, refined counts.** -/
theorem magic_toleratesRate_refined (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 295425) 1 2) :
    ToleratesRate (Loc := fun k => (ilevel A ρ k).B.L) I
      (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold (Loc := fun k => (ilevel A ρ k).B.L)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (fun k => ilevelReductionR (ilevel A ρ k) (igood_level hρ k)) (ι := Unit)
    (fun _ => pairCountsOf 295425) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1) (A := 2)
    le_rfl (fun k L S hS => (card_two_of_mem_refineLR _ _ hS).ge)
    (fun k L => ⟨(), fun q _ => by
      rw [poly_pairCountsOf]
      exact enumerator_refineLR_le (D := (ilevel A ρ k).B.toHCircuit.toCircuit)
        (ilevelReduction _ _) (fun _ => rfl) L q⟩)
    hp0 fun _ => hp

/-- **The refined threshold of the magic tower**: every `0 < p < 1 / 295425` is tolerated. -/
theorem magic_toleratesRate_of_lt_refined (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 295425) :
    ToleratesRate (Loc := fun k => (ilevel A ρ k).B.L) I
      (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) p :=
  magic_toleratesRate_refined hρ hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **Theorem 10.4 with its overhead, for Clifford + `T` circuits with encoded magic states**: for
`0 < p < 1 / 295425` and `ε > 0`, some level of the magic tower is within `ε` of the adaptive
Born law of the circuit on its input, under every adversarial local stochastic Pauli noise of
rate `p`, and has at most `450 x ^ 9 T` locations,
`x = max 1 (log (T / (295425 ε)) / log (1 / (295425 p)))` (the magic states being an input). -/
theorem magic_exists_level_card_le_pow_nine (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 295425) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (anoisyI (ilevel A ρ l) (igood_level hρ l)) I,
        (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out (A.adaptLaw ρ) ≤ ε) ∧
      (Fintype.card (ilevel A ρ l).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card A.C.L / (295425 * ε)) / Real.log (1 / (295425 * p))) ^ 9 *
          Fintype.card A.C.L := by
  obtain ⟨l, h1, h2⟩ := exists_level_statDist_le_and_card_le_pow_nine
    (Loc := fun k => (ilevel A ρ k).B.L) (I := I)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (by norm_num) hp0 hp (fun k q _ _ => magic_levelReduces hρ k q)
    (fun k => card_sft_le (ilevel A ρ k).B) hε
  refine ⟨l, fun ν hν => ?_, h2⟩
  rw [← anoisyI_level_zero_ideal hρ]
  exact h1 ν hν

/-- The rate after reduction of every location of a level, computed with the profile `r` on the
kinds of the next level, is at most `weightedRate r ^ 2 / 2`. -/
theorem rate_ilevelReduction_le (lv : ILevel A) (hg : IGood A lv) {r : LocKind → ℝ} (hr : 0 ≤ r)
    (j : lv.B.L) :
    (ilevelReduction lv hg).rate (fun l => r (lv.next.mkindAt l)) j ≤
      weightedRate r ^ 2 / 2 := by
  unfold LevelReduction.rate
  simp_rw [ILevel.mkindAt_next]
  exact sum_pairs_promote_le false lv.B.toHCircuit.toCircuit lv.anyGate j hr

/-- **Level reduction with rate profiles for the magic tower.** -/
theorem magic_profileReduces (hρ : IsDensity ρ) (k : ℕ) {r : LocKind → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (anoisyI (ilevel A ρ (k + 1)) (igood_level hρ (k + 1)))
      (anoisyI (ilevel A ρ k) (igood_level hρ k)) (ilevel A ρ (k + 1)).mkindAt
      (ilevel A ρ k).mkindAt r (profileStep r) :=
  (ilevelReduction (ilevel A ρ k) (igood_level hρ k)).profileReduces fun L =>
    rate_ilevelReduction_le (ilevel A ρ k) (igood_level hρ k) hr L

/-- **The magic tower tolerates every rate profile with `weightedRate r < 1 / 450`**
(Gottesman, Section 10.3, for Clifford + `T` circuits with encoded magic states). -/
theorem magic_toleratesProfile (hρ : IsDensity ρ) {r : LocKind → ℝ} (hr : 0 ≤ r)
    (hw : weightedRate r < 1 / 450) :
    ToleratesProfile (Loc := fun k => (ilevel A ρ k).B.L) I
      (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) (fun k => (ilevel A ρ k).mkindAt) r :=
  toleratesProfile_of_insideThresholdSurface (Loc := fun k => (ilevel A ρ k).B.L)
    mapsTo_profileStep (fun k _ hr' => magic_profileReduces hρ k hr') hr
    (insideThresholdSurface_profileStep hr hw)

end MTower
