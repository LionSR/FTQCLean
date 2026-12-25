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
the threshold surface of Section 10.3. This file does it for the three towers that go beyond CSS
circuits:

* the **Clifford tower** `STower.towerS` (`FTQCLean.FT.Tower.PhaseThreshold`: preparations,
  `CNOT`, Hadamard and phase gates, waits, measurements);
* the **adaptive tower** `ATower.level` (`FTQCLean.FT.Tower.AdaptiveThreshold`: Hadamard and
  phase gates chosen by classical feed-forward on the decoded logical record);
* the **magic tower** `MTower.ilevel` (`FTQCLean.FT.Tower.MagicTower`: Clifford + `T` by injection
  of magic states, the magic states entering as a noiseless input encoded `l` times).

## Main statements

1. **Theorem 10.4 with its overhead** for an abstract tower
   (`exists_level_statDist_le_and_card_le_pow_nine`). The thresholds and the overheads of the three
   towers are in `FTQCLean.FT.Tower.CliffordMalignant`.
2. **The threshold surface of Section 10.3 for the three towers.** A location of a Clifford circuit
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
   `STower.halfSpace_subset_thresholdRegion_towerS`, and a wait rate `1 / 50000` alone is tolerated
   (`STower.toleratesProfile_wait_towerS`), four times the scalar threshold `1 / 231681`.

## Restrictions

* The noise is adversarial local stochastic **Pauli** noise, fixed in advance or depending on the
  logical record, as in the three towers; CP faults are not covered.
* The magic tower takes its magic states as a noiseless input encoded `l` times
  (`MTower.encIn`); its threshold and overhead do not count a magic state factory.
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

/-- **The threshold region of the Clifford tower is not a box**: the profile with wait rate
`1 / 50000` and no other faults is tolerated, although `1 / 50000` exceeds four times the scalar
threshold `1 / 231681` of the tower. -/
theorem toleratesProfile_wait_towerS (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) :
    4 * (1 / 231681 : ℝ) < 1 / 50000 ∧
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
