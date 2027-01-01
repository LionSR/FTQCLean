/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MalignantPairsOverlapping
import FTQCLean.FT.Tower.Clifford.Malignant
import FTQCLean.FT.Tower.Coherent.ChannelNoise
import FTQCLean.FT.Tower.Coherent.Clifford.ExactStatDist
import FTQCLean.FT.Hamiltonian.Coherent.UnitaryOverhead

/-!
# Refined-pair coherent thresholds (`1 / 300000`) for Clifford, feed-forward, and universal circuits

`FTQCLean.FT.Tower.Coherent.Clifford.ExactStatDist` lifted arbitrary random-outcome Clifford
circuits in statistical distance from `1 / 10484640` to `1 / cohX > 1 / 344292` (`30.45×`) by
counting all `C(810, 2) = 327645` pairs in each Steane exRec. Meanwhile, the coherent feed-forward
tower (`QEnt`, `QFF`), in-tower magic-state distillation (`QDistill`), and universal independent
coherent-noise threshold & polylogarithmic-overhead theorems (`QCohU`, `UnitaryThreshold`,
`UnitaryOverhead`) remained at `1 / 10484640`.

This module observes that Procedure 14.1's unchanged bad-location map `CSSTower.badX` ALREADY
excludes every pair contained in a single trailing EC gadget (`CSSTower.refinedPairs`, at most
`295425` pairs per location, vs `327645`), without dropping idle sites or altering `badX`,
`cbadS`, `cbadI`, `cbadN`, `badOp`, or the slice/Gram covariance arguments. Wiring
`MalignantPairsOverlapping.isLocallyBounded_badCrit_of_witness` with `A = 810` and `B = 295425`
yields an effective power-law constant

`cohRefined < 300000` (`1 / 300000 ≈ 3.333 × 10⁻⁶`, within `1.55%` of the Pauli-stochastic
refined-pair threshold `1 / 295425`, `1.148×` above `1 / cohX`, and **`34.95×`** above
`1 / 10484640`),

lifting ALL FIVE layers at once with zero new axioms:

1. **Arbitrary random-outcome Clifford circuits in statistical distance + polylog overhead,
   independent non-stochastic channel noise (`ChanNoise`), and amplitude damping**
   (`QCoh.exists_level_polylog_statDist_clifford_refined`,
   `QCoh.exists_level_polylog_statDist_chan_refined`,
   `QCoh.exists_level_statDist_ampDamp_le_refined` — raising the amplitude-damping threshold `γ`
   by **`1221×`**, from `(1 / 10484640)² / 2` to `(1 / 300000)² / 2`).
2. **Encoded-input Clifford tower (`QIn`) and bath-entangled feed-forward tower (`QEnt`)**
   (`QEnt.statDist_ff_ent_refined`, `QEnt.exists_level_polylog_statDist_ff_ent_refined`, `34.95×`
   over `1 / 10484640`).
3. **Coherent feed-forward tower (`QFF`) and `T`-gate injection under coherent over-rotations**
   (`QFF.exists_level_statDist_ff_le_refined`, `QFF.exists_level_polylog_statDist_ff_refined`,
   `QFF.exists_level_tInj_rot_refined`, `QFF.exists_level_rot_ff_refined`).
4. **15-to-1 magic-state distillation inside the coherent feed-forward tower (`QDistill`)**
   (`QDistill.exists_distill_ff_le_refined`, `QDistill.exists_tInj_distill_rot_refined`).
5. **Universal quantum computation under independent coherent noise with polylogarithmic overhead**
   (`QCohU.exists_distill_unitary_le_refined`, `QCohU.threshold_word_encRaw_refined`,
   `QCohU.threshold_word_rot_encRaw_refined`, `QCohU.threshold_gateSet_encRaw_refined`,
   `QCohU.threshold_word_polylog_encRaw_refined`,
   `QCohU.threshold_gateSet_polylog_encRaw_refined`), for every amplitude `q₀ ≤ 1 / 300000`
   (`q₀ < 1 / 300000` for strict polylog overhead) and raw infidelity `105 p < 1`.

## Restrictions

* For `QCohU` (`encRaw`), raw magic states enter the tower encoded noiselessly (same restriction
  as `UnitaryThreshold` and `UnitaryOverhead`), locations are pure in the amplitude form (15.33),
  and the classical controller is noiseless.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4 (Definition 14.7, Theorem 14.7), Section 15.1.1, Section 15.8.2–15.8.3 (Theorem 15.5,
Lemma 15.7, eqs. (15.33)–(15.38), (15.67), (15.97)–(15.104)); P. Aliferis, D. Gottesman,
J. Preskill, arXiv:quant-ph/0504218v3, Section 11.5 (Lemma 10).
-/

open Matrix Finset

/-! ### Refined malignant pair count (`≤ 295425`) for unchanged `badX` -/

namespace STower

open CSSTower HTower

private theorem refined_arith {e a b : ℕ} (he : e ≤ 90 + 180 * (a + b)) (ha : a ≤ 2) (hb : b ≤ 2) :
    e.choose 2 - b * 16110 ≤ 295425 := by
  have hC := Nat.choose_le_choose 2 he
  interval_cases a <;> interval_cases b <;> norm_num [Nat.choose_two_right] at hC ⊢ <;> omega

open scoped Classical in
/-- Every Steane exRec has at most `90 + 180 * (|in| + |out|)` total sites. -/
theorem card_exRec_le_links {Out : Type} (D : CSSTower.Circuit Out) {j' : D.L} :
    #((wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' fun _ => false) ≤
      180 * #(univ.filter fun k : Lnk D.prog =>
        (wir D.nodup).cons k = j' ∨ (wir D.nodup).prod k = j') + 90 := by
  set W := wir D.nodup
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j' ∨ W.prod k = j'
  set U₁ : Finset (Site D.prog) := (K ×ˢ (univ : Finset (Bool × HLoc))).map
    ⟨fun p => DagExRec.Site.ec p.1 p.2, fun p q h => by
      obtain ⟨h1, h2⟩ := DagExRec.Site.ec_injective2 h
      exact Prod.ext h1 h2⟩
  set U₂ : Finset (Site D.prog) := (univ : Finset HLoc).map
    ⟨DagExRec.Site.gad (Lk := Lnk D.prog) (Le := Bool × HLoc) (Lg := fun _ => HLoc) j',
      DagExRec.Site.gad_injective j'⟩
  have hE : W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' (fun _ => false) ⊆ U₁ ∪ U₂ := by
    rintro (⟨k, a⟩ | ⟨j'', a⟩) hx <;> rw [DagExRec.Wiring.mem_exRec] at hx
    · rw [show (Sum.inl (k, a) : Site D.prog) = DagExRec.Site.ec k a from rfl,
        DagExRec.Wiring.inExRec_ec] at hx
      exact mem_union_left _ (mem_map.mpr ⟨(k, a), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hx.imp_right And.left⟩, mem_univ _⟩, rfl⟩)
    · rw [show (Sum.inr ⟨j'', a⟩ : Site D.prog) = DagExRec.Site.gad j'' a from rfl,
        DagExRec.Wiring.inExRec_gad] at hx
      subst hx
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  have hU₁ : #U₁ = #K * 180 := by simp [U₁, card_product]
  have hU₂ : #U₂ = 90 := by simp [U₂]
  refine (card_le_card hE).trans ((card_union_le _ _).trans ?_)
  rw [hU₁, hU₂, mul_comm]

/-- **The refined malignant pair count**: every location `j` of `D` has at most `295425` pairs in
`CSSTower.refinedPairs D j` (`C(810, 2) - 2 C(180, 2) = 327645 - 32220 = 295425`). -/
theorem card_refinedPairs_le {Out : Type} (D : CSSTower.Circuit Out) (j : D.L) :
    #(refinedPairs D j) ≤ 295425 := by
  classical
  obtain ⟨⟨j', op⟩, hj, hjj⟩ := List.mem_map.mp (D.complete j)
  simp only at hjj
  subst hjj
  set W := wir D.nodup
  set E := W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' fun _ => false
  set Kin := univ.filter fun k : Lnk D.prog => W.cons k = j'
  set Kout := univ.filter fun k : Lnk D.prog => W.prod k = j'
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j' ∨ W.prod k = j'
  set R := Kout.biUnion fun k => (ecSites k).powersetCard 2
  have hR : R ⊆ E.powersetCard 2 := by
    intro S hS
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hS
    obtain ⟨hSk, hc⟩ := mem_powersetCard.mp hS
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, hc⟩
    obtain ⟨a, -, rfl⟩ := mem_map.mp (hSk hx)
    exact W.mem_exRec.mpr ((W.inExRec_ec _ _ k a).mpr (Or.inr ⟨(mem_filter.mp hk).2, rfl⟩))
  have hsub : refinedPairs D j' ⊆ E.powersetCard 2 \ R := by
    intro S hS
    obtain ⟨hS1, hS3⟩ := mem_refinedPairs.mp hS
    refine mem_sdiff.mpr ⟨hS1, fun hR' => ?_⟩
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hR'
    exact hS3 k (mem_filter.mp hk).2 (mem_powersetCard.mp hS).1
  have hKK : #K ≤ #Kin + #Kout := by
    rw [show K = Kin ∪ Kout by ext k; simp [K, Kin, Kout]]
    exact card_union_le _ _
  have hEc : #E ≤ 90 + 180 * (#Kin + #Kout) :=
    (card_exRec_le_links D).trans (by rw [add_comm]; gcongr)
  have hcount : #(refinedPairs D j') ≤ (#E).choose 2 - #Kout * 16110 := by
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset hR, card_powersetCard, card_biUnion_ecPairs Kout]
  have ha : #Kin ≤ op.supp.length := card_in_le_supp D hj
  have hb : #Kout ≤ op.supp.length := card_out_le_supp D hj
  have hlen : op.supp.length ≤ 2 := by
    cases op <;> simp [Op.supp]
  exact hcount.trans (refined_arith hEc (ha.trans hlen) (hb.trans hlen))

end STower

/-! ### Exact-coefficient overlapping reduction for unchanged `badX` (`cohRefined < 300000`) -/

namespace QCoh

open CSSTower HTower STower CoherentTower

/-- Whenever `T ⊆ badX D.nodup Φ` and `j ∈ T`, the truncated exRec `Φ ∩ trR T j` contains a
refined malignant pair `U ∈ CSSTower.refinedPairs D j`. -/
theorem mem_refinedPairs_inter_trR_of_subset_badX {Out : Type} (D : CSSTower.Circuit Out)
    {T : Finset D.L} {Φ : Finset (CSSTower.Site D.prog)}
    (hT : T ⊆ badX D.nodup Φ) {j : D.L} (hj : j ∈ T) :
    AGPLemma10.MalSetCrit 1 (refinedPairs D) j
      (Φ ∩ (wir D.nodup).trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) T j) := by
  left
  set W := wir D.nodup
  have hjb : j ∈ badX D.nodup Φ := hT hj
  have hcard : 2 ≤ #(W.faultsIn (Le := Bool × HLoc) (Lg := fun _ => HLoc) Φ j
      (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ j)) :=
    W.mem_bad_iff.mp hjb
  obtain ⟨U, hUS, hUcard⟩ := exists_subset_card_eq hcard
  have hU_sub_tr : U ⊆ Φ ∩ W.trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) T j := by
    intro s hs
    have hsm := mem_filter.mp (hUS hs)
    have hscut : s ∈ W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ j) := W.mem_exRec.mpr hsm.2
    have hanti : W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ j) ⊆ W.trR T j :=
      W.exRec_anti fun k hk => by
        have hk' : W.prod k = j ∧ W.cons k ∈ T := by simpa [decide_eq_true_iff] using hk
        unfold DagExRec.Wiring.cutOf DagExRec.Wiring.cutBy
        rw [ite_eq_left hk'.1]
        exact W.mem_badBy_iff_flagBy.mp (hT hk'.2)
    exact mem_inter.mpr ⟨hsm.1, hanti hscut⟩
  refine ⟨U, ?_, hU_sub_tr⟩
  have hU_ex : U ⊆ W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j fun _ => false := by
    intro s hs
    have hsm := mem_filter.mp (hUS hs)
    exact W.exRec_anti (fun _ h => absurd h (by simp)) (W.mem_exRec.mpr hsm.2)
  refine mem_refinedPairs.mpr ⟨mem_powersetCard.mpr ⟨hU_ex, hUcard⟩, fun k hk hUec => ?_⟩
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, -, rfl⟩ := mem_map.mp (hUec hx)
  have hin : W.inExRec j (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ j)
      (DagExRec.Site.ec k a) = true := (mem_filter.mp (hUS hx)).2
  rw [DagExRec.Wiring.inExRec_ec] at hin
  rcases hin with hc | ⟨-, hcut⟩
  · have := W.rk_lt k
    rw [hk, hc] at this
    exact lt_irrefl _ this
  · have hbad : W.cons k ∈ badX D.nodup Φ := by
      refine W.mem_bad_iff.mpr ?_
      have hle : #U ≤ #(W.faultsIn (Le := Bool × HLoc) (Lg := fun _ => HLoc) Φ (W.cons k)
          (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ (W.cons k))) := by
        refine card_le_card fun y hy => ?_
        obtain ⟨b, -, rfl⟩ := mem_map.mp (hUec hy)
        exact mem_filter.mpr ⟨(mem_filter.mp (hUS hy)).1,
          (W.inExRec_ec _ _ k b).mpr (Or.inl rfl)⟩
      omega
    have htrue : W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ j k = true := by
      unfold DagExRec.Wiring.cutOf DagExRec.Wiring.cutBy
      rw [ite_eq_left hk]
      exact W.mem_badBy_iff_flagBy.mp hbad
    rw [htrue] at hcut
    exact Bool.noConfusion hcut

/-- **One-level exact-coefficient overlapping reduction for unchanged `badX`** (`A = 810`,
`B = 295425`). -/
theorem isLocallyBounded_badX_refined {Out : Type} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (D : CSSTower.Circuit Out) {Wt : Finset (CSSTower.Site D.prog) → E}
    {q K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K) (hW : IsLocallyBounded Wt fun _ => q)
    (hKA : (1 + 2 * K * q) ^ 810 ≤ K) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (badX D.nodup) (AddMonoidHom.id E) Wt)
      fun _ => AGPLemma10.overlapRate 810 295425 1 K q := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let Crit : D.L → Finset (CSSTower.Site D.prog) → Prop := fun _ S => 2 ≤ #S
  have : ∀ j S, Decidable (Crit j S) := fun _ _ => inferInstanceAs (Decidable (2 ≤ _))
  have hcrit : (badX D.nodup : Finset (CSSTower.Site D.prog) → Finset D.L) =
      (wir D.nodup).badCrit Crit := rfl
  rw [hcrit]
  unfold AGPLemma10.overlapRate
  have : ∀ j S, Decidable (AGPLemma10.MalSetCrit 1 (refinedPairs D) j S) :=
    fun _ _ => Classical.propDecidable _
  refine (wir D.nodup).isLocallyBounded_badCrit_of_witness Crit
    (AGPLemma10.MalSetCrit 1 (refinedPairs D))
    (AGPLemma10.malSetCrit_mono 1 (refinedPairs D))
    (fun T Φ hT j hj => mem_refinedPairs_inter_trR_of_subset_badX D hT hj)
    hq hK hW (fun j => card_exRec_le D j _) hKA (by positivity) fun v => ?_
  set C := (wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) v fun _ => false
  have hsum :
      ∑ Ξ ∈ C.powerset with AGPLemma10.MalSetCrit 1 (refinedPairs D) v Ξ, (K * q) ^ #Ξ =
      ∑ Ξ ∈ C.powerset with ((∃ P ∈ refinedPairs D v, P ⊆ Ξ) ∨ 1 + 2 ≤ #Ξ), (K * q) ^ #Ξ :=
    sum_congr (by ext Ξ; rw [mem_filter, mem_filter]; rfl) fun _ _ => rfl
  rw [hsum]
  exact AGPLemma10.sum_powerset_malSetCrit_le
    (fun P hP => by
      have hm := mem_powersetCard.mp (mem_refinedPairs.mp hP).1
      exact ⟨hm.1, hm.2⟩)
    (card_refinedPairs_le D v) (card_exRec_le D v _) (by positivity)

/-! ### The constant `cohRefined < 300000` (`> 1 / 300000 ≈ 3.333 × 10⁻⁶`) -/

/-- Effective power-law constant for unchanged `badX` with refined malignant pairs (`A = 810`,
`B = 295425`, `K = 10055 / 10000`, `M = 10028 / 10000`, `q₀ = 1 / 300000`). -/
noncomputable def cohRefined : ℝ :=
  AGPLemma10.overlapConst 810 295425 1 (10055 / 10000) (10028 / 10000) (1 / 300000)

theorem cohRefined_pos : 0 < cohRefined :=
  AGPLemma10.overlapConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem thresholdRate_cohRefined : thresholdRate cohRefined 1 = 1 / cohRefined := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

theorem small_cohRefined_K :
    (1 + 2 * ((10055 : ℝ) / 10000) * ((1 : ℝ) / 300000)) ^ 810 ≤ (10055 : ℝ) / 10000 :=
  AGPLemma10.one_add_two_mul_pow_le 810 (by norm_num) (by norm_num) (by norm_num)

theorem small_cohRefined_M :
    (1 + ((10055 : ℝ) / 10000) * ((1 : ℝ) / 300000)) ^ 810 ≤ (10028 : ℝ) / 10000 :=
  AGPLemma10.one_add_mul_pow_le 810 (by norm_num) (by norm_num) (by norm_num)

/-- `cohRefined < 300000`, beating `cohX ≈ 344291` by `1.148×`, beating `cohS = 10484640` by
`34.95×`, and sitting within `1.55%` of the Pauli-stochastic refined-pair count `295425`. -/
theorem cohRefined_lt : cohRefined < 300000 := by
  have h2 : Nat.choose 810 2 = 327645 := by rw [Nat.choose_two_right]
  have h3 : Nat.choose 810 3 = 88245720 := by
    have hrec := Nat.choose_succ_right_eq 810 2
    rw [h2] at hrec
    norm_num at hrec
    omega
  have hch : (Nat.choose 810 3 : ℝ) = 88245720 := by exact_mod_cast h3
  unfold cohRefined AGPLemma10.overlapConst
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl, hch]
  norm_num

theorem thirtyFour_mul_cohRefined_lt_cohS : 34 * cohRefined < cohS := by
  rw [cohS_eq]
  have h := cohRefined_lt
  linarith

theorem lt_thresholdRate_cohRefined : (1 : ℝ) / 300000 < thresholdRate cohRefined 1 := by
  rw [thresholdRate_cohRefined]
  have hinv := inv_strictAnti₀ cohRefined_pos cohRefined_lt
  simpa only [one_div] using hinv

/-! ### 1. Random-outcome Clifford circuits (`STower.towerS`, `statDist`, `1 / 300000`) -/

section CliffordRefined

variable {Out : Type} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multi-level pushforward of fault-path operators along `STower.towerS C` using unchanged `badX`
with refined malignant pairs (`≤ 1 / 300000`). -/
theorem isLocallyBounded_pushS_refined (C : STower.Circuit Out) :
    ∀ (m : ℕ) (Wt : Finset (towerS C m).L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / 300000 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushS C m Wt)
          fun _ => NonMarkovianLevel.towerRate cohRefined 1 q m :=
  AGPLemma10.isLocallyBounded_push_malSet (L := fun m => (towerS C m).L)
    (fun m => badX (towerS C m).fixC.nodup) (cbadS C) (fun _ => rfl) (fun _ _ => rfl) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun m _ _ hq hsq hW => isLocallyBounded_badX_refined (towerS C m).fixC.toHCircuit.toCircuit
      hq (by norm_num) hW hsq)
    small_cohRefined_K small_cohRefined_M lt_thresholdRate_cohRefined.le

theorem norm_sum_cbadS_ne_le_refined (C : STower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) (m : ℕ) (Wt : Finset (towerS C m).L → E)
    (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadS C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_pushS_refined C m Wt q₀ hq₀ hle hW)
  rwa [prod_const, card_univ] at h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Level-`L` statistical distance for every Clifford circuit** (random outcomes included)
below `1 / 300000` (`1.148×` above `cohX`, `34.95×` above `1 / 10484640`). -/
theorem statDist_tower_le_clifford_refined [Fintype Out] [DecidableEq Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000)
    (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric) (hB : N.BathIndep)
    (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card C.L - 1)) := by
  obtain ⟨κ, hκ⟩ := decodesIdeal_of_gramDecodes C L
    (gramDecodes_of_recGram C L
      (recGram_of_periodic C hC L
        (gramPeriodic_of_liftStab C (fun k => liftStab_of_liftSymp _ (liftSymp_towerS C hC k)) L)))
    N hB h₀
  have hev : N.evolution (initVec _ _ h₀) =
      goodOp C L N (initVec _ _ h₀) + badOp C L N (initVec _ _ h₀) := by
    rw [evolution_eq_goodOp_add_badOp]
    rfl
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [hev] at hn ⊢
  have hb : ‖badOp C L N (initVec _ _ h₀)‖ ≤
      (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card C.L - 1 := by
    refine ((badOp C L N).le_opNorm _).trans ?_
    rw [norm_initVec, hn₀, mul_one]
    exact norm_sum_cbadS_ne_le_refined C hq₀ hle L N.pathOp N.sum_pathOp_and_isLocallyBounded.2
  exact statDist_outDistQ_le_of_factor _ hn hb (C.isProbDist_bornLaw 0) hκ

/-- **Theorem 15.5 as a statistical distance for every Clifford circuit** (random outcomes
included) at `q₀ ≤ 1 / 300000`. -/
theorem exists_level_statDist_le_clifford_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε := by
  have hth : q₀ < thresholdRate cohRefined 1 := hle.trans_lt lt_thresholdRate_cohRefined
  set δ := min 1 (ε / 5)
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohRefined_pos one_ne_zero hq₀ hth
    (Fintype.card C.L) hδ0
  refine ⟨L₀, fun L hL N hN hB h₀ hn₀ => ?_⟩
  refine (statDist_tower_le_clifford_refined C hC L hq₀ hle N hN hB h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card C.L - 1
  have he : e < δ := hL₀ L hL
  have he0 : 0 ≤ e := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohRefined_pos hq₀ L)))
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 5 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 as a statistical distance with polylogarithmic overhead for every Clifford
circuit** (random outcomes included) at `0 < q ≤ 1 / 300000` (`34.95×` above `1 / 10484640`,
`1.148×` above `1 / cohX`). -/
theorem exists_level_polylog_statDist_clifford_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {q : ℝ} (hq : 0 < q)
    (hle : q ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q), N.IsIsometric → N.BathIndep →
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
            (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohRefined * δ)) /
          Real.log (1 / (cohRefined * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  have hq1 : q < 1 / cohRefined := by
    rw [← thresholdRate_cohRefined]
    exact hle.trans_lt lt_thresholdRate_cohRefined
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohRefined * δ)) /
    Real.log (1 / (cohRefined * q))) with hx
  obtain ⟨he0, he, hcard⟩ := polylog_level_bounds_of_const cohRefined_pos hq hq1 hδ hδ1 hx
    (card_towerS_le C ⌈Real.logb 2 x⌉₊)
  refine ⟨⌈Real.logb 2 x⌉₊, fun N hN hB h₀ hn₀ => ?_, hcard⟩
  refine (statDist_tower_le_clifford_refined C hC _ hq.le hle N hN hB h₀ hn₀).trans ?_
  nlinarith

/-- **Theorem 15.5 for independent non-stochastic channel noise** (Gottesman §15.8.2) at
`q₀ ≤ 1 / 300000` (`34.95×` above `exists_level_statDist_chan_le`). -/
theorem exists_level_statDist_chan_le_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {K : Type} [Fintype K] {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ N : ChanNoise (towerS C L) K q₀, statDist N.law (C.bornLaw 0) ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_le_clifford_refined (H := Bath K) C hC hq₀ hle hε
  exact ⟨L₀, fun L hL N => hL₀ L hL N.val N.isIsometric N.property.2 (bathVac K) (norm_bathVac K)⟩

/-- **Theorem 15.5 for independent non-stochastic channel noise with polylogarithmic overhead**
at `0 < q ≤ 1 / 300000` (`34.95×` above `exists_level_polylog_statDist_chan`). -/
theorem exists_level_polylog_statDist_chan_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {K : Type} [Fintype K] {q : ℝ}
    (hq : 0 < q) (hle : q ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ N : ChanNoise (towerS C L) K q, statDist N.law (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohRefined * δ)) /
          Real.log (1 / (cohRefined * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_statDist_clifford_refined (H := Bath K) C hC hq
    hle hδ hδ1
  exact ⟨L, fun N => hL N.val N.isIsometric N.property.2 (bathVac K) (norm_bathVac K), hcard⟩

/-- **Amplitude-damping threshold on the Clifford tower** (Gottesman §15.8.2): every damping
strength `2 γ ≤ (1 / 300000)²` (`γ ≤ 1 / (1.8 × 10¹¹) ≈ 5.556 × 10⁻¹²`, **`1221×`** higher than
`exists_level_statDist_ampDamp_le`) is below threshold. -/
theorem exists_level_statDist_ampDamp_le_refined [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hle : 2 * γ ≤ (1 / 300000) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, statDist (ampDamp (towerS C L) hγ0 hγ1).law (C.bornLaw 0) ≤ ε := by
  have hq : Real.sqrt (2 - 2 * Real.sqrt (1 - γ)) ≤ 1 / 300000 :=
    (sqrt_two_sub_two_sqrt_le hγ0 hγ1).trans ((Real.sqrt_le_iff).mpr ⟨by norm_num, hle⟩)
  obtain ⟨L₀, h⟩ := exists_level_statDist_chan_le_refined (K := Bool) C hC (Real.sqrt_nonneg _)
    hq hε
  exact ⟨L₀, fun L hL => h L hL _⟩

end CliffordRefined

end QCoh

/-! ### 2. Input tower (`QIn`) and bath-entangled feed-forward tower (`QEnt`, `1 / 300000`) -/

namespace QIn

open CSSTower HTower STower QCoh CoherentTower MTower

section Refined

variable {Out : Type} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 15.7's level reduction for the input tower with refined malignant pairs**
(`≤ 1 / 300000`). -/
theorem isLocallyBounded_pushI_refined (C : STower.Circuit Out) :
    ∀ (m : ℕ) (Wt : Finset (towerI C m).L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / 300000 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushI C m Wt)
          fun _ => NonMarkovianLevel.towerRate cohRefined 1 q m :=
  AGPLemma10.isLocallyBounded_push_malSet (L := fun m => (towerI C m).L)
    (fun m => badX (towerI C m).nodup) (cbadI C) (fun _ => rfl) (fun _ _ => rfl) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun m _ _ hq hsq hW => isLocallyBounded_badX_refined (towerI C m).toHCircuit.toCircuit
      hq (by norm_num) hW hsq)
    small_cohRefined_K small_cohRefined_M lt_thresholdRate_cohRefined.le

/-- **The bad part of the input tower with refined malignant pairs** (`≤ 1 / 300000`). -/
theorem norm_sum_cbadI_ne_le_refined (C : STower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) (m : ℕ) (Wt : Finset (towerI C m).L → E)
    (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadI C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_pushI_refined C m Wt q₀ hq₀ hle hW)
  rwa [prod_const, card_univ] at h

end Refined

end QIn

namespace QFF

open CSSTower HTower STower QCoh CoherentTower MTower QIn

/-- **Lemma 15.7's level reduction for the feed-forward tower with refined malignant pairs**
(`≤ 1 / 300000`). -/
theorem norm_sum_cbadN_ne_le_refined {Out : Type} (A : FCircuit Out)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000)
    (Wt : Finset (ilevel A ρ L).B.L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadN A ρ L Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1 :=
  heq_motive (β := fun D : STower.Circuit (A.C.L → Bool) => Finset D.L → Finset A.C.L)
    (slice_eq_towerI A ρ 0 L) (cbadN_heq A ρ 0 L)
    (fun D f => ∀ Wt : Finset D.L → E, IsLocallyBounded Wt (fun _ => q₀) →
      ‖∑ Φ with f Φ ≠ ∅, Wt Φ‖ ≤
        (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1)
    (fun Wt hW => norm_sum_cbadI_ne_le_refined _ hq₀ hle L Wt hW) Wt hW

end QFF

namespace QEnt

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF

section RefinedFF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Generic feed-forward statistical-distance bound** for any bad-part norm bound `ε ≥ 0` on
`cbadN A ρ L`. -/
theorem statDist_ff_ent_aux_of_badBound (A : FCircuit Out) {n : ℕ}
    (ψ : Fin n → (A.C.Q → F2) → ℂ) (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H}
    (he : Orthonormal ℂ e) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : ρ = ∑ k, vecMulVec (ψ k) (star (ψ k))) (L : ℕ) {q₀ ε : ℝ} (hε0 : 0 ≤ ε)
    (hbad : ∀ Wt : Finset (ilevel A ρ L).B.L →
        CoherentTower.Op (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H,
      IsLocallyBounded Wt (fun _ => q₀) → ‖∑ Φ with cbadN A ρ L Φ ≠ ∅, Wt Φ‖ ≤ ε)
    (N : FFNoise (ilevel A ρ L) H q₀) (hN : ∀ κ, (N.N κ).IsIsometric)
    (hB : ∀ κ, (N.N κ).BathIndep) :
    statDist (outDistQ (fun p => A.C.readout ((ilevel A ρ L).dec
        (regRec (ilevel A ρ L).B.prog p.1)))
        (N.evolution (∑ k, vec 0 (encN A ρ L (ψ k)) (e k))))
      (A.adaptLaw ρ) ≤ 2 * ε * (1 + ε) := by
  have hρd : IsDensity ρ := hρ ▸ isDensity_mix A ψ hψ
  have hg : IGood A (ilevel A ρ L) := igood_level hρd L
  set v : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    ∑ k, vec 0 (encN A ρ L (ψ k)) (e k) with hvdef
  have hv1 : ‖v‖ = 1 := by
    have h := norm_sq_sum_vec A ρ ψ he L
    rw [hψ] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hvc : ClearOff (fun _ => False) v := ClearOff.sum _ fun k _ => vec_zero_clearOff _ _
  set Gf := ∑ Φ with cbadN A ρ L Φ = ∅, N.pathOp Φ v with hGf
  set Bf := ∑ Φ with cbadN A ρ L Φ ≠ ∅, N.pathOp Φ v with hBf
  have hev : N.evolution v = Gf + Bf := by
    rw [← (N.sum_pathOp_and_isLocallyBounded hg).1, _root_.sum_apply]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hn : ‖Gf + Bf‖ = 1 := by rw [← hev, N.norm_evolution hg hN hvc, hv1]
  have hb : ‖Bf‖ ≤ ε := by
    have e : Bf = (∑ Φ with cbadN A ρ L Φ ≠ ∅, N.pathOp Φ) v := by rw [hBf, _root_.sum_apply]
    rw [e]
    refine ((ContinuousLinearMap.le_opNorm _ v)).trans ?_
    rw [hv1, mul_one]
    exact hbad _ (N.sum_pathOp_and_isLocallyBounded hg).2
  have hG1 : ‖Gf‖ ≤ 1 + ε := by
    have h := norm_sub_le (Gf + Bf) Bf
    rw [add_sub_cancel_right, hn] at h
    linarith
  set Gop : (A.C.L → Bool) → CoherentTower.Op (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    fun κ => ∑ Φ with cbadN A ρ L Φ = ∅, (N.N κ).pathOp Φ with hGop
  set e₀ : (A.C.Q → F2) → ℂ := bv 0 with he₀def
  have he₀ : ∑ y, ‖e₀ y‖ ^ 2 = 1 := sum_norm_bv 0
  have hjunk : ∀ κ w, |‖Gop κ (vec 0 (encN A ρ L e₀) w)‖ ^ 2 - ‖w‖ ^ 2| ≤
      ε * (2 + ε) * ‖w‖ ^ 2 := by
    intro κ w
    set x : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H := vec 0 (encN A ρ L e₀) w
    have hx : ‖x‖ = ‖w‖ := by
      have h := norm_vec_zero (L := (ilevel A ρ L).B.L) (encN A ρ L e₀) w
      rw [sum_norm_encN_eq A ρ e₀ L, he₀, one_mul] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
    have hevκ : (N.N κ).evolution x = Gop κ x +
        (∑ Φ with cbadN A ρ L Φ ≠ ∅, (N.N κ).pathOp Φ) x := by
      rw [← (N.N κ).sum_pathOp_and_isLocallyBounded.1, hGop, ← _root_.add_apply]
      congr 1
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    have hU : ‖(N.N κ).evolution x‖ = ‖x‖ :=
      norm_evolution_of_clear _ (hN κ) (vec_zero_clearOff _ _)
    have hBx : ‖(∑ Φ with cbadN A ρ L Φ ≠ ∅, (N.N κ).pathOp Φ) x‖ ≤ ε * ‖x‖ :=
      ((ContinuousLinearMap.le_opNorm _ x)).trans (mul_le_mul_of_nonneg_right
        (hbad _ (N.N κ).sum_pathOp_and_isLocallyBounded.2) (norm_nonneg _))
    have h1 : |‖Gop κ x‖ - ‖x‖| ≤ ε * ‖x‖ := by
      have h := abs_norm_sub_norm_le ((N.N κ).evolution x) (Gop κ x)
      rw [hevκ, add_sub_cancel_left, ← hevκ, hU, abs_sub_comm] at h
      exact h.trans hBx
    rw [hx] at h1
    exact abs_sq_sub_sq_le (norm_nonneg _) (norm_nonneg _) hε0 h1
  have hcmp : ∀ κ r, |outDistQ (recN A ρ κ L) (Gop κ v) r - recDistI (base A κ) ρ 0 r| ≤
      ε * (2 + ε) * recDistI (base A κ) ρ 0 r := by
    intro κ r
    obtain ⟨J, hJ, hgram⟩ := jfactorAt_slice (H := H) A ρ L q₀ κ (N.N κ) (hB κ)
    have hPκ : recDistI (base A κ) ρ 0 r = ∑ m, if (base A κ).qrecord 0 m = r then
        ∑ x, ‖∑ k, ((base A κ).krausOf 0 m *ᵥ ψ k) x • e k‖ ^ 2 else 0 := by
      rw [hρ]
      exact recDistI_mix (base A κ) ψ he r
    rw [hvdef, outDistQ_of_jfactor hJ hgram he₀ ψ e r, hPκ, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
    split_ifs
    · rw [← sum_sub_distrib, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hjunk κ _)
    · simp
  have hcaus : ∀ p, Gf p = Gop ((ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) v p := by
    intro p
    rw [hGf, hGop, QCoh.sum_apply', _root_.sum_apply, QCoh.sum_apply']
    exact sum_congr rfl fun Φ _ => N.pathOp_apply hg Φ v p
  set P : (A.C.L → Bool) → ℝ := fun r => recDistI (base A r) ρ 0 r with hP
  have hrec : ∀ r, outDistQ (fun p => (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) Gf r =
      outDistQ (recN A ρ r L) (Gop r v) r := by
    intro r
    unfold outDistQ
    have e : ∀ p : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q,
        (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1) = r ↔ recN A ρ r L p = r :=
      fun p => by rw [eq_comm, ← ILevel.roK_eq_iff hg]; rfl
    rw [Finset.filter_congr fun p _ => e p]
    exact sum_congr rfl fun p hp => by rw [hcaus p, (e p).mpr (mem_filter.mp hp).2]
  have hP1 : ∑ r, P r = 1 := sum_recDistI_slice A hρd
  have hadapt : ∀ x, A.adaptLaw ρ x = ∑ r, if A.C.readout r = x then P r else 0 := fun x => by
    unfold FCircuit.adaptLaw; simp only [hP, recDistI_slice]
  set f : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q → A.C.L → Bool :=
    fun p => (ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)
  have hGx : ∀ x, outDistQ (fun p => A.C.readout (f p)) Gf x =
      ∑ r, if A.C.readout r = x then outDistQ (recN A ρ r L) (Gop r v) r else 0 := fun x => by
    rw [outDistQ_comp f A.C.readout Gf x]
    exact sum_congr rfl fun r _ => by rw [hrec r]
  have h1 := sum_abs_outDistQ_add_sub_le (fun p => A.C.readout (f p)) Gf Bf
  have h2 : ∑ x, |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x| ≤
      ε * (2 + ε) := by
    calc ∑ x, |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x|
          ≤ ∑ x, ∑ r, if A.C.readout r = x then ε * (2 + ε) * P r else 0 := by
          refine sum_le_sum fun x _ => ?_
          rw [hGx, hadapt, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          split_ifs
          · exact hcmp r r
          · simp
      _ = ∑ r, ε * (2 + ε) * P r := by
          rw [sum_comm]
          exact sum_congr rfl fun r _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      _ = ε * (2 + ε) := by rw [← Finset.mul_sum, hP1, mul_one]
  have hb' : ‖Bf‖ * (2 * ‖Gf‖ + ‖Bf‖) ≤ ε * (2 * (1 + ε) + ε) := by gcongr
  rw [hev]
  unfold statDist
  calc 1 / 2 * ∑ x, |outDistQ (fun p => A.C.readout (f p)) (Gf + Bf) x - A.adaptLaw ρ x|
        ≤ 1 / 2 * ∑ x, (|outDistQ (fun p => A.C.readout (f p)) (Gf + Bf) x -
            outDistQ (fun p => A.C.readout (f p)) Gf x| +
          |outDistQ (fun p => A.C.readout (f p)) Gf x - A.adaptLaw ρ x|) := by
        gcongr with x
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (ε * (2 * (1 + ε) + ε) + ε * (2 + ε)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb'
    _ = 2 * ε * (1 + ε) := by ring

/-- **Theorem 15.5 with feed-forward on a bath-entangled encoded input at `q₀ ≤ 1 / 300000`**,
with the input density matrix named (`34.95×` above `1 / 10484640`). -/
theorem statDist_ff_ent_aux_refined (A : FCircuit Out) {n : ℕ}
    (ψ : Fin n → (A.C.Q → F2) → ℂ) (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H}
    (he : Orthonormal ℂ e) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : ρ = ∑ k, vecMulVec (ψ k) (star (ψ k))) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) (N : FFNoise (ilevel A ρ L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) :
    statDist (outDistQ (fun p => A.C.readout ((ilevel A ρ L).dec
        (regRec (ilevel A ρ L).B.prog p.1)))
        (N.evolution (∑ k, vec 0 (encN A ρ L (ψ k)) (e k))))
      (A.adaptLaw ρ) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1)) :=
  statDist_ff_ent_aux_of_badBound A ψ hψ he hρ L
    (sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohRefined_pos hq₀ L))))
    (fun Wt hW => norm_sum_cbadN_ne_le_refined A ρ L hq₀ hle Wt hW) N hN hB

/-- **Theorem 15.5 with feed-forward on a bath-entangled encoded input** (`q₀ ≤ 1 / 300000`). -/
theorem statDist_ff_ent_refined (A : FCircuit Out) {n : ℕ} (ψ : Fin n → (A.C.Q → F2) → ℂ)
    (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H} (he : Orthonormal ℂ e) (L : ℕ) {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000)
    (N : FFNoise (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) :
    statDist (outDistQ (fun p => A.C.readout ((ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
        (regRec (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog p.1)))
        (N.evolution (∑ k, vec 0 (encN A (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k))))
      (A.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k)))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1)) :=
  statDist_ff_ent_aux_refined A ψ hψ he rfl L hq₀ hle N hN hB

/-- **Theorem 15.5 with feed-forward on any initial state within `η`** (`q₀ ≤ 1 / 300000`). -/
theorem statDist_ff_ent_of_near_refined (A : FCircuit Out) {n : ℕ}
    (ψ : Fin n → (A.C.Q → F2) → ℂ) (hψ : ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1) {e : Fin n → H}
    (he : Orthonormal ℂ e) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : ρ = ∑ k, vecMulVec (ψ k) (star (ψ k))) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) (N : FFNoise (ilevel A ρ L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) {η : ℝ}
    (Ψ₀ : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - ∑ k, vec 0 (encN A ρ L (ψ k)) (e k)‖ ≤ η) :
    statDist (outDistQ (fun p => A.C.readout ((ilevel A ρ L).dec
        (regRec (ilevel A ρ L).B.prog p.1))) (N.evolution Ψ₀)) (A.adaptLaw ρ) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1)) +
        η * (2 + η) / 2 := by
  have hg := igood_level (hρ ▸ isDensity_mix A ψ hψ) L
  set v : StateSp (Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q) H :=
    ∑ k, vec 0 (encN A ρ L (ψ k)) (e k) with hv
  set f := fun p : Cfg (ilevel A ρ L).B.L (ilevel A ρ L).B.Q => A.C.readout
      ((ilevel A ρ L).dec (regRec (ilevel A ρ L).B.prog p.1)) with hf
  have h1 := statDist_ff_ent_aux_refined A ψ hψ he hρ L hq₀ hle N hN hB
  have hv1 : ‖N.evolution v‖ = 1 := by
    rw [N.norm_evolution hg hN (ClearOff.sum _ fun k _ => vec_zero_clearOff _ _)]
    have h := norm_sq_sum_vec A ρ ψ he L
    rw [hψ] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hd : ‖N.evolution (Ψ₀ - v)‖ ≤ η :=
    (N.evolution.le_opNorm _).trans (by
      calc ‖N.evolution‖ * ‖Ψ₀ - v‖ ≤ 1 * η :=
            mul_le_mul (N.norm_evolution_le hg) hΨ₀ (norm_nonneg _) zero_le_one
        _ = η := one_mul η)
  have hη : 0 ≤ η := (norm_nonneg _).trans hΨ₀
  have h2 := sum_abs_outDistQ_add_sub_le f (N.evolution v) (N.evolution (Ψ₀ - v))
  rw [← map_add, add_sub_cancel, hv1] at h2
  have h3 : ‖N.evolution (Ψ₀ - v)‖ * (2 * 1 + ‖N.evolution (Ψ₀ - v)‖) ≤ η * (2 + η) := by
    have h0 := norm_nonneg (N.evolution (Ψ₀ - v))
    generalize ‖N.evolution (Ψ₀ - v)‖ = x at h0 hd ⊢
    calc x * (2 * 1 + x) ≤ η * (2 * 1 + x) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ η * (2 + η) := mul_le_mul_of_nonneg_left (by linarith only [hd]) hη
  have htri : statDist (outDistQ f (N.evolution Ψ₀)) (A.adaptLaw ρ) ≤
      1 / 2 * ∑ o, |outDistQ f (N.evolution Ψ₀) o - outDistQ f (N.evolution v) o| +
        statDist (outDistQ f (N.evolution v)) (A.adaptLaw ρ) := by
    unfold statDist
    rw [← mul_add, ← sum_add_distrib]
    gcongr with o
    exact abs_sub_le _ _ _
  refine htri.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  generalize statDist (outDistQ f (N.evolution v)) (A.adaptLaw ρ) = a at h1 ⊢
  generalize 1 / 2 * ∑ o, |outDistQ f (N.evolution Ψ₀) o - outDistQ f (N.evolution v) o| = b
    at h4 ⊢
  generalize (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1 = e
    at h1 ⊢
  linarith only [h1, h4]

/-- **The overhead of Theorem 15.5 with feed-forward at `0 < q ≤ 1 / 300000`**. -/
theorem exists_level_polylog_refined {Out : Type} (A : FCircuit Out) {q : ℝ} (hq : 0 < q)
    (hle : q ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, 2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q L) ^ Fintype.card A.C.L - 1)) ≤
        4 * δ ∧
      ∀ ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ, (Fintype.card (ilevel A ρ L).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (cohRefined * δ)) /
          Real.log (1 / (cohRefined * q))) ^ Real.logb 2 450 * Fintype.card A.C.L := by
  have hq1 : q < 1 / cohRefined := by
    rw [← thresholdRate_cohRefined]
    exact hle.trans_lt lt_thresholdRate_cohRefined
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (cohRefined * δ)) /
    Real.log (1 / (cohRefined * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, ?_, fun ρ => ?_⟩
  · have hcq : cohRefined * q < 1 := by
      have := (lt_div_iff₀ cohRefined_pos).mp hq1
      rwa [mul_comm] at this
    have he := CoherentTower.one_add_towerRate_pow_sub_one_le cohRefined_pos (Fintype.card A.C.L)
      hq hcq hδ hδ1
    set ε := (1 + NonMarkovianLevel.towerRate cohRefined 1 q ⌈Real.logb 2 x⌉₊) ^
      Fintype.card A.C.L - 1
    have hε0 : 0 ≤ ε := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohRefined_pos hq.le _)))
    nlinarith
  · have h1 : (Fintype.card (ilevel A ρ ⌈Real.logb 2 x⌉₊).B.L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card A.C.L := by
      exact_mod_cast card_ilevel_le ρ _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

/-- **Theorem 15.5 with feed-forward on bath-entangled encoded inputs, with polylogarithmic
overhead at `0 < q ≤ 1 / 300000`** (`34.95×` above `1 / 10484640`). -/
theorem exists_level_polylog_statDist_ff_ent_refined (A : FCircuit Out) {q : ℝ} (hq : 0 < q)
    (hle : q ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (n : ℕ) (ψ : Fin n → (A.C.Q → F2) → ℂ), ∑ k, ∑ y, ‖ψ k y‖ ^ 2 = 1 →
      ∀ e : Fin n → H, Orthonormal ℂ e →
      ∀ N : FFNoise (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L) H q,
        (∀ κ, (N.N κ).IsIsometric) → (∀ κ, (N.N κ).BathIndep) →
          statDist (outDistQ (fun p => A.C.readout
              ((ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).dec
              (regRec (ilevel A (∑ k, vecMulVec (ψ k) (star (ψ k))) L).B.prog p.1)))
              (N.evolution
                (∑ k, vec 0 (encN A (∑ k, vecMulVec (ψ k) (star (ψ k))) L (ψ k)) (e k))))
            (A.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k)))) ≤ 4 * δ) ∧
      ∀ ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ, (Fintype.card (ilevel A ρ L).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (cohRefined * δ)) /
          Real.log (1 / (cohRefined * q))) ^ Real.logb 2 450 * Fintype.card A.C.L := by
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_refined A hq hle hδ hδ1
  exact ⟨L, fun n ψ hψ e he N hN hB =>
    (statDist_ff_ent_refined A ψ hψ he _ hq.le hle N hN hB).trans hL, hcard⟩

end RefinedFF

end QEnt

/-! ### 3. Feed-forward tower (`QFF`) and `T`-gate injection at `1 / 300000` -/

namespace QFF

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QEnt

section Refined

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 for Clifford circuits with classical feed-forward on encoded inputs**
(`q₀ ≤ 1 / 300000`, `34.95×` above `1 / 10484640`). -/
theorem statDist_ff_le_refined (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000)
    (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
        (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
      (A.adaptLaw (vecMulVec ψ (star ψ))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1)) := by
  have h := statDist_ff_ent_aux_refined A (fun _ : Fin 1 => ψ) (by simpa using hψ)
    (orthonormal_const hn₀) (ρ := vecMulVec ψ (star ψ)) (by simp) L hq₀ hle N hN hB
  simpa only [Fin.sum_univ_one] using h

/-- **Theorem 15.5 with feed-forward on imperfect encoded inputs** (`q₀ ≤ 1 / 300000`). -/
theorem statDist_ff_le_of_near_refined (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000)
    (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    {η : ℝ} (Ψ₀ : StateSp (Cfg (ilevel A (vecMulVec ψ (star ψ)) L).B.L
      (ilevel A (vecMulVec ψ (star ψ)) L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀‖ ≤ η) :
    statDist (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1))) (N.evolution Ψ₀))
      (A.adaptLaw (vecMulVec ψ (star ψ))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1)) +
        η * (2 + η) / 2 :=
  statDist_ff_ent_of_near_refined A (fun _ : Fin 1 => ψ) (by simpa using hψ)
    (orthonormal_const hn₀) (by simp) L hq₀ hle N hN hB Ψ₀
    (by simpa only [Fin.sum_univ_one] using hΨ₀)

/-- **Theorem 15.5 with feed-forward, the threshold at `q₀ ≤ 1 / 300000`**. -/
theorem exists_level_statDist_ff_le_refined (A : FCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ∀ N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀, (∀ κ, (N.N κ).IsIsometric) →
        (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
              (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
              (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
            (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ δ := by
  have hth : q₀ < thresholdRate cohRefined 1 := hle.trans_lt lt_thresholdRate_cohRefined
  set η := min 1 (δ / 4)
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohRefined_pos one_ne_zero hq₀ hth
    (Fintype.card A.C.L) hη0
  refine ⟨L₀, fun L hL ψ hψ N hN hB h₀ hn₀ => ?_⟩
  refine (statDist_ff_le_refined A hψ L hq₀ hle N hN hB h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card A.C.L - 1
  have he : e < η := hL₀ L hL
  have he0 : 0 ≤ e := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohRefined_pos hq₀ L)))
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η ≤ δ / 4 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 with feed-forward and polylogarithmic overhead at `0 < q ≤ 1 / 300000`**. -/
theorem exists_level_polylog_statDist_ff_refined (A : FCircuit Out) {q : ℝ} (hq : 0 < q)
    (hle : q ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ ψ : (A.C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ∀ N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q, (∀ κ, (N.N κ).IsIsometric) →
        (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
              (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
              (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
            (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ 4 * δ) ∧
      ∀ ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ, (Fintype.card (ilevel A ρ L).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (cohRefined * δ)) /
          Real.log (1 / (cohRefined * q))) ^ Real.logb 2 450 * Fintype.card A.C.L := by
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_refined A hq hle hδ hδ1
  exact ⟨L, fun ψ hψ N hN hB h₀ hn₀ =>
    (statDist_ff_le_refined A hψ _ hq.le hle N hN hB h₀ hn₀).trans hL, hcard⟩

/-- **Concrete `T`-gate injection under coherent over-rotations `|θ| ≤ 1 / 300000`**. -/
theorem exists_level_tInj_rot_refined {θ : ℝ} (hθ : |θ| ≤ 1 / 300000) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (fun p => tInj.C.readout ((ilevel tInj rhoA L).dec
          (regRec (ilevel tInj rhoA L).B.prog p.1)))
          ((rotFF (ilevel tInj rhoA L) (igood_level isDensity_rhoA L) H θ).evolution
            (vec 0 (encN tInj rhoA L MTower.psiA) h₀)))
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ δ := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le_refined (H := H) tInj
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans hθ) hδ
  refine ⟨L₀, fun L hL h₀ hn₀ => ?_⟩
  have h := hL₀ L hL MTower.psiA sum_norm_psiA
    (rotFF (ilevel tInj rhoA L) (igood_level isDensity_rhoA L) H θ)
    (fun κ => rotNoise_isIsometric _ θ) (fun κ => rotNoise_bathIndep _ θ) h₀ hn₀
  have e : tInj.adaptLaw (vecMulVec MTower.psiA (star MTower.psiA)) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := tInj_adaptLaw
  rwa [e] at h

/-- **Every Clifford + `T` feed-forward circuit under coherent over-rotations `|θ| ≤ 1 / 300000`**.
-/
theorem exists_level_rot_ff_refined (A : FCircuit Out) {θ : ℝ} (hθ : |θ| ≤ 1 / 300000)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q → F2) → ℂ, ∀ hψ : ∑ y, ‖ψ y‖ ^ 2 = 1, ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
          (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
          ((rotFF (ilevel A (vecMulVec ψ (star ψ)) L)
            (igood_level (MTower.isDensity_pure (v := ψ) hψ) L) H θ).evolution
            (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
        (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ δ := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le_refined (H := H) A
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans hθ) hδ
  refine ⟨L₀, fun L hL ψ hψ h₀ hn₀ => ?_⟩
  exact hL₀ L hL ψ hψ (rotFF (ilevel A (vecMulVec ψ (star ψ)) L)
    (igood_level (MTower.isDensity_pure (v := ψ) hψ) L) H θ) (fun _ => rotNoise_isIsometric _ θ)
    (fun _ => rotNoise_bathIndep _ θ) h₀ hn₀

end Refined

end QFF

/-! ### 4. Magic-state distillation inside the coherent feed-forward tower (`1 / 300000`) -/

namespace QDistill

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF MagicTwirl
  GateTeleportation DistillTower

section Refined

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- **Theorem 15.5 under coherent noise with in-tower distillation at `q₀ ≤ 1 / 300000`**. -/
theorem statDist_distill_ff_le_refined (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) {p : ℝ}
    (hp : 0 ≤ p) (hL : LeafStoch (leafQ A M F) ψ p) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) (N : FFNoise (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    {η : ℝ} (Ψ₀ : StateSp (Cfg (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).B.L
      (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - vec 0 (encN (comp A M F) (vecMulVec ψ (star ψ)) L ψ) h₀‖ ≤ η) :
    statDist (outDistQ (fun x => (comp A M F).C.readout
        ((ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).dec
          (regRec (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).B.prog x.1)))
        (N.evolution Ψ₀))
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card (comp A M F).C.L -
          1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohRefined 1 q₀ L) ^ Fintype.card (comp A M F).C.L -
          1)) + η * (2 + η) / 2 +
        2 * Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) :=
  (statDist_triangle _ _ _).trans (add_le_add
    (statDist_ff_le_of_near_refined (comp A M F) hn L hq₀ hle N hN hB h₀ hn₀ Ψ₀ hΨ₀)
    (comp_statDist_le_coh A M F ψ hn hz hp hL))

/-- **Theorem 15.5 under coherent noise for Clifford + `T` circuits with in-tower distillation,
any accuracy, at `q₀ ≤ 1 / 300000`** (`34.95×` above `1 / 10484640`). -/
theorem exists_distill_ff_le_refined {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q ⊕ (Rm × (Fac.depth r).Q) → F2) → ℂ,
      ∑ τ, ‖ψ τ‖ ^ 2 = 1 → (∀ q, (∀ r', M.ι r' ≠ q) → ZeroAt ψ (.inl q)) →
      LeafStoch (leafQ A M (Fac.depth r)) ψ p →
      ∀ N : FFNoise (ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L) H q₀,
        (∀ κ, (N.N κ).IsIsometric) → (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun x => (comp A M (Fac.depth r)).C.readout
            ((ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L).dec
              (regRec (ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L).B.prog x.1)))
            (N.evolution (vec 0 (encN (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L ψ) h₀)))
          (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨r, hr⟩ := exists_mul_pow_two_pow_lt (Nat.cast_nonneg (Fintype.card Rm) : (0 : ℝ) ≤ _)
    (by positivity : (0 : ℝ) ≤ 105 * p) hp (by positivity : (0 : ℝ) < (δ / 4) ^ 2)
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le_refined (H := H) (comp A M (Fac.depth r))
    hq₀ hle (half_pos hδ)
  refine ⟨r, L₀, fun L hL ψ hn hz hLs N hN hB h₀ hn₀ => ?_⟩
  have h1 := hL₀ L hL ψ hn N hN hB h₀ hn₀
  have h2 := comp_statDist_le_coh A M (Fac.depth r) ψ hn hz hp0 hLs
  rw [Fac.dep_depth] at h2
  have h3 := sqrt_distill_le (Rm := Rm) hp0 hδ hr
  refine (statDist_triangle _ ((comp A M (Fac.depth r)).adaptLaw (vecMulVec ψ (star ψ))) _).trans
    ?_
  linarith

/-- **Concrete distilled `T`-gate injection under coherent over-rotations `|θ| ≤ 1 / 300000`**
and raw magic-state over-rotations `105 sin² φ < 1`. -/
theorem exists_tInj_distill_rot_refined {θ : ℝ} (hθ : |θ| ≤ 1 / 300000) {φ : ℝ}
    (hφ : 105 * Real.sin φ ^ 2 < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (fun x => (comp (MInj.withWaits MTower.tInj tMag) tMagicD
          (Fac.depth r)).C.readout
          ((ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
            (vecMulVec (tRaw r φ) (star (tRaw r φ))) L).dec
            (regRec (ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (vecMulVec (tRaw r φ) (star (tRaw r φ))) L).B.prog x.1)))
          ((rotFF (ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (vecMulVec (tRaw r φ) (star (tRaw r φ))) L)
            (igood_level (MTower.isDensity_pure (sum_norm_tRaw r φ)) L) H θ).evolution
            (vec 0 (encN (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (vecMulVec (tRaw r φ) (star (tRaw r φ))) L (tRaw r φ)) h₀)))
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_ff_le_refined (H := H) (MInj.withWaits MTower.tInj tMag)
    tMagicD (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans hθ)
    (sq_nonneg (Real.sin φ)) hφ hδ
  refine ⟨r, L₀, fun L hL h₀ hn₀ => ?_⟩
  have hz : ∀ q, (∀ r', tMagicD.ι r' ≠ q) → ZeroAt (tRaw r φ) (.inl q) := fun q hq =>
    zeroAt_prodIn _ fun y e => gr_ne_inl _ tMagicD (Fac.depth r) hq e
  have hLs : LeafStoch (leafQ (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
      (tRaw r φ) (Real.sin φ ^ 2) :=
    leafStoch_prod (leafQ_injective _ _ _) (fun _ => sum_norm_aRot φ)
      fun _ => (infid_aRot φ).le
  have h1 := h L hL (tRaw r φ) (sum_norm_tRaw r φ) hz hLs
    (rotFF _ (igood_level (MTower.isDensity_pure (sum_norm_tRaw r φ)) L) H θ)
    (fun _ => rotNoise_isIsometric _ θ) (fun _ => rotNoise_bathIndep _ θ) h₀ hn₀
  rwa [DistillTower.tInj_waits_adaptLaw] at h1

end Refined

end QDistill

/-! ### 5. Universal coherent quantum computation & polylogarithmic overhead (`1 / 300000`) -/

namespace QCohU

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF MagicTwirl
  GateTeleportation DistillTower QDistill CDist MagicRealize HilbertMB.MemTower

section UniversalRefined

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Universal Clifford + magic-input threshold for independent coherent noise at
`q₀ ≤ 1 / 300000`** (`34.95×` above `UnitaryThreshold.exists_distill_unitary_le`). -/
theorem exists_distill_unitary_le_refined {Out Rm : Type} [Fintype Out] [DecidableEq Out]
    [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm) {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000) {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q ⊕ (Rm × (Fac.depth r).Q) → F2) → ℂ,
      ∑ τ, ‖ψ τ‖ ^ 2 = 1 → (∀ q, (∀ r', M.ι r' ≠ q) → ZeroAt ψ (.inl q)) →
      LeafStoch (leafQ A M (Fac.depth r)) ψ p →
      ∀ N : UNoise (ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L) H q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp A M (Fac.depth r)) ψ L N.val h₀)
          (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_ff_le_refined (H := H) A M hq₀ hle hp0 hp hδ
  refine ⟨r, L₀, fun L hL ψ hn hz hLs N h₀ hn₀ => ?_⟩
  exact h L hL ψ hn hz hLs N.val N.isIsometric N.bathIndep h₀ hn₀

/-- **Universal Clifford + `T` word threshold for independent coherent noise at
`q₀ ≤ 1 / 300000`** (`34.95×` above `threshold_word_encRaw`). -/
theorem threshold_word_encRaw_refined {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 300000) {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1)
    (gl : List (RGate ι)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) → (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) H q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L N.val h₀)
          (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_unitary_le_refined (H := H) (ccirc gl.get) (cmag gl.get)
    hq₀ hle hp0 hp hδ
  refine ⟨r, L₀, fun L hL a ha hinf N h₀ hn₀ => ?_⟩
  have hz : ∀ q, (∀ r', (cmag gl.get).ι r' ≠ q) → ZeroAt (wRaw gl r a) (.inl q) := fun q hq =>
    zeroAt_prodIn _ fun y e => gr_ne_inl _ (cmag gl.get) (Fac.depth r) hq e
  have h1 := h L hL (wRaw gl r a) (sum_norm_wRaw gl r ha) hz
    (leafStoch_prod (leafQ_injective _ _ _) ha hinf) N h₀ hn₀
  rwa [adaptLaw_cmag] at h1

/-- **Systematic coherent over-rotations on every Clifford + `T` word at `θ₀ ≤ 1 / 300000`**
(Section 15.8.2, `34.95×` above `threshold_word_rot_encRaw`). -/
theorem threshold_word_rot_encRaw_refined {ι : Type} [Fintype ι] [DecidableEq ι] {θ₀ : ℝ}
    (hθ0 : 0 ≤ θ₀) (hθ₀ : θ₀ ≤ 1 / 300000) {φ : ℝ} (hφ : 105 * Real.sin φ ^ 2 < 1)
    (gl : List (RGate ι)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀,
      ∀ θ : (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r fun _ => aRot φ) (star (wRaw gl r fun _ => aRot φ))) L).B.L → ℝ,
      ∀ hθ : (∀ l, |θ l| ≤ θ₀), ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
            (wRaw gl r fun _ => aRot φ) L
            (UNoise.rot H (igood_level (MTower.isDensity_pure
              (sum_norm_wRaw gl r fun _ => sum_norm_aRot φ)) L) hθ0 θ hθ).val h₀)
          (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := threshold_word_encRaw_refined (H := H) hθ0 hθ₀ (sq_nonneg (Real.sin φ))
    hφ gl hδ
  exact ⟨r, L₀, fun L hL θ hθ h₀ hn₀ => h L hL (fun _ => aRot φ) (fun _ => sum_norm_aRot φ)
    (fun _ => (infid_aRot φ).le) (UNoise.rot H _ hθ0 θ hθ) h₀ hn₀⟩

/-- **Universal finite-gate-set threshold for independent coherent noise at `q₀ ≤ 1 / 300000`**
(Section 15.8.2 with Section 15.1.1, `34.95×` above `threshold_gateSet_encRaw`). -/
theorem threshold_gateSet_encRaw_refined {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)]
    [∀ g, DecidableEq (ν g)] [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 300000) {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
      (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧
      ∃ r L₀, ∀ L ≥ L₀, ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) → (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) H q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L N.val h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, L₀, h⟩ := threshold_word_encRaw_refined (H := H) hq₀ hle hp0 hp gl (half_pos hδ)
  refine ⟨gl, hlen, r, L₀, fun L hL a ha hinf N h₀ hn₀ => ?_⟩
  have h1 := h L hL a ha hinf N h₀ hn₀
  linarith [statDist_triangle (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
    (wRaw gl r a) L N.val h₀) (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

omit [Nontrivial H] in
/-- Size bound for `cohRefined`: maps `T ≤ C₂ (log Y)^4 T₀` to `K T₀ (log Y)^13`. -/
theorem exists_size_le_refined {q C₂ : ℝ} (hq : 0 < q) (hle : q ≤ 1 / 300000) (hC₂ : 0 ≤ C₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ T₀ T : ℝ}, 0 < δ → 0 ≤ T₀ → 0 ≤ T →
      T ≤ C₂ * Real.log (2 + T₀ / δ) ^ 4 * T₀ →
      450 * max 1 (Real.log (Real.exp 1 * T / (cohRefined * (δ / 8))) /
          Real.log (1 / (cohRefined * q))) ^ Real.logb 2 450 * T ≤
        K * T₀ * Real.log (2 + T₀ / δ) ^ 13 := by
  have hq1 : q < 1 / cohRefined := by
    rw [← thresholdRate_cohRefined]
    exact hle.trans_lt lt_thresholdRate_cohRefined
  have hcq : cohRefined * q < 1 := by
    have := (lt_div_iff₀ cohRefined_pos).mp hq1
    rwa [mul_comm] at this
  have hc0 : 0 < cohRefined := cohRefined_pos
  set d := Real.log (1 / (cohRefined * q)) with hd
  have hd0 : 0 < d := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set c₀ := 8 * Real.exp 1 * (C₂ + 1) / cohRefined with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set C₄ := 2 + (2 * c₀ + 5) / d with hC₄
  refine ⟨450 * C₄ ^ 9 * C₂, by positivity, fun {δ T₀ T} hδ hT₀ hT hTle => ?_⟩
  set Y := 2 + T₀ / δ with hY
  have hY2 : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hTY : T₀ / δ ≤ Y := le_add_of_nonneg_left (by norm_num)
  set y := Real.log Y with hy
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := Real.log_le_log two_pos hY2
  have hy0 : 0 < y := by linarith
  rcases hT.eq_or_lt with rfl | hT0
  · rw [mul_zero]; positivity
  set Z := Real.exp 1 * T / (cohRefined * (δ / 8)) with hZ
  have hZ0 : 0 < Z := by positivity
  have hZle : Z ≤ c₀ * y ^ 4 * Y := by
    have e : Z = 8 * Real.exp 1 / cohRefined * (T / δ) := by rw [hZ]; field_simp
    have h1 : T / δ ≤ (C₂ + 1) * y ^ 4 * (T₀ / δ) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hδ.le
      nlinarith [pow_pos hy0 4]
    have h2 : (C₂ + 1) * y ^ 4 * (T₀ / δ) ≤ (C₂ + 1) * y ^ 4 * Y :=
      mul_le_mul_of_nonneg_left hTY (by positivity)
    rw [e, hc₀]
    calc 8 * Real.exp 1 / cohRefined * (T / δ)
        ≤ 8 * Real.exp 1 / cohRefined * ((C₂ + 1) * y ^ 4 * Y) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 8 * Real.exp 1 * (C₂ + 1) / cohRefined * y ^ 4 * Y := by ring
  have hlogZ : Real.log Z ≤ (2 * c₀ + 5) * y := by
    calc Real.log Z ≤ Real.log (c₀ * y ^ 4 * Y) := Real.log_le_log hZ0 hZle
      _ = Real.log c₀ + 4 * Real.log y + y := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      _ ≤ (2 * c₀ + 5) * y := by
        have h1 := Real.log_le_sub_one_of_pos hc₀0
        have h2 := Real.log_le_sub_one_of_pos hy0
        nlinarith
  have hx : max 1 (Real.log Z / d) ≤ C₄ * y := by
    refine max_le (by
      have : (2 : ℝ) ≤ C₄ := le_add_of_nonneg_right (by positivity)
      nlinarith) ?_
    calc Real.log Z / d ≤ (2 * c₀ + 5) * y / d := div_le_div_of_nonneg_right hlogZ hd0.le
      _ = (2 * c₀ + 5) / d * y := by ring
      _ ≤ C₄ * y := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hy0.le
  have hx1 : 1 ≤ max 1 (Real.log Z / d) := le_max_left _ _
  have hθ : Real.logb 2 450 ≤ 9 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]; norm_num
  have hx9 : max 1 (Real.log Z / d) ^ Real.logb 2 450 ≤ (C₄ * y) ^ 9 := by
    calc max 1 (Real.log Z / d) ^ Real.logb 2 450 ≤ max 1 (Real.log Z / d) ^ (9 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hθ
      _ = max 1 (Real.log Z / d) ^ 9 := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (C₄ * y) ^ 9 := pow_le_pow_left₀ (by linarith) hx 9
  calc 450 * max 1 (Real.log Z / d) ^ Real.logb 2 450 * T
      ≤ 450 * (C₄ * y) ^ 9 * (C₂ * y ^ 4 * T₀) :=
        mul_le_mul (by linarith) hTle hT (by positivity)
    _ = 450 * C₄ ^ 9 * C₂ * T₀ * y ^ 13 := by ring

/-- **Universal Clifford + `T` word threshold with polylogarithmic overhead at `q₀ ≤ 1 / 300000`**
(Section 15.8.2 with Theorem 15.5, `K (k + 2 m) log (2 + (k + 2 m) / δ) ^ 13` locations,
`34.95×` above `threshold_word_polylog_encRaw`). -/
theorem threshold_word_polylog_encRaw_refined {q₀ : ℝ} (hle : q₀ ≤ 1 / 300000) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι))
      {δ : ℝ}, 0 < δ → ∃ r L : ℕ,
      (∀ ρ, (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ρ L).B.L
          : ℝ) ≤ FProg.polyBound K 13 (gl.length + 2 * Fintype.card ι) δ) ∧
      ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) → (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) H q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L N.val h₀)
          (FProg.wordLaw gl) ≤ δ := by
  set q := max q₀ (1 / (2 * 300000)) with hqdef
  have hq : 0 < q := lt_max_of_lt_right (by norm_num)
  have hqle : q ≤ 1 / 300000 := max_le hle (by norm_num)
  have hqq : q₀ ≤ q := le_max_left _ _
  obtain ⟨C, hC, hrounds⟩ := exists_rounds_le hp0 hp
  obtain ⟨K₁, hK₁, hsz⟩ := exists_size_le_refined hq hqle
    (by positivity : (0 : ℝ) ≤ 20 * C + 64)
  refine ⟨max K₁ (24 * 2 ^ 13), le_max_of_le_left hK₁, fun {ι} _ _ gl δ hδ => ?_⟩
  set k := gl.length with hk
  set m := Fintype.card ι with hm
  have hY2 : (2 : ℝ) ≤ 2 + (k + 2 * m) / δ := le_add_of_nonneg_right (by positivity)
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ Real.log (2 + (k + 2 * m) / δ) := Real.log_le_log two_pos hY2
  have hyh : 1 / 2 ≤ Real.log (2 + (k + 2 * m) / δ) := by linarith
  have hy4 : 1 ≤ 16 * Real.log (2 + (k + 2 * m) / δ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hyh 4; linarith
  have hy0 : 0 ≤ Real.log (2 + (k + 2 * m) / δ) ^ 13 := pow_nonneg (by linarith) 13
  have hpb : FProg.polyBound (max K₁ (24 * 2 ^ 13)) 13 (gl.length + 2 * Fintype.card ι) δ =
      max K₁ (24 * 2 ^ 13) * (k + 2 * m) * Real.log (2 + (k + 2 * m) / δ) ^ 13 := by
    unfold FProg.polyBound; push_cast; rfl
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · obtain ⟨r, hr1, hr2⟩ := hrounds k m hδ
    have hη : 0 < δ / 8 := by positivity
    obtain ⟨L, hstat, hsize⟩ := exists_level_polylog_statDist_ff_refined (H := H)
      (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) hq hqle hη (by linarith)
    have hT := card_comp_ccirc_le gl r
    refine ⟨r, L, fun ρ => ?_, fun a ha hinf N h₀ hn₀ => ?_⟩
    · rw [hpb]
      refine (hsize ρ).trans ?_
      have hT2 : (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L : ℝ) ≤
          (20 * C + 64) * Real.log (2 + (k + 2 * m) / δ) ^ 4 * (k + 2 * m) := by
        refine hT.trans ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ 20 * k by positivity)
        have h2 := mul_le_mul_of_nonneg_left hy4 (show (0 : ℝ) ≤ 4 * (k + 2 * m) by positivity)
        have h3 : 0 ≤ C * Real.log (2 + (k + 2 * m) / δ) ^ 4 * (2 * m) := by positivity
        nlinarith
      refine (hsz hδ (by positivity) (Nat.cast_nonneg _) hT2).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hy0
    · have hψ := sum_norm_wRaw gl r ha
      have h1 : statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L
          N.val h₀) _ ≤ _ :=
        hstat (wRaw gl r a) hψ (N.mono hqq).val (N.mono hqq).isIsometric (N.mono hqq).bathIndep
          h₀ hn₀
      have hz : ∀ x, (∀ r', (cmag gl.get).ι r' ≠ x) → ZeroAt (wRaw gl r a) (.inl x) :=
        fun x hx => zeroAt_prodIn _ fun y e => gr_ne_inl _ (cmag gl.get) (Fac.depth r) hx e
      have h2 := comp_statDist_le_coh (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wRaw gl r a)
        hψ hz hp0 (leafStoch_prod (leafQ_injective _ _ _) ha hinf)
      rw [Fac.dep_depth, adaptLaw_cmag] at h2
      have hr' : (Fintype.card (TIdx gl.get) : ℝ) * (105 * p) ^ (2 ^ r) < (δ / 4) ^ 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast card_TIdx_le gl.get)
          (by positivity)) hr1
      have h3 := sqrt_distill_le (Rm := TIdx gl.get) hp0 hδ hr'
      have h4 := statDist_triangle (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (wRaw gl r a) L N.val h₀)
        ((comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).adaptLaw
          (vecMulVec (wRaw gl r a) (star (wRaw gl r a)))) (FProg.wordLaw gl)
      linarith
  · refine ⟨0, 0, fun ρ => ?_, fun a ha hinf N h₀ hn₀ => ?_⟩
    · rw [hpb]
      have h1 := card_ilevel_le ρ 0 (A := comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0))
      rw [pow_zero, one_mul] at h1
      have h2 := card_comp_ccirc_le gl 0
      have h1' : (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0)) ρ
          0).B.L : ℝ) ≤ Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0)).C.L := by
        exact_mod_cast h1
      have hy13 : 1 ≤ 2 ^ 13 * Real.log (2 + (k + 2 * m) / δ) ^ 13 := by
        have := pow_le_pow_left₀ (by norm_num) hyh 13; norm_num at this; linarith
      have hK : (24 * 2 ^ 13 : ℝ) ≤ max K₁ (24 * 2 ^ 13) := le_max_right _ _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      rw [pow_zero, mul_one] at h2
      have h5 := mul_le_mul_of_nonneg_left hy13 (show (0 : ℝ) ≤ 24 * (k + 2 * m) by positivity)
      have h6 := mul_le_mul_of_nonneg_right hK
        (mul_nonneg (show (0 : ℝ) ≤ k + 2 * m by positivity) hy0)
      nlinarith
    · have hP := isProbDist_ffLaw (H := H) (comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0))
        (sum_norm_wRaw gl 0 ha) 0 N.val N.isIsometric hn₀
      exact (statDist_le_one hP (FProg.isProbDist_wordLaw gl)).trans hδ1

/-- **Universal finite-gate-set threshold with polylogarithmic overhead at `q₀ ≤ 1 / 300000`**
(Section 15.8.2 with Theorem 15.5 and Section 15.1.1,
`K (n + 2 m) log (2 + (n + 2 m) / δ) ^ 17` locations, `34.95×` above
`threshold_gateSet_polylog_encRaw`). -/
theorem threshold_gateSet_polylog_encRaw_refined {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)]
    [∀ g, DecidableEq (ν g)] [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) {q₀ : ℝ}
    (hle : q₀ ≤ 1 / 300000) {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {δ : ℝ}, 0 < δ → ∃ (gl : List (RGate ι)) (r L : ℕ),
      (∀ ρ, (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ρ L).B.L
          : ℝ) ≤ FProg.polyBound K 17 (c.length + 2 * Fintype.card ι) δ) ∧
      ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) → (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) H q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L N.val h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K₁, hK₁, hword⟩ := threshold_word_polylog_encRaw_refined (H := H) hle hp0 hp
  obtain ⟨K, hK, hcomp⟩ := FProg.polyBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, L, hsize, hstat⟩ := hword gl (half_pos hδ)
  refine ⟨gl, r, L, fun ρ => (hsize ρ).trans ?_, fun a ha hinf N h₀ hn₀ => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm | hm
    · have hι : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
      have hgl0 : gl = [] := by
        cases gl with
        | nil => rfl
        | cons g _ =>
          cases g with
          | had j | t j | tdg j | cx j _ _ => exact (IsEmpty.false j).elim
      have h1 : (1 : ℝ) ≤ 2 + ((c.length + 2 * Fintype.card ι : ℕ) : ℝ) / δ := by
        have : (0 : ℝ) ≤ ((c.length + 2 * Fintype.card ι : ℕ) : ℝ) / δ := by positivity
        linarith
      rw [hgl0, hm]
      unfold FProg.polyBound
      rw [hm] at h1
      simp only [List.length_nil, mul_zero, add_zero, Nat.cast_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (pow_nonneg (Real.log_nonneg h1) 17)
    · exact hcomp c.length gl.length (Fintype.card ι) hm hδ hlen
  · linarith [hstat a ha hinf N h₀ hn₀, statDist_triangle (ffLaw (comp (ccirc gl.get)
      (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L N.val h₀)
      (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end UniversalRefined

end QCohU
