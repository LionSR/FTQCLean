/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MalignantPairsOverlapping
import FTQCLean.FT.Tower.Clifford.Malignant
import FTQCLean.FT.Tower.Coherent.Clifford.ExactStatDist

/-!
# Coherent non-Markovian Clifford tower with pruned malignant pairs (`> 1 / 236200`)

`FTQCLean.FT.Tower.Coherent.Clifford.Exact` proves Gottesman's Theorem 15.5 for the 7-qubit Steane
Clifford tower (`STower.towerS`, supporting all Clifford gates `H`, `S`, `S†`, `CNOT`, `prep`,
`meas`, `wait`) under coherent non-Markovian noise with a shared bath up to
`1 / cohX ≈ 1 / 344291` by counting all `C(810, 2) = 327645` pairs in each exRec.

`FTQCLean.FT.Tower.Clifford.Malignant` proves that idle padding sites of `sft C` are inert for the
Born-rule outcome distribution (`STower.inert_sft_idle`) and that the refined malignant pairs
without idle sites (`STower.prunedPairs`) number at most `231681` per location
(`STower.card_prunedPairs_le`), removing both idle-site pairs and the `2 C(180, 2)` pairs inside a
single trailing EC gadget.

This file wires `MalignantPairsOverlapping.isLocallyBounded_badCrit_of_witness` directly into the
Clifford tower `STower.towerS` with `STower.prunedPairs` (`A = 810`, `B = 231681`), raising the
unconditional coherent non-Markovian threshold for **every Clifford circuit** (`H`, `S`, `S†`
included) from `1 / 344291` to

`1 / 236200 ≈ 4.234 × 10⁻⁶`

(`1.458×` higher than `CoherentCliffordExact`, `44.4×` higher than `CoherentCliffordTower`'s
`1 / 10484640`, and within `1.9%` of the Pauli-stochastic pruned threshold `1 / 231681`), together
with explicit polylogarithmic overhead, deterministic-answer statistical-distance bounds, and
concrete coherent over-rotations `exp(-i θ Z)` for every `|θ| ≤ 1 / 236200`.

## Main definitions

* `QCoh.Pruned.badP`, `QCoh.Pruned.cbadP`: one-level and level-`m` bad-location maps of the
  Clifford tower after dropping inert idle sites.
* `QCoh.Pruned.cohPruned`: effective power-law constant `< 236200`.

## Main statements

* `QCoh.Pruned.isLocallyBounded_badP`: one-level exact-coefficient overlapping malignant-pair
  reduction (`A = 810`, `B = 231681`).
* `QCoh.Pruned.cohPruned_lt`: `cohPruned < 236200`.
* `QCoh.Pruned.wrongProbQ_tower_pruned_le`, `QCoh.Pruned.exists_level_wrongProbQ_pruned`,
  `QCoh.Pruned.exists_level_polylog_pruned`: Theorem 15.5 with polylogarithmic overhead for every
  Clifford circuit under coherent non-Markovian noise below `1 / 236200`.
* `QCoh.Pruned.statDist_tower_le_det_pruned`, `QCoh.Pruned.exists_level_statDist_le_det_pruned`,
  `QCoh.Pruned.exists_level_polylog_statDist_det_pruned`: statistical-distance and polylogarithmic
  overhead theorems for deterministic Clifford answers below `1 / 236200`.
* `QCoh.Pruned.phaseMinus_rot_statDist_pruned`: concrete coherent over-rotations `exp(-i θ Z)` on
  `S² H |0⟩` for every `|θ| ≤ 1 / 236200`.

## Restriction

As in `CoherentCliffordExact` and `CoherentCSSSemantic`, the pruned threshold applies to the
impossible-outcome probability `wrongProbQ` for arbitrary Clifford circuits and to full
statistical distance `statDist` for deterministic-answer Clifford circuits (for arbitrary
random-outcome Clifford circuits in `statDist`, the best proved coherent threshold remains
`1 / cohX > 1 / 344292` in `FT/Tower/Coherent/Clifford/ExactStatDist.lean`, because `LiftSymp` uses
`badX` on all sites).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4 (Definition 14.7, Theorem 14.7), Section 15.8.3 (Theorem 15.5, Lemma 15.7);
P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 11.5 (Lemma 10).
-/

open Finset

namespace QCoh

namespace Pruned

open CSSTower HTower STower CoherentTower

/-! ### Pruned bad locations along the Clifford tower -/

section Tower

variable {Out : Type}

/-- One-level pruned bad locations of `FT(D')`: `badX` applied to the non-idle faulty sites. -/
noncomputable def badP (D : STower.Circuit Out) (Φ : Finset (CSSTower.Site D.fixC.prog)) :
    Finset D.L :=
  badX D.fixC.nodup (dropIdle D.fixC.prog Φ)

/-- Multi-level pruned bad locations along `STower.towerS C`. -/
noncomputable def cbadP (C : STower.Circuit Out) :
    (m : ℕ) → Finset (towerS C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadP C m (badP (towerS C m) Φ)

/-- **Iterated Lemma 14.5 with inert idle-site pruning**: Pauli faults confined to a fault path
with `cbadP C m Φ = ∅` preserve the exact ideal Born-rule outcome distribution of `C`. -/
theorem bornLaw_eq_of_cbadP_eq_empty [DecidableEq Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) :
    ∀ (m : ℕ) (Φ : Finset (towerS C m).L) (F : (towerS C m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadP C m Φ = ∅ → (towerS C m).bornLaw F = C.bornLaw 0
  | 0, Φ, F, hF, h => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    have hD := prepFirstH_towerS C hC m
    have hF' := zeroIdle_eq_zero (P := (towerS C m).fixC.prog) hF
    obtain ⟨G, hG, hlaw⟩ := bornLaw_sft (towerS C m).fixC
      (CSSTower.prepFirstS_fixC (towerS C m).toHCircuit.toCircuit hD.prepFirst)
      (Φ := dropIdle (towerS C m).fixC.prog Φ) hF'
    have h1 := bornLaw_eq_of_cbadP_eq_empty C hC m _ G hG h
    have hinert : (sft (towerS C m).fixC).bornLaw (zeroIdle (towerS C m).fixC.prog F) =
        (sft (towerS C m).fixC).bornLaw F :=
      inert_sft_idle (towerS C m).fixC _ _ fun s hs => zeroIdle_of_not F hs
    change (towerS C m).fixC.bornLaw G = (sft (towerS C m).fixC).bornLaw
      (zeroIdle (towerS C m).fixC.prog F) at hlaw
    change (sft (towerS C m).fixC).bornLaw F = C.bornLaw 0
    rw [← hinert, ← hlaw, (towerS C m).bornLaw_fixC hD G, h1]

/-! ### Exact-coefficient witness property for `prunedPairs` on truncated exRecs -/

private theorem faultsIn_dropIdle {Q L : Type} [DecidableEq Q] [DecidableEq L]
    {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (Φ : Finset (CSSTower.Site P)) (j : L)
    (cut : Lnk P → Bool) :
    (wir hP).faultsIn (Le := Bool × HLoc) (Lg := fun _ => HLoc) (dropIdle P Φ) j cut =
      dropIdle P ((wir hP).faultsIn (Le := Bool × HLoc) (Lg := fun _ => HLoc) Φ j cut) := by
  ext s
  simp only [DagExRec.Wiring.faultsIn, mem_filter, mem_dropIdle]
  tauto

private theorem flagBy_dropIdle {Q L : Type} [DecidableEq Q] [DecidableEq L]
    {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    (Bad₂ : L → (Lnk P → Bool) → Finset (CSSTower.Site P) → Prop)
    [∀ j cut S, Decidable (Bad₂ j cut S)]
    (h : ∀ j cut S, Bad₂ j cut S ↔ 2 ≤ #(dropIdle P S))
    (Φ : Finset (CSSTower.Site P)) (j : L) :
    (wir hP).flagBy (Le := Bool × HLoc) (Lg := fun _ => HLoc)
        (DagExRec.Wiring.countBad 1) (dropIdle P Φ) j =
      (wir hP).flagBy (Le := Bool × HLoc) (Lg := fun _ => HLoc) Bad₂ Φ j := by
  suffices H : ∀ n j, (wir hP).depth - (wir hP).rk j = n →
      (wir hP).flagBy (Le := Bool × HLoc) (Lg := fun _ => HLoc)
        (DagExRec.Wiring.countBad 1) (dropIdle P Φ) j =
      (wir hP).flagBy (Le := Bool × HLoc) (Lg := fun _ => HLoc) Bad₂ Φ j from H _ j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hj
  rw [(wir hP).flagBy_eq, (wir hP).flagBy_eq]
  have hcut : (wir hP).cutBy (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (DagExRec.Wiring.countBad 1) (dropIdle P Φ) j =
      (wir hP).cutBy (Le := Bool × HLoc) (Lg := fun _ => HLoc) Bad₂ Φ j := by
    funext k
    unfold DagExRec.Wiring.cutBy
    split_ifs with hp
    · have hlt := (wir hP).rk_lt k
      rw [hp] at hlt
      have hd := (wir hP).rk_lt_depth ((wir hP).cons k)
      exact ih _ (by omega) _ rfl
    · rfl
  rw [hcut, faultsIn_dropIdle hP Φ j, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, h]

/-- Whenever `T ⊆ badP D Φ` and `j ∈ T`, the truncated exRec `Φ ∩ trR T j` contains a pruned
malignant pair `U ∈ STower.prunedPairs D.fixC.toHCircuit.toCircuit j`. -/
theorem mem_prunedPairs_inter_trR_of_subset_badP (D : STower.Circuit Out)
    {T : Finset D.fixC.L} {Φ : Finset (CSSTower.Site D.fixC.prog)}
    (hT : T ⊆ badP D Φ) {j : D.fixC.L} (hj : j ∈ T) :
    AGPLemma10.MalSetCrit 1 (prunedPairs D.fixC.toHCircuit.toCircuit) j
      (Φ ∩ (wir D.fixC.nodup).trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) T j) := by
  left
  set W := wir D.fixC.nodup
  set Φ' := dropIdle D.fixC.prog Φ
  have hjb : j ∈ badX D.fixC.nodup Φ' := hT hj
  have hcard : 2 ≤ #(W.faultsIn (Le := Bool × HLoc) (Lg := fun _ => HLoc) Φ' j
      (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ' j)) :=
    W.mem_bad_iff.mp hjb
  obtain ⟨U, hUS, hUcard⟩ := exists_subset_card_eq hcard
  have hU_sub_tr : U ⊆ Φ ∩ W.trR (Le := Bool × HLoc) (Lg := fun _ => HLoc) T j := by
    intro s hs
    have hsm := mem_filter.mp (hUS hs)
    have hsΦ : s ∈ Φ := (mem_dropIdle.mp hsm.1).1
    have hscut : s ∈ W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ' j) := W.mem_exRec.mpr hsm.2
    have hanti : W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ' j) ⊆ W.trR T j :=
      W.exRec_anti fun k hk => by
        have hk' : W.prod k = j ∧ W.cons k ∈ T := by simpa [decide_eq_true_iff] using hk
        unfold DagExRec.Wiring.cutOf DagExRec.Wiring.cutBy
        rw [ite_eq_left hk'.1]
        exact W.mem_badBy_iff_flagBy.mp (hT hk'.2)
    exact mem_inter.mpr ⟨hsΦ, hanti hscut⟩
  refine ⟨U, ?_, hU_sub_tr⟩
  have hU_ex : U ⊆ W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j fun _ => false := by
    intro s hs
    have hsm := mem_filter.mp (hUS hs)
    exact W.exRec_anti (fun _ h => absurd h (by simp)) (W.mem_exRec.mpr hsm.2)
  refine mem_prunedPairs.mpr ⟨mem_refinedPairs.mpr ⟨mem_powersetCard.mpr ⟨hU_ex, hUcard⟩,
    fun k hk hUec => ?_⟩, fun s hs => (mem_dropIdle.mp (mem_filter.mp (hUS hs)).1).2⟩
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, -, rfl⟩ := mem_map.mp (hUec hx)
  have hin : W.inExRec j (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ' j)
      (DagExRec.Site.ec k a) = true := (mem_filter.mp (hUS hx)).2
  rw [DagExRec.Wiring.inExRec_ec] at hin
  rcases hin with hc | ⟨-, hcut⟩
  · have := W.rk_lt k
    rw [hk, hc] at this
    exact lt_irrefl _ this
  · have hbad : W.cons k ∈ badX D.fixC.nodup Φ' := by
      refine W.mem_bad_iff.mpr ?_
      have hle : #U ≤ #(W.faultsIn (Le := Bool × HLoc) (Lg := fun _ => HLoc) Φ' (W.cons k)
          (W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ' (W.cons k))) := by
        refine card_le_card fun y hy => ?_
        obtain ⟨b, -, rfl⟩ := mem_map.mp (hUec hy)
        exact mem_filter.mpr ⟨(mem_filter.mp (hUS hy)).1,
          (W.inExRec_ec _ _ k b).mpr (Or.inl rfl)⟩
      omega
    have htrue : W.cutOf (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ' j k = true := by
      unfold DagExRec.Wiring.cutOf DagExRec.Wiring.cutBy
      rw [ite_eq_left hk]
      exact W.mem_badBy_iff_flagBy.mp hbad
    rw [htrue] at hcut
    exact Bool.noConfusion hcut

/-- **One-level exact-coefficient overlapping malignant-pair reduction for `badP`** (`A = 810`,
`B = 231681`, for every Clifford circuit `D`). -/
theorem isLocallyBounded_badP {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (D : STower.Circuit Out) {Wt : Finset (CSSTower.Site D.fixC.prog) → E} {q K : ℝ}
    (hq : 0 ≤ q) (hK : 1 ≤ K) (hW : IsLocallyBounded Wt fun _ => q)
    (hKA : (1 + 2 * K * q) ^ 810 ≤ K) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (badP D) (AddMonoidHom.id E) Wt)
      fun _ => AGPLemma10.overlapRate 810 231681 1 K q := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let Crit : D.fixC.L → Finset (CSSTower.Site D.fixC.prog) → Prop :=
    fun _ S => 2 ≤ #(dropIdle D.fixC.prog S)
  have : ∀ j S, Decidable (Crit j S) := fun _ _ => inferInstanceAs (Decidable (2 ≤ _))
  have hcrit : (badP D : Finset (CSSTower.Site D.fixC.prog) → Finset D.fixC.L) =
      (wir D.fixC.nodup).badCrit Crit := by
    funext Φ
    refine Finset.ext fun (j : D.fixC.L) => ?_
    have h1 := (wir D.fixC.nodup).mem_badBy_iff_flagBy (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (Bad := DagExRec.Wiring.countBad 1) (Φ := dropIdle D.fixC.prog Φ) (j := j)
    have h2 := (wir D.fixC.nodup).mem_badBy_iff_flagBy (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (Bad := fun j _ S => Crit j S) (Φ := Φ) (j := j)
    exact h1.trans ((congrArg (· = true)
      (flagBy_dropIdle D.fixC.nodup (fun j _ S => Crit j S)
        (fun _ _ _ => Iff.rfl) Φ j)).to_iff.trans h2.symm)
  rw [hcrit]
  unfold AGPLemma10.overlapRate
  have : ∀ j S, Decidable (AGPLemma10.MalSetCrit 1
      (prunedPairs D.fixC.toHCircuit.toCircuit) j S) :=
    fun _ _ => Classical.propDecidable _
  refine (wir D.fixC.nodup).isLocallyBounded_badCrit_of_witness Crit
    (AGPLemma10.MalSetCrit 1 (prunedPairs D.fixC.toHCircuit.toCircuit))
    (AGPLemma10.malSetCrit_mono 1 (prunedPairs D.fixC.toHCircuit.toCircuit))
    (fun T Φ hT j hj => mem_prunedPairs_inter_trR_of_subset_badP D (hcrit ▸ hT) hj)
    hq hK hW (fun j => card_exRec_le D.fixC.toHCircuit.toCircuit j _) hKA (by positivity)
    fun v => ?_
  set C := (wir D.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) v fun _ => false
  have hsum :
      ∑ Ξ ∈ C.powerset with AGPLemma10.MalSetCrit 1
          (prunedPairs D.fixC.toHCircuit.toCircuit) v Ξ, (K * q) ^ #Ξ =
      ∑ Ξ ∈ C.powerset with ((∃ P ∈ prunedPairs D.fixC.toHCircuit.toCircuit v, P ⊆ Ξ) ∨
          1 + 2 ≤ #Ξ), (K * q) ^ #Ξ :=
    sum_congr (by ext Ξ; rw [mem_filter, mem_filter]; rfl) fun _ _ => rfl
  rw [hsum]
  exact AGPLemma10.sum_powerset_malSetCrit_le
    (fun P hP => by
      have hm := mem_powersetCard.mp (mem_refinedPairs.mp (mem_prunedPairs.mp hP).1).1
      exact ⟨hm.1, hm.2⟩)
    (card_prunedPairs_le D.fixC.toHCircuit.toCircuit v)
    (card_exRec_le D.fixC.toHCircuit.toCircuit v _) (by positivity)

/-! ### The constant `cohPruned < 236200` (`> 1 / 236200 ≈ 4.234 × 10⁻⁶`) -/

/-- Effective power-law constant for the coherent Clifford tower with pruned malignant pairs
(`A = 810`, `B = 231681`, `K = 1007 / 1000`, `M = 10035 / 10000`, `q₀ = 1 / 236200`). -/
noncomputable def cohPruned : ℝ :=
  AGPLemma10.overlapConst 810 231681 1 (1007 / 1000) (10035 / 10000) (1 / 236200)

theorem cohPruned_pos : 0 < cohPruned :=
  AGPLemma10.overlapConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem small_cohPruned_K :
    (1 + 2 * ((1007 : ℝ) / 1000) * ((1 : ℝ) / 236200)) ^ 810 ≤ (1007 : ℝ) / 1000 :=
  AGPLemma10.one_add_two_mul_pow_le 810 (by norm_num) (by norm_num) (by norm_num)

theorem small_cohPruned_M :
    (1 + ((1007 : ℝ) / 1000) * ((1 : ℝ) / 236200)) ^ 810 ≤ (10035 : ℝ) / 10000 :=
  AGPLemma10.one_add_mul_pow_le 810 (by norm_num) (by norm_num) (by norm_num)

/-- `cohPruned < 236200`, strictly beating `cohX ≈ 344291` by `1.458×`, beating `cohS = 10484640`
by `44.4×`, and sitting within `1.9%` of the Pauli-stochastic pruned count `231681`. -/
theorem cohPruned_lt : cohPruned < 236200 := by
  have h2 : Nat.choose 810 2 = 327645 := by rw [Nat.choose_two_right]
  have h3 : Nat.choose 810 3 = 88245720 := by
    have hrec := Nat.choose_succ_right_eq 810 2
    rw [h2] at hrec
    norm_num at hrec
    omega
  have hch : (Nat.choose 810 3 : ℝ) = 88245720 := by exact_mod_cast h3
  unfold cohPruned AGPLemma10.overlapConst
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl, hch]
  norm_num

theorem lt_thresholdRate_cohPruned : (1 : ℝ) / 236200 < thresholdRate cohPruned 1 := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  have hinv := inv_strictAnti₀ cohPruned_pos cohPruned_lt
  simpa only [one_div] using hinv

/-- Multi-level pushforward of fault-path operators along `STower.towerS C` using pruned malignant
pairs. -/
theorem isLocallyBounded_pushP {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : STower.Circuit Out) :
    ∀ (m : ℕ) (Wt : Finset (towerS C m).L → E) (q : ℝ), 0 ≤ q → q ≤ 1 / 236200 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadP C m Φ = Ω, Wt Φ)
          fun _ => NonMarkovianLevel.towerRate cohPruned 1 q m :=
  AGPLemma10.isLocallyBounded_push_malSet (L := fun m => (towerS C m).L)
    (fun m => badP (towerS C m)) (cbadP C) (fun _ => rfl) (fun _ _ => rfl) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun m _ _ hq hsq hW => isLocallyBounded_badP (towerS C m) hq (by norm_num) hW hsq)
    small_cohPruned_K small_cohPruned_M lt_thresholdRate_cohPruned.le

theorem norm_sum_cbadP_ne_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : STower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200) (m : ℕ)
    (Wt : Finset (towerS C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadP C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_pushP C m Wt q₀ hq₀ hle hW)
  rwa [prod_const, card_univ] at h

end Tower

/-! ### Coherent non-Markovian threshold for every Clifford circuit (`≤ 1 / 236200`) -/

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

omit [Nontrivial H] in
/-- **Level-`L` wrong-outcome bound for arbitrary Clifford fault-path weights** below `1 / 236200`.
-/
theorem wrongProbQ_tower_pruned_le_weights (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200)
    (N : FaultWeights (towerS C L) H q₀) (h₀ : H) :
    wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  set ψ₀ := initVec (towerS C L).L (towerS C L).Q h₀
  set good : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H :=
    ∑ Φ with cbadP C L Φ = ∅, N.W Φ with hgooddef
  set bad : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H :=
    ∑ Φ with cbadP C L Φ ≠ ∅, N.W Φ
  have hev : N.evolution = good + bad := by
    unfold FaultWeights.evolution
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbadP_ne_le C hq₀ hle L N.W N.isLocallyBounded
  have hgood : ∀ p, C.bornLaw 0 (readQ (towerS C L) p) = 0 → good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := N.pauli Φ h₀ p hne
    rw [bornLaw_eq_of_cbadP_eq_empty C hC L Φ F hF (mem_filter.mp hΦ).2] at hpos
    exact lt_irrefl _ (hp ▸ hpos)
  rw [hev]
  have h1 : wrongProbQ C (towerS C L) ((good + bad) ψ₀) =
      ∑ p with C.bornLaw 0 (readQ (towerS C L) p) = 0, ‖bad ψ₀ p‖ ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
  rw [h1]
  calc ∑ p with C.bornLaw 0 (readQ (towerS C L) p) = 0, ‖bad ψ₀ p‖ ^ 2
      ≤ ∑ p, ‖bad ψ₀ p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm ψ₀
    _ ≤ _ := by
        rw [norm_initVec]
        gcongr

/-- **Level-`L` wrong-outcome bound for coherent non-Markovian noise on every Clifford circuit**
(`q₀ ≤ 1 / 236200 ≈ 4.234 × 10⁻⁶`). -/
theorem wrongProbQ_tower_pruned_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200) (N : QNoise (towerS C L) H q₀)
    (h₀ : H) :
    wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  simpa only [QNoise.toFaultWeights_evolution] using
    wrongProbQ_tower_pruned_le_weights C hC L hq₀ hle N.toFaultWeights h₀

/-- **Theorem 15.5 for the coherent Clifford tower with pruned malignant pairs (`≤ 1 / 236200`)**:
every coherent amplitude `q₀ ≤ 1 / 236200` (`≈ 4.234 × 10⁻⁶`, `1.458×` above `1 / 344291` and
`44.4×` above `1 / 10484640`) is unconditionally below threshold for every Clifford circuit. -/
theorem exists_level_wrongProbQ_pruned (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohPruned_pos one_ne_zero hq₀
    (hle.trans_lt lt_thresholdRate_cohPruned) (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL N h₀ => ?_⟩
  refine (wrongProbQ_tower_pruned_le C hC L hq₀ hle N h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1 :=
    sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohPruned_pos hq₀ L)))
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- **Theorem 15.5 with polylogarithmic overhead on the coherent Clifford tower (`≤ 1 / 236200`)**:
for every `0 < q ≤ 1 / 236200` and `0 < δ ≤ 1`, there is a level `L` with at most
`450 x ^ (log₂ 450) T` locations giving wrong-outcome probability at most `(δ ‖h₀‖) ^ 2`. -/
theorem exists_level_polylog_pruned (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1 / 236200) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q) (h₀ : H),
        wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohPruned * δ)) /
          Real.log (1 / (cohPruned * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  have hqc : q < 1 / cohPruned := by
    have h := lt_thresholdRate_cohPruned
    rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, ← one_div] at h
    exact hq1.trans_lt h
  obtain ⟨h0, hle, hn⟩ := polylog_level_bounds_of_const cohPruned_pos hq hqc hδ hδ1 rfl
    (card_towerS_le C _)
  refine ⟨_, fun N h₀ => (wrongProbQ_tower_pruned_le C hC _ hq.le hq1 N h₀).trans ?_, hn⟩
  gcongr

/-- **Deterministic-answer statistical distance for every Clifford circuit below `1 / 236200`**. -/
theorem statDist_tower_le_det_pruned [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200)
    (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric) (h₀ : H) (hn₀ : ‖h₀‖ = 1) {o : Out}
    (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1) ^ 2 := by
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := wrongProbQ_tower_pruned_le C hC L hq₀ hle N h₀
  rw [hn₀, mul_one] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Deterministic-answer threshold in statistical distance (`≤ 1 / 236200`)**. -/
theorem exists_level_statDist_le_det_pruned [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200)
    {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
        ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ_pruned (H := H) C hC hq₀ hle (Real.sqrt_pos.mpr hε)
  refine ⟨L₀, fun L hL N hN h₀ hn₀ => ?_⟩
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := hL₀ L hL N h₀
  rw [hn₀, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Deterministic-answer statistical distance with polylogarithmic overhead (`≤ 1 / 236200`)**. -/
theorem exists_level_polylog_statDist_det_pruned [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1 / 236200) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q), N.IsIsometric → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
          δ ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohPruned * δ)) /
          Real.log (1 / (cohPruned * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_pruned (H := H) C hC hq hq1 hδ hδ1
  refine ⟨L, fun N hN h₀ hn₀ => ?_, hcard⟩
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := hL N h₀
  rw [hn₀, mul_one] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Concrete coherent over-rotations on `S² H |0⟩` at the pruned malignant-pair threshold**:
every coherent over-rotation angle `|θ| ≤ 1 / 236200` (`44.4×` above `phaseMinus_rot_statDist`
and `1.458×` above `phaseMinus_rot_statDist_exact`) is unconditionally below threshold in
statistical distance. -/
theorem phaseMinus_rot_statDist_pruned {θ : ℝ} (hθ : |θ| ≤ 1 / 236200) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (towerS phaseMinus L))
        ((rotNoise (towerS phaseMinus L) θ).evolution (initVec _ _ h₀)))
        (phaseMinus.bornLaw 0) ≤ ε := by
  have hdet : ∀ o', o' ≠ true → phaseMinus.bornLaw 0 o' = 0 := by
    intro o' ho'
    have h := congrFun phaseMinus_ideal o'
    rw [snoisy_ideal] at h
    rw [h]
    cases o' <;> simp_all
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_le_det_pruned (H := H) phaseMinus prepFirstH_phaseMinus
    (Real.sqrt_nonneg _) ((sqrt_two_sub_two_cos_le θ).trans hθ) hdet hε
  exact ⟨L₀, fun L hL h₀ hn₀ => hL₀ L hL _ (rotNoise_isIsometric _ θ) h₀ hn₀⟩

end Threshold

end Pruned

end QCoh
