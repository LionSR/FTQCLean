/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.PhaseCode.Born

/-!
# Longer phase codes under the Steane tower: the threshold surface

`FTQCLean.FT.Tower.Codes.PhaseCode.Tower` compiles a circuit once into the three-qubit phase code.
Here the compilation is iterated: `m` times gives the phase code of length `3 ^ m` (the repetition
code in the `X` basis), which corrects more phase errors, and the number of iterations is chosen
from the error rates, as in Gottesman's Section 15.7.2.

* **Biased noise reduces to biased noise** (`PhaseTower.biasReduction`). The fault-tolerant gadgets
  of the phase code are CSS, so phase faults never cause another error. A location of `D` is bad if
  its truncated extended rectangle has two phase faults or another fault, as in
  `PhaseTower.phaseReduction`; if there is no other fault, then the fault of `D` is a phase fault.
  So the biased noise of rates `(p_Z, p_X)` on `PFT(D)` is biased noise of rates
  `C(51, 2) p_Z²` and `51 p_X` on `D`.
* **The recursion** (`PhaseTower.exists_reduce_iter`): `m` iterations give the rates
  `C⁻¹ (C p_Z) ^ (2 ^ m)` with `C = C(51, 2) = 1275`, and `51 ^ m p_X`.
* **The threshold surface** (`PhaseTower.toleratesRate_iter`, `PhaseTower.toleratesRate_iter_born`):
  the region of tolerated rates contains `PhaseRepetition.InThresholdRegion 1275 51 p_th`, with
  `p_th = 1 / 327645` the threshold of the Steane tower. It contains all phase rates below
  `1 / 1275`, with a positive non-phase rate depending on the phase rate
  (`PhaseTower.exists_pos_iter_born`).

All locations count, waits included: they are locations of `CSSTower.Circuit`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Lemma 14.5, Theorems 14.6, 14.7 and 10.4.

## Main definitions

* `PhaseTower.critX`, `PhaseTower.badX`: the locations of `D` with a non-phase fault.
* `PhaseTower.biasReduction`, `PhaseTower.biasReductionQ`: the level reductions.
* `PhaseTower.iterQ`: the iterated compilation.

## Main statements

* `PhaseTower.exists_sim_biased`: Lemma 14.5 with the kinds of the faults.
* `PhaseTower.toleratesRate_iter`, `PhaseTower.toleratesRate_iter_born`,
  `PhaseTower.exists_pos_iter_born`.
-/

open Finset

namespace PhaseTower

open CSSTower PhaseCodeThreshold

/-! ### The simulation and the kinds of the faults -/

section Sim

variable {Out : Type}

/-- **Lemma 14.5 for the phase code with the kinds of the faults**: if the good extended rectangles
for `B` have at most one phase fault and those for `B'` have no other fault, then the faults `G` of
`D` are at the locations of `B`, and phase faults outside `B'`. -/
theorem exists_sim_biased (C : Circuit Out) {B B' : Finset C.L} {F : (pft C).L → Fault}
    (hZ : GoodZ C.nodup B fun s => (F s).2) (hX : GoodX C.nodup B' fun s => (F s).1) :
    ∃ G : C.L → Fault, (∀ l, l ∉ B' → (G l).1 = 0) ∧ (∀ l, l ∉ B → (G l).2 = 0) ∧
      ∃ h : C.L → Bool, ∀ ω, (pft C).outcome F ω = C.outcome G (phHom C.prog C.basis ω + h) := by
  simp only [pft_outcome]
  obtain ⟨Gx, hx, ex⟩ := sim_x C.nodup C.basis hX
  obtain ⟨Gz, h, hz, ez⟩ := sim_z C.nodup C.basis hZ
  refine ⟨fun l => (Gx l, Gz l), hx, hz, fun l => if C.basis l then 0 else h l, fun ω => ?_⟩
  exact C.sim_of_pictures (hx := 0) (hz := h) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun l hl => by rw [add_zero]; exact ex ω l hl) fun l hl => ez ω l (by simpa using hl)

end Sim

/-! ### Biased noise reduces to biased noise -/

section Reduction

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- A non-phase fault in the truncated extended rectangle of `j`. -/
def critX (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) (j : C.L) : Prop :=
  ∃ s, BitTower.InTrunc (CSSTower.nodup_skel_fst C.nodup) (badB C Φ) j s ∧ Sum.inr s ∈ Φ

open Classical in
/-- **The bad locations of `D` with a non-phase fault** in their truncated extended rectangle. -/
noncomputable def badX (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) :
    Finset C.L :=
  (badB C Φ).filter (critX C Φ)

omit [Fintype Out] [DecidableEq Out] in
theorem not_critX (C : Circuit Out) {Φ : Finset (PSite C.prog ⊕ PSite C.prog)} {j : C.L}
    (hj : j ∉ badX C Φ) : ¬critX C Φ j := by
  classical
  intro hc
  by_cases hb : j ∈ badB C Φ
  · exact hj (mem_filter.2 ⟨hb, hc⟩)
  · obtain ⟨s, hs, hr⟩ := hc
    have h := not_crit C hb
    simp only [critB, not_or] at h
    exact h.2 ⟨s, mem_filter.2 ⟨mem_image.2 ⟨_, hr, rfl⟩, hs⟩, hr⟩

/-- **Outside `badX` the X picture is fault-free**, also with the larger extended rectangles that
are truncated only at the links into `badX`: a trailing error correction not removed belongs to a
location whose own extended rectangle has no non-phase fault. -/
theorem goodX_badX (C : Circuit Out) {Φ : Finset (PSite C.prog ⊕ PSite C.prog)}
    (F : (CSSTower.biased (pft C)).Real Φ) :
    GoodX C.nodup (badX C Φ) fun s => (F.val s).1 := by
  intro j hj s hs
  by_contra hf
  have hr : Sum.inr s ∈ Φ := by
    by_contra hn
    exact hf ((F.property s).1 hn)
  rcases s with ⟨k, e⟩ | ⟨j', g⟩
  · rcases ((wir C.nodup).inExRec_ec j _ k e).mp hs with hk | ⟨hk, -⟩
    · exact not_critX C hj ⟨_, BitTower.inTrunc_lead hk e, hr⟩
    · by_cases hc : k.cons ∈ badB C Φ
      · by_cases hc' : k.cons ∈ badX C Φ
        · have h2 := ((wir C.nodup).inExRec_ec j _ k e).mp hs
          rcases h2 with h2 | ⟨-, h2⟩
          · exact not_critX C hj ⟨_, BitTower.inTrunc_lead h2 e, hr⟩
          · simp only [decide_eq_false_iff_not, not_and] at h2
            exact h2 hk hc'
        · exact not_critX C hc' ⟨_, BitTower.inTrunc_lead rfl e, hr⟩
      · exact not_critX C hj ⟨_, BitTower.inTrunc_trail hk hc e, hr⟩
  · obtain rfl := ((wir C.nodup).inExRec_gad (Lg := fun _ => Fin 7) j _ j' g).mp hs
    exact not_critX C hj ⟨_, BitTower.inTrunc_gad (Lg := fun _ => Fin 7) j' g, hr⟩

open Classical in
/-- The faults of `D`: at a bad location a phase fault, or any fault if its truncated extended
rectangle has a non-phase fault. -/
noncomputable def kind (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) (j : C.L) :
    C.L ⊕ C.L :=
  if j ∈ badX C Φ then .inr j else .inl j

omit [Fintype Out] [DecidableEq Out] in
theorem elim_kind (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) (j : C.L) :
    Sum.elim id id (kind C Φ j) = j := by
  unfold kind
  split_ifs <;> rfl

/-- The full extended rectangle of `j`. -/
noncomputable abbrev exR (C : Circuit Out) (j : C.L) : Finset (PSite C.prog) :=
  (wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j fun _ => false

/-- **The malignant sets**: two phase faults for a phase fault of `j`, one non-phase fault for
another fault of `j`. -/
noncomputable def biasMal (C : Circuit Out) :
    C.L ⊕ C.L → Finset (Finset (PSite C.prog ⊕ PSite C.prog)) :=
  Sum.elim (fun j => ((exR C j).powersetCard 2).image fun S => S.map Function.Embedding.inl)
    fun j => (exR C j).image fun s => {Sum.inr s}

omit [Fintype Out] [DecidableEq Out] in
/-- **A malignant witness of a bad location**, inside its truncated extended rectangle. -/
theorem exists_witness_kind (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) {j : C.L}
    (hj : j ∈ badB C Φ) :
    ∃ U : Finset (PSite C.prog ⊕ PSite C.prog), U ∈ biasMal C (kind C Φ j) ∧ U ⊆ Φ ∧
      ∀ x ∈ U, Sum.elim id id x ∈ (wir C.nodup).faultsIn (flat C Φ) j
        ((wir C.nodup).cutBy (Le := Fin 11) (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U)
          (flat C Φ) j) := by
  classical
  by_cases hx : j ∈ badX C Φ
  · obtain ⟨s, hs, hr⟩ := (mem_filter.1 hx).2
    refine ⟨{Sum.inr s}, ?_, singleton_subset_iff.2 hr, fun x hx => ?_⟩
    · simp only [biasMal, kind, hx, ↓reduceIte, Sum.elim_inr]
      exact mem_image.2 ⟨s, (wir C.nodup).mem_exRec.2 ((wir C.nodup).inExRec_mono hs), rfl⟩
    · rw [mem_singleton.1 hx, cutBy_eq]
      exact mem_filter.2 ⟨mem_image.2 ⟨_, hr, rfl⟩, hs⟩
  · obtain ⟨U, hU, hUΦ, hUt⟩ := exists_witness C Φ hj
    refine ⟨U, ?_, hUΦ, hUt⟩
    simp only [biasMal, kind, hx, ↓reduceIte, Sum.elim_inl]
    rcases mem_union.1 hU with h | h
    · exact h
    · obtain ⟨s, -, rfl⟩ := mem_image.1 h
      have h1 := hUt (Sum.inr s) (mem_singleton_self _)
      rw [cutBy_eq] at h1
      exact absurd ⟨s, (mem_filter.1 h1).2, hUΦ (mem_singleton_self _)⟩ (not_critX C hx)

omit [Fintype Out] [DecidableEq Out] in
open Classical in
/-- **Disjoint malignant witnesses** of the bad locations. -/
theorem exists_disjoint_kind (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) :
    ∃ g : C.L ⊕ C.L → Finset (PSite C.prog ⊕ PSite C.prog),
      (∀ L ∈ (badB C Φ).image (kind C Φ), g L ∈ biasMal C L ∧ g L ⊆ Φ) ∧
      ∀ L ∈ (badB C Φ).image (kind C Φ), ∀ L' ∈ (badB C Φ).image (kind C Φ), L ≠ L' →
        Disjoint (g L) (g L') := by
  have hj : ∀ {L}, L ∈ (badB C Φ).image (kind C Φ) → Sum.elim id id L ∈ badB C Φ ∧
      kind C Φ (Sum.elim id id L) = L := fun {L} hL => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hL
    rw [elim_kind]
    exact ⟨hj, rfl⟩
  refine ⟨fun L => if hL : Sum.elim id id L ∈ badB C Φ then
    (exists_witness_kind C Φ hL).choose else ∅, fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
  · have hs := (exists_witness_kind C Φ (hj hL).1).choose_spec
    simp only [(hj hL).1, ↓reduceDIte]
    exact ⟨by simpa only [(hj hL).2] using hs.1, hs.2.1⟩
  · simp only [(hj hL).1, (hj hL').1, ↓reduceDIte]
    refine disjoint_left.mpr fun x hx hx' => ?_
    refine disjoint_left.mp (disjoint_of_bad C Φ (hj hL).1 (hj hL').1 fun he => hne ?_)
      ((exists_witness_kind C Φ (hj hL).1).choose_spec.2.2 x hx)
      ((exists_witness_kind C Φ (hj hL').1).choose_spec.2.2 x hx')
    rw [← (hj hL).2, ← (hj hL').2, he]

open Classical in
/-- **Biased noise on `PFT(D)` reduces to biased noise on `D`** (Gottesman, Section 15.7.2: the
gadgets of the phase code satisfy the fault-tolerant properties "for numbers of phase errors
instead of numbers of general Pauli errors"): a phase fault of `D` comes from two phase faults in
an extended rectangle, another fault from one non-phase fault. -/
noncomputable def biasReduction (C : Circuit Out) :
    LevelReduction (CSSTower.biased (pft C)) (CSSTower.biased C) where
  bad Φ := (badB C Φ).image (kind C Φ)
  malignant := biasMal C
  sim {Φ} F := by
    obtain ⟨G, hG1, hG2, h, e⟩ := exists_sim_biased C (goodZ_of C F) (goodX_badX C F)
    have hr : ∀ l, Sum.inr l ∉ (badB C Φ).image (kind C Φ) → l ∉ badX C Φ := fun l hl hx =>
      hl (mem_image.2 ⟨l, (mem_filter.1 hx).1, by simp [kind, hx]⟩)
    refine ⟨⟨G, fun l => ⟨fun hl => hG1 l (hr l hl), fun hl hl' => ?_⟩⟩, ?_⟩
    · have hb : l ∉ badB C Φ := fun hb =>
        hl (mem_image.2 ⟨l, hb, by simp [kind, hr l hl']⟩)
      exact Prod.ext (hG1 l (hr l hl')) (hG2 l hb)
    · change lawOf (C.outcome G) = lawOf ((pft C).outcome F.val)
      rw [show (pft C).outcome F.val = fun ω => C.outcome G (phHom C.prog C.basis ω + h) from
        funext e]
      exact (lawOf_comp_add (phHom C.prog C.basis) (phHom_surjective _) h (C.outcome G)).symm
  exists_disjoint_witness Φ := exists_disjoint_kind C Φ

omit [Fintype Out] [DecidableEq Out] in
/-- **The rates of the biased noise of `D`**: `C(51, 2) p_Z²` for phase faults and `51 p_X` for
other faults. -/
theorem sum_biasMal_le (C : Circuit Out) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (L : C.L ⊕ C.L) :
    ∑ S ∈ biasMal C L, ∏ x ∈ S, biasedRate pZ pX x ≤ biasedRate (1275 * pZ ^ 2) (51 * pX) L := by
  have hnn : ∀ S : Finset (PSite C.prog ⊕ PSite C.prog), 0 ≤ ∏ x ∈ S, biasedRate pZ pX x :=
    fun S => prod_nonneg fun x _ => by cases x <;> simp [biasedRate, hZ, hX]
  rcases L with j | j
  · have hc : #(exR C j) ≤ 51 := card_exRec_le C j _
    refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans ?_
    have h1 : ∀ S ∈ (exR C j).powersetCard 2,
        ∏ x ∈ S.map Function.Embedding.inl, biasedRate pZ pX x = pZ ^ 2 := fun S hS => by
      rw [prod_map, ← (mem_powersetCard.1 hS).2]
      simp [biasedRate]
    rw [sum_congr rfl h1, sum_const, card_powersetCard, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast (Nat.choose_le_choose 2 hc).trans (by decide : Nat.choose 51 2 ≤ 1275)
  · have hc : #(exR C j) ≤ 51 := card_exRec_le C j _
    refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans ?_
    simp only [prod_singleton, biasedRate, Sum.elim_inr, sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast hc

/-- **The level reduction in the Born rule**, for circuits whose `CNOT`s and measurements act on
prepared qubits. -/
noncomputable def biasReductionQ (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    LevelReduction (qbiased (pft (fixC D))) (qbiased D) where
  bad := (biasReduction (fixC D)).bad
  malignant := (biasReduction (fixC D)).malignant
  sim {Φ} F := by
    obtain ⟨f, hf⟩ := F
    obtain ⟨⟨g, hg⟩, h⟩ := (biasReduction (fixC D)).sim (Φ := Φ) ⟨f, hf⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    change lawOf ((fixC D).outcome g) = lawOf ((pft (fixC D)).outcome f) at h
    change D.bornLaw g = (pft (fixC D)).bornLaw f
    exact (D.bornLaw_eq_lawOf hD g).trans
      ((congrArg lawOf (congrFun (outcome_fixC D hD) g)).symm.trans
        (h.trans ((pft (fixC D)).bornLaw_eq_lawOf (prepFirst_pft_fixC D hD) f).symm))
  exists_disjoint_witness := (biasReduction (fixC D)).exists_disjoint_witness

end Reduction

/-! ### The iterated compilation -/

section Iterate

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The phase code of length `3 ^ m`**: the compilation into the three-qubit phase code iterated
`m` times. -/
noncomputable def iterP (m : ℕ) (D : Circuit Out) : Circuit Out := pft^[m] D

/-- The iterated compilation on prepared qubits: before each compilation the waits on unprepared
qubits become preparations (`CSSTower.fixC`). -/
noncomputable def iterQ (m : ℕ) (D : Circuit Out) : Circuit Out := (fun D => pft (fixC D))^[m] D

omit [Fintype Out] [DecidableEq Out] in
theorem prepFirst_iterQ (m : ℕ) (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    PrepFirst ∅ (iterQ m D).prog := by
  induction m with
  | zero => exact hD
  | succ m ih =>
    rw [iterQ, Function.iterate_succ_apply']
    exact prepFirst_pft_fixC _ ih

/-- The phase rate after `m` levels, `C⁻¹ (C p_Z) ^ (2 ^ m)` with `C = 1275`. -/
noncomputable def rZ (pZ : ℝ) (m : ℕ) : ℝ := (1275 : ℝ)⁻¹ * (1275 * pZ) ^ (2 ^ m)

theorem rZ_zero (pZ : ℝ) : rZ pZ 0 = pZ := by simp [rZ]

theorem rZ_nonneg {pZ : ℝ} (hZ : 0 ≤ pZ) (m : ℕ) : 0 ≤ rZ pZ m := by unfold rZ; positivity

theorem rZ_sq (pZ : ℝ) (m : ℕ) : 1275 * rZ pZ m ^ 2 = rZ pZ (m + 1) := by
  unfold rZ
  rw [pow_succ 2 m, pow_mul]
  ring

omit [DecidableEq Out] in
/-- The rates after one level. -/
theorem reduce_rate_le {C : Circuit Out} {N₁ : NoisyCircuit ((pft C).L ⊕ (pft C).L) Out}
    {N₀ : NoisyCircuit (C.L ⊕ C.L) Out} (R : LevelReduction N₁ N₀) (hR : R.malignant = biasMal C)
    {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (ν : AdvNoise N₁ I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) (L : C.L ⊕ C.L) :
    (R.reduce ν).rate L ≤ biasedRate (1275 * pZ ^ 2) (51 * pX) L := by
  rw [LevelReduction.reduce_rate, LevelReduction.rate, hR]
  exact (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x) fun x _ => hν x).trans
    (sum_biasMal_le C hZ hX L)

/-- **The recursion of the two rates** (Gottesman, Section 15.7.2): biased noise of rates `p_Z`,
`p_X` on the phase code of length `3 ^ m` has the outcome distribution of biased noise on `D`, of
rate `C⁻¹ (C p_Z) ^ (2 ^ m)` for phase faults, `C = 1275`, and `51 ^ m p_X` for other faults. -/
theorem exists_reduce_iter (D : Circuit Out) (m : ℕ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (ν : AdvNoise (CSSTower.biased (iterP m D)) I) (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    ∃ ν' : AdvNoise (CSSTower.biased D) I, ν'.out = ν.out ∧
      ∀ x, ν'.rate x ≤ biasedRate (rZ pZ m) (51 ^ m * pX) x := by
  induction m generalizing D with
  | zero => exact ⟨ν, rfl, fun x => by rw [rZ_zero, pow_zero, one_mul]; exact hν x⟩
  | succ m ih =>
    obtain ⟨ν', ho, hr⟩ := ih (pft D) ν hν
    refine ⟨(biasReduction D).reduce ν', ((biasReduction D).reduce_out ν').trans ho, fun x => ?_⟩
    have h := reduce_rate_le (biasReduction D) rfl (rZ_nonneg hZ m) (by positivity) ν' hr x
    rwa [rZ_sq, ← mul_assoc, ← pow_succ'] at h

/-- **The recursion of the two rates in the Born rule.** -/
theorem exists_reduce_iterQ (D : Circuit Out) (hD : PrepFirst ∅ D.prog) (m : ℕ) {pZ pX : ℝ}
    (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (ν : AdvNoise (qbiased (iterQ m D)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    ∃ ν' : AdvNoise (qbiased D) I, ν'.out = ν.out ∧
      ∀ x, ν'.rate x ≤ biasedRate (rZ pZ m) (51 ^ m * pX) x := by
  induction m generalizing D with
  | zero => exact ⟨ν, rfl, fun x => by rw [rZ_zero, pow_zero, one_mul]; exact hν x⟩
  | succ m ih =>
    obtain ⟨ν', ho, hr⟩ := ih (pft (fixC D)) (prepFirst_pft_fixC D hD) ν hν
    refine ⟨(biasReductionQ D hD).reduce ν', ((biasReductionQ D hD).reduce_out ν').trans ho,
      fun x => ?_⟩
    have h := reduce_rate_le (C := fixC D) (biasReductionQ D hD) rfl (rZ_nonneg hZ m)
      (by positivity) ν' hr x
    rwa [rZ_sq, ← mul_assoc, ← pow_succ'] at h

end Iterate

/-! ### The threshold surface -/

section Threshold

open PhaseRepetition

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The threshold surface for biased noise** (Gottesman, Section 15.7.2, p. 304: "instead of a
threshold value, there is a threshold surface in the space of phase and non-phase error rates").
Let `C` be a CSS circuit and `(p_Z, p_X)` a point of the region
`C⁻¹ (C p_Z) ^ (2 ^ m) + 51 ^ m p_X < 1 / 327645` for some `m`, where `C = 1275`. Then for this `m`
the Steane tower of `C` compiled into the phase code of length `3 ^ m` reaches every accuracy,
under every adversarial local stochastic noise with rates `p_Z` for phase faults and `p_X` for other
faults. No level reduction is assumed. -/
theorem toleratesRate_iter (C : Circuit Out) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (h : InThresholdRegion 1275 51 towerThreshold pZ pX) :
    ∃ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (CSSTower.biased (iterP m (tower C l))) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → statDist ν.out (noisy C).ideal ≤ ε := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun ε hε => ?_⟩
  obtain ⟨l₀, hl₀⟩ := biased_tower_toleratesRate (I := I) C (rZ_nonneg hZ m)
    (by positivity : (0 : ℝ) ≤ 51 ^ m * pX) hm ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  obtain ⟨ν', ho, hr⟩ := exists_reduce_iter (tower C l) m hZ hX ν hν
  rw [← ho]
  exact hl₀ l hl ν' hr

/-- Biased noise is Pauli noise at the sum of the rates, in the Born rule. -/
noncomputable def biasedReductionQ (C : Circuit Out) : LevelReduction (qbiased C) (qnoisy C) where
  bad := (biasedReduction C).bad
  malignant := (biasedReduction C).malignant
  sim F := ⟨⟨F.val, fun l hl => (F.property l).2 (fun h => hl (mem_image.2 ⟨_, h, rfl⟩))
    fun h => hl (mem_image.2 ⟨_, h, rfl⟩)⟩, rfl⟩
  exists_disjoint_witness := (biasedReduction C).exists_disjoint_witness

/-- **The threshold surface for biased noise, in the Born rule**: for `(p_Z, p_X)` in the region
there is a length `3 ^ m` of the phase code such that the quantum Steane tower of `C`, compiled into
the phase code of this length, reaches every accuracy. -/
theorem toleratesRate_iter_born (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {pZ pX : ℝ}
    (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (h : InThresholdRegion 1275 51 towerThreshold pZ pX) :
    ∃ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (qbiased (iterQ m (towerQ C l))) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → statDist ν.out (C.bornLaw 0) ≤ ε := by
  obtain ⟨m, hm⟩ := h
  have hX' : (0 : ℝ) ≤ 51 ^ m * pX := by positivity
  refine ⟨m, fun ε hε => ?_⟩
  obtain ⟨l₀, hl₀⟩ := toleratesRate_of_bottom (Loc := fun k => (towerQ C k).L) (I := I)
    (fun k => qnoisy (towerQ C k)) (fun k => qbiased (towerQ C k))
    (fun k => biasedReductionQ (towerQ C k)) (fun _ => biasedRate (rZ pZ m) (51 ^ m * pX))
    (fun k L => (rate_biasedReduction (towerQ C k) _ _ L).le)
    (towerQ_born_toleratesRate C hC (add_nonneg (rZ_nonneg hZ m) hX') hm) ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  obtain ⟨ν', ho, hr⟩ := exists_reduce_iterQ (towerQ C l) (prepFirst_towerQ C hC l) m hZ hX ν hν
  rw [← ho]
  exact hl₀ l hl ν' hr

/-- **Every phase rate below `1 / 1275` is tolerated with a positive rate of other faults**, more
than `250` times the threshold `1 / 327645` of the Steane tower for general noise. -/
theorem exists_pos_iter_born (C : Circuit Out) (hC : PrepFirst ∅ C.prog) {pZ : ℝ} (hZ : 0 ≤ pZ)
    (hlt : pZ < 1 / 1275) :
    ∃ δ > 0, ∀ pX, 0 ≤ pX → pX < δ → ∃ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (qbiased (iterQ m (towerQ C l))) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → statDist ν.out (C.bornLaw 0) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_inThresholdRegion (C := 1275) (A := 51) (pT := towerThreshold)
    (pZ := pZ) (by norm_num) (by norm_num) (by rw [towerThreshold_eq]; norm_num) hZ (by linarith)
  exact ⟨δ, hδ, fun pX hX hlt => toleratesRate_iter_born C hC hZ hX (h pX hlt)⟩

end Threshold

end PhaseTower
