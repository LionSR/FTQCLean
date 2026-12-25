/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeCausal

/-!
# The phase code under the Steane tower with feed-forward: the physical form

`FTQCLean.FT.Tower.PhaseCodeAdaptive` proves the threshold theorem for Clifford + `T` circuits
with feed-forward and without Hadamard gates on the phase code below the Steane tower
(`PhaseAdaptive.adaptive_statDist_le`) in the **adversarial form**: fault patterns that may
depend on the logical record, with normalized realizations. This file proves the **physical
form** (as `MTower.magic_statDist_le` one level up): the biased faults are fixed in advance, and
the controller of the physical circuit decodes the logical record from the physical outcomes in
time order and chooses the gadgets on it.

## The decoder of the bottom in time order

On the logical record `κ` the bottom is `PFT(cmp (slice κ))`: the phase gates chosen on `κ` are
`|Y⟩` gadgets whose ancilla is measured in the `Z` basis (`S̄`) or in the `X` basis (identity),
and on the phase code the two measurements are different gadgets. Its decoder reads the
physical record through three stages:

* the phase-code decoders (`PhaseTower.trackZ`, `PhaseTower.trackX`), whose bases depend on `κ`,
  causal by `PhaseCausal.decR_causal`;
* the frame corrections of the `|Y⟩` gadgets (`PhaseS.dcd`): the outcome of the gadget at `l` is
  a frame `Z` pushed through the rest of the circuit (`STower.Circuit.frec`), which depends on
  the Hadamard and phase flags of the later locations. The frame of the faults read at `t`
  depends only on the faults and flags of the locations of rank at most that of `t`
  (`PhasePhys.frec_causal`, `PhasePhys.frec_zAt_of_lt`), so the decoded record is causal
  (`PhasePhys.dcd_causal`);
* the decoder of the Steane levels (`MTower.IGood.ro`).

`PhasePhys.bA lv` is the bottom as a `PhaseCausal.PBot`, `PhasePhys.bA_good` its invariants.

## Main statements

* `PhasePhys.plaw_eq`: the outcome distribution `PhaseAdaptive.plaw` of the adversarial bottom is
  `PhaseCausal.PBot.lawG` of `bA lv`; with faults not depending on the logical record it is the
  physical outcome distribution (`PhaseCausal.PBot.lawG_const`), a probability distribution.
* **`PhasePhys.adaptive_phys_statDist_le` (Theorem 14.7 for Clifford + `T` circuits with
  feed-forward on the phase code under biased noise, physical form)**: for `A` with causal
  feed-forward and no Hadamard gate, `3 p_b ≤ p_th`, every local stochastic biased noise on the
  bottom of the level `l`, the controller decoding in time order: the outcome distribution is
  within `|L| p_th (3 p_b / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on `ρ`;
  `PhasePhys.adaptive_phys_toleratesRate` (Theorem 10.4).
* `PhasePhys.tInj_phase_phys_statDist_le`: the `T` gate with its feed-forward at phase rate
  `10⁻⁵` (above the Steane threshold), physical form.

## Restrictions

* No Hadamard gate (as in `FTQCLean.FT.Tower.PhaseCodeAdaptive`); for every Clifford + `T`
  circuit see `FTQCLean.FT.Tower.PhaseCodeUniversal` (the phase code under the `[[25, 1, 5]]`
  tower, the Hadamard gate compiled into `|Y⟩` gadgets).
* Noiseless encoded `|A⟩`, `|Y⟩`; the noise model of `PhaseTower.phaseReduction`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Sections 13.2-13.3, Section 12.5.2 (the Pauli frame), Lemma 14.5,
Theorems 14.6, 14.7 and 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhasePhys

open CSSTower HTower STower ATower MTower PhaseS PhaseCausal PhaseCodeThreshold

/-! ### The Pauli frame is read in time order -/

section Frame

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

omit [Fintype Q] in
theorem fstepS_r_ne (β h p : Bool) {l j : L} (hj : j ≠ l) (op : Op Q) (f : Fault)
    (s : PSt Q L × PSt Q L) :
    ((fstepS β h p l op f s).1.r j, (fstepS β h p l op f s).2.r j) = (s.1.r j, s.2.r j) := by
  cases op <;> cases p <;> cases h <;> cases β <;>
    simp [fstepS, fstep, pstep, step_r, Function.update_of_ne hj]

omit [Fintype Q] in
/-- **The frame record at `l` is read in time order**: if the program is sorted by `f`, the
record of the Pauli frame of the faults at `l` depends only on the flags and faults of the
locations of rank at most `f l`. -/
theorem frec_causal (f : L → ℕ) {P : List (L × Op Q)} (hs : P.Pairwise fun x y => f x.1 ≤ f y.1)
    (β : L → Bool) {had ph had' ph' : L → Bool} {G G' : L → Fault} (l : L)
    (h : ∀ x ∈ P, f x.1 ≤ f l → had x.1 = had' x.1 ∧ ph x.1 = ph' x.1 ∧ G x.1 = G' x.1) :
    crec β (STower.frun β had ph G P 0) l = crec β (STower.frun β had' ph' G' P 0) l := by
  have key := foldl_causal f Prod.fst (fun (s : PSt Q L × PSt Q L) j => (s.1.r j, s.2.r j))
    (fun s x => fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 (G x.1) s)
    (fun s x => fstepS (β x.1) (had' x.1) (ph' x.1) x.1 x.2 (G' x.1) s)
    (fun s x _ hj => fstepS_r_ne _ _ _ hj _ _ _) (fun s x _ hj => fstepS_r_ne _ _ _ hj _ _ _) l
    P hs (fun x hx hfx s => by
      obtain ⟨h1, h2, h3⟩ := h x hx hfx
      rw [h1, h2, h3]) 0 0 (Or.inl rfl)
  unfold crec STower.frun
  split_ifs
  · exact congrArg Prod.snd key
  · exact congrArg Prod.fst key

end Frame

/-! ### The decoder of the phase-gate gadgets is causal -/

section Dcd

variable {Out : Type} {A : FCircuit Out}

theorem frec_zero (D : STower.Circuit Out) : D.frec 0 = 0 := by
  unfold STower.Circuit.frec
  rw [QLocal.frun_zero_zero]
  funext l
  unfold crec
  split_ifs <;> rfl

/-- **The frame of a later gadget is not seen earlier**: the frame `Z` of the gadget of `l`
pushed through the circuit records nothing at the locations of smaller rank. -/
theorem frec_zAt_of_lt (lv : ILevel A) (hg : IGood A lv) (κ : A.C.L → Bool) {l t : lv.B.L}
    (hlt : A.rk (lv.own t) < A.rk (lv.own l)) : (lv.slice κ).frec (zAt l) t = 0 := by
  have h := frec_causal (fun y => A.rk (lv.own y)) hg.sorted lv.B.basis (had := lv.hadK κ)
    (ph := lv.phK κ) (had' := lv.hadK κ) (ph' := lv.phK κ) (G := zAt l) (G' := 0) t
    (fun x _ hx => ⟨rfl, rfl, by
      have hne : x.1 ≠ l := fun he => by rw [he] at hx; omega
      simp [zAt, hne]⟩)
  change crec _ _ t = _
  rw [h]
  exact congrFun (frec_zero (lv.slice κ)) t

/-- **The decoder of the phase-gate gadgets is causal**: the decoded record of the slice at `t`
depends only on the logical record below the rank of `t` and on the outcomes of the locations of
the compiled circuit whose owners have rank at most that of `t`. -/
theorem dcd_causal (lv : ILevel A) (hg : IGood A lv) (κ κ' : A.C.L → Bool)
    (r r' : lv.B.L ⊕ lv.B.L × Bool → Bool) (t : lv.B.L)
    (hκ : ∀ j, A.rk j < A.rk (lv.own t) → κ j = κ' j)
    (hr : ∀ u, A.rk (lv.own (PhaseS.own u)) ≤ A.rk (lv.own t) → r u = r' u) :
    dcd (lv.slice κ) r t = dcd (lv.slice κ') r' t := by
  have hfl : ∀ x ∈ lv.B.prog, A.rk (lv.own x.1) ≤ A.rk (lv.own t) →
      lv.hadK κ x.1 = lv.hadK κ' x.1 ∧ lv.phK κ x.1 = lv.phK κ' x.1 :=
    fun x _ hx => hg.flags κ κ' x.1 fun j hj => hκ j (lt_of_lt_of_le hj hx)
  have hfr : ∀ G : lv.B.L → Fault, (lv.slice κ).frec G t = (lv.slice κ').frec G t :=
    fun G => frec_causal (fun y => A.rk (lv.own y)) hg.sorted lv.B.basis t
      fun x hx hfx => ⟨(hfl x hx hfx).1, (hfl x hx hfx).2, rfl⟩
  have hzc : (lv.slice κ).frec (zc (lv.slice κ)) t = (lv.slice κ').frec (zc (lv.slice κ')) t :=
    frec_causal (fun y => A.rk (lv.own y)) hg.sorted lv.B.basis t fun x hx hfx =>
      ⟨(hfl x hx hfx).1, (hfl x hx hfx).2, by
        simp only [zc, (hfl x hx hfx).2]; rfl⟩
  have hsum : ∀ l, (if r (.inr (l, true)) then (lv.slice κ).frec (zAt l) else 0) t =
      (if r' (.inr (l, true)) then (lv.slice κ').frec (zAt l) else 0) t := by
    intro l
    by_cases hl : A.rk (lv.own l) ≤ A.rk (lv.own t)
    · rw [hr (.inr (l, true)) hl]
      split_ifs
      · exact hfr _
      · rfl
    · have hlt : A.rk (lv.own t) < A.rk (lv.own l) := Nat.lt_of_not_le hl
      rw [apply_ite (fun F : lv.B.L → Bool => F t), apply_ite (fun F : lv.B.L → Bool => F t),
        frec_zAt_of_lt lv hg κ hlt, frec_zAt_of_lt lv hg κ' hlt]
      simp
  unfold dcd
  simp only [Pi.add_apply, Finset.sum_apply, hsum, hzc, hr (.inl t) le_rfl]

end Dcd

/-! ### The bottom as a `PBot` -/

section Bottom

variable {Out : Type} {A : FCircuit Out}

/-- **The bottom of a level of the Steane tower with feed-forward**, as a `PhaseCausal.PBot`:
the compiled circuit `cmp` of the level (its `|Y⟩` gadgets measured in the basis chosen on the
logical record), the decoder of the level composed with the frame decoder `PhaseS.dcd`, on the
input of the level with its `|Y⟩` ancillas, encoded in the phase code. -/
noncomputable def bA (lv : ILevel A) : PBot A.C.L where
  C := (cmp (lv.slice 0)).toHCircuit.toCircuit
  β κ := Sum.elim lv.B.basis fun x => x.2 && !lv.phK κ x.1
  Ro κ r := lv.roK κ (dcd (lv.slice κ) r)
  own t := lv.own (PhaseS.own t)
  inp := PhaseInput.encode (lv.B.prog.flatMap blk) (yIn (L := lv.B.L) lv.inp)

theorem pairwise_blk (lv : ILevel A) (hg : IGood A lv) :
    (lv.B.prog.flatMap blk).Pairwise fun x y =>
      A.rk (lv.own (PhaseS.own x.1)) ≤ A.rk (lv.own (PhaseS.own y.1)) := by
  rw [List.pairwise_flatMap]
  have hown : ∀ (x : lv.B.L × Op lv.B.Q) a, a ∈ blk x → PhaseS.own a.1 = x.1 := by
    intro x a ha
    simp only [PhaseS.blk, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  refine ⟨fun x _ => ?_, hg.sorted.imp fun {x y} hxy a ha b hb => ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    rw [hown x a ha, hown x b hb]
  · rw [hown x a ha, hown y b hb]
    exact hxy

/-- **The invariants of the bottom** follow from those of the level. -/
theorem bA_good {lv : ILevel A} (hg : IGood A lv) : (bA lv).Good A.rk where
  β κ κ' t h := by
    rcases t with l | ⟨l, c⟩
    · rfl
    · change (c && !lv.phK κ l) = (c && !lv.phK κ' l)
      rw [(hg.flags κ κ' l h).2]
  sorted := pairwise_blk lv hg
  ro κ κ' r r' i hκ hr := hg.ro _ _ _ _ i hκ fun t ht =>
    dcd_causal lv hg κ κ' r r' t (fun j hj => hκ j (lt_of_lt_of_le hj ht))
      fun u hu => hr u (le_trans hu ht)
  inp := PhaseInput.isDensity_encode (isDensity_yIn hg.inp)

variable [DecidableEq Out]

/-- **The outcome distribution of the adversarial bottom is that of `bA`.** -/
theorem plaw_eq (lv : ILevel A) (G : (A.C.L → Bool) → PhaseAdaptive.PL lv → Fault) :
    PhaseAdaptive.plaw lv G = (bA lv).lawG A.C.readout G := by
  funext x
  unfold PhaseAdaptive.plaw PBot.lawG
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs
  · exact congrFun (bornLawI_css (PhaseAdaptive.pslice lv κ) (PhaseInput.isCSS_spft _) _ (G κ)) κ
  · rfl

/-- **With faults fixed in advance, the outcome distribution of the adversarial bottom is the
physical outcome distribution.** -/
theorem plaw_const (lv : ILevel A) (hg : IGood A lv) (F : PhaseAdaptive.PL lv → Fault) :
    PhaseAdaptive.plaw lv (fun _ => F) = (bA lv).physLaw A.C.readout F :=
  (plaw_eq lv _).trans (PBot.lawG_const _ (bA_good hg) F)

variable [Fintype Out] {I : Type} [Fintype I]

/-- **Physical noise on the bottom is adversarial noise of `PhaseAdaptive.pnoisy`**, with the
same weights, paths, rates and outcome distribution. -/
noncomputable def advP (lv : ILevel A) (hg : IGood A lv) (hH : ∀ κ s, lv.hadK κ s = false)
    (ν : AdvNoise ((bA lv).pnoisy A.C.readout (bA_good hg)) I) :
    AdvNoise (PhaseAdaptive.pnoisy lv hg hH) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path := ν.path
  real i := ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
    exact (congrArg IsProbDist (plaw_const lv hg (ν.real i).val)).mpr
      (PBot.isProbDist_physLaw A.C.readout (bA_good hg) (ν.real i).val)⟩
  rate := ν.rate
  sum_superset_le := ν.sum_superset_le

theorem advP_out (lv : ILevel A) (hg : IGood A lv) (hH : ∀ κ s, lv.hadK κ s = false)
    (ν : AdvNoise ((bA lv).pnoisy A.C.readout (bA_good hg)) I) :
    (advP lv hg hH ν).out = ν.out := by
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (ν.w i * ·) (congrFun (plaw_const lv hg (ν.real i).val) x)

end Bottom

/-! ### The threshold theorem, physical form -/

section Threshold

open PhaseAdaptive

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {I : Type} [Fintype I]

/-- **Theorem 14.7 for Clifford + `T` circuits with feed-forward on the phase code under biased
noise, physical form** (Gottesman, Section 15.7.2, with Theorems 14.6, 14.7). Let `A` be a
circuit with causal feed-forward and no Hadamard gate (its `T` gates injections of magic states
with outcome-controlled `S` corrections), run on `ρ`, and
`3 p_b = 3 (C(51, 2) p_Z² + 51 p_X) ≤ p_th = 1 / 327645`. Let the biased faults on the bottom of
the level `l` (the phase-code simulation of the level `l` of the Steane tower, its phase gates
`|Y⟩` gadgets) be local stochastic with rates `p_Z`, `p_X`, fixed in advance. The controller
decodes the logical record in time order (phase-code decoders, frames of the gadgets, Steane
decoders) and chooses the bases of the gadget measurements on it. Then the outcome
distribution `∑ w_i physLaw F_i` is within `|L| p_th (3 p_b / p_th) ^ (2 ^ l)` of the adaptive
Born law of `A` on `ρ`. -/
theorem adaptive_phys_statDist_le (hA : HFree A) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : 3 * failBound 51 1 pZ pX ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise ((bA (ilevel A ρ l)).pnoisy A.C.readout (bA_good (igood_level hρ l))) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (bA (ilevel A ρ l)).physLaw A.C.readout (ν.real
        i).val x)
      (A.adaptLaw ρ) ≤ Fintype.card A.C.L *
        (towerThreshold * (3 * failBound 51 1 pZ pX / towerThreshold) ^ (2 ^ l)) := by
  have h := adaptive_statDist_le hA hρ hZ hX hreg l
    (advP (ilevel A ρ l) (igood_level hρ l) (hadK_ilevel hA ρ l) ν) hν
  rwa [advP_out] at h

/-- **Theorem 10.4 for Clifford + `T` circuits with feed-forward on the phase code, physical
form**: if `3 (C(51, 2) p_Z² + 51 p_X) < 1 / 327645`, every accuracy is reached. -/
theorem adaptive_phys_toleratesRate (hA : HFree A) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : 3 * failBound 51 1 pZ pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise ((bA (ilevel A ρ l)).pnoisy A.C.readout (bA_good (igood_level hρ l))) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (A.adaptLaw ρ) ≤ ε := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := adaptive_toleratesRate (I := I) hA hρ hZ hX hreg ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have h := hl₀ l hl (advP (ilevel A ρ l) (igood_level hρ l) (hadK_ilevel hA ρ l) ν) hν
  rwa [advP_out] at h

/-- **The `T` gate with its feed-forward on the phase code, physical form**: the `T` injection
`MTower.tInj` on `|0⟩ ⊗ |A⟩`, with phase faults at rate `10⁻⁵` (above the Steane threshold) and
no other fault, fixed in advance, the controller choosing the basis of the `|Y⟩` gadget on the
decoded outcome of the magic qubit: every level `l` is within `6 p_th (3 p_b / p_th) ^ (2 ^ l)`
of `((2 + √2) / 4, (2 - √2) / 4)`. -/
theorem tInj_phase_phys_statDist_le (l : ℕ)
    (ν : AdvNoise ((bA (ilevel MTower.tInj MTower.rhoA l)).pnoisy MTower.tInj.C.readout
      (bA_good (igood_level MTower.isDensity_rhoA l))) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    totalVariationDistance ν.out (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) /
        4) ≤
      6 * (towerThreshold * (3 * failBound 51 1 (1 / 100000) 0 / towerThreshold) ^ (2 ^ l)) := by
  have h := adaptive_phys_statDist_le hFree_tInj MTower.isDensity_rhoA (by norm_num) le_rfl
    three_failBound_lt.le l ν hν
  rwa [MTower.tInj_adaptLaw, show Fintype.card MTower.tInj.C.L = 6 from rfl,
    Nat.cast_ofNat] at h

end Threshold

end PhasePhys
