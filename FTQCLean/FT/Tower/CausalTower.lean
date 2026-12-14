/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CausalFrame

/-!
# The causal level reduction of the tower with injection, and distillation inside the tower

`FTQCLean.FT.Tower.DistillTower` proves the threshold theorem with magic states distilled inside
the tower (Gottesman, Sections 13.4 and 14.7) under one hypothesis, `DistillTower.CausalSim`:
the level reduction of the tower with injected magic states (`MInj.jReduction`) holds with
**causal** faults on both sides (`DistillTower.CausalG`: the fault of a location depends only on
the logical records of the locations of smaller rank than its owner). This file proves that
hypothesis, for every level, and states the theorems of `DistillTower` without it.

## The construction

On the logical record `κ`, the faults `G κ` of the level `k + 1` are turned into faults of the
level `k` (`CTower.simJ`) by the two steps of `MInj.bornLawI_inj`, both made explicit:

* the faults of the injection encoders act on their blocks as a Pauli frame, moved to the
  transversal wait of the first location on the register qubit (`CFrame.injF2`, a function of
  `G κ` on the encoders, owned by locations of minimal rank);
* Lemma 14.5 run in time order (`CFrame.simG` of `FTQCLean.FT.Tower.CausalFrame`), with the
  flags of the slice `κ`, followed by the removal of the trivial faults at the good locations.

The fault of a location `l` then depends only on the flags of the locations of rank at most that
of the owner of `l` and on the faults `G κ` of the sites owned at those ranks
(`CFrame.simG_local`); both are functions of the records of smaller rank when `G` is causal
(`CTower.simJ_causal`).

## Main statements

* `CFrame.bornLawI_injG`: `MInj.bornLawI_inj` with the explicit faults `CFrame.injG`.
* `CTower.causalSim` (**the causal level reduction**): `DistillTower.CausalSim` holds at every
  level of the tower with injection; `CTower.causalTower`: `DistillTower.CausalTower` for all `n`.
* `CTower.distill_statDist_le_adv`, `CTower.distill_statDist_le` (**Theorem 14.7 with magic
  states distilled inside the tower**, Gottesman, Sections 13.4 and 14.7, Theorem 10.4): for a
  Clifford circuit with causal feed-forward consuming magic states, fed by `r`-round 15-to-1
  factories whose raw magic states are injected at every level, under local stochastic Pauli
  noise of rate `p ≤ p_th / 2` (`p_th = 1 / 327645`) on the level `n`, the outcome distribution
  is within `|L| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of that of the
  circuit on perfect magic states. No hypothesis on the levels.
* `CTower.distill_lt` (**any accuracy**): for `p < p_th / 2` and `ε > 0` there are `r` and `n`
  such that every such noise gives an error below `ε`.
* `CTower.tInj_distilled_statDist_le`, `CTower.tInj_distilled_lt` (concrete instance): the `T`
  gate by injection with its magic state distilled inside the tower reproduces
  `((2 + √2) / 4, (2 - √2) / 4)` to within the same bound, and to any accuracy.

## Restrictions

* Pauli faults (adversarial local stochastic, causal in the logical record); CP faults are not
  covered.
* The faults inside the factories are union-bounded at the level `0`, as in `DistillTower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5, Procedure 14.1, Sections 13.2–13.4, 14.4, 14.7 (Theorem 14.7) and
Theorem 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace CFrame

open CSSTower HTower STower ATower MTower MInj

/-! ### The Born law of `FT(C)` from given simulated faults -/

section Born

variable {Out : Type} {C : STower.Circuit Out}

/-- **Trivial faults at the good locations can be removed** (`MTower.exists_confinedI`, with
the confined faults explicit). -/
theorem recDistI_confine (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (B : Finset C.L)
    (G : C.L → Fault)
    (hG : ∀ x ∈ C.prog, x.1 ∉ B → ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) :
    recDistI C ρ (fun l => if l ∈ B then G l else 0) = recDistI C ρ G := by
  have hx : ∀ l, ∃ op, (l, op) ∈ C.prog := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
    exact ⟨x.2, hx⟩
  choose op hop using hx
  have hop' : ∀ y ∈ C.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map C.nodup (hop y.1) hy rfl)
  have hb : ∀ l, l ∉ B → ∃ b, G l = gaugeF (C.basis l) (op l) b := fun l hl =>
    hG (l, op l) (hop l) hl
  choose! b hb using hb
  have e : G = fun l => (if l ∈ B then G l else 0) +
      gaugeF (C.basis l) (op l) (if l ∈ B then false else b l) := by
    funext l
    by_cases hl : l ∈ B
    · simp [hl, gaugeF_false]
    · simp [hl, ← hb l hl]
  have h := recDistI_gauge C ρ (fun l => if l ∈ B then G l else 0)
    (fun l => if l ∈ B then false else b l) op hop'
  rw [← e] at h
  exact h.symm

variable [DecidableEq Out]

/-- **The simulation theorem for an input of `FT(C)` simulating one of `C`, from given simulated
faults** (`MInj.bornLawI_sft_of` with the faults of `C` explicit): any faults `G` of `C` trivial
at the good locations whose Pauli frame has the decoded record of `FT(C)` give, once confined to
the bad locations, the Born law of `FT(C)`. -/
theorem bornLawI_sft_of_G {ω : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ}
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hs : SimIn C ω ρ) (hω : IsDensity ω)
    (hρ : IsDensity ρ) {Φ : Finset (sft C).L} {F : (sft C).L → Fault} (G : C.L → Fault)
    (hG : ∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ → ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b)
    (hfr : C.frec G = decRecS C.prog C.had C.ph C.basis false ((sft C).frec F)) :
    bornLawI C ρ (fun l => if l ∈ badX C.nodup Φ then G l else 0) = bornLawI (sft C) ω F := by
  have hd := recDistI_confine ρ (badX C.nodup Φ) G hG
  refine funext fun x => ?_
  rw [bornLawI_eq, bornLawI_eq, hd, recDistI_shift (sft C) _ F, recDistI_shift C ρ G]
  set φ := (sft C).frec F
  set Rr : (C.L → Bool) → Prop := fun m => C.readout (m + C.frec G) = x
  have step1 : ∑ r, (if (sft C).readout r = x then recDistI (sft C) ω 0 (r + φ)
      else 0) = ∑ r', if Rr (tm C.prog r') then recDistI (sft C) ω 0 r' else 0 := by
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans (Finset.sum_congr rfl fun r' _ => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc, bvec_add_self, add_zero]
    by_cases h0 : recDistI (sft C) ω 0 r' = 0
    · simp [h0]
    · have hg := good_of_support_of hs hω hρ r' h0
      have hr : (sft C).readout (r' + φ) = C.readout (tm C.prog r' + C.frec G) := by
        rw [sft_readout, add_comm]
        refine congrArg C.readout ((decRecS_add C.had C.ph C.basis φ r' hg).trans ?_)
        rw [← hfr, decRecS_good C.nodup _ _ _ hg, add_comm]
      simp only [hr, Rr]
  have step2 : ∑ r', (if Rr (tm C.prog r') then recDistI (sft C) ω 0 r' else 0) =
      ∑ m, if Rr m then ∑ r', (if tm C.prog r' = m then recDistI (sft C) ω 0 r'
        else 0) else 0 := by
    have e : ∀ m, (if Rr m then ∑ r', (if tm C.prog r' = m then
        recDistI (sft C) ω 0 r' else 0) else 0) =
        ∑ r', if tm C.prog r' = m then (if Rr (tm C.prog r') then
          recDistI (sft C) ω 0 r' else 0) else 0 := by
      intro m
      split_ifs with hR
      · refine Finset.sum_congr rfl fun r' _ => ?_
        split_ifs <;> simp_all
      · symm
        refine Finset.sum_eq_zero fun r' _ => ?_
        split_ifs <;> simp_all
    simp only [e]
    rw [Finset.sum_comm]
    simp
  have step3 : ∑ m, (if Rr m then recDistI C ρ 0 m else 0) =
      ∑ r, if C.readout r = x then recDistI C ρ 0 (r + C.frec G) else 0 := by
    refine ((Equiv.sum_comp (Equiv.addRight (C.frec G)) _).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_)).symm
    simp only [Equiv.coe_addRight, Rr, add_assoc, bvec_add_self, add_zero]
  have hp : ∀ m, ∑ r', (if tm C.prog r' = m then recDistI (sft C) ω 0 r'
      else 0) = recDistI C ρ 0 m := fun m => congrFun (push_of hs) m
  rw [step1, step2]
  simp only [hp]
  exact step3.symm

end Born

/-! ### The injection prefix, with explicit faults -/

section Inj

variable {Out R : Type} [Fintype R] [DecidableEq R]

/-- The Pauli frame of the faults of the injection encoders. -/
noncomputable def injFr (C : STower.Circuit Out) (ι : R → C.Q)
    (F : (preCat (sft C) (injPre C ι)).L → Fault) :=
  frun (injPre C ι).basis (fun _ => false) (fun _ => false) (F ∘ Sum.inl) (injPre C ι).prog 0

/-- **The faults of `FT(C)` after an injection prefix**: the faults `F` of `FT(C)`, and the Pauli
frame of the faults of the encoder of every register qubit `r` on the transversal wait of the
first location `wl r` on it (as in `MInj.bornLawI_inj`). -/
noncomputable def injF2 (C : STower.Circuit Out) (ι : R → C.Q) (wl : R → C.L)
    (F : (preCat (sft C) (injPre C ι)).L → Fault) : (sft C).L → Fault :=
  F ∘ Sum.inr + ∑ k ∈ (Finset.univ : Finset (R × Fin 7)),
    (Pi.single (gs C.prog (wl k.1) (Sum.inr (false, k.2)))
      (mkF ((injFr C ι F).1.v (dB C (ι k.1), k.2)) ((injFr C ι F).2.v (dB C (ι k.1), k.2))) :
        (sft C).L → Fault)

/-- **The faults of `C` simulating the faults `F` of `FT(C)` with an injection prefix**: the
deterministic Lemma 14.5 (`CFrame.simG`) of `injF2`, confined to the bad locations. -/
noncomputable def injG (C : STower.Circuit Out) (ι : R → C.Q) (wl : R → C.L)
    (Φ : Finset ((R × Fin 18) ⊕ (sft C).L)) (F : (preCat (sft C) (injPre C ι)).L → Fault) :
    C.L → Fault := fun l =>
  if l ∈ badX C.nodup (phiS C wl Φ) then
    simG C.nodup C.basis C.had C.ph (phiS C wl Φ) (injF2 C ι wl F) l
  else 0

theorem injG_of_notMem (C : STower.Circuit Out) (ι : R → C.Q) (wl : R → C.L)
    (Φ : Finset ((R × Fin 18) ⊕ (sft C).L)) (F : (preCat (sft C) (injPre C ι)).L → Fault)
    {l : C.L} (hl : l ∉ badX C.nodup (phiS C wl Φ)) : injG C ι wl Φ F l = 0 := by
  unfold injG
  split_ifs with h
  · exact absurd h hl
  · rfl

/-- **Level reduction of a slice with an injection prefix, with explicit faults**
(`MInj.bornLawI_inj`): `FT(C)` preceded by the encoders, with Pauli faults `F` confined to `Φ`,
has the Born law of `C` on the register with the faults `injG C ι wl Φ F`, which vanish outside
the bad locations of `phiS C wl Φ`. -/
theorem bornLawI_injG [DecidableEq Out] {C : STower.Circuit Out} {ι : R → C.Q}
    (hι : Function.Injective ι) (hS : PrepFirstS (Set.range ι) C.prog) {wl : R → C.L}
    (hwl : ∀ r, FirstOn (ι r) (wl r) C.prog) (hh : ∀ r, C.had (wl r) = false)
    (hp : ∀ r, C.ph (wl r) = false) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    {Φ : Finset ((R × Fin 18) ⊕ (sft C).L)} {F : (preCat (sft C) (injPre C ι)).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    bornLawI C (embed ι σ) (injG C ι wl Φ F) =
      bornLawI (preCat (sft C) (injPre C ι)) (embed (injQ C ι) σ) F := by
  classical
  obtain ⟨Fr, hFr⟩ : ∃ Fr, Fr = frun (injPre C ι).basis (fun _ => false) (fun _ => false)
      (F ∘ Sum.inl) (injPre C ι).prog 0 := ⟨_, rfl⟩
  let site : R × Fin 7 → (sft C).L := fun k => gs C.prog (wl k.1) (Sum.inr (false, k.2))
  let qb : R × Fin 7 → (sft C).Q := fun k => (dB C (ι k.1), k.2)
  let e : R × Fin 7 → Fault := fun k => mkF (Fr.1.v (qb k)) (Fr.2.v (qb k))
  let F2 : (sft C).L → Fault := F ∘ Sum.inr + ∑ k ∈ Finset.univ, Pi.single (site k) (e k)
  have hqb : Function.Injective qb := by
    intro k k' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (hι (Sum.inl_injective h1)) h2
  have hfr : ∀ z, (∀ r, z.1 = dB C (ι r) → ∀ k, F (Sum.inl (r, k)) = 0) →
      Fr.1.v z = false ∧ Fr.2.v z = false := fun z hz => by
    rw [hFr]
    exact epre_frame (dB_injective hι) (F ∘ Sum.inl) z hz
  have hpair : ∀ w : PV (sft C).Q, spair Fr w = ∑ k, eterm (e k) (qb k) w := by
    intro w
    have h0 : spair Fr w = ∑ z, (Fr.1.v z * w.2.2 z + Fr.2.v z * w.2.1 z) := by
      rw [spair, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    rw [h0]
    refine (Fintype.sum_of_injective qb hqb _ _ (fun z hz => ?_) fun k => ?_).symm
    · have := hfr z fun r hr => absurd ⟨(r, z.2), Prod.ext hr.symm rfl⟩ hz
      rw [this.1, this.2]
      rfl
    · simp only [eterm, e, mkF]
      ring
  have hhad : ∀ k, (sft C).had (site k) = false := fun k => by
    change isHAt C.prog C.had (wl k.1) = false
    simp [isHAt, hh]
  have hph : ∀ k, (sft C).ph (site k) = false := fun k => by
    change isHAt C.prog C.ph (wl k.1) = false
    simp [isHAt, hp]
  have hheis : ∀ c, (sft C).heis F2 c = ((sft C).heis (F ∘ Sum.inr) c).map
      fun w => (w.1 + sgn4 (∑ k, eterm (e k) (qb k) w), w.2) := fun c =>
    sback_addWaits (sft C).nodup site qb (fun k => firstOn_ft (hwl k.1) k.2) _ _ _ _ c hhad
      hph _ e Finset.univ _
  have hlaw : bornLawI (preCat (sft C) (injPre C ι)) (embed (injQ C ι) σ) F =
      bornLawI (sft C) ((injPre C ι).out (embed (injQ C ι) σ)) F2 := by
    refine bornLawI_preCat _ _ _ F _ F2 fun c => ?_
    congr 1
    rw [hheis c]
    rcases (sft C).heis (F ∘ Sum.inr) c with _ | w
    · simp [Pre.back, sback_none, pmatO]
    · rw [Pre.back_frame, ← hFr, Pre.back, ← sback_addPh, ← Pre.back, ← Pre.trace_out,
        hpair]
      simp only [addPh, Option.map_some]
  have hF2 : ∀ s, s ∉ phiS C wl Φ → F2 s = 0 := by
    intro s hs
    have h1 : F (Sum.inr s) = 0 := hF _ fun h => hs (mem_phiS_of_inr h)
    simp only [F2, Pi.add_apply, Function.comp_apply, h1, zero_add, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : s = site k
    · rw [hk, Pi.single_eq_same]
      have hz : ∀ k', F (Sum.inl (k.1, k')) = 0 := fun k' =>
        hF _ fun h => hs (hk ▸ mem_phiS_of_wait h k.2)
      have := hfr (qb k) fun r hr k' => by
        rw [← dB_injective hι hr]
        exact hz k'
      simp only [e, this.1, this.2, mkF_ff]
    · exact Pi.single_eq_of_ne hk _
  subst hFr
  obtain ⟨hG, hfr⟩ := frame_simG C hF2
  exact (bornLawI_sft_of_G (simIn_inj hι hS σ)
    ((injPre C ι).isDensity_out (isDensity_embed (injQ_injective hι) hσ))
    (isDensity_embed hι hσ) _ hG hfr).trans hlaw.symm

end Inj

end CFrame

namespace CTower

open CSSTower HTower STower ATower MTower MInj DistillTower

/-! ### The causal level reduction -/

section Causal

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {R : Type} [Fintype R]
  [DecidableEq R] {σ : Matrix (R → F2) (R → F2) ℂ}

/-- **The causal level reduction of a level of the tower with injection**: on the logical record
`κ`, the faults of the level simulating the faults `G κ` of the next level, through the
deterministic Lemma 14.5 on the slice `κ` (`CFrame.injG`). -/
noncomputable def simJ (lv : JLevel A R) (Φ : Finset lv.next.B.L)
    (G : (A.C.L → Bool) → lv.next.B.L → Fault) (κ : A.C.L → Bool) (l : lv.B.L) : Fault :=
  if l ∈ badX (fixT lv.B lv.regT).nodup (phiS (fixT lv.B lv.regT) lv.wl Φ) then
    CFrame.simG (fixT lv.B lv.regT).nodup lv.B.basis (lv.hadK κ) (lv.phK κ)
      (phiS (fixT lv.B lv.regT) lv.wl Φ) (CFrame.injF2 (fixT lv.B lv.regT) lv.ι lv.wl (G κ)) l
  else 0

omit [Fintype Out] [DecidableEq Out] in
theorem simJ_eq (lv : JLevel A R) (Φ : Finset lv.next.B.L)
    (G : (A.C.L → Bool) → lv.next.B.L → Fault) (κ : A.C.L → Bool) :
    simJ lv Φ G κ = CFrame.injG (fixT ((lv.toI σ).slice κ) lv.regT) lv.ι lv.wl Φ (G κ) :=
  rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **The simulated faults are causal**: if the faults `G` of the next level are causal, so are
the faults `simJ` of the level. The fault of `l` reads the flags of the locations of rank at most
that of the owner of `l`, and the faults `G κ` of the sites owned at those ranks and of the
encoders (owned at the minimal rank). -/
theorem simJ_causal {lv : JLevel A R} (hg : JGood A lv) {Φ : Finset lv.next.B.L}
    {G : (A.C.L → Bool) → lv.next.B.L → Fault} (hG : CausalG lv.next G) :
    CausalG lv (simJ lv Φ G) := by
  intro κ κ' l h
  unfold simJ
  split_ifs with hl
  · refine CFrame.simG_local (fun l => A.rk (lv.own l)) hg.sorted_fP l
      (fun l' hl' => hg.flags κ κ' l' fun i hi => h i (lt_of_lt_of_le hi hl')) fun s hs => ?_
    have h1 : G κ (Sum.inr s) = G κ' (Sum.inr s) :=
      hG κ κ' (Sum.inr s) fun i hi => h i (lt_of_lt_of_le hi hs)
    have h2 : CFrame.injFr (fixT lv.B lv.regT) lv.ι (G κ) =
        CFrame.injFr (fixT lv.B lv.regT) lv.ι (G κ') := by
      unfold CFrame.injFr
      congr 1
      funext x
      exact hG κ κ' (Sum.inl x) fun i hi => h i (lt_of_lt_of_le hi (hg.minr x.1 l))
    unfold CFrame.injF2
    rw [h2]
    change G κ (Sum.inr s) + _ = G κ' (Sum.inr s) + _
    rw [h1]
  · rfl

/-- **The causal level reduction** (Lemma 14.5 in time order, with injection): the hypothesis
`DistillTower.CausalSim` holds at every level with injected magic states. -/
theorem causalSim (lv : JLevel A R) (hg : JGood A lv) (hσ : IsDensity σ) :
    CausalSim lv hg hσ := by
  intro Φ G
  have hlaw : ∀ κ, bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp (simJ lv Φ G.val κ) =
      bornLawI ((lv.next.toI σ).slice κ) (lv.next.toI σ).inp (G.val κ) := fun κ => by
    have hP : PrepFirstS (Set.range lv.ι) lv.fP := by
      rw [← lv.coe_regT]
      exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
    have h2 := CFrame.bornLawI_injG (C := fixT ((lv.toI σ).slice κ) lv.regT) hg.inj hP
      (wl := lv.wl) (fun r => firstOn_fixP (lv.mem_regT r) (hg.first r))
      (fun r => (hg.wlf κ r).1) (fun r => (hg.wlf κ r).2) hσ (G.property.1 κ)
    exact (bornLawI_fixT ((lv.toI σ).slice κ) lv.range_subset_regT (hg.pf κ) (lv.toI σ).inp
      (simJ lv Φ G.val κ)).symm.trans h2
  have he : (lv.toI σ).lawG (simJ lv Φ G.val) = (lv.next.toI σ).lawG G.val := by
    funext x
    simp only [ILevel.lawG, hlaw]
  refine ⟨⟨simJ lv Φ G.val, fun κ l hl => ?_, simJ_causal hg G.property.2.1,
    he ▸ G.property.2.2⟩, he⟩
  unfold simJ
  split_ifs with h
  · exact absurd h hl
  · rfl

variable (M : MagicIn A R) (hσ : IsDensity σ)

/-- **Causal level reduction at every level of the tower with injection.** -/
theorem causalTower (n : ℕ) : CausalTower M hσ n :=
  fun k _ => causalSim (jlevel M k) (jgood_level M k) hσ

end Causal

/-! ### Distillation inside the tower, unconditionally -/

section Distill

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

/-- **The threshold theorem with magic states distilled inside the tower** (Gottesman,
Sections 13.4 and 14.7, Theorem 14.7), adversarial form: let `A` be a Clifford circuit with
causal feed-forward consuming the magic states of its register `M`, each fed by a copy of the
factory `F` (`F.dep` rounds of 15-to-1 distillation) whose raw magic states are injected at every
level of the tower. Under causal adversarial local stochastic Pauli noise of rate `p ≤ p_th / 2`
on the level `n`, the outcome distribution is within
`|L| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` (`r = F.dep`) of the
outcome distribution of `A` on perfect magic states `|T⟩`. No hypothesis on the levels: the
causal level reductions are `CTower.causalSim`. -/
theorem distill_statDist_le_adv (n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (cn (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) n) I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (compW A M F).C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ (2 ^ F.dep)) :=
  distill_statDist_le_of_causal A M F n (causalTower _ _ n) ν hp0 hp hν

/-- **The threshold theorem with magic states distilled inside the tower, physical form**:
Pauli faults fixed in advance, local stochastic of rate `p ≤ p_th / 2` on the level `n`, the
controller decoding the logical record in time order and applying the gates chosen on it. -/
theorem distill_statDist_le (n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (MInj.jlevel (compMagic A M F) n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i *
        ((MInj.jlevel (compMagic A M F) n).toI sigmaT).physLaw (ν.real i).val x)
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (compW A M F).C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ (2 ^ F.dep)) :=
  DistillTower.distill_statDist_le A M F n (causalTower _ _ n) ν hp0 hp hν

/-- **Universal fault tolerance to any accuracy** (Theorem 10.4 with magic state distillation
inside the tower): for `0 ≤ p < p_th / 2` and every `ε > 0` there are a number of distillation
rounds `r` and a level `n` such that, under every local stochastic Pauli noise of rate at most
`p` on the level `n` of the composite with `r`-round factories, the outcome distribution is
within `ε` of the outcome distribution of `A` on perfect magic states. -/
theorem distill_lt {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I]
      (ν : AdvNoise (snoisy (MInj.jlevel (compMagic A M (Fac.depth r)) n).B) I),
      (∀ L, ν.rate L ≤ p) →
      totalVariationDistance (fun x => ∑ i, ν.w i *
          ((MInj.jlevel (compMagic A M (Fac.depth r)) n).toI sigmaT).physLaw (ν.real i).val x)
          (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Rm)
    (fun r => Fintype.card (compW A M (Fac.depth r)).C.L) hp0 hp hε
  refine ⟨r, n, fun ν hν => lt_of_le_of_lt ?_ h⟩
  have := distill_statDist_le A M (Fac.depth r) n ν hp0 hp.le hν
  rwa [Fac.dep_depth] at this

end Distill

/-! ### Example: the `T` gate with its magic state distilled inside the tower -/

section Example

/-- **The `T` gate with its magic state distilled inside the tower**: the magic state of the `T`
injection `MTower.tInj` is produced by `r` rounds of 15-to-1 distillation from raw states injected
at every level. For `0 ≤ p ≤ p_th / 2` the physical outcome distribution of the level `n` is
within `|L| p_th (p / p_th) ^ (2 ^ n) + 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of
`((2 + √2) / 4, (2 - √2) / 4)`, the statistics of `T† |+⟩` measured in the `X` basis. -/
theorem tInj_distilled_statDist_le (r n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (MInj.jlevel (compMagic (MInj.withWaits MTower.tInj tMag) tMagicD
      (Fac.depth r)) n).B) I) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * ((MInj.jlevel (compMagic (MInj.withWaits
        MTower.tInj tMag)
        tMagicD (Fac.depth r)) n).toI sigmaT).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)).C.L *
          (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) :=
  DistillTower.tInj_distilled_statDist_le r n (causalTower _ _ n) ν hp0 hp hν

/-- **The `T` gate to any accuracy**: for `0 ≤ p < p_th / 2` and `ε > 0` there are `r` and `n`
such that every local stochastic Pauli noise of rate at most `p` on the level `n` of the `T`
injection with `r`-round distillation reproduces `((2 + √2) / 4, (2 - √2) / 4)` within `ε`. -/
theorem tInj_distilled_lt {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I]
      (ν : AdvNoise (snoisy (MInj.jlevel (compMagic (MInj.withWaits MTower.tInj tMag) tMagicD
        (Fac.depth r)) n).B) I), (∀ L, ν.rate L ≤ p) →
      totalVariationDistance (fun x => ∑ i, ν.w i * ((MInj.jlevel (compMagic (MInj.withWaits
          MTower.tInj tMag)
          tMagicD (Fac.depth r)) n).toI sigmaT).physLaw (ν.real i).val x)
          (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) < ε := by
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Unit)
    (fun r => Fintype.card (compW (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)).C.L)
    hp0 hp hε
  refine ⟨r, n, fun ν hν => lt_of_le_of_lt ?_ (by simpa using h)⟩
  exact tInj_distilled_statDist_le r n ν hp0 hp.le hν

end Example

end CTower
