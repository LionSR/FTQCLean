/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageThreshold
import FTQCLean.FT.PercolationUpperBoundPaths

/-!
# Persistent leakage has no threshold on the toric extraction circuit

This file formalizes Proposition `prop:persistent` (R3) of `docs/new-results/leakage-surface.tex`:
without leakage reduction (unbounded leakage lifetime, so a leakage event `(w, t)` may corrupt
every location acting on wire `w` in all rounds `≥ t`), independent leakage at any positive rate
`pL > 0` defeats **every** decoder once the memory duration grows logarithmically in `L`.

* `Toric.Extraction.Leakage.footprintPersistent`: unbounded-lifetime leakage footprints.
* `Toric.Extraction.Leakage.persistent_leakage_lower_bound`: for every `L ≥ 2`, `T ≥ 2`,
  `0 ≤ pL ≤ 1`, there is an explained ensemble `(Ω, w, M, A)` whose mechanism law is exact
  independent leakage at rate `pL` (`faultWeight (rate 0 pL)`, zero ordinary faults) such that
  every record-based decoder `dec : List (Anc L → F2) → FaultAssignment L T` fails with
  probability at least `(1 / 2) * (1 - L * (1 - pL) ^ (T - 1))`.
* `Toric.Extraction.Leakage.persistent_lower_bound_ge_of_log` and
  `Toric.Extraction.Leakage.persistent_lower_bound_tendsto_half`: whenever `pL > 0` and
  `T(L) ≥ 2 * log L / pL + 1`, the lower bound is at least `(1 / 2) * (1 - 1 / L)` and tends to
  `1 / 2` as `L → ∞`.
-/

open Finset Filter

namespace Toric.Extraction

namespace Leakage

variable {L T : ℕ}

/-- Footprints for persistent leakage (unbounded lifetime): an ordinary fault charges its single
location, while a leakage event `(w, t)` charges every location acting on wire `w` in all
rounds `≥ t` (`docs/new-results/leakage-surface.tex`, Proposition `prop:persistent`). -/
def footprintPersistent : Mech L T → Finset (ChargedLocation L T)
  | .inl i => {i}
  | .inr (w, t) => univ.filter fun i => t.val ≤ i.val.1.val ∧ w ∈ touched i.val.2

/-- The final-round data-idle location on the `i`-th horizontal edge of row `0`. -/
def loopLoc (hL : 2 ≤ L) (hT : 1 ≤ T) (i : Fin L) : ChargedLocation L T :=
  ⟨(⟨T - 1, by omega⟩, .finalIdle (.inl (i, ⟨0, by omega⟩))), by
    simp only [Slot.available]
    omega⟩

private theorem loopLoc_injective (hL : 2 ≤ L) (hT : 1 ≤ T) :
    Function.Injective (loopLoc hL hT) := by
  intro i₁ i₂ h
  have h1 := congrArg (fun loc : ChargedLocation L T => loc.val.2) h
  exact congrArg Prod.fst (Sum.inl.inj (Slot.finalIdle.inj h1))

/-- Fault assignment placing a single `Z` fault on every final-round data idle along the
non-contractible horizontal loop of row `0`. -/
def loopAssignment (hL : 2 ≤ L) (_hT : 1 ≤ T) : FaultAssignment L T := fun loc =>
  match loc with
  | ⟨(_, .finalIdle (.inl (i, j))), _⟩ =>
      if j = ⟨0, by omega⟩ then
        some ⟨Fault.finalIdle (.inl (i, j)) (Pauli.Z ()), rfl⟩
      else none
  | _ => none

private theorem loopAssignment_eq_some_iff (hL : 2 ≤ L) (hT : 1 ≤ T)
    (loc : ChargedLocation L T) :
    (loopAssignment hL hT loc).isSome ↔ ∃ i : Fin L, loc = loopLoc hL hT i := by
  rcases loc with ⟨⟨t, s⟩, hs⟩
  cases s with
  | prep _ => simp [loopAssignment, loopLoc]
  | cnot _ _ => simp [loopAssignment, loopLoc]
  | read _ => simp [loopAssignment, loopLoc]
  | readIdle _ => simp [loopAssignment, loopLoc]
  | finalIdle e =>
      rcases e with ⟨i, j⟩ | ⟨i, j⟩
      · simp only [Slot.available] at hs
        constructor
        · intro h
          by_cases hj : j = ⟨0, by omega⟩
          · refine ⟨i, Subtype.ext (Prod.ext (Fin.ext ?_) ?_)⟩
            · simp [loopLoc]; omega
            · simp [loopLoc, hj]
          · simp [loopAssignment, hj] at h
        · rintro ⟨i', h'⟩
          have hs' := congrArg (fun x : ChargedLocation L T => x.val.2) h'
          simp only [loopLoc, Slot.finalIdle.injEq, Sum.inl.injEq, Prod.mk.injEq] at hs'
          simp [loopAssignment, hs'.2]
      · simp [loopAssignment, loopLoc]

private theorem loopAssignment_loopLoc (hL : 2 ≤ L) (hT : 1 ≤ T) (i : Fin L) :
    loopAssignment hL hT (loopLoc hL hT i) =
      some ⟨Fault.finalIdle (.inl (i, ⟨0, by omega⟩)) (Pauli.Z ()), rfl⟩ := by
  simp [loopAssignment, loopLoc]

private theorem fromLabel_loopAssignment_eq_zero_of_not_mem (hL : 2 ≤ L) (hT : 1 ≤ T)
    {M : Type*} [Zero M] (φ : ChargedLocation L T → Fault L → M)
    {loc : ChargedLocation L T} (hnot : loc ∉ univ.image (loopLoc hL hT)) :
    fromLabel (loopAssignment hL hT loc) (φ loc) = 0 := by
  have hnone : loopAssignment hL hT loc = none := by
    cases h : loopAssignment hL hT loc with
    | none => rfl
    | some v =>
        exfalso
        have hsome : (loopAssignment hL hT loc).isSome := by simp [h]
        obtain ⟨i, rfl⟩ := (loopAssignment_eq_some_iff hL hT loc).mp hsome
        exact hnot (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  simp [fromLabel, hnone]

/-- `loopAssignment` has the exact same complete syndrome record (including the perfect terminal
round) as `emptyAssignment L T`. -/
theorem records_loopAssignment (hL : 2 ≤ L) (hT : 1 ≤ T) :
    records hL (assignedRounds (loopAssignment hL hT)) 1 =
      records hL (assignedRounds (emptyAssignment L T)) 1 := by
  rw [assigned_records_eq_iff]
  intro k a
  have hrhs :
      ∑ loc : ChargedLocation L T,
        fromLabel (emptyAssignment L T loc) (fun f => detectorColumn hL loc.val.1 f k a) = 0 := by
    simp [emptyAssignment, fromLabel]
  rw [hrhs]
  have hsub :
      ∑ loc : ChargedLocation L T,
        fromLabel (loopAssignment hL hT loc) (fun f => detectorColumn hL loc.val.1 f k a) =
      ∑ loc ∈ univ.image (loopLoc hL hT),
        fromLabel (loopAssignment hL hT loc) (fun f => detectorColumn hL loc.val.1 f k a) := by
    refine (Finset.sum_subset (subset_univ _) fun loc _ hnot => ?_).symm
    exact fromLabel_loopAssignment_eq_zero_of_not_mem hL hT
      (fun loc f => detectorColumn hL loc.val.1 f k a) hnot
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => loopLoc_injective hL hT h)]
  let j₀ : Fin L := ⟨0, by omega⟩
  have hterm : ∀ i : Fin L,
      fromLabel (loopAssignment hL hT (loopLoc hL hT i))
        (fun f => detectorColumn hL (loopLoc hL hT i).val.1 f k a) =
      if k.val = T then
        Pauli.syndrome (checks hL)
          (Fault.finalIdle (.inl (i, j₀)) (Pauli.Z ())).insert.output a
      else 0 := fun i => by
    rw [loopAssignment_loopLoc]
    simp only [fromLabel, Option.map_some, Option.getD_some, detectorColumn, loopLoc,
      Insertions.nextDetector]
    have hflip : (Fault.finalIdle (.inl (i, ⟨0, by omega⟩)) (Pauli.Z ())).insert.flip = 0 :=
      quiet_flip
    have ht : T - 1 + 1 = T := by omega
    simp only [hflip, ht, Pi.zero_apply, ite_self, zero_add, add_zero, j₀]
  simp_rw [hterm]
  by_cases hk : k.val = T
  · simp only [hk, ↓reduceIte]
    have h1 : ∀ i : Fin L,
        Pauli.syndrome (checks hL)
          (Fault.finalIdle (.inl (i, j₀)) (Pauli.Z ())).insert.output a =
        match a with
        | .inl v => boundary (Pi.single (.inl (i, j₀)) (1 : F2)) v
        | .inr _ => 0 := fun i => by
      rw [syndrome_checks]
      rcases a with v | u
      · change boundary
            (Sector.z.component (Fault.finalIdle (.inl (i, j₀)) (Pauli.Z ())).insert.output) v = _
        rw [finalIdle_component]
        rfl
      · change plaquetteBoundary
            (Sector.x.component (Fault.finalIdle (.inl (i, j₀)) (Pauli.Z ())).insert.output) u = 0
        rw [finalIdle_component]
        have hx : Sector.x.component (Pauli.Z ()) () = 0 := rfl
        rw [hx, Pi.single_zero]
        rcases u with ⟨x, y⟩
        simp [plaquetteBoundary_apply]
    simp_rw [h1]
    have hloop :
        (∑ i : Fin L, Pi.single (.inl (i, j₀)) (1 : F2)) = loops (j₀, j₀) (1, 0) := by
      funext e
      rcases e with ⟨i, j⟩ | ⟨i, j⟩
      · by_cases hj : j = j₀ <;> simp [Finset.sum_apply, Pi.single_apply, loops, hj]
      · simp [Finset.sum_apply, loops]
    rcases a with v | u
    · change (∑ i : Fin L, boundary (Pi.single (.inl (i, j₀)) (1 : F2)) v) = 0
      rw [← Finset.sum_apply, ← map_sum, hloop, boundary_loops]; rfl
    · simp
  · simp [hk]

/-- `loopAssignment` differs logically from `emptyAssignment L T`. -/
theorem circuitLogicalFailure_loopAssignment (hL : 2 ≤ L) (hT : 1 ≤ T) :
    CircuitLogicalFailure hL (loopAssignment hL hT) (emptyAssignment L T) := by
  intro h
  let j₀ : Fin L := ⟨0, by omega⟩
  have hw := ((pauliCorrection_iff hL (j₀, j₀) (j₀, j₀) _ _).mp h).2.1
  have h0 : sectorWinding Sector.z (j₀, j₀)
      (Sector.z.component (evolved (assignedRounds (emptyAssignment L T)) 1)) = 0 := by
    rw [sectorWinding_evolved]
    simp [emptyAssignment, sectorWindingTerm, fromLabel]
  have h1 : sectorWinding Sector.z (j₀, j₀)
      (Sector.z.component (evolved (assignedRounds (loopAssignment hL hT)) 1)) = (1, 0) := by
    rw [sectorWinding_evolved]
    have hsub :
        ∑ loc : ChargedLocation L T,
          sectorWindingTerm Sector.z (j₀, j₀) (loopAssignment hL hT) loc =
        ∑ loc ∈ univ.image (loopLoc hL hT),
          sectorWindingTerm Sector.z (j₀, j₀) (loopAssignment hL hT) loc := by
      refine (Finset.sum_subset (subset_univ _) fun loc _ hnot => ?_).symm
      simp only [sectorWindingTerm]
      rw [fromLabel_loopAssignment_eq_zero_of_not_mem hL hT
        (fun _ f => Sector.z.component f.insert.output) hnot, map_zero]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h => loopLoc_injective hL hT h)]
    have hterm : ∀ i : Fin L,
        sectorWindingTerm Sector.z (j₀, j₀) (loopAssignment hL hT) (loopLoc hL hT i) =
          winding (j₀, j₀) (Pi.single (.inl (i, j₀)) (1 : F2)) := fun i => by
      simp only [sectorWindingTerm, loopAssignment_loopLoc, fromLabel, Option.map_some,
        Option.getD_some, finalIdle_component]
      rfl
    simp_rw [hterm, ← map_sum]
    have hloop :
        (∑ i : Fin L, Pi.single (.inl (i, j₀)) (1 : F2)) = loops (j₀, j₀) (1, 0) := by
      funext e
      rcases e with ⟨i, j⟩ | ⟨i, j⟩
      · by_cases hj : j = j₀ <;> simp [Finset.sum_apply, Pi.single_apply, loops, hj]
      · simp [Finset.sum_apply, loops]
    rw [hloop, winding_loops]
  have heq : (1, 0) = (0 : F2 × F2) := h1.symm.trans (hw.trans h0)
  exact one_ne_zero (congrArg Prod.fst heq)

/-- If `A₁` and `A₂` differ logically, then **every** candidate correction `B` fails on at least
one of `A₁` or `A₂`. -/
theorem circuitLogicalFailure_or_of_circuitLogicalFailure (hL : 2 ≤ L)
    {A₁ A₂ : FaultAssignment L T} (hbad : CircuitLogicalFailure hL A₁ A₂)
    (B : FaultAssignment L T) :
    CircuitLogicalFailure hL A₁ B ∨ CircuitLogicalFailure hL A₂ B := by
  by_contra h
  unfold CircuitLogicalFailure at h
  push Not at h
  obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := h
  apply hbad
  have hmem := (toricCode L hL).toStabCode.toSubgroup.mul_mem h₁
    ((toricCode L hL).toStabCode.toSubgroup.inv_mem h₂)
  set P := GenPauli.scalar k₁ * (evolved (assignedRounds A₁) 1 * evolved (assignedRounds B) 1)
  set Q := GenPauli.scalar k₂ * (evolved (assignedRounds A₂) 1 * evolved (assignedRounds B) 1)
  set R := evolved (assignedRounds A₁) 1 * evolved (assignedRounds A₂) 1
  have hEq : GenPauli.scalar ((P * Q⁻¹).phase - R.phase) * R = P * Q⁻¹ := by
    apply GenPauli.ext
    · funext e
      simp only [GenPauli.mul_x, GenPauli.scalar_x, GenPauli.inv_x, P, Q, R, Pi.add_apply,
        Pi.zero_apply, Pi.neg_apply, zero_add]
      have h2 : ∀ a : F2, a + a = 0 := F2.add_self
      have hneg : ∀ a : F2, -a = a := fun a => neg_eq_of_add_eq_zero_right (F2.add_self a)
      simp [hneg, add_left_comm, add_comm, h2]
    · funext e
      simp only [GenPauli.mul_z, GenPauli.scalar_z, GenPauli.inv_z, P, Q, R, Pi.add_apply,
        Pi.zero_apply, Pi.neg_apply, zero_add]
      have h2 : ∀ a : F2, a + a = 0 := F2.add_self
      have hneg : ∀ a : F2, -a = a := fun a => neg_eq_of_add_eq_zero_right (F2.add_self a)
      simp [hneg, add_left_comm, add_comm, h2]
    · simp [GenPauli.mul_phase]
  exact ⟨(P * Q⁻¹).phase - R.phase, hEq.symm ▸ hmem⟩

/-- The event that every data edge on the horizontal loop of row `0` has leaked in at least one
of the first `T - 1` rounds `0, ..., T - 2`. -/
def allLoopLeaked (hL : 2 ≤ L) (hT : 2 ≤ T) (M : Finset (Mech L T)) : Prop :=
  ∀ i : Fin L, ∃ t : Fin (T - 1),
    (Sum.inr (.inr (.inl (i, ⟨0, by omega⟩)), ⟨t.val, by omega⟩) : Mech L T) ∈ M

private instance (hL : 2 ≤ L) (hT : 2 ≤ T) : DecidablePred (allLoopLeaked hL hT) := fun M => by
  unfold allLoopLeaked
  infer_instance

/-- Whenever `allLoopLeaked hL hT M` holds, `M` explains `loopAssignment hL hT` under persistent
(unbounded-lifetime) leakage. -/
theorem explains_loopAssignment_of_allLoopLeaked (hL : 2 ≤ L) (hT : 2 ≤ T)
    {M : Finset (Mech L T)} (hM : allLoopLeaked hL hT M) :
    Mechanism.Explains footprintPersistent (loopAssignment hL (by omega)) M := by
  intro loc hloc
  have hsome : (loopAssignment hL (by omega) loc).isSome := by simpa [occupiedSites] using hloc
  obtain ⟨i, rfl⟩ := (loopAssignment_eq_some_iff hL (by omega) loc).mp hsome
  obtain ⟨t, htM⟩ := hM i
  refine mem_biUnion.mpr
    ⟨Sum.inr (.inr (.inl (i, ⟨0, by omega⟩)), ⟨t.val, by omega⟩), htM, ?_⟩
  rw [footprintPersistent, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, by simp only [loopLoc]; omega, ?_⟩
  simp [loopLoc, touched]

/-- Under independent leakage at rate `pL` (`0 ≤ pL ≤ 1`), the probability of `allLoopLeaked` is
at least `1 - L * (1 - pL) ^ (T - 1)`. -/
theorem prob_allLoopLeaked_ge (hL : 2 ≤ L) (hT : 2 ≤ T) {pL : ℝ}
    (hp0 : 0 ≤ pL) (hp1 : pL ≤ 1) :
    1 - (L : ℝ) * (1 - pL) ^ (T - 1) ≤
      ∑ M with allLoopLeaked hL hT M, faultWeight (rate 0 pL) M := by
  have hrate0 : ∀ x : Mech L T, 0 ≤ rate 0 pL x := fun x => by cases x <;> simp [rate, hp0]
  have hrate1 : ∀ x : Mech L T, rate 0 pL x ≤ 1 := fun x => by cases x <;> simp [rate, hp1]
  have hfw := isLocalStochastic_faultWeight hrate0 hrate1
  let q : Mech L T → ℝ := fun x => 1 - rate 0 pL x
  have hq0 : ∀ x, 0 ≤ q x := fun x => by simp [q]; linarith [hrate1 x]
  have hq1 : ∀ x, q x ≤ 1 := fun x => by simp [q]; linarith [hrate0 x]
  have hfwq := isLocalStochastic_faultWeight hq0 hq1
  -- For each edge `i` on the loop, the probability that `i` never leaks in rounds `0..T-2` is
  -- at most `(1 - pL) ^ (T - 1)`.
  let edgeMechs (i : Fin L) : Finset (Mech L T) :=
    univ.image fun t : Fin (T - 1) =>
      (Sum.inr (.inr (.inl (i, ⟨0, by omega⟩)), ⟨t.val, by omega⟩) : Mech L T)
  have hedge_card (i : Fin L) : (edgeMechs i).card = T - 1 := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
      have h1 := congrArg Prod.snd (Sum.inr.inj h)
      exact Fin.ext (Fin.mk.inj h1)), Finset.card_univ, Fintype.card_fin]
  have hedge_prob (i : Fin L) :
      ∑ M with Disjoint (edgeMechs i) M, faultWeight (rate 0 pL) M ≤ (1 - pL) ^ (T - 1) := by
    let eC : Finset (Mech L T) ≃ Finset (Mech L T) :=
      { toFun := fun M => Mᶜ
        invFun := fun M => Mᶜ
        left_inv := compl_compl
        right_inv := compl_compl }
    have hrew :
        ∑ M with Disjoint (edgeMechs i) M, faultWeight (rate 0 pL) M =
        ∑ M' with edgeMechs i ⊆ M', faultWeight q M' := by
      refine Finset.sum_nbij' (fun M => Mᶜ) (fun M' => M'ᶜ) ?_ ?_ ?_ ?_ ?_
      · intro M hM
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        exact Finset.subset_compl_iff_disjoint_right.mpr (mem_filter.mp hM).2
      · intro M' hM'
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hsub := (mem_filter.mp hM').2
        exact Finset.disjoint_left.mpr fun x hx hxc => (mem_compl.mp hxc) (hsub hx)
      · intro M _; exact compl_compl M
      · intro M' _; exact compl_compl M'
      · intro M _
        simp only [faultWeight, q, compl_compl, sub_sub_cancel]
        exact mul_comm _ _
    rw [hrew]
    refine (hfwq.sum_superset_le (edgeMechs i)).trans (le_of_eq ?_)
    have hconst : ∀ x ∈ edgeMechs i, q x = 1 - pL := fun x hx => by
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      simp [q, rate]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hedge_card i]
  have hbad :
      ∑ M with ¬ allLoopLeaked hL hT M, faultWeight (rate 0 pL) M ≤
        (L : ℝ) * (1 - pL) ^ (T - 1) := by
    have hsub :
        (univ.filter fun M : Finset (Mech L T) => ¬ allLoopLeaked hL hT M) ⊆
        univ.biUnion fun i : Fin L => univ.filter fun M => Disjoint (edgeMechs i) M := by
      intro M hM
      have hnot := (mem_filter.mp hM).2
      unfold allLoopLeaked at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [Finset.disjoint_left]
      intro x hx hxM
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      exact hi t hxM
    calc ∑ M with ¬ allLoopLeaked hL hT M, faultWeight (rate 0 pL) M
        ≤ ∑ M ∈ univ.biUnion (fun i : Fin L => univ.filter fun M => Disjoint (edgeMechs i) M),
            faultWeight (rate 0 pL) M :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hfw.nonneg _
      _ ≤ ∑ i : Fin L, ∑ M with Disjoint (edgeMechs i) M, faultWeight (rate 0 pL) M :=
          Finset.sum_biUnion_le_sum_of_nonneg _ _ _ hfw.nonneg
      _ ≤ ∑ _i : Fin L, (1 - pL) ^ (T - 1) := Finset.sum_le_sum fun i _ => hedge_prob i
      _ = (L : ℝ) * (1 - pL) ^ (T - 1) := by simp
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Mech L T)))
    (allLoopLeaked hL hT) (faultWeight (rate 0 pL))
  linarith [hfw.sum_eq_one]

open scoped Classical in
/-- **Persistent leakage has no threshold (Proposition `prop:persistent`, R3):**
for `L ≥ 2`, `T ≥ 2`, and any leakage rate `pL ∈ [0, 1]`, there exists a finite ensemble
`(Ω, w, M, A)` whose mechanism law is exact independent leakage at rate `pL` and zero ordinary
faults (`faultWeight (rate 0 pL)`), every history `A ω` is explained by `M ω` under persistent
(unbounded-lifetime) footprints `footprintPersistent`, and **every** record-based decoder
`dec : List (Anc L → F2) → FaultAssignment L T` fails with probability at least
`(1 / 2) * (1 - L * (1 - pL) ^ (T - 1))`. -/
theorem persistent_leakage_lower_bound (hL : 2 ≤ L) (hT : 2 ≤ T) {pL : ℝ}
    (hp0 : 0 ≤ pL) (hp1 : pL ≤ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset (Mech L T))
      (A : Ω → FaultAssignment L T),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
      Mechanism.mechanismLaw M w = faultWeight (rate 0 pL) ∧
      (∀ ω, Mechanism.Explains footprintPersistent (A ω) (M ω)) ∧
      ∀ dec : List (Anc L → F2) → FaultAssignment L T,
        (1 / 2) * (1 - (L : ℝ) * (1 - pL) ^ (T - 1)) ≤
          ∑ ω with CircuitLogicalFailure hL (A ω)
            (dec (records hL (assignedRounds (A ω)) 1)), w ω := by
  classical
  let Ω := Finset (Mech L T) × Bool
  let w : Ω → ℝ := fun p => (1 / 2) * faultWeight (rate 0 pL) p.1
  let M : Ω → Finset (Mech L T) := Prod.fst
  let A : Ω → FaultAssignment L T := fun p =>
    if p.2 ∧ allLoopLeaked hL hT p.1 then loopAssignment hL (by omega) else emptyAssignment L T
  have hrate0 : ∀ x : Mech L T, 0 ≤ rate 0 pL x := fun x => by cases x <;> simp [rate, hp0]
  have hrate1 : ∀ x : Mech L T, rate 0 pL x ≤ 1 := fun x => by cases x <;> simp [rate, hp1]
  have hfw := isLocalStochastic_faultWeight hrate0 hrate1
  have hw0 : ∀ ω : Ω, 0 ≤ w ω := fun p => mul_nonneg (by positivity) (hfw.nonneg p.1)
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    simp only [Ω, w, Fintype.sum_prod_type, Fintype.sum_bool]
    have h2 : ∀ S : Finset (Mech L T),
        (1 / 2 : ℝ) * faultWeight (rate 0 pL) S + (1 / 2 : ℝ) * faultWeight (rate 0 pL) S =
          faultWeight (rate 0 pL) S := fun _ => by ring
    simp_rw [h2]
    exact hfw.sum_eq_one
  have hlaw : Mechanism.mechanismLaw M w = faultWeight (rate 0 pL) := by
    funext S
    simp only [Mechanism.mechanismLaw, M, w, Ω]
    have hfilt : (univ.filter fun p : Finset (Mech L T) × Bool => p.1 = S) =
        {(S, false), (S, true)} := by
      ext ⟨S', b⟩
      cases b <;> simp
    rw [hfilt, Finset.sum_pair (by simp)]
    ring
  have hexp : ∀ ω : Ω, Mechanism.Explains footprintPersistent (A ω) (M ω) :=
    fun ⟨S, b⟩ => by
      by_cases h : b = true ∧ allLoopLeaked hL hT S
      · simp only [A, M, h.1, h.2, and_self, ↓reduceIte]
        exact explains_loopAssignment_of_allLoopLeaked hL hT h.2
      · have hnot : ¬ (b ∧ allLoopLeaked hL hT S) := by simpa using h
        simp only [A, M, hnot, ↓reduceIte, Mechanism.Explains, occupiedSites, emptyAssignment]
        simp
  have hT1 : 1 ≤ T := by omega
  refine ⟨Ω, inferInstance, w, M, A, hw0, hw_sum, hlaw, hexp, fun dec => ?_⟩
  let r₀ := records hL (assignedRounds (emptyAssignment L T)) 1
  have hdich :
      CircuitLogicalFailure hL (loopAssignment hL hT1) (dec r₀) ∨
      CircuitLogicalFailure hL (emptyAssignment L T) (dec r₀) :=
    circuitLogicalFailure_or_of_circuitLogicalFailure hL
      (circuitLogicalFailure_loopAssignment hL hT1) (dec r₀)
  have hrec_loop : records hL (assignedRounds (loopAssignment hL hT1)) 1 = r₀ :=
    records_loopAssignment hL hT1
  have hge_ev :
      (1 / 2) * ∑ S with allLoopLeaked hL hT S, faultWeight (rate 0 pL) S ≤
        ∑ ω with CircuitLogicalFailure hL (A ω)
          (dec (records hL (assignedRounds (A ω)) 1)), w ω := by
    rcases hdich with hfail | hfail
    · let sub : Finset Ω := (univ.filter (allLoopLeaked hL hT)).image fun S => (S, true)
      have hsub : sub ⊆ univ.filter fun ω : Ω =>
          CircuitLogicalFailure hL (A ω) (dec (records hL (assignedRounds (A ω)) 1)) := by
        intro ω hω
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hω
        have hall := (mem_filter.mp hS).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [A, hall, true_and, ↓reduceIte, hrec_loop]
        exact hfail
      calc (1 / 2) * ∑ S with allLoopLeaked hL hT S, faultWeight (rate 0 pL) S
          = ∑ S with allLoopLeaked hL hT S, w (S, true) := by rw [Finset.mul_sum]
        _ = ∑ ω ∈ sub, w ω := by
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw0 _
    · let sub : Finset Ω := (univ.filter (allLoopLeaked hL hT)).image fun S => (S, false)
      have hsub : sub ⊆ univ.filter fun ω : Ω =>
          CircuitLogicalFailure hL (A ω) (dec (records hL (assignedRounds (A ω)) 1)) := by
        intro ω hω
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hω
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [A, Bool.false_eq_true, false_and, ↓reduceIte]
        exact hfail
      calc (1 / 2) * ∑ S with allLoopLeaked hL hT S, faultWeight (rate 0 pL) S
          = ∑ S with allLoopLeaked hL hT S, w (S, false) := by rw [Finset.mul_sum]
        _ = ∑ ω ∈ sub, w ω := by
            rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw0 _
  have hprob := prob_allLoopLeaked_ge hL hT hp0 hp1
  linarith

/-- Whenever `0 < pL ≤ 1` and `T ≥ 2 * log L / pL + 1` (`L ≥ 2`), the persistent-leakage lower
bound is at least `(1 / 2) * (1 - 1 / L)`. -/
theorem persistent_lower_bound_ge_of_log {L T : ℕ} (hL : 2 ≤ L) {pL : ℝ}
    (hp0 : 0 < pL) (hp1 : pL ≤ 1)
    (hT : 2 * Real.log (L : ℝ) / pL + 1 ≤ (T : ℝ)) :
    (1 / 2 : ℝ) * (1 - 1 / (L : ℝ)) ≤
      (1 / 2 : ℝ) * (1 - (L : ℝ) * (1 - pL) ^ (T - 1)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have h1p0 : 0 ≤ 1 - pL := by linarith
  have hT1 : 1 ≤ T := by
    have hlog0 : 0 ≤ Real.log (L : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have h1le : (1 : ℝ) ≤ (T : ℝ) := by
      have : 0 ≤ 2 * Real.log (L : ℝ) / pL := by positivity
      linarith
    exact_mod_cast h1le
  have hTm1 : 2 * Real.log (L : ℝ) ≤ pL * ((T - 1 : ℕ) : ℝ) := by
    have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := Nat.cast_sub hT1
    rw [hcast]
    have hdiv : 2 * Real.log (L : ℝ) / pL ≤ (T : ℝ) - 1 := by linarith
    have := (div_le_iff₀ hp0).mp hdiv
    linarith
  have hpow : (1 - pL) ^ (T - 1) ≤ (1 / (L : ℝ)) ^ 2 := by
    calc (1 - pL) ^ (T - 1)
        ≤ Real.exp (-pL) ^ (T - 1) :=
          pow_le_pow_left₀ h1p0 (by linarith [Real.add_one_le_exp (-pL)]) _
      _ = Real.exp (-(((T - 1 : ℕ) : ℝ) * pL)) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(2 * Real.log (L : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (L : ℝ)))⁻¹ ^ 2 := by
          have h2 : (2 : ℝ) * Real.log (L : ℝ) = ((2 : ℕ) : ℝ) * Real.log (L : ℝ) := by
            norm_num
          rw [Real.exp_neg, h2, Real.exp_natCast_mul, inv_pow]
      _ = (1 / (L : ℝ)) ^ 2 := by rw [Real.exp_log hLpos, one_div]
  have hmul : (L : ℝ) * (1 - pL) ^ (T - 1) ≤ 1 / (L : ℝ) := by
    calc (L : ℝ) * (1 - pL) ^ (T - 1)
        ≤ (L : ℝ) * (1 / (L : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hpow (le_of_lt hLpos)
      _ = 1 / (L : ℝ) := by field_simp
  linarith

/-- Whenever `T(L) ≥ 2 * log L / pL + 1`, the persistent-leakage failure lower bound tends to
`1 / 2` as `L → ∞` (`docs/new-results/leakage-surface.tex`, Proposition `prop:persistent`). -/
theorem persistent_lower_bound_tendsto_half {pL : ℝ} (hp0 : 0 < pL) (hp1 : pL ≤ 1)
    {T : ℕ → ℕ} (hT : ∀ n, 2 * Real.log ((n + 2 : ℕ) : ℝ) / pL + 1 ≤ (T n : ℝ)) :
    Tendsto (fun n => (1 / 2 : ℝ) * (1 - ((n + 2 : ℕ) : ℝ) * (1 - pL) ^ (T n - 1)))
      atTop (nhds (1 / 2)) := by
  have hlow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 - 1 / ((n + 2 : ℕ) : ℝ)))
      atTop (nhds (1 / 2)) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have hc := tendsto_inv_atTop_zero.comp hnat
      simpa only [Function.comp_def, one_div] using hc
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul (1 / 2 : ℝ)
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => persistent_lower_bound_ge_of_log (by omega) hp0 hp1 (hT n)) (fun n => ?_)
  have h1p0 : 0 ≤ 1 - pL := by linarith
  have hnonneg : 0 ≤ ((n + 2 : ℕ) : ℝ) * (1 - pL) ^ (T n - 1) := by positivity
  linarith

end Leakage

end Toric.Extraction
