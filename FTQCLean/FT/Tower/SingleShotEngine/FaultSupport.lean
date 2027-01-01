/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Fault

/-!
# The support of the error vectors of a fault pattern

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`),
the error vectors `Spec.errX F`, `Spec.errZ F` of a fault pattern `F` are supported in the effects
(`PhysEff.effX`, `PhysEff.effZ`) of the faulty engine cells (Gottesman `arXiv:1310.2984v3`, §5 for
the extraction, §6 for the transversal `CNOT`s) and of the faulty boundary waits, their read-out
parts in the faulty read-outs. A boundary wait is a counted location with the label of its
read-out location; its fault acts on the data, at the last index of the engine in the round before
the boundary (`Spec.bwEff`). This is the shape of the event of `TeleTowerBound`, with the
counted locations split by `Spec.cellSplit` into locations with effects and read-out locations.

## Main statements

* `SingleShotBlocks.Phys.Spec.partner`, `Spec.isTgt`: the transversal `CNOT`s of the run, as
  used by the effects.
* `SingleShotBlocks.Phys.Spec.effXC`, `Spec.effZC`, `Spec.bwEff`: the effects of the counted
  locations, the read-out location of a boundary wait included.
* `SingleShotBlocks.Phys.Spec.cellSplit`, `Spec.biUnion_cellSplit`: the counted locations as
  locations with effects and read-out locations.
* `SingleShotBlocks.Phys.Spec.cellE_X_eq_restrictTo`, `cellE_Z_eq_restrictTo`: the flips of the
  counted locations are their restriction to the effects of the faulty counted locations.
* `SingleShotBlocks.Phys.Spec.readE_eq_readFlip`: the read-out flips are their restriction to the
  faulty read-outs.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §5 (error correction) and §6
(gates).
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  (F : E.Lab → Fault)

/-! ### The transversal `CNOT`s of the run -/

open Classical in
/-- **The partner of a block** in round `t`: the target block of the transversal `CNOT` whose
control is block `i` in round `t`, the first ancilla block of a gate on its data block or the
target of a link on its control (Gottesman `arXiv:1310.2984v3`, §6). -/
noncomputable def partner (t : Fin T) (i : Fin B) : Option (Fin B) :=
  if h : ∃ k, E.CnotAt t k ∧ (E.chain.gate k).data = i then
    some (E.chain.gate (Classical.choose h)).anc₁
  else if h' : ∃ k e, E.LinkAt t k e ∧ e.1 = i then
    some (Classical.choose (Classical.choose_spec h')).2
  else none

/-- **A target block** in round `t`: the target of a transversal `CNOT`, the first ancilla block of
a gate or the target block of a link. -/
def isTgt (t : Fin T) (i : Fin B) : Bool :=
  decide ((∃ k, E.CnotAt t k ∧ (E.chain.gate k).anc₁ = i) ∨ ∃ k e, E.LinkAt t k e ∧ e.2 = i)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem partner_eq {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) :
    E.partner t (E.chain.gate k).data = some (E.chain.gate k).anc₁ := by
  have h : ∃ k', E.CnotAt t k' ∧ (E.chain.gate k').data = (E.chain.gate k).data := ⟨k, hk, rfl⟩
  rw [partner, dite_eq_left h, E.cnotAt_unique (Classical.choose_spec h).1 hk]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem partner_eq_link {t : Fin T} {k : Fin Nt} {e : Fin B × Fin B} (hk : E.LinkAt t k e) :
    E.partner t e.1 = some e.2 := by
  have h' : ∃ k' e', E.LinkAt t k' e' ∧ e'.1 = e.1 := ⟨k, e, hk, rfl⟩
  rw [partner, dite_eq_right fun ⟨k', hk', _⟩ => E.not_linkAt_of_cnotAt hk' hk,
    dite_eq_left h', (E.linkAt_unique (Classical.choose_spec (Classical.choose_spec h')).1 hk).2]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem partner_eq_none {t : Fin T} {i : Fin B} (hc : ¬ E.InCnot t i) (hl : ¬ E.InLink t i) :
    E.partner t i = none := by
  rw [partner, dite_eq_right fun ⟨k, hk, hi⟩ => hc ⟨k, hk, Or.inl hi⟩,
    dite_eq_right fun ⟨k, e, he, hi⟩ => hl ⟨k, e, he, Or.inl hi⟩]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem isTgt_eq_false {t : Fin T} {i : Fin B} (hc : ¬ E.InCnot t i) (hl : ¬ E.InLink t i) :
    E.isTgt t i = false :=
  decide_eq_false fun h => h.elim (fun ⟨k, hk, hi⟩ => hc ⟨k, hk, Or.inr hi⟩)
    fun ⟨k, e, he, hi⟩ => hl ⟨k, e, he, Or.inr hi⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The flip of the gate step on a live block vanishes** when the gate-step locations of the
live blocks whose effect (`PhysEff.gateEff`) contains its qubit are fault-free. -/
theorem gateFlip_eq_zero (sec : Bool) {C : Type} [DecidableEq C] {t : Fin T} {i : Fin B} {q : Q}
    (hl : E.live t i = true)
    (hz : ∀ i', E.live t i' = true →
      (.inl ((i, q), 0, t) : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) ∈
        PhysEff.gateEff (S₀ := E.S₀) (s := E.s) E.partner E.isTgt t i' q →
      E.pfl sec F (E.cellD t i' q E.gateJ) = 0) :
    E.gateFlip sec F t i q = 0 := by
  by_cases hc : E.InCnot t i
  · obtain ⟨k, hk, hik⟩ := hc
    have hda := (E.chain.gate k).data_ne_anc₁
    have h0 := hz _ hk.2.1
    rw [E.gateFlip_of_cnotAt sec F hk hik]
    rcases hik with rfl | rfl
    · rw [h0 (by simp [PhysEff.gateEff, E.partner_eq hk])]
      simp [hda.symm]
    · rw [h0 (by simp [PhysEff.gateEff, E.partner_eq hk])]
      simp [hda]
  by_cases hl' : E.InLink t i
  · obtain ⟨k, e, hk, hie⟩ := hl'
    have hne := E.chain.link_ne k e hk.2.1
    have h0 := hz _ hk.2.2.1
    rw [E.gateFlip_of_linkAt sec F hk hie]
    rcases hie with rfl | rfl
    · rw [h0 (by simp [PhysEff.gateEff, E.partner_eq_link hk])]
      simp [hne.symm]
    · rw [h0 (by simp [PhysEff.gateEff, E.partner_eq_link hk])]
      simp [hne]
  rw [E.gateFlip_of_not_inCnot sec F hc hl', hz i hl (by
    simp [PhysEff.gateEff, E.partner_eq_none hc hl', E.isTgt_eq_false hc hl'])]
  rfl

/-- The `X` effects of the engine cells of the run. -/
noncomputable abbrev effXE :
    EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s → Finset (ExtLoc (Fin B × Q) (Fin B × CX) (E.s * E.S₀) T) :=
  PhysEff.effX E.HX E.HZ E.τX E.τZ E.slot E.live E.partner E.isTgt

/-- The `Z` effects of the engine cells of the run. -/
noncomputable abbrev effZE :
    EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s → Finset (ExtLoc (Fin B × Q) (Fin B × CZ) (E.s * E.S₀) T) :=
  PhysEff.effZ E.HX E.HZ E.τX E.τZ E.slot E.live E.partner E.isTgt

/-- The engine cells have decidable equality. -/
instance instDecidableEqEngineLocCSS {S₀ s : ℕ} :
    DecidableEq (EngineLoc Q (CX ⊕ CZ) B T S₀ s) :=
  letI : DecidableEq ((Q × Fin (s * S₀ + 1)) ⊕ ((CX ⊕ CZ) × Fin S₀)) := inferInstance
  inferInstanceAs (DecidableEq (Fin T × Fin B × _))

/-! ### The effects of the boundary waits -/

/-- **The effect of the boundary wait** at the counted read-out location `r = (t, i, q)`: when
block `i` carries a code block across the boundary `t < T` (`Spec.WaitAt`), the fault of the wait
on qubit `q` at the read-out time step acts on the data as a flip at the last index `s S₀` of the
engine in round `t - 1` (`Spec.flipS`); empty at the other read-out locations. -/
def bwEff {C : Type} (r : RLoc (Fin B) Q T) :
    Finset (ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) :=
  if h : (r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1 then
    {.inl ((r.2.1, r.2.2), Fin.last _, ⟨r.1 - 1, by omega⟩)}
  else ∅

/-- The `X` effects of the counted locations of the run: the engine cells (`Spec.effXE`) and the
read-out locations, whose effect is that of their boundary wait (`Spec.bwEff`). -/
noncomputable abbrev effXC :
    EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T →
      Finset (ExtLoc (Fin B × Q) (Fin B × CX) (E.s * E.S₀) T) :=
  Sum.elim E.effXE E.bwEff

/-- The `Z` effects of the counted locations of the run: the engine cells (`Spec.effZE`) and the
read-out locations, whose effect is that of their boundary wait (`Spec.bwEff`). -/
noncomputable abbrev effZC :
    EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T →
      Finset (ExtLoc (Fin B × Q) (Fin B × CZ) (E.s * E.S₀) T) :=
  Sum.elim E.effZE E.bwEff

/-- **The counted locations as locations with effects and read-out locations**: an engine cell
and the read-out location of a boundary wait (`Spec.WaitAt`) are locations with effects, the other
read-out locations stay read-out locations. -/
def cellSplit :
    EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T ↪
      (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T) ⊕ RLoc (Fin B) Q T where
  toFun l := match l with
    | .inl e => .inl (.inl e)
    | .inr r => if (r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1 then .inl (.inr r) else .inr r
  inj' := by
    rintro (e | r) (e' | r') h
    · simpa using h
    · dsimp only at h
      split_ifs at h
      simp at h
    · dsimp only at h
      split_ifs at h
      simp at h
    · dsimp only at h
      split_ifs at h <;> simpa using h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- `Spec.cellSplit` at a read-out location. -/
theorem cellSplit_inr (r : RLoc (Fin B) Q T) :
    E.cellSplit (.inr r) =
      if (r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1 then .inl (.inr r) else .inr r :=
  rfl

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- A location that `Spec.cellSplit` sends to a location with effects is that location. -/
theorem eq_of_cellSplit_eq_inl {a l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T}
    (h : E.cellSplit a = .inl l) : l = a := by
  rcases a with e | r
  · exact (Sum.inl_injective h).symm
  · rw [cellSplit_inr] at h
    split_ifs at h
    exact (Sum.inl_injective h).symm

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- `Spec.cellSplit` keeps the read-out location of a block that does not wait as a read-out
location. -/
theorem cellSplit_inr_of_not {r : RLoc (Fin B) Q T} (h : ¬ ((r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1)) :
    E.cellSplit (.inr r) = .inr r :=
  ite_eq_right h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The effects of the counted locations, read through `Spec.cellSplit`**: the read-out
locations that `Spec.cellSplit` keeps as read-out locations have no effect, so the effects of the
locations with effects of `A.map cellSplit` are those of `A`. -/
theorem biUnion_cellSplit {C : Type} [DecidableEq C]
    (f : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s →
      Finset (ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T))
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T)) :
    (A.map E.cellSplit).toLeft.biUnion (Sum.elim f E.bwEff) = A.biUnion (Sum.elim f E.bwEff) := by
  ext x
  simp only [mem_biUnion, mem_toLeft, mem_map]
  constructor
  · rintro ⟨l, ⟨a, ha, hal⟩, hx⟩
    exact ⟨a, ha, E.eq_of_cellSplit_eq_inl hal ▸ hx⟩
  · rintro ⟨a, ha, hx⟩
    refine ⟨a, ⟨a, ha, ?_⟩, hx⟩
    rcases a with e | r
    · rfl
    · rw [cellSplit_inr]
      have hw : (r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1 := by
        by_contra hw
        simp [bwEff, hw] at hx
      rw [ite_eq_left hw]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The effect of a boundary wait is at most one data flip at the last index of a round.** -/
theorem exists_of_mem_bwEff {C : Type} {r : RLoc (Fin B) Q T}
    {e : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T} (h : e ∈ E.bwEff r) :
    ∃ hT : (r.1 : ℕ) < T, E.WaitAt r.1 r.2.1 ∧
      e = .inl ((r.2.1, r.2.2), Fin.last _, ⟨r.1 - 1, by omega⟩) := by
  unfold bwEff at h
  split_ifs at h with hw
  · exact ⟨hw.1, hw.2, mem_singleton.1 h⟩
  · simp at h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The spreads of the counted locations**: at most `s'` when those of the engine cells are, for
`1 ≤ s'` (the effect of a boundary wait has at most one element). -/
theorem card_elim_bwEff_le {C : Type} {s' : ℕ}
    (f : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s →
      Finset (ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T))
    (hf : ∀ l, #(f l) ≤ s') (h1 : 1 ≤ s')
    (l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T) :
    #(Sum.elim f E.bwEff l) ≤ s' := by
  rcases l with l | r
  · exact hf l
  · refine le_trans (card_le_one.2 fun a ha b hb => ?_) h1
    rw [(E.exists_of_mem_bwEff ha).2.2, (E.exists_of_mem_bwEff hb).2.2]

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The multiplicities of the counted locations**: at most `K ≥ 2` when those of the engine
cells are, and at most one engine cell reaches a data flip at the last index `s S₀` of a round.
At most one boundary wait reaches a location, a data flip at the last index of a round (the wait
of its qubit at the next boundary), so with the engine cell of the last step of the round at most
two counted locations reach it. -/
theorem card_filter_elim_bwEff_le {C : Type} [DecidableEq C] {K : ℕ}
    (f : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s →
      Finset (ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T))
    (hK : ∀ e, #(univ.filter fun l => e ∈ f l) ≤ K)
    (h1 : ∀ i q t, #(univ.filter fun l =>
      (.inl ((i, q), Fin.last _, t) : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) ∈ f l) ≤ 1)
    (h2 : 2 ≤ K) (e : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) :
    #(univ.filter fun l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T =>
      e ∈ Sum.elim f E.bwEff l) ≤ K := by
  rw [card_filter, ← univ_disjSum_univ, sum_disjSum, ← card_filter, ← card_filter]
  by_cases hr : ∃ r, e ∈ E.bwEff r
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨hT, -, rfl⟩ := E.exists_of_mem_bwEff hr
    have hb : #(univ.filter fun r' : RLoc (Fin B) Q T =>
        (.inl ((r.2.1, r.2.2), Fin.last _, ⟨r.1 - 1, by omega⟩) :
          ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) ∈ Sum.elim f E.bwEff (.inr r')) ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have hae := E.exists_of_mem_bwEff (mem_filter.1 ha).2
      have hbe := E.exists_of_mem_bwEff (mem_filter.1 hb).2
      have ha0 := hae.2.1
      have hb0 := hbe.2.1
      have hab := hae.2.2.symm.trans hbe.2.2
      simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at hab
      obtain ⟨⟨h2', h3'⟩, h1'⟩ := hab
      have := ha0.1
      have := hb0.1
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext h2' h3')
    exact (add_le_add (h1 r.2.1 r.2.2 ⟨r.1 - 1, by omega⟩) hb).trans (by omega)
  · push Not at hr
    have h0 : #(univ.filter fun r : RLoc (Fin B) Q T => e ∈ Sum.elim f E.bwEff (.inr r)) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ => hr r)
    rw [h0, add_zero]
    exact hK e

/-! ### The read-out flips -/

omit [Fintype CX] [Fintype CZ] in
/-- **The read-out flips are those of the faulty read-outs** that `Spec.cellSplit` keeps as
read-out locations: the read-out flip of a boundary wait is zero (`Spec.readE`). -/
theorem readE_eq_readFlip (sec : Bool)
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ r : RLoc (Fin B) Q T, F (.inl (.inr r)) ≠ 0 → Sum.inr r ∈ A) :
    E.readE sec F = readFlip (A.map E.cellSplit) (E.readE sec F) := by
  funext r
  unfold readFlip
  split_ifs with h
  · rfl
  · by_cases hw : (r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1
    · rw [readE, ite_eq_left hw]
    have h0 : F (.inl (.inr r)) = 0 := by_contra fun h' =>
      h (mem_map.2 ⟨_, hA r h', E.cellSplit_inr_of_not hw⟩)
    simp only [readE, hw, ↓reduceIte, lR, pfl]
    rw [show (Sum.inl (Sum.inr (r.1, r.2.1, r.2.2)) : E.Lab) = .inl (.inr r) from rfl, h0]
    cases sec <;> rfl

/-! ### The `X` flips of the counted locations -/

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The picture of a fault-free counted location has no flip. -/
theorem pfl_eq_zero_of {sec : Bool} {l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T}
    (h : F (.inl l) = 0) : E.pfl sec F (.inl l) = 0 := by
  cases sec <;> simp [pfl, h]

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- **The flip of the boundary wait at the boundary `t + 1` vanishes** when its read-out location
is fault-free or when its effect does not contain the location `(i, q)` at the last index of
round `t`. -/
theorem bwFlipN_eq_zero (sec : Bool) {C : Type} {t : Fin T} {i : Fin B} {q : Q}
    {k : Fin (E.s * E.S₀ + 1)} (hk : (k : ℕ) = E.s * E.S₀)
    (hz : ∀ r : RLoc (Fin B) Q T,
      (.inl ((i, q), k, t) : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) ∈ E.bwEff r →
      F (.inl (.inr r)) = 0) :
    E.bwFlipN sec F (t + 1) i q = 0 := by
  unfold bwFlipN
  split_ifs with hT
  · unfold bwFlip
    split_ifs with hW
    · have h0 := hz (⟨t + 1, by omega⟩, i, q) (by
        rw [bwEff, dite_eq_left (show ((⟨t + 1, _⟩ : Fin (T + 1)) : ℕ) < T ∧ _ from ⟨hT, hW⟩),
          mem_singleton]
        exact congrArg Sum.inl (Prod.ext rfl (Prod.ext (Fin.ext hk) (Fin.ext (by simp)))))
      rw [show E.lR (⟨t + 1, hT⟩ : Fin T).castSucc i q = .inl (.inr (⟨t + 1, by omega⟩, i, q))
        from rfl, E.pfl_eq_zero_of F h0]
      rfl
    · rfl
  · rfl

omit [DecidableEq CZ] in
/-- **The `X` flips of the counted locations vanish outside the effects of the faulty counted
locations** (Gottesman `arXiv:1310.2984v3`, §5 and §6), the boundary waits included. -/
theorem cellE_X_eq_zero (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl l) ≠ 0 → l ∈ A)
    {e : ExtLoc (Fin B × Q) (Fin B × CX) (E.s * E.S₀) T}
    (he : e ∉ A.biUnion E.effXC) :
    E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2)) e = 0 := by
  have hz : ∀ l, e ∈ E.effXE l → E.pfl false F (.inl (.inl l)) = 0 := fun l hl =>
    E.pfl_eq_zero_of F (by_contra fun h => he (mem_biUnion.2 ⟨.inl l, hA _ h, hl⟩))
  have hzR : ∀ r, e ∈ E.bwEff r → F (.inl (.inr r)) = 0 := fun r hr =>
    by_contra fun h => he (mem_biUnion.2 ⟨.inr r, hA _ h, hr⟩)
  have hzD : ∀ t' i' q' J, e ∈ E.effXE (t', i', .inl (q', J)) →
      E.pfl false F (E.cellD t' i' q' J) = 0 := fun _ _ _ _ h => hz _ h
  have hzA : ∀ t' i' a j, e ∈ E.effXE (t', i', .inr (a, j)) →
      E.pfl false F (E.cellA t' i' a j) = 0 := fun _ _ _ _ h => hz _ h
  rcases e with ⟨⟨i, q⟩, k, t⟩ | ⟨⟨i, c⟩, t⟩ | r
  · have hbw : (if (k : ℕ) = E.s * E.S₀ then E.bwFlipN false F (t + 1) i q else 0) = 0 := by
      split_ifs with hk
      · exact E.bwFlipN_eq_zero F false hk hzR
      · rfl
    simp only [cellE, flipS, hbw, add_zero]
    split_ifs with hl hk0
    · obtain rfl : k = 0 := Fin.ext hk0
      have hgate : ∀ i', E.live t i' = true →
          E.effXE (t, i', .inl (q, E.gateJ)) = PhysEff.gateEff E.partner E.isTgt t i' q := by
        intro i' hl'
        simp [PhysEff.eff, hl', gateJ]
      exact E.gateFlip_eq_zero F _ hl fun i' hl' h =>
        hzD t i' q E.gateJ (by rw [hgate _ hl']; exact h)
    · obtain ⟨J, hJ⟩ : ∃ J, (k : ℕ) = J + 1 := ⟨k - 1, by omega⟩
      have hJs : J < E.s * E.S₀ := by have := k.isLt; omega
      rw [show (k : ℕ) - 1 = J by omega]
      unfold stepFlip
      split_ifs with hsl
      · set j : Fin E.S₀ := ⟨J - E.slot i * E.S₀, by rw [add_one_mul] at hsl; omega⟩ with hj
        have hkj : k = PhysEff.slotIdx E.slot i j := Fin.ext (by simp [hj]; omega)
        have hanc : ∀ a j, E.effXE (t, i, .inr (a, j)) =
            PhysEff.ancEff E.HX E.HZ E.τX E.τZ E.slot t i a j := by
          intro a j
          simp [PhysEff.eff, hl]
        unfold dataFlip
        rw [sum_eq_zero, zero_add]
        · split_ifs with hbusy
          · rfl
          · rw [show E.slotLab t i (.dat q j) = E.cellD t i q ⟨E.slot i * E.S₀ + j,
              Nat.lt_succ_of_lt (slot_mul_add_lt (E.slot i).isLt j.isLt)⟩ from rfl, hzD]
            · rfl
            have hnb : ¬ PhysEff.BusyAt E.HX E.HZ E.τX E.τZ E.slot i (E.slot i * E.S₀ + j) q :=
              fun h => hbusy ((PhysEff.busyAt_iff_busy _ _ _ _).1 h)
            have hlt : E.slot i * E.S₀ + (j : ℕ) < E.s * E.S₀ :=
              slot_mul_add_lt (E.slot i).isLt j.isLt
            have hk' : k = ⟨E.slot i * E.S₀ + j + 1, by omega⟩ := Fin.ext (by simp [hj]; omega)
            simp [PhysEff.eff, hl, hlt, hnb, hk']
        · intro a _
          refine ite_eq_right_iff.2 fun hτ => ?_
          by_cases hH : cssH E.HX E.HZ a q = 0
          · rw [hH, zero_mul]
          rcases a with c | c
          · simp only [rdS, Sum.isLeft_inl, Bool.cond_false, ite_true, add_zero]
            rw [show E.slotLab t i (.anc (.inl c) j) = E.cellA t i (.inl c) j from rfl, hzA]
            · simp
            rw [hanc]
            simp only [PhysEff.ancEff, mem_insert, mem_image, mem_filter, mem_univ,
              true_and]
            exact Or.inr ⟨q, ⟨hH, by simpa using hτ⟩, by rw [hkj]⟩
          · have hmem : ∀ j' : Fin E.S₀, j' ≤ j →
                (.inl ((i, q), k, t) : ExtLoc (Fin B × Q) (Fin B × CX) (E.s * E.S₀) T) ∈
                  E.effXE (t, i, .inr (.inr c, j')) := by
              intro j' hj'
              rw [hanc]
              simp only [PhysEff.ancEff, mem_image, mem_filter, mem_univ, true_and]
              have hτ' : E.τZ c q = j := hτ
              refine ⟨q, ⟨hH, hτ' ▸ hj'⟩, ?_⟩
              rw [hkj, hτ']
            simp only [rdS, Sum.isLeft_inr, Bool.cond_false, Bool.false_eq_true, ite_false]
            rw [show E.slotLab t i (.anc (.inr c) j) = E.cellA t i (.inr c) j from rfl,
              hzA _ _ _ _ (hmem j le_rfl), wv, sum_eq_zero]
            · simp
            intro j' hj'
            rw [mem_filter] at hj'
            rw [show E.slotLab t i (.anc (.inr c) j') = E.cellA t i (.inr c) j' from rfl,
              hzA _ _ _ _ (hmem j' (le_of_lt hj'.2))]
            simp
      · rw [hzD t i q ⟨J, by omega⟩]
        · rfl
        have hnb : ¬ PhysEff.BusyAt E.HX E.HZ E.τX E.τZ E.slot i J q := by
          rintro (⟨c, -, he'⟩ | ⟨c, -, he'⟩)
          · have := (E.τX c q).isLt
            exact hsl ⟨by omega, by rw [add_one_mul]; omega⟩
          · have := (E.τZ c q).isLt
            exact hsl ⟨by omega, by rw [add_one_mul]; omega⟩
        have hk' : k = ⟨J + 1, by omega⟩ := Fin.ext hJ
        simp [PhysEff.eff, hl, hJs, hnb, hk']
    · rfl
  · simp only [cellE, outFlip]
    split_ifs with hl
    · have hanc : ∀ j, (.inr (.inl ((i, c), t)) :
          ExtLoc (Fin B × Q) (Fin B × CX) (E.s * E.S₀) T) ∈ E.effXE (t, i, .inr (.inl c, j)) := by
        intro j
        simp [PhysEff.eff, hl, PhysEff.ancEff]
      rw [sum_eq_zero fun j _ => by rw [hzA _ _ _ _ (hanc j)]; rfl, hzA _ _ _ _ (hanc _)]
      rfl
    · rfl
  · rfl

omit [DecidableEq CZ] in
/-- **The `X` flips of the counted locations are their restriction to the effects of the faulty
counted locations** (the shape of the event of `TeleTowerBound`). -/
theorem cellE_X_eq_restrictTo
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl l) ≠ 0 → l ∈ A) :
    E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2)) =
      restrictTo (A.biUnion E.effXC)
        (E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2))) := by
  funext e
  unfold restrictTo
  split_ifs with h
  · rfl
  · exact E.cellE_X_eq_zero F A hA h

omit [DecidableEq CX] in
/-- **The `Z` flips of the counted locations vanish outside the effects of the faulty counted
locations** (Gottesman `arXiv:1310.2984v3`, §5 and §6), the boundary waits included. -/
theorem cellE_Z_eq_zero (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl l) ≠ 0 → l ∈ A)
    {e : ExtLoc (Fin B × Q) (Fin B × CZ) (E.s * E.S₀) T}
    (he : e ∉ A.biUnion E.effZC) :
    E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2)) e = 0 := by
  have hz : ∀ l, e ∈ E.effZE l → E.pfl true F (.inl (.inl l)) = 0 := fun l hl =>
    E.pfl_eq_zero_of F (by_contra fun h => he (mem_biUnion.2 ⟨.inl l, hA _ h, hl⟩))
  have hzR : ∀ r, e ∈ E.bwEff r → F (.inl (.inr r)) = 0 := fun r hr =>
    by_contra fun h => he (mem_biUnion.2 ⟨.inr r, hA _ h, hr⟩)
  have hzD : ∀ t' i' q' J, e ∈ E.effZE (t', i', .inl (q', J)) →
      E.pfl true F (E.cellD t' i' q' J) = 0 := fun _ _ _ _ h => hz _ h
  have hzA : ∀ t' i' a j, e ∈ E.effZE (t', i', .inr (a, j)) →
      E.pfl true F (E.cellA t' i' a j) = 0 := fun _ _ _ _ h => hz _ h
  rcases e with ⟨⟨i, q⟩, k, t⟩ | ⟨⟨i, c⟩, t⟩ | r
  · have hbw : (if (k : ℕ) = E.s * E.S₀ then E.bwFlipN true F (t + 1) i q else 0) = 0 := by
      split_ifs with hk
      · exact E.bwFlipN_eq_zero F true hk hzR
      · rfl
    simp only [cellE, flipS, hbw, add_zero]
    split_ifs with hl hk0
    · obtain rfl : k = 0 := Fin.ext hk0
      have hgate : ∀ i', E.live t i' = true →
          E.effZE (t, i', .inl (q, E.gateJ)) = PhysEff.gateEff E.partner E.isTgt t i' q := by
        intro i' hl'
        simp [PhysEff.eff, hl', gateJ]
      exact E.gateFlip_eq_zero F _ hl fun i' hl' h =>
        hzD t i' q E.gateJ (by rw [hgate _ hl']; exact h)
    · obtain ⟨J, hJ⟩ : ∃ J, (k : ℕ) = J + 1 := ⟨k - 1, by omega⟩
      have hJs : J < E.s * E.S₀ := by have := k.isLt; omega
      rw [show (k : ℕ) - 1 = J by omega]
      unfold stepFlip
      split_ifs with hsl
      · set j : Fin E.S₀ := ⟨J - E.slot i * E.S₀, by rw [add_one_mul] at hsl; omega⟩ with hj
        have hkj : k = PhysEff.slotIdx E.slot i j := Fin.ext (by simp [hj]; omega)
        have hanc : ∀ a j, E.effZE (t, i, .inr (a, j)) =
            PhysEff.ancEff E.HZ E.HX E.τZ E.τX E.slot t i a.swap j := by
          intro a j
          simp [PhysEff.eff, hl]
        unfold dataFlip
        rw [sum_eq_zero, zero_add]
        · split_ifs with hbusy
          · rfl
          · rw [show E.slotLab t i (.dat q j) = E.cellD t i q ⟨E.slot i * E.S₀ + j,
              Nat.lt_succ_of_lt (slot_mul_add_lt (E.slot i).isLt j.isLt)⟩ from rfl, hzD]
            · rfl
            have hnb : ¬ PhysEff.BusyAt E.HZ E.HX E.τZ E.τX E.slot i (E.slot i * E.S₀ + j) q :=
              fun h => hbusy ((PhysEff.busyAt_iff_busy _ _ _ _).1
                ((PhysEff.busyAt_comm _ _ _ _ _ _ _ _).1 h))
            have hlt : E.slot i * E.S₀ + (j : ℕ) < E.s * E.S₀ :=
              slot_mul_add_lt (E.slot i).isLt j.isLt
            have hk' : k = ⟨E.slot i * E.S₀ + j + 1, by omega⟩ := Fin.ext (by simp [hj]; omega)
            simp [PhysEff.eff, hl, hlt, hnb, hk']
        · intro a _
          refine ite_eq_right_iff.2 fun hτ => ?_
          by_cases hH : cssH E.HX E.HZ a q = 0
          · rw [hH, zero_mul]
          rcases a with c | c
          · have hmem : ∀ j' : Fin E.S₀, j' ≤ j →
                (.inl ((i, q), k, t) : ExtLoc (Fin B × Q) (Fin B × CZ) (E.s * E.S₀) T) ∈
                  E.effZE (t, i, .inr (.inl c, j')) := by
              intro j' hj'
              rw [hanc]
              simp only [Sum.swap_inl, PhysEff.ancEff, mem_image, mem_filter, mem_univ, true_and]
              have hτ' : E.τX c q = j := hτ
              refine ⟨q, ⟨hH, hτ' ▸ hj'⟩, ?_⟩
              rw [hkj, hτ']
            simp only [rdS, Sum.isLeft_inl, Bool.cond_true, Bool.not_true, Bool.false_eq_true,
              ite_false]
            rw [show E.slotLab t i (.anc (.inl c) j) = E.cellA t i (.inl c) j from rfl,
              hzA _ _ _ _ (hmem j le_rfl), wv, sum_eq_zero]
            · simp
            intro j' hj'
            rw [mem_filter] at hj'
            rw [show E.slotLab t i (.anc (.inl c) j') = E.cellA t i (.inl c) j' from rfl,
              hzA _ _ _ _ (hmem j' (le_of_lt hj'.2))]
            simp
          · simp only [rdS, Sum.isLeft_inr, Bool.cond_true, Bool.not_false, ite_true, add_zero]
            rw [show E.slotLab t i (.anc (.inr c) j) = E.cellA t i (.inr c) j from rfl, hzA]
            · simp
            rw [hanc]
            simp only [Sum.swap_inr, PhysEff.ancEff, mem_insert, mem_image, mem_filter, mem_univ,
              true_and]
            exact Or.inr ⟨q, ⟨hH, by simpa using hτ⟩, by rw [hkj]⟩
      · rw [hzD t i q ⟨J, by omega⟩]
        · rfl
        have hnb : ¬ PhysEff.BusyAt E.HZ E.HX E.τZ E.τX E.slot i J q := by
          rintro (⟨c, -, he'⟩ | ⟨c, -, he'⟩)
          · have := (E.τZ c q).isLt
            exact hsl ⟨by omega, by rw [add_one_mul]; omega⟩
          · have := (E.τX c q).isLt
            exact hsl ⟨by omega, by rw [add_one_mul]; omega⟩
        have hk' : k = ⟨J + 1, by omega⟩ := Fin.ext hJ
        simp [PhysEff.eff, hl, hJs, hnb, hk']
    · rfl
  · simp only [cellE, outFlip]
    split_ifs with hl
    · have hanc : ∀ j, (.inr (.inl ((i, c), t)) :
          ExtLoc (Fin B × Q) (Fin B × CZ) (E.s * E.S₀) T) ∈ E.effZE (t, i, .inr (.inr c, j)) := by
        intro j
        simp [PhysEff.eff, hl, PhysEff.ancEff]
      rw [sum_eq_zero fun j _ => by rw [hzA _ _ _ _ (hanc j)]; rfl, hzA _ _ _ _ (hanc _)]
      rfl
    · rfl
  · rfl

omit [DecidableEq CX] in
/-- **The `Z` flips of the counted locations are their restriction to the effects of the faulty
counted locations** (the shape of the event of `TeleTowerBound`). -/
theorem cellE_Z_eq_restrictTo
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl l) ≠ 0 → l ∈ A) :
    E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2)) =
      restrictTo (A.biUnion E.effZC)
        (E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2))) := by
  funext e
  unfold restrictTo
  split_ifs with h
  · rfl
  · exact E.cellE_Z_eq_zero F A hA h

end SingleShotBlocks.Phys.Spec
