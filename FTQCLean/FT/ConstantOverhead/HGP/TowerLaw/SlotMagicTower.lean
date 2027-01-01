/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.MagicTower
import FTQCLean.FT.Tower.Magic.SlotMeasure
import FTQCLean.FT.ConstantOverhead.SingleShot.PairPad
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.SlotPad

/-!
# A tower that delivers encoded magic pairs through measured slots

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95) and teleports a logical gate `U` through the encoded ancilla
`(I ⊗ U)(|00⟩ + |11⟩)` on two blocks of the code (Section 6, l.441–449). For the `π/8` gate this
ancilla is not a stabilizer state, and the source prepares it in a concatenated code and decodes
it level by level (l.449), leaving "a small probability of complete failure of the ancilla, plus
local stochastic noise" (Section 7, l.573). This file gives this library's construction of such
a tower for the `T` gate on one logical qubit `q` of a CSS code `C`, with slots `S` carrying a
slot code `A` (for instance the concatenated 15-bit code on which the `π/8` gate is transversal).

A Steane tower of level `n` prepares the CSS state of `slotChoiCode (bellXCode C) (pairLogZ C q) A`
on the two blocks and the slots (`slotPrep`); every slot is then measured once and only the
decoded class of the outcomes is kept (`slotTail`). The tracking rule is `decFr`: the frame of the
Steane tower on the pair plus `Z^{b w}`, with `b` the decoded class and `w` the logical `Z` of the
second block. This composite is the core of the tower (`slotCorePT`). While the slots are
measured, the pair qubits are idle for two time steps; in Gottesman's basic model a wait is a
location (l.95), so the tower `slotMagicPT` is the core padded with one wait on every pair qubit at
each of these time steps (`PairTower.pad`), scheduled by the wait completion of the schedule of
the core (`slotSched`). The Steane tower carries its own wait-complete schedule
(`Steane.towerSched`), so the schedule of `slotMagicPT` is wait complete for its output qubits.
Every location of the core owns fewer than `slotPadConst = 5` waits, so the tower keeps the
quality of its core with the threshold divided by `5` and the constant multiplied by `5`.

## The residual

The residual of the tower (`slotRes`) is the residual `r` of the Steane tower (`slotBaseRes`) plus
a stabilizer `y` of the CSS state such that `r + y` lies in the bad region of the faulty
locations, read on the pair; `y` is chosen from the faults alone, and the residual is `0` when no
such `y` exists. Outside the failure event `slotCoreFail`, such a `y` exists (`slotRes_spec`), the
residual is supported in the bad region of the pair, and the part of `r + y` on the slots,
together with the faulty slot measurements, avoids the bad sets of the slot code.

## Main definitions

* `FTQCLean.Tower.slotPrep`: the preparation of the CSS state of the pair and the slots.
* `FTQCLean.Tower.slotBaseRes`, `FTQCLean.Tower.slotRes`: the residual of the Steane tower, and
  the residual of the slot tower.
* `FTQCLean.Tower.slotCorePT`, `FTQCLean.Tower.slotCoreFail`: the core of the slot tower and its
  failure event.
* `FTQCLean.Tower.slotSched`, `FTQCLean.Tower.slotWait`: the schedule of the core and the waits of
  the pair qubits.
* `FTQCLean.Tower.slotMagicPT`, `FTQCLean.Tower.slotFail`: the slot tower and its failure event.

## Main statements

* `FTQCLean.Tower.slotRes_spec`: outside the failure event the residual is `r + y` read on the
  pair, for a stabilizer `y` of the CSS state, with `r + y` in the bad region and its slot part
  avoiding the bad sets of the slot code.
* `FTQCLean.Tower.enumerator_slotCorePT_bad_le`, `FTQCLean.Tower.slotCorePT_quality`: the
  quality of the core.
* `FTQCLean.Tower.card_slotCorePT_le`: its size at the level `towerLevel β N`.
* `FTQCLean.Tower.isWaitComplete_slotMagicPT`, `FTQCLean.Tower.depth_slotMagicPT`: the schedule of
  the slot tower is wait complete, of depth that of the Steane tower plus `2`.
* `FTQCLean.Tower.slotMagicPT_quality`, `FTQCLean.Tower.enumerator_slotMagicPT_bad_le`: the
  quality of the slot tower, at `pairThreshold` and `badConst`.
* `FTQCLean.Tower.card_slotMagicPT_le`: its size at the level `towerLevel β N`.
-/

open Finset SmallSetFlip CircuitMemory CSSTower CSSInput PhaseTeleport

namespace FTQCLean.Tower

open Steane SingleShotBlocks.BlockCSS

/-! ### Faults of the composite on its first part -/

section Head

variable {Out O S : Type} [Fintype S] [DecidableEq S] {X' : OutCirc Out (O ⊕ S)}

/-- **The support of the faults on the first part** lies in the part of the fault path in it. -/
theorem filter_headFaults_subset {Φ : Finset (slotTail X').circ.Loc}
    {F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2}
    (h : (slotTail X').circ.frag.Adm Φ F) :
    univ.filter (fun l => headFaults X' F l ≠ 0) ⊆ Φ.preimage Sum.inl Sum.inl_injective.injOn :=
  fun l hl => mem_preimage.2 (by
    by_contra hΦ
    refine (mem_filter.1 hl).2 ?_
    unfold headFaults
    rw [h.1 _ hΦ]
    rfl)

/-- **The faults on the first part are admissible on their support.** -/
theorem adm_filter_headFaults {Φ : Finset (slotTail X').circ.Loc}
    {F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2}
    (h : (slotTail X').circ.frag.Adm Φ F) :
    X'.circ.frag.Adm (univ.filter fun l => headFaults X' F l ≠ 0) (headFaults X' F) :=
  ⟨fun l hl => by simpa using hl, (adm_headFaults h).2⟩

/-- **A slot in the bad region of `X'` is a bad slot of the composite**: if the slot `j` is in the
bad region of the unencoding gadget `G` of `X'` for the part of the fault path in `X'`, it is in
the bad region of the gadget of the slots. -/
theorem mem_slotGadget_region_of_mem_region [Fintype O] (G : UnencodeGadget X'.circ.Loc (O ⊕ S))
    {Φ : Finset (slotTail X').circ.Loc} {j : S}
    (h : Sum.inr j ∈ G.region (Φ.preimage Sum.inl Sum.inl_injective.injOn)) :
    j ∈ (slotGadget X' G).region Φ := by
  obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1 (mem_filter.1 h).2
  refine mem_filter.2 ⟨mem_univ _, (BadFamily.not_avoiding_iff _ _).2
    ⟨f.map Function.Embedding.inl, mem_union_left _ (mem_image_of_mem _ hf), fun l hl => ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hl
  exact mem_preimage.1 (hfΦ hx)

/-- **A slot with a faulty measurement is a bad slot of the composite.** -/
theorem mem_slotGadget_region_of_mem (G : UnencodeGadget X'.circ.Loc (O ⊕ S))
    {Φ : Finset (slotTail X').circ.Loc} {j : S}
    (h : (Sum.inr (Sum.inl j) : (slotTail X').circ.Loc) ∈ Φ) :
    j ∈ (slotGadget X' G).region Φ :=
  mem_filter.2 ⟨mem_univ _, (BadFamily.not_avoiding_iff _ _).2
    ⟨{Sum.inr (Sum.inl j)}, mem_union_right _ (mem_singleton_self _),
      singleton_subset_iff.2 h⟩⟩

end Head

/-! ### The tower -/

section Tower

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The preparation of the CSS state of the pair and the slots**: `cssState` of
`slotChoiCode (bellXCode C) (pairLogZ C q) A`, on the two blocks and the slots. -/
noncomputable abbrev slotPrep : OutCirc Unit ((Q ⊕ Q) ⊕ S) :=
  cssState (slotChoiCode (bellXCode C) (pairLogZ C q) A)

/-- **The residual of the Steane tower** inside the slot tower, with faults `F` at the ideal
record `s`: the residual of `tower (slotPrep C q A) n` for the faults and the record on its
locations, on the two blocks and the slots. -/
noncomputable def slotBaseRes
    (F : (slotTail (tower (slotPrep C q A) n)).circ.Loc →
      Symp (slotTail (tower (slotPrep C q A) n)).circ.Q F2)
    (s : (slotTail (tower (slotPrep C q A) n)).circ.Loc → F2) :
    Symp ((Q ⊕ Q) ⊕ S) F2 :=
  (tower (slotPrep C q A) n).residual (towerFr (slotPrep C q A) n)
    (headFaults _ F) fun l => s (Sum.inl l)

open Classical in
/-- **The residual of the slot tower** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 7, l.573), with faults `F` at the ideal record `s`: the residual `r`
of the Steane tower plus a stabilizer `y` of the CSS state such that `r + y` lies in the bad
region of the unencoding gadget for the faulty locations of the Steane tower, read on the pair;
`0` if no such `y` exists. -/
noncomputable def slotRes
    (F : (slotTail (tower (slotPrep C q A) n)).circ.Loc →
      Symp (slotTail (tower (slotPrep C q A) n)).circ.Q F2)
    (s : (slotTail (tower (slotPrep C q A) n)).circ.Loc → F2) : Symp (Q ⊕ Q) F2 :=
  if h : ∃ y ∈ cssPhase (slotChoiCode (bellXCode C) (pairLogZ C q) A),
      ∀ i, (slotBaseRes C q A n F s + y) i ≠ 0 →
        i ∈ sympRegion ((towerGadget (slotPrep C q A) n).region
          (univ.filter fun l => headFaults _ F l ≠ 0))
  then Symp.comap Sum.inl (slotBaseRes C q A n F s + h.choose) else 0

/-- **The core of the tower of the encoded `T` pair through measured slots at level `n`** (this
library's construction; Gottesman `arXiv:1310.2984v3`, l.95, Section 6, l.441–449, and l.573): the
Steane tower of level `n` over `slotPrep C q A`, followed by one measurement on every slot of which
only the decoded class is kept (`slotTail`). The frame is `decFr` with the logical `Z` of the
second block, the gadget of each output qubit is that of the Steane tower, and the residual is
`slotRes`. -/
noncomputable def slotCorePT : PairTower Unit Q where
  out := slotTail (tower (slotPrep C q A) n)
  fr := decFr _ (towerFr (slotPrep C q A) n) (pairLogZ C q)
  gadget := (towerGadget (slotPrep C q A) n).restrict Function.Embedding.inl
    Function.Embedding.inl
  res := slotRes C q A n

/-- **The failure event of the core**: the part of the fault path in the Steane tower contains a
member of the bad family of its failure event (`towerBad`), or the bad region of the slots
contains a bad set of the slot code (`slotTailFail`). It is monotone in the fault path. -/
def slotCoreFail (Φ : Finset (slotCorePT C q A n).out.circ.Loc) : Prop :=
  slotTailFail _ (towerGadget (slotPrep C q A) n) (towerBad (slotPrep C q A) n) A Φ

/-- The failure event is decidable (classically). -/
noncomputable instance instDecidablePredSlotCoreFail : DecidablePred (slotCoreFail C q A n) :=
  Classical.decPred _

open Classical in
/-- **The residual outside the failure event** (Gottesman `arXiv:1310.2984v3`, Section 6,
l.449, and Section 7, l.573). Let `r = slotBaseRes C q A n F s` be the residual of the Steane
tower. For faults `F` on a fault path `Φ` outside `slotCoreFail`, and an ideal record whose part in
the Steane tower has positive probability, there is a stabilizer `y` of the CSS state such that

* the residual of the slot tower is `r + y` read on the pair;
* `r + y` lies in the bad region of the unencoding gadget for the part of `Φ` in the Steane tower;
* the slots where `r + y` is nonzero, together with the slots whose measurement is faulty, avoid
  the bad sets of the slot code. -/
theorem slotRes_spec {Φ : Finset (slotCorePT C q A n).out.circ.Loc}
    {F : (slotCorePT C q A n).out.circ.Loc → Symp (slotCorePT C q A n).out.circ.Q F2}
    (hF : (slotCorePT C q A n).out.circ.frag.Adm Φ F) (hf : ¬ slotCoreFail C q A n Φ)
    {s : (slotCorePT C q A n).out.circ.Loc → F2}
    (hs : (tower (slotPrep C q A) n).circ.frag.recLaw (fun l => s (Sum.inl l)) ≠ 0) :
    ∃ y ∈ cssPhase (slotChoiCode (bellXCode C) (pairLogZ C q) A),
      slotRes C q A n F s = Symp.comap Sum.inl (slotBaseRes C q A n F s + y) ∧
      (∀ i, (slotBaseRes C q A n F s + y) i ≠ 0 →
        i ∈ sympRegion ((towerGadget (slotPrep C q A) n).region
          (Φ.preimage Sum.inl Sum.inl_injective.injOn))) ∧
      A.mal.Avoiding (univ.filter fun j => (slotBaseRes C q A n F s + y) (.inl (.inr j)) ≠ 0 ∨
        (slotBaseRes C q A n F s + y) (.inr (.inr j)) ≠ 0 ∨
        (Sum.inr (Sum.inl j) : (slotCorePT C q A n).out.circ.Loc) ∈ Φ) := by
  set X' := tower (slotPrep C q A) n
  set G := towerGadget (slotPrep C q A) n
  have hsub := filter_headFaults_subset (X' := X') hF
  simp only [slotCoreFail, slotTailFail, not_or, not_not] at hf
  obtain ⟨h𝒮, hmal⟩ := hf
  have hfail : ¬ towerFail (slotPrep C q A) n
      (univ.filter fun l => headFaults X' F l ≠ 0) := fun h => by
    obtain ⟨f, hf, hfΦ⟩ :=
      (BadFamily.not_avoiding_iff _ _).1 (not_avoiding_towerBad_of_fail (cssState_wellFormed _)
        (cssState_out_mem _) (cssState_not_isMeas _) n h)
    exact h𝒮 f hf (hfΦ.trans hsub)
  have hex := tower_cssState_isUnencodingSound (slotChoiCode (bellXCode C) (pairLogZ C q) A) n
    _ _ (adm_filter_headFaults hF) hfail _ hs
  have hreg : ∀ i, i ∈ sympRegion (G.region (univ.filter fun l => headFaults X' F l ≠ 0)) →
      i ∈ sympRegion (G.region (Φ.preimage Sum.inl Sum.inl_injective.injOn)) := fun i hi =>
    mem_sympRegion_iff.2 (UnencodeGadget.region_mono G hsub (mem_sympRegion_iff.1 hi))
  obtain ⟨hy, hP⟩ := hex.choose_spec
  refine ⟨hex.choose, hy, dite_eq_left hex, fun i hi => hreg i (hP i hi), hmal.mono fun j hj => ?_⟩
  rcases (mem_filter.1 hj).2 with h | h | h
  · exact mem_slotGadget_region_of_mem_region G (mem_sympRegion_iff.1 (hreg _ (hP _ h)))
  · exact mem_slotGadget_region_of_mem_region G (mem_sympRegion_iff.1 (hreg _ (hP _ h)))
  · exact mem_slotGadget_region_of_mem G h

/-- **The bad family of an output qubit of the core** has enumerator at most `steaneBadConst x`
at rate `0 ≤ x ≤ steaneThreshold`: it is that of the Steane tower. -/
theorem enumerator_slotCorePT_bad_le (o : Q ⊕ Q) {x : ℝ} (hx : 0 ≤ x)
    (hθ : x ≤ steaneThreshold) :
    ((slotCorePT C q A n).gadget.bad o).enumerator (fun _ => x) ≤ steaneBadConst * x :=
  le_of_eq_of_le (UnencodeGadget.enumerator_bad_restrict _ Function.Embedding.inl
    Function.Embedding.inl o _) (enumerator_towerGadget_bad_le (cssState_wellFormed _)
      (cssState_out_mem _) (cssState_not_isMeas _) n (Sum.inl o)
      hx hθ)

/-- **The quality of the core of the slot tower** (this library's construction;
Gottesman `arXiv:1310.2984v3`, Section 6, l.441–449, and Section 7, l.573: "a small probability
of complete failure of the ancilla, plus local stochastic noise"). Let `b` bound the enumerator of
the bad sets of the slot code at every rate `x ≥ 0`. The core has quality modulo
`magicSp C q` for the failure event `slotCoreFail C q A n`, with the threshold `steaneThreshold`
and constant `steaneBadConst` of the Steane towers, and failure probability
`|X| p r(p) ^ (2 ^ n - 1) + b ((steaneBadConst + 1) p)`, with `|X|` the number of locations of
the wait completion of `slotPrep C q A` (`towerBase`) and `r` the contraction ratio of the Steane
tower: the first term bounds the failure of the Steane tower, the second a bad set of the slot
code in the bad region of the slots, whose gadget has enumerator at most `(steaneBadConst + 1) p`
(`steaneBadConst p` for the unencoding of the slot and `p` for its measurement). The residual lies
in the bad region of the pair with representative `0`, whatever the faults. -/
theorem slotCorePT_quality {b : ℝ → ℝ} (hb : ∀ x, 0 ≤ x → A.mal.enumerator (fun _ => x) ≤ b x) :
    (slotCorePT C q A n).Quality (magicSp C q) (slotCoreFail C q A n) steaneThreshold steaneBadConst
      (fun p => towerBase (slotPrep C q A) * (p * towerRatio p ^ (2 ^ n - 1)) +
        b (((steaneBadConst + 1 : ℕ) : ℝ) * p)) := by
  set X' := tower (slotPrep C q A) n
  set G := towerGadget (slotPrep C q A) n
  refine ⟨fun Φ F hF _ s _ => ⟨0, zero_mem _, fun i hi => ?_⟩,
    fun o p hp hθ => enumerator_slotCorePT_bad_le C q A n o hp hθ,
    fun {Ω} _ {μ} {Φ} {p} hμ hp hθ hΦ => ?_⟩
  · rw [add_zero] at hi
    have hsub := filter_headFaults_subset (X' := X') hF
    change slotRes C q A n F s i ≠ 0 at hi
    unfold slotRes at hi
    split_ifs at hi with h
    · have hP := h.choose_spec.2
      rw [mem_sympRegion_iff]
      rcases i with o | o
      · exact (UnencodeGadget.mem_region_restrict _ _ _ _ _).2 (UnencodeGadget.region_mono G hsub
          (mem_sympRegion_iff.1 (hP (.inl (.inl o)) hi)))
      · exact (UnencodeGadget.mem_region_restrict _ _ _ _ _).2 (UnencodeGadget.region_mono G hsub
          (mem_sympRegion_iff.1 (hP (.inr (.inl o)) hi)))
    · exact absurd rfl hi
  · classical
    have hW := cssState_wellFormed (slotChoiCode (bellXCode C) (pairLogZ C q) A)
    have hO := cssState_out_mem (slotChoiCode (bellXCode C) (pairLogZ C q) A)
    have hM := cssState_not_isMeas (slotChoiCode (bellXCode C) (pairLogZ C q) A)
    have h := sum_slotTailFail_le X' G (towerBad (slotPrep C q A) n) A hμ hp hΦ
      (c := steaneBadConst) fun o => enumerator_towerGadget_bad_le hW hO hM n o hp hθ
    have hS := enumerator_towerBad_le hW hO hM n hp hθ
    have hm : A.mal.enumerator (fun _ => ((steaneBadConst : ℝ) + 1) * p) ≤
        b (((steaneBadConst + 1 : ℕ) : ℝ) * p) := by
      rw [Nat.cast_succ]
      exact hb _ (by positivity)
    convert h.trans (add_le_add hS hm) using 3
    exact Iff.rfl

end Tower

/-! ### The size of the slot tower -/

section Size

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The size of the core of the slot tower** at the level `towerLevel β N`: at most
`towerBaseSize m (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ towerGrowthLog + (2 |S| + 3)` qubits plus
locations, with `m = 2 |Q| + |S|` the number of qubits of the CSS state: the bound of a Steane
tower of a preparation on `m` qubits (`Steane.card_tower_le`), plus the `|S| + 1` qubits and
`|S| + 2` locations of the slot measurements and of the decoded class. -/
theorem card_slotCorePT_le (β N : ℕ) :
    Fintype.card (slotCorePT C q A (towerLevel β N)).out.circ.Q +
        Fintype.card (slotCorePT C q A (towerLevel β N)).out.circ.Loc ≤
      towerBaseSize (2 * Fintype.card Q + Fintype.card S) *
        (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ towerGrowthLog + (2 * Fintype.card S + 3) := by
  have h := Steane.card_tower_le (X := slotPrep C q A)
    (cssState_isTowerPrep (slotChoiCode (bellXCode C) (pairLogZ C q) A)) β N
  rw [Fintype.card_sum, Fintype.card_sum, ← two_mul] at h
  have hQ : Fintype.card (slotCorePT C q A (towerLevel β N)).out.circ.Q =
      Fintype.card (Steane.tower (slotPrep C q A) (towerLevel β N)).circ.Q +
        (Fintype.card S + 1) :=
    (Fintype.card_congr' (β := (Steane.tower (slotPrep C q A) (towerLevel β N)).circ.Q ⊕
      (S ⊕ Unit)) rfl).trans (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit])
  have hL : Fintype.card (slotCorePT C q A (towerLevel β N)).out.circ.Loc =
      Fintype.card (Steane.tower (slotPrep C q A) (towerLevel β N)).circ.Loc +
        (Fintype.card S + 2) :=
    (Fintype.card_congr' (β := (Steane.tower (slotPrep C q A) (towerLevel β N)).circ.Loc ⊕
      (S ⊕ Fin 2)) rfl).trans (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin])
  rw [hQ, hL]
  omega

end Size

/-! ### The tower padded with the waits of the pair qubits -/

section Padded

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The schedule of the core of the slot tower**: the schedule `towerSched` of the Steane tower,
then every slot measurement and the preparation of the placeholder of the decoded class at its
depth `d`, and the measurement of the placeholder at `d + 1` (`Frag.Sched.slotTail`). -/
noncomputable abbrev slotSched : (slotTail (tower (slotPrep C q A) n)).circ.frag.Sched :=
  (towerSched (slotPrep C q A) n).slotTail

/-- **The waits of the pair qubits** during the slot measurements: the idle time steps of the pair
qubits in `slotSched`, at `d` and `d + 1`. -/
abbrev slotWait : Type :=
  (slotSched C q A n).Wait (univ.map (slotTail (tower (slotPrep C q A) n)).out)

/-- **The tower of the encoded `T` pair through measured slots at level `n`** (this library's
construction; Gottesman `arXiv:1310.2984v3`, l.95, Section 6, l.441–449, and l.573): the core
`slotCorePT C q A n` padded with one wait on every pair qubit at each idle time step of
`slotSched`, inserted after its owner (`PairTower.pad`), with the schedule of the wait completion
(`Frag.Sched.wcSched`). The Steane tower inside it is wait complete by its own schedule, so every
live qubit of the tower has a location at every time step until its last one
(`isWaitComplete_slotMagicPT`). -/
noncomputable def slotMagicPT : PairTower Unit Q :=
  { (slotCorePT C q A n).pad (slotWait C q A n) (slotSched C q A n).own (slotSched C q A n).wq
      (slotSched C q A n).wt with
    sched := (slotSched C q A n).wcSched (univ.map (slotTail (tower (slotPrep C q A) n)).out) }

/-- **The failure event of the slot tower**: the failure event of the core for the image of the
fault path under the map that sends a wait to its owner. -/
def slotFail (Φ' : Finset (slotMagicPT C q A n).out.circ.Loc) : Prop :=
  slotCoreFail C q A n (Φ'.image (Sum.elim id (slotSched C q A n).own))

/-- The failure event is decidable (classically). -/
noncomputable instance instDecidablePredSlotFail : DecidablePred (slotFail C q A n) :=
  fun Φ' => instDecidablePredSlotCoreFail C q A n (Φ'.image (Sum.elim id (slotSched C q A n).own))

/-- Every location of the core owns fewer than `slotPadConst` waits (`card_own_slotTail_lt`). -/
theorem card_own_slotSched_lt (x : (slotTail (tower (slotPrep C q A) n)).circ.Loc) :
    #{w : slotWait C q A n | (slotSched C q A n).own w = x} < slotPadConst :=
  card_own_slotTail_lt (isWaitComplete_towerSched (slotPrep C q A) n) x

/-- **No owner of a wait is a measurement**: the pair qubits are never measured in the Steane
tower of a CSS state. -/
theorem not_isMeas_own_slotSched (w : slotWait C q A n) :
    ¬ ((slotTail (tower (slotPrep C q A) n)).circ.frag.op
      ((slotSched C q A n).own w)).kind.IsMeas :=
  not_isMeas_own_slotTail (isWaitComplete_towerSched (slotPrep C q A) n)
    (fun o => tower_cssState_not_isMeas _ n (Sum.inl o)) w

/-- **The schedule of the slot tower is wait complete** for its output qubits (Gottesman
`arXiv:1310.2984v3`, l.95: every idle qubit at a time step has a wait location there). -/
theorem isWaitComplete_slotMagicPT :
    (slotMagicPT C q A n).sched.IsWaitComplete (univ.map (slotMagicPT C q A n).out.out) :=
  (slotSched C q A n).isWaitComplete_wc _

/-- **The depth of the schedule of the slot tower** is that of the Steane tower plus `2`. -/
theorem depth_slotMagicPT :
    (slotMagicPT C q A n).sched.depth = (towerSched (slotPrep C q A) n).depth + 2 :=
  depth_wcSched_slotTail (towerSched (slotPrep C q A) n) _

/-- **The quality of the slot tower** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 6, l.441–449, Section 7, l.573, and l.95: a wait is a location). Let
`b` bound the enumerator of the bad sets of the slot code at every rate `x ≥ 0`. The slot tower
has the quality of its core (`slotCorePT_quality`) read at the rate `slotPadConst p`: threshold
`pairThreshold`, constant `badConst`, and failure probability
`|X| k p r(k p) ^ (2 ^ n - 1) + b ((steaneBadConst + 1) k p)` with `k = slotPadConst`, since every
location of the core owns fewer than `k` waits (`Quality.pad`). -/
theorem slotMagicPT_quality {b : ℝ → ℝ} (hb : ∀ x, 0 ≤ x → A.mal.enumerator (fun _ => x) ≤ b x) :
    (slotMagicPT C q A n).Quality (magicSp C q) (slotFail C q A n) pairThreshold badConst
      (fun p => towerBase (slotPrep C q A) *
          ((slotPadConst * p) * towerRatio (slotPadConst * p) ^ (2 ^ n - 1)) +
        b (((steaneBadConst + 1 : ℕ) : ℝ) * (slotPadConst * p))) := by
  have h := (slotCorePT_quality C q A n hb).pad (fun w => (slotSched C q A n).wq_mem_support_own w)
    (key := (slotSched C q A n).wt) slotPadConst_pos (card_own_slotSched_lt C q A n)
  have h' := h.mono le_rfl le_rfl (c' := (badConst : ℝ)) (by rw [badConst, Nat.cast_mul])
    fun _ _ _ => le_rfl
  exact ⟨h'.sound, h'.enumerator_bad_le, h'.fail_le⟩

/-- **The bad family of an output qubit of the slot tower** has enumerator at most `badConst x` at
rate `0 ≤ x ≤ pairThreshold`. -/
theorem enumerator_slotMagicPT_bad_le (o : Q ⊕ Q) {x : ℝ} (hx : 0 ≤ x)
    (hθ : x ≤ pairThreshold) :
    ((slotMagicPT C q A n).gadget.bad o).enumerator (fun _ => x) ≤ badConst * x :=
  (slotMagicPT_quality C q A n (b := fun x => A.mal.enumerator (fun _ => x))
    fun _ _ => le_rfl).enumerator_bad_le o hx hθ

/-- **The size of the slot tower** at the level `towerLevel β N`: the size of its core
(`card_slotCorePT_le`) plus at most `2 |Q ⊕ Q|` waits (`card_pad_slotTail_le`). -/
theorem card_slotMagicPT_le (β N : ℕ) :
    Fintype.card (slotMagicPT C q A (towerLevel β N)).out.circ.Q +
        Fintype.card (slotMagicPT C q A (towerLevel β N)).out.circ.Loc ≤
      towerBaseSize (2 * Fintype.card Q + Fintype.card S) *
          (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ towerGrowthLog + (2 * Fintype.card S + 3) +
        4 * Fintype.card Q := by
  have h := card_pad_slotTail_le (isWaitComplete_towerSched (slotPrep C q A) (towerLevel β N))
  have hc : Fintype.card (slotTail (tower (slotPrep C q A) (towerLevel β N))).circ.Q +
      Fintype.card (slotTail (tower (slotPrep C q A) (towerLevel β N))).circ.Loc ≤
      towerBaseSize (2 * Fintype.card Q + Fintype.card S) *
        (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ towerGrowthLog + (2 * Fintype.card S + 3) :=
    card_slotCorePT_le C q A β N
  refine (le_of_eq rfl).trans (h.trans ?_)
  rw [Fintype.card_sum]
  omega

end Padded

end FTQCLean.Tower
