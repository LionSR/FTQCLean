/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotMagicTower
import FTQCLean.FT.Tower.SlotMeasure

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
second block.

## The residual

The residual of the tower (`slotRes`) is the residual `r` of the Steane tower (`slotBaseRes`) plus
a stabilizer `y` of the CSS state such that `r + y` lies in the bad region of the faulty
locations, read on the pair; `y` is chosen from the faults alone, and the residual is `0` when no
such `y` exists. Outside the failure event `slotFail`, such a `y` exists (`slotRes_spec`), the
residual is supported in the bad region of the pair, and the part of `r + y` on the slots,
together with the faulty slot measurements, avoids the bad sets of the slot code.

## Main definitions

* `FTQCLean.Tower.slotPrep`: the preparation of the CSS state of the pair and the slots.
* `FTQCLean.Tower.slotBaseRes`, `FTQCLean.Tower.slotRes`: the residual of the Steane tower, and
  the residual of the slot tower.
* `FTQCLean.Tower.slotMagicPT`: the slot tower.
* `FTQCLean.Tower.slotFail`: its failure event.

## Main statements

* `CircuitMemory.UnencodeGadget.region_mono`: the bad region grows with the fault path.
* `FTQCLean.Tower.slotRes_spec`: outside the failure event the residual is `r + y` read on the
  pair, for a stabilizer `y` of the CSS state, with `r + y` in the bad region and its slot part
  avoiding the bad sets of the slot code.
* `FTQCLean.Tower.enumerator_slotMagicPT_bad_le`, `FTQCLean.Tower.slotMagicPT_quality`: the
  quality of the tower.
* `FTQCLean.Tower.card_slotMagicPT_le`: its size at the level `towerLevel β N`.
-/

open Finset SmallSetFlip CircuitMemory CSSTower CSSInput PhaseTeleport

/-- **The bad region of an unencoding gadget grows with the fault path.** -/
theorem CircuitMemory.UnencodeGadget.region_mono {Λ O : Type*} [DecidableEq Λ] [Fintype O]
    (U : UnencodeGadget Λ O) {Φ Ψ : Finset Λ} (h : Φ ⊆ Ψ) :
    U.region Φ ⊆ U.region Ψ :=
  fun _ ho => mem_filter.2 ⟨mem_univ _, fun hA => (mem_filter.1 ho).2 (hA.mono h)⟩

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
record `s`: the residual of `steaneUnenc.lev (slotPrep C q A) n` for the faults and the record on
its locations, on the two blocks and the slots. -/
noncomputable def slotBaseRes
    (F : (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.Loc →
      Symp (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.Q F2)
    (s : (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.Loc → F2) :
    Symp ((Q ⊕ Q) ⊕ S) F2 :=
  (steaneUnenc.lev (slotPrep C q A) n).residual
    (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n)
    (headFaults _ F) fun l => s (Sum.inl l)

open Classical in
/-- **The residual of the slot tower** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 7, l.573), with faults `F` at the ideal record `s`: the residual `r`
of the Steane tower plus a stabilizer `y` of the CSS state such that `r + y` lies in the bad
region of the unencoding gadget for the faulty locations of the Steane tower, read on the pair;
`0` if no such `y` exists. -/
noncomputable def slotRes
    (F : (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.Loc →
      Symp (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.Q F2)
    (s : (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.Loc → F2) : Symp (Q ⊕ Q) F2 :=
  if h : ∃ y ∈ cssPhase (slotChoiCode (bellXCode C) (pairLogZ C q) A),
      ∀ i, (slotBaseRes C q A n F s + y) i ≠ 0 →
        i ∈ sympRegion ((steaneUnenc.unencodeGadget 1 (slotPrep C q A) n).region
          (univ.filter fun l => headFaults _ F l ≠ 0))
  then Symp.comap Sum.inl (slotBaseRes C q A n F s + h.choose) else 0

/-- **The tower of the encoded `T` pair through measured slots at level `n`** (this library's
construction; Gottesman `arXiv:1310.2984v3`, l.95, Section 6, l.441–449, and l.573): the Steane
tower of level `n` over `slotPrep C q A`, followed by one measurement on every slot of which only
the decoded class is kept (`slotTail`). The frame is `decFr` with the logical `Z` of the second
block, the gadget of each output qubit is that of the Steane tower, and the residual is
`slotRes`. -/
noncomputable def slotMagicPT : PairTower Unit Q where
  out := slotTail (steaneUnenc.lev (slotPrep C q A) n)
  fr := decFr _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) (pairLogZ C q)
  gadget := (steaneUnenc.unencodeGadget 1 (slotPrep C q A) n).restrict Function.Embedding.inl
    Function.Embedding.inl
  res := slotRes C q A n

/-- **The failure event of the slot tower**: the part of the fault path in the Steane tower
contains a member of the bad family of some logical location of `slotPrep C q A`, or the bad
region of the slots contains a bad set of the slot code (`slotTailFail`). It is monotone in the
fault path. -/
def slotFail (Φ : Finset (slotMagicPT C q A n).out.circ.Loc) : Prop :=
  slotTailFail _ (steaneUnenc.unencodeGadget 1 (slotPrep C q A) n)
    (univ.biUnion (steaneUnenc.failFam 1 (slotPrep C q A) n)) A Φ

/-- The failure event is decidable (classically). -/
noncomputable instance instDecidablePredSlotFail : DecidablePred (slotFail C q A n) :=
  Classical.decPred _

open Classical in
/-- **The residual outside the failure event** (Gottesman `arXiv:1310.2984v3`, Section 6,
l.449, and Section 7, l.573). Let `r = slotBaseRes C q A n F s` be the residual of the Steane
tower. For faults `F` on a fault path `Φ` outside `slotFail`, and an ideal record whose part in
the Steane tower has positive probability, there is a stabilizer `y` of the CSS state such that

* the residual of the slot tower is `r + y` read on the pair;
* `r + y` lies in the bad region of the unencoding gadget for the part of `Φ` in the Steane tower;
* the slots where `r + y` is nonzero, together with the slots whose measurement is faulty, avoid
  the bad sets of the slot code. -/
theorem slotRes_spec {Φ : Finset (slotMagicPT C q A n).out.circ.Loc}
    {F : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2}
    (hF : (slotMagicPT C q A n).out.circ.frag.Adm Φ F) (hf : ¬ slotFail C q A n Φ)
    {s : (slotMagicPT C q A n).out.circ.Loc → F2}
    (hs : (steaneUnenc.lev (slotPrep C q A) n).circ.frag.recLaw (fun l => s (Sum.inl l)) ≠ 0) :
    ∃ y ∈ cssPhase (slotChoiCode (bellXCode C) (pairLogZ C q) A),
      slotRes C q A n F s = Symp.comap Sum.inl (slotBaseRes C q A n F s + y) ∧
      (∀ i, (slotBaseRes C q A n F s + y) i ≠ 0 →
        i ∈ sympRegion ((steaneUnenc.unencodeGadget 1 (slotPrep C q A) n).region
          (Φ.preimage Sum.inl Sum.inl_injective.injOn))) ∧
      A.mal.Avoiding (univ.filter fun j => (slotBaseRes C q A n F s + y) (.inl (.inr j)) ≠ 0 ∨
        (slotBaseRes C q A n F s + y) (.inr (.inr j)) ≠ 0 ∨
        (Sum.inr (Sum.inl j) : (slotMagicPT C q A n).out.circ.Loc) ∈ Φ) := by
  set X' := steaneUnenc.lev (slotPrep C q A) n
  set G := steaneUnenc.unencodeGadget 1 (slotPrep C q A) n
  have hsub := filter_headFaults_subset (X' := X') hF
  simp only [slotFail, slotTailFail, not_or, not_not] at hf
  obtain ⟨h𝒮, hmal⟩ := hf
  have hfail : ¬ steaneUnenc.fail 1 (slotPrep C q A) n
      (univ.filter fun l => headFaults X' F l ≠ 0) := fun h => by
    obtain ⟨L, hL⟩ := steaneUnenc.exists_not_avoiding_failFam 1 n _ h
    obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1 hL
    exact h𝒮 f (mem_biUnion.2 ⟨L, mem_univ _, hf⟩) (hfΦ.trans hsub)
  have hex := steane_cssState_isUnencodingSound (slotChoiCode (bellXCode C) (pairLogZ C q) A) n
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

/-- **The bad family of an output qubit of the slot tower** has enumerator at most `40 x` at rate
`0 ≤ x ≤ pairThreshold`: it is that of the Steane tower. -/
theorem enumerator_slotMagicPT_bad_le (o : Q ⊕ Q) {x : ℝ} (hx : 0 ≤ x)
    (hθ : x ≤ pairThreshold) :
    ((slotMagicPT C q A n).gadget.bad o).enumerator (fun _ => x) ≤ 40 * x :=
  le_of_eq_of_le (UnencodeGadget.enumerator_bad_restrict _ Function.Embedding.inl
    Function.Embedding.inl o _) (enumerator_unencodeGadget_bad_le (slotPrep C q A) n (Sum.inl o)
      hx (levelRatio_le_of_le_pairThreshold hθ))

/-- **The tower of the encoded `T` pair through measured slots** (this library's construction;
Gottesman `arXiv:1310.2984v3`, Section 6, l.441–449, and Section 7, l.573: "a small probability
of complete failure of the ancilla, plus local stochastic noise"). Let `b` bound the enumerator of
the bad sets of the slot code at every rate `x ≥ 0`. The slot tower has quality modulo
`magicSp C q` for the failure event `slotFail C q A n`, with the threshold `pairThreshold` and
constant `40` of the Steane towers, and failure probability
`|X| p (C(A, 2) p) ^ (2 ^ n - 1) + b (41 p)`, with `|X|` the number of locations of
`slotPrep C q A`: the first term bounds the failure of the Steane tower, the second a bad set of
the slot code in the bad region of the slots, whose gadget has enumerator at most `41 p` (`40 p`
for the unencoding of the slot and `p` for its measurement). The residual lies in the bad region
of the pair with representative `0`, whatever the faults. -/
theorem slotMagicPT_quality {b : ℝ → ℝ} (hb : ∀ x, 0 ≤ x → A.mal.enumerator (fun _ => x) ≤ b x) :
    (slotMagicPT C q A n).Quality (magicSp C q) (slotFail C q A n) pairThreshold 40
      (fun p => Fintype.card (slotPrep C q A).circ.Loc *
        (p * steane.levelRatio 1 p ^ (2 ^ n - 1)) + b (41 * p)) := by
  set X' := steaneUnenc.lev (slotPrep C q A) n
  set G := steaneUnenc.unencodeGadget 1 (slotPrep C q A) n
  refine ⟨fun Φ F hF _ s _ => ⟨0, zero_mem _, fun i hi => ?_⟩,
    fun o p hp hθ => enumerator_slotMagicPT_bad_le C q A n o hp hθ,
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
  · have hc := levelRatio_le_of_le_pairThreshold hθ
    classical
    have h := sum_slotTailFail_le X' G (univ.biUnion (steaneUnenc.failFam 1 (slotPrep C q A) n))
      A hμ hp hΦ (c := 40) fun o => enumerator_unencodeGadget_bad_le (slotPrep C q A) n o hp hc
    have h𝒮 : BadFamily.enumerator (univ.biUnion (steaneUnenc.failFam 1 (slotPrep C q A) n))
        (fun _ => p) ≤
        Fintype.card (slotPrep C q A).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n - 1)) := by
      refine (BadFamily.enumerator_biUnion_le _ _ fun _ => hp).trans ?_
      refine (sum_le_sum fun L _ => steaneUnenc.enumerator_failFam_le 1 (slotPrep C q A) le_rfl
        n L hp (hc.trans (by norm_num))).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
    have h41 : A.mal.enumerator (fun _ => (40 + 1) * p) ≤ b (41 * p) := by
      rw [show (40 + 1 : ℝ) = 41 by norm_num]
      exact hb _ (by positivity)
    convert h.trans (add_le_add h𝒮 h41) using 3
    exact Iff.rfl

end Tower

/-! ### The size of the slot tower -/

section Size

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The size of the slot tower** at the level `towerLevel β N`: at most
`(2 m + m²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9 + (2 |S| + 3)` qubits plus locations, with
`m = 2 |Q| + |S|` the number of qubits of the CSS state: the bound of a Steane tower of a
preparation on `m` qubits (`Steane.card_lev_le_of_isTowerPrep`), plus the `|S| + 1` qubits and
`|S| + 2` locations of the slot measurements and of the decoded class. -/
theorem card_slotMagicPT_le (β N : ℕ) :
    Fintype.card (slotMagicPT C q A (towerLevel β N)).out.circ.Q +
        Fintype.card (slotMagicPT C q A (towerLevel β N)).out.circ.Loc ≤
      (2 * (2 * Fintype.card Q + Fintype.card S) + (2 * Fintype.card Q + Fintype.card S) ^ 2) *
        (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ 9 + (2 * Fintype.card S + 3) := by
  have h := Steane.card_lev_le_of_isTowerPrep (X := slotPrep C q A)
    (cssState_isTowerPrep (slotChoiCode (bellXCode C) (pairLogZ C q) A)) β N
  rw [Fintype.card_sum, Fintype.card_sum, ← two_mul] at h
  have hQ : Fintype.card (slotMagicPT C q A (towerLevel β N)).out.circ.Q =
      Fintype.card (steaneUnenc.lev (slotPrep C q A) (towerLevel β N)).circ.Q +
        (Fintype.card S + 1) :=
    (Fintype.card_congr' (β := (steaneUnenc.lev (slotPrep C q A) (towerLevel β N)).circ.Q ⊕
      (S ⊕ Unit)) rfl).trans (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit])
  have hL : Fintype.card (slotMagicPT C q A (towerLevel β N)).out.circ.Loc =
      Fintype.card (steaneUnenc.lev (slotPrep C q A) (towerLevel β N)).circ.Loc +
        (Fintype.card S + 2) :=
    (Fintype.card_congr' (β := (steaneUnenc.lev (slotPrep C q A) (towerLevel β N)).circ.Loc ⊕
      (S ⊕ Fin 2)) rfl).trans (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin])
  rw [hQ, hL]
  omega

end Size

end FTQCLean.Tower
