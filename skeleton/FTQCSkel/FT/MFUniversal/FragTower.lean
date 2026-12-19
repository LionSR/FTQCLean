/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.FragGad

/-!
# Noisy encoded magic states in the measurement-free tower (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 290–291) with Section 13.5: a magic state encoded at the level
`l` of a concatenated code is made from an unencoded magic state, encoded level by level with
circuits that are not fault tolerant; its logical error rate is higher than that of a
level-`l` Clifford gate, but it is a constant multiple of the physical rate.

Here this is proved for the measurement-free tower of `FTQCSkel.FT.MFUniversal.PhaseTower`:
circuits with classical wires whose locations are `CNOT`, `H`, powers of the phase gate `S`,
reversible gates on bits, copies of qubits onto fresh bits, Pauli gates and powers of `S`
controlled by bits, preparations of `|0⟩`, and preparations of the magic state `T|+⟩`
(`MFGad.prepT`). The locations of a magic state injection (`MFGad.injL`) are among them. Noise
of rate `p` on the level `l` of the tower, with block-local CP faults on every location and
the other locations ideal up to operators diagonal in the data they read, is noise on the
circuit itself in which the preparations of magic states have the rate `(2 M + 3) p` and every
other location the rate `(C p) ^ (2 ^ l) / C`, `C = C(A, 2)`.

**Restrictions.** Distance 3; a phase gate is controlled by at most one bit; the final
readout of all wires is ideal; the magic states are not distilled: the bound on the accuracy
is linear in the number of magic states (`MFGad.statDist_towerT_le`).

## Main definitions

* `MFGad.LvlT`, `MFGad.LvlT.next`, `MFGad.towerT`: circuits with magic states and their tower.
* `MFGad.LvlT.isT`: the preparations of magic states among the locations.
* `MFGad.LvlT.level`: one level of the tower, with fragile gadget locations.

## Main statements

* `MFGad.exists_advNoise_zero_towerT`: `l` levels of the tower.
* `MFGad.statDist_towerT_le`: the accuracy of the level `l`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5, Theorems 10.4, 14.6, 14.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **A circuit with classical wires and preparations of magic states** whose locations have
gadgets in the table `MFGad.mfGadT`. -/
structure LvlT (Out : Type) [Fintype Out] [DecidableEq Out] where
  /-- The wires. -/
  W : Type
  /-- The wires are finitely many. -/
  [instF : Fintype W]
  /-- Equality of wires is decidable. -/
  [instD : DecidableEq W]
  /-- The number of locations, minus two. -/
  n : ℕ
  /-- The circuit. -/
  Ws : WSpec W n Out
  /-- Every location has a gadget. -/
  hdom : ∀ j, Ws.kind j ∈ mfDomT Ws.bit

attribute [instance] LvlT.instF LvlT.instD

omit [Fintype Out] [DecidableEq Out] in
/-- The locations of the compiled circuit have gadgets. -/
theorem ftT_mem_dom {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} (Ws : WSpec W n Out)
    (hdom : ∀ j, Ws.kind j ∈ mfDomT Ws.bit) (p : Fin (Ws.ftN (mfGadT W) + 2)) :
    (Ws.ft (mfGadT W) mfCode (mfGadT_wf Ws.bit) hdom).kind p ∈
      mfDomT (Ws.ft (mfGadT W) mfCode (mfGadT_wf Ws.bit) hdom).bit := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos Ws.supp (mfGadT W).N (mfGadT W).M p
  change Ws.ftKind (mfGadT W) _ ∈ mfDomT ((mfGadT W).bit1 Ws.bit)
  rw [WSpec.ftKind_pos]
  cases s with
  | inl i => exact mfGadT_gad_mem_dom (hdom v) _
  | inr ml => exact mfGadT_ec_mem_dom Ws.bit _ _

/-- **The compilation of a circuit with the measurement-free gadgets and the encoders of
magic states** (Gottesman, Section 15.3.1): a circuit of the same kind on the blocks. -/
noncomputable def LvlT.next (L : LvlT Out) : LvlT Out where
  W := L.W × ECQ2
  n := L.Ws.ftN (mfGadT L.W)
  Ws := L.Ws.ft (mfGadT L.W) mfCode (mfGadT_wf L.Ws.bit) L.hdom
  hdom := ftT_mem_dom L.Ws L.hdom

/-- **The tower of compilations of a circuit with magic states.** -/
noncomputable def towerT (L : LvlT Out) : ℕ → LvlT Out
  | 0 => L
  | k + 1 => (towerT L k).next

open Classical in
/-- **The preparations of magic states** among the locations of a circuit. -/
noncomputable def LvlT.isT (L : LvlT Out) (j : Fin (L.n + 2)) : Bool :=
  decide (L.Ws.kind j ∈ (tFr : Set (WLoc L.W)))

/-- **One level of the tower with magic states** (Gottesman, Sections 13.5, 15.3.1,
Lemma 14.5): the compiled circuit simulates the circuit, a preparation of a magic state being
bad as soon as one location of its gadget is faulty, every other location when its extended
rectangle has two faults. -/
noncomputable def LvlT.level (L : LvlT Out) :
    CohLevelF L.next.Ws.circuit L.next.Ws.supp L.Ws.circuit L.Ws.lay 1
      (Fin (mfGadT L.W).N) (Fin ((mfGadT L.W).M + 1)) :=
  L.Ws.cohLevelDF (mfGadT L.W) mfCode (mfGadT_wf L.Ws.bit) L.hdom (mfGadT_correctDF L.Ws.bit)

/-- A location that is not the preparation of a magic state has no fragile gadget location. -/
theorem LvlT.level_frag_of_isT_eq_false (L : LvlT Out) {j : Fin (L.n + 2)}
    (h : L.isT j = false) : L.level.frag j = ∅ :=
  WSpec.fragOf_of_notMem (by simpa [LvlT.isT] using h)

/-- The location of the compiled circuit at a location of the gadget of `v` is a preparation
of a magic state exactly when `v` is one and the location is the first of its gadget. -/
theorem LvlT.next_isT_inl (L : LvlT Out) (v : Fin (L.n + 2)) (i : Fin ((mfGadT L.W).M + 1)) :
    L.next.isT (FTIx.pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M v (Sum.inl i)) = true ↔
      L.isT v = true ∧ (i : ℕ) = 0 := by
  have h := mfGadT_gad_mem_tFr_iff (L.hdom v) i
  rw [← WSpec.slotKind, ← WSpec.ftKind_pos] at h
  simp only [LvlT.isT, decide_eq_true_eq]
  exact h

/-- No location of the compiled circuit in an EC gadget is a preparation of a magic state. -/
theorem LvlT.next_isT_inr (L : LvlT Out) (v : Fin (L.n + 2))
    (s : Fin (FTIx.cnt L.Ws.supp v) × Fin (mfGadT L.W).N) :
    L.next.isT (FTIx.pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M v (Sum.inr s)) = false := by
  have h := mfGadT_ec_notMem_tFr (L.Ws.bit (L.Ws.lay.lblk (FTIx.seg L.Ws.supp v s.1)))
    (L.Ws.lay.lblk (FTIx.seg L.Ws.supp v s.1)) s.2
  rw [← WSpec.slotKind, ← WSpec.ftKind_pos] at h
  simp only [LvlT.isT, decide_eq_false_iff_not]
  exact h

/-- The fragile locations of `j` are the locations of its gadget, when `j` is the preparation
of a magic state. -/
theorem LvlT.mem_fragPre_iff (L : LvlT Out) (j : Fin (L.n + 2)) (x : Fin (L.next.n + 2)) :
    x ∈ L.level.fragPre j ↔ L.isT j = true ∧
      ∃ i, x = FTIx.pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M j (Sum.inl i) := by
  have he := FTIx.emb_pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M
  simp only [CohLevelF.fragPre, mem_filter, mem_univ, true_and]
  by_cases hT : L.isT j = true
  · have hf : L.level.frag j = univ :=
      WSpec.fragOf_of_mem (by simpa [LvlT.isT] using hT)
    simp only [hf, mem_univ, true_and, hT]
    constructor
    · rintro ⟨a, hxa⟩
      obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M x
      change FTIx.emb _ _ _ _ = _ at hxa
      rw [he] at hxa
      rcases s with i | ⟨m, l⟩
      · simp only [FTIx.slotSite, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff,
          heq_eq_eq] at hxa
        obtain ⟨rfl, rfl⟩ := hxa
        exact ⟨_, rfl⟩
      · exact absurd hxa (DagExRec.Site.ec_ne_gad _ _ _ _)
    · rintro ⟨i, rfl⟩
      exact ⟨i, he _ _⟩
  · rw [Bool.not_eq_true] at hT
    simp only [L.level_frag_of_isT_eq_false hT, notMem_empty, false_and, exists_false, hT,
      Bool.false_eq_true]

/-- The locations of an extended rectangle outside the gadget of a preparation of a magic
state are not preparations of magic states. -/
theorem LvlT.level_isT_eq_false (L : LvlT Out) (j : Fin (L.n + 2))
    (x : Fin (L.next.n + 2)) (hx : x ∈ L.level.exRecPre j) (hf : x ∉ L.level.fragPre j) :
    L.next.isT x = false := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M x
  rcases s with i | s
  · rw [Bool.eq_false_iff]
    intro hT
    have hx' := (mem_filter.1 hx).2
    change FTIx.emb _ _ _ _ ∈ _ at hx'
    rw [FTIx.emb_pos] at hx'
    have hvj : v = j := by simpa [FTIx.slotSite] using hx'
    subst hvj
    exact hf ((L.mem_fragPre_iff v _).2 ⟨((L.next_isT_inl v i).1 hT).1, i, rfl⟩)
  · exact L.next_isT_inr v s

/-- The gadget of a preparation of a magic state has at most one preparation of a magic
state. -/
theorem LvlT.card_fragPre_isT_le (L : LvlT Out) (j : Fin (L.n + 2)) :
    #((L.level.fragPre j).filter fun x => L.next.isT x = true) ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  obtain ⟨hx, hxT⟩ := mem_filter.1 hx
  obtain ⟨hy, hyT⟩ := mem_filter.1 hy
  obtain ⟨-, i, rfl⟩ := (L.mem_fragPre_iff j x).1 hx
  obtain ⟨-, i', rfl⟩ := (L.mem_fragPre_iff j y).1 hy
  rw [Fin.ext (((L.next_isT_inl j i).1 hxT).2.trans ((L.next_isT_inl j i').1 hyT).2.symm)]

/-- The gadget of a preparation of a magic state has at most `M` other locations. -/
theorem LvlT.card_fragPre_not_isT_le (L : LvlT Out) (j : Fin (L.n + 2)) :
    #((L.level.fragPre j).filter fun x => L.next.isT x = false) ≤ (mfGadT L.W).M := by
  calc #((L.level.fragPre j).filter fun x => L.next.isT x = false)
      ≤ #((univ.erase (0 : Fin ((mfGadT L.W).M + 1))).image fun i =>
          FTIx.pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M j (Sum.inl i)) := by
        refine card_le_card fun x hx => ?_
        obtain ⟨hx, hxT⟩ := mem_filter.1 hx
        obtain ⟨hj, i, rfl⟩ := (L.mem_fragPre_iff j x).1 hx
        refine mem_image.2 ⟨i, mem_erase.2 ⟨fun h0 => ?_, mem_univ _⟩, rfl⟩
        have h := (L.next_isT_inl j i).2 ⟨hj, by simp [h0]⟩
        rw [hxT] at h
        exact Bool.false_ne_true h
    _ ≤ #(univ.erase (0 : Fin ((mfGadT L.W).M + 1))) := card_image_le
    _ = (mfGadT L.W).M := by simp

/-- If every location of a circuit acts on at most `max m 15` wires, so does every location of
its compilation. -/
theorem card_supp_nextT_le (L : LvlT Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ max m 15)
    (j : Fin (L.next.n + 2)) : (L.next.Ws.supp j).card ≤ max m 15 := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos L.Ws.supp (mfGadT L.W).N (mfGadT L.W).M j
  change (L.Ws.ftKind (mfGadT L.W) _).supp.card ≤ _
  rw [WSpec.ftKind_pos]
  rcases s with i | ⟨k, l⟩
  · exact (card_supp_gadT_le (L.hdom v) i).trans (max_le (hm v) (le_max_right _ _))
  · rw [WSpec.slotKind, WLoc.supp_map, Finset.card_map]
    exact (card_supp_ec_le (W := L.W) _ l).trans (le_max_right _ _)

/-- Every location of the tower acts on at most `max m 15` wires. -/
theorem card_supp_towerT_le (L : LvlT Out) {m : ℕ}
    (hm : ∀ j, (L.Ws.supp j).card ≤ m) (k : ℕ)
    (j : Fin ((towerT L k).n + 2)) : ((towerT L k).Ws.supp j).card ≤ max m 15 := by
  induction k with
  | zero => exact (hm j).trans (le_max_left _ _)
  | succ k ih => exact card_supp_nextT_le (towerT L k) ih j

/-- **`l` levels of the measurement-free tower with noisy encoded magic states** (Gottesman,
Section 15.3.1, pp. 290–291, with Section 13.5 and Theorems 10.4, 14.6, 14.7; restricted to
distance 3, phase gates controlled by at most one bit, and an ideal final readout): for a
circuit of `CNOT`, `H`, powers of the phase gate, gates on bits, copies, Pauli and phase gates
controlled by bits, preparations of `|0⟩` and of the magic state `T|+⟩`, acting on at most `m`
wires at a time, adversarial noise of rate `p` with `C p ≤ 1 / 2` on the level `l` of its
tower (block-local CP faults on every location, the other locations ideal up to operators
diagonal in the data they read) is such noise on the circuit, with the rate `(2 M + 3) p` at
the preparations of magic states and `(C p) ^ (2 ^ l) / C` at every other location, where
`C = C(A, 2)`, `A = 2 max(m, 15) N + M + 1`: an encoded magic state is made by encoders that
are not fault tolerant, level by level, with an error rate linear in `p` at every level. -/
theorem exists_advNoise_zero_towerT (L : LvlT Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ m)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p ≤
      1 / 2) (l : ℕ)
    (ν : AdvNoise (towerT L l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    ∃ ν₀ : AdvNoise L.Ws.noisy I, ν₀.out = ν.out ∧
      ∀ j, ν₀.rate j ≤ if L.isT j = true then (2 * ((mfGadT L.W).M : ℝ) + 3) * p
        else 1 / (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) *
          ((((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p) ^
            2 ^ l :=
  exists_advNoise_zero_cohTowerF (n := fun k => (towerT L k).n) (B := fun k => (towerT L k).W)
    (Lb := fun _ => F2) (Lk := fun k => (towerT L k).Ws.Lk)
    (Le := fun k => Fin (mfGadT (towerT L k).W).N)
    (Lg := fun k => Fin ((mfGadT (towerT L k).W).M + 1))
    (fun k => (towerT L k).Ws.circuit) (fun k => (towerT L k).Ws.lay)
    (fun k => (towerT L k).Ws.isClassical) (fun k => (towerT L k).level)
    (fun k => (towerT L k).isT)
    (fun k _ h => (towerT L k).level_frag_of_isT_eq_false h)
    (fun k => (towerT L k).level_isT_eq_false)
    (N := (mfGadT L.W).M)
    (fun k => (towerT L k).card_fragPre_isT_le)
    (fun k => (towerT L k).card_fragPre_not_isT_le)
    (by
      have : 112 ≤ (mfGadT L.W).M := Nat.le_add_left _ _
      omega)
    (fun k => (towerT L k).Ws.card_exRec_ft_le (mfGadT (towerT L k).W)
      (card_supp_towerT_le L hm k))
    hp0 hp l ν hν

/-- **The accuracy of the level `l` of the measurement-free tower with noisy encoded magic
states** (Gottesman, Section 15.3.1, pp. 290–291; magic states not distilled): under noise of
rate `p` with `C p ≤ 1 / 2`, the outcome distribution is within
`T (2 M + 3) p + (n + 2) (C p) ^ (2 ^ l) / C` of the ideal one, `T` the number of preparations
of magic states of the circuit. -/
theorem statDist_towerT_le (L : LvlT Out) {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ m)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p ≤
      1 / 2) (l : ℕ)
    (ν : AdvNoise (towerT L l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    statDist ν.out L.Ws.circuit.ideal ≤
      (#(univ.filter fun j => L.isT j = true) : ℝ) * ((2 * ((mfGadT L.W).M : ℝ) + 3) * p) +
        (L.n + 2 : ℝ) *
          (1 / (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) *
            ((((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ) * p) ^
              2 ^ l) := by
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_towerT L hm hp0 hp l ν hν
  rw [← hout]
  set C := (((2 * max m 15 * (mfGadT L.W).N + ((mfGadT L.W).M + 1)).choose 2 : ℕ) : ℝ)
  set a := (2 * ((mfGadT L.W).M : ℝ) + 3) * p
  set b := 1 / C * (C * p) ^ 2 ^ l
  have hb : 0 ≤ b := by positivity
  have hcard : (#(univ.filter fun j => ¬ L.isT j = true) : ℝ) ≤ L.n + 2 := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  calc statDist ν₀.out L.Ws.circuit.ideal ≤ ∑ j, ν₀.rate j := ν₀.statDist_out_ideal_le_sum_rate
    _ ≤ ∑ j, if L.isT j = true then a else b := sum_le_sum fun j _ => hrate j
    _ = #(univ.filter fun j => L.isT j = true) * a +
          #(univ.filter fun j => ¬ L.isT j = true) * b := by
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ #(univ.filter fun j => L.isT j = true) * a + (L.n + 2) * b := by gcongr

end MFGad

end HilbertMB
