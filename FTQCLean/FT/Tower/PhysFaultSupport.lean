/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysFault

/-!
# The support of the error vectors of a fault pattern

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`),
the error vectors `Spec.errX F`, `Spec.errZ F` of a fault pattern `F` are supported in the effects
(`PhysEff.effX`, `PhysEff.effZ`) of the faulty engine cells (Gottesman `arXiv:1310.2984v3`, §5 for
the extraction, §6 for the transversal `CNOT`s), their read-out parts in the faulty read-outs.
This is the shape of the event of `TeleTowerBound`.

## Main statements

* `SingleShotBlocks.Phys.Spec.partner`, `Spec.isTgt`: the transversal `CNOT`s of the run, as
  used by the effects.
* `SingleShotBlocks.Phys.Spec.cellE_X_eq_restrictTo`, `cellE_Z_eq_restrictTo`: the flips of the
  counted locations are their restriction to the effects of the faulty cells.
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

/-! ### The read-out flips -/

omit [Fintype CX] [Fintype CZ] in
/-- **The read-out flips are those of the faulty read-outs.** -/
theorem readE_eq_readFlip (sec : Bool)
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ r : RLoc (Fin B) Q T, F (.inl (.inr r)) ≠ 0 → Sum.inr r ∈ A) :
    E.readE sec F = readFlip A (E.readE sec F) := by
  funext r
  unfold readFlip
  split_ifs with h
  · rfl
  · have h0 : F (.inl (.inr r)) = 0 := by_contra fun h' => h (hA r h')
    simp only [readE, lR, pfl]
    rw [show (Sum.inl (Sum.inr (r.1, r.2.1, r.2.2)) : E.Lab) = .inl (.inr r) from rfl, h0]
    cases sec <;> rfl

/-! ### The `X` flips of the counted locations -/

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem pfl_eq_zero_of {sec : Bool} {l : EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s}
    (h : F (.inl (.inl l)) = 0) : E.pfl sec F (.inl (.inl l)) = 0 := by
  cases sec <;> simp [pfl, h]

omit [DecidableEq CZ] in
/-- **The `X` flips of the counted locations vanish outside the effects of the faulty cells**
(Gottesman `arXiv:1310.2984v3`, §5 and §6). -/
theorem cellE_X_eq_zero (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl (.inl l)) ≠ 0 → Sum.inl l ∈ A)
    {e : ExtLoc (Fin B × Q) (Fin B × CX) (E.s * E.S₀) T}
    (he : e ∉ A.toLeft.biUnion E.effXE) :
    E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2)) e = 0 := by
  have hz : ∀ l, e ∈ E.effXE l → E.pfl false F (.inl (.inl l)) = 0 := fun l hl =>
    E.pfl_eq_zero_of F (by_contra fun h => he (mem_biUnion.2 ⟨l, mem_toLeft.2 (hA l h), hl⟩))
  have hzD : ∀ t' i' q' J, e ∈ E.effXE (t', i', .inl (q', J)) →
      E.pfl false F (E.cellD t' i' q' J) = 0 := fun _ _ _ _ h => hz _ h
  have hzA : ∀ t' i' a j, e ∈ E.effXE (t', i', .inr (a, j)) →
      E.pfl false F (E.cellA t' i' a j) = 0 := fun _ _ _ _ h => hz _ h
  rcases e with ⟨⟨i, q⟩, k, t⟩ | ⟨⟨i, c⟩, t⟩ | r
  · simp only [cellE, flipS]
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
cells** (the shape of the event of `TeleTowerBound`). -/
theorem cellE_X_eq_restrictTo
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl (.inl l)) ≠ 0 → Sum.inl l ∈ A) :
    E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2)) =
      restrictTo (A.toLeft.biUnion E.effXE)
        (E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2))) := by
  funext e
  unfold restrictTo
  split_ifs with h
  · rfl
  · exact E.cellE_X_eq_zero F A hA h

omit [DecidableEq CX] in
/-- **The `Z` flips of the counted locations vanish outside the effects of the faulty cells**
(Gottesman `arXiv:1310.2984v3`, §5 and §6). -/
theorem cellE_Z_eq_zero (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl (.inl l)) ≠ 0 → Sum.inl l ∈ A)
    {e : ExtLoc (Fin B × Q) (Fin B × CZ) (E.s * E.S₀) T}
    (he : e ∉ A.toLeft.biUnion E.effZE) :
    E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2)) e = 0 := by
  have hz : ∀ l, e ∈ E.effZE l → E.pfl true F (.inl (.inl l)) = 0 := fun l hl =>
    E.pfl_eq_zero_of F (by_contra fun h => he (mem_biUnion.2 ⟨l, mem_toLeft.2 (hA l h), hl⟩))
  have hzD : ∀ t' i' q' J, e ∈ E.effZE (t', i', .inl (q', J)) →
      E.pfl true F (E.cellD t' i' q' J) = 0 := fun _ _ _ _ h => hz _ h
  have hzA : ∀ t' i' a j, e ∈ E.effZE (t', i', .inr (a, j)) →
      E.pfl true F (E.cellA t' i' a j) = 0 := fun _ _ _ _ h => hz _ h
  rcases e with ⟨⟨i, q⟩, k, t⟩ | ⟨⟨i, c⟩, t⟩ | r
  · simp only [cellE, flipS]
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
cells** (the shape of the event of `TeleTowerBound`). -/
theorem cellE_Z_eq_restrictTo
    (A : Finset (EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T))
    (hA : ∀ l, F (.inl (.inl l)) ≠ 0 → Sum.inl l ∈ A) :
    E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2)) =
      restrictTo (A.toLeft.biUnion E.effZE)
        (E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2))) := by
  funext e
  unfold restrictTo
  split_ifs with h
  · rfl
  · exact E.cellE_Z_eq_zero F A hA h

end SingleShotBlocks.Phys.Spec
