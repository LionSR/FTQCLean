/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.BitProgram
import FTQCLean.FT.MeasurementFree.General.MeasuredWord
/-!
# Adaptive words as circuits of locations on at most three wires (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): the classical processing of a computation with
measurements becomes a circuit of gates on bits. `HilbertMB.MFGad.awCT` uses one reversible gate
on all the bits read by a choice, so the size of its locations grows with the number of outcomes
the choice depends on. Here every choice is computed by gates on at most three bits
(`HilbertMB.MFGen.selOps`), so every location of the circuit acts on at most three wires,
whatever the choices depend on.

## Main definitions

* `alLocsF`, `awLocsF`, `awCTF`: the circuit of an adaptive word with gates on at most three
  wires.
* `awMFF`: the same, ending with the measurement of every qubit onto a bit.

## Main statements

* `card_supp_awCTF_le`: every location acts on at most three wires.
* `ideal_awCTF`, `ideal_awMFF`: the circuits have the outcome law of the word.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize CRec MemTower.FProg CSSTower MFGad

namespace MFGen

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

/-! ### The locations -/

/-- **The locations of a letter of an adaptive word, each on at most three wires**: those of a
gate; the reset of the bit of the slot and the copy of the qubit onto it for a measurement; for
a phase gate controlled by the function `f` of the records, the program adding `f` to the scratch
bit, the phase gate controlled by the scratch bit, and the program again. -/
noncomputable def alLocsF : ALetter Q R → List (CTLoc (AW Q (R ⊕ Option R)))
  | .gate a => alLocs (.gate a)
  | .meas q s => alLocs (.meas q (Sum.inl s))
  | .sc q f => (selOps f).map AddOp.loc ++
      CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1) :: (selOps f).map AddOp.loc

/-- The locations of an adaptive word, each on at most three wires. -/
noncomputable def awLocsF (l : List (ALetter Q R)) : List (CTLoc (AW Q (R ⊕ Option R))) :=
  l.flatMap alLocsF

/-- The locations of a letter are well typed. -/
theorem alLocsF_ok (a : ALetter Q R) {l : CTLoc (AW Q (R ⊕ Option R))} (hl : l ∈ alLocsF a) :
    l.Ok awBit := by
  cases a with
  | gate a => exact alLocs_ok (.gate a) hl
  | meas q s => exact alLocs_ok (.meas q (Sum.inl s)) hl
  | sc q f =>
    have key : ∀ l ∈ (selOps (Q := Q) f).map AddOp.loc, CTLoc.Ok awBit l := by
      intro l hl
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hl
      exact ⟨(selOps_prop f ho).1, fun _ _ h => nomatch h⟩
    rcases List.mem_append.1 hl with h | h
    · exact key l h
    · rcases List.mem_cons.1 h with rfl | h
      · refine ⟨⟨fun w hw => ?_, rfl⟩, fun _ _ h => nomatch h⟩
        rw [Option.mem_toFinset, Option.mem_some_iff] at hw
        subst hw
        rfl
      · exact key l h

omit [Fintype Q] in
/-- **The locations of a letter act on at most three wires.** -/
theorem card_supp_alLocsF_le (a : ALetter Q R) {l : CTLoc (AW Q (R ⊕ Option R))}
    (hl : l ∈ alLocsF a) : l.supp.card ≤ 3 := by
  cases a with
  | gate a => exact (card_supp_rgLocs_le hl).trans (by norm_num)
  | meas q s =>
    simp only [alLocsF, alLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
    refine le_trans ?_ (show 2 ≤ 3 by norm_num)
    rcases hl with rfl | rfl <;> simp [CTLoc.supp, WLoc.supp, Finset.card_le_two]
  | sc q f =>
    have key : ∀ l ∈ (selOps (Q := Q) f).map AddOp.loc, l.supp.card ≤ 3 := by
      intro l hl
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hl
      exact (selOps_prop f ho).2
    rcases List.mem_append.1 hl with h | h
    · exact key l h
    · rcases List.mem_cons.1 h with rfl | h
      · refine le_trans ?_ (show 2 ≤ 3 by norm_num)
        simp [CTLoc.supp, WLoc.supp, Finset.card_le_two]
      · exact key l h

omit [Fintype Q] in
/-- Every copy among the locations of a letter is preceded by the reset of its bit. -/
theorem alLocsF_copy_prev (a : ALetter Q R) (j : ℕ) (q c : AW Q (R ⊕ Option R))
    (h : (alLocsF a)[j]? = some (CTLoc.cl (WLoc.copy q c))) :
    0 < j ∧ (alLocsF a)[j - 1]? = some (CTLoc.cl (WLoc.reset c)) := by
  cases a with
  | gate a => exact alLocs_copy_prev (.gate a) j q c h
  | meas q' s => exact alLocs_copy_prev (.meas q' (Sum.inl s)) j q c h
  | sc q' f =>
    exfalso
    have hm := List.mem_of_getElem? h
    have key : CTLoc.cl (WLoc.copy q c) ∉ (selOps (Q := Q) f).map AddOp.loc := by
      intro hl
      obtain ⟨o, -, ho⟩ := List.mem_map.1 hl
      simp [AddOp.loc] at ho
    rcases List.mem_append.1 hm with h | h
    · exact key h
    · rcases List.mem_cons.1 h with h | h
      · simp at h
      · exact key h

omit [Fintype Q] in
/-- Every copy of the circuit writes onto a bit reset by the location before it. -/
theorem awLocsF_fresh (l : List (ALetter Q R)) (j : Fin ((awLocsF l).length + 2))
    (q c : AW Q (R ⊕ Option R)) (h : kindOf (awLocsF l) j = CTLoc.cl (WLoc.copy q c)) :
    ∃ i : Fin ((awLocsF l).length + 2), i.val < j.val ∧
      kindOf (awLocsF l) i = CTLoc.cl (WLoc.reset c) ∧
      ∀ m : Fin ((awLocsF l).length + 2), i.val < m.val → m.val < j.val →
        c ∉ (kindOf (awLocsF l) m).supp := by
  have key : ∀ (l : List (ALetter Q R)) (j : ℕ) (q c : AW Q (R ⊕ Option R)),
      (awLocsF l)[j]? = some (CTLoc.cl (WLoc.copy q c)) →
      0 < j ∧ (awLocsF l)[j - 1]? = some (CTLoc.cl (WLoc.reset c)) := by
    intro l
    induction l with
    | nil => intro j q c h; simp [awLocsF] at h
    | cons a l ih =>
      rw [awLocsF, List.flatMap_cons]
      exact copy_prev_append (alLocsF_copy_prev a) ih
  have hj : (awLocsF l)[j.val]? = some (CTLoc.cl (WLoc.copy q c)) := by
    rw [kindOf, List.getD_eq_getElem?_getD] at h
    cases hx : (awLocsF l)[j.val]? with
    | none => rw [hx] at h; simp at h
    | some x => rw [hx] at h; simpa using h
  obtain ⟨h0, h1⟩ := key _ j.val q c hj
  refine ⟨⟨j.val - 1, by omega⟩, by simp only; omega, ?_,
    fun l hl hl' => by simp at hl; omega⟩
  have h1' : (awLocsF l)[j.val - 1]? = some (CTLoc.cl (WLoc.reset c)) := h1
  rw [kindOf, List.getD_eq_getElem?_getD]
  change ((awLocsF l)[j.val - 1]?).getD _ = _
  rw [h1']
  rfl

/-- **The circuit without measurement of an adaptive word, with locations on at most three
wires** (Gottesman, Section 15.3.1): the wires are the qubits of the word, the bits of the
record slots, the work bits and the scratch bit, started in `|0…0⟩`; at the end every wire is
read, and `rd` is applied to the values of the qubits and of the bits of the slots. -/
noncomputable def awCTF {Out : Type} (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) :
    CTSpec (AW Q (R ⊕ Option R)) (awLocsF l).length Out where
  bit := awBit
  kind := kindOf (awLocsF l)
  ok j := by
    rcases kindOf_mem_or (awLocsF l) j with h | h
    · obtain ⟨a, -, hi⟩ := List.mem_flatMap.1 h
      exact alLocsF_ok a hi
    · rw [h]
      exact idle_empty_ok _
  fresh := awLocsF_fresh l
  input σ := if σ = 0 then 1 else 0
  input_norm := by
    simp [dotProduct, Pi.star_apply]
  read σ := rd (fun q => σ (Sum.inl q)) fun s => σ (slBit s)

/-- **Every location of the circuit acts on at most three wires**, whatever the choices of the
word depend on. -/
theorem card_supp_awCTF_le {Out : Type} (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) (j) : ((awCTF l rd).supp j).card ≤ 3 := by
  change (kindOf (awLocsF l) j).supp.card ≤ 3
  rcases kindOf_mem_or (awLocsF l) j with h | h
  · obtain ⟨a, -, hl⟩ := List.mem_flatMap.1 h
    exact card_supp_alLocsF_le a hl
  · rw [h]
    simp [CTLoc.supp, WLoc.supp]

/-! ### The states -/

/-- **The program of a function `f` of the slots on a mixture of branches** adds `f` of the
records to the scratch bit of every branch, when the branches with a nonzero work bit
vanish. -/
theorem foldl_selOps_awLift (f : (R → F2) → Bool) (β : (R ⊕ Option R → F2) → F2)
    (Φ : (R ⊕ Option R → F2) → (Q → F2) → ℂ)
    (hΦ : ∀ ρ, (fun n => ρ (Sum.inr n)) ≠ 0 → Φ ρ = 0) :
    ((selOps f).map AddOp.loc).foldl (fun ϱ l => l.fam.app ϱ)
        (mixOf fun ρ => awLift ρ (β ρ) (Φ ρ)) =
      mixOf fun ρ => awLift ρ (β ρ + F2.ofBool (f fun s => ρ (Sum.inl s))) (Φ ρ) := by
  have hbits : ∀ w ∈ univ.filter fun w : AW Q (R ⊕ Option R) => awBit w = true,
      awBit w = true := fun w hw => (mem_filter.1 hw).2
  rw [foldl_loc_mixOf (selOps f) (univ.filter fun w => awBit w = true)
    (fun o ho w hw => mem_filter.2 ⟨mem_univ w, (selOps_prop f ho).1 w hw⟩) _
    (fun ρ => Sum.elim 0 (Sum.elim ρ fun _ => β ρ)) fun ρ σ hσ w hw => ?_]
  · congr 1
    funext ρ σ
    by_cases hρ : (fun n => ρ (Sum.inr n)) = 0
    · by_cases hσ : ∀ n, σ (wkBit n) = 0
      · rw [runOps_selOps f hσ]
        have hr : ∀ c : F2, (fun r => Function.update σ scrBit c (recBit r)) =
            fun r => σ (recBit r) :=
          fun c => funext fun r => Function.update_of_ne (recBit_ne_scrBit r) _ _
        have hq : ∀ c : F2, (fun q => Function.update σ scrBit c (Sum.inl q)) =
            fun q => σ (Sum.inl q) :=
          fun c => funext fun q => Function.update_of_ne (by simp [scrBit]) _ _
        simp only [awLift, hr, hq, Function.update_self]
        by_cases h : (fun r => σ (recBit r)) = ρ
        · have hs : (fun r => σ (slBit r)) = fun s => ρ (Sum.inl s) :=
            funext fun s => congrFun h (Sum.inl s)
          rw [hs]
          have e : σ scrBit + F2.ofBool (f fun s => ρ (Sum.inl s)) = β ρ ↔
              σ scrBit = β ρ + F2.ofBool (f fun s => ρ (Sum.inl s)) := by
            constructor
            · intro h
              rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            · intro h
              rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          simp only [h, true_and, e]
        · simp [h]
      · have hne : (fun r => σ (recBit r)) ≠ ρ := by
          rintro rfl
          exact hσ fun n => congrFun hρ n
        have hne' : (fun r => runOps (selOps f) σ (recBit r)) ≠ ρ := by
          rwa [funext (runOps_selOps_recBit f σ)]
        rw [awLift, awLift, ite_eq_right fun h => hne' h.1, ite_eq_right fun h => hne h.1]
    · simp [awLift, hΦ ρ hρ]
  · obtain ⟨h1, h2, -⟩ := awLift_ne_zero hσ
    rcases w with q | r | u
    · exact absurd (hbits _ hw) (by simp [awBit])
    · exact congrFun h1 r
    · exact h2

/-- **The phase gate on `q` controlled by the scratch bit on a mixture of branches** multiplies
the state of the qubits by `i` where the scratch bit and `q` are `1`. -/
theorem app_cphase_awLift {R' : Type} [Fintype R'] [DecidableEq R'] (q : Q)
    (β : (R' → F2) → F2) (Φ : (R' → F2) → (Q → F2) → ℂ) :
    (CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1)).fam.app
        (mixOf fun ρ => awLift ρ (β ρ) (Φ ρ)) =
      mixOf fun ρ => awLift ρ (β ρ) fun x =>
        (if β ρ = 1 ∧ x q = 1 then Complex.I else 1) * Φ ρ x := by
  have hc : ∀ w ∈ (some (scrBit : AW Q R')).toFinset, awBit w = true := by
    intro w hw
    obtain rfl : w = scrBit := by simpa using hw
    rfl
  simp only [CTLoc.fam, WLoc.fam]
  rw [app_labFam_awLift _ hc]
  simp only [cphase_mulVec_awLift]

/-- **The locations of a letter on a mixture of branches** act as the locations of the letter with
one gate on all the bits read, when the branches with a nonzero work bit vanish. -/
theorem foldl_alLocsF_awLift (a : ALetter Q R) (Φ : (R ⊕ Option R → F2) → (Q → F2) → ℂ)
    (hΦ : ∀ ρ, (fun n => ρ (Sum.inr n)) ≠ 0 → Φ ρ = 0) :
    (alLocsF a).foldl (fun ϱ l => l.fam.app ϱ) (mixOf fun ρ => awLift ρ 0 (Φ ρ)) =
      (alLocs (liftLet a)).foldl (fun ϱ l => l.fam.app ϱ)
        (mixOf fun ρ => awLift ρ 0 (Φ ρ)) := by
  cases a with
  | gate a => rfl
  | meas q s => rfl
  | sc q f =>
    set f' : (R ⊕ Option R → F2) → Bool := fun ρ => f fun s => ρ (Sum.inl s)
    have hb : ∀ w ∈ xorSet (Q := Q) f', awBit w = true := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · rfl
      · obtain ⟨r, -, rfl⟩ := mem_map.1 hw
        rfl
    have key : ∀ (β : (R ⊕ Option R → F2) → F2) (Φ : (R ⊕ Option R → F2) → (Q → F2) → ℂ),
        (∀ ρ, (fun n => ρ (Sum.inr n)) ≠ 0 → Φ ρ = 0) →
        ((selOps f).map AddOp.loc).foldl (fun ϱ l => l.fam.app ϱ)
            (mixOf fun ρ => awLift ρ (β ρ) (Φ ρ)) =
          (CTLoc.cl (WLoc.bgate (xorSet f') (xorPerm f'))).fam.app
            (mixOf fun ρ => awLift ρ (β ρ) (Φ ρ)) := by
      intro β Φ hΦ
      rw [foldl_selOps_awLift f β Φ hΦ]
      change _ = (labFam (DepthOne.permM (bgMap (xorSet f') (xorPerm f'))) (xorSet f')).app _
      rw [app_labFam_awLift _ hb β]
      simp only [bgate_mulVec_awLift]
      rfl
    change ((selOps f).map AddOp.loc ++
      CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1) :: (selOps f).map AddOp.loc).foldl
        _ _ = _
    rw [List.foldl_append, List.foldl_cons, key (fun _ => 0) Φ hΦ]
    change _ = (CTLoc.cl (WLoc.bgate (xorSet f') (xorPerm f'))).fam.app
      ((CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1)).fam.app
        ((CTLoc.cl (WLoc.bgate (xorSet f') (xorPerm f'))).fam.app
          (mixOf fun ρ => awLift ρ 0 (Φ ρ))))
    have h1 : (CTLoc.cl (WLoc.bgate (xorSet f') (xorPerm f'))).fam.app
        (mixOf fun ρ => awLift ρ 0 (Φ ρ)) =
          mixOf fun ρ => awLift ρ (0 + F2.ofBool (f' ρ)) (Φ ρ) := by
      change (labFam (DepthOne.permM (bgMap (xorSet f') (xorPerm f'))) (xorSet f')).app _ = _
      rw [app_labFam_awLift _ hb fun _ => 0]
      simp only [bgate_mulVec_awLift]
    rw [h1]
    have h2 : (CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1)).fam.app
        (mixOf fun ρ => awLift ρ (0 + F2.ofBool (f' ρ)) (Φ ρ)) = mixOf fun ρ => awLift ρ
          (0 + F2.ofBool (f' ρ)) fun x => (if 0 + F2.ofBool (f' ρ) = 1 ∧ x q =
            1 then Complex.I else 1) *
            Φ ρ x :=
      app_cphase_awLift q (fun ρ => 0 + F2.ofBool (f' ρ)) Φ
    rw [h2]
    exact key _ _ fun ρ hρ => by
      funext x
      rw [hΦ ρ hρ, Pi.zero_apply, mul_zero]

/-- The branches of a word on the slots and the work bits vanish where a work bit is
nonzero. -/
theorem brRun_liftLet_eq_zero (l : List (ALetter Q R)) {ρ : R ⊕ Option R → F2}
    (hρ : (fun n => ρ (Sum.inr n)) ≠ 0) :
    brRun ((l.map liftLet).map ALetter.toB) ρ = 0 := by
  funext x
  rw [brRun_map_liftLet, ite_eq_right hρ, Pi.zero_apply]

/-- **The state after the locations of a word with one gate per choice**, for a word given as a
list writing every record slot at most once. -/
theorem foldl_flatMap_alLocs {R' : Type} [Fintype R'] [DecidableEq R'] (m : List (ALetter Q R'))
    (hm : (m.filterMap ALetter.slot).Nodup) :
    (m.flatMap alLocs).foldl (fun ϱ l => l.fam.app ϱ)
        (mixOf fun ρ => awLift ρ 0 (brRun ([] : List (BStep Q R')) ρ)) =
      mixOf fun ρ => awLift ρ 0 (brRun (m.map ALetter.toB) ρ) := by
  have h := foldl_take_awLift m.get (slotsInj_get hm) m.length le_rfl
  rw [List.take_of_length_le (by simp)] at h
  have h1 : (List.finRange m.length).map m.get = m := List.map_get_finRange m
  have h2 : (List.finRange m.length).map (fun j => (m.get j).toB) = m.map ALetter.toB := by
    conv_rhs => rw [← h1, List.map_map]
    rfl
  rw [h2] at h
  rw [← h, List.foldl_flatMap]
  conv_lhs => rw [← h1, List.foldl_map]

/-- **The state after the locations of a word is the state after the locations with one gate per
choice**, if every record slot is written once. -/
theorem foldl_awLocsF (l : List (ALetter Q R)) (hl : (l.filterMap ALetter.slot).Nodup) :
    (awLocsF l).foldl (fun ϱ l => l.fam.app ϱ)
        (mixOf fun ρ => awLift ρ 0 (brRun ([] : List (BStep Q (R ⊕ Option R))) ρ)) =
      mixOf fun ρ => awLift ρ 0 (brRun ((l.map liftLet).map ALetter.toB) ρ) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have hl' : (l.filterMap ALetter.slot).Nodup := by
      rw [List.filterMap_append] at hl
      exact (List.nodup_append.1 hl).1
    rw [awLocsF, List.flatMap_append, List.foldl_append]
    change ([a].flatMap alLocsF).foldl _ ((awLocsF l).foldl _ _) = _
    rw [ih hl', List.flatMap_singleton,
      foldl_alLocsF_awLift a _ fun ρ hρ => brRun_liftLet_eq_zero l hρ]
    set g := (l.map (liftLet (N := Option R))) ++ [liftLet a] with hg
    have hgl : (l ++ [a]).map liftLet = g := by rw [hg, List.map_append, List.map_singleton]
    have hnd : (g.filterMap ALetter.slot).Nodup := by
      rw [← hgl, filterMap_slot_map_liftLet]
      exact hl.map Sum.inl_injective
    have hnd' : ((l.map (liftLet (N := Option R))).filterMap ALetter.slot).Nodup := by
      rw [filterMap_slot_map_liftLet]
      exact hl'.map Sum.inl_injective
    rw [hgl, ← foldl_flatMap_alLocs g hnd, ← foldl_flatMap_alLocs _ hnd', hg, List.flatMap_append,
      List.foldl_append, List.flatMap_singleton]

/-! ### The outcome distribution -/

/-- The ideal state of a circuit given by a list of locations: the locations in order. -/
theorem idealState_kindOf {W Out : Type} [Fintype W] [DecidableEq W] (L : List (CTLoc W))
    (X : CTSpec W L.length Out) (hX : X.kind = kindOf L) {m : ℕ} (hm : m ≤ L.length) :
    X.circuit.idealState m =
      (L.take m).foldl (fun ϱ l => l.fam.app ϱ) X.circuit.inState := by
  induction m with
  | zero => simp [ChCircuit.idealState, KFam.chain, KFam.app_one]
  | succ m ih =>
    rw [ChCircuit.idealState_succ, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega : m < L.length)]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    rw [ChCircuit.gateN, dite_eq_left (by omega)]
    change (X.kind ⟨m, _⟩).fam = _
    rw [hX, kindOf, List.getD_eq_getElem?_getD]
    dsimp only
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- The two waits of no qubit at the end of a circuit given by a list of locations change
nothing. -/
theorem idealState_kindOf_end {W Out : Type} [Fintype W] [DecidableEq W] (L : List (CTLoc W))
    (X : CTSpec W L.length Out) (hX : X.kind = kindOf L) :
    X.circuit.idealState (L.length + 2) =
      (labFam 1 ∅).app ((labFam 1 ∅).app
        (L.foldl (fun ϱ l => l.fam.app ϱ) X.circuit.inState)) := by
  have hidle : ∀ m, L.length ≤ m → m < L.length + 2 → X.circuit.gateN m = labFam 1 ∅ := by
    intro m hm hm'
    rw [ChCircuit.gateN, dite_eq_left hm']
    change (X.kind ⟨m, hm'⟩).fam = _
    rw [hX, kindOf, List.getD_eq_default _ _ hm]
    rfl
  rw [ChCircuit.idealState_succ, ChCircuit.idealState_succ, idealState_kindOf L X hX le_rfl,
    List.take_length, hidle _ le_rfl (by omega), hidle _ (by omega) (by omega)]

/-- **The circuit with locations on at most three wires has the outcome law of the word**
(Gottesman, Section 15.3.1), if every record slot is written once. -/
theorem ideal_awCTF {Out : Type} [DecidableEq Out] {l : List (ALetter Q R)}
    (hl : (l.filterMap ALetter.slot).Nodup) (rd : (Q → F2) → (R → F2) → Out) :
    (awCTF l rd).circuit.ideal = awLaw l.get rd := by
  set m := l.map (liftLet (N := Option R)) with hm
  have hnd : (m.filterMap ALetter.slot).Nodup := by
    rw [hm, filterMap_slot_map_liftLet]
    exact hl.map Sum.inl_injective
  set rd' : (Q → F2) → (R ⊕ Option R → F2) → Out := fun x ρ => rd x fun s => ρ (Sum.inl s)
  have hin : (awCTF l rd).circuit.inState = (awCT m.get rd').circuit.inState := rfl
  have hlocs : awLocs m.get = m.flatMap alLocs := by
    exact (List.flatMap_map m.get alLocs _).symm.trans
      (congrArg (List.flatMap alLocs) (List.map_get_finRange m))
  have hst : (awCTF l rd).circuit.idealState ((awLocsF l).length + 2) =
      (awCT m.get rd').circuit.idealState ((awLocs m.get).length + 2) := by
    rw [idealState_kindOf_end _ (awCTF l rd) rfl, idealState_kindOf_end _ (awCT m.get rd') rfl,
      hin, inState_awCT, foldl_awLocsF l hl, hlocs, foldl_flatMap_alLocs m hnd]
  have h1 : (awCTF l rd).circuit.ideal = (awCT m.get rd').circuit.ideal := by
    funext o
    rw [ChCircuit.ideal, ChCircuit.ideal, hst]
    rfl
  rw [h1, ideal_awCT _ (slotsInj_get hnd)]
  funext o
  rw [awLaw, awLaw, brLaw, brLaw, wordB_get, wordB_get,
    ← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow R (Option R) F2).symm _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ _ => ?_
  rw [Fintype.sum_eq_single (0 : Option R → F2) fun y hy => ?_]
  · refine sum_congr rfl fun x _ => ?_
    rw [hm, brRun_map_liftLet]
    exact congrArg (fun z => if rd x ρ = o then ‖z‖ ^ 2 else 0) (ite_eq_left rfl)
  · refine sum_eq_zero fun x _ => ?_
    have h0 : brRun (m.map ALetter.toB)
        ((Equiv.sumArrowEquivProdArrow R (Option R) F2).symm (ρ, y)) x = 0 := by
      rw [hm, brRun_map_liftLet]
      exact ite_eq_right hy
    rw [h0]
    simp

/-- **The circuit without measurement of an adaptive word followed by the measurement of every
qubit, with locations on at most three wires** (Gottesman, Section 15.3.1): the outcome
`rd x ρ` is read from the bits holding the final outcomes `x` and the records `ρ` of the
word. -/
noncomputable def awMFF {Out : Type} (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) :
    CTSpec (AW Q ((R ⊕ Q) ⊕ Option (R ⊕ Q))) (awLocsF (measWord l)).length Out :=
  awCTF (measWord l) fun _ ρ => rd (fun q => ρ (Sum.inr q)) fun s => ρ (Sum.inl s)

/-- **The outcome of the circuit depends on its bits only.** -/
theorem awMFF_readsBits {Out : Type} (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) (σ σ' : AW Q ((R ⊕ Q) ⊕ Option (R ⊕ Q)) → F2)
    (h : ∀ w, (awMFF l rd).bit w = true → σ w = σ' w) :
    (awMFF l rd).read σ = (awMFF l rd).read σ' :=
  congrArg₂ rd (funext fun q => h (slBit (Sum.inr q)) rfl)
    (funext fun s => h (slBit (Sum.inl s)) rfl)

/-- **The ideal outcome distribution of the circuit is the outcome law of the word**, if every
record slot is written once. -/
theorem ideal_awMFF {Out : Type} [DecidableEq Out] {l : List (ALetter Q R)}
    (hl : (l.filterMap ALetter.slot).Nodup) (rd : (Q → F2) → (R → F2) → Out) :
    (awMFF l rd).circuit.ideal = awLaw l.get rd :=
  (ideal_awCTF (nodup_slot_measWord hl) _).trans (awLaw_measWord l rd)

end MFGen

end HilbertMB
