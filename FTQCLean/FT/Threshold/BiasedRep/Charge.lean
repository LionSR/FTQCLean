/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Errors
import FTQCLean.FT.Threshold.BiasedRep.Law

/-!
# Charging the faults of the encoded circuit to the locations

Let `F` be biased faults of the encoded circuit `BiasedRep.enc D t u` on a fault path `Φ`. A gadget
is bad for itself (`BiasedRep.SelfBad`) if it has a fault of the second kind (rate `ε'`), or the
faults in it reverse a majority for a parity or, without errors of the inputs, for the `X`
measurement of an input block. The `Z` errors of a block come from the gadget that puts it out and
from the gadget that consumes it. If together they reverse the majority in a gadget that is not bad
for itself, the producer is made bad (`BiasedRep.charge`): it puts out its block with a logical `Z`
error. Then every gadget without a charge acts as its location without fault
(`BiasedRep.logFault_eq_zero`).

A block is consumed at one position of one gadget, the same for all choices of `D`
(`CSSTower.SelectCircuit.OnceUsed`), and a consumed block has one producer. So every fault belongs
to one location (`BiasedRep.owner`), and the bad locations have disjoint witnesses in the fault path
(`BiasedRep.exists_witness`).

## Main definitions

* `BiasedRep.SelfBad`, `BiasedRep.charge`, `BiasedRep.owner`: the charges.
* `BiasedRep.wireGroup`: the faults that make an error of a qubit of a wire.
* `BiasedRep.malignant`: the malignant sets of a location.

## Main statements

* `BiasedRep.exists_reduced_real`: a realization of the encoded circuit with biased faults has the
  outcome distribution of a realization of `D` whose faulty locations have disjoint malignant
  witnesses.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 14.3 (Procedure 14.1), Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt SelectCircuit Select Choice lawOf)

variable {Out : Type} {D : SelectCircuit Out} {t u : ℕ}

/-! ### The faults of a gadget -/

/-- The location of the encoded circuit at a label of a gadget. -/
theorem opAt_enc (l : D.L) (a : Lab t u) :
    (enc D t u).opAt (l, a) = gop (D.basis l) (D.opAt l) a := by
  have h : ((l, a), gop (D.basis l) (D.opAt l) a) ∈ (enc D t u).prog :=
    List.mem_flatMap.mpr ⟨(l, D.opAt l), D.opAt_mem l,
      List.mem_map.mpr ⟨a, mem_gadList a, rfl⟩⟩
  exact (enc D t u).opAt_eq h

/-- **A gadget that is bad for itself**: with a fault of the second kind at a used label, or with
faults in more than half of the groups of a parity or of an input block. -/
def SelfBad (Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))) (l : D.L) : Prop :=
  (∃ a, act (D.basis l) (D.opAt l) a = true ∧ .inr (l, a) ∈ Φ) ∨
    (∃ z, ∃ S ∈ FaultGroups.pick (parGroup l (D.basis l) (D.opAt l) z) (u + 1), S ⊆ Φ) ∨
      ∃ j, ∃ S ∈ FaultGroups.pick (inGroup l (D.basis l) (D.opAt l) j) (t + 1), S ⊆ Φ

/-- **The faults of a gadget that is not bad for itself are dephasing.** -/
theorem tame_clean [Fintype Out] [DecidableEq Out]
    {Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))}
    (F : ((enc D t u).biased frame).Real Φ) {l : D.L} (hl : ¬SelfBad Φ l) :
    Tame Φ l (D.basis l) (D.opAt l) ((enc D t u).clean F.val) := by
  have hr : ∀ a, act (D.basis l) (D.opAt l) a = true → .inr (l, a) ∉ Φ :=
    fun a ha h => hl (Or.inl ⟨a, ha, h⟩)
  refine ⟨fun a ha h => (enc D t u).clean_eq_zero ((F.property (l, a)).2 h (hr a ha)),
    fun z k s i hs => ?_, fun p i => ?_, fun z k => ?_⟩
  · have ho : (enc D t u).opAt (l, .cpl z k s i) =
        .cnot (src (D.opAt l) s i) .anc (src_ne_anc (D.opAt l) s i) :=
      (opAt_enc l _).trans (gop_cpl_pos hs k i)
    have h1 := (F.property (l, .cpl z k s i)).1 (hr (.cpl z k s i) hs)
    have h5 : (enc D t u).clean F.val (l, .cpl z k s i) = F.val (l, .cpl z k s i) :=
      (enc D t u).clean_of_not_isEnd (congrArg Op.isEnd ho)
    rw [ho] at h1
    have h2 : frame (src (D.opAt l) s i) = false := by
      unfold src
      split_ifs <;> rfl
    obtain ⟨h3, h4⟩ := h1
    rw [h2] at h3
    exact ⟨(congrArg (fun f : Fault => f.1.1.1) h5).trans h3,
      (congrArg (fun f : Fault => f.2.1.2) h5).trans h4⟩
  · exact (enc D t u).clean_of_isEnd (F := F.val) (l := (l, .fresh p i)) (by rw [opAt_enc]; rfl)
  · exact (enc D t u).clean_of_isEnd (F := F.val) (l := (l, .anc z k)) (by rw [opAt_enc]; rfl)

/-! ### The charges -/

variable {κ : Type}

/-- **The faults that make a `Z` error at the qubit `i` of the wire `w`**: those of its producer and
those of the gadget where it is used. -/
noncomputable def wireGroup (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (w : D.L × Bool)
    (i : Fin (2 * t + 1)) : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u)) :=
  outGroup w.1 (D.basis w.1) (D.opAt w.1) w.2 i ∪
    match cons w with
    | .inl v => inGroup v.1 (D.basis v.1) (D.opAt v.1) v.2 i
    | .inr _ => ∅

open scoped Classical in
/-- **The logical `Z` errors of the wires**: a wire used in a gadget that is not bad for itself has
one if the errors of its qubits and those of their `X` measurements reverse the majority. -/
noncomputable def charge (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (c : Choice D.Q D.L)
    (Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))) (F : D.L × Lab t u → Fault)
    (w : D.L × Bool) : Bool :=
  match cons w with
  | .inl v =>
    if inWire c v.1 v.2 = some w ∧ ¬SelfBad Φ v.1 ∧
        mxOn (D.basis v.1) (D.opAt v.1) v.2 = true then
      BitTower.maj t fun i => outErr w.1 (D.basis w.1) (D.opAt w.1) F w.2 i +
        inErr v.1 (D.basis v.1) (D.opAt v.1) F v.2 i
    else 0
  | .inr _ => 0

theorem exists_of_charge {cons : D.L × Bool → (D.L × Bool) ⊕ κ} {c : Choice D.Q D.L}
    {Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))} {F : D.L × Lab t u → Fault} {w : D.L × Bool}
    (h : charge cons c Φ F w ≠ 0) : ∃ v, cons w = .inl v ∧ inWire c v.1 v.2 = some w ∧
      ¬SelfBad Φ v.1 ∧ mxOn (D.basis v.1) (D.opAt v.1) v.2 = true ∧
      (BitTower.maj t fun i => outErr w.1 (D.basis w.1) (D.opAt w.1) F w.2 i +
        inErr v.1 (D.basis v.1) (D.opAt v.1) F v.2 i) ≠ 0 := by
  unfold charge at h
  split at h
  · rename_i v hv
    split_ifs at h with hc
    · exact ⟨v, hv, hc.1, hc.2.1, hc.2.2, h⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem port_qubit_of_mxOn {Q : Type} [DecidableEq Q] {b : Bool} {op : Op Q} {j : Bool}
    (h : mxOn b op j = true) : op.port (op.qubit j) = some j := by
  cases op with
  | cnot a c hac => cases j <;> simp [Op.port, Op.qubit, hac.symm]
  | _ a => cases j <;> simp_all [mxOn, Op.port, Op.qubit]

/-- The wire of an input that is measured is used there. -/
theorem cons_inWire {cons : D.L × Bool → (D.L × Bool) ⊕ κ} {c : Choice D.Q D.L}
    (hu : D.UsesTo c cons D.prog fun _ => none) {l : D.L} {j : Bool}
    (hj : mxOn (D.basis l) (D.opAt l) j = true) {w : D.L × Bool} (hw : inWire c l j = some w) :
    cons w = .inl (l, j) := by
  obtain ⟨pre, rest, h⟩ := List.append_of_mem (D.opAt_mem l)
  have hb : before D l = pre := before_eq h
  rw [h] at hu
  refine SelectCircuit.UsesTo.at D (x := (l, D.opAt l)) hu (port_qubit_of_mxOn hj) ?_
  rw [← hb]
  exact hw

/-- **A gadget that is not bad for itself and has no charge acts without fault.** -/
theorem logFault_eq_zero {cons : D.L × Bool → (D.L × Bool) ⊕ κ} {c : Choice D.Q D.L}
    (hu : D.UsesTo c cons D.prog fun _ => none)
    {Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))} {F : D.L × Lab t u → Fault} {l : D.L}
    (hF : Tame Φ l (D.basis l) (D.opAt l) F) (hl : ¬SelfBad Φ l)
    (hc : ∀ p, charge cons c Φ F (l, p) = 0) : logFault c F (charge cons c Φ F) l = 0 := by
  have h1 : ∀ z, parErr l (D.basis l) (D.opAt l) F z = 0 := fun z => by
    by_contra h
    exact hl (Or.inr (Or.inl ⟨z, hF.exists_pick_parErr h⟩))
  have h2 : ∀ j, mxOn (D.basis l) (D.opAt l) j = true →
      (BitTower.maj t fun i => wireErr F (charge cons c Φ F) (inWire c l j) i +
        inErr l (D.basis l) (D.opAt l) F j i) = 0 := by
    intro j hj
    cases hw : inWire c l j with
    | none =>
      by_contra h
      refine hl (Or.inr (Or.inr ⟨j, FaultGroups.exists_pick ((le_card_of_maj_ne h).trans
        (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, hF.exists_inErr hj ?_⟩))⟩))
      exact fun h0 => (mem_filter.mp hi).2 ((zero_add _).trans h0)
    | some w =>
      have h3 : charge cons c Φ F w = BitTower.maj t fun i =>
          outErr w.1 (D.basis w.1) (D.opAt w.1) F w.2 i +
            inErr l (D.basis l) (D.opAt l) F j i := by
        unfold charge
        rw [cons_inWire hu hj hw]
        exact ite_eq_left ⟨hw, hl, hj⟩
      have h4 : (fun i => wireErr F (charge cons c Φ F) (some w) i +
          inErr l (D.basis l) (D.opAt l) F j i) = fun i => charge cons c Φ F w +
            (outErr w.1 (D.basis w.1) (D.opAt w.1) F w.2 i +
              inErr l (D.basis l) (D.opAt l) F j i) :=
        funext fun i => add_assoc _ _ _
      rw [h4, maj_const_add, ← h3]
      exact Bool.xor_self _
  unfold logFault gadFault
  rw [testFault_eq_zero h1 h2, hF.blkErr, hF.blkErr]
  change 0 + ((((0, 0), 0), ((charge cons c Φ F (l, false), charge cons c Φ F (l, true)), 0)) :
    Fault) = 0
  rw [hc, hc]
  rfl

/-! ### The witnesses -/

open scoped Classical in
/-- **The location to which a fault belongs**: its own location, except for the faults that flip
the `X` measurement of an input block of a gadget that is not bad for itself, which belong to the
producer of the block. -/
noncomputable def owner (c : Choice D.Q D.L) (Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))) :
    (D.L × Lab t u) ⊕ (D.L × Lab t u) → D.L
  | .inr y => y.1
  | .inl y => if SelfBad Φ y.1 then y.1 else
      match y.2 with
      | .mx j _ => ((inWire c y.1 j).map Prod.fst).getD y.1
      | .cpl _ _ s _ => if s.1 then y.1 else ((inWire c y.1 s.2).map Prod.fst).getD y.1
      | _ => y.1

/-- **The malignant sets of a location**: a fault of the second kind at a used label, faults in more
than half of the groups of a parity or of an input block, and faults in more than half of the groups
of an output wire. -/
noncomputable def malignant (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (l : D.L) :
    Finset (Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))) :=
  (univ.filter fun a => act (D.basis l) (D.opAt l) a = true).image (fun a => {.inr (l, a)}) ∪
    (univ.biUnion (fun z => FaultGroups.pick (parGroup l (D.basis l) (D.opAt l) z) (u + 1)) ∪
      (univ.biUnion (fun j => FaultGroups.pick (inGroup l (D.basis l) (D.opAt l) j) (t + 1)) ∪
        univ.biUnion fun p => FaultGroups.pick (wireGroup cons (l, p)) (t + 1)))

/-- **Every bad location has a malignant witness of its own faults.** -/
theorem exists_witness (cons : D.L × Bool → (D.L × Bool) ⊕ κ) (c : Choice D.Q D.L)
    {Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))} {F : D.L × Lab t u → Fault}
    (hF : ∀ l, ¬SelfBad Φ l → Tame Φ l (D.basis l) (D.opAt l) F) {l : D.L}
    (hl : SelfBad Φ l ∨ ∃ p, charge cons c Φ F (l, p) ≠ 0) :
    ∃ S ∈ malignant cons l, S ⊆ Φ ∧ ∀ y ∈ S, owner c Φ y = l := by
  by_cases hs : SelfBad Φ l
  · have hown : ∀ a, owner c Φ (.inl (l, a)) = l := fun a => ite_eq_left hs
    rcases id hs with ⟨a, ha, h⟩ | ⟨z, S, hS, h⟩ | ⟨j, S, hS, h⟩
    · refine ⟨{.inr (l, a)}, mem_union_left _ (mem_image.mpr ⟨a, mem_filter.mpr
        ⟨mem_univ a, ha⟩, rfl⟩), singleton_subset_iff.mpr h, fun y hy => ?_⟩
      rw [mem_singleton.mp hy]
      rfl
    · refine ⟨S, mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨z, mem_univ z, hS⟩)), h,
        fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := FaultGroups.exists_mem_of_mem_pick hS hy
      rcases mem_parGroup.mp hk with rfl | rfl | ⟨s, i, -, rfl⟩
      all_goals exact hown _
    · refine ⟨S, mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨j, mem_univ j, hS⟩))), h, fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := FaultGroups.exists_mem_of_mem_pick hS hy
      rcases mem_inGroup.mp hk with rfl | ⟨z, k', -, rfl⟩
      all_goals exact hown _
  · obtain ⟨p, hp⟩ := hl.resolve_left hs
    obtain ⟨v, hv, hw, hvs, hmx, hp⟩ := exists_of_charge hp
    obtain ⟨S, hS, h⟩ := FaultGroups.exists_pick (G := wireGroup (u := u) cons (l, p))
      ((le_card_of_maj_ne hp).trans (card_le_card (t := {i | ∃ a ∈ wireGroup cons (l, p) i,
        a ∈ Φ}) fun i hi => mem_filter.mpr ⟨mem_univ i, by
          by_cases ho : outErr l (D.basis l) (D.opAt l) F p i = 0
          · have hi' : inErr v.1 (D.basis v.1) (D.opAt v.1) F v.2 i ≠ 0 := fun h0 =>
              (mem_filter.mp hi).2 (by rw [ho, h0]; rfl)
            obtain ⟨y, hy, hyΦ⟩ := (hF v.1 hvs).exists_inErr hmx hi'
            refine ⟨y, mem_union_right _ ?_, hyΦ⟩
            rw [hv]
            exact hy
          · obtain ⟨y, hy, hyΦ⟩ := (hF l hs).exists_outErr ho
            exact ⟨y, mem_union_left _ hy, hyΦ⟩⟩))
    refine ⟨S, mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_biUnion.mpr ⟨p, mem_univ p, hS⟩))), h, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := FaultGroups.exists_mem_of_mem_pick hS hy
    rcases mem_union.mp hi with hi | hi
    · rcases mem_outGroup.mp hi with rfl | ⟨z, k, -, rfl⟩
      · exact ite_eq_right hs
      · exact (ite_eq_right hs).trans (ite_eq_left rfl)
    · rw [hv] at hi
      have hg : ((inWire c v.1 v.2).map Prod.fst).getD v.1 = l := by rw [hw]; rfl
      rcases mem_inGroup.mp hi with rfl | ⟨z, k, -, rfl⟩
      · exact (ite_eq_right hvs).trans hg
      · exact (ite_eq_right hvs).trans ((ite_eq_right Bool.false_ne_true).trans hg)

/-- **Biased faults of the encoded circuit are faults of `D` with disjoint witnesses.** -/
theorem exists_reduced_real [Fintype Out] [DecidableEq Out] (hD : D.ChecksBefore)
    (hT : D.TapeFree) {cons : D.L × Bool → (D.L × Bool) ⊕ κ}
    (hu : ∀ c, D.UsesTo c cons D.prog fun _ => none)
    (Φ : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u))) (F : ((enc D t u).biased frame).Real Φ) :
    ∃ (B : Finset D.L) (F' : D.noisy.Real B),
      D.noisy.out F' = ((enc D t u).biased frame).out F ∧
        ∃ g : D.L → Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u)),
          (∀ l ∈ B, g l ∈ malignant cons l ∧ g l ⊆ Φ) ∧
            ∀ l ∈ B, ∀ l' ∈ B, l ≠ l' → Disjoint (g l) (g l') := by
  classical
  set G := (enc D t u).clean F.val
  set c := choiceD G
  set ch := charge cons c Φ G
  have hG : ∀ l, ¬SelfBad Φ l → Tame Φ l (D.basis l) (D.opAt l) G := fun l => tame_clean F
  set B : Finset D.L := {l | SelfBad Φ l ∨ ∃ p, ch (l, p) ≠ 0} with hB
  have hw : ∀ l, ∃ S : Finset ((D.L × Lab t u) ⊕ (D.L × Lab t u)), l ∈ B →
      S ∈ malignant cons l ∧ S ⊆ Φ ∧ ∀ y ∈ S, owner c Φ y = l := fun l => by
    by_cases hl : l ∈ B
    · obtain ⟨S, h1, h2, h3⟩ := exists_witness cons c hG (mem_filter.mp hl).2
      exact ⟨S, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hl⟩
  choose g hg using hw
  refine ⟨B, ⟨logFault c G ch, fun l hl => ?_⟩, ?_, g,
    fun l hl => ⟨(hg l hl).1, (hg l hl).2.1⟩, fun l hl l' hl' hne => ?_⟩
  · rw [hB, mem_filter, not_and, not_or, not_exists] at hl
    obtain ⟨h1, h2⟩ := hl (mem_univ l)
    exact logFault_eq_zero (hu c) (hG l h1) h1 fun p => not_not.mp (h2 p)
  · refine Eq.trans ?_ ((enc D t u).lawOf_outcome_clean F.val).symm
    exact (lawOf_outcome_enc hD hT G ch).symm
  · refine disjoint_left.mpr fun y hy hy' => hne ?_
    rw [← (hg l hl).2.2 y hy, (hg l' hl').2.2 y hy']

end BiasedRep
