/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.LevelReduction
import FTQCLean.FT.Tower.Architecture.QuantumLocalTower

/-!
# Lemma 15.7: circuits without re-preparation

In the model of `QCoh`, a preparation records in its cell the value that the qubit had before,
and the spacetime stabilizers of a circuit read and flip this cell. The \*-decoder of one level
of the Steane simulation (Gottesman, Section 14.4.2) is stated in
`FTQCSkel.FT.Hamiltonian.Uniform157FreshStar` for the circuits in which every preparation acts
on a qubit on which no earlier location acts (`QHam.PrepFresh`). This file defines the
condition and shows that it passes from a circuit to its simulation with waiting steps
(`QHam.prepFresh_ftW`): the ancilla blocks of a gadget are its own, a data block is prepared
by the gadget of the preparation of its qubit, and a waiting step never precedes the first
location of its qubit.

## Main definitions

* `QHam.PrepFresh`: no preparation of a qubit that was used before.

## Main statements

* `QHam.prepFresh_iff`: the condition as a pairwise relation along the program.
* `QHam.pairwise_noPrepOn_ftProg`, `QHam.pairwise_noPrepOn_wprog`, `QHam.prepFresh_fixP`: it
  passes to the Steane simulation, to the waiting steps, and to the waits turned into
  preparations.
* `QHam.prepFresh_ftW`: the simulation of a circuit without re-preparation has none.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312); Definition 10.6 and Section 13.1 (the gadgets of the simulation).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **No preparation of a used qubit**: along the program, every preparation acts on a qubit
outside the set `U` of the qubits on which an earlier location acts. -/
def PrepFresh {L Q : Type} : Set Q → List (L × Op Q) → Prop
  | _, [] => True
  | U, x :: P => (∀ q, x.2 = .prep q → q ∉ U) ∧ PrepFresh (U ∪ {q | q ∈ x.2.supp}) P

/-- A program without preparation has no re-preparation. -/
theorem prepFresh_of_forall_ne {L Q : Type} :
    ∀ (P : List (L × Op Q)) (U : Set Q), (∀ x ∈ P, ∀ q, x.2 ≠ .prep q) → PrepFresh U P
  | [], _, _ => trivial
  | x :: P, _, h =>
    ⟨fun q hq => absurd hq (h x List.mem_cons_self q),
      prepFresh_of_forall_ne P _ fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

section Pairwise

variable {L Q : Type}

/-- The location `o'` prepares no qubit of the location `o`. -/
def NoPrepOn (o o' : Op Q) : Prop :=
  ∀ q, o' = .prep q → q ∉ o.supp

/-- A location that prepares nothing prepares no qubit of another location. -/
theorem noPrepOn_of_ne {o o' : Op Q} (h : ∀ q, o' ≠ .prep q) : NoPrepOn o o' :=
  fun q hq => absurd hq (h q)

/-- **No re-preparation, pairwise**: along `P`, run after the qubits of `U` are used, every
preparation acts outside `U` and outside the qubits of the earlier locations. -/
theorem prepFresh_iff : ∀ (U : Set Q) (P : List (L × Op Q)),
    PrepFresh U P ↔ (∀ x ∈ P, ∀ q, x.2 = .prep q → q ∉ U) ∧
      P.Pairwise fun x y => NoPrepOn x.2 y.2
  | U, [] => by simp [PrepFresh]
  | U, x :: P => by
    rw [PrepFresh, prepFresh_iff, List.pairwise_cons, List.forall_mem_cons]
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun y hy q hq => (h2 y hy q hq).1⟩, fun y hy q hq => (h2 y hy q hq).2, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, fun y hy q hq => ⟨h2 y hy q hq, h3 y hy q hq⟩, h4⟩

/-- Appending locations that prepare nothing keeps the absence of re-preparation. -/
theorem pairwise_append_of_ne_prep {α : Type*} (f : α → Op Q) {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise fun a b => NoPrepOn (f a) (f b)) (h₂ : ∀ b ∈ l₂, ∀ q, f b ≠ .prep q) :
    (l₁ ++ l₂).Pairwise fun a b => NoPrepOn (f a) (f b) :=
  List.pairwise_append.mpr ⟨h₁, List.pairwise_of_forall_mem_list fun _ _ b hb =>
    noPrepOn_of_ne (h₂ b hb), fun _ _ b hb => noPrepOn_of_ne (h₂ b hb)⟩

/-- **Turning waits into preparations adds no re-preparation**, if every `CNOT` and measurement
acts on prepared qubits and every preparation on a fresh qubit: a wait turned into a
preparation is the first location of its qubit. -/
theorem prepFresh_fixP [DecidableEq Q] :
    ∀ (P : List (L × Op Q)) (S U : Set Q) (T : Finset Q), PrepFirst S P → S ⊆ U → U ⊆ ↑T →
      PrepFresh U P → PrepFresh U (fixP T P)
  | [], _, _, _, _, _, _, _ => trivial
  | (l, .prep q) :: P, S, U, T, hP, hSU, hUT, hF => by
    refine ⟨hF.1, prepFresh_fixP P (insert q S) _ (insert q T) hP ?_ ?_ hF.2⟩
    · intro q' hq'
      rcases hq' with rfl | hq'
      · exact Or.inr (by simp [Op.supp])
      · exact Or.inl (hSU hq')
    · rintro q' (hq' | hq')
      · exact Finset.mem_insert_of_mem (hUT hq')
      · simp only [Op.supp, Set.mem_ofPred_eq, List.mem_singleton] at hq'
        simp [hq']
  | (l, .cnot a b hab) :: P, S, U, T, hP, hSU, hUT, hF => by
    refine ⟨hF.1, prepFresh_fixP P S _ T hP.2.2 (hSU.trans Set.subset_union_left) ?_ hF.2⟩
    rintro q' (hq' | hq')
    · exact hUT hq'
    · simp only [Op.supp, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact hUT (hSU hP.1)
      · exact hUT (hSU hP.2.1)
  | (l, .meas q) :: P, S, U, T, hP, hSU, hUT, hF => by
    refine ⟨hF.1, prepFresh_fixP P S _ T hP.2 (hSU.trans Set.subset_union_left) ?_ hF.2⟩
    rintro q' (hq' | hq')
    · exact hUT hq'
    · simp only [Op.supp, Set.mem_ofPred_eq, List.mem_singleton] at hq'
      exact hq' ▸ hUT (hSU hP.1)
  | (l, .wait q) :: P, S, U, T, hP, hSU, hUT, hF => by
    by_cases hq : q ∈ T
    · have e : fixP T ((l, .wait q) :: P) = (l, .wait q) :: fixP T P := by
        simp [fixP, hq]
      rw [e]
      refine ⟨hF.1, prepFresh_fixP P S _ T hP (hSU.trans Set.subset_union_left) ?_ hF.2⟩
      rintro q' (hq' | hq')
      · exact hUT hq'
      · simp only [Op.supp, Set.mem_ofPred_eq, List.mem_singleton] at hq'
        exact hq' ▸ hq
    · have e : fixP T ((l, .wait q) :: P) = (l, .prep q) :: fixP (insert q T) P := by
        simp [fixP, hq]
      rw [e]
      refine ⟨fun q' hq' hU => ?_,
        prepFresh_fixP P S _ (insert q T) hP (hSU.trans Set.subset_union_left) ?_ hF.2⟩
      · cases hq'
        exact hq (hUT hU)
      · rintro q' (hq' | hq')
        · exact Finset.mem_insert_of_mem (hUT hq')
        · simp only [Op.supp, Set.mem_ofPred_eq, List.mem_singleton] at hq'
          simp [hq']

/-- In a scheduled program without re-preparation, a preparation of a qubit of a location `x`
is `x` itself or comes at an earlier step. -/
theorem eq_or_lt_of_noPrepOn [DecidableEq Q] {P : List (L × Op Q)} {τ : L → ℕ}
    (hτ : IsSched P τ) (hF : P.Pairwise fun x y => NoPrepOn x.2 y.2) {x y : L × Op Q}
    (hx : x ∈ P) (hy : y ∈ P) {z : Q} (hz : y.2 = .prep z) (hzx : z ∈ x.2.supp) :
    x = y ∨ τ y.1 < τ x.1 := by
  rcases eq_or_rel_of_pairwise (hτ.and hF) hx hy with h | ⟨-, h⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact absurd hzx (h z hz)
  · refine Or.inr (h (Finset.not_disjoint_iff.mpr ⟨z, ?_, (mem_opSupp_iff _ _).mpr hzx⟩))
    rw [hz]
    exact Finset.mem_singleton_self z

/-- **The waiting steps add no re-preparation**: a wait acts on an alive qubit, after a location
on it. -/
theorem pairwise_noPrepOn_wprog [DecidableEq Q] [Fintype L] [Fintype Q] {P : List (L × Op Q)}
    {τ : L → ℕ} (hτ : IsSched P τ) (hP : (P.map Prod.fst).Nodup)
    (hF : P.Pairwise fun x y => NoPrepOn x.2 y.2) :
    (wprog P τ).Pairwise fun x y => NoPrepOn x.2 y.2 := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab z hb hza
  have hle := (sorted_wprog P τ).sublist hab
  rw [List.pairwise_pair] at hle
  have ha : a ∈ wprog P τ := hab.subset (by simp)
  have hb' : b ∈ wprog P τ := hab.subset (by simp)
  rcases mem_wprog.mp hb' with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
  swap
  · simp at hb
  rcases mem_wprog.mp ha with ⟨x, hx, rfl⟩ | ⟨c, rfl⟩
  · rcases eq_or_lt_of_noPrepOn hτ hF hx hy hb hza with rfl | hlt
    · have hnd := (wprog_nodup P τ hP).sublist (hab.map Prod.fst)
      simp at hnd
    · simp only [wtime, Sum.elim_inl] at hle
      omega
  · have hz : z = c.val.2 := by simpa [Op.supp] using hza
    obtain ⟨⟨w, hw, hqw, hwc⟩, -⟩ := c.property.1
    have hne : τ w.1 ≠ c.val.1 := fun h => c.property.2 ⟨w, hw, h, hqw⟩
    simp only [wtime, Sum.elim_inl, Sum.elim_inr] at hle
    rcases eq_or_lt_of_noPrepOn hτ hF hw hy hb (hz ▸ (mem_opSupp_iff _ _).mp hqw) with
      rfl | hlt <;> omega

end Pairwise

/-! ### The gadgets -/

section Gadget

variable {B : Type}

/-- A preparation of `P0` is a location of an encoder, on its copy. -/
theorem pOp_eq_prep {blk : Fin 3 → B} {hblk : Function.Injective blk} {p : PLoc}
    {z : B × Fin 7} (h : pOp blk hblk p = .prep z) :
    ∃ c i, p = Sum.inl (c, Sum.inl i) ∧ z = (blk c, i) := by
  rcases p with ⟨c, i | j⟩ | ⟨j, _ | _, i⟩
  · simp only [pOp, Op.prep.injEq] at h
    exact ⟨c, i, rfl, h.symm⟩
  all_goals simp [pOp] at h

/-- The encoder of the copy `c` of `P0` acts on that copy. -/
theorem supp_pOp_enc {blk : Fin 3 → B} {hblk : Function.Injective blk} (c : Fin 3) (e : EncLoc)
    {z : B × Fin 7} (hz : z ∈ (pOp blk hblk (Sum.inl (c, e))).supp) : ∃ i, z = (blk c, i) := by
  rcases e with i | j
  · simp only [pOp, Op.supp, List.mem_singleton] at hz
    exact ⟨i, hz⟩
  · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩

/-- **The encoder of one copy of `P0` prepares no qubit of an earlier location**: its seven
preparations come first, on distinct qubits. -/
theorem pairwise_pOp_enc (blk : Fin 3 → B) (hblk : Function.Injective blk) (c : Fin 3) :
    (encLabels.map fun e => (Sum.inl (c, e) : PLoc)).Pairwise
      fun p p' => NoPrepOn (pOp blk hblk p) (pOp blk hblk p') := by
  rw [List.pairwise_map, encLabels]
  refine pairwise_append_of_ne_prep (fun e => pOp blk hblk (Sum.inl (c, e))) ?_ ?_
  · rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 7)).imp fun {i i'} hii z hz hzi =>
      hii ?_
    simp only [pOp, Op.prep.injEq, Op.supp, List.mem_singleton] at hz hzi
    rw [← hz] at hzi
    exact (congrArg Prod.snd hzi).symm
  · intro b hb q
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    simp [pOp]

/-- **`P0` prepares no qubit of an earlier location**: each encoder prepares its own copy
first, and the comparisons prepare nothing. -/
theorem pairwise_pOp (blk : Fin 3 → B) (hblk : Function.Injective blk) :
    pLabels.Pairwise fun p p' => NoPrepOn (pOp blk hblk p) (pOp blk hblk p') := by
  have hcross : ∀ c c', c ≠ c' → ∀ p ∈ encLabels.map (fun e => (Sum.inl (c, e) : PLoc)),
      ∀ p' ∈ encLabels.map (fun e => (Sum.inl (c', e) : PLoc)),
        NoPrepOn (pOp blk hblk p) (pOp blk hblk p') := by
    intro c c' hcc p hp p' hp' z hz hzp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨c₁, i₁, h1, rfl⟩ := pOp_eq_prep hz
    obtain ⟨i, hi⟩ := supp_pOp_enc c e hzp
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h1 hi
    exact hcc (hblk hi.1 ▸ h1.1.symm ▸ rfl)
  have hcmp : ∀ j, ∀ b ∈ cmpLabels j, ∀ q, pOp blk hblk b ≠ .prep q := by
    intro j b hb q
    simp only [cmpLabels, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [pOp]
  refine pairwise_append_of_ne_prep _ (pairwise_append_of_ne_prep _ ?_ (hcmp 0)) (hcmp 1)
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨pairwise_pOp_enc blk hblk 0,
    pairwise_pOp_enc blk hblk 1, hcross 0 1 (by decide)⟩, pairwise_pOp_enc blk hblk 2, ?_⟩
  intro p hp p' hp'
  rcases List.mem_append.mp hp with hp | hp
  · exact hcross 0 2 (by decide) p hp p' hp'
  · exact hcross 1 2 (by decide) p hp p' hp'

/-- **A gadget built on `P0` prepares no qubit of an earlier location**, if its labels outside
`P0` prepare nothing. -/
theorem pairwise_hLabels (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (f : HLoc → Op (B × Fin 7)) (hf : ∀ p, f (Sum.inl p) = pOp blk hblk p)
    (hr : ∀ x q, f (Sum.inr x) ≠ .prep q) :
    hLabels.Pairwise fun g g' => NoPrepOn (f g) (f g') := by
  refine pairwise_append_of_ne_prep _ (pairwise_append_of_ne_prep _ ?_ ?_) ?_
  · rw [List.pairwise_map]
    simpa only [hf] using pairwise_pOp blk hblk
  all_goals
    intro b hb q
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
    exact hr _ q

variable {Q L Lk : Type}

/-- **The gadget of a location prepares no qubit of an earlier location.** -/
theorem pairwise_gadOp (l : L) (op : Op Q) :
    hLabels.Pairwise fun g g' => NoPrepOn (gadOp (Lk := Lk) l op g) (gadOp l op g') := by
  cases op with
  | prep q =>
    exact pairwise_hLabels _ (prepBlk_injective q l) _ (fun _ => rfl) fun _ _ => by simp [gadOp]
  | meas q =>
    refine pairwise_hLabels _ (gb_injective l) _ (fun _ => rfl) fun x _ => ?_
    rcases x with ⟨_ | _, i⟩ <;> simp [gadOp, hOp]
  | cnot a b h =>
    refine List.pairwise_of_forall fun _ g' => noPrepOn_of_ne fun q => ?_
    rcases g' with p | ⟨_ | _, i⟩ <;> simp [gadOp]
  | wait q =>
    refine List.pairwise_of_forall fun _ g' => noPrepOn_of_ne fun q => ?_
    rcases g' with p | ⟨_ | _, i⟩ <;> simp [gadOp]

/-- **A half of an EC gadget prepares no qubit of an earlier location.** -/
theorem pairwise_ecOp (q : Q) (k : Lk) (h : Bool) :
    hLabels.Pairwise fun g g' => NoPrepOn (ecOp (L := L) q k h g) (ecOp q k h g') := by
  refine pairwise_hLabels _ (eb_injective k h) _ (fun _ => rfl) fun x _ => ?_
  rcases x with ⟨_ | _, i⟩ <;> simp [ecOp, hOp]

/-- The preparations of the gadget of a location: the data block of a prepared qubit, or an
ancilla of the gadget. -/
theorem gadOp_eq_prep {l : L} {op : Op Q} {g : HLoc} {z : BN Q L Lk × Fin 7}
    (h : gadOp l op g = .prep z) :
    (∃ q i, op = .prep q ∧ z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := by
  cases op with
  | prep q =>
    rcases g with p | x
    · obtain ⟨c, i, -, rfl⟩ := pOp_eq_prep (hblk := prepBlk_injective q l) h
      fin_cases c
      · exact Or.inl ⟨q, i, rfl, rfl⟩
      · exact Or.inr ⟨1, i, rfl⟩
      · exact Or.inr ⟨2, i, rfl⟩
    · simp [gadOp] at h
  | meas q =>
    rcases g with p | ⟨_ | _, i⟩
    · obtain ⟨c, i, -, rfl⟩ := pOp_eq_prep (hblk := gb_injective l) h
      exact Or.inr ⟨c, i, rfl⟩
    all_goals simp [gadOp, hOp] at h
  | cnot a b hab => rcases g with p | ⟨_ | _, i⟩ <;> simp [gadOp] at h
  | wait q => rcases g with p | ⟨_ | _, i⟩ <;> simp [gadOp] at h

/-- The preparations of a half of an EC gadget: its ancillas. -/
theorem ecOp_eq_prep {q : Q} {k : Lk} {h : Bool} {g : HLoc} {z : BN Q L Lk × Fin 7}
    (he : ecOp q k h g = .prep z) : ∃ c i, z = (eb k h c, i) := by
  rcases g with p | ⟨_ | _, i⟩
  · obtain ⟨c, i, -, rfl⟩ := pOp_eq_prep (hblk := eb_injective k h) he
    exact ⟨c, i, rfl⟩
  all_goals simp [ecOp, hOp] at he

end Gadget

/-! ### The simulation -/

section FT

variable {Q L : Type}

/-- **The owner of an ancilla qubit of the simulation**: the location of its gadget, or the
source of the link of its EC gadget (`src`); none for the qubits of the data blocks. -/
def ancOwner {Lk : Type} (src : Lk → L) : BN Q L Lk × Fin 7 → Option L
  | (Sum.inl _, _) => none
  | (Sum.inr (Sum.inl (l, _)), _) => some l
  | (Sum.inr (Sum.inr (k, _, _)), _) => some (src k)

variable [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- The locations of the EC gadget on the outgoing link of `q` at `l`, if it is a link: the
locations of its two halves. -/
theorem exists_of_mem_ecLink {l : L} {q : Q} {a : Site P × Op (FQ P)}
    (ha : a ∈ if h : BitTower.IsLink (skel P) (l, q) then ecProg P ⟨(l, q), h⟩ else []) :
    ∃ (k : Lnk P) (h : Bool) (g : HLoc), k.val = (l, q) ∧ a = (es P k h g, ecOp q k h g) := by
  by_cases hl : BitTower.IsLink (skel P) (l, q)
  · rw [dite_eq_left hl, ecProg, List.mem_append] at ha
    rcases ha with ha | ha <;> obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    · exact ⟨_, false, g, rfl, rfl⟩
    · exact ⟨_, true, g, rfl, rfl⟩
  · rw [dite_eq_right hl] at ha
    simp at ha

/-- The qubits of the part of the simulation replacing a location `x`: the data blocks of its
qubits, and ancillas owned by `x`. -/
theorem supp_blockProg {x : L × Op Q} {a : Site P × Op (FQ P)} (ha : a ∈ blockProg P x)
    {z : FQ P} (hz : z ∈ a.2.supp) :
    (∃ q ∈ x.2.supp, ∃ i, z = (Sum.inl q, i)) ∨
      ancOwner (fun k : Lnk P => k.val.1) z = some x.1 := by
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    rcases CSSTower.supp_gadOp x.1 x.2 g hz with h | ⟨c, i, rfl⟩
    · exact Or.inl h
    · exact Or.inr rfl
  · obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, h, g, hk, rfl⟩ := exists_of_mem_ecLink P ha
    rcases CSSTower.supp_ecOp q k h g hz with ⟨i, rfl⟩ | ⟨c, i, rfl⟩
    · exact Or.inl ⟨q, hq, i, rfl⟩
    · exact Or.inr (congrArg (fun p : L × Q => some p.1) hk)

/-- The preparations of the part of the simulation replacing a location `y`: the data block of
the qubit that `y` prepares, and ancillas owned by `y`. -/
theorem blockProg_eq_prep {y : L × Op Q} {b : Site P × Op (FQ P)} (hb : b ∈ blockProg P y)
    {z : FQ P} (hz : b.2 = .prep z) :
    (∃ q i, y.2 = .prep q ∧ z = (Sum.inl q, i)) ∨
      ancOwner (fun k : Lnk P => k.val.1) z = some y.1 := by
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hb
    rcases gadOp_eq_prep hz with h | ⟨c, i, rfl⟩
    · exact Or.inl h
    · exact Or.inr rfl
  · obtain ⟨q, -, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k, h, g, hk, rfl⟩ := exists_of_mem_ecLink P hb
    obtain ⟨c, i, rfl⟩ := ecOp_eq_prep hz
    exact Or.inr (congrArg (fun p : L × Q => some p.1) hk)

/-- **The part of the simulation replacing a location prepares no qubit of an earlier location
of it**: the gadget prepares its ancillas (and the data block of a prepared qubit) first, and
each EC gadget its own ancillas. -/
theorem pairwise_blockProg (x : L × Op Q) :
    (blockProg P x).Pairwise fun a b => NoPrepOn a.2 b.2 := by
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (pairwise_gadOp x.1 x.2), ?_, ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun q _ => ?_, ?_⟩
    · by_cases hl : BitTower.IsLink (skel P) (x.1, q)
      · rw [dite_eq_left hl, ecProg]
        refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (pairwise_ecOp _ _ _),
          List.pairwise_map.mpr (pairwise_ecOp _ _ _), ?_⟩
        intro a ha b hb z hz hza
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨g', -, rfl⟩ := List.mem_map.mp hb
        obtain ⟨c, i, rfl⟩ := ecOp_eq_prep hz
        rcases CSSTower.supp_ecOp _ _ _ g hza with ⟨i', h'⟩ | ⟨c', i', h'⟩ <;> simp [eb] at h'
      · rw [dite_eq_right hl]
        exact List.Pairwise.nil
    · refine (List.nodup_iff_pairwise_ne.mp x.2.supp_nodup).imp
        fun {q q'} hqq a ha b hb z hz hza => ?_
      obtain ⟨k, h, g, hk, rfl⟩ := exists_of_mem_ecLink P ha
      obtain ⟨k', h', g', hk', rfl⟩ := exists_of_mem_ecLink P hb
      obtain ⟨c, i, rfl⟩ := ecOp_eq_prep hz
      rcases CSSTower.supp_ecOp _ _ _ g hza with ⟨i', h''⟩ | ⟨c', i', h''⟩
      · simp [eb] at h''
      · simp only [eb, Prod.mk.injEq, Sum.inr.injEq] at h''
        have e := congrArg (fun k : Lnk P => k.val.2) h''.1.1
        simp only [hk, hk'] at e
        exact hqq e.symm
  · intro a ha b hb z hz hza
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, -, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k, h, g', -, rfl⟩ := exists_of_mem_ecLink P hb
    obtain ⟨c, i, rfl⟩ := ecOp_eq_prep hz
    rcases CSSTower.supp_gadOp x.1 x.2 g hza with ⟨q', -, i', h'⟩ | ⟨c', i', h'⟩ <;>
      simp [eb, gb] at h'

/-- **The simulation of a program without re-preparation has none**: a location of the
simulation prepares an ancilla of its own gadget or EC gadget, or the data block of a qubit
prepared by its location, on which no earlier location acts. -/
theorem pairwise_noPrepOn_ftProg (hP : (P.map Prod.fst).Nodup)
    (hF : P.Pairwise fun x y => NoPrepOn x.2 y.2) :
    (CSSTower.ftProg P).Pairwise fun a b => NoPrepOn a.2 b.2 := by
  refine List.pairwise_flatMap.mpr ⟨fun x _ => pairwise_blockProg P x, ?_⟩
  refine ((List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hP)).and hF).imp
    fun {x y} hxy a ha b hb z hz hza => ?_
  rcases supp_blockProg P ha hza with ⟨q, hq, i, rfl⟩ | hx
  · rcases blockProg_eq_prep P hb hz with ⟨q', i', hy, h'⟩ | hy
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact hxy.2 q' hy (h'.1 ▸ hq)
    · simp [ancOwner] at hy
  · rcases blockProg_eq_prep P hb hz with ⟨q', i', -, rfl⟩ | hy
    · simp [ancOwner] at hx
    · exact hxy.1 (Option.some_injective _ (hx.symm.trans hy))

end FT

/-- **The simulation of a circuit without re-preparation has no re-preparation**: if every
preparation of `E`, after its waits on unprepared qubits are turned into preparations, acts on
a qubit that no earlier location acts on, the same holds for one level of the Steane simulation
of `E` with its waiting steps. -/
theorem prepFresh_ftW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (hF : PrepFresh ∅ E.fixC.prog) : PrepFresh ∅ (ftW E σ).fixC.prog := by
  have hsch := isSched_sftTime _ _ (isSched_fixC hσ)
  have h1 := pairwise_noPrepOn_ftProg E.fixC.prog E.fixC.nodup ((prepFresh_iff _ _).mp hF).2
  have h2 := pairwise_noPrepOn_wprog (P := (sft E.fixC).prog) hsch (sft E.fixC).nodup h1
  have hpf := (prepFirstH_wfill _ _ hsch (prepFirstH_sft_fixC E hE)).prepFirst
  exact prepFresh_fixP _ ∅ ∅ ∅ hpf le_rfl (by simp)
    ((prepFresh_iff _ _).mpr ⟨fun _ _ _ _ h => h, h2⟩)

end QHam
