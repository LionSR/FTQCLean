/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CliffordTowerBookkeeping

/-!
# Inert locations and a smaller malignant family for the Clifford towers

Definition 14.7 calls a set of locations of an exRec *malignant* when some faults on it make the
exRec incorrect, and Theorem 14.7 counts the minimal malignant sets. The level reductions of the
Clifford, adaptive and magic towers (`STower.levelReductionS`, `ATower.levelReductionA`,
`MTower.ilevelReduction`) use instead the syntactic count of Definition 14.4: every pair of
locations of an exRec, or, after `FTQCLean.FT.Tower.CliffordTowerBookkeeping`, the
`295425` refined pairs per location. This file takes the first semantic step: it proves that some
locations of the Steane simulation `FT(C)` can **never** contribute to a malignant set, because
their faults never change the Born-rule outcome distribution, and removes them from the count.

## Model

The gadget of a location of `C` in `FT(C)` (`CSSTower.gadOp`) has 90 labels for every kind of
location; a preparation uses 76 of them, a `CNOT` or a wait (or a Hadamard or phase gate, a
flagged wait) 7, a measurement all 90. The unused labels (`STower.idleLabK`) are waits on the idle
qubit `CSSTower.idle l` of the gadget, which no other location of `FT(C)` touches
(`STower.idle_structure`), and they carry no Hadamard or phase flag (`STower.ftHad_idle`). These
are the **idle sites** `STower.IdleSite`.

## Main statements

1. **The idle sites are inert** (`STower.inert_sft_idle`, `STower.bornLawI_sft_idle` on encoded
   inputs): for every Clifford circuit `C` and all faults `F`, `F'` that agree off the idle sites,
   `FT(C)` has the same Born-rule outcome distribution under `F` and `F'`. The proof is a frame
   argument: the Pauli frame of `FT(C)` erased on the idle qubits (`STower.er`, `STower.erP`)
   evolves independently of the faults at the idle sites (`STower.erP_frun`), and the measurement
   record only reads the erased frame (`STower.crec_erP`). Hence no set of idle sites, and no
   idle site of any set, is needed to make an exRec incorrect in the sense of Definition 14.7.
2. **The pruned malignant family** (`STower.prunedPairs`): the refined pairs without idle sites,
   at most `231681` per location (`STower.card_prunedPairs_le`), against `295425` refined pairs
   and `C(810, 2) = 327645` pairs. The worst case is a `CNOT` with two input and two output
   links: `7 + 4 * 180` sites that are not idle, minus the `2 C(180, 2)` pairs inside one
   trailing EC; one-qubit exRecs have at most `C(450, 2) = 101025` pruned pairs. The numbers of
   non-idle labels are checked by kernel `decide` (`STower.card_not_idleLabK`).
3. **Pruned level reductions** (`STower.levelReductionSP`, `ATower.levelReductionAP`,
   `MTower.ilevelReductionP`): the faults at the idle sites are dropped (inertness), the bad
   locations are those of Procedure 14.1 for the remaining faults, and the pruned pairs are a
   family of witnesses.
4. **The pruned threshold `1 / 231681`** for the three towers, with the threshold of
   eq. (14.61) for `M_2 = 231681` (`STower.toleratesRate_pruned`,
   `STower.towerS_born_toleratesRate_pruned`, `STower.towerS_born_toleratesRate_of_lt_pruned`,
   `STower.box_subset_thresholdRegion_towerS`,
   `ATower.adaptive_toleratesRate_of_lt_pruned`, `MTower.magic_toleratesRate_of_lt_pruned`), the
   accuracy `T (231681 p) ^ (2 ^ l) / 231681` of level `l`
   (`STower.towerS_born_statDist_le_pruned`, `ATower.adaptive_statDist_le_pruned`,
   `MTower.magic_statDist_le_pruned`) and Theorem 10.4 with the overhead `450 x ^ 9 T`
   (`STower.towerS_born_exists_level_card_le_pow_nine_pruned`,
   `ATower.adaptive_exists_level_card_le_pow_nine_pruned`,
   `MTower.magic_exists_level_card_le_pow_nine_pruned`).

## Restrictions

* The idle labels are padding of this formalization: the book's gadgets have no idle locations,
  so `231681` improves the constants of the formal towers, not a count of the book. The
  remaining pairs are still witnesses of Procedure 14.1 with the count of Definition 14.4; the
  full semantic level reduction of Definition 14.7 (malignant = some faults on the set make the
  exRec incorrect, with Lemma 14.5 proved for that notion of badness) and a computed count of
  the minimal malignant pairs of the Steane exRecs are **not** formalized. The obstacle is that the
  invariant of the Steane tower (`FTQCLean.FT.Tower.PhaseStep`) is proved for the count-badness
  `CSSTower.badX`; a semantic badness needs a new correctness proof of the exRecs, and checking
  the `327645` pairs of an exRec of 810 locations against 15 Pauli faults each is
  out of reach of kernel `decide`.
* The noise is adversarial local stochastic **Pauli** noise, as in the three towers.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.4, Lemma 14.5, Theorem 14.6, Definition 14.7, Theorem 14.7 and
eq. (14.61), Theorem 10.4.
-/

open Finset

namespace STower

open CSSTower HTower

/-! ### Frames that ignore a set of qubits -/

section Erase

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (X : Q → Prop) [DecidablePred X]

/-- The state of one picture with the bits of the qubits of `X` erased. -/
def er (s : PSt Q L) : PSt Q L :=
  ⟨fun q => if X q then false else s.v q, s.r⟩

/-- The state of both pictures with the bits of the qubits of `X` erased. -/
def erP (s : PSt Q L × PSt Q L) : PSt Q L × PSt Q L :=
  (er X s.1, er X s.2)

variable {X}

theorem er_step (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L)
    (h : ∀ q ∈ op.supp, ¬ X q) : er X (step b l op f w s) = er X (step b l op f w (er X s)) := by
  cases op with
  | prep q =>
    ext x
    · simp only [er, step, Function.update_apply]
      split_ifs <;> rfl
    · rfl
  | cnot a c hac =>
    have ha : ¬ X a := h a (by simp [Op.supp])
    have hc : ¬ X c := h c (by simp [Op.supp])
    cases b <;> ext x
    · simp only [er, step, Bool.false_eq_true, ↓reduceIte, Function.update_apply, ha, hc]
      split_ifs <;> rfl
    · rfl
    · simp only [er, step, ↓reduceIte, Function.update_apply, ha, hc]
      split_ifs <;> rfl
    · rfl
  | meas q =>
    have hq : ¬ X q := h q (by simp [Op.supp])
    cases b <;> ext x
    · simp only [er, step, Bool.false_eq_true, ↓reduceIte, Function.update_apply, hq]
      split_ifs <;> rfl
    · simp only [er, step, Bool.false_eq_true, ↓reduceIte, Function.update_apply, hq]
    · simp only [er, step, ↓reduceIte, Function.update_apply, hq]
      split_ifs <;> rfl
    · rfl
  | wait q =>
    have hq : ¬ X q := h q (by simp [Op.supp])
    ext x
    · simp only [er, step, Function.update_apply, hq]
      split_ifs <;> simp_all
    · rfl

theorem erP_pstep (b : Bool) (l : L) (op : Op Q) (f : Fault) (w : Bool) (s : PSt Q L × PSt Q L)
    (h : ∀ q ∈ op.supp, ¬ X q) :
    erP X (pstep b l op f w s) = erP X (pstep b l op f w (erP X s)) := by
  simp only [erP, pstep]
  rw [er_step _ _ _ _ _ _ h, er_step (!b) _ _ _ _ _ h]

/-- **A location away from `X` sees only the bits outside `X`.** -/
theorem erP_fstepS (b hh p : Bool) (l : L) (op : Op Q) (f : Fault) (s : PSt Q L × PSt Q L)
    (h : ∀ q ∈ op.supp, ¬ X q) :
    erP X (fstepS b hh p l op f s) = erP X (fstepS b hh p l op f (erP X s)) := by
  cases op with
  | wait q =>
    have hq : ¬ X q := h q (by simp [Op.supp])
    cases p with
    | true =>
      simp only [fstepS, ↓reduceIte, erP]
      congr 1 <;> ext x
      · simp only [er, Function.update_apply, hq]
        split_ifs <;> simp_all
      · rfl
      · simp only [er, Function.update_apply, hq]
        split_ifs <;> simp_all
      · rfl
    | false =>
      cases hh with
      | true =>
        simp only [fstepS, Bool.false_eq_true, ↓reduceIte, fstep, erP]
        congr 1 <;> ext x
        · simp only [er, Function.update_apply, hq]
          split_ifs <;> simp_all
        · rfl
        · simp only [er, Function.update_apply, hq]
          split_ifs <;> simp_all
        · rfl
      | false =>
        simp only [fstepS, Bool.false_eq_true, ↓reduceIte, fstep]
        exact erP_pstep _ _ _ _ _ _ h
  | prep q => exact erP_pstep _ _ _ _ _ _ h
  | cnot a c hac => exact erP_pstep _ _ _ _ _ _ h
  | meas q => exact erP_pstep _ _ _ _ _ _ h

/-- **A plain wait on a qubit of `X` changes nothing outside `X`.** -/
theorem erP_fstepS_wait (b : Bool) (l : L) {q : Q} (hq : X q) (f : Fault)
    (s : PSt Q L × PSt Q L) : erP X (fstepS b false false l (.wait q) f s) = erP X s := by
  simp only [fstepS, Bool.false_eq_true, ↓reduceIte, fstep, pstep, erP]
  congr 1 <;> ext x
  · simp only [er, step, Function.update_apply]
    split_ifs <;> simp_all
  · rfl
  · simp only [er, step, Function.update_apply]
    split_ifs <;> simp_all
  · rfl

/-- **The frame outside `X` does not see the faults of a set `S` of plain waits on `X`**, when
the other locations do not act on `X`. -/
theorem erP_frun (β had ph : L → Bool) (S : L → Prop)
    {F F' : L → Fault} (hF : ∀ l, ¬ S l → F l = F' l) :
    ∀ (P : List (L × Op Q)),
      (∀ x ∈ P, S x.1 → (∃ q, X q ∧ x.2 = .wait q) ∧ had x.1 = false ∧ ph x.1 = false) →
      (∀ x ∈ P, ¬ S x.1 → ∀ q ∈ x.2.supp, ¬ X q) →
      ∀ s s' : PSt Q L × PSt Q L, erP X s = erP X s' →
        erP X (frun β had ph F P s) = erP X (frun β had ph F' P s')
  | [], _, _, _, _, h => h
  | x :: P, hS, hX, s, s', h => by
    simp only [frun, List.foldl_cons]
    refine erP_frun β had ph S hF P (fun y hy => hS y (List.mem_cons_of_mem _ hy))
      (fun y hy => hX y (List.mem_cons_of_mem _ hy)) _ _ ?_
    by_cases hx : S x.1
    · obtain ⟨⟨q, hq, he⟩, hh, hp⟩ := hS x List.mem_cons_self hx
      obtain ⟨l, op⟩ := x
      simp only at he hh hp
      subst he
      rw [hh, hp, erP_fstepS_wait _ _ hq, erP_fstepS_wait _ _ hq]
      exact h
    · have hs := hX x List.mem_cons_self hx
      rw [erP_fstepS _ _ _ _ _ _ _ hs, h, ← erP_fstepS _ _ _ _ _ _ _ hs, hF _ hx]

omit [DecidableEq Q] [DecidableEq L] in
theorem crec_erP (β : L → Bool) (s : PSt Q L × PSt Q L) : crec β (erP X s) = crec β s := rfl

end Erase

/-! ### Inert sets of locations -/

section Inert

variable {Out : Type}

/-- **A set `S` of locations of a Clifford circuit is inert**: the faults at the locations of `S`
never change the Born-rule outcome distribution. Every set of locations containing an inert
location `s` is benign whenever it is benign without `s` (Gottesman, Definition 14.7), so the
minimal malignant sets avoid the inert locations. -/
def Circuit.Inert [DecidableEq Out] (C : Circuit Out) (S : C.L → Prop) : Prop :=
  ∀ F F' : C.L → Fault, (∀ l, ¬ S l → F l = F' l) → C.bornLaw F = C.bornLaw F'

/-- **A set is inert if the frame record does not see its faults.** -/
theorem Circuit.inert_of_frec [DecidableEq Out] (C : Circuit Out) (S : C.L → Prop)
    (h : ∀ F F' : C.L → Fault, (∀ l, ¬ S l → F l = F' l) → C.frec F = C.frec F') :
    C.Inert S := fun F F' hF => by
  funext x
  rw [Circuit.bornLaw_eq, Circuit.bornLaw_eq, C.recDist_shift F, C.recDist_shift F', h F F' hF]

end Inert

/-! ### The idle locations of `FT(C)` -/

section Idle

/-- **The idle labels of the gadget of a location of kind `κ`**: the labels that the gadget does
not use, which `CSSTower.gadOp` turns into waits on the idle qubit of the gadget (14 for a
preparation, 83 for a `CNOT` or a wait, none for a measurement). -/
def idleLabK : LocKind → HLoc → Bool
  | .prep, Sum.inr _ => true
  | .gate, Sum.inl _ => true
  | .gate, Sum.inr (true, _) => true
  | .wait, Sum.inl _ => true
  | .wait, Sum.inr (true, _) => true
  | _, _ => false

/-- The number of labels of a gadget that are not idle. -/
theorem card_not_idleLabK (κ : LocKind) :
    #(univ.filter fun g : HLoc => idleLabK κ g = false) =
      match κ with
      | .prep => 76
      | .gate => 7
      | .wait => 7
      | .meas => 90 := by
  cases κ <;> decide

variable {Q L Lk : Type}

theorem gadOp_of_idleLabK {l : L} {op : Op Q} {g : HLoc} (h : idleLabK op.kind g = true) :
    gadOp (Lk := Lk) l op g = .wait (idle l) := by
  cases op <;> rcases g with p | ⟨_ | _, i⟩ <;> simp_all [idleLabK, Op.kind, gadOp]

theorem kind_ne_meas_of_idleLabK {op : Op Q} {g : HLoc} (h : idleLabK op.kind g = true) :
    op.kind ≠ .meas := by
  intro he
  rw [he] at h
  rcases g with p | ⟨_ | _, i⟩ <;> simp [idleLabK] at h

theorem supp_pOp {B : Type} (blk : Fin 3 → B) (hblk : Function.Injective blk) (p : PLoc) :
    ∀ x ∈ (pOp blk hblk p).supp, ∃ c i, x = (blk c, i) := by
  rcases p with ⟨c, i | j⟩ | ⟨j, _ | _, i⟩ <;> simp [pOp, Op.supp]

theorem supp_hOp {B : Type} (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (g : HLoc) :
    ∀ x ∈ (hOp d blk hblk hd g).supp, (∃ i, x = (d, i)) ∨ ∃ c i, x = (blk c, i) := by
  rcases g with p | ⟨_ | _, i⟩
  · exact fun x hx => Or.inr (supp_pOp blk hblk p x hx)
  · simp [hOp, Op.supp]
  · simp [hOp, Op.supp]

/-- The qubits of a gadget are data qubits or qubits of the ancilla blocks of the gadget. -/
theorem supp_gadOp (l : L) (op : Op Q) (g : HLoc) :
    ∀ x ∈ (gadOp (Lk := Lk) l op g).supp,
      (∃ a i, x = (Sum.inl a, i)) ∨ ∃ c i, x = (gb l c, i) := by
  intro x hx
  cases op with
  | prep q =>
    rcases g with p | g
    · obtain ⟨c, i, rfl⟩ := supp_pOp _ (prepBlk_injective q l) p x hx
      fin_cases c
      · exact Or.inl ⟨q, i, rfl⟩
      · exact Or.inr ⟨1, i, rfl⟩
      · exact Or.inr ⟨2, i, rfl⟩
    · simp only [gadOp, Op.supp, List.mem_singleton] at hx
      exact Or.inr ⟨0, 0, hx⟩
  | cnot a c h =>
    rcases g with p | ⟨_ | _, i⟩
    · simp only [gadOp, Op.supp, List.mem_singleton] at hx
      exact Or.inr ⟨0, 0, hx⟩
    · simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl ⟨a, i, rfl⟩
      · exact Or.inl ⟨c, i, rfl⟩
    · simp only [gadOp, Op.supp, List.mem_singleton] at hx
      exact Or.inr ⟨0, 0, hx⟩
  | meas q =>
    rcases supp_hOp _ _ (gb_injective l) (fun c h => by simp [gb] at h) g x hx with
      ⟨i, rfl⟩ | ⟨c, i, rfl⟩
    · exact Or.inl ⟨q, i, rfl⟩
    · exact Or.inr ⟨c, i, rfl⟩
  | wait q =>
    rcases g with p | ⟨_ | _, i⟩
    · simp only [gadOp, Op.supp, List.mem_singleton] at hx
      exact Or.inr ⟨0, 0, hx⟩
    · simp only [gadOp, Op.supp, List.mem_singleton] at hx
      exact Or.inl ⟨q, i, hx⟩
    · simp only [gadOp, Op.supp, List.mem_singleton] at hx
      exact Or.inr ⟨0, 0, hx⟩

/-- **The labels of a gadget that are not idle do not act on its idle qubit**, unless the gadget
is that of a measurement. -/
theorem idle_notMem_supp_gadOp (l : L) {op : Op Q} {g : HLoc} (hm : op.kind ≠ .meas)
    (hg : idleLabK op.kind g = false) : idle l ∉ (gadOp (Lk := Lk) l op g).supp := by
  intro hx
  cases op with
  | prep q =>
    rcases g with p | g
    · obtain ⟨c, i, he⟩ := supp_pOp _ (prepBlk_injective q l) p _ hx
      fin_cases c <;> simp_all [idle, prepBlk, gb]
    · simp [idleLabK, Op.kind] at hg
  | cnot a c h =>
    rcases g with p | ⟨_ | _, i⟩
    · simp [idleLabK, Op.kind] at hg
    · simp [gadOp, Op.supp, idle, gb] at hx
    · simp [idleLabK, Op.kind] at hg
  | meas q => exact hm rfl
  | wait q =>
    rcases g with p | ⟨_ | _, i⟩
    · simp [idleLabK, Op.kind] at hg
    · simp [gadOp, Op.supp, idle, gb] at hx
    · simp [idleLabK, Op.kind] at hg

theorem supp_ecOp (q : Q) (k : Lk) (h : Bool) (g : HLoc) :
    ∀ x ∈ (ecOp (L := L) q k h g).supp, (∃ i, x = (Sum.inl q, i)) ∨ ∃ c i, x = (eb k h c, i) :=
  supp_hOp _ _ _ _ g

variable [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The idle sites of `FT(C)`**: the idle labels of the gadgets of the locations of `C`. -/
def IdleSite (s : Site P) : Prop :=
  ∃ l op g, (l, op) ∈ P ∧ s = Sum.inr ⟨l, g⟩ ∧ idleLabK op.kind g = true

/-- **The idle qubits of `FT(C)`**: the idle qubits of the gadgets of the locations of `C` other
than measurements. -/
def IdleQ (x : FQ P) : Prop :=
  ∃ l op, (l, op) ∈ P ∧ op.kind ≠ .meas ∧ x = idle l

variable {P}

/-- The locations of `FT(C)`: the gadget locations and the EC locations. -/
theorem mem_ftProg_cases {x : Site P × Op (FQ P)} (hx : x ∈ ftProg P) :
    (∃ l op g, (l, op) ∈ P ∧ x = (Sum.inr ⟨l, g⟩, gadOp l op g)) ∨
      ∃ (k : Lnk P) (h : Bool) (g : HLoc), x = (Sum.inl (k, (h, g)), ecOp k.val.2 k h g) := by
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
  rw [blockProg, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨y.1, y.2, g, hy, rfl⟩
  · obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hx
    by_cases hl : BitTower.IsLink (skel P) (y.1, q)
    · rw [dite_eq_left hl, ecProg, List.mem_append] at hq
      rcases hq with hq | hq
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hq
        exact Or.inr ⟨_, false, g, rfl⟩
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hq
        exact Or.inr ⟨_, true, g, rfl⟩
    · rw [dite_eq_right hl] at hq
      exact absurd hq List.not_mem_nil

theorem idleSite_gad_iff (hP : (P.map Prod.fst).Nodup) {l : L} {op : Op Q} (hl : (l, op) ∈ P)
    (g : HLoc) : IdleSite P (Sum.inr ⟨l, g⟩) ↔ idleLabK op.kind g = true := by
  constructor
  · rintro ⟨l', op', g', hl', he, hg⟩
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain rfl := eq_of_heq he
    obtain rfl : op' = op := congrArg Prod.snd (List.inj_on_of_nodup_map hP hl' hl rfl)
    exact hg
  · exact fun h => ⟨l, op, g, hl, rfl, h⟩

theorem not_idleSite_ec (k : Lnk P) (a : Bool × HLoc) : ¬ IdleSite P (Sum.inl (k, a)) := by
  rintro ⟨l, op, g, -, he, -⟩
  cases he

/-- **The structure of the idle sites of `FT(C)`**: an idle site is a wait on an idle qubit, and
no other location of `FT(C)` acts on an idle qubit. -/
theorem idle_structure (hP : (P.map Prod.fst).Nodup) {x : Site P × Op (FQ P)}
    (hx : x ∈ ftProg P) :
    (IdleSite P x.1 → ∃ q, IdleQ P q ∧ x.2 = .wait q) ∧
      (¬ IdleSite P x.1 → ∀ q ∈ x.2.supp, ¬ IdleQ P q) := by
  rcases mem_ftProg_cases hx with ⟨l, op, g, hl, rfl⟩ | ⟨k, h, g, rfl⟩
  · refine ⟨fun hi => ?_, fun hi q hq hI => ?_⟩
    · have hg := (idleSite_gad_iff hP hl g).mp hi
      exact ⟨idle l, ⟨l, op, hl, kind_ne_meas_of_idleLabK hg, rfl⟩, gadOp_of_idleLabK hg⟩
    · have hg : idleLabK op.kind g = false := by
        simpa using fun h => hi ((idleSite_gad_iff hP hl g).mpr h)
      obtain ⟨l', op', hl', hm', rfl⟩ := hI
      rcases supp_gadOp l op g _ hq with ⟨a, i, he⟩ | ⟨c, i, he⟩
      · simp [idle, gb] at he
      · simp only [idle, gb, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, -⟩ := he
        obtain rfl : op' = op := congrArg Prod.snd (List.inj_on_of_nodup_map hP hl' hl rfl)
        exact idle_notMem_supp_gadOp _ hm' hg hq
  · refine ⟨fun hi => absurd hi (not_idleSite_ec k (h, g)), fun _ q hq hI => ?_⟩
    obtain ⟨l', op', -, -, rfl⟩ := hI
    rcases supp_ecOp _ _ _ g _ hq with ⟨i, he⟩ | ⟨c, i, he⟩
    · simp [idle, gb] at he
    · simp [idle, gb, eb] at he

/-- **The flags of `FT(C)` vanish at the idle sites.** -/
theorem ftHad_idle (hP : (P.map Prod.fst).Nodup) (had : L → Bool) {s : Site P}
    (hs : IdleSite P s) : ftHad P had s = false := by
  obtain ⟨l, op, g, hl, rfl, hg⟩ := hs
  rw [ftHad_gad, isHAt_of_mem hP had hl]
  cases op <;> rcases g with p | ⟨_ | _, i⟩ <;> simp_all [idleLabK, Op.kind, gadFlag, opWait]

end Idle

/-! ### The idle sites are inert -/

section IdleInert

variable {Out : Type}

/-- **The frame record of `FT(C)` does not see the faults at the idle sites.** -/
theorem frec_sft_idle (C : Circuit Out) {F F' : (sft C).L → Fault}
    (hF : ∀ s, ¬ IdleSite C.prog s → F s = F' s) : (sft C).frec F = (sft C).frec F' := by
  classical
  have h := erP_frun (X := IdleQ C.prog) (sft C).basis (sft C).had (sft C).ph
    (IdleSite C.prog) hF (sft C).prog
    (fun x hx hs => ⟨(idle_structure C.nodup hx).1 hs, ftHad_idle C.nodup _ hs,
      ftHad_idle C.nodup _ hs⟩)
    (fun x hx hs => (idle_structure C.nodup hx).2 hs) 0 0 rfl
  have h2 := congrArg (crec (sft C).basis) h
  exact h2

/-- **The idle sites of `FT(C)` are inert**: faults at the idle sites never change the Born-rule
outcome distribution of `FT(C)`. -/
theorem inert_sft_idle [DecidableEq Out] (C : Circuit Out) :
    (sft C).Inert (IdleSite C.prog) :=
  (sft C).inert_of_frec _ fun _ _ hF => frec_sft_idle C hF

end IdleInert

/-! ### The pruned malignant family and its count -/

section Count

variable {Out : Type}

open scoped Classical in
/-- The fault path `Φ` without its idle sites. -/
noncomputable def dropIdle {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (Φ : Finset (Site P)) : Finset (Site P) :=
  Φ.filter fun s => ¬ IdleSite P s

theorem mem_dropIdle {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    {Φ : Finset (Site P)} {s : Site P} : s ∈ dropIdle P Φ ↔ s ∈ Φ ∧ ¬ IdleSite P s := by
  classical
  unfold dropIdle
  exact mem_filter

open scoped Classical in
/-- The faults `F` with the faults at the idle sites removed. -/
noncomputable def zeroIdle {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (F : Site P → Fault) (s : Site P) : Fault :=
  if IdleSite P s then 0 else F s

theorem zeroIdle_of_not {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (F : Site P → Fault) {s : Site P} (hs : ¬ IdleSite P s) : zeroIdle P F s = F s := by
  classical
  unfold zeroIdle
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]

theorem zeroIdle_eq_zero {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    {F : Site P → Fault} {Φ : Finset (Site P)} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∀ s, s ∉ dropIdle P Φ → zeroIdle P F s = 0 := by
  classical
  intro s hs
  unfold zeroIdle
  split_ifs with hi
  · rfl
  · exact hF s fun h => hs (mem_dropIdle.mpr ⟨h, hi⟩)

open scoped Classical in
/-- **The pruned malignant family of a location `j`**: the refined malignant pairs of
`CSSTower.refinedPairs` without idle sites. -/
noncomputable def prunedPairs (D : CSSTower.Circuit Out) (j : D.L) :
    Finset (Finset (Site D.prog)) :=
  (refinedPairs D j).filter fun S => ∀ s ∈ S, ¬ IdleSite D.prog s

theorem mem_prunedPairs {D : CSSTower.Circuit Out} {j : D.L} {S : Finset (Site D.prog)} :
    S ∈ prunedPairs D j ↔ S ∈ refinedPairs D j ∧ ∀ s ∈ S, ¬ IdleSite D.prog s := by
  classical
  unfold prunedPairs
  exact mem_filter

/-- The qubits of the outputs of the location `j` are the qubits of its operation. -/
theorem mem_supp_of_mem_outs {Q L : Type} [DecidableEq L] {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) {j : L} {op : Op Q} (hj : (j, op) ∈ P) {q : Q}
    (h : q ∈ BitTower.outs (skel P) j) : q ∈ op.supp := by
  obtain ⟨ins, hmem, hq⟩ := BitTower.exists_of_mem_outs h
  obtain ⟨⟨j', op'⟩, hmem', he⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain rfl : op' = op := congrArg Prod.snd (List.inj_on_of_nodup_map hP hmem' hj rfl)
  rwa [Op.hasSupp_toBit] at hq

/-- At most `|supp op|` links enter a location. -/
theorem card_in_le_supp (D : CSSTower.Circuit Out) {j : D.L} {op : Op D.Q}
    (hj : (j, op) ∈ D.prog) :
    #(univ.filter fun k : Lnk D.prog => (wir D.nodup).cons k = j) ≤ op.supp.length := by
  refine (card_le_card_of_injOn (fun k : Lnk D.prog => k.val.2)
    (t := op.supp.toFinset) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)).trans (List.toFinset_card_le _)
  · have hk := (mem_filter.mp hk).2
    rw [BitTower.wiring_cons] at hk
    rw [List.coe_toFinset]
    exact mem_supp_of_mem_outs D.nodup hj
      (BitTower.mem_outs_of_nextUse (CSSTower.nodup_skel_fst D.nodup) (hk ▸ k.nextUse_eq))
  · have hk := (mem_filter.mp hk).2
    have hk' := (mem_filter.mp hk').2
    rw [BitTower.wiring_cons] at hk hk'
    exact BitTower.link_eq_of_cons_eq (CSSTower.nodup_skel_fst D.nodup) h (hk.trans hk'.symm)

/-- At most `|supp op|` links leave a location. -/
theorem card_out_le_supp (D : CSSTower.Circuit Out) {j : D.L} {op : Op D.Q}
    (hj : (j, op) ∈ D.prog) :
    #(univ.filter fun k : Lnk D.prog => (wir D.nodup).prod k = j) ≤ op.supp.length := by
  refine (card_le_card_of_injOn (fun k : Lnk D.prog => k.val.2)
    (t := op.supp.toFinset) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)).trans (List.toFinset_card_le _)
  · have hk := (mem_filter.mp hk).2
    rw [BitTower.wiring_prod] at hk
    rw [List.coe_toFinset]
    exact mem_supp_of_mem_outs D.nodup hj (hk ▸ k.property.1)
  · have hk := (mem_filter.mp hk).2
    have hk' := (mem_filter.mp hk').2
    rw [BitTower.wiring_prod] at hk hk'
    exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)

/-- The arithmetic of the pruned count: a `CNOT` exRec has at most `7 + 180 (a + b)` sites that
are not idle with `a, b ≤ 2`; a one-qubit exRec at most `90 + 180 (a + b)` with `a, b ≤ 1`. -/
theorem pruned_arith {e a b r : ℕ} (he : e ≤ r + 180 * (a + b))
    (h : (r = 7 ∧ a ≤ 2 ∧ b ≤ 2) ∨ (r ≤ 90 ∧ a ≤ 1 ∧ b ≤ 1)) :
    e.choose 2 - b * 16110 ≤ 231681 := by
  have hC := Nat.choose_le_choose 2 he
  rcases h with ⟨rfl, ha, hb⟩ | ⟨hr, ha, hb⟩
  · interval_cases a <;> interval_cases b <;> norm_num [Nat.choose_two_right] at hC ⊢ <;> omega
  · have h450 : r + 180 * (a + b) ≤ 450 := by omega
    have h2 : e.choose 2 ≤ (450 : ℕ).choose 2 := hC.trans (Nat.choose_le_choose 2 h450)
    have h3 : (450 : ℕ).choose 2 = 101025 := by norm_num [Nat.choose_two_right]
    omega

open scoped Classical in
/-- The pairs of sites of one EC gadget, over the links of `K`: `C(180, 2) = 16110` for each. -/
theorem card_biUnion_ecPairs {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (K : Finset (Lnk P)) :
    #(K.biUnion fun k => (ecSites k).powersetCard 2) = #K * 16110 := by
  rw [card_biUnion]
  · rw [sum_congr rfl fun k _ => by rw [card_powersetCard, card_ecSites], sum_const,
      smul_eq_mul]
    norm_num [Nat.choose_two_right]
  · intro k _ k' _ hne
    refine disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨hS1, hc⟩ := mem_powersetCard.mp hS
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, -, ha⟩ := mem_map.mp (hS1 hx)
    obtain ⟨b, -, hb⟩ := mem_map.mp ((mem_powersetCard.mp hS').1 hx)
    exact hne (DagExRec.Site.ec_injective2 (ha.trans hb.symm)).1

open scoped Classical in
/-- **The sites of an exRec that are not idle**: the 180 sites of the EC gadget of each of its
links, and the labels of its gadget that are not idle. -/
theorem card_exRec_not_idle_le (D : CSSTower.Circuit Out) {j' : D.L} {op : Op D.Q}
    (hj : (j', op) ∈ D.prog) :
    #(((wir D.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' fun _ => false).filter
        fun s => ¬ IdleSite D.prog s) ≤
      180 * #(univ.filter fun k : Lnk D.prog =>
        (wir D.nodup).cons k = j' ∨ (wir D.nodup).prod k = j') +
      #(univ.filter fun g : HLoc => idleLabK op.kind g = false) := by
  set W := wir D.nodup
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j' ∨ W.prod k = j'
  set U₁ : Finset (Site D.prog) := (K ×ˢ (univ : Finset (Bool × HLoc))).map
    ⟨fun p => DagExRec.Site.ec p.1 p.2, fun p q h => by
      obtain ⟨h1, h2⟩ := DagExRec.Site.ec_injective2 h
      exact Prod.ext h1 h2⟩
  set U₂ : Finset (Site D.prog) := (univ.filter fun g : HLoc => idleLabK op.kind g = false).map
    ⟨DagExRec.Site.gad (Lk := Lnk D.prog) (Le := Bool × HLoc) (Lg := fun _ => HLoc) j',
      DagExRec.Site.gad_injective j'⟩
  have hE' : ((W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' fun _ => false).filter
      fun s => ¬ IdleSite D.prog s) ⊆ U₁ ∪ U₂ := by
    rintro (⟨k, a⟩ | ⟨j'', a⟩) hx <;> obtain ⟨hx, hi⟩ := mem_filter.mp hx <;>
      rw [DagExRec.Wiring.mem_exRec] at hx
    · rw [show (Sum.inl (k, a) : Site D.prog) = DagExRec.Site.ec k a from rfl,
        DagExRec.Wiring.inExRec_ec] at hx
      exact mem_union_left _ (mem_map.mpr ⟨(k, a), mem_product.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hx.imp_right And.left⟩, mem_univ _⟩, rfl⟩)
    · rw [show (Sum.inr ⟨j'', a⟩ : Site D.prog) = DagExRec.Site.gad j'' a from rfl,
        DagExRec.Wiring.inExRec_gad] at hx
      subst hx
      have ha : idleLabK op.kind a = false := by
        simpa using fun h => hi ((idleSite_gad_iff D.nodup hj a).mpr h)
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)
  have hU₁ : #U₁ = #K * 180 := by
    simp [U₁, card_product]
  refine (card_le_card hE').trans ((card_union_le _ _).trans ?_)
  rw [hU₁, card_map, mul_comm]

/-- **The pruned count**: a location has at most `231681` pruned malignant pairs, against
`295425` refined pairs and `C(810, 2) = 327645` pairs of its exRec. The worst case is a `CNOT`
with two input and two output links: its exRec has `7 + 720` sites that are not idle (the gadget
of a `CNOT` has 83 idle labels), and the `2 C(180, 2)` pairs inside a trailing EC are removed. -/
theorem card_prunedPairs_le (D : CSSTower.Circuit Out) (j : D.L) :
    #(prunedPairs D j) ≤ 231681 := by
  classical
  obtain ⟨⟨j', op⟩, hj, hjj⟩ := List.mem_map.mp (D.complete j)
  simp only at hjj
  subst hjj
  set W := wir D.nodup
  set E := W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j' fun _ => false
  set E' := E.filter fun s => ¬ IdleSite D.prog s
  set Kin := univ.filter fun k : Lnk D.prog => W.cons k = j'
  set Kout := univ.filter fun k : Lnk D.prog => W.prod k = j'
  set K : Finset (Lnk D.prog) := univ.filter fun k => W.cons k = j' ∨ W.prod k = j'
  set R := Kout.biUnion fun k => (ecSites k).powersetCard 2
  have hR : R ⊆ E'.powersetCard 2 := by
    intro S hS
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hS
    obtain ⟨hSk, hc⟩ := mem_powersetCard.mp hS
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, hc⟩
    obtain ⟨a, -, rfl⟩ := mem_map.mp (hSk hx)
    refine mem_filter.mpr ⟨W.mem_exRec.mpr ((W.inExRec_ec _ _ k a).mpr
      (Or.inr ⟨(mem_filter.mp hk).2, rfl⟩)), not_idleSite_ec k a⟩
  have hsub : prunedPairs D j' ⊆ E'.powersetCard 2 \ R := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := mem_prunedPairs.mp hS
    obtain ⟨hS1, hS3⟩ := mem_refinedPairs.mp hS1
    obtain ⟨hSE, hc⟩ := mem_powersetCard.mp hS1
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => mem_filter.mpr ⟨hSE hx, hS2 x hx⟩,
      hc⟩, fun hR' => ?_⟩
    obtain ⟨k, hk, hS⟩ := mem_biUnion.mp hR'
    exact hS3 k (mem_filter.mp hk).2 (mem_powersetCard.mp hS).1
  have hKK : #K ≤ #Kin + #Kout := by
    rw [show K = Kin ∪ Kout by ext k; simp [K, Kin, Kout]]
    exact card_union_le _ _
  have hE'c : #E' ≤ #(univ.filter fun g : HLoc => idleLabK op.kind g = false) +
      180 * (#Kin + #Kout) :=
    (card_exRec_not_idle_le D hj).trans (by rw [add_comm]; gcongr)
  have hcount : #(prunedPairs D j') ≤ (#E').choose 2 - #Kout * 16110 := by
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset hR, card_powersetCard, card_biUnion_ecPairs Kout]
  have ha : #Kin ≤ op.supp.length := card_in_le_supp D hj
  have hb : #Kout ≤ op.supp.length := card_out_le_supp D hj
  have hr := card_not_idleLabK op.kind
  cases op with
  | cnot a c h =>
    exact hcount.trans (pruned_arith (r := 7) (hE'c.trans_eq (by rw [hr]; rfl))
      (Or.inl ⟨rfl, ha.trans_eq rfl, hb.trans_eq rfl⟩))
  | prep q =>
    exact hcount.trans (pruned_arith (r := 76) (hE'c.trans_eq (by rw [hr]; rfl))
      (Or.inr ⟨by norm_num, ha.trans_eq rfl, hb.trans_eq rfl⟩))
  | meas q =>
    exact hcount.trans (pruned_arith (r := 90) (hE'c.trans_eq (by rw [hr]; rfl))
      (Or.inr ⟨le_rfl, ha.trans_eq rfl, hb.trans_eq rfl⟩))
  | wait q =>
    exact hcount.trans (pruned_arith (r := 7) (hE'c.trans_eq (by rw [hr]; rfl))
      (Or.inr ⟨by norm_num, ha.trans_eq rfl, hb.trans_eq rfl⟩))

end Count

/-! ### The pruned level reduction of the Clifford tower -/

section Pruned

variable {Out Out' : Type} [Fintype Out] {D : CSSTower.Circuit Out'}
  {N₁ : NoisyCircuit (Site D.prog) Out} {N₀ : NoisyCircuit D.L Out}

theorem card_two_of_mem_prunedPairs {j : D.L} {S : Finset (Site D.prog)}
    (hS : S ∈ prunedPairs D j) : #S = 2 :=
  (mem_powersetCard.mp (mem_refinedPairs.mp (mem_prunedPairs.mp hS).1).1).2

/-- The enumerator of a level reduction with the pruned family is at most `231681 q ^ 2`. -/
theorem enumerator_pruned_le (R : LevelReduction N₁ N₀) (hR : R.malignant = prunedPairs D)
    (j : D.L) (q : ℝ) : R.enumerator j q ≤ 231681 * q ^ 2 := by
  rw [R.enumerator_eq_card_mul (t := 1) fun S hS => by
    rw [hR] at hS
    exact card_two_of_mem_prunedPairs hS]
  have h : (#(R.malignant j) : ℝ) ≤ 231681 := by
    rw [hR]
    exact_mod_cast card_prunedPairs_le D j
  have hq : 0 ≤ q ^ 2 := sq_nonneg q
  change (#(R.malignant j) : ℝ) * q ^ 2 ≤ _
  gcongr

/-- **Theorem 14.7 with the threshold of eq. (14.61) for a tower of pruned level reductions**:
every rate below the threshold of (14.61) for `M_2 = 231681` is tolerated. -/
theorem toleratesRate_pruned {Loc : ℕ → Type} [∀ k, DecidableEq (Loc k)] [∀ k, Finite (Loc k)]
    {I : Type} [Fintype I] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (R : ∀ k, LevelReduction (N (k + 1)) (N k))
    (hcard : ∀ k L, ∀ S ∈ (R k).malignant L, #S = 2)
    (henum : ∀ k L q, (R k).enumerator L q ≤ 231681 * q ^ 2) {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 231681) 1 2) :
    ToleratesRate I N p :=
  MalignantEnumerator.toleratesRate_of_lt_fixedThreshold N R (ι := Unit)
    (fun _ => pairCountsOf 231681) (fun _ => pairCountsOf_nonneg (by norm_num)) (t := 1) (A := 2)
    le_rfl (fun k L S hS => (hcard k L S hS).ge)
    (fun k L => ⟨(), fun q _ => by
      rw [poly_pairCountsOf]
      exact henum k L q⟩)
    hp0 fun _ => hp

end Pruned

section CliffordPruned

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Level reduction for Clifford circuits with the pruned malignant family** (Gottesman,
Lemma 14.5, Theorem 14.6 and Definition 14.7): the faults at the idle sites of `FT(D')` are
dropped, which changes no Born-rule outcome distribution (`STower.inert_sft_idle`); the bad
locations are those of Procedure 14.1 for the remaining faults, and the malignant sets are the
pairs of `STower.prunedPairs` (at most `231681` per location). -/
noncomputable def levelReductionSP (D : Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog) :
    LevelReduction (snoisy (sft D.fixC)) (snoisy D) where
  bad Φ := badX D.fixC.nodup (dropIdle D.fixC.prog Φ)
  malignant := prunedPairs D.fixC.toHCircuit.toCircuit
  sim {Φ} F := by
    obtain ⟨r', hr'⟩ := (levelReductionS D hD).sim (Φ := dropIdle D.fixC.prog Φ)
      ⟨zeroIdle D.fixC.prog F.val, zeroIdle_eq_zero F.property⟩
    refine ⟨r', hr'.trans ?_⟩
    change (sft D.fixC).bornLaw (zeroIdle D.fixC.prog F.val) = (sft D.fixC).bornLaw F.val
    exact inert_sft_idle D.fixC _ _ fun s hs => zeroIdle_of_not F.val hs
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := exists_disjoint_witness_refined D.fixC.toHCircuit.toCircuit
      (dropIdle D.fixC.prog Φ)
    exact ⟨g, fun j hj => ⟨mem_prunedPairs.mpr ⟨(hg j hj).1,
      fun s hs => (mem_dropIdle.mp ((hg j hj).2 hs)).2⟩,
      fun s hs => (mem_dropIdle.mp ((hg j hj).2 hs)).1⟩, hd⟩

/-- **Every level of the Clifford tower reduces the rate `q` to `231681 q ^ 2`.** -/
theorem towerS_levelReduces_pruned (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ)
    (q : ℝ) : LevelReduces I (snoisy (towerS C (k + 1))) (snoisy (towerS C k)) q
      (231681 * q ^ 2) :=
  (levelReductionSP (towerS C k) (prepFirstH_towerS C hC k)).levelReduces fun L =>
    enumerator_pruned_le (D := (towerS C k).fixC.toHCircuit.toCircuit) _ rfl L q

/-- **The Clifford tower with the pruned count** (Gottesman, Theorem 14.7, `M_2 ≤ 231681`): for
`0 ≤ p ≤ 1 / 231681` and every adversarial local stochastic Pauli noise of rate at most `p` on the
level `l`, the Born-rule outcome distribution is within `T (231681 p) ^ (2 ^ l) / 231681` of the
ideal one. -/
theorem towerS_born_statDist_le_pruned (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 231681) (l : ℕ) (ν : AdvNoise (snoisy (towerS C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (snoisy C).ideal ≤ Fintype.card C.L * ((231681 * p) ^ (2 ^ l) / 231681) :=
  statDist_out_ideal_le_of_levelReduces_sq (Loc := fun k => (towerS C k).L)
    (fun k => snoisy (towerS C k)) (by norm_num) hp0 hp
    (fun k q _ _ => towerS_levelReduces_pruned C hC k q) l ν hν

/-- **Theorem 14.7 with the threshold of eq. (14.61) for the Clifford tower, pruned counts.** -/
theorem towerS_born_toleratesRate_pruned (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p : ℝ} (hp0 : 0 < p)
    (hp : p < MalignantEnumerator.fixedThreshold (pairCountsOf 231681) 1 2) :
    ToleratesRate (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k)) p :=
  toleratesRate_pruned (Loc := fun k => (towerS C k).L) (fun k => snoisy (towerS C k))
    (fun k => levelReductionSP (towerS C k) (prepFirstH_towerS C hC k))
    (fun k _ _ hS => card_two_of_mem_prunedPairs (D := (towerS C k).fixC.toHCircuit.toCircuit) hS)
    (fun k L q => enumerator_pruned_le (D := (towerS C k).fixC.toHCircuit.toCircuit) _ rfl L q)
    hp0 hp

/-- **The pruned threshold of the Clifford tower**: every `0 < p < 1 / 231681` is tolerated. -/
theorem towerS_born_toleratesRate_of_lt_pruned (C : Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 231681) :
    ToleratesRate (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k)) p :=
  towerS_born_toleratesRate_pruned C hC hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **The box around the noiseless point inside the threshold region of the Clifford tower**:
every nonnegative profile with all rates below `1 / 231681`. -/
theorem box_subset_thresholdRegion_towerS (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) :
    {r : LocKind → ℝ | 0 ≤ r ∧ ∀ κ, r κ < 1 / 231681} ⊆
      thresholdRegion (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k))
        (fun k => (towerS C k).skindAt) := by
  intro r hr
  have : Nonempty LocKind := ⟨.prep⟩
  obtain ⟨κ₀, hκ₀⟩ := Finite.exists_max r
  have hp0 : 0 < max (r κ₀) (1 / 600000) := lt_max_of_lt_right (by norm_num)
  have hp : max (r κ₀) (1 / 600000) < 1 / 231681 := max_lt (hr.2 κ₀) (by norm_num)
  exact ⟨hr.1, ToleratesRate.toleratesProfile
    (towerS_born_toleratesRate_of_lt_pruned C hC hp0 hp)
    fun κ => (hκ₀ κ).trans (le_max_left _ _)⟩

/-- **Theorem 10.4 with its overhead for the Clifford tower, pruned constant**: for
`0 < p < 1 / 231681` and `ε > 0`, some level is `ε`-accurate under every adversarial local
stochastic Pauli noise of rate `p` and has at most `450 x ^ 9 T` locations,
`x = max 1 (log (T / (231681 ε)) / log (1 / (231681 p)))`. -/
theorem towerS_born_exists_level_card_le_pow_nine_pruned (C : Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 231681) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (snoisy (towerS C l)) I, (∀ L, ν.rate L ≤ p) →
        statDist ν.out (snoisy C).ideal ≤ ε) ∧
      (Fintype.card (towerS C l).L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card C.L / (231681 * ε)) / Real.log (1 / (231681 * p))) ^ 9 *
          Fintype.card C.L :=
  exists_level_statDist_le_and_card_le_pow_nine (Loc := fun k => (towerS C k).L)
    (fun k => snoisy (towerS C k)) (by norm_num) hp0 hp
    (fun k q _ _ => towerS_levelReduces_pruned C hC k q)
    (fun k => card_sft_le ((towerS C k).fixC)) hε

end CliffordPruned

end STower

/-! ### The pruned level reduction of the adaptive tower -/

namespace ATower

open CSSTower HTower STower

variable {Out : Type} {A : ACircuit Out} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Level reduction with feed-forward and the pruned malignant family**: for every logical
record the faults at the idle sites are dropped, which changes no slice. -/
noncomputable def levelReductionAP (lv : Level A) (hg : Good A lv) :
    LevelReduction (anoisy lv.next hg.next) (anoisy lv hg) where
  bad Φ := badX lv.B.fixC.nodup (dropIdle lv.B.fixC.prog Φ)
  malignant := prunedPairs lv.B.fixC.toHCircuit.toCircuit
  sim {Φ} G := by
    let G' : (A.C.L → Bool) → lv.next.B.L → Fault := fun κ => zeroIdle lv.B.fixC.prog (G.val κ)
    have hlaw : lv.next.lawG G' = lv.next.lawG G.val := by
      funext x
      unfold Level.lawG
      refine sum_congr rfl fun κ _ => ?_
      have e : (sft (lv.slice κ).fixC).bornLaw (zeroIdle lv.B.fixC.prog (G.val κ)) =
          (sft (lv.slice κ).fixC).bornLaw (G.val κ) :=
        inert_sft_idle (lv.slice κ).fixC _ _ fun s hs => zeroIdle_of_not (G.val κ) hs
      exact congrArg (fun t => if A.C.readout κ = x then t κ else 0) e
    obtain ⟨r', hr'⟩ := (levelReductionA lv hg).sim (Φ := dropIdle lv.B.fixC.prog Φ)
      ⟨G', fun κ => zeroIdle_eq_zero (G.property.1 κ), by
        rw [hlaw]
        exact G.property.2⟩
    refine ⟨r', hr'.trans ?_⟩
    change lv.next.lawG G' = lv.next.lawG G.val
    exact hlaw
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := exists_disjoint_witness_refined lv.B.fixC.toHCircuit.toCircuit
      (dropIdle lv.B.fixC.prog Φ)
    exact ⟨g, fun j hj => ⟨mem_prunedPairs.mpr ⟨(hg j hj).1,
      fun s hs => (mem_dropIdle.mp ((hg j hj).2 hs)).2⟩,
      fun s hs => (mem_dropIdle.mp ((hg j hj).2 hs)).1⟩, hd⟩

/-- **Every level of the adaptive tower reduces the rate `q` to `231681 q ^ 2`.** -/
theorem adaptive_levelReduces_pruned (k : ℕ) (q : ℝ) :
    LevelReduces I (anoisy (level A (k + 1)) (good_level (k + 1)))
      (anoisy (level A k) (good_level k)) q (231681 * q ^ 2) :=
  (levelReductionAP (level A k) (good_level k)).levelReduces fun L =>
    enumerator_pruned_le (D := (level A k).B.fixC.toHCircuit.toCircuit) _ rfl L q

/-- **The adaptive tower with the pruned count**: for `0 ≤ p ≤ 1 / 231681`, the outcome
distribution of the level `l` is within `|L| (231681 p) ^ (2 ^ l) / 231681` of the adaptive Born
law. -/
theorem adaptive_statDist_le_pruned {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 231681) (l : ℕ)
    (ν : AdvNoise (anoisy (level A l) (good_level l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out A.bornLaw ≤ Fintype.card A.C.L * ((231681 * p) ^ (2 ^ l) / 231681) := by
  rw [← anoisy_level_zero_ideal]
  exact statDist_out_ideal_le_of_levelReduces_sq (Loc := fun k => (level A k).B.L)
    (fun k => anoisy (level A k) (good_level k)) (by norm_num) hp0 hp
    (fun k q _ _ => adaptive_levelReduces_pruned k q) l ν hν

/-- **The pruned threshold of the adaptive tower**: every `0 < p < 1 / 231681` is tolerated. -/
theorem adaptive_toleratesRate_of_lt_pruned {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 231681) :
    ToleratesRate (Loc := fun k => (level A k).B.L) I
      (fun k => anoisy (level A k) (good_level k)) p :=
  toleratesRate_pruned (Loc := fun k => (level A k).B.L)
    (fun k => anoisy (level A k) (good_level k))
    (fun k => levelReductionAP (level A k) (good_level k))
    (fun k _ _ hS => card_two_of_mem_prunedPairs (D := (level A k).B.fixC.toHCircuit.toCircuit) hS)
    (fun k L q => enumerator_pruned_le (D := (level A k).B.fixC.toHCircuit.toCircuit) _ rfl L q)
    hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **Theorem 10.4 with its overhead for the adaptive tower, pruned constant.** -/
theorem adaptive_exists_level_card_le_pow_nine_pruned {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 231681) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (anoisy (level A l) (good_level l)) I, (∀ L, ν.rate L ≤ p) →
        statDist ν.out A.bornLaw ≤ ε) ∧
      (Fintype.card (level A l).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card A.C.L / (231681 * ε)) / Real.log (1 / (231681 * p))) ^ 9 *
          Fintype.card A.C.L := by
  obtain ⟨l, h1, h2⟩ := exists_level_statDist_le_and_card_le_pow_nine
    (Loc := fun k => (level A k).B.L) (I := I) (fun k => anoisy (level A k) (good_level k))
    (by norm_num) hp0 hp (fun k q _ _ => adaptive_levelReduces_pruned k q)
    (fun k => card_sft_le ((level A k).B.fixC)) hε
  refine ⟨l, fun ν hν => ?_, h2⟩
  rw [← anoisy_level_zero_ideal]
  exact h1 ν hν

end ATower

/-! ### The pruned level reduction of the magic tower -/

namespace MTower

open CSSTower HTower STower ATower

/-- **The idle sites of `FT(C)` are inert on every input**: faults at the idle sites never change
the Born-rule outcome distribution of `FT(C)` on the input `ρ`. -/
theorem bornLawI_sft_idle {Out : Type} [DecidableEq Out] (C : STower.Circuit Out)
    (ρ : Matrix ((sft C).Q → F2) ((sft C).Q → F2) ℂ) {F F' : (sft C).L → Fault}
    (hF : ∀ s, ¬ IdleSite C.prog s → F s = F' s) :
    bornLawI (sft C) ρ F = bornLawI (sft C) ρ F' := by
  funext x
  rw [bornLawI_eq, bornLawI_eq, recDistI_shift, recDistI_shift (F := F'), frec_sft_idle C hF]

variable {Out : Type} {A : FCircuit Out} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]
  {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}

/-- **Level reduction on encoded inputs with the pruned malignant family.** -/
noncomputable def ilevelReductionP (lv : ILevel A) (hg : IGood A lv) :
    LevelReduction (anoisyI lv.next hg.next) (anoisyI lv hg) where
  bad Φ := badX lv.B.nodup (dropIdle lv.B.prog Φ)
  malignant := prunedPairs lv.B.toHCircuit.toCircuit
  sim {Φ} G := by
    let G' : (A.C.L → Bool) → lv.next.B.L → Fault := fun κ => zeroIdle lv.B.prog (G.val κ)
    have hlaw : lv.next.lawG G' = lv.next.lawG G.val := by
      funext x
      unfold ILevel.lawG
      refine sum_congr rfl fun κ _ => ?_
      have e : bornLawI (sft (lv.slice κ)) lv.next.inp (zeroIdle lv.B.prog (G.val κ)) =
          bornLawI (sft (lv.slice κ)) lv.next.inp (G.val κ) :=
        bornLawI_sft_idle (lv.slice κ) _ fun s hs => zeroIdle_of_not (G.val κ) hs
      exact congrArg (fun t => if A.C.readout κ = x then t κ else 0) e
    obtain ⟨r', hr'⟩ := (ilevelReduction lv hg).sim (Φ := dropIdle lv.B.prog Φ)
      ⟨G', fun κ => zeroIdle_eq_zero (G.property.1 κ), by
        rw [hlaw]
        exact G.property.2⟩
    refine ⟨r', hr'.trans ?_⟩
    change lv.next.lawG G' = lv.next.lawG G.val
    exact hlaw
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hd⟩ := exists_disjoint_witness_refined lv.B.toHCircuit.toCircuit
      (dropIdle lv.B.prog Φ)
    exact ⟨g, fun j hj => ⟨mem_prunedPairs.mpr ⟨(hg j hj).1,
      fun s hs => (mem_dropIdle.mp ((hg j hj).2 hs)).2⟩,
      fun s hs => (mem_dropIdle.mp ((hg j hj).2 hs)).1⟩, hd⟩

/-- **Every level of the magic tower reduces the rate `q` to `231681 q ^ 2`.** -/
theorem magic_levelReduces_pruned (hρ : IsDensity ρ) (k : ℕ) (q : ℝ) :
    LevelReduces I (anoisyI (ilevel A ρ (k + 1)) (igood_level hρ (k + 1)))
      (anoisyI (ilevel A ρ k) (igood_level hρ k)) q (231681 * q ^ 2) :=
  (ilevelReductionP (ilevel A ρ k) (igood_level hρ k)).levelReduces fun L =>
    enumerator_pruned_le (D := (ilevel A ρ k).B.toHCircuit.toCircuit) _ rfl L q

/-- **The magic tower with the pruned count**: for `0 ≤ p ≤ 1 / 231681`, the outcome
distribution of the level `l` on the input encoded `l` times is within
`|L| (231681 p) ^ (2 ^ l) / 231681` of the adaptive Born law of the circuit on its input. -/
theorem magic_statDist_le_pruned (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 231681)
    (l : ℕ) (ν : AdvNoise (anoisyI (ilevel A ρ l) (igood_level hρ l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (A.adaptLaw ρ) ≤ Fintype.card A.C.L * ((231681 * p) ^ (2 ^ l) / 231681) := by
  rw [← anoisyI_level_zero_ideal hρ]
  exact statDist_out_ideal_le_of_levelReduces_sq (Loc := fun k => (ilevel A ρ k).B.L)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) (by norm_num) hp0 hp
    (fun k q _ _ => magic_levelReduces_pruned hρ k q) l ν hν

/-- **The pruned threshold of the magic tower**: every `0 < p < 1 / 231681` is tolerated. -/
theorem magic_toleratesRate_of_lt_pruned (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 231681) :
    ToleratesRate (Loc := fun k => (ilevel A ρ k).B.L) I
      (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k)) p :=
  toleratesRate_pruned (Loc := fun k => (ilevel A ρ k).B.L)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (fun k => ilevelReductionP (ilevel A ρ k) (igood_level hρ k))
    (fun k _ _ hS => card_two_of_mem_prunedPairs (D := (ilevel A ρ k).B.toHCircuit.toCircuit) hS)
    (fun k L q => enumerator_pruned_le (D := (ilevel A ρ k).B.toHCircuit.toCircuit) _ rfl L q)
    hp0 (by rwa [fixedThreshold_pairCountsOf (by norm_num)])

/-- **Theorem 10.4 with its overhead for the magic tower, pruned constant.** -/
theorem magic_exists_level_card_le_pow_nine_pruned (hρ : IsDensity ρ) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 231681) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (anoisyI (ilevel A ρ l) (igood_level hρ l)) I,
        (∀ L, ν.rate L ≤ p) → statDist ν.out (A.adaptLaw ρ) ≤ ε) ∧
      (Fintype.card (ilevel A ρ l).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Fintype.card A.C.L / (231681 * ε)) / Real.log (1 / (231681 * p))) ^ 9 *
          Fintype.card A.C.L := by
  obtain ⟨l, h1, h2⟩ := exists_level_statDist_le_and_card_le_pow_nine
    (Loc := fun k => (ilevel A ρ k).B.L) (I := I)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (by norm_num) hp0 hp (fun k q _ _ => magic_levelReduces_pruned hρ k q)
    (fun k => card_sft_le (ilevel A ρ k).B) hε
  refine ⟨l, fun ν hν => ?_, h2⟩
  rw [← anoisyI_level_zero_ideal hρ]
  exact h1 ν hν

end MTower
