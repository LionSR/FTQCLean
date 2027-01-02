/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileBase
import FTQCLean.FT.ExRec.Hilbert.Memory.Reorder

/-!
# A level compiled from gadgets: the rectangles in sequence

The locations of a compiled level run segment by segment; for a truncation `Bd` the EC gadgets of
the links entering a location of `Bd` are moved from the segment of their producer to the
rectangle of their consumer (Gottesman, Definition 14.3). The moved locations act on the block of
their link, which nothing touches in between, and are independent through the memory of what
they pass, so the state of a realization after all the locations is the composition of its
rectangles in the order of the locations of the simulated circuit.

## Main definitions

* `Compile.rectKey`, `Compile.RectBefore`: the place of a location of the compiled circuit in the
  sequence of the rectangles of a truncation, and the order in which the rectangles list the
  locations.

## Main statements

* `CMCircuit.ViewRealization.listComp_loc_eq_uni`: the locations of a list compose to the
  instrument of the paths through the list.
* `CMCircuit.ViewLocalRealization.commute_loc_step`: locations on disjoint systems, independent
  through the memory, commute.
* `SegLevel.perm_rectList`: the rectangles partition the locations of the compiled circuit.
* `SegLevel.state_eq_listComp_rect`: the final state is the composition of the rectangles.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, Procedure 14.1, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  {C : CMCircuit n L M Out}

/-- **The locations of a list compose to the instrument of its paths.** -/
theorem ViewRealization.listComp_loc_eq_uni {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (n + 2))} (r : C.ViewRealization R F) (l : List (Fin (n + 2))) :
    listComp (fun y => (r.loc y).step) l = (CKFam.uni (r.PIdx l) (r.pOp l) (r.pNxt l)).step := by
  induction l with
  | nil =>
    funext ρ
    exact (CKFam.step_one ρ).symm
  | cons x l ih =>
    funext ρ m'
    rw [listComp_cons, ih, Function.comp_apply, ← CKFam.step_comp]
    simp only [CKFam.step]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact Fintype.sum_equiv (Equiv.sigmaEquivProd _ _) _ _ fun _ => rfl

end CMCircuit

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M] {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B}

/-- **Two locations on disjoint systems, independent through the memory, commute** in every
realization with block-local faults seeing the selected gate. -/
theorem ViewLocalRealization.commute_loc_step {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))} (r : C.ViewLocalRealization blk Eb F) {x y : Fin (n + 2)}
    (hm : C.MemIndep x y) (hd : Disjoint (blk x) (blk y)) :
    Function.Commute (r.toViewRealization.loc x).step (r.toViewRealization.loc y).step := by
  refine CKFam.commute_step_uni (I := r.I x) (J := r.I y)
    (opF := fun m => r.op x (C.gate x m))
    (nxtF := fun m k => C.upd x m (r.outc x (C.gate x m) k))
    (opG := fun m => r.op y (C.gate y m))
    (nxtG := fun m k => C.upd y m (r.outc y (C.gate y m) k))
    (fun m b => ?_) (fun m a => ?_) (fun m a b => ?_) fun m a b => ?_
  · exact congrArg (r.op x) ((hm m).2.1 _)
  · exact congrArg (r.op y) ((hm m).1 _)
  · simp only [(hm m).1, (hm m).2.1]
    exact ((hm m).2.2 _ _).symm
  · exact HilbertMB.AdaptiveCM.isBlockLocal_commute (r.loc_local y m b) (r.loc_local x m a)
      hd.symm

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace Compile

section RectKey

variable {n n' : ℕ} {B Lk Le Lg : Type} (e : Fin (n' + 2) → Site n Lk Le Lg)
  (Λ : Layout n B Lk) (Bd : Finset (Fin (n + 2)))

/-- **The place of a location of the compiled circuit in the sequence of the rectangles** of the
truncation `Bd`: `3 j` for an EC location moved into the rectangle of `j`, `3 j + 1` for a
location of the gadget of `j`, and `3 j + 2` for an EC location kept in the rectangle of `j`. -/
def rectKey (x : Fin (n' + 2)) : ℕ :=
  match e x with
  | Sum.inl (k, _) =>
    if Λ.W.cons k ∈ Bd then 3 * (Λ.W.cons k).val else 3 * (Λ.W.prod k).val + 2
  | Sum.inr ⟨j, _⟩ => 3 * j.val + 1

variable {e Λ Bd}

/-- Every location of the compiled circuit is an EC location or a gadget location. -/
theorem exists_ec_or_gad (x : Fin (n' + 2)) :
    (∃ k a, e x = DagExRec.Site.ec k a) ∨
      ∃ j a, e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a := by
  obtain ⟨⟨k, a⟩ | ⟨j, a⟩, h⟩ : ∃ s, e x = s := ⟨_, rfl⟩
  · exact Or.inl ⟨k, a, h⟩
  · exact Or.inr ⟨j, a, h⟩

/-- The place of a location of the EC gadget of the link `k`: `3` times its consumer when the
consumer is in `Bd`, `3` times its producer plus `2` otherwise. -/
theorem rectKey_of_ec {x : Fin (n' + 2)} {k : Lk} {a : Le} (h : e x = DagExRec.Site.ec k a) :
    rectKey e Λ Bd x =
      if Λ.W.cons k ∈ Bd then 3 * (Λ.W.cons k).val else 3 * (Λ.W.prod k).val + 2 := by
  unfold rectKey
  rw [h]
  rfl

/-- The place of a location of the gadget of `j` is `3 j + 1`. -/
theorem rectKey_of_gad {x : Fin (n' + 2)} {j : Fin (n + 2)} {a : Lg}
    (h : e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a) : rectKey e Λ Bd x = 3 * j.val + 1 := by
  unfold rectKey
  rw [h]
  rfl

/-- A location of the EC gadget of the link `k` runs in the segment of its producer. -/
theorem segOf_of_ec {x : Fin (n' + 2)} {k : Lk} {a : Le} (h : e x = DagExRec.Site.ec k a) :
    segOf e Λ x = Λ.W.prod k := by
  unfold segOf
  rw [h]
  rfl

/-- A location of the gadget of `j` runs in the segment of `j`. -/
theorem segOf_of_gad {x : Fin (n' + 2)} {j : Fin (n + 2)} {a : Lg}
    (h : e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a) : segOf e Λ x = j := by
  unfold segOf
  rw [h]
  rfl

/-- The place of a location in the sequence of the rectangles is less than `3 (n + 2)`. -/
theorem rectKey_lt (x : Fin (n' + 2)) : rectKey e Λ Bd x < 3 * (n + 2) := by
  rcases exists_ec_or_gad (e := e) x with ⟨k, a, h⟩ | ⟨j, a, h⟩
  · have h1 := (Λ.W.cons k).isLt
    have h2 := (Λ.W.prod k).isLt
    rw [rectKey_of_ec h]
    split_ifs <;> omega
  · have := j.isLt
    rw [rectKey_of_gad h]
    omega

/-- An EC location of the link `k` belongs to the EC gadget of `k'` exactly when `k = k'`. -/
theorem isEC_iff_of_ec {x : Fin (n' + 2)} {k k' : Lk} {a : Le}
    (h : e x = DagExRec.Site.ec k a) : IsEC e x k' ↔ k = k' := by
  simp [IsEC, h, DagExRec.Site.ec]

/-- A gadget location belongs to no EC gadget. -/
theorem not_isEC_of_gad {x : Fin (n' + 2)} {j : Fin (n + 2)} {a : Lg} {k : Lk}
    (h : e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a) : ¬ IsEC e x k := by
  simp [IsEC, h, DagExRec.Site.ec, DagExRec.Site.gad]

/-- A location of the gadget of `j` belongs to the gadget of `j'` exactly when `j = j'`. -/
theorem isGad_iff_of_gad [Fintype Lg] {x : Fin (n' + 2)} {j j' : Fin (n + 2)} {a : Lg}
    (h : e x = DagExRec.Site.gad (Lg := fun _ => Lg) j a) : IsGad e x j' ↔ j = j' := by
  simp [IsGad, h, DagExRec.Site.gad]

/-- An EC location belongs to no gadget of a location. -/
theorem not_isGad_of_ec [Fintype Lg] {x : Fin (n' + 2)} {k : Lk} {a : Le} {j : Fin (n + 2)}
    (h : e x = DagExRec.Site.ec k a) : ¬ IsGad e x j := by
  simp [IsGad, h, DagExRec.Site.ec, DagExRec.Site.gad]

variable [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [DecidableEq Lg]

/-- The EC locations moved into the rectangle of `j` are those of place `3 j`. -/
theorem mem_movedList_iff {x : Fin (n' + 2)} {j : Fin (n + 2)} :
    x ∈ movedList e Λ Bd j ↔ rectKey e Λ Bd x = 3 * j.val := by
  rw [movedList, List.mem_filter, decide_eq_true_eq]
  rcases exists_ec_or_gad (e := e) x with ⟨k, a, h⟩ | ⟨j', a, h⟩
  · simp only [isEC_iff_of_ec h, exists_eq_left', List.mem_finRange, true_and, rectKey_of_ec h]
    split_ifs with hc
    · refine ⟨fun h' => by rw [h'.2], fun h' => ?_⟩
      have hj : Λ.W.cons k = j := Fin.ext (by omega)
      exact ⟨hj ▸ hc, hj⟩
    · exact iff_of_false (fun h' => hc (h'.2 ▸ h'.1)) (by omega)
  · simp only [not_isEC_of_gad h, false_and, exists_false, and_false, rectKey_of_gad h]
    exact iff_of_false not_false (by omega)

omit [Fintype Lk] [Fintype Le] in
variable (Λ Bd) in
/-- The locations of the gadget of `j` are those of place `3 j + 1`. -/
theorem mem_gadList_iff [Fintype Lg] {x : Fin (n' + 2)} {j : Fin (n + 2)} :
    x ∈ gadList e j ↔ rectKey e Λ Bd x = 3 * j.val + 1 := by
  rw [gadList, List.mem_filter, decide_eq_true_eq]
  rcases exists_ec_or_gad (e := e) x with ⟨k, a, h⟩ | ⟨j', a, h⟩
  · simp only [not_isGad_of_ec h, and_false, rectKey_of_ec h]
    split_ifs <;> exact iff_of_false not_false (by omega)
  · simp only [isGad_iff_of_gad h, List.mem_finRange, true_and, rectKey_of_gad h, Fin.ext_iff]
    omega

/-- The EC locations kept in the rectangle of `j` are those of place `3 j + 2`. -/
theorem mem_keptList_iff {x : Fin (n' + 2)} {j : Fin (n + 2)} :
    x ∈ keptList e Λ Bd j ↔ rectKey e Λ Bd x = 3 * j.val + 2 := by
  rw [keptList, List.mem_filter, decide_eq_true_eq]
  rcases exists_ec_or_gad (e := e) x with ⟨k, a, h⟩ | ⟨j', a, h⟩
  · simp only [isEC_iff_of_ec h, exists_eq_left', List.mem_finRange, true_and, rectKey_of_ec h]
    split_ifs with hc
    · exact iff_of_false (fun h' => h'.2 hc) (by omega)
    · simp only [hc, not_false_eq_true, and_true, Fin.ext_iff]
      omega
  · simp only [not_isEC_of_gad h, false_and, exists_false, and_false, rectKey_of_gad h]
    exact iff_of_false not_false (by omega)

/-- **The rectangle of `j` consists of the locations of places `3 j`, `3 j + 1`, `3 j + 2`.** -/
theorem mem_rectList_iff [Fintype Lg] {x : Fin (n' + 2)} {j : Fin (n + 2)} :
    x ∈ rectList e Λ Bd j ↔ rectKey e Λ Bd x / 3 = j.val := by
  rw [rectList, List.mem_append, List.mem_append, mem_movedList_iff, mem_gadList_iff Λ Bd,
    mem_keptList_iff]
  omega

variable (e Λ Bd) in
/-- The relation in which the locations of the rectangles of a truncation are listed: by place,
then in time order. -/
def RectBefore (a b : Fin (n' + 2)) : Prop :=
  rectKey e Λ Bd a < rectKey e Λ Bd b ∨ (rectKey e Λ Bd a = rectKey e Λ Bd b ∧ a < b)

/-- **The rectangles of a truncation list the locations by place, then in time order.** -/
theorem pairwise_flatMap_rectList [Fintype Lg] :
    ((List.finRange (n + 2)).flatMap (rectList e Λ Bd)).Pairwise (RectBefore e Λ Bd) := by
  have hf : ∀ (l : List (Fin (n' + 2))) (c : ℕ), (∀ x ∈ l, rectKey e Λ Bd x = c) →
      l.Sublist (List.finRange (n' + 2)) → l.Pairwise (RectBefore e Λ Bd) := fun l c hl hs =>
    ((List.pairwise_lt_finRange _).sublist hs).imp_of_mem fun ha hb hab =>
      Or.inr ⟨(hl _ ha).trans (hl _ hb).symm, hab⟩
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_, (List.pairwise_lt_finRange _).imp fun {j j'} hjj' x hx y hy => ?_⟩
  · rw [rectList, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hf _ (3 * j.val) (fun x hx => mem_movedList_iff.1 hx) List.filter_sublist,
      hf _ (3 * j.val + 1) (fun x hx => (mem_gadList_iff Λ Bd).1 hx) List.filter_sublist,
      fun x hx y hy => Or.inl ?_⟩,
      hf _ (3 * j.val + 2) (fun x hx => mem_keptList_iff.1 hx) List.filter_sublist,
      fun x hx y hy => Or.inl ?_⟩
    · rw [mem_movedList_iff.1 hx, (mem_gadList_iff Λ Bd).1 hy]
      omega
    · rw [mem_keptList_iff.1 hy]
      rcases List.mem_append.1 hx with hx | hx
      · rw [mem_movedList_iff.1 hx]
        omega
      · rw [(mem_gadList_iff Λ Bd).1 hx]
        omega
  · have h1 := mem_rectList_iff.1 hx
    have h2 := mem_rectList_iff.1 hy
    have h3 : j.val < j'.val := hjj'
    left
    omega

end RectKey

end Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

omit [Fintype M'] [DecidableEq M'] in
/-- **The rectangles of a truncation partition the locations of the compiled circuit.** -/
theorem perm_rectList (Bd : Finset (Fin (n + 2))) :
    ((List.finRange (n + 2)).flatMap (rectList H.e Λ Bd)).Perm (List.finRange (n' + 2)) := by
  refine (List.perm_ext_iff_of_nodup (pairwise_flatMap_rectList.imp fun {a b} h hab => ?_)
    (List.nodup_finRange _)).2 fun x => ?_
  · subst hab
    rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, mem_rectList_iff, iff_true]
    have := rectKey_lt (e := H.e) (Λ := Λ) (Bd := Bd) x
    exact ⟨⟨rectKey H.e Λ Bd x / 3, by omega⟩, rfl⟩

omit [Fintype M'] [DecidableEq M'] in
/-- A location of the compiled circuit acts on blocks of the location of its segment. -/
theorem fb_subset_blk_segOf (x : Fin (n' + 2)) : H.fb x ⊆ Λ.blk (segOf H.e Λ x) := by
  rcases exists_ec_or_gad (e := H.e) x with ⟨k, a, h⟩ | ⟨j, a, h⟩
  · rw [H.fb_ec x k ⟨a, h⟩, Finset.singleton_subset_iff, segOf_of_ec h]
    exact Λ.lblk_prod k
  · rw [segOf_of_gad h]
    exact H.fb_gad x j ⟨a, h⟩

omit [Fintype M'] [DecidableEq M'] in
/-- **The block of a link is not touched before its consumer** by the later locations outside its
EC gadget. -/
theorem lblk_notMem_fb {a b : Fin (n' + 2)} {k : Lk} (ha : IsEC H.e a k) (hab : a < b)
    (hb : ¬ IsEC H.e b k) (hlt : segOf H.e Λ b < Λ.W.cons k) : Λ.lblk k ∉ H.fb b := by
  obtain ⟨a', h⟩ := ha
  have hs := H.seg_mono a b hab.le
  rw [segOf_of_ec h] at hs
  rcases eq_or_lt_of_le hs with hs | hs
  · exact H.ec_last a b k ⟨a', h⟩ hab hs.symm hb
  · exact fun hm => Λ.lblk_between k _ hs hlt (H.fb_subset_blk_segOf b hm)

omit [Fintype M'] [DecidableEq M'] in
/-- **An inversion of the rectangles is an EC location of a link and a later location outside its
EC gadget**, in a segment before the consumer of the link. -/
theorem exists_isEC_of_rectKey_lt (Bd : Finset (Fin (n + 2))) {a b : Fin (n' + 2)}
    (hab : a < b) (hk : rectKey H.e Λ Bd b < rectKey H.e Λ Bd a) :
    ∃ k, IsEC H.e a k ∧ ¬ IsEC H.e b k ∧ segOf H.e Λ b < Λ.W.cons k := by
  have hs : (segOf H.e Λ a).val ≤ (segOf H.e Λ b).val := H.seg_mono a b hab.le
  rcases exists_ec_or_gad (e := H.e) a with ⟨k, a', ha⟩ | ⟨ja, a', ha⟩ <;>
    rcases exists_ec_or_gad (e := H.e) b with ⟨k', b', hb⟩ | ⟨jb, b', hb⟩
  · rw [rectKey_of_ec ha, rectKey_of_ec hb] at hk
    rw [segOf_of_ec ha, segOf_of_ec hb] at hs
    have h1 := Λ.prod_lt_cons k
    have h2 := Λ.prod_lt_cons k'
    refine ⟨k, ⟨a', ha⟩, fun hbk => ?_, ?_⟩
    · rw [isEC_iff_of_ec hb] at hbk
      subst hbk
      exact lt_irrefl _ hk
    · rw [segOf_of_ec hb, Fin.lt_def]
      split_ifs at hk <;> omega
  · rw [rectKey_of_ec ha, rectKey_of_gad hb] at hk
    rw [segOf_of_ec ha, segOf_of_gad hb] at hs
    have h1 := Λ.prod_lt_cons k
    refine ⟨k, ⟨a', ha⟩, not_isEC_of_gad hb, ?_⟩
    rw [segOf_of_gad hb, Fin.lt_def]
    split_ifs at hk <;> omega
  · rw [rectKey_of_gad ha, rectKey_of_ec hb] at hk
    rw [segOf_of_gad ha, segOf_of_ec hb] at hs
    have h2 := Λ.prod_lt_cons k'
    exfalso
    split_ifs at hk <;> omega
  · rw [rectKey_of_gad ha, rectKey_of_gad hb] at hk
    rw [segOf_of_gad ha, segOf_of_gad hb] at hs
    omega

/-- **The inversions of the rectangles commute** in every realization with block-local faults
seeing the selected gate: an EC location of a link commutes with every later location outside
its EC gadget in a segment before the consumer of the link. -/
theorem commute_of_rectKey_lt {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F' : Finset (Fin (n' + 2))} (r : C'.ViewLocalRealization blk' Eb F')
    (Bd : Finset (Fin (n + 2))) {a b : Fin (n' + 2)} (hab : a < b)
    (hk : rectKey H.e Λ Bd b < rectKey H.e Λ Bd a) :
    Function.Commute (r.toViewRealization.loc a).step (r.toViewRealization.loc b).step := by
  obtain ⟨k, hak, hbk, hlt⟩ := H.exists_isEC_of_rectKey_lt Bd hab hk
  refine r.commute_loc_step (H.mem_comm a b k hak hab hlt hbk)
    (Finset.disjoint_left.2 fun p hpa hpb => ?_)
  have h1 := H.blk_sub a p hpa
  rw [H.fb_ec a k hak, Finset.mem_singleton] at h1
  exact H.lblk_notMem_fb hak hab hbk hlt (h1 ▸ H.blk_sub b p hpb)

/-- **The final state of a realization is the composition of its rectangles** (Gottesman,
Definition 14.3): for every truncation `Bd`, the state after all the locations of the compiled
circuit is obtained by running the rectangles of the locations of `C` in order, each as the list
of its locations in time order. -/
theorem state_eq_listComp_rect {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F' : Finset (Fin (n' + 2))} (r : C'.ViewLocalRealization blk' Eb F')
    (Bd : Finset (Fin (n + 2))) :
    r.toViewRealization.toRealization.state (n' + 2) =
      listComp (fun j => listComp (fun y => (r.toViewRealization.loc y).step)
          (rectList H.e Λ Bd j)) (List.finRange (n + 2))
        (Pi.single C'.m0 r.toViewRealization.toRealization.initState) := by
  have hloc : (fun i => (r.toViewRealization.toRealization.locN i).step) ∘ Fin.val =
      fun y : Fin (n' + 2) => (r.toViewRealization.loc y).step := by
    funext y
    simp only [Function.comp, CMCircuit.Realization.locN, dite_eq_left y.isLt]
    rfl
  rw [CMCircuit.Realization.state, CKFam.step_chain_eq_listComp, ← List.range_eq_range',
    ← List.map_coe_finRange_eq_range, listComp_map, hloc,
    ← listComp_flatMap (fun y => (r.toViewRealization.loc y).step) (rectList H.e Λ Bd)]
  refine congrFun (listComp_eq_of_perm (H.perm_rectList Bd).symm (List.nodup_finRange _)
    (List.pairwise_lt_finRange _) pairwise_flatMap_rectList fun a _ b _ hab hba => ?_) _
  rcases hba with h | ⟨-, h⟩
  · exact H.commute_of_rectKey_lt r Bd hab h
  · exact absurd (hab.trans h) (lt_irrefl a)

end SegLevel

end HilbertMB
