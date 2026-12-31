/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.FinalAdaptive
/-!
# Classical processing by gates on at most three bits (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): the classical processing of a protocol is replaced by
a circuit of reversible gates on bits. Here a function `f` of the record slots of an adaptive word
is added to the scratch bit by gates acting on at most three bits each, with one work bit for
every slot and one more: for every value `p` of the slots read by `f` with `f p` true, the
conjunction of the equations `ρ r = p r` is computed along the work bits, added to the scratch bit,
and uncomputed. In `HilbertMB.MFGad.alLocs` the same step is one gate on all the bits read by `f`.

## Main definitions

* `AddOp`: the addition of a function of some bits to another bit, `AddOp.act` its action on
  configurations, `AddOp.loc` its location.
* `runOps`: the action of a list of additions.
* `andOps`, `pointOps`, `selOps`: the programs of a conjunction, of the indicator of one value of
  the slots, of a function of the slots.

## Main statements

* `foldl_loc_mixOf`: a program of additions on a mixture of vectors of definite bits.
* `selOps_prop`: every gate of the program of `f` acts on at most three bits.
* `runOps_selOps`: on configurations with work bits `0` the program of `f` adds `f` of the
  records to the scratch bit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize CRec MemTower.FProg CSSTower MFGad

namespace MFGen

/-! ### Additions of functions of bits to a bit -/

section Ops

variable {W : Type} [DecidableEq W]

/-- **The addition of a function of some bits to a bit** (Gottesman, Section 15.3.1): the
target, the bits read, and the function. -/
structure AddOp (W : Type) where
  /-- The bit to which the function is added. -/
  tgt : W
  /-- The bits read by the function. -/
  src : Finset W
  /-- The function, evaluated on the configuration that is `0` on the bits not read. -/
  fn : (W → F2) → F2

namespace AddOp

variable (o : AddOp W)

/-- The value of the function of an addition on a configuration: only the bits of the source other
than the target are read. -/
def val (σ : W → F2) : F2 :=
  o.fn (labOf (o.src.erase o.tgt) σ).val

/-- **The action of an addition on configurations.** -/
def act (σ : W → F2) : W → F2 :=
  Function.update σ o.tgt (σ o.tgt + o.val σ)

/-- The value of an addition depends on the bits read only. -/
theorem val_congr {σ σ' : W → F2} (h : ∀ w ∈ o.src, w ≠ o.tgt → σ w = σ' w) :
    o.val σ = o.val σ' := by
  rw [val, val, labOf_eq_labOf_iff.2 fun w hw => h w (mem_of_mem_erase hw) (ne_of_mem_erase hw)]

/-- An addition twice changes nothing. -/
theorem act_involutive : Function.Involutive o.act := by
  intro σ
  have h : o.val (o.act σ) = o.val σ :=
    o.val_congr fun w _ hw => Function.update_of_ne hw _ _
  rw [act, h, act, Function.update_self, Function.update_idem, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

/-- The wires of an addition. -/
def supp : Finset W :=
  insert o.tgt o.src

/-- An addition on the values of its wires. -/
def labFun (s : Lab o.supp) : Lab o.supp :=
  ⟨o.act s.val, fun w hw => by
    have hne : w ≠ o.tgt := fun h => hw (h ▸ mem_insert_self _ _)
    exact (Function.update_of_ne hne _ _).trans (s.property w hw)⟩

/-- The addition on the values of its wires twice changes nothing. -/
theorem labFun_involutive : Function.Involutive o.labFun := fun s =>
  Subtype.ext (o.act_involutive s.val)

/-- **The reversible gate of an addition.** -/
def perm : Equiv.Perm (Lab o.supp) :=
  o.labFun_involutive.toPerm

/-- The gate of an addition acts on configurations as the addition. -/
theorem bgMap_perm (σ : W → F2) : bgMap o.supp o.perm σ = o.act σ := by
  have hv : o.val (labOf o.supp σ).val = o.val σ :=
    o.val_congr fun w hw _ => ite_eq_left (mem_insert_of_mem hw)
  funext w
  by_cases hw : w ∈ o.supp
  · have h1 : (labOf o.supp σ).val w = σ w := ite_eq_left hw
    refine (ite_eq_left hw).trans ?_
    change o.act (labOf o.supp σ).val w = _
    by_cases hwt : w = o.tgt
    · subst hwt
      rw [act, act, Function.update_self, Function.update_self, hv, h1]
    · rw [act, act, Function.update_of_ne hwt, Function.update_of_ne hwt, h1]
  · have hwt : w ≠ o.tgt := fun h => hw (h ▸ mem_insert_self _ _)
    exact (ite_eq_right hw).trans (Function.update_of_ne hwt _ _).symm

/-- **The location of an addition**: a reversible gate on its wires. -/
def loc : CTLoc W :=
  CTLoc.cl (WLoc.bgate o.supp o.perm)

end AddOp

/-- **The action of a list of additions, read from the end**: the first addition of the list is
applied last. -/
def runOps (L : List (AddOp W)) (σ : W → F2) : W → F2 :=
  L.foldr AddOp.act σ

/-- The action of a list with one more addition in front. -/
@[simp]
theorem runOps_cons (o : AddOp W) (L : List (AddOp W)) (σ : W → F2) :
    runOps (o :: L) σ = o.act (runOps L σ) :=
  rfl

/-- The action of two lists of additions. -/
theorem runOps_append (L M : List (AddOp W)) (σ : W → F2) :
    runOps (L ++ M) σ = runOps L (runOps M σ) :=
  List.foldr_append

/-- A list of additions undoes the reversed list. -/
theorem runOps_reverse_cancel (L : List (AddOp W)) (σ : W → F2) :
    runOps L (runOps L.reverse σ) = σ := by
  induction L generalizing σ with
  | nil => rfl
  | cons o L ih =>
    rw [List.reverse_cons, runOps_append, runOps_cons, ih]
    exact o.act_involutive σ

/-- A bit that no addition of a list targets keeps its value. -/
theorem runOps_of_notMem {L : List (AddOp W)} {w : W} (h : ∀ o ∈ L, o.tgt ≠ w) (σ : W → F2) :
    runOps L σ w = σ w := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    rw [runOps_cons, AddOp.act,
      Function.update_of_ne (Ne.symm (h o (List.mem_cons_self ..))),
      ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho')]

/-- A list of additions that neither read nor target a bit commutes with setting this bit. -/
theorem runOps_update {L : List (AddOp W)} {w : W} (h : ∀ o ∈ L, w ∉ o.supp) (σ : W → F2)
    (c : F2) : runOps L (Function.update σ w c) = Function.update (runOps L σ) w c := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    have ho := h o (List.mem_cons_self ..)
    have hne : w ≠ o.tgt := fun e => ho (e ▸ mem_insert_self _ _)
    rw [runOps_cons, ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho'), runOps_cons, AddOp.act,
      Function.update_of_ne hne.symm, Function.update_comm hne, AddOp.act]
    congr 2
    refine congrArg _ (o.val_congr fun v hv _ => ?_)
    exact Function.update_of_ne (fun e : v = w => ho (mem_insert_of_mem (e ▸ hv))) _ _

variable [Fintype W]

/-- **A program of additions on a mixture of vectors of definite bits** (Gottesman,
Section 15.3.1): if every vector `v α` has the values `β α` on the wires of the additions, the
locations of the program permute the entries of every vector. -/
theorem foldl_loc_mixOf {I : Type} [Fintype I] (L : List (AddOp W)) (B : Finset W)
    (hB : ∀ o ∈ L, o.supp ⊆ B) (v : I → (W → F2) → ℂ) (β : I → W → F2)
    (h : ∀ α σ, v α σ ≠ 0 → ∀ w ∈ B, σ w = β α w) :
    (L.map AddOp.loc).foldl (fun ϱ l => l.fam.app ϱ) (mixOf v) =
      mixOf fun α σ => v α (runOps L σ) := by
  induction L generalizing v β with
  | nil => rfl
  | cons o L ih =>
    have ho := hB o (List.mem_cons_self ..)
    have hstep : o.loc.fam.app (mixOf v) = mixOf fun α σ => v α (o.act σ) := by
      change (labFam (DepthOne.permM (bgMap o.supp o.perm)) o.supp).app (mixOf v) = _
      rw [app_labFam_mixOf _ _ (fun α => labOf o.supp (β α)) fun α σ hσ =>
        labOf_eq_labOf_iff.2 fun w hw => h α σ hσ w (ho hw)]
      congr 1
      funext α σ
      rw [show bgMap o.supp o.perm = o.act from funext o.bgMap_perm]
      exact permM_mulVec_of_involutive o.act_involutive (v α) σ
    rw [List.map_cons, List.foldl_cons, hstep,
      ih (fun o' ho' => hB o' (List.mem_cons_of_mem _ ho')) _ fun α => o.act (β α)]
    · rfl
    intro α σ hσ w hw
    have h1 := h α _ hσ
    have h2 : ∀ w ∈ o.supp, o.act σ w = β α w := fun w hw => h1 w (ho hw)
    have hval : o.val σ = o.val (β α) := by
      have e : o.val (o.act σ) = o.val σ :=
        o.val_congr fun w _ hw => Function.update_of_ne hw _ _
      rw [← e]
      exact o.val_congr fun w hw _ => h2 w (mem_insert_of_mem hw)
    by_cases hwt : w = o.tgt
    · subst hwt
      have h3 := h1 _ hw
      rw [AddOp.act, Function.update_self] at h3 ⊢
      rw [← h3, hval, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have h3 := h1 w hw
      rw [AddOp.act, Function.update_of_ne hwt] at h3 ⊢
      exact h3

end Ops

/-! ### The program of a function of the record slots -/

section Select

variable {Q R : Type} [DecidableEq Q] [DecidableEq R]

/-- The bit of a record slot of the word, among the slots and the work bits. -/
def slBit (r : R) : AW Q (R ⊕ Option R) :=
  recBit (Sum.inl r)

/-- The work bits: one for every slot and one more. -/
def wkBit (n : Option R) : AW Q (R ⊕ Option R) :=
  recBit (Sum.inr n)

omit [DecidableEq Q] [DecidableEq R] in
/-- The work bits are distinct. -/
theorem wkBit_injective : Function.Injective (wkBit : Option R → AW Q (R ⊕ Option R)) :=
  fun a b h => by simpa [wkBit, recBit] using h

omit [DecidableEq Q] [DecidableEq R] in
/-- A slot is not a work bit. -/
theorem slBit_ne_wkBit (r : R) (n : Option R) : (slBit r : AW Q (R ⊕ Option R)) ≠ wkBit n := by
  simp [slBit, wkBit, recBit]

omit [DecidableEq Q] [DecidableEq R] in
/-- A slot or a work bit is not the scratch bit. -/
theorem recBit_ne_scrBit (s : R) : (recBit s : AW Q R) ≠ scrBit := by
  simp [recBit, scrBit]

/-- **One step of a conjunction** (Gottesman, Section 15.3.1): the conjunction of the equations
of the slots of `l`, held by the work bit of the first slot of `l`, times the equation
`ρ r = p r` is added to the work bit of `r`. -/
def andStep (p : R → F2) (l : List R) (r : R) : AddOp (AW Q (R ⊕ Option R)) where
  tgt := wkBit (some r)
  src := {wkBit l.head?, slBit r}
  fn σ := σ (wkBit l.head?) * (σ (slBit r) + p r + 1)

/-- **The program of a conjunction**: the conjunction of the equations `ρ r = p r` for the slots
`r` of a list is computed along the work bits. -/
def andOps (p : R → F2) : List R → List (AddOp (AW Q (R ⊕ Option R)))
  | [] => [⟨wkBit none, ∅, fun _ => 1⟩]
  | r :: l => andOps p l ++ [andStep p l r]

/-- **The program of the indicator of one value of the slots**: compute the conjunction, add it to
the scratch bit, undo the computation. -/
def pointOps (p : R → F2) (l : List R) : List (AddOp (AW Q (R ⊕ Option R))) :=
  andOps p l ++ ⟨scrBit, {wkBit l.head?}, fun σ => σ (wkBit l.head?)⟩ :: (andOps p l).reverse

/-- Every addition of the program of a conjunction targets a work bit, reads slots and work
bits, and has at most three wires. -/
theorem andOps_prop (p : R → F2) (l : List R) {o : AddOp (AW Q (R ⊕ Option R))}
    (ho : o ∈ andOps p l) :
    (∃ n, o.tgt = wkBit n) ∧ (∀ w ∈ o.supp, ∃ s, w = recBit s) ∧ o.supp.card ≤ 3 := by
  induction l with
  | nil =>
    obtain rfl := List.mem_singleton.1 ho
    refine ⟨⟨none, rfl⟩, fun w hw => ⟨Sum.inr none, ?_⟩, ?_⟩
    · exact (mem_insert.1 hw).resolve_right (notMem_empty w)
    · simp [AddOp.supp]
  | cons r l ih =>
    rcases List.mem_append.1 ho with h | h
    · exact ih h
    · obtain rfl := List.mem_singleton.1 h
      refine ⟨⟨some r, rfl⟩, fun w hw => ?_, ?_⟩
      · simp only [AddOp.supp, andStep, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)

omit [DecidableEq Q] in
/-- In `F2`, `x + y + 1` is the indicator of `x = y`. -/
theorem add_add_one_eq_ite (x y : F2) : x + y + 1 = if x = y then 1 else 0 := by
  revert x y
  decide

/-- **The program of a conjunction computes it**: on a configuration with work bits `0` the work
bit of the first slot of the list holds the indicator of `ρ r = p r` for all slots of the
list. -/
theorem runOps_andOps (p : R → F2) {l : List R} (hl : l.Nodup) {σ : AW Q (R ⊕ Option R) → F2}
    (hσ : ∀ n, σ (wkBit n) = 0) :
    runOps (andOps p l).reverse σ (wkBit l.head?) =
        (if ∀ r ∈ l, σ (slBit r) = p r then 1 else 0) ∧
      ∀ r ∉ l, runOps (andOps p l).reverse σ (wkBit (some r)) = 0 := by
  induction l with
  | nil =>
    refine ⟨?_, fun r _ => ?_⟩
    · change Function.update σ (wkBit none) (σ (wkBit none) + 1) (wkBit none) = _
      rw [Function.update_self, hσ]
      simp
    · change Function.update σ (wkBit none) (σ (wkBit none) + 1) (wkBit (some r)) = _
      rw [Function.update_of_ne (wkBit_injective.ne (Option.some_ne_none r)), hσ]
  | cons r l ih =>
    obtain ⟨hr, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2⟩ := ih hl'
    rw [andOps, List.reverse_append, List.reverse_singleton, List.singleton_append, runOps_cons]
    set τ := runOps (andOps p l).reverse σ
    have hsl : τ (slBit r) = σ (slBit r) := by
      refine runOps_of_notMem (fun o ho => ?_) σ
      obtain ⟨⟨n, hn⟩, -⟩ := andOps_prop p l (List.mem_reverse.1 ho)
      rw [hn]
      exact (slBit_ne_wkBit r n).symm
    have hne : (wkBit l.head? : AW Q (R ⊕ Option R)) ≠ wkBit (some r) := by
      refine wkBit_injective.ne fun h => hr ?_
      exact List.mem_of_mem_head? (Option.mem_def.2 h)
    have hval : (andStep p l r).val τ = τ (wkBit l.head?) * (τ (slBit r) + p r + 1) := by
      have e1 : (labOf ((andStep p l r).src.erase (andStep p l r).tgt) τ).val (wkBit l.head?) =
          τ (wkBit l.head?) :=
        ite_eq_left (mem_erase.2 ⟨hne, mem_insert_self _ _⟩)
      have e2 : (labOf ((andStep p l r).src.erase (andStep p l r).tgt) τ).val (slBit r) =
          τ (slBit r) :=
        ite_eq_left (mem_erase.2 ⟨slBit_ne_wkBit r _,
          mem_insert_of_mem (mem_singleton_self _)⟩)
      exact congrArg₂ (fun a b => a * (b + p r + 1)) e1 e2
    refine ⟨?_, fun r' hr' => ?_⟩
    · change Function.update τ (wkBit (some r)) (τ (wkBit (some r)) + _) (wkBit (some r)) = _
      rw [Function.update_self, hval, h2 r hr, zero_add, h1, hsl, add_add_one_eq_ite]
      simp only [List.mem_cons, forall_eq_or_imp]
      split_ifs <;> simp_all
    · rw [List.mem_cons, not_or] at hr'
      change Function.update τ (wkBit (some r)) _ (wkBit (some r')) = _
      rw [Function.update_of_ne (wkBit_injective.ne fun h => hr'.1 (Option.some_injective _ h)),
        h2 r' hr'.2]

/-- **The program of the indicator of one value of the slots adds a bit to the scratch bit and
changes nothing else**: the value computed on the work bit of the first slot. -/
theorem runOps_pointOps_eq (p : R → F2) (l : List R) (σ : AW Q (R ⊕ Option R) → F2) :
    runOps (pointOps p l) σ = Function.update σ scrBit
      (σ scrBit + runOps (andOps p l).reverse σ (wkBit l.head?)) := by
  have hscr : ∀ o ∈ andOps (Q := Q) p l, (scrBit : AW Q (R ⊕ Option R)) ∉ o.supp := by
    intro o ho hw
    obtain ⟨-, h, -⟩ := andOps_prop p l ho
    obtain ⟨s, hs⟩ := h _ hw
    exact recBit_ne_scrBit s hs.symm
  set o : AddOp (AW Q (R ⊕ Option R)) := ⟨scrBit, {wkBit l.head?}, fun σ => σ (wkBit l.head?)⟩
  set τ := runOps (andOps p l).reverse σ with hτ
  have h1 : τ scrBit = σ scrBit :=
    runOps_of_notMem (fun o ho (e : o.tgt = scrBit) => hscr o (List.mem_reverse.1 ho)
      (e ▸ mem_insert_self o.tgt o.src)) σ
  have hval : o.val τ = τ (wkBit l.head?) :=
    ite_eq_left (mem_erase.2 ⟨recBit_ne_scrBit _, mem_singleton_self _⟩)
  have h3 : runOps (andOps p l) τ = σ := runOps_reverse_cancel _ σ
  rw [pointOps, runOps_append, runOps_cons, ← hτ, AddOp.act, hval, runOps_update hscr, h3]
  change Function.update σ scrBit (τ scrBit + _) = _
  rw [h1]

/-- **The program of the indicator of one value of the slots** adds the indicator to the scratch
bit, on configurations with work bits `0`. -/
theorem runOps_pointOps (p : R → F2) {l : List R} (hl : l.Nodup)
    {σ : AW Q (R ⊕ Option R) → F2} (hσ : ∀ n, σ (wkBit n) = 0) :
    runOps (pointOps p l) σ = Function.update σ scrBit
      (σ scrBit + if ∀ r ∈ l, σ (slBit r) = p r then 1 else 0) := by
  rw [runOps_pointOps_eq, (runOps_andOps p hl hσ).1]

/-- The value of the slots that is `1` exactly on a set of slots. -/
def ptOf (D : Finset R) (r : R) : F2 :=
  if r ∈ D then 1 else 0

/-- **The program of a function of the record slots** (Gottesman, Section 15.3.1): the programs of
the indicators of the values of the slots it reads for which the function is true. -/
noncomputable def selOps [Fintype R] (f : (R → F2) → Bool) :
    List (AddOp (AW Q (R ⊕ Option R))) :=
  ((readSet f).powerset.filter fun D => f (ptOf D) = true).toList.flatMap fun D =>
    pointOps (ptOf D) (readSet f).toList

/-- **Every gate of the program of a function of the slots acts on at most three bits**, which
are slots, work bits or the scratch bit. -/
theorem selOps_prop [Fintype R] (f : (R → F2) → Bool) {o : AddOp (AW Q (R ⊕ Option R))}
    (ho : o ∈ selOps f) : (∀ w ∈ o.supp, awBit w = true) ∧ o.supp.card ≤ 3 := by
  obtain ⟨D, -, ho⟩ := List.mem_flatMap.1 ho
  have key : ∀ o ∈ andOps (Q := Q) (ptOf D) (readSet f).toList,
      (∀ w ∈ o.supp, awBit w = true) ∧ o.supp.card ≤ 3 := by
    intro o ho
    obtain ⟨-, h, hc⟩ := andOps_prop _ _ ho
    refine ⟨fun w hw => ?_, hc⟩
    obtain ⟨s, rfl⟩ := h w hw
    rfl
  rcases List.mem_append.1 ho with h | h
  · exact key o h
  · rcases List.mem_cons.1 h with rfl | h
    · refine ⟨fun w hw => ?_, (card_insert_le _ _).trans (by simp)⟩
      simp only [AddOp.supp, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> rfl
    · exact key o (List.mem_reverse.1 h)

/-- The program of a function of the slots changes the scratch bit only. -/
theorem runOps_selOps_recBit [Fintype R] (f : (R → F2) → Bool) (σ : AW Q (R ⊕ Option R) → F2)
    (s : R ⊕ Option R) : runOps (selOps f) σ (recBit s) = σ (recBit s) := by
  rw [selOps]
  induction ((readSet f).powerset.filter fun D => f (ptOf D) = true).toList with
  | nil => rfl
  | cons D Ds ih =>
    rw [List.flatMap_cons, runOps_append, runOps_pointOps_eq,
      Function.update_of_ne (recBit_ne_scrBit s), ih]

/-- **The program of a function `f` of the slots adds `f` of the records to the scratch bit**, on
configurations with work bits `0`. -/
theorem runOps_selOps [Fintype R] (f : (R → F2) → Bool) {σ : AW Q (R ⊕ Option R) → F2}
    (hσ : ∀ n, σ (wkBit n) = 0) :
    runOps (selOps f) σ =
      Function.update σ scrBit (σ scrBit + F2.ofBool (f fun r => σ (slBit r))) := by
  set l := (readSet f).toList with hl
  have key : ∀ Ds : List (Finset R), runOps (Ds.flatMap fun D => pointOps (ptOf D) l) σ =
      Function.update σ scrBit (σ scrBit +
        (Ds.map fun D => if ∀ r ∈ l, σ (slBit r) = ptOf D r then (1 : F2) else 0).sum) := by
    intro Ds
    induction Ds with
    | nil => simp [runOps]
    | cons D Ds ih =>
      have hs : ∀ (c : F2) (s : R ⊕ Option R), Function.update σ scrBit c
          (recBit s : AW Q (R ⊕ Option R)) = σ (recBit s) :=
        fun c s => Function.update_of_ne (recBit_ne_scrBit s) _ _
      rw [List.flatMap_cons, runOps_append, ih, runOps_pointOps _ (l := l) (Finset.nodup_toList _)
        fun n => (hs _ _).trans (hσ n), Function.update_idem, Function.update_self, List.map_cons,
        List.sum_cons, add_assoc, add_comm (List.sum _)]
      simp only [slBit, hs]
      congr!
  rw [selOps, ← hl, key, Finset.sum_map_toList]
  congr 2
  set D₀ := (readSet f).filter fun r => σ (slBit r) = 1 with hD₀
  have hpt : ∀ r ∈ readSet f, σ (slBit r) = ptOf D₀ r := by
    intro r hr
    have h01 : ∀ x : F2, x = if x = 1 then 1 else 0 := by decide
    rw [ptOf, hD₀]
    simp only [mem_filter, hr, true_and]
    exact h01 _
  have hf : f (ptOf D₀) = f fun r => σ (slBit r) :=
    (depOn_readSet f _ _ hpt).symm
  have huniq : ∀ D ∈ (readSet f).powerset, (∀ r ∈ l, σ (slBit r) = ptOf D r) → D = D₀ := by
    intro D hD h
    have hDs := mem_powerset.1 hD
    ext r
    rw [hD₀, mem_filter]
    constructor
    · intro hr
      exact ⟨hDs hr, by rw [h r (mem_toList.2 (hDs hr)), ptOf, ite_eq_left hr]⟩
    · rintro ⟨hr, h1⟩
      by_contra hn
      rw [h r (mem_toList.2 hr), ptOf, ite_eq_right hn] at h1
      exact absurd h1 (by decide)
  rw [sum_filter, sum_eq_single D₀ (fun D hD hne => ?_) fun h => ?_, hf]
  · rw [ite_eq_left (show ∀ r ∈ l, σ (slBit r) = ptOf D₀ r from
      fun r hr => hpt r (mem_toList.1 hr))]
    cases f fun r => σ (slBit r) <;> simp [F2.ofBool]
  · rw [ite_eq_right fun h => hne (huniq D hD h), ite_self]
  · exact absurd (mem_powerset.2 (filter_subset _ _)) h

end Select

end MFGen

end HilbertMB
