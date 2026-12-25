/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsAcc

/-!
# The decoder of `FT(D)` reads no attempt

The decoder of the simulation `FT(D)` of Aliferis, Gottesman and Preskill
(arXiv:quant-ph/0504218, §§6.2, 8.3) reads the syndrome measurements of the EC gadgets (local
locations `128–141`) and the measurement gadgets; no location of an attempt at an ancilla. So the
record of `D` decoded from the record of `FT(D)` (`AGP.Compile.decRS`) depends only on the records
of the sites outside the ancillas (`AGP.Compile.decRS_congr`), and so do the encoded choices
(`AGP.Compile.acc_ftSel_congr`). The encoded choices move data blocks only
(`AGP.Compile.isData_of_mem_ftSel`), and none is made after a location of an attempt
(`AGP.Compile.ftSel_eq_nil`).

## Main statements

* `AGP.Compile.decRS_congr`: the decoded record reads no attempt.
* `AGP.Compile.acc_ftSel_congr`, `AGP.Compile.isData_of_mem_ftSel`, `AGP.Compile.ftSel_eq_nil`:
  the encoded choices.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1.
-/

namespace AGP

namespace Compile

open CSSTower (Select FQ Lnk TrSt)

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-- **Two records agree outside the ancillas**: at every site of no ancilla instance. -/
def AgreeOff (r r' : Site P → Bool) : Prop :=
  ∀ s, instOf P s = none → r s = r' s

variable {P}

/-- The syndrome measurements of the EC gadgets belong to no ancilla. -/
theorem instOf_ec_of_le (k : Lnk P) (e : Fin 142) (he : 100 ≤ e.val) :
    instOf P (DagExRec.Site.ec k e) = none := by
  have h : ecAncN e.val = none := by
    unfold ecAncN
    split_ifs <;> first | rfl | omega
  simp [instOf, DagExRec.Site.ec, PSWiring.inst1, ecAnc, h]

/-- The gadget of a location that is no preparation belongs to no ancilla. -/
theorem instOf_gad_of_not_prep {j : L} (hj : isPrepAt P j = false)
    (g : Fin (gadLen (P.lookup j))) : instOf P (DagExRec.Site.gad j g) = none := by
  have h : gadAnc P j g = none := by
    simp [gadAnc, hj]
  simp [instOf, DagExRec.Site.gad, PSWiring.inst1, h]

/-- The syndrome words read no ancilla. -/
theorem ecWord_congr_of_agreeOff {r r' : Site P → Bool} (h : AgreeOff P r r') (p : Pic)
    (k : Lnk P) : ecWord p r k = ecWord p r' k := by
  funext i
  simp only [ecWord, ecRec]
  split
  · exact h _ (instOf_ec_of_le k _ (by cases p <;> simp [synBase] <;> omega))
  · rfl

/-- The decoder through the EC gadgets reads no ancilla. -/
theorem trEcs_congr {r r' : Site P → Bool} (h : AgreeOff P r r') (p : Pic) (l : L)
    (tr : TrSt Q L) (qs : List Q) : trEcs P p l r tr qs = trEcs P p l r' tr qs := by
  induction qs generalizing tr with
  | nil => rfl
  | cons q qs ih =>
    simp only [trEcs, List.foldl_cons] at ih ⊢
    split
    · rw [ih]
      simp only [trEC, ecWord_congr_of_agreeOff h]
    · exact ih _

/-- The decoder through the gadget of a location reads no ancilla. -/
theorem trGad_congr (hP : (P.map Prod.fst).Nodup) {r r' : Site P → Bool}
    (h : AgreeOff P r r') (p : Pic) (b : Bool) (tr : TrSt Q L)
    {x : L × CSSTower.Op Q} (hx : x ∈ P) :
    trGad P p b x.1 r tr x.2 = trGad P p b x.1 r' tr x.2 := by
  have hl : P.lookup x.1 = some x.2 := lookup_eq_of_mem hP hx
  obtain ⟨l, op⟩ := x
  cases op with
  | meas q =>
    have hj : isPrepAt P l = false := by
      simp only at hl
      simp [isPrepAt, hl]
    have hw : measWord r l = measWord r' l := by
      funext i
      simp only [measWord, gadRec]
      split
      · exact h _ (instOf_gad_of_not_prep hj _)
      · rfl
    simp only [trGad, hw]
  | prep q => rfl
  | cnot a c hac => rfl
  | wait q => rfl

/-- **The decoder through the part of `FT(C)` replacing a location reads no ancilla.** -/
theorem trStep_congr (hP : (P.map Prod.fst).Nodup) {r r' : Site P → Bool}
    (h : AgreeOff P r r') (p : Pic) (β : L → Bool) (tr : TrSt Q L)
    {x : L × CSSTower.Op Q} (hx : x ∈ P) : trStep P p β r tr x = trStep P p β r' tr x := by
  unfold trStep
  rw [trGad_congr hP h p (β x.1) tr hx, trEcs_congr h]

variable (P)

/-- **The decoded record reads no ancilla**: the record of `D` decoded from the record of `FT(D)`
depends only on the records of the sites outside the ancillas. -/
theorem decRS_congr (hP : (P.map Prod.fst).Nodup) (sel : L → List (Select Q L)) (β : L → Bool)
    {r r' : Site P → Bool} (h : AgreeOff P r r') : decRS P sel β r = decRS P sel β r' := by
  have key : ∀ xs : List (L × CSSTower.Op Q), (∀ x ∈ xs, x ∈ P) → ∀ t,
      xs.foldl (trStepS P sel β r) t = xs.foldl (trStepS P sel β r') t := by
    intro xs hxs
    induction xs with
    | nil =>
      intro t
      rw [List.foldl_nil, List.foldl_nil]
    | cons x xs ih =>
      intro t
      simp only [List.foldl_cons]
      have hx := hxs x List.mem_cons_self
      have e : trStepS P sel β r t x = trStepS P sel β r' t x := by
        unfold trStepS
        rw [trStep_congr hP h _ β _ hx, trStep_congr hP h _ β _ hx]
      rw [e]
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) _
  unfold decRS trackS
  rw [key P (fun _ h => h)]

/-! ### The encoded choices -/

variable (sel : L → List (Select Q L)) (β : L → Bool) (zf : Lnk P → Bool)

/-- A qubit of `FT(D)` in a data block. -/
def isData (q : FQ P) : Bool :=
  q.1.isLeft

/-- **The encoded choices read no ancilla.** -/
theorem acc_ftSel_congr (hP : (P.map Prod.fst).Nodup) {s : Site P} {g : Select (FQ P) (Site P)}
    (hg : g ∈ ftSel P sel β zf s) (i : Fin (g.N + 1)) {r r' : Site P → Bool}
    (h : AgreeOff P r r') : g.acc i r = g.acc i r' := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hg
  split at hx
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hx
    change g'.acc i (decRS P sel β (maskRec P (encChecks P β zf x) r)) =
      g'.acc i (decRS P sel β (maskRec P (encChecks P β zf x) r'))
    rw [decRS_congr P hP sel β (r := maskRec P (encChecks P β zf x) r)
      (r' := maskRec P (encChecks P β zf x) r') fun t ht => by simp only [maskRec, h t ht]]
  · exact absurd hx List.not_mem_nil

/-- **The encoded choices move data blocks only.** -/
theorem isData_of_mem_ftSel {s : Site P} {g : Select (FQ P) (Site P)}
    (hg : g ∈ ftSel P sel β zf s) :
    (∀ q ∈ g.slot, isData P q = true) ∧ ∀ i, ∀ q ∈ g.blk i, isData P q = true := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hg
  split at hx
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hx
    have hb : ∀ qs : List Q, ∀ q ∈ encBlk P qs, isData P q = true := fun qs q hq => by
      obtain ⟨q', -, hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq'
      rfl
    exact ⟨hb _, fun i => hb _⟩
  · exact absurd hx List.not_mem_nil

/-- A property of the last member of a list, when it has one. -/
def LastOK {α : Type} (p : α → Prop) (l : List α) : Prop :=
  ∀ y, l.getLast? = some y → p y

omit [DecidableEq Q] [DecidableEq L] in
theorem LastOK.append {α : Type} {p : α → Prop} {l l' : List α} (h : LastOK p l)
    (h' : LastOK p l') : LastOK p (l ++ l') := by
  intro y hy
  rw [List.getLast?_append] at hy
  cases hl' : l'.getLast? with
  | none =>
    rw [hl', Option.none_or] at hy
    exact h y hy
  | some z =>
    rw [hl', Option.some_or] at hy
    exact h' y (hl'.trans hy)

omit [DecidableEq Q] [DecidableEq L] in
theorem LastOK.flatMap {α β : Type} {p : β → Prop} (f : α → List β) :
    ∀ l : List α, (∀ a ∈ l, LastOK p (f a)) → LastOK p (l.flatMap f) := by
  intro l
  induction l with
  | nil => exact fun _ y hy => by simp at hy
  | cons a l ih =>
    intro h
    rw [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The last location of an EC gadget belongs to no ancilla. -/
theorem lastOK_ecProg (k : Lnk P) :
    LastOK (fun y => instOf P y.1 = none) (ecProg P β zf k) := by
  intro y hy
  rw [List.getLast?_eq_getElem?] at hy
  have hl : (ecProg P β zf k).length = 142 := by simp [ecProg]
  rw [hl] at hy
  have h141 : 141 < (ecProg P β zf k).length := by rw [hl]; norm_num
  rw [List.getElem?_eq_getElem h141, Option.some_inj] at hy
  subst hy
  simp only [ecProg, List.getElem_map, List.getElem_finRange]
  exact instOf_ec_of_le k _ (by simp)

/-- The last local location of the gadget of a location belongs to no ancilla. -/
theorem instOf_gad_last {j : L} (g : Fin (gadLen (P.lookup j)))
    (hg : g.val + 1 = gadLen (P.lookup j)) : instOf P (DagExRec.Site.gad j g) = none := by
  have h : gadAnc P j g = none := by
    unfold gadAnc
    split_ifs with hp
    · have := gadLen_of_isPrepAt P hp.1
      omega
    · rfl
  simp [instOf, DagExRec.Site.gad, PSWiring.inst1, h]

/-- The last location of the gadget of a location belongs to no ancilla. -/
theorem lastOK_gadProg (j : L) :
    LastOK (fun y => instOf P y.1 = none) (gadProg P β zf j) := by
  intro y hy
  rw [List.getLast?_eq_getElem?] at hy
  have hl : (gadProg P β zf j).length = gadLen (P.lookup j) := by simp [gadProg]
  cases hn : gadLen (P.lookup j) with
  | zero =>
    rw [hl, hn, List.getElem?_eq_none (by omega)] at hy
    cases hy
  | succ n =>
    have hlt : n < (gadProg P β zf j).length := by omega
    rw [hl, hn, Nat.add_sub_cancel, List.getElem?_eq_getElem hlt, Option.some_inj] at hy
    subst hy
    simp only [gadProg, List.getElem_map, List.getElem_finRange]
    refine instOf_gad_last (P := P) (j := j) _ ?_
    simp only [Fin.val_cast]
    omega

/-- **No encoded choice is made after a location of an attempt.** -/
theorem ftSel_eq_nil {s : Site P} (hs : instOf P s ≠ none) : ftSel P sel β zf s = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun x _ => ?_
  have hlast : LastOK (fun y => instOf P y.1 = none) (blockProg P β zf x) :=
    (lastOK_gadProg P β zf x.1).append (LastOK.flatMap _ _ fun q _ => by
      split
      · exact lastOK_ecProg P β zf _
      · exact fun y hy => by simp at hy)
  split_ifs with he
  · exfalso
    cases hy : (blockProg P β zf x).getLast? with
    | none => rw [hy] at he; simp at he
    | some y =>
      rw [hy, Option.map_some, Option.some_inj] at he
      exact hs (he ▸ hlast y hy)
  · rfl

end Compile

end AGP
