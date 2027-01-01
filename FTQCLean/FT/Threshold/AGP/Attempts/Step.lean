/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.Dec
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift

/-!
# `FT(D)` with attempts, outside the attempts

The simulation `FT(D)` with `M + 1` attempts per ancilla (`AGP.Compile.ftN`) runs every location
outside the ancillas once, on the same qubits, and makes the encoded choices of `FT(D)`
(`AGP.Compile.ftS`) after the same locations. This file compares the two runs there
(arXiv:quant-ph/0504218, §8.3): when the attempts `u` are used, the states of `FT(D)` and of
`FT(D)` with attempts are related (`AGP.Compile.SimRel`) when they agree on the qubits that are not
dead and on the records, a site `s` of `FT(D)` read at the site `s` in the attempts `u`
(`AGP.Compile.labU`). A location outside the ancillas, with the encoded choices made after it,
keeps the relation (`AGP.Compile.simRel_plain_step`), and so does a stretch of them
(`AGP.Compile.simRel_plain`).

## Main definitions

* `AGP.Compile.labU`: the site of `FT(D)` with attempts of a site, the attempts `u` used.
* `AGP.Compile.SimRel`: the relation of the states.

## Main statements

* `AGP.Compile.simRel_plain_step`, `AGP.Compile.simRel_plain`: locations outside the ancillas.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (Select FQ Lnk SelectCircuit PSt LiftRel)

section Sites

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {M : ℕ}

/-- **The site of `FT(D)` with attempts of a site `s` of `FT(D)`**, the attempts `u` used: `s`
in the attempt `u x` of its instance `x`, in the attempt `0` outside the ancillas. -/
def labU (u : AInst P → Fin (M + 1)) (s : Site P) : LN P M :=
  Sum.inl (PSWiring.emb ecAnc (gadAnc P) u s)

theorem labU_injective (u : AInst P → Fin (M + 1)) : Function.Injective (labU u) :=
  fun _ _ h => PSWiring.emb_injective _ _ u (Sum.inl_injective h)

/-- Outside the ancillas the site is in the attempt `0`. -/
theorem labU_of_none (u : AInst P → Fin (M + 1)) {s : Site P} (h : instOf P s = none) :
    labU u s = Sum.inl (embA M 0 s) := by
  unfold labU
  congr 1
  have h' : PSWiring.inst1 ecAnc (gadAnc P) s = none := h
  exact PSWiring.emb_congr _ _ fun x hx => by rw [h'] at hx; cases hx

/-- A site of the instance `x` is in the attempt `u x`. -/
theorem labU_of_some (u : AInst P → Fin (M + 1)) {s : Site P} {x : AInst P}
    (h : instOf P s = some x) : labU u s = Sum.inl (embA M (u x) s) := by
  unfold labU
  congr 1
  have h' : PSWiring.inst1 ecAnc (gadAnc P) s = some x := h
  exact PSWiring.emb_congr _ _ fun y hy => by
    rw [h', Option.some_inj] at hy
    rw [hy]

/-- A location outside the ancillas is replaced by itself. -/
theorem expand_of_none {y : Site P × CSSTower.Op (FQ P)} (h : instOf P y.1 = none) :
    expand M y = [(Sum.inl (embA M 0 y.1), y.2.map Sum.inl Sum.inl_injective)] := by
  unfold expand
  split
  · rfl
  · next x hx => rw [h] at hx; cases hx

/-- A location of the instance `x` is replaced by its copies in all attempts. -/
theorem expand_of_some {y : Site P × CSSTower.Op (FQ P)} {x : AInst P}
    (h : instOf P y.1 = some x) :
    expand M y = (List.finRange (M + 1)).map fun a =>
      (Sum.inl (embA M a y.1), y.2.map (attQ x a) (attQ_injective x a)) := by
  unfold expand
  split
  · next hx => rw [h] at hx; cases hx
  · next x' hx =>
    rw [h, Option.some_inj] at hx
    subst hx
    rfl

/-- The instances chosen after a site belong to its gadget. -/
theorem instOf_ne_none_of_mem_chInst {s : Site P} {x : AInst P} (h : x ∈ chInst s) :
    instOf P s ≠ none := by
  rw [eq_chSite_of_mem_chInst h]
  rcases x with ⟨k, b⟩ | ⟨j, u⟩
  · simp [chSite, instOf, PSWiring.inst1, DagExRec.Site.ec, ecAnc, ecAncN]
  · have hg : gadAnc P j (prepLoc u 49 (by omega)) = some u := by
      have hc : isPrepAt P j = true ∧ (prepLoc u 49 (by omega)).val < 50 :=
        ⟨u.property, by simp [prepLoc]⟩
      simp only [gadAnc, hc, and_self, dite_true]
    simp [chSite, instOf, PSWiring.inst1, DagExRec.Site.gad, hg]

/-- No instance is chosen after a site outside the ancillas. -/
theorem chInst_of_none {s : Site P} (h : instOf P s = none) : chInst s = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hx => instOf_ne_none_of_mem_chInst hx h

/-- Whether a placed site is the last copy of its location. -/
theorem isLastCopy_embA (a : Fin (M + 1)) (s : Site P) :
    isLastCopy (embA M a s) = ((instOf P s).isNone || (a.val == M)) := by
  unfold isLastCopy
  rw [embA, PSWiring.attOf_emb]
  rcases h : PSWiring.inst1 ecAnc (gadAnc P) s with _ | x <;> simp [h]

variable (β : L → Bool) (sel : Site P → List (Select (FQ P) (Site P)))

/-- **After a location outside the ancillas** the lifted choices made there. -/
theorem selN_of_none {s : Site P} (h : instOf P s = none) :
    selN M β sel (Sum.inl (embA M 0 s)) = (sel s).map (liftSel M) := by
  have hl : isLastCopy (embA M 0 s) = true := by
    rw [isLastCopy_embA, h]
    rfl
  simp only [selN, hl, ↓reduceIte, proj_embA, chInst_of_none h, List.map_nil, List.nil_append]

/-- No choice is made after a copy of a location of an instance but the last. -/
theorem selN_of_some_ne {s : Site P} {x : AInst P} (h : instOf P s = some x) {a : Fin (M + 1)}
    (ha : a.val ≠ M) : selN M β sel (Sum.inl (embA M a s)) = [] := by
  have hl : isLastCopy (embA M a s) = false := by
    rw [isLastCopy_embA, h]
    simpa using ha
  simp only [selN, hl, Bool.false_eq_true, ↓reduceIte]

/-- After the last copy of a location of an instance, the choices of the instances chosen there
and the lifted choices. -/
theorem selN_of_some_last {s : Site P} {x : AInst P} (h : instOf P s = some x) :
    selN M β sel (Sum.inl (embA M (Fin.last M) s)) =
      (chInst s).map (attSel M β) ++ (sel s).map (liftSel M) := by
  have hl : isLastCopy (embA M (Fin.last M) s) = true := by
    rw [isLastCopy_embA, h]
    simp
  simp only [selN, hl, ↓reduceIte, proj_embA]

end Sites

/-! ### The relation of the states -/

variable {Out : Type} (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)

/-- **The states of `FT(D)` and of `FT(D)` with attempts are related**, the attempts `u` used:
in both pictures they agree off the dead qubits `d` and on the records, a site `s` of `FT(D)`
read at `labU u s`. -/
def SimRel (u : AInst D.prog → Fin (M + 1)) (d : FQ D.prog → Bool)
    (st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog))
    (st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)) : Prop :=
  LiftRel Sum.inl (labU u) (fun _ => True) d st.1 st'.1 ∧
    LiftRel Sum.inl (labU u) (fun _ => True) d st.2 st'.2

variable {D zf M}

/-- Fewer dead qubits make a weaker relation. -/
theorem SimRel.mono {u : AInst D.prog → Fin (M + 1)} {d d' : FQ D.prog → Bool}
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M u d st st') (hd : ∀ q, d q = true → d' q = true) : SimRel D M u d' st st' :=
  ⟨h.1.mono hd, h.2.mono hd⟩

/-- The bases of `FT(D)` with attempts are those of `FT(D)`. -/
theorem basis_ftN_labU (u : AInst D.prog → Fin (M + 1)) (s : Site D.prog) :
    (ftN D zf M).basis (labU u s) = (ftS D zf).basis s := by
  simp only [ftN, labU, Sum.elim_inl]
  rw [PSWiring.proj_emb]

/-- **The records of the two runs read outside the ancillas agree.** -/
theorem recOf_agreeOff {u : AInst D.prog → Fin (M + 1)} {d : FQ D.prog → Bool}
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M u d st st') :
    AgreeOff D.prog ((ftS D zf).recOf st)
      (fun s => (ftN D zf M).recOf st' (Sum.inl (embA M 0 s))) := by
  intro s hs
  have hb := basis_ftN_labU (zf := zf) u s
  rw [labU_of_none u hs] at hb
  simp only [SelectCircuit.recOf, hb]
  rw [← labU_of_none u hs, ← h.1.2 s trivial, ← h.2.2 s trivial]

/-- **A lifted choice keeps the relation**: it makes the choice of `FT(D)` and moves the same data
blocks. -/
theorem simRel_choose {u : AInst D.prog → Fin (M + 1)} {d : FQ D.prog → Bool}
    (hdat : ∀ q, d q = true → isData D.prog q = false) {s : Site D.prog}
    {g : Select (FQ D.prog) (Site D.prog)} (hg : g ∈ (ftS D zf).sel s)
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M u d st st') :
    SimRel D M u d ((ftS D zf).choose st g) ((ftN D zf M).choose st' (liftSel M g)) := by
  have hc : (liftSel M g).choice ((ftN D zf M).recOf st') = g.choice ((ftS D zf).recOf st) := by
    change ((List.finRange (g.N + 1)).find? fun i =>
        g.acc i fun s => (ftN D zf M).recOf st' (Sum.inl (embA M 0 s))).getD (Fin.last g.N) =
      ((List.finRange (g.N + 1)).find? fun i => g.acc i ((ftS D zf).recOf st)).getD
        (Fin.last g.N)
    have he : (fun i => g.acc i fun s => (ftN D zf M).recOf st' (Sum.inl (embA M 0 s))) =
        fun i => g.acc i ((ftS D zf).recOf st) := funext fun i =>
      (acc_ftSel_congr D.prog D.sel D.basis zf D.nodup hg i (recOf_agreeOff h)).symm
    rw [he]
  have hd := isData_of_mem_ftSel D.prog D.sel D.basis zf hg
  have hmv : ∀ (i : Fin (g.N + 1)) (j : Fin ((liftSel M g).N + 1)), j.val = i.val →
      ∀ (s₁ : PSt (FQ D.prog) (Site D.prog)) (s₂ : PSt (QN D.prog M) (LN D.prog M)),
      LiftRel Sum.inl (labU u) (fun _ => True) d s₁ s₂ →
      LiftRel Sum.inl (labU u) (fun _ => True) d (g.move i s₁) ((liftSel M g).move j s₂) := by
    intro i j hji s₁ s₂ hr
    obtain rfl : i = j := Fin.ext hji.symm
    refine ⟨fun q hq => ?_, fun l _ => hr.2 l trivial⟩
    have hz : (g.slot.map (Sum.inl : FQ D.prog → QN D.prog M)).zip
        ((g.blk i).map (Sum.inl : FQ D.prog → QN D.prog M)) =
        (g.slot.zip (g.blk i)).map fun p => ((Sum.inl p.1 : QN D.prog M),
          (Sum.inl p.2 : QN D.prog M)) := by
      rw [List.zip_map]
      rfl
    change Select.moveV (g.slot.zip (g.blk i)) s₁.v s₁.v q =
      Select.moveV ((g.slot.map Sum.inl).zip ((g.blk i).map Sum.inl)) s₂.v s₂.v (Sum.inl q)
    rw [hz]
    refine Select.moveV_map Sum.inl Sum.inl_injective s₁.v s₂.v _ (fun q => d q = false) _ _
      (fun p hp => hr.1 _ ?_) (fun q hq => hr.1 q hq) q (Or.inl hq)
    have hb := hd.2 i p.2 (List.of_mem_zip hp).2
    cases hdq : d p.2
    · rfl
    · rw [hdat _ hdq] at hb
      cases hb
  exact ⟨hmv _ _ (congrArg Fin.val hc) _ _ h.1, hmv _ _ (congrArg Fin.val hc) _ _ h.2⟩

/-- The lifted choices made after a site keep the relation. -/
theorem simRel_foldl_choose {u : AInst D.prog → Fin (M + 1)} {d : FQ D.prog → Bool}
    (hdat : ∀ q, d q = true → isData D.prog q = false) {s : Site D.prog} :
    ∀ gs : List (Select (FQ D.prog) (Site D.prog)), (∀ g ∈ gs, g ∈ (ftS D zf).sel s) →
      ∀ {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
      {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)},
      SimRel D M u d st st' → ∀ {gs'}, gs' = gs.map (liftSel M) →
      SimRel D M u d (gs.foldl (ftS D zf).choose st) (gs'.foldl (ftN D zf M).choose st') := by
  intro gs
  induction gs with
  | nil =>
    rintro _ _ _ h _ rfl
    exact h
  | cons g gs ih =>
    rintro hgs st st' h _ rfl
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (simRel_choose hdat (hgs g List.mem_cons_self) h) rfl

/-- The faults of `FT(D)` read from those of `FT(D)` with attempts, the attempts `u` used. -/
def pullU {α : Type} (u : AInst D.prog → Fin (M + 1)) (F : LN D.prog M → α) :
    Site D.prog → α :=
  fun s => F (labU u s)

/-- **A location outside the ancillas keeps the relation**, with the lifted choices made after
it; its qubits stop being dead. -/
theorem simRel_plain_step {u : AInst D.prog → Fin (M + 1)} {d : FQ D.prog → Bool}
    (hdat : ∀ q, d q = true → isData D.prog q = false) (F : LN D.prog M → CSSTower.Fault)
    (ω : LN D.prog M → Bool) {y : Site D.prog × CSSTower.Op (FQ D.prog)}
    (hy : instOf D.prog y.1 = none) (hrd : ∀ q ∈ y.2.reads, d q = false)
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M u d st st') :
    SimRel D M u (CSSTower.deadAfter [y] d)
      ((ftS D zf).stepBoth (pullU (D := D) u F) (pullU (D := D) u ω) st y)
      ((expand M y).foldl ((ftN D zf M).stepBoth F ω) st') := by
  rw [expand_of_none hy]
  have hsel : (ftN D zf M).sel (Sum.inl (embA M 0 y.1)) = ((ftS D zf).sel y.1).map (liftSel M) :=
    selN_of_none D.basis _ hy
  have hb := basis_ftN_labU (zf := zf) u y.1
  have hlab : ∀ l l' : Site D.prog, True → True → labU u l = labU u l' → l = l' :=
    fun _ _ _ _ e => labU_injective u e
  have key : ∀ l' : LN D.prog M, labU u y.1 = l' →
      SimRel D M u (CSSTower.deadAfter [y] d)
        ((ftS D zf).stepPair (pullU (D := D) u F) (pullU (D := D) u ω) st y)
        ((ftN D zf M).stepPair F ω st' (l', y.2.map Sum.inl Sum.inl_injective)) := by
    rintro l' rfl
    exact ⟨CSSTower.liftRel_step Sum.inl Sum.inl_injective (labU u) _ hlab hrd trivial hb.symm
        _ _ h.1,
      CSSTower.liftRel_step Sum.inl Sum.inl_injective (labU u) _ hlab hrd trivial
        (congrArg (!·) hb.symm) _ _ h.2⟩
  exact simRel_foldl_choose (fun q hq => hdat q (by
      unfold CSSTower.deadAfter at hq
      simp only [Bool.and_eq_true] at hq
      exact hq.1)) _
    (fun _ hg => hg) (key _ (labU_of_none u hy)) hsel

/-- The relation read on equal states. -/
theorem SimRel.of_eq {u : AInst D.prog → Fin (M + 1)} {d : FQ D.prog → Bool}
    {st₁ st₂ : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st₁' st₂' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M u d st₁ st₁') (e : st₁ = st₂) (e' : st₁' = st₂') : SimRel D M u d st₂ st₂' :=
  e ▸ e' ▸ h

/-- **Locations outside the ancillas keep the relation**, with the lifted choices made after them,
when no dead qubit is read before it is prepared. -/
theorem simRel_plain (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    {u : AInst D.prog → Fin (M + 1)} :
    ∀ (ys : List (Site D.prog × CSSTower.Op (FQ D.prog))) {d : FQ D.prog → Bool}
      {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
      {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)},
      (∀ q, d q = true → isData D.prog q = false) → (∀ y ∈ ys, instOf D.prog y.1 = none) →
      CSSTower.DeadOK ys d → SimRel D M u d st st' →
      SimRel D M u (CSSTower.deadAfter ys d)
        (ys.foldl ((ftS D zf).stepBoth (pullU (D := D) u F) (pullU (D := D) u ω)) st)
        ((ys.flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st')
  | [], _, _, _, _, _, _, h => h.mono fun q hq => by simpa [CSSTower.deadAfter] using hq
  | y :: ys, d, st, st', hdat, hy, hok, h => by
    have h1 := simRel_plain_step (zf := zf) hdat F ω (hy y List.mem_cons_self) hok.1 h
    have h2 := simRel_plain F ω ys (d := CSSTower.deadAfter [y] d)
      (fun q hq => hdat q (by
        unfold CSSTower.deadAfter at hq
        simp only [Bool.and_eq_true] at hq
        exact hq.1))
      (fun y' hy' => hy y' (List.mem_cons_of_mem _ hy'))
      (hok.2.mono fun q hq => by simpa [CSSTower.deadAfter] using hq) h1
    have e : ((y :: ys).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st' =
        (ys.flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω)
          ((expand M y).foldl ((ftN D zf M).stepBoth F ω) st') := by
      rw [List.flatMap_cons]
      exact List.foldl_append
    refine SimRel.of_eq (h2.mono fun q hq => ?_) rfl e.symm
    simp only [CSSTower.deadAfter, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨hq.1.1, hq.1.2, hq.2⟩

/-- **A program acting on data qubits reads no dead qubit**, when no data qubit is dead. -/
theorem deadOK_of_data :
    ∀ (ys : List (Site D.prog × CSSTower.Op (FQ D.prog))) {d : FQ D.prog → Bool},
      (∀ q, d q = true → isData D.prog q = false) →
      (∀ y ∈ ys, ∀ q ∈ y.2.supp, isData D.prog q = true) → CSSTower.DeadOK ys d
  | [], _, _, _ => trivial
  | y :: ys, d, hdat, hy => by
    refine ⟨fun q hq => ?_, deadOK_of_data ys (fun q hq => hdat q ?_)
      fun y' hy' => hy y' (List.mem_cons_of_mem _ hy')⟩
    · cases hdq : d q
      · rfl
      · have := hy y List.mem_cons_self q (CSSTower.Op.reads_subset_supp _ hq)
        rw [hdat q hdq] at this
        cases this
    · simp only [Bool.and_eq_true] at hq
      exact hq.1

end Compile

end AGP
