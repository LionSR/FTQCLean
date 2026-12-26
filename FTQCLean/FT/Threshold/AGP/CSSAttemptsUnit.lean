/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsPhase

/-!
# `FT(D)` with attempts, gadget by gadget

A gadget with verified ancillas (the EC gadget, the preparation gadget) runs, in `FT(D)` with
`M + 1` attempts per ancilla (`AGP.Compile.ftN`), the attempts of its ancillas, the choices of the
attempts, and the rest of the gadget (arXiv:quant-ph/0504218, §8.3). With the attempts used
(`AGP.Compile.usedU`, the first accepted attempt of every instance or the last one), it acts as
the gadget of `FT(D)` (`AGP.Compile.ftS`) with the faults of the attempts used
(`AGP.Compile.simRel_attempts`), provided the gadget satisfies a list of conditions on its local
locations that the files on the EC and preparation gadgets check.

## Main definitions

* `AGP.Compile.usedU`: the attempts used under the faults of `FT(D)` with attempts.

## Main statements

* `AGP.Compile.acc_attSel_iff`: the choice of an instance accepts an attempt exactly when the
  attempt is accepted (`PSWiring.Acc.Accepted`) under the acceptance `AGP.Compile.accS`.
* `AGP.Compile.choice_attSel`: the choice of an instance is the attempt used.
* `AGP.Compile.simRel_attempts`: a gadget with attempts keeps the relation of the states.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (Select FQ Lnk SelectCircuit PSt LiftRel)

/-- **The verifier of an instance belongs to it.** -/
theorem instOf_verSite {Q L : Type} [DecidableEq Q] [DecidableEq L]
    (P : List (L × CSSTower.Op Q)) (x : AInst P) (i : Fin 7) :
    instOf P (verSite x i) = some x := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · have hi := i.isLt
    have he : ecAncN ((if h then 93 else 86) + i.val) = some h := by
      cases h <;> simp only [ecAncN, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        first | rfl | omega
    simp [verSite, instOf, PSWiring.inst1, DagExRec.Site.ec, ecAnc, he]
  · have hg : gadAnc P j (prepLoc u (43 + i.val) (by omega)) = some u := by
      have hc : isPrepAt P j = true ∧ (prepLoc u (43 + i.val) (by omega)).val < 50 :=
        ⟨u.property, by simp [prepLoc]; omega⟩
      simp only [gadAnc, hc, and_self, dite_true]
    simp [verSite, instOf, PSWiring.inst1, DagExRec.Site.gad, hg]

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

variable (zf M) in
/-- **The attempts used under the faults `F`** of `FT(D)` with attempts: for every instance, its
first accepted attempt, or the last one if none is accepted. -/
noncomputable def usedU (F : LN D.prog M → CSSTower.Fault) : AInst D.prog → Fin (M + 1) :=
  (accS D.prog D.basis zf).used fun t => F (Sum.inl t)

/-- The bases of the copies of a site are its basis in `FT(D)`. -/
theorem basis_ftN_embA (a : Fin (M + 1)) (s : Site D.prog) :
    (ftN D zf M).basis (Sum.inl (embA M a s)) = (ftS D zf).basis s := by
  simp only [ftN, Sum.elim_inl]
  rw [proj_embA]

/-- The pair of runs of a list of locations of `FT(D)` with attempts. -/
noncomputable def runsN (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (xs : List (LN D.prog M × CSSTower.Op (QN D.prog M)))
    (st : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)) :
    PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M) :=
  (CSSTower.run (fun l => (ftN D zf M).basis l) xs (fun l => (F l).1) ω st.1,
    CSSTower.run (fun l => !(ftN D zf M).basis l) xs (fun l => (F l).2) ω st.2)

/-- **The verifier of an attempt in `FT(D)` with attempts records the word of the attempt run
alone**, with the faults and the tape of that attempt. -/
theorem recOf_verSite (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (x : AInst D.prog) (hok : CSSTower.DeadOK (attProg D.prog D.basis zf x) fun _ => true)
    (st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M))
    (hz : ∀ a l, instOf D.prog l = some x →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false)
    (a : Fin (M + 1)) (i : Fin 7) :
    (ftN D zf M).recOf (runsN (zf := zf) F ω
        ((segOf D.prog D.basis zf x).flatMap (expand M)) st')
        (Sum.inl (embA M a (verSite x i))) =
      verWord D.prog D.basis zf x (fun s => F (Sum.inl (embA M a s)))
        (fun s => ω (Sum.inl (embA M a s))) i := by
  have hl : instOf D.prog (verSite x i) = some x := instOf_verSite D.prog x i
  have r1 := rec_attempt x a (segOf D.prog D.basis zf x) hok
    (β₁ := sBasis D.prog D.basis zf) (F₁ := fun s => (F (Sum.inl (embA M a s))).1)
    (ω₁ := fun s => ω (Sum.inl (embA M a s))) (β₂ := fun l => (ftN D zf M).basis l)
    (F₂ := fun l => (F l).1) (ω₂ := ω) (fun s => basis_ftN_embA a s) (fun _ => rfl)
    (fun _ => rfl) (s₂ := st'.1) (fun l hl => (hz a l hl).1) hl
  have r2 := rec_attempt x a (segOf D.prog D.basis zf x) hok
    (β₁ := fun s => !sBasis D.prog D.basis zf s)
    (F₁ := fun s => (F (Sum.inl (embA M a s))).2)
    (ω₁ := fun s => ω (Sum.inl (embA M a s))) (β₂ := fun l => !(ftN D zf M).basis l)
    (F₂ := fun l => (F l).2) (ω₂ := ω) (fun s => by rw [basis_ftN_embA a s]; rfl)
    (fun _ => rfl) (fun _ => rfl) (s₂ := st'.2) (fun l hl => (hz a l hl).2) hl
  have hb := basis_ftN_embA (zf := zf) a (verSite x i)
  unfold verWord runAtt
  change (if (ftN D zf M).basis (Sum.inl (embA M a (verSite x i))) then _ else _) = _
  rw [hb]
  change (if sBasis D.prog D.basis zf (verSite x i) then _ else _) = _
  split
  · exact r2.symm
  · exact r1.symm

/-- **The choice of an instance accepts an attempt exactly when the attempt is accepted**: the
verifier of the attempt records the word of the attempt run alone, whose acceptance does not
depend on the tape. -/
theorem acc_attSel_iff (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (x : AInst D.prog) (hok : CSSTower.DeadOK (attProg D.prog D.basis zf x) fun _ => true)
    (st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M))
    (hz : ∀ a l, instOf D.prog l = some x →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false)
    (a : Fin (M + 1)) :
    (attSel M D.basis x).acc a ((ftN D zf M).recOf (runsN (zf := zf) F ω
        ((segOf D.prog D.basis zf x).flatMap (expand M)) st')) = true ↔
      (accS D.prog D.basis zf).Accepted (fun t => F (Sum.inl t)) x a := by
  have hw : (fun i => (ftN D zf M).recOf (runsN (zf := zf) F ω
      ((segOf D.prog D.basis zf x).flatMap (expand M)) st') (Sum.inl (embA M a (verSite x i)))) =
      verWord D.prog D.basis zf x (fun s => F (Sum.inl (embA M a s)))
        (fun s => ω (Sum.inl (embA M a s))) :=
    funext fun i => recOf_verSite F ω x hok st' hz a i
  change accW (fun i => (ftN D zf M).recOf (runsN (zf := zf) F ω
      ((segOf D.prog D.basis zf x).flatMap (expand M)) st') (Sum.inl (embA M a (verSite x i)))) =
    true ↔ _
  rw [hw, accW_verWord_tape]
  rfl

/-- **The choice of an instance is the attempt used.** -/
theorem choice_attSel (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (x : AInst D.prog) (hok : CSSTower.DeadOK (attProg D.prog D.basis zf x) fun _ => true)
    (st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M))
    (hz : ∀ a l, instOf D.prog l = some x →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false) :
    (attSel M D.basis x).choice ((ftN D zf M).recOf (runsN (zf := zf) F ω
        ((segOf D.prog D.basis zf x).flatMap (expand M)) st')) = usedU zf M F x :=
  find_getD_eq_used (accS D.prog D.basis zf) _ x _ fun a => acc_attSel_iff F ω x hok st' hz a

/-- The copies of the last location of the attempts, the last copy apart. -/
theorem expand_eq_last {y : Site D.prog × CSSTower.Op (FQ D.prog)} {x : AInst D.prog}
    (hx : instOf D.prog y.1 = some x) :
    expand M y = (List.finRange M).map (fun a => (Sum.inl (embA M a.castSucc y.1),
        y.2.map (attQ x a.castSucc) (attQ_injective x a.castSucc))) ++
      [(Sum.inl (embA M (Fin.last M) y.1),
        y.2.map (attQ x (Fin.last M)) (attQ_injective x (Fin.last M)))] := by
  rw [expand_of_some hx, List.finRange_succ_last, List.map_append, List.map_map]
  rfl

/-- **On the attempts `FT(D)` with attempts runs the copies and then makes the choices of the
instances chosen after the last location.** -/
theorem foldl_ftN_seg (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (segA' : List (Site D.prog × CSSTower.Op (FQ D.prog)))
    (z : Site D.prog × CSSTower.Op (FQ D.prog))
    (hA : ∀ y ∈ segA' ++ [z], instOf D.prog y.1 ≠ none) (hA' : ∀ y ∈ segA', chInst y.1 = [])
    (st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)) :
    ((segA' ++ [z]).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st' =
      ((chInst z.1).map (attSel M D.basis)).foldl (ftN D zf M).choose
        (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st') := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hA z (by simp))
  have hE : ∀ y ∈ segA' ++ [z], (ftS D zf).sel y.1 = [] := fun y hy =>
    ftSel_eq_nil D.prog D.sel D.basis zf (hA y hy)
  have hL : (segA' ++ [z]).flatMap (expand M) =
      (segA'.flatMap (expand M) ++ (List.finRange M).map (fun a =>
        (Sum.inl (embA M a.castSucc z.1), z.2.map (attQ x a.castSucc)
          (attQ_injective x a.castSucc)))) ++
      [(Sum.inl (embA M (Fin.last M) z.1),
        z.2.map (attQ x (Fin.last M)) (attQ_injective x (Fin.last M)))] := by
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      expand_eq_last hx, List.append_assoc]
  have hsel : ∀ w ∈ segA'.flatMap (expand M) ++ (List.finRange M).map (fun a =>
      (Sum.inl (embA M a.castSucc z.1), z.2.map (attQ x a.castSucc)
        (attQ_injective x a.castSucc))), (ftN D zf M).sel w.1 = [] := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨y, hy, hwy⟩ := List.mem_flatMap.mp hw
      obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp (hA y (by simp [hy]))
      rw [expand_of_some hx'] at hwy
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hwy
      by_cases ha : a.val = M
      · have e : a = Fin.last M := Fin.ext ha
        subst e
        refine (selN_of_some_last D.basis (ftS D zf).sel hx').trans ?_
        rw [hA' y hy, hE y (by simp [hy])]
        rfl
      · exact selN_of_some_ne D.basis (ftS D zf).sel hx' ha
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
      exact selN_of_some_ne D.basis (ftS D zf).sel hx (by simp; omega)
  have hlast : (ftN D zf M).sel (Sum.inl (embA M (Fin.last M) z.1)) =
      (chInst z.1).map (attSel M D.basis) := by
    refine (selN_of_some_last D.basis (ftS D zf).sel hx).trans ?_
    rw [hE z (by simp)]
    exact List.append_nil _
  have key := SelectCircuit.foldl_stepBoth_append_single (ftN D zf M) F ω _
    (Sum.inl (embA M (Fin.last M) z.1), z.2.map (attQ x (Fin.last M))
      (attQ_injective x (Fin.last M))) hsel st'
  rw [hL]
  refine key.trans ?_
  rw [hlast]
  rfl

/-- **A gadget with attempts keeps the relation of the states**, with the attempts used: the
attempts `segA' ++ [z]` of its ancillas, whose instances are chosen after `z`, each location acting
on qubits of its own instance (`ins`), followed by the rest `segB` of the gadget, outside the
ancillas. The conditions: the attempts prepare the qubits of the instances before reading them,
and the attempt of every instance chosen does so on its own; the blocks filled are qubits of
their instances, distinct for distinct instances; a qubit that is not dead after the moves is not
dead after the attempts, and of no instance or filled; qubits dead after the moves are not data
qubits, and the rest reads none of them; nothing is recorded yet at the copies of the instances
chosen. -/
theorem simRel_attempts (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (segA' segB : List (Site D.prog × CSSTower.Op (FQ D.prog)))
    (z : Site D.prog × CSSTower.Op (FQ D.prog)) (ins : FQ D.prog → Option (AInst D.prog))
    (hA : ∀ y ∈ segA' ++ [z], ∃ x, instOf D.prog y.1 = some x ∧ ∀ q ∈ y.2.supp, ins q = some x)
    (hA' : ∀ y ∈ segA', chInst y.1 = [])
    (hseg : ∀ x ∈ chInst z.1, segOf D.prog D.basis zf x = segA' ++ [z])
    (hokx : ∀ x ∈ chInst z.1, CSSTower.DeadOK (attProg D.prog D.basis zf x) fun _ => true)
    (hslot : ∀ x ∈ chInst z.1, ∀ i, ins (mvQ D.basis x i) = some x)
    (hpw : (chInst z.1).Pairwise fun x x' => ∀ i i', mvQ D.basis x i ≠ mvQ D.basis x' i')
    (hB : ∀ y ∈ segB, instOf D.prog y.1 = none) {d dB : FQ D.prog → Bool}
    (hokA : CSSTower.DeadOK (segA' ++ [z]) fun q => d q || (ins q).isSome)
    (hdB : ∀ q, dB q = false →
      CSSTower.deadAfter (segA' ++ [z]) (fun q => d q || (ins q).isSome) q = false ∧
        (ins q = none ∨ ∃ x ∈ chInst z.1, ∃ i, q = mvQ D.basis x i))
    (hdatB : ∀ q, dB q = true → isData D.prog q = false) (hokB : CSSTower.DeadOK segB dB)
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M (usedU zf M F) d st st')
    (hz : ∀ x ∈ chInst z.1, ∀ a l, instOf D.prog l = some x →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false) :
    SimRel D M (usedU zf M F) (CSSTower.deadAfter segB dB)
      ((segA' ++ [z] ++ segB).foldl ((ftS D zf).stepBoth (pullU (D := D) (usedU zf M F) F)
        (pullU (D := D) (usedU zf M F) ω)) st)
      (((segA' ++ [z] ++ segB).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st') := by
  have hne : ∀ y ∈ segA' ++ [z], instOf D.prog y.1 ≠ none := fun y hy => by
    obtain ⟨x, hx, -⟩ := hA y hy
    rw [hx]
    exact Option.some_ne_none x
  have eE := SelectCircuit.foldl_stepBoth_of_sel_nil (ftS D zf)
    (pullU (D := D) (usedU zf M F) F) (pullU (D := D) (usedU zf M F) ω) (segA' ++ [z])
    (fun y hy => ftSel_eq_nil D.prog D.sel D.basis zf (hne y hy)) st
  have eN := foldl_ftN_seg (zf := zf) F ω segA' z hne hA' st'
  have init : ∀ (s₁ : PSt (FQ D.prog) (Site D.prog)) (s₂ : PSt (QN D.prog M) (LN D.prog M)),
      LiftRel Sum.inl (labU (usedU zf M F)) (fun _ => True) d s₁ s₂ →
      LiftRel (attMap (usedU zf M F) ins) (labU (usedU zf M F)) (fun _ => True)
        (fun q => d q || (ins q).isSome) s₁ s₂ := by
    intro s₁ s₂ hr
    refine ⟨fun q hq => ?_, hr.2⟩
    rcases hi : ins q with _ | x
    · simp only [hi, Option.isSome_none, Bool.or_false] at hq
      rw [attMap_of_none _ hi]
      exact hr.1 q hq
    · simp [hi] at hq
  have p1 := liftRel_phase (usedU zf M F) ins (segA' ++ [z]) hA _ hokA
    (β₁ := (ftS D zf).basis) (F₁ := fun l => (pullU (D := D) (usedU zf M F) F l).1)
    (ω₁ := pullU (D := D) (usedU zf M F) ω) (β₂ := fun l => (ftN D zf M).basis l)
    (F₂ := fun l => (F l).1) (ω₂ := ω) (basis_ftN_labU (usedU zf M F)) (fun _ => rfl)
    (fun _ => rfl) (init _ _ h.1)
  have p2 := liftRel_phase (usedU zf M F) ins (segA' ++ [z]) hA _ hokA
    (β₁ := fun l => !(ftS D zf).basis l) (F₁ := fun l => (pullU (D := D) (usedU zf M F) F l).2)
    (ω₁ := pullU (D := D) (usedU zf M F) ω) (β₂ := fun l => !(ftN D zf M).basis l)
    (F₂ := fun l => (F l).2) (ω₂ := ω)
    (fun s => congrArg (!·) (basis_ftN_labU (usedU zf M F) s)) (fun _ => rfl)
    (fun _ => rfl) (init _ _ h.2)
  have hc : ∀ x ∈ chInst z.1, (attSel M D.basis x).choice ((ftN D zf M).recOf
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')) = usedU zf M F x :=
    fun x hx => by
      have := choice_attSel (zf := zf) F ω x (hokx x hx) st' (hz x hx)
      rw [hseg x hx] at this
      exact this
  have eM := SelectCircuit.foldl_choose_eq (ftN D zf M)
    (fun g => g.choice ((ftN D zf M).recOf
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')))
    ((chInst z.1).map (attSel M D.basis))
    (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st') fun _ _ => rfl
  have m1 := foldl_move_attSel D.basis (fun x => (attSel M D.basis x).choice
    ((ftN D zf M).recOf (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')))
    (chInst z.1) hpw (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st').1
  have m2 := foldl_move_attSel D.basis (fun x => (attSel M D.basis x).choice
    ((ftN D zf M).recOf (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')))
    (chInst z.1) hpw (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st').2
  have f1 := (congrArg Prod.fst eM).trans ((SelectCircuit.foldl_moveBoth_fst (ftN D zf M) _ _
    _).trans List.foldl_map)
  have f2 := (congrArg Prod.snd eM).trans ((SelectCircuit.foldl_moveBoth_snd (ftN D zf M) _ _
    _).trans List.foldl_map)
  have q1 := liftRel_moves D.basis (usedU zf M F) ins (chInst z.1) hslot hdB p1
    (s₂' := (((chInst z.1).map (attSel M D.basis)).foldl (ftN D zf M).choose
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')).1)
    (fun x hx i => (congrArg (fun s => s.v (Sum.inl (mvQ D.basis x i))) f1).trans
      ((m1.1 x hx i).trans (congrArg (fun a => (runsN (zf := zf) F ω
        ((segA' ++ [z]).flatMap (expand M)) st').1.v (attQ x a (mvQ D.basis x i))) (hc x hx))))
    (fun q hq => (congrArg (fun s => s.v (Sum.inl q)) f1).trans (m1.2.1 q hq))
    ((congrArg PSt.r f1).trans m1.2.2.2)
  have q2 := liftRel_moves D.basis (usedU zf M F) ins (chInst z.1) hslot hdB p2
    (s₂' := (((chInst z.1).map (attSel M D.basis)).foldl (ftN D zf M).choose
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')).2)
    (fun x hx i => (congrArg (fun s => s.v (Sum.inl (mvQ D.basis x i))) f2).trans
      ((m2.1 x hx i).trans (congrArg (fun a => (runsN (zf := zf) F ω
        ((segA' ++ [z]).flatMap (expand M)) st').2.v (attQ x a (mvQ D.basis x i))) (hc x hx))))
    (fun q hq => (congrArg (fun s => s.v (Sum.inl q)) f2).trans (m2.2.1 q hq))
    ((congrArg PSt.r f2).trans m2.2.2.2)
  have fin := simRel_plain (zf := zf) F ω segB hdatB hB hokB (st := (segA' ++ [z]).foldl
    ((ftS D zf).stepBoth (pullU (D := D) (usedU zf M F) F) (pullU (D := D) (usedU zf M F) ω)) st)
    (st' := ((segA' ++ [z]).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st')
    (SimRel.of_eq ⟨q1.mono fun _ h => h, q2.mono fun _ h => h⟩ eE.symm eN.symm)
  refine SimRel.of_eq fin List.foldl_append.symm ?_
  have e := List.flatMap_append (f := expand M) (xs := segA' ++ [z]) (ys := segB)
  rw [e]
  exact List.foldl_append.symm

end Compile

end AGP
