/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Outcome
import FTQCLean.FT.Threshold.AGP.Attempts.Shape

/-!
# The choices of the simulation with attempts do not depend on the tape

The simulation `FT(D)` with `M + 1` attempts per verified ancilla (`AGP.Compile.ftN`) makes two
kinds of choices. The choice of an ancilla takes its first accepted attempt, else its last; the
attempts of the ancilla form one part of the program, and the verifier of an attempt records the
word of the attempt run alone, whose acceptance does not depend on the tape
(`AGP.Compile.choice_attSel_record`). A choice of `D`, encoded, reads the records of the attempts
used, which are those of `FT(D)` with one attempt per ancilla at the faults of the attempts used
(`AGP.Compile.choice_liftSel_record`). So the choices of `FT(D)` with attempts do not depend on the
tape when those of `FT(D)` do not (`AGP.Compile.tapeFree_ftN`), and the choices of every level of
the tower do not depend on the tape.

## Main statements

* `CSSTower.SelectCircuit.record_eq_of_split`: the record at a location of a part of the program.
* `AGP.Compile.exists_split_segOf`: the attempts of an ancilla are one part of `FT(D)`.
* `AGP.Compile.choice_attSel_record`: the choice of an ancilla is its attempt used.
* `AGP.Compile.tapeFree_ftN`: **the choices of `FT(D)` with attempts do not depend on the tape**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

namespace CSSTower

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- **The record of a part of the program**: at a location of the part `S` of the program
`A ++ S ++ B` that `B` does not carry, the record of the run is the record after `S`. -/
theorem record_eq_of_split {A S B : List (C.L × Op C.Q)} (h : C.prog = A ++ S ++ B)
    (F : C.L → Fault) (ω : C.L → Bool) {l : C.L} (hl : l ∉ B.map Prod.fst) :
    C.record F ω l =
      C.recOf (S.foldl (C.stepBoth F ω) (A.foldl (C.stepBoth F ω) (0, 0))) l := by
  obtain ⟨e1, e2⟩ := C.foldl_stepBoth_fst_r F ω B
    (S.foldl (C.stepBoth F ω) (A.foldl (C.stepBoth F ω) (0, 0))) hl
  unfold record run recOf
  rw [h, List.foldl_append, List.foldl_append, e1, e2]

end SelectCircuit

end CSSTower

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select Fault)

/-- The images of a member of a list form a part of the joined images. -/
theorem infix_flatMap_of_mem {α γ : Type*} {f : α → List γ} {l : List α} {a : α} (h : a ∈ l) :
    f a <:+: l.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  refine ⟨s.flatMap f, t.flatMap f, ?_⟩
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-! ### The attempts of an ancilla -/

section Seg

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (β : L → Bool) (zf : Lnk P → Bool)

/-- **The attempts of an ancilla are one part of `FT(D)`**: the locations `segA' ++ [z]` of its
attempts, all of them sites of ancillas, with no choice after them but after the last, contain
every site of the ancilla, and the attempt of the ancilla prepares its blocks before reading
them. -/
theorem exists_split_segOf (hc : ∀ l : L, l ∈ P.map Prod.fst) (x : AInst P) :
    ∃ (A B segA' : List (Site P × CSSTower.Op (FQ P))) (z : Site P × CSSTower.Op (FQ P)),
      ftProg P β zf = A ++ (segA' ++ [z]) ++ B ∧ segOf P β zf x = segA' ++ [z] ∧
      (∀ y ∈ segA' ++ [z], instOf P y.1 ≠ none) ∧ (∀ y ∈ segA', chInst y.1 = []) ∧
      (∀ l, instOf P l = some x → l ∈ (segA' ++ [z]).map Prod.fst) ∧
      CSSTower.DeadOK (attProg P β zf x) fun _ => true := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · obtain ⟨y, hy, hy1, hq⟩ := CSSTower.exists_mem_of_isLink k.property
    have hk : ecProg P β zf k <:+: DagExRec.trailingECs (ecProg P β zf) y.1 y.2.supp := by
      obtain ⟨⟨j', q⟩, hl⟩ := k
      dsimp only at hy1 hq
      subst hy1
      unfold DagExRec.trailingECs
      refine List.IsInfix.trans ?_ (infix_flatMap_of_mem hq)
      simp only [hl, ↓reduceDIte, List.infix_refl]
    have hinf : ecProg P β zf k <:+: ftProg P β zf :=
      hk.trans ((List.suffix_append (gadProg P β zf y.1) _).isInfix.trans
        (infix_flatMap_of_mem (f := fun x => gadProg P β zf x.1 ++
          DagExRec.trailingECs (ecProg P β zf) x.1 x.2.supp) hy))
    obtain ⟨A, B₀, hAB⟩ := hinf
    refine ⟨A, (ecProg P β zf k).drop 100 ++ B₀, (List.range 99).map (ecLocA P zf k),
      ecLocA P zf k 99, ?_, ?_, ?_, ?_, ?_, deadOK_attProg_ec P β zf k h⟩
    · rw [← hAB]
      conv_lhs => rw [ecProg_split P β zf k]
      simp only [List.append_assoc]
    · rw [segOf_ec, map_ecLocA_split]
    · intro y hy
      rw [map_ecLocA_split] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      obtain ⟨x, hx, -⟩ := instOf_ecLocA P zf k (List.mem_range.mp ha)
      rw [hx]
      exact Option.some_ne_none x
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact chInst_ecLocA P zf k (List.mem_range.mp ha)
    · intro l hl
      have hm := mem_ecProg_of_instOf P β zf hl
      rw [ecProg_split P β zf k, List.map_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hm
      · rw [ecProg_drop] at hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        rw [instOf_ecLocB P zf k (List.mem_range.mp ha)] at hl
        cases hl
  · obtain ⟨qd, hq⟩ : ∃ qd, P.lookup j = some (.prep qd) := by
      have hu := u.property
      unfold isPrepAt at hu
      split at hu
      · exact ⟨_, by assumption⟩
      · cases hu
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp (hc j)
    have hinf : gadProg P β zf j <:+: ftProg P β zf := by
      have h1 := (List.prefix_append (gadProg P β zf y.1)
        (DagExRec.trailingECs (ecProg P β zf) y.1 y.2.supp)).isInfix.trans
        (infix_flatMap_of_mem (f := fun x => gadProg P β zf x.1 ++
          DagExRec.trailingECs (ecProg P β zf) x.1 x.2.supp) hy)
      rw [hy1] at h1
      exact h1
    obtain ⟨A, B₀, hAB⟩ := hinf
    refine ⟨A, (gadProg P β zf j).drop 50 ++ B₀, (List.range 49).map (prepLocA P β u qd),
      prepLocA P β u qd 49, ?_, ?_, ?_, ?_, ?_, deadOK_attProg_prep P β zf u hq⟩
    · rw [← hAB]
      conv_lhs => rw [gadProg_split P β zf u hq]
      simp only [List.append_assoc]
    · change (gadProg P β zf j).take 50 = _
      rw [gadProg_take' P β zf u hq, map_prepLocA_split]
    · intro y hy
      rw [map_prepLocA_split] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      obtain ⟨x, hx, -⟩ := instOf_prepLocA P β u qd (List.mem_range.mp ha)
      rw [hx]
      exact Option.some_ne_none x
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact chInst_prepLocA P β u qd (List.mem_range.mp ha)
    · intro l hl
      have hm := mem_gadProg_of_instOf P β zf hl
      rw [gadProg_split P β zf u hq, List.map_append, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hm
      · rw [gadProg_drop P β zf u hq] at hm
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        rw [instOf_prepLocB P β u qd (List.mem_range.mp ha)] at hl
        cases hl

end Seg

/-! ### The choices of `FT(D)` with attempts -/

section Tape

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The choice of an ancilla of `FT(D)` with attempts is its attempt used** (AGP §8.3): its
first accepted attempt, else its last, whatever the tape. -/
theorem choice_attSel_record (F : LN D.prog M → Fault) (ω : LN D.prog M → Bool)
    (x : AInst D.prog) :
    (attSel M D.basis x).choice ((ftN D zf M).record F ω) = usedU zf M F x := by
  obtain ⟨A, B, segA', z, hP, hseg, hA, hA', hmem, hok⟩ :=
    exists_split_segOf D.prog D.basis zf D.complete x
  obtain ⟨B', hprog⟩ : ∃ B' : List (LN D.prog M × CSSTower.Op (QN D.prog M)),
      (ftN D zf M).prog = A.flatMap (expand M) ++ (segA' ++ [z]).flatMap (expand M) ++ B' := by
    refine ⟨B.flatMap (expand M) ++ (A ++ (segA' ++ [z]) ++ B).flatMap
      fun y => (chInst y.1).flatMap (phOf M D.basis), ?_⟩
    rw [ftN_prog]
    unfold progN
    rw [hP]
    simp only [List.flatMap_append, List.append_assoc]
    rfl
  have hnd : ((A.flatMap (expand M) ++ (segA' ++ [z]).flatMap (expand M) ++ B').map
      Prod.fst).Nodup := by
    have h := (ftN D zf M).nodup
    rw [hprog] at h
    exact h
  rw [List.map_append, List.map_append] at hnd
  have hdA := List.disjoint_of_nodup_append (List.nodup_append.mp hnd).1
  have hdB := List.disjoint_of_nodup_append hnd
  have hin : ∀ a l, instOf D.prog l = some x → (Sum.inl (embA M a l) : LN D.prog M) ∈
      ((segA' ++ [z]).flatMap (expand M)).map Prod.fst := by
    intro a l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hmem l hl)
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
    rw [expand_of_some hl, List.map_map]
    exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
  set st' := (A.flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) (0, 0) with hst'
  have hz : ∀ a l, instOf D.prog l = some x →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false :=
    fun a l hl => (ftN D zf M).foldl_stepBoth_fst_r F ω _ (0, 0)
      fun hmA => hdA hmA (hin a l hl)
  have hseg' := foldl_ftN_seg (zf := zf) F ω segA' z hA hA' st'
  have m1 : (((chInst z.1).map (attSel M D.basis)).foldl (ftN D zf M).choose
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')).1.r =
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st').1.r :=
    ((ftN D zf M).foldl_moveBoth_fst_r (fun g st => g.choice ((ftN D zf M).recOf st)) _ _).1
  have m2 : (((chInst z.1).map (attSel M D.basis)).foldl (ftN D zf M).choose
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st')).2.r =
      (runsN (zf := zf) F ω ((segA' ++ [z]).flatMap (expand M)) st').2.r :=
    ((ftN D zf M).foldl_moveBoth_fst_r (fun g st => g.choice ((ftN D zf M).recOf st)) _ _).2
  have hc := choice_attSel (zf := zf) F ω x hok st' hz
  rw [hseg] at hc
  refine Eq.trans (Select.choice_congr _ fun l hl => ?_) hc
  obtain ⟨a, -, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
  have hmem' := hin a (verSite x i) (instOf_verSite D.prog x i)
  refine ((ftN D zf M).record_eq_of_split hprog F ω fun hB =>
    hdB (List.mem_append_right _ hmem') hB).trans ?_
  rw [← hst', hseg']
  unfold SelectCircuit.recOf
  rw [m1, m2]

/-- **The records of `FT(D)` with attempts outside the ancillas, read at the attempt `0`, are
those of `FT(D)` at the faults and the tape of the attempts used.** -/
theorem agreeOff_record_ftN (F : LN D.prog M → Fault) (ω : LN D.prog M → Bool) :
    AgreeOff D.prog ((ftS D zf).record (pullU (D := D) (usedU zf M F) F)
        (pullU (D := D) (usedU zf M F) ω))
      (fun s => (ftN D zf M).record F ω (Sum.inl (embA M 0 s))) := by
  obtain ⟨d, h⟩ := simRel_run (zf := zf) F ω
  have hag := recOf_agreeOff (zf := zf) h
  set st' := ((ftProg D.prog D.basis zf).flatMap (expand M)).foldl
    ((ftN D zf M).stepBoth F ω) (0, 0)
  have hrun : (ftN D zf M).run F ω = ((ftProg D.prog D.basis zf).flatMap fun y =>
      (chInst y.1).flatMap (phOf M D.basis)).foldl ((ftN D zf M).stepBoth F ω) st' :=
    List.foldl_append
  intro s hs
  have hnm : (Sum.inl (embA M 0 s) : LN D.prog M) ∉ ((ftProg D.prog D.basis zf).flatMap
      fun y => (chInst y.1).flatMap (phOf M D.basis)).map Prod.fst := by
    intro hm
    simp only [List.map_flatMap, List.mem_flatMap] at hm
    obtain ⟨y, -, x, -, hx⟩ := hm
    obtain ⟨a, i, e⟩ := mem_phOf_fst D.basis hx
    cases e
  obtain ⟨e1, e2⟩ := SelectCircuit.foldl_stepBoth_fst_r (ftN D zf M) F ω _ st' hnm
  have hrec : (ftN D zf M).record F ω (Sum.inl (embA M 0 s)) =
      (ftN D zf M).recOf st' (Sum.inl (embA M 0 s)) := by
    unfold SelectCircuit.record SelectCircuit.recOf
    rw [hrun, e1, e2]
  exact (hag s hs).trans hrec.symm

/-- **A choice of `D`, encoded, reads the records of `FT(D)` at the faults and the tape of the
attempts used.** -/
theorem choice_liftSel_record {s : Site D.prog} {g : Select (FQ D.prog) (Site D.prog)}
    (hg : g ∈ (ftS D zf).sel s) (F : LN D.prog M → Fault) (ω : LN D.prog M → Bool) :
    (liftSel M g).choice ((ftN D zf M).record F ω) =
      g.choice ((ftS D zf).record (pullU (D := D) (usedU zf M F) F)
        (pullU (D := D) (usedU zf M F) ω)) := by
  change ((List.finRange (g.N + 1)).find? fun i =>
      g.acc i fun s => (ftN D zf M).record F ω (Sum.inl (embA M 0 s))).getD (Fin.last g.N) =
    ((List.finRange (g.N + 1)).find? fun i => g.acc i ((ftS D zf).record
      (pullU (D := D) (usedU zf M F) F) (pullU (D := D) (usedU zf M F) ω))).getD (Fin.last g.N)
  have he : (fun i => g.acc i fun s => (ftN D zf M).record F ω (Sum.inl (embA M 0 s))) =
      fun i => g.acc i ((ftS D zf).record (pullU (D := D) (usedU zf M F) F)
        (pullU (D := D) (usedU zf M F) ω)) := funext fun i =>
    (acc_ftSel_congr D.prog D.sel D.basis zf D.nodup hg i (agreeOff_record_ftN F ω)).symm
  rw [he]

/-- **The choices of `FT(D)` with attempts do not depend on the tape** when those of `FT(D)` do
not (P. Aliferis, D. Gottesman and J. Preskill, §8.3): the choice of an ancilla is its attempt
used, and a choice of `D` reads the records of `FT(D)` at the attempts used. -/
theorem tapeFree_ftN (hT : (ftS D zf).TapeFree) : (ftN D zf M).TapeFree := by
  intro F ω x _ g hg
  rcases sel_cases hg with ⟨x', -, rfl⟩ | ⟨x', s, hs, -, g₀, hg₀, rfl⟩
  · exact (choice_attSel_record F ω x').trans (choice_attSel_record F 0 x').symm
  · have hgs : encSel D.prog D.sel D.basis zf x' g₀ ∈ (ftS D zf).sel s :=
      mem_ftSel.mpr ⟨x', hs, g₀, hg₀, rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((ftS D zf).complete s)
    exact (choice_liftSel_record hgs F ω).trans
      ((hT _ _ y hy _ hgs).trans (choice_liftSel_record hgs F 0).symm)

end Tape

end Compile

end AGP
