/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsEC

/-!
# The preparation gadget with attempts

The gadget of a preparation prepares its encoded block with a verifier at its local locations
`0–49` (arXiv:quant-ph/0504218, §§7.2.2, 8.3); in `FT(D)` with attempts (`AGP.Compile.ftN`) these
are repeated once per attempt, and after the location `49` the attempt used is moved into the data
block. This file checks the conditions of `AGP.Compile.simRel_attempts` for the preparation
gadget: the attempt acts on its two blocks, fills the data block, and prepares its blocks before
reading them; the rest of the gadget reads no verifier block.

## Main definitions

* `AGP.Compile.prepIns`: the ancilla of the preparation gadget whose blocks hold a qubit.
* `AGP.Compile.prepVer`: the verifier block of the preparation gadget.

## Main statements

* `AGP.Compile.simRel_prepGad`: **the preparation gadget with attempts keeps the relation of the
  states**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§7.2.2, 8.3, Fig. 12;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit PSt)

/-- **The attempt of the preparation gadget acts on every qubit of the data block.** -/
theorem prepSegA_touch (b : Bool) :
    ∀ i < 7, ∃ a < 50, i ∈ ((prepSegA b).getD a (.restG 0)).qubits := by
  cases b <;> decide +kernel

/-- The locations `50–63` of the preparation gadget, by number. -/
theorem getD_prepSegB (b : Bool) (a : ℕ) :
    (prepSegB b).getD a (.restG 0) = (prepOps b).getD (50 + a) (.restG 0) := by
  simp [prepSegB, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem length_prepSegB (b : Bool) : (prepSegB b).length = 14 := by
  cases b <;> decide +kernel

/-- The local qubits of the locations of the preparation gadget. -/
theorem lt14_of_mem_getD (b : Bool) (a : ℕ) {n : ℕ}
    (hn : n ∈ ((prepOps b).getD a (.restG 0)).qubits) : n < 14 := by
  rw [List.getD_eq_getElem?_getD] at hn
  rcases h : (prepOps b)[a]? with _ | o
  · rw [h] at hn
    simp only [Option.getD_none, Op.qubits, List.mem_singleton] at hn
    omega
  · rw [h, Option.getD_some] at hn
    exact (isCSSOn_prepOps b o (List.mem_of_getElem? h)).1 n hn

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (β : L → Bool) (zf : Lnk P → Bool)

/-- The local qubits of the gadget of a preparation are placed injectively. -/
theorem injOn_prepι (j : L) (b : Bool) (qd : Q) :
    Set.InjOn (at7 (gadBlk (Lk := Lnk P) j b (.prep qd))) {n | n < 14} :=
  (injOn_at7 (A := {0, 1}) fun c hc c' hc' h => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
      simp_all [gadBlk, CSSTower.gb]).mono
    fun n hn => by
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega

/-- The block of a local qubit of the gadget of a preparation: the data block, then the
verifier. -/
theorem at7_gadBlk_prep_fst (j : L) (b : Bool) (qd : Q) {n : ℕ} (hn : n < 14) :
    (at7 (gadBlk (Lk := Lnk P) j b (.prep qd)) n).1 =
      if n < 7 then Sum.inl qd else CSSTower.gb j 0 := by
  simp only [at7, gadBlk]
  by_cases h7 : n < 7
  · simp [h7, Nat.div_eq_of_lt h7]
  · have : n / 7 ≠ 0 := by omega
    simp [h7, this]

/-- **The ancilla of the gadget of the preparation `j` whose blocks hold a qubit.** -/
def prepIns {j : L} (u : PrepAt P j) (qd : Q) (q : FQ P) : Option (AInst P) :=
  if q.1 = Sum.inl qd ∨ q.1 = CSSTower.gb j 0 then some (Sum.inr ⟨j, u⟩) else none

/-- **The verifier block of the gadget of the preparation `j`.** -/
def prepVer (j : L) (q : FQ P) : Bool :=
  decide (q.1 = CSSTower.gb j 0)

theorem prepIns_at7 {j : L} (u : PrepAt P j) (b : Bool) (qd : Q) {n : ℕ} (hn : n < 14) :
    prepIns P u qd (at7 (gadBlk j b (.prep qd)) n) = some (Sum.inr ⟨j, u⟩) := by
  unfold prepIns
  rw [at7_gadBlk_prep_fst P j b qd hn]
  split_ifs <;> simp_all

theorem prepVer_at7 (j : L) (b : Bool) (qd : Q) {n : ℕ} (hn : n < 14) :
    prepVer P j (at7 (gadBlk j b (.prep qd)) n) = decide (7 ≤ n) := by
  unfold prepVer
  rw [at7_gadBlk_prep_fst P j b qd hn]
  by_cases h7 : n < 7
  · simp [h7, CSSTower.gb]
  · simp [h7]
    omega

theorem isData_at7_prep (j : L) (b : Bool) (qd : Q) {n : ℕ} (hn : n < 14) :
    isData P (at7 (gadBlk j b (.prep qd)) n) = decide (n < 7) := by
  unfold isData
  rw [at7_gadBlk_prep_fst P j b qd hn]
  by_cases h7 : n < 7
  · simp [h7]
  · simp [h7, CSSTower.gb]

/-- The location `a` of the attempt of the gadget of the preparation `j` of `qd`, placed. -/
def prepLocA {j : L} (u : PrepAt P j) (qd : Q) (a : ℕ) : Site P × CSSTower.Op (FQ P) :=
  (prepSiteN P u a, ((prepSegA (β j)).getD a (.restG 0)).place (at7 (gadBlk j (β j) (.prep qd))))

/-- The location `50 + a` of the gadget of the preparation `j` of `qd`, placed. -/
def prepLocB {j : L} (u : PrepAt P j) (qd : Q) (a : ℕ) : Site P × CSSTower.Op (FQ P) :=
  (prepSiteN P u (50 + a),
    ((prepSegB (β j)).getD a (.restG 0)).place (at7 (gadBlk j (β j) (.prep qd))))

theorem gadProg_drop {j : L} (u : PrepAt P j) {qd : Q} (hq : P.lookup j = some (.prep qd)) :
    (gadProg P β zf j).drop 50 = (List.range 14).map (prepLocB P β u qd) := by
  have hlen : (gadProg P β zf j).length = 64 := by
    simp [gadProg, gadLen_of_isPrepAt P u.property]
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hi : i < 14 := by simpa using h2
  simp only [List.getElem_drop, gadProg, List.getElem_map, List.getElem_finRange,
    List.getElem_range, siteLoc, siteOp, siteBlk, gadOpAt, gadBlkAt, prepLocB, prepSiteN,
    DagExRec.Site.gad, Fin.cast_mk, hq]
  refine Prod.ext ?_ ?_
  · simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext (by simp [prepLoc, Nat.mod_eq_of_lt (show 50 + i < 64 by omega)])
  · rw [getD_prepSegB]
    rfl

theorem map_prepLocA_split {j : L} (u : PrepAt P j) (qd : Q) :
    (List.range 49).map (prepLocA P β u qd) ++ [prepLocA P β u qd 49] =
      (List.range 50).map (prepLocA P β u qd) := by
  rw [List.range_succ, List.map_append]
  rfl

theorem gadProg_take' {j : L} (u : PrepAt P j) {qd : Q} (hq : P.lookup j = some (.prep qd)) :
    (gadProg P β zf j).take 50 = (List.range 50).map (prepLocA P β u qd) := by
  rw [gadProg_take P β zf u hq, length_prepSegA]
  rfl

/-- **The gadget of the preparation `j`**: its attempt up to the location `48`, the location
`49`, the rest. -/
theorem gadProg_split {j : L} (u : PrepAt P j) {qd : Q} (hq : P.lookup j = some (.prep qd)) :
    gadProg P β zf j = (List.range 49).map (prepLocA P β u qd) ++ [prepLocA P β u qd 49] ++
      (gadProg P β zf j).drop 50 := by
  rw [map_prepLocA_split, ← gadProg_take' P β zf u hq]
  exact (List.take_append_drop 50 _).symm

/-- The rest of the preparation gadget lies outside the ancillas. -/
theorem instOf_prepLocB {j : L} (u : PrepAt P j) (qd : Q) {a : ℕ} (ha : a < 14) :
    instOf P (prepLocB P β u qd a).1 = none := by
  have hg : gadAnc P j (prepLoc u ((50 + a) % 64) (Nat.mod_lt _ (by norm_num))) = none := by
    have hc : ¬ (isPrepAt P j = true ∧
        (prepLoc u ((50 + a) % 64) (Nat.mod_lt _ (by norm_num))).val < 50) := by
      simp only [prepLoc, Nat.mod_eq_of_lt (show 50 + a < 64 by omega)]
      omega
    simp only [gadAnc, hc, dite_false]
  simp only [instOf, prepLocB, prepSiteN, DagExRec.Site.gad, PSWiring.inst1, hg, Option.map_none]

/-- **The attempt of the preparation gadget belongs to its ancilla and acts on its blocks.** -/
theorem instOf_prepLocA {j : L} (u : PrepAt P j) (qd : Q) {a : ℕ} (ha : a < 50) :
    ∃ x, instOf P (prepLocA P β u qd a).1 = some x ∧
      ∀ q ∈ (prepLocA P β u qd a).2.supp, prepIns P u qd q = some x := by
  refine ⟨Sum.inr ⟨j, u⟩, instOf_prepSiteN P u ha, fun q hq => ?_⟩
  obtain ⟨n, hn, rfl⟩ := (mem_supp_place _ _).mp hq
  rw [getD_prepSegA _ ha] at hn
  exact prepIns_at7 P u (β j) qd (lt14_of_mem_getD _ _ hn)

theorem chInst_prepLocA {j : L} (u : PrepAt P j) (qd : Q) {a : ℕ} (ha : a < 49) :
    chInst (prepLocA P β u qd a).1 = [] := by
  have h : a % 64 ≠ 49 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp [prepLocA, prepSiteN, DagExRec.Site.gad, chInst, prepLoc, h]

theorem chInst_prepLocA_49 {j : L} (u : PrepAt P j) (qd : Q) :
    chInst (prepLocA P β u qd 49).1 = [Sum.inr ⟨j, u⟩] := by
  have h : isPrepAt P j = true ∧ (prepLoc u (49 % 64) (Nat.mod_lt _ (by norm_num))).val = 49 :=
    ⟨u.property, rfl⟩
  simp only [prepLocA, prepSiteN, DagExRec.Site.gad, chInst, h, and_self, dite_true]

/-- The sites of the ancilla of the gadget of `j` are sites of the gadget. -/
theorem mem_gadProg_of_instOf {j : L} {u : PrepAt P j} {l : Site P}
    (hl : instOf P l = some (Sum.inr ⟨j, u⟩)) : l ∈ (gadProg P β zf j).map Prod.fst := by
  rw [gadProg_fst]
  rcases l with ⟨k, e⟩ | ⟨j', g⟩
  · simp [instOf, PSWiring.inst1] at hl
  · simp only [instOf, PSWiring.inst1, Option.map_eq_some_iff, Sum.inr.injEq,
      Sigma.mk.injEq] at hl
    obtain ⟨_, -, rfl, -⟩ := hl
    exact List.mem_map.mpr ⟨g, List.mem_finRange g, rfl⟩

/-- **The attempt of the preparation gadget prepares its blocks before reading them.** -/
theorem deadOK_prepLocA {j : L} (u : PrepAt P j) (qd : Q) {d : FQ P → Bool}
    (hd : ∀ n < 14, d (at7 (gadBlk j (β j) (.prep qd)) n) = true) :
    CSSTower.DeadOK ((List.range 50).map (prepLocA P β u qd)) d := by
  refine deadOK_place _ (injOn_prepι P j (β j) qd) (prepSiteN P u)
    (fun a => (prepSegA (β j)).getD a (.restG 0)) _ (fun a ha n hn => ?_) (List.range 14) d
    (fun n hn => ?_) ?_
  · rw [getD_prepSegA _ (List.mem_range.mp ha)] at hn
    exact lt14_of_mem_getD _ _ hn
  · rw [hd n hn]
    simp only [Set.mem_ofPred_eq] at hn
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_range]
    exact ⟨fun _ => hn, fun _ => trivial⟩
  · have e := map_getD_range (prepSegA (β j)) (.restG 0)
    rw [length_prepSegA] at e
    rw [e]
    exact prepSegA_dead (β j)

/-- **The rest of the preparation gadget reads no verifier block.** -/
theorem deadOK_prepLocB {j : L} (u : PrepAt P j) (qd : Q) {d : FQ P → Bool}
    (hd : ∀ n < 14, d (at7 (gadBlk j (β j) (.prep qd)) n) = decide (7 ≤ n)) :
    CSSTower.DeadOK ((List.range 14).map (prepLocB P β u qd)) d := by
  refine deadOK_place _ (injOn_prepι P j (β j) qd) (fun a => prepSiteN P u (50 + a))
    (fun a => (prepSegB (β j)).getD a (.restG 0)) _ (fun a ha n hn => ?_)
    ((List.range 7).map (7 + ·)) d (fun n hn => ?_) ?_
  · rw [getD_prepSegB] at hn
    exact lt14_of_mem_getD _ _ hn
  · simp only [Set.mem_ofPred_eq] at hn
    rw [hd n hn, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.contains_iff_mem, List.mem_map, List.mem_range]
    constructor
    · intro h'
      exact ⟨n - 7, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      omega
  · have e := map_getD_range (prepSegB (β j)) (.restG 0)
    rw [length_prepSegB] at e
    rw [e]
    exact prepSegB_dead (β j)

/-- **The attempt of the preparation gadget prepares its blocks before reading them**, on its
own. -/
theorem deadOK_attProg_prep {j : L} (u : PrepAt P j) {qd : Q}
    (hq : P.lookup j = some (.prep qd)) :
    CSSTower.DeadOK (attProg P β zf (Sum.inr ⟨j, u⟩)) fun _ => true := by
  rw [attProg_prep P β zf u hq, length_prepSegA, List.filter_eq_self.mpr]
  · exact deadOK_prepLocA P β u qd fun _ _ => rfl
  · intro y _
    simp [CSSTower.Op.inside]

/-- **The attempt of the preparation gadget fills the data block.** -/
theorem touch_prepLocA {j : L} (u : PrepAt P j) (qd : Q) (i : Fin 7) :
    ∃ a < 50, (Sum.inl qd, i) ∈ (prepLocA P β u qd a).2.supp := by
  obtain ⟨a, ha, hn⟩ := prepSegA_touch (β j) i i.isLt
  refine ⟨a, ha, (mem_supp_place _ _).mpr ⟨i.val, hn, ?_⟩⟩
  have e1 : i.val / 7 = 0 := Nat.div_eq_of_lt i.isLt
  have e2 : Fin.ofNat 7 i.val = i := Fin.ext (by simp)
  simp only [at7, e1, e2]
  rfl

/-- The data block of the gadget of a preparation. -/
theorem gadBlkAt_zero_of_prep {j : L} {qd : Q} (hq : P.lookup j = some (.prep qd)) :
    gadBlkAt P β j 0 = Sum.inl qd := by
  simp [gadBlkAt, hq, gadBlk]

end Local

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The preparation gadget with attempts keeps the relation of the states** (AGP §8.3): run in
`FT(D)` with attempts, from states related with the attempts used, the gadget of the preparation
`j` leads to states related to those of the gadget in `FT(D)` with the faults of the attempts
used, when nothing is recorded yet at the sites of the gadget. -/
theorem simRel_prepGad (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool) {j : D.L}
    (u : PrepAt D.prog j) {qd : D.Q} (hq : D.prog.lookup j = some (.prep qd))
    {d : FQ D.prog → Bool} (hdat : ∀ q, d q = true → isData D.prog q = false)
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M (usedU zf M F) d st st')
    (hz : ∀ a l, l ∈ (gadProg D.prog D.basis zf j).map Prod.fst →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false) :
    ∃ d', (∀ q, d' q = true → isData D.prog q = false) ∧ SimRel D M (usedU zf M F) d'
      ((gadProg D.prog D.basis zf j).foldl ((ftS D zf).stepBoth
        (pullU (D := D) (usedU zf M F) F) (pullU (D := D) (usedU zf M F) ω)) st)
      (((gadProg D.prog D.basis zf j).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω)
        st') := by
  have hsA := map_prepLocA_split D.prog D.basis u qd
  have hsplit := gadProg_split D.prog D.basis zf u hq
  have hch := chInst_prepLocA_49 D.prog D.basis u qd
  have hb0 := gadBlkAt_zero_of_prep D.prog D.basis hq
  have key := simRel_attempts (zf := zf) F ω ((List.range 49).map (prepLocA D.prog D.basis u qd))
    ((gadProg D.prog D.basis zf j).drop 50) (prepLocA D.prog D.basis u qd 49)
    (prepIns D.prog u qd)
    (fun y hy => by
      rw [hsA] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact instOf_prepLocA D.prog D.basis u qd (List.mem_range.mp ha))
    (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact chInst_prepLocA D.prog D.basis u qd (List.mem_range.mp ha))
    (fun x hx => by
      rw [hch, List.mem_singleton] at hx
      subst hx
      rw [hsA]
      exact gadProg_take' D.prog D.basis zf u hq)
    (fun x hx => by
      rw [hch, List.mem_singleton] at hx
      subst hx
      exact deadOK_attProg_prep D.prog D.basis zf u hq)
    (fun x hx i => by
      rw [hch, List.mem_singleton] at hx
      subst hx
      simp [mvQ, hb0, prepIns])
    (by
      rw [hch]
      exact List.pairwise_singleton _ _)
    (fun y hy => by
      rw [gadProg_drop D.prog D.basis zf u hq] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact instOf_prepLocB D.prog D.basis u qd (List.mem_range.mp ha))
    (d := d) (dB := fun q => (d q && !(prepIns D.prog u qd q).isSome) || prepVer D.prog j q)
    (by
      rw [hsA]
      refine deadOK_prepLocA D.prog D.basis u qd fun n hn => ?_
      simp [prepIns_at7 D.prog u (D.basis j) qd hn])
    (fun q hq' => by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hq'
      rcases hi : prepIns D.prog u qd q with _ | x
      · have hd0 : d q = false := by
          rcases hq'.1 with h' | h'
          · exact h'
          · rw [hi] at h'
            cases h'
        refine ⟨?_, Or.inl rfl⟩
        simp [CSSTower.deadAfter, hd0, hi]
      · have hx := hi
        unfold prepIns at hx
        have hv := hq'.2
        simp only [prepVer, decide_eq_false_iff_not] at hv
        split_ifs at hx with h1
        have hb : q.1 = Sum.inl qd := h1.resolve_right hv
        have hq'' : q = mvQ D.basis (Sum.inr ⟨j, u⟩) q.2 := Prod.ext (by simp [mvQ, hb0, hb]) rfl
        refine ⟨?_, Or.inr ⟨Sum.inr ⟨j, u⟩, by rw [hch]; exact List.mem_singleton_self _, q.2,
          hq''⟩⟩
        obtain ⟨a, ha, hmem⟩ := touch_prepLocA D.prog D.basis u qd q.2
        rw [← hb] at hmem
        unfold CSSTower.deadAfter
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true,
          decide_eq_true_eq]
        refine Or.inr ⟨prepLocA D.prog D.basis u qd a, ?_, hmem⟩
        rw [hsA]
        exact List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
    (fun q hq' => by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hq'
      rcases hq' with hq' | hq'
      · exact hdat q hq'.1
      · simp only [prepVer, decide_eq_true_eq] at hq'
        simp [isData, hq', CSSTower.gb])
    (by
      rw [gadProg_drop D.prog D.basis zf u hq]
      refine deadOK_prepLocB D.prog D.basis u qd fun n hn => ?_
      simp [prepIns_at7 D.prog u (D.basis j) qd hn, prepVer_at7 D.prog j (D.basis j) qd hn])
    h
    (fun x hx a l hl => by
      rw [hch, List.mem_singleton] at hx
      subst hx
      exact hz a l (mem_gadProg_of_instOf D.prog D.basis zf hl))
  refine ⟨_, fun q hq' => ?_, SimRel.of_eq key (congrArg (List.foldl _ st) hsplit.symm)
    (congrArg (fun ys => (List.flatMap (expand M) ys).foldl _ st') hsplit.symm)⟩
  simp only [CSSTower.deadAfter, Bool.and_eq_true, Bool.or_eq_true] at hq'
  rcases hq'.1 with hq' | hq'
  · exact hdat q hq'.1
  · simp only [prepVer, decide_eq_true_eq] at hq'
    simp [isData, hq', CSSTower.gb]

end Compile

end AGP
