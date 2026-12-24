/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsUnit

/-!
# The EC gadget with attempts

The EC gadget of a link prepares its `|0̄⟩` and `|+̄⟩` ancillas at its local locations `0–99`
(arXiv:quant-ph/0504218, §§6.2, 8.3); in `FT(D)` with attempts (`AGP.Compile.ftN`) these are
repeated once per attempt, and after the location `99` the attempt used of each ancilla is moved
into its ancilla block. This file checks the conditions of `AGP.Compile.simRel_attempts` for the
EC gadget: the attempts act on the blocks of their own ancilla, fill the ancilla blocks, and
prepare their blocks before reading them; the rest of the gadget reads no verifier block.

## Main definitions

* `AGP.Compile.ecIns`: the ancilla of the EC gadget whose blocks hold a qubit.
* `AGP.Compile.ecVer`: the verifier blocks of the EC gadget.

## Main statements

* `AGP.Compile.simRel_ecProg`: **the EC gadget with attempts keeps the relation of the states**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 8.3, Fig. 7;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit PSt)

/-- **The attempts of the EC gadget act on every qubit of the ancilla blocks they fill** (local
qubits `14–20` and `28–34`). -/
theorem ecSegA_touch (z : Bool) :
    ∀ i < 7, (∃ a < 100, 14 + i ∈ ((ecSegA z).getD a (.restG 0)).qubits) ∧
      ∃ a < 100, 28 + i ∈ ((ecSegA z).getD a (.restG 0)).qubits := by
  cases z <;> decide +kernel

/-- A list is the list of its entries. -/
theorem map_getD_range {α : Type} (l : List α) (x : α) :
    (List.range l.length).map (fun a => l.getD a x) = l :=
  List.ext_getElem (by simp) fun i _ h2 => by simp [List.getElem?_eq_getElem h2]

/-- The locations `100–155` of the EC gadget, by number. -/
theorem getD_ecSegB (z : Bool) (a : ℕ) :
    (ecSegB z).getD a (.restG 0) = (ecS 0 0 z).getD (100 + a) (.restG 0) := by
  simp [ecSegB, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem length_ecSegB (z : Bool) : (ecSegB z).length = 56 := by
  simp [ecSegB, AGP.length_ecS]

/-- The local qubits of the locations of the EC gadget. -/
theorem ecU_of_mem_getD (z : Bool) {a : ℕ} (ha : a < 156) {n : ℕ}
    (hn : n ∈ ((ecS 0 0 z).getD a (.restG 0)).qubits) : ecU n = true := by
  have hmem : (ecS 0 0 z).getD a (.restG 0) ∈ ecS 0 0 z := by
    rw [List.getD_eq_getElem _ _ (by rw [AGP.length_ecS]; omega)]
    exact List.getElem_mem _
  have := qubits_ecS z _ hmem n hn
  simp only [ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem ecU_iff (n : ℕ) : ecU n = true ↔ n < 7 ∨ 14 ≤ n ∧ n < 42 := by
  simp [ecU]

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (β : L → Bool) (zf : Lnk P → Bool)

/-- The local qubits of the EC gadget of `k` are placed injectively. -/
theorem injOn_ecι (k : Lnk P) :
    Set.InjOn (at7 (ecBlk (L := L) k.val.2 k)) {n | ecU n = true} :=
  (injOn_at7 (injOn_ecBlk k.val.2 k)).mono fun q hq => by
    simp only [Set.mem_ofPred_eq, ecU, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hq ⊢
    omega

/-- **The ancilla of the EC gadget of `k` whose blocks hold a qubit.** -/
def ecIns (k : Lnk P) (q : FQ P) : Option (AInst P) :=
  if ecAncBlk P k false q then some (Sum.inl (k, false))
  else if ecAncBlk P k true q then some (Sum.inl (k, true)) else none

/-- **The verifier blocks of the EC gadget of `k`.** -/
def ecVer (k : Lnk P) (q : FQ P) : Bool :=
  decide (q.1 = CSSTower.eb k false 1 ∨ q.1 = CSSTower.eb k true 1)

theorem ecIns_at7_isSome (k : Lnk P) {n : ℕ} (hn : n < 42) :
    (ecIns P k (at7 (ecBlk k.val.2 k) n)).isSome = decide (14 ≤ n) := by
  unfold ecIns
  rw [ecAncBlk_at7 P k false hn, ecAncBlk_at7 P k true hn, ecQAnc_eq]
  rcases (by omega : n / 7 = 0 ∨ n / 7 = 1 ∨ n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5)
    with hc | hc | hc | hc | hc | hc <;>
  · simp only [hc]
    simp
    omega

theorem ecVer_at7 (k : Lnk P) {n : ℕ} (hn : n < 42) :
    ecVer P k (at7 (ecBlk k.val.2 k) n) = decide (21 ≤ n ∧ n < 28 ∨ 35 ≤ n ∧ n < 42) := by
  simp only [ecVer, at7]
  rcases (by omega : n / 7 = 0 ∨ n / 7 = 1 ∨ n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5)
    with hc | hc | hc | hc | hc | hc <;>
  · simp only [hc]
    simp [ecBlk, CSSTower.eb]
    omega

theorem isData_at7_ecBlk (k : Lnk P) {n : ℕ} (hn : n < 42) :
    isData P (at7 (ecBlk k.val.2 k) n) = decide (n < 14) := by
  simp only [isData, at7]
  rcases (by omega : n / 7 = 0 ∨ n / 7 = 1 ∨ n / 7 = 2 ∨ n / 7 = 3 ∨ n / 7 = 4 ∨ n / 7 = 5)
    with hc | hc | hc | hc | hc | hc <;>
  · simp only [hc]
    simp [ecBlk, CSSTower.eb]
    omega

/-- The qubit `i` of the ancilla block of the ancilla `h`, placed. -/
theorem at7_ecBlk_anc (k : Lnk P) (h : Bool) (i : Fin 7) :
    at7 (ecBlk (L := L) k.val.2 k) ((if h then 28 else 14) + i.val) = (CSSTower.eb k h 0, i) := by
  have e2 : Fin.ofNat 7 ((if h then 28 else 14) + i.val) = i :=
    Fin.ext (by cases h <;> simp <;> omega)
  cases h
  · have e1 : (14 + i.val) / 7 = 2 := by omega
    simp only [at7, Bool.false_eq_true, ↓reduceIte] at e2 ⊢
    rw [e1, e2]
    rfl
  · have e1 : (28 + i.val) / 7 = 4 := by omega
    simp only [at7, ↓reduceIte] at e2 ⊢
    rw [e1, e2]
    rfl

/-- The location `a` of the attempts of the EC gadget of `k`, placed. -/
def ecLocA (k : Lnk P) (a : ℕ) : Site P × CSSTower.Op (FQ P) :=
  (ecSiteN P k a, ((ecSegA (zf k)).getD a (.restG 0)).place (at7 (ecBlk k.val.2 k)))

/-- The location `100 + a` of the EC gadget of `k`, placed. -/
def ecLocB (k : Lnk P) (a : ℕ) : Site P × CSSTower.Op (FQ P) :=
  (ecSiteN P k (100 + a), ((ecSegB (zf k)).getD a (.restG 0)).place (at7 (ecBlk k.val.2 k)))

theorem ecProg_drop (k : Lnk P) :
    (ecProg P β zf k).drop 100 = (List.range 56).map (ecLocB P zf k) := by
  refine List.ext_getElem (by simp [ecProg]) fun i h1 h2 => ?_
  have hi : i < 56 := by simpa using h2
  simp only [List.getElem_drop, ecProg, List.getElem_map, List.getElem_finRange,
    List.getElem_range, siteLoc, siteOp, siteBlk, ecOpAt, DagExRec.Site.ec, ecLocB, ecSiteN]
  congr 2
  · exact Prod.ext rfl (Fin.ext (by simp [Nat.mod_eq_of_lt (show 100 + i < 156 by omega)]))
  · rw [getD_ecSegB]
    simp

/-- **The EC gadget of `k`**: its attempts up to the location `98`, the location `99`, the rest. -/
theorem ecProg_split (k : Lnk P) :
    ecProg P β zf k = (List.range 99).map (ecLocA P zf k) ++ [ecLocA P zf k 99] ++
      (ecProg P β zf k).drop 100 := by
  have e : (List.range 99).map (ecLocA P zf k) ++ [ecLocA P zf k 99] =
      (ecProg P β zf k).take 100 := by
    rw [ecProg_take, List.range_succ, List.map_append]
    rfl
  rw [e]
  exact (List.take_append_drop 100 _).symm

theorem map_ecLocA_split (k : Lnk P) :
    (List.range 99).map (ecLocA P zf k) ++ [ecLocA P zf k 99] =
      (List.range 100).map (ecLocA P zf k) := by
  rw [List.range_succ, List.map_append]
  rfl

theorem segOf_ec (k : Lnk P) (h : Bool) :
    segOf P β zf (Sum.inl (k, h)) = (List.range 100).map (ecLocA P zf k) :=
  ecProg_take P β zf k

/-- The rest of the EC gadget lies outside the ancillas. -/
theorem instOf_ecLocB (k : Lnk P) {a : ℕ} (ha : a < 56) : instOf P (ecLocB P zf k a).1 = none := by
  have he : ecAncN (100 + a) = none := by
    unfold ecAncN
    split_ifs <;> first | rfl | omega
  simp only [ecLocB]
  rw [instOf_ecSiteN P k (by omega), he]
  rfl

/-- **Each attempt of the EC gadget belongs to one ancilla and acts on its blocks.** -/
theorem instOf_ecLocA (k : Lnk P) {a : ℕ} (ha : a < 100) :
    ∃ x, instOf P (ecLocA P zf k a).1 = some x ∧
      ∀ q ∈ (ecLocA P zf k a).2.supp, ecIns P k q = some x := by
  obtain ⟨b, hb⟩ : ∃ b, ecAncN a = some b := by
    unfold ecAncN
    split_ifs <;> exact ⟨_, rfl⟩
  refine ⟨Sum.inl (k, b), ?_, fun q hq => ?_⟩
  · simp only [ecLocA]
    rw [instOf_ecSiteN P k (by omega), hb]
    rfl
  · obtain ⟨n, hn, rfl⟩ := (mem_supp_place _ _).mp hq
    unfold ecIns
    rw [ecAncBlk_op P (zf k) k false ha hn, ecAncBlk_op P (zf k) k true ha hn, hb]
    cases b <;> rfl

theorem chInst_ecLocA (k : Lnk P) {a : ℕ} (ha : a < 99) : chInst (ecLocA P zf k a).1 = [] := by
  have h : a % 156 ≠ 99 := by
    rw [Nat.mod_eq_of_lt (show a < 156 by omega)]
    omega
  simp [ecLocA, ecSiteN, DagExRec.Site.ec, chInst, h]

theorem chInst_ecLocA_99 (k : Lnk P) :
    chInst (ecLocA P zf k 99).1 = [Sum.inl (k, false), Sum.inl (k, true)] := by
  simp [ecLocA, ecSiteN, DagExRec.Site.ec, chInst]

/-- The sites of an ancilla of the EC gadget of `k` are sites of the gadget. -/
theorem mem_ecProg_of_instOf {k : Lnk P} {h : Bool} {l : Site P}
    (hl : instOf P l = some (Sum.inl (k, h))) : l ∈ (ecProg P β zf k).map Prod.fst := by
  rw [ecProg_fst]
  rcases l with ⟨k', e⟩ | ⟨j, g⟩
  · simp only [instOf, PSWiring.inst1, Option.map_eq_some_iff, Sum.inl.injEq,
      Prod.mk.injEq] at hl
    obtain ⟨_, -, rfl, -⟩ := hl
    exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
  · simp [instOf, PSWiring.inst1] at hl

/-- **The attempts of the EC gadget prepare its ancilla blocks before reading them.** -/
theorem deadOK_ecLocA (k : Lnk P) {d : FQ P → Bool}
    (hd : ∀ n, ecU n = true → d (at7 (ecBlk k.val.2 k) n) = decide (14 ≤ n ∧ n < 42)) :
    CSSTower.DeadOK ((List.range 100).map (ecLocA P zf k)) d := by
  refine deadOK_place _ (injOn_ecι P k) (ecSiteN P k) (fun a => (ecSegA (zf k)).getD a (.restG 0))
    _ (fun a ha n hn => ?_) ((List.range 28).map (14 + ·)) d (fun n hn => ?_) ?_
  · rw [getD_ecSegA _ (List.mem_range.mp ha)] at hn
    exact ecU_of_mem_getD _ (by have := List.mem_range.mp ha; omega) hn
  · rw [hd n hn, Bool.eq_iff_iff]
    have := (ecU_iff n).mp hn
    simp only [decide_eq_true_eq, List.contains_iff_mem, List.mem_map, List.mem_range]
    constructor
    · intro h'
      exact ⟨n - 14, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      omega
  · have e := map_getD_range (ecSegA (zf k)) (.restG 0)
    rw [length_ecSegA] at e
    rw [e]
    exact ecSegA_dead (zf k)

/-- **The rest of the EC gadget reads no verifier block.** -/
theorem deadOK_ecLocB (k : Lnk P) {d : FQ P → Bool}
    (hd : ∀ n, ecU n = true →
      d (at7 (ecBlk k.val.2 k) n) = decide (21 ≤ n ∧ n < 28 ∨ 35 ≤ n ∧ n < 42)) :
    CSSTower.DeadOK ((List.range 56).map (ecLocB P zf k)) d := by
  refine deadOK_place _ (injOn_ecι P k) (fun a => ecSiteN P k (100 + a))
    (fun a => (ecSegB (zf k)).getD a (.restG 0)) _ (fun a ha n hn => ?_)
    ((List.range 7).map (21 + ·) ++ (List.range 7).map (35 + ·)) d (fun n hn => ?_) ?_
  · rw [getD_ecSegB] at hn
    exact ecU_of_mem_getD _ (by have := List.mem_range.mp ha; omega) hn
  · rw [hd n hn, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.contains_iff_mem, List.mem_append, List.mem_map,
      List.mem_range]
    constructor
    · rintro (h' | h')
      · exact Or.inl ⟨n - 21, by omega, by omega⟩
      · exact Or.inr ⟨n - 35, by omega, by omega⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  · have e := map_getD_range (ecSegB (zf k)) (.restG 0)
    rw [length_ecSegB] at e
    rw [e]
    exact ecSegB_dead (zf k)

/-- **The attempt of each ancilla of the EC gadget prepares its blocks before reading them**, on
its own. -/
theorem deadOK_attProg_ec (k : Lnk P) (h : Bool) :
    CSSTower.DeadOK (attProg P β zf (Sum.inl (k, h))) fun _ => true := by
  rw [attProg_ec, length_ecSegA, List.filter_map]
  have e : (List.range 100).filter ((fun y : Site P × CSSTower.Op (FQ P) =>
      y.2.inside (ecAncBlk P k h)) ∘ fun a => (ecSiteN P k a,
        ((ecSegA (zf k)).getD a (.restG 0)).place (at7 (ecBlk k.val.2 k)))) =
      (List.range 100).filter fun a => ecAncN a == some h := by
    refine List.filter_congr fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [Function.comp_apply]
    rw [inside_place, all_eq_const (Op.qubits_ne_nil _) fun n hn => ecAncBlk_op P (zf k) k h ha hn]
  rw [e]
  refine deadOK_place _ (injOn_ecι P k) (ecSiteN P k) (fun a => (ecSegA (zf k)).getD a (.restG 0))
    _ (fun a ha n hn => ?_) (List.range 42) _ (fun n hn => ?_) ?_
  · have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
    rw [getD_ecSegA _ ha'] at hn
    exact ecU_of_mem_getD _ (by omega) hn
  · have := (ecU_iff n).mp hn
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_range]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  · have e' : ((List.range 100).filter fun a => ecAncN a == some h).map
        (fun a => (ecSegA (zf k)).getD a (.restG 0)) =
        ((List.range 100).filter fun a => ecAncN a == some h).map
          fun a => (ecS 0 0 (zf k)).getD a (.restG 0) :=
      List.map_congr_left fun a ha => getD_ecSegA _ (List.mem_range.mp (List.mem_filter.mp ha).1)
    rw [e']
    exact ecInst_dead (zf k) h

/-- **The attempts of the EC gadget fill the ancilla blocks.** -/
theorem touch_ecLocA (k : Lnk P) (h : Bool) (i : Fin 7) :
    ∃ a < 100, (CSSTower.eb k h 0, i) ∈ (ecLocA P zf k a).2.supp := by
  obtain ⟨⟨a, ha, hn⟩, ⟨a', ha', hn'⟩⟩ := ecSegA_touch (zf k) i i.isLt
  cases h
  · refine ⟨a, ha, (mem_supp_place _ _).mpr ⟨14 + i.val, hn, ?_⟩⟩
    exact at7_ecBlk_anc P k false i
  · refine ⟨a', ha', (mem_supp_place _ _).mpr ⟨28 + i.val, hn', ?_⟩⟩
    exact at7_ecBlk_anc P k true i

end Local

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The EC gadget with attempts keeps the relation of the states** (AGP §8.3): run in `FT(D)`
with attempts, from states related with the attempts used, the EC gadget of `k` leads to states
related to those of the gadget in `FT(D)` with the faults of the attempts used, when nothing is
recorded yet at the sites of the gadget. -/
theorem simRel_ecProg (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (k : Lnk D.prog) {d : FQ D.prog → Bool} (hdat : ∀ q, d q = true → isData D.prog q = false)
    {st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog)}
    {st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)}
    (h : SimRel D M (usedU zf M F) d st st')
    (hz : ∀ a l, l ∈ (ecProg D.prog D.basis zf k).map Prod.fst →
      st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false) :
    ∃ d', (∀ q, d' q = true → isData D.prog q = false) ∧ SimRel D M (usedU zf M F) d'
      ((ecProg D.prog D.basis zf k).foldl ((ftS D zf).stepBoth
        (pullU (D := D) (usedU zf M F) F) (pullU (D := D) (usedU zf M F) ω)) st)
      (((ecProg D.prog D.basis zf k).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω)
        st') := by
  have hsA := map_ecLocA_split D.prog zf k
  have hsplit := ecProg_split D.prog D.basis zf k
  have hch := chInst_ecLocA_99 D.prog zf k
  have hdA : ∀ n, ecU n = true → (fun q => d q || (ecIns D.prog k q).isSome)
      (at7 (ecBlk k.val.2 k) n) = decide (14 ≤ n ∧ n < 42) := fun n hn => by
    have hn' := (ecU_iff n).mp hn
    simp only [ecIns_at7_isSome D.prog k (show n < 42 by omega)]
    by_cases h7 : n < 7
    · have hd0 : d (at7 (ecBlk k.val.2 k) n) = false := by
        cases hdn : d (at7 (ecBlk k.val.2 k) n)
        · rfl
        · have := hdat _ hdn
          rw [isData_at7_ecBlk D.prog k (by omega)] at this
          simp at this
          omega
      simp [hd0, show ¬ 14 ≤ n by omega]
    · simp [show 14 ≤ n by omega, show n < 42 by omega]
  have key := simRel_attempts (zf := zf) F ω ((List.range 99).map (ecLocA D.prog zf k))
    ((ecProg D.prog D.basis zf k).drop 100) (ecLocA D.prog zf k 99) (ecIns D.prog k)
    (fun y hy => by
      rw [hsA] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact instOf_ecLocA D.prog zf k (List.mem_range.mp ha))
    (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact chInst_ecLocA D.prog zf k (List.mem_range.mp ha))
    (fun x hx => by
      rw [hch] at hx
      rw [hsA]
      rcases List.mem_pair.mp hx with rfl | rfl <;> exact segOf_ec D.prog D.basis zf k _)
    (fun x hx => by
      rw [hch] at hx
      rcases List.mem_pair.mp hx with rfl | rfl <;> exact deadOK_attProg_ec D.prog D.basis zf k _)
    (fun x hx i => by
      rw [hch] at hx
      rcases List.mem_pair.mp hx with rfl | rfl <;>
        simp [ecIns, ecAncBlk, mvQ, CSSTower.eb])
    (by
      rw [hch]
      simp [mvQ, CSSTower.eb])
    (fun y hy => by
      rw [ecProg_drop] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact instOf_ecLocB D.prog zf k (List.mem_range.mp ha))
    (d := d) (dB := fun q => (d q && !(ecIns D.prog k q).isSome) || ecVer D.prog k q)
    (by
      rw [hsA]
      exact deadOK_ecLocA D.prog zf k hdA)
    (fun q hq => by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hq
      rcases hi : ecIns D.prog k q with _ | x
      · have hd0 : d q = false := by
          rcases hq.1 with h' | h'
          · exact h'
          · rw [hi] at h'
            cases h'
        refine ⟨?_, Or.inl rfl⟩
        simp [CSSTower.deadAfter, hd0, hi]
      · have hx := hi
        unfold ecIns at hx
        obtain ⟨b, hb, rfl⟩ : ∃ b, q.1 = CSSTower.eb k b 0 ∧ x = Sum.inl (k, b) := by
          have hv := hq.2
          simp only [ecVer, decide_eq_false_iff_not, not_or] at hv
          split_ifs at hx with h1 h2
          · simp only [ecAncBlk, decide_eq_true_eq] at h1
            exact ⟨false, h1.resolve_right hv.1, (Option.some_inj.mp hx).symm⟩
          · simp only [ecAncBlk, decide_eq_true_eq] at h2
            exact ⟨true, h2.resolve_right hv.2, (Option.some_inj.mp hx).symm⟩
        have hq' : q = mvQ D.basis (Sum.inl (k, b)) q.2 := Prod.ext hb rfl
        refine ⟨?_, Or.inr ⟨Sum.inl (k, b), by rw [hch]; cases b <;> simp, q.2, hq'⟩⟩
        obtain ⟨a, ha, hmem⟩ := touch_ecLocA D.prog zf k b q.2
        rw [← hb] at hmem
        unfold CSSTower.deadAfter
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true,
          decide_eq_true_eq]
        refine Or.inr ⟨ecLocA D.prog zf k a, ?_, hmem⟩
        rw [hsA]
        exact List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)
    (fun q hq => by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hq
      rcases hq with hq | hq
      · exact hdat q hq.1
      · simp only [ecVer, decide_eq_true_eq] at hq
        rcases hq with hq | hq <;> simp [isData, hq, CSSTower.eb])
    (by
      rw [ecProg_drop]
      refine deadOK_ecLocB D.prog zf k fun n hn => ?_
      have hn' := (ecU_iff n).mp hn
      simp only [ecIns_at7_isSome D.prog k (show n < 42 by omega),
        ecVer_at7 D.prog k (show n < 42 by omega)]
      by_cases h7 : n < 7
      · have hd0 : d (at7 (ecBlk k.val.2 k) n) = false := by
          cases hdn : d (at7 (ecBlk k.val.2 k) n)
          · rfl
          · have := hdat _ hdn
            rw [isData_at7_ecBlk D.prog k (by omega)] at this
            simp at this
            omega
        simp [hd0, show ¬ 21 ≤ n by omega, show ¬ 35 ≤ n by omega]
      · simp [show 14 ≤ n by omega])
    h
    (fun x hx a l hl => by
      rw [hch] at hx
      rcases List.mem_pair.mp hx with rfl | rfl <;>
        exact hz a l (mem_ecProg_of_instOf D.prog D.basis zf hl))
  refine ⟨_, fun q hq => ?_, SimRel.of_eq key (congrArg (List.foldl _ st) hsplit.symm)
    (congrArg (fun ys => (List.flatMap (expand M) ys).foldl _ st') hsplit.symm)⟩
  simp only [CSSTower.deadAfter, Bool.and_eq_true, Bool.or_eq_true] at hq
  rcases hq.1 with hq | hq
  · exact hdat q hq.1
  · simp only [ecVer, decide_eq_true_eq] at hq
    rcases hq with hq | hq <;> simp [isData, hq, CSSTower.eb]

end Compile

end AGP
