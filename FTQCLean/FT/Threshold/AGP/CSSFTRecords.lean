/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsPrep
import FTQCLean.FT.Threshold.AGP.CSSExRecFresh
import FTQCLean.FT.Threshold.AGP.CSSDecodeTape
import FTQCLean.FT.Threshold.CSSDag

/-!
# The records of `FT(C)` at its verifiers

The record of a site of `FT(C)` is written by the part replacing the location of `C` that the site
belongs to, read in the picture that sees its basis (`AGP.Compile.record_eq_picRun`,
`AGP.Compile.run_r_ftProg`). At the measurement of the verifier of an ancilla instance it is the
word recorded by the attempt of the instance run alone (`AGP.Compile.record_verSite`): the attempt
acts only on the blocks of the instance, which are fresh, or which it prepares before reading them.

## Main statements

* `AGP.Compile.record_eq_picRun`: the record of `FT(C)` as a record of one picture.
* `AGP.Compile.run_r_ftProg`: the record of a site is written by the part of its location.
* `CSSTower.run_r_of_deadOK`: a program that prepares its qubits before reading them records the
  same from any state that has no records at its locations yet.
* `AGP.Compile.record_verSite`: the verifier of an instance records the word of its attempt run
  alone (`AGP.Compile.verWord`).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.7.4.
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

omit [DecidableEq Q] [DecidableEq L] in
/-- A location moved along the identity is itself. -/
theorem Op.map_id_eq (op : Op Q) : op.map id Function.injective_id = op := by
  cases op <;> rfl

/-- **A program that prepares its qubits before reading them records the same from any state**
without records at its locations. -/
theorem run_r_of_deadOK (β : L → Bool) (P : List (L × Op Q)) (hP : DeadOK P fun _ => true)
    (G : L → PF) (ω : L → Bool) {s : PSt Q L} (hs : ∀ x ∈ P, s.r x.1 = false) :
    ∀ x ∈ P, (run β P G ω s).r x.1 = (run β P G ω 0).r x.1 := by
  have h0 : LiftRel id id (fun l => l ∈ P.map Prod.fst) (fun _ => true) 0 s := by
    refine ⟨fun _ h => (nomatch h), fun l hl => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact (hs x hx).symm
  have key := liftRel_run id Function.injective_id id (fun l => l ∈ P.map Prod.fst)
    (fun _ _ _ _ e => e) P (fun _ => true) (fun y => [y])
    (fun y _ _ => ⟨[], [], by rw [Op.map_id_eq]; rfl, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩)
    (fun _ _ h => (nomatch h)) (fun _ => true) (by rwa [List.filter_true])
    (fun y hy _ => List.mem_map_of_mem hy) (β₁ := β) (β₂ := β) (F₁ := G) (F₂ := G) (ω₁ := ω)
    (ω₂ := ω) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h0
  intro x hx
  have h := key.2 x.1 (List.mem_map_of_mem hx)
  rw [List.filter_true, List.flatMap_singleton'] at h
  exact h.symm

end CSSTower

namespace AGP

namespace Compile

open CSSTower (FQ Lnk PSt)

open AGP.OneBlock (ownPic)

section Parts

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool) (zf : Lnk P → Bool)

/-- The sites of the part replacing a location do not occur before it. -/
theorem notMem_prefixProg_of_mem_blockProg (hP : (P.map Prod.fst).Nodup) {i : ℕ}
    (hi : i < P.length) {l : Site P} (hl : l ∈ (blockProg P β zf P[i]).map Prod.fst) :
    l ∉ (prefixProg P β zf i).map Prod.fst := by
  intro hm
  have h := nodup_ftProg β zf hP
  rw [ftProg_eq_append (P := P) (β := β) (zf := zf) hi, List.map_append, List.map_append] at h
  exact List.disjoint_of_nodup_append (List.nodup_append.mp h).1 hm hl

/-- The sites of the part replacing a location do not occur after it. -/
theorem notMem_drop_of_mem_blockProg (hP : (P.map Prod.fst).Nodup) {i : ℕ}
    (hi : i < P.length) {l : Site P} (hl : l ∈ (blockProg P β zf P[i]).map Prod.fst) :
    l ∉ ((P.drop (i + 1)).flatMap (blockProg P β zf)).map Prod.fst := by
  intro hm
  have h := nodup_ftProg β zf hP
  rw [ftProg_eq_append (P := P) (β := β) (zf := zf) hi, List.map_append, List.map_append] at h
  exact List.disjoint_of_nodup_append h (List.mem_append_right _ hl) hm

/-- **The record of a site is written by the part of its location**: the parts after it do not
change it. -/
theorem run_r_ftProg (hP : (P.map Prod.fst).Nodup) {i : ℕ} (hi : i < P.length) {l : Site P}
    (hl : l ∈ (blockProg P β zf P[i]).map Prod.fst) (β' : Site P → Bool)
    (G : Site P → CSSTower.PF) (ω : Site P → Bool) (s : PSt (FQ P) (Site P)) :
    (CSSTower.run β' (ftProg P β zf) G ω s).r l =
      (CSSTower.run β' (prefixProg P β zf (i + 1)) G ω s).r l := by
  rw [ftProg_eq_append (P := P) (β := β) (zf := zf) hi,
    ← prefixProg_succ (P := P) (β := β) (zf := zf) hi, CSSTower.run_append]
  exact CSSTower.run_r_of_notMem (notMem_drop_of_mem_blockProg β zf hP hi hl) _

/-- The EC gadget of a link out of a location lies in the part replacing it. -/
theorem ecProg_subset_blockProg (hP : (P.map Prod.fst).Nodup) {i : ℕ} (hi : i < P.length)
    (k : Lnk P) (hk : P[i].1 = k.val.1) {y : Site P × CSSTower.Op (FQ P)}
    (hy : y ∈ ecProg P β zf k) : y ∈ blockProg P β zf P[i] := by
  have hkq : k.val.2 ∈ P[i].2.supp := by
    rw [← outs_getElem hP hi, hk]
    exact k.property.1
  refine List.mem_append_right _ (List.mem_of_mem_filter (p := (·.2.inside (ecQubits P k))) ?_)
  rw [filter_trailingECs β zf hk (CSSTower.Op.supp_nodup _) hkq]
  exact hy

/-- The sites of the EC gadget of a link. -/
theorem mem_ecProg_fst (k : Lnk P) (e : Fin 142) :
    DagExRec.Site.ec k e ∈ (ecProg P β zf k).map Prod.fst := by
  rw [ecProg_fst]
  exact List.mem_map_of_mem (List.mem_finRange e)

/-- The sites of the gadget of a location. -/
theorem mem_gadProg_fst (j : L) (g : Fin (gadLen (P.lookup j))) :
    DagExRec.Site.gad j g ∈ (gadProg P β zf j).map Prod.fst := by
  rw [gadProg_fst]
  exact List.mem_map_of_mem (List.mem_finRange g)

/-- A site of an EC gadget is no site of a gadget. -/
theorem ec_notMem_gadProg (k : Lnk P) (e : Fin 142) (j : L) :
    DagExRec.Site.ec k e ∉ (gadProg P β zf j).map Prod.fst := by
  rw [gadProg_fst]
  simp [DagExRec.Site.ec, DagExRec.Site.gad]

/-- A site of a gadget is no site of an EC gadget. -/
theorem gad_notMem_trailingECs (j : L) (g : Fin (gadLen (P.lookup j))) (l : L) (qs : List Q) :
    DagExRec.Site.gad j g ∉ (DagExRec.trailingECs (ecProg P β zf) l qs).map Prod.fst := by
  intro hm
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
  obtain ⟨k', -, -, hy⟩ := mem_trailingECs_ecProg β zf hy
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
  simp [DagExRec.Site.ec, DagExRec.Site.gad] at he

end Parts

variable {Out : Type} (C : CSSTower.Circuit Out) (zf : Lnk C.prog → Bool)

/-- **The record of `FT(C)` as a record of one picture**: that of the picture that sees the basis
of the site. -/
theorem record_eq_picRun (F : Site C.prog → CSSTower.Fault) (ω : Site C.prog → Bool)
    (s : Site C.prog) :
    (ft C zf).record F ω s =
      (picRun C zf (ownPic ((ft C zf).basis s)) F ω (ft C zf).prog).r s := by
  unfold CSSTower.Circuit.record
  cases (ft C zf).basis s <;> rfl

/-- A label of `C` is at some position. -/
theorem exists_getElem_eq (j : C.L) :
    ∃ i, ∃ hi : i < C.prog.length, C.prog[i].1 = j := by
  obtain ⟨pre, op, rest, hs⟩ := C.exists_split j
  have hlen : pre.length < C.prog.length := by rw [hs]; simp
  refine ⟨pre.length, hlen, ?_⟩
  simp only [hs, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]

/-- **The verifier of an instance of `FT(C)` records the word of its attempt run alone**, with the
faults and the tape of `FT(C)`. -/
theorem record_verSite (x : AInst C.prog) (c : Fin 7) (ψ : Site C.prog → CSSTower.Fault)
    (ω : Site C.prog → Bool) :
    (ft C zf).record ψ ω (verSite x c) = verWord C.prog C.basis zf x ψ ω c := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · obtain ⟨i, hi, hk, -⟩ := exists_getElem_link C k
    have hc := c.isLt
    have hvl : verLoc h ≤ 93 := by cases h <;> decide
    have hv : verLoc h + c < 100 := by omega
    have hb : ∀ c' : Fin 7, sBasis C.prog C.basis zf (verSite (Sum.inl (k, h)) c') = h :=
      fun c' => by
        have hv' : verLoc h + c' < 142 := by
          have := c'.isLt
          omega
        rw [verSite_ec, sBasis_ecSiteN C.prog C.basis zf k hv']
        exact basis_ecVer (zf k) h c' c'.isLt
    have hs : verSite (Sum.inl (k, h)) c = DagExRec.Site.ec k ⟨verLoc h + c, by omega⟩ := by
      rw [verSite_ec]
      simp only [ecSiteN, DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact Fin.ext (by simp only [Fin.val_ofNat]; omega)
    rw [record_eq_picRun, show (ft C zf).basis (verSite (Sum.inl (k, h)) c) = h from hb c,
      verWord_eq_run C.prog C.basis zf _ h hb ψ ω]
    set S := verSite (Sum.inl (k, h)) c
    set β' : Site C.prog → Bool := fun s => (ownPic h).basis ((ft C zf).basis s)
    set G : Site C.prog → CSSTower.PF := fun s => pic (ownPic h) (ψ s)
    set st0 := CSSTower.run β' (prefixProg C.prog C.basis zf i ++
      gadProg C.prog C.basis zf k.val.1) G ω 0
    -- the record is written by the EC gadget of `k`
    have hmem : S ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst := by
      rw [hs]
      obtain ⟨y, hy, he⟩ := List.mem_map.mp (mem_ecProg_fst C.basis zf k ⟨verLoc h + c, by omega⟩)
      exact he ▸ List.mem_map_of_mem (ecProg_subset_blockProg C.basis zf C.nodup hi k hk hy)
    have e1 : (picRun C zf (ownPic h) ψ ω (ft C zf).prog).r S =
        (CSSTower.run β' (prefixProg C.prog C.basis zf (i + 1)) G ω 0).r S :=
      run_r_ftProg C.basis zf C.nodup hi hmem β' G ω 0
    have e2 : (CSSTower.run β' (prefixProg C.prog C.basis zf (i + 1)) G ω 0).r S =
        (CSSTower.run β' (ecProg C.prog C.basis zf k) G ω st0).r S := by
      rw [hs]
      exact (run_prefixProg_ecQubits C.basis zf C.nodup k hi hk (Nat.lt_succ_self i)
        (by have := lpos_lt_cons C k; rw [← hk, lpos_getElem C.nodup hi] at this; omega)
        β' G ω 0).2 _
    -- the gadget: its first `100` locations
    have hnd : ((ecProg C.prog C.basis zf k).map Prod.fst).Nodup := by
      rw [ecProg_fst]
      exact (List.nodup_finRange 142).map fun _ _ e => by
        simpa [DagExRec.Site.ec] using e
    have hS : S ∈ ((ecProg C.prog C.basis zf k).take 100).map Prod.fst := by
      rw [ecProg_take]
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨verLoc h + c, List.mem_range.mpr hv, rfl⟩, ?_⟩
      exact (verSite_ec C.prog k h c).symm
    have e3 : (CSSTower.run β' (ecProg C.prog C.basis zf k) G ω st0).r S =
        (CSSTower.run β' ((ecProg C.prog C.basis zf k).take 100) G ω st0).r S := by
      have hnd' := hnd
      rw [← List.take_append_drop 100 (ecProg C.prog C.basis zf k), List.map_append] at hnd'
      rw [← List.take_append_drop 100 (ecProg C.prog C.basis zf k), CSSTower.run_append,
        List.take_append_drop]
      exact CSSTower.run_r_of_notMem (fun hm => List.disjoint_of_nodup_append hnd' hS hm) _
    -- the attempt of `(k, h)`: the locations inside its blocks
    obtain ⟨y, hy, hyS⟩ := List.mem_map.mp hS
    have hin : y.2.inside (ecAncBlk C.prog k h) = true := by
      have hy' := hy
      rw [ecProg_take] at hy'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy'
      rw [List.mem_range] at ha
      have hS' : ecSiteN C.prog k a = verSite (Sum.inl (k, h)) c := hyS
      rw [verSite_ec] at hS'
      have hae : a = verLoc h + c := by
        have := congrArg (fun s : Site C.prog => match s with
          | Sum.inl (_, e) => e.val | Sum.inr _ => 0) hS'
        simpa [ecSiteN, DagExRec.Site.ec, Nat.mod_eq_of_lt (show a < 142 by omega),
          Nat.mod_eq_of_lt (show verLoc h + (c : ℕ) < 142 by omega)] using this
      rw [inside_place, all_eq_const (Op.qubits_ne_nil _)
        fun n hn => ecAncBlk_op C.prog (zf k) k h ha hn]
      have he : ecAncN (verLoc h + c) = some h := by
        cases h <;> simp only [ecAncN, verLoc, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
          first | rfl | omega
      simp [hae, he]
    have hout : ∀ x ∈ (ecProg C.prog C.basis zf k).take 100,
        x.2.inside (ecAncBlk C.prog k h) = false → ∀ q ∈ x.2.supp,
          ecAncBlk C.prog k h q = false := by
      intro x hx hxi q hq
      rw [ecProg_take] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at ha
      rw [inside_place, all_eq_const (Op.qubits_ne_nil _)
        fun n hn => ecAncBlk_op C.prog (zf k) k h ha hn] at hxi
      rw [mem_supp_place] at hq
      obtain ⟨n, hn, rfl⟩ := hq
      rw [ecAncBlk_op C.prog (zf k) k h ha hn]
      exact hxi
    have hfil : ((ecProg C.prog C.basis zf k).take 100).filter
        (·.2.inside (ecAncBlk C.prog k h)) = attProg C.prog C.basis zf (Sum.inl (k, h)) := by
      rw [attProg_ec, ecProg_take, length_ecSegA]
    have e4 : (CSSTower.run β' ((ecProg C.prog C.basis zf k).take 100) G ω st0).r S =
        (CSSTower.run β' (attProg C.prog C.basis zf (Sum.inl (k, h))) G ω st0).r S := by
      rw [← hfil, ← hyS]
      exact (CSSTower.run_filter_inside (ecAncBlk C.prog k h) β' G ω _
        (((List.take_sublist _ _).map Prod.fst).nodup hnd) hout (s := st0) (s' := st0)
        (fun _ _ => rfl) (fun _ _ _ => rfl)).2 y hy hin
    -- the attempt prepares its blocks
    have hy2 : y ∈ attProg C.prog C.basis zf (Sum.inl (k, h)) := by
      rw [← hfil]
      exact List.mem_filter.mpr ⟨hy, by simpa using hin⟩
    have e5 : (CSSTower.run β' (attProg C.prog C.basis zf (Sum.inl (k, h))) G ω st0).r S =
        (CSSTower.run β' (attProg C.prog C.basis zf (Sum.inl (k, h))) G ω 0).r S := by
      rw [← hyS]
      refine CSSTower.run_r_of_deadOK _ _ (deadOK_attProg_ec C.prog C.basis zf k h) _ _
        (fun x hx => ?_) y hy2
      have hx' : x ∈ (ecProg C.prog C.basis zf k).take 100 := by
        rw [← hfil] at hx
        exact List.mem_of_mem_filter hx
      have hxe : x ∈ ecProg C.prog C.basis zf k := List.mem_of_mem_take hx'
      refine CSSTower.run_r_of_notMem (fun hm => ?_) 0
      rcases List.mem_append.mp (by rwa [List.map_append] at hm) with hm | hm
      · exact notMem_prefixProg_of_mem_blockProg C.basis zf C.nodup hi
          (List.mem_map_of_mem (ecProg_subset_blockProg C.basis zf C.nodup hi k hk hxe)) hm
      · have hxm := List.mem_map_of_mem (f := Prod.fst) hxe
        rw [ecProg_fst] at hxm
        obtain ⟨e, -, he⟩ := List.mem_map.mp hxm
        exact ec_notMem_gadProg C.basis zf k e k.val.1 (he ▸ hm)
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (by cases h <;> rfl)))))
  · obtain ⟨q, hq⟩ := exists_prep C.prog u
    obtain ⟨i, hi, hji⟩ := exists_getElem_eq C j
    have hPi : C.prog[i] = (j, .prep q) := by
      have hl := lookup_eq_of_mem C.nodup (List.getElem_mem hi)
      rw [hji, hq] at hl
      exact Prod.ext hji (Option.some.inj hl).symm
    have hc := c.isLt
    have hb : ∀ c' : Fin 7,
        sBasis C.prog C.basis zf (verSite (Sum.inr ⟨j, u⟩) c') = C.basis j := fun c' => by
      have := c'.isLt
      rw [verSite_prep, sBasis_prepSiteN C.prog C.basis zf u hq (by omega)]
      exact basis_prepVer (C.basis j) c' c'.isLt
    rw [record_eq_picRun, show (ft C zf).basis (verSite (Sum.inr ⟨j, u⟩) c) = C.basis j from hb c,
      verWord_eq_run C.prog C.basis zf _ (C.basis j) hb ψ ω]
    set S := verSite (Sum.inr ⟨j, u⟩) c
    set β' : Site C.prog → Bool := fun s => (ownPic (C.basis j)).basis ((ft C zf).basis s)
    set G : Site C.prog → CSSTower.PF := fun s => pic (ownPic (C.basis j)) (ψ s)
    set st0 := CSSTower.run β' (prefixProg C.prog C.basis zf i) G ω 0
    have hSg : S = DagExRec.Site.gad j (prepLoc u (43 + c) (by omega)) := rfl
    have hmem : S ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst := by
      rw [hSg, hPi]
      simp only [blockProg, List.map_append]
      exact List.mem_append_left _ (mem_gadProg_fst C.basis zf j _)
    have e1 : (picRun C zf (ownPic (C.basis j)) ψ ω (ft C zf).prog).r S =
        (CSSTower.run β' (prefixProg C.prog C.basis zf (i + 1)) G ω 0).r S :=
      run_r_ftProg C.basis zf C.nodup hi hmem β' G ω 0
    have e2 : (CSSTower.run β' (prefixProg C.prog C.basis zf (i + 1)) G ω 0).r S =
        (CSSTower.run β' (gadProg C.prog C.basis zf j) G ω st0).r S := by
      rw [prefixProg_succ (P := C.prog) (β := C.basis) (zf := zf) hi, hPi, CSSTower.run_append]
      change (CSSTower.run β' (gadProg C.prog C.basis zf j ++
        DagExRec.trailingECs (ecProg C.prog C.basis zf) j (CSSTower.Op.prep q).supp) G ω
          st0).r S = _
      rw [CSSTower.run_append, hSg]
      exact CSSTower.run_r_of_notMem (gad_notMem_trailingECs C.basis zf j _ j _) _
    -- the gadget: its first `50` locations
    have hnd : ((gadProg C.prog C.basis zf j).map Prod.fst).Nodup := by
      rw [gadProg_fst]
      exact (List.nodup_finRange _).map fun _ _ e => by
        simpa [DagExRec.Site.gad] using e
    have hlen : 43 + (c : ℕ) < (prepSegA (C.basis j)).length := by
      rw [length_prepSegA]
      omega
    have hS : S ∈ ((gadProg C.prog C.basis zf j).take 50).map Prod.fst := by
      rw [gadProg_take C.prog C.basis zf u hq]
      refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨43 + c, List.mem_range.mpr hlen, rfl⟩, ?_⟩
      exact (verSite_prep C.prog u c).symm
    have e3 : (CSSTower.run β' (gadProg C.prog C.basis zf j) G ω st0).r S =
        (CSSTower.run β' ((gadProg C.prog C.basis zf j).take 50) G ω st0).r S := by
      have hnd' := hnd
      rw [← List.take_append_drop 50 (gadProg C.prog C.basis zf j), List.map_append] at hnd'
      rw [← List.take_append_drop 50 (gadProg C.prog C.basis zf j), CSSTower.run_append,
        List.take_append_drop]
      exact CSSTower.run_r_of_notMem (fun hm => List.disjoint_of_nodup_append hnd' hS hm) _
    have hatt : attProg C.prog C.basis zf (Sum.inr ⟨j, u⟩) =
        (gadProg C.prog C.basis zf j).take 50 := by
      rw [attProg_prep C.prog C.basis zf u hq, ← gadProg_take C.prog C.basis zf u hq]
      exact List.filter_eq_self.mpr fun y _ => List.all_eq_true.mpr fun _ _ => rfl
    obtain ⟨y, hy, hyS⟩ := List.mem_map.mp hS
    have e4 : (CSSTower.run β' ((gadProg C.prog C.basis zf j).take 50) G ω st0).r S =
        (CSSTower.run β' ((gadProg C.prog C.basis zf j).take 50) G ω 0).r S := by
      rw [← hyS]
      refine CSSTower.run_r_of_deadOK _ _ (hatt ▸ deadOK_attProg_prep C.prog C.basis zf u hq) _ _
        (fun x hx => ?_) y hy
      have hxe : x ∈ gadProg C.prog C.basis zf j := List.mem_of_mem_take hx
      have hxb : x.1 ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst := by
        rw [hPi]
        simp only [blockProg, List.map_append]
        exact List.mem_append_left _ (List.mem_map_of_mem hxe)
      exact CSSTower.run_r_of_notMem
        (notMem_prefixProg_of_mem_blockProg C.basis zf C.nodup hi hxb) 0
    have key : ∀ b : Bool, (CSSTower.run (fun s => (ownPic b).basis ((ft C zf).basis s))
        (attProg C.prog C.basis zf (Sum.inr ⟨j, u⟩)) (fun s => pic (ownPic b) (ψ s)) ω 0).r S =
        (CSSTower.run (fun s => (ancPic b).basis (sBasis C.prog C.basis zf s))
          (attProg C.prog C.basis zf (Sum.inr ⟨j, u⟩))
          (fun s => if b then (ψ s).2 else (ψ s).1) ω 0).r S := by
      intro b
      cases b <;> rfl
    rw [← hatt] at e3 e4
    exact e1.trans (e2.trans (e3.trans (e4.trans (key (C.basis j)))))

end Compile

end AGP
