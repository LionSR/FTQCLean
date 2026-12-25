/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSFTRecords
import FTQCLean.FT.Threshold.AGP.CSSWordFeat

/-!
# What the decoder of `FT(C)` reads

The decoder of `FT(C)` (`AGP.Compile.trackUpto`) after the parts replacing the first `m`
locations of `C` reads only the records of their sites, and the record of a site is written by the
part of its location. So the decoded values of a link depend only on the faults in the parts up to
the location it leaves (`AGP.Compile.decAp_congr`). The EC gadgets of some links out of a location
act on their own blocks only: faults there change neither the blocks nor the records of the other
links out of the location (`CSSTower.run_agree_off`, `AGP.Compile.decAp_congr_of_ecProg`).

The decoder through the EC gadget of a link updates the frame of its block by the correction of the
syndrome of its word (`AGP.Compile.est_trStep_of_link`), so the frame of a block has the syndrome
of the word of the last EC gadget on it (`AGP.Compile.syn_est_trackUpto`).

## Main statements

* `CSSTower.run_agree_off`: faults on locations that act inside a set of qubits change the run
  only on these qubits and the records of these locations.
* `AGP.Compile.trackUpto_congr`: the decoder reads the records of the parts it went through.
* `AGP.Compile.est_trStep_of_link`, `AGP.Compile.syn_est_trackUpto`: the frame of a block after an
  EC gadget.
* `AGP.Compile.decAp_congr`, `AGP.Compile.decAp_congr_of_ecProg`, `AGP.Compile.decRp_congr`: the
  faults that the decoded values read.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **Faults inside a set of qubits stay there**: if every location of `P` either is marked by `T`
and acts inside `S`, or is not marked and acts outside `S`, the faults and the tape differ only at
marked locations, and the two states agree outside `S` and off the marked records, the runs agree
outside `S` and off the marked records. -/
theorem run_agree_off (S : Q → Bool) (T : L → Bool) (β : L → Bool) :
    ∀ (P : List (L × Op Q)),
      (∀ x ∈ P, (T x.1 = true ∧ ∀ q ∈ x.2.supp, S q = true) ∨
        (T x.1 = false ∧ ∀ q ∈ x.2.supp, S q = false)) →
      ∀ {G G' : L → PF} {ω ω' : L → Bool},
      (∀ x ∈ P, T x.1 = false → G x.1 = G' x.1 ∧ ω x.1 = ω' x.1) →
      ∀ {s s' : PSt Q L}, (∀ q, S q = false → s.v q = s'.v q) →
        (∀ l, T l = false → s.r l = s'.r l) →
        (∀ q, S q = false → (run β P G ω s).v q = (run β P G' ω' s').v q) ∧
          ∀ l, T l = false → (run β P G ω s).r l = (run β P G' ω' s').r l := by
  intro P
  induction P with
  | nil => exact fun _ _ _ _ _ _ _ _ hv hr => ⟨hv, hr⟩
  | cons x P ih =>
    intro hP G G' ω ω' hG s s' hv hr
    simp only [run_cons]
    refine ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (fun y hy => hG y (List.mem_cons_of_mem _ hy)) (fun q hq => ?_) (fun l hl => ?_)
    · rcases hP x List.mem_cons_self with ⟨-, hin⟩ | ⟨hT, hout⟩
      · have hq' : q ∉ x.2.supp := fun hm => by rw [hin q hm] at hq; exact absurd hq (by decide)
        rw [step_v_of_notMem hq', step_v_of_notMem hq']
        exact hv q hq
      · obtain ⟨h1, h2⟩ := hG x List.mem_cons_self hT
        rw [h1, h2]
        by_cases hm : q ∈ x.2.supp
        · exact step_v_congr (fun u hu => hv u (hout u hu)) hm
        · rw [step_v_of_notMem hm, step_v_of_notMem hm]
          exact hv q hq
    · rcases hP x List.mem_cons_self with ⟨hT, -⟩ | ⟨hT, hout⟩
      · have hne : l ≠ x.1 := fun e => by rw [e, hT] at hl; exact absurd hl (by decide)
        rw [step_r_of_ne hne, step_r_of_ne hne]
        exact hr l hl
      · obtain ⟨h1, h2⟩ := hG x List.mem_cons_self hT
        rw [h1, h2]
        by_cases he : l = x.1
        · subst he
          exact step_r_congr (fun u hu => hv u (hout u hu)) (hr _ hl)
        · rw [step_r_of_ne he, step_r_of_ne he]
          exact hr l hl

end CSSTower

namespace AGP

namespace Compile

open CSSTower (FQ Lnk PSt W7)

open AGP.OneBlock (ownPic)

variable {Out : Type} {C : CSSTower.Circuit Out}

/-! ### What the decoder reads -/

section Reads

variable (p : Pic) {r r' : Site C.prog → Bool}

/-- The decoder through the EC gadgets of the links out of `l` on the qubits `qs` reads their
records only. -/
theorem trEcs_congr_on (l : C.L) (tr : CSSTower.TrSt C.Q C.L) (qs : List C.Q)
    (h : ∀ k : Lnk C.prog, k.val.1 = l → k.val.2 ∈ qs →
      ∀ e, r (DagExRec.Site.ec k e) = r' (DagExRec.Site.ec k e)) :
    trEcs C.prog p l r tr qs = trEcs C.prog p l r' tr qs := by
  induction qs generalizing tr with
  | nil => rfl
  | cons q qs ih =>
    simp only [trEcs, List.foldl_cons] at ih ⊢
    split
    · rename_i hl
      rw [ih _ fun k hk hq => h k hk (List.mem_cons_of_mem _ hq)]
      simp only [trEC, ecWord_congr p _ (h ⟨(l, q), hl⟩ rfl List.mem_cons_self)]
    · exact ih _ fun k hk hq => h k hk (List.mem_cons_of_mem _ hq)

/-- The decoder through the gadget of `l` reads its records only. -/
theorem trGad_congr_on (b : Bool) (l : C.L) (tr : CSSTower.TrSt C.Q C.L) (op : CSSTower.Op C.Q)
    (h : ∀ g, r (DagExRec.Site.gad l g) = r' (DagExRec.Site.gad l g)) :
    trGad C.prog p b l r tr op = trGad C.prog p b l r' tr op := by
  cases op with
  | meas q => simp only [trGad, measWord_congr l h]
  | _ => rfl

variable (zf : Lnk C.prog → Bool)

/-- The decoder through the part replacing a location reads its records only. -/
theorem trStep_congr_on (tr : CSSTower.TrSt C.Q C.L) (x : C.L × CSSTower.Op C.Q)
    (h : ∀ s ∈ (blockProg C.prog C.basis zf x).map Prod.fst, r s = r' s) :
    trStep C.prog p C.basis r tr x = trStep C.prog p C.basis r' tr x := by
  unfold trStep
  rw [trGad_congr_on p _ _ _ _ fun g => h _ ?_]
  · refine trEcs_congr_on p _ _ _ fun k hk hq e => h _ ?_
    simp only [blockProg, List.map_append]
    refine List.mem_append_right _ ((DagExRec.mem_trailingECs (ecProg_fst C.basis zf)).mpr
      ⟨k, e, List.mem_finRange e, hk, hq, rfl⟩)
  · simp only [blockProg, List.map_append]
    exact List.mem_append_left _ (mem_gadProg_fst C.basis zf _ g)

/-- **The decoder reads the records of the parts it went through.** -/
theorem trackUpto_congr (m : ℕ)
    (h : ∀ s ∈ (prefixProg C.prog C.basis zf m).map Prod.fst, r s = r' s) :
    trackUpto C.prog C.basis p r m = trackUpto C.prog C.basis p r' m := by
  unfold trackUpto
  generalize (⟨0, 0⟩ : CSSTower.TrSt C.Q C.L) = tr
  unfold prefixProg at h
  generalize C.prog.take m = xs at h ⊢
  induction xs generalizing tr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.mem_append] at h
    rw [List.foldl_cons, List.foldl_cons, trStep_congr_on p zf tr x fun s hs => h s (Or.inl hs)]
    exact ih _ fun s hs => h s (Or.inr hs)

end Reads

/-! ### The frame after an EC gadget -/

section Frame

variable (p : Pic) (r : Site C.prog → Bool)

/-- The decoder after `i + 1` parts: one step after `i` parts. -/
theorem trackUpto_succ {i : ℕ} (hi : i < C.prog.length) :
    trackUpto C.prog C.basis p r (i + 1) =
      trStep C.prog p C.basis r (trackUpto C.prog C.basis p r i) C.prog[i] := by
  unfold trackUpto
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.foldl_append]
  rfl

/-- The decoder through the EC gadget of a link updates the frame of its block. -/
theorem est_trEC (k : Lnk C.prog) (tr : CSSTower.TrSt C.Q C.L) :
    (trEC C.prog p k r tr).est k.val.2 = ecUpd (ecWord p r k) (tr.est k.val.2) := by
  simp [trEC, ecUpd]

/-- **The frame of the block of a link after its EC gadget**: the frame after the gadget, updated
by the correction of the syndrome of the word of the EC gadget. -/
theorem est_trStep_of_link (tr : CSSTower.TrSt C.Q C.L) (x : C.L × CSSTower.Op C.Q)
    (k : Lnk C.prog) (hk : k.val.1 = x.1) (hq : k.val.2 ∈ x.2.supp) :
    (trStep C.prog p C.basis r tr x).est k.val.2 =
      ecUpd (ecWord p r k) ((trGad C.prog p (C.basis x.1) x.1 r tr x.2).est k.val.2) := by
  obtain ⟨pre, post, hs⟩ := List.append_of_mem hq
  have hnd := CSSTower.Op.supp_nodup x.2
  rw [hs, List.nodup_middle, List.nodup_cons] at hnd
  have h1 : k.val.2 ∉ pre := fun h => hnd.1 (List.mem_append_left _ h)
  have h2 : k.val.2 ∉ post := fun h => hnd.1 (List.mem_append_right _ h)
  simp only [trStep, trEcs]
  rw [hs, List.foldl_append, List.foldl_cons, foldl_trEC_est p x.1 r post h2]
  have hl : BitTower.IsLink (CSSTower.skel C.prog) (x.1, k.val.2) := hk ▸ k.property
  have hkk : (⟨(x.1, k.val.2), hl⟩ : Lnk C.prog) = k := Subtype.ext (Prod.ext hk.symm rfl)
  simp only [hl, ↓reduceDIte]
  rw [hkk, est_trEC, foldl_trEC_est p x.1 r pre h1]

/-- **The frame of the block of a link has the syndrome of the word of its EC gadget**, at any
time between the location it leaves and the location it enters. -/
theorem syn_est_trackUpto (k : Lnk C.prog) {t : ℕ}
    (ht : BitTower.lpos C.prog k.val.1 < t) (htc : t ≤ BitTower.lpos C.prog k.cons) :
    CSSTower.syn ((trackUpto C.prog C.basis p r t).est k.val.2) =
      CSSTower.syn (ecWord p r k) := by
  obtain ⟨i, hi, hk, hl⟩ := exists_getElem_link C k
  rw [hl] at ht
  rw [trackUpto_est_of_lt_cons C.nodup C.basis p r k hi hk ht htc, trackUpto_succ p r hi,
    est_trStep_of_link p r _ _ k hk.symm (by rw [← outs_getElem C.nodup hi, hk]; exact
      k.property.1), syn_ecUpd]

end Frame

/-! ### The faults that the decoded values read -/

section Faults

variable (zf : Lnk C.prog → Bool)

/-- The sites of fewer parts are sites of more parts. -/
theorem mem_prefixProg_mono {i m : ℕ} (him : i ≤ m) {s : Site C.prog}
    (hs : s ∈ (prefixProg C.prog C.basis zf i).map Prod.fst) :
    s ∈ (prefixProg C.prog C.basis zf m).map Prod.fst := by
  rw [prefixProg, show m = i + (m - i) by omega, List.take_add, List.flatMap_append,
    List.map_append]
  exact List.mem_append_left _ hs

/-- A site of the first `m` parts is a site of the part replacing one of the first `m`
locations. -/
theorem exists_mem_blockProg {m : ℕ} {s : Site C.prog}
    (hs : s ∈ (prefixProg C.prog C.basis zf m).map Prod.fst) :
    ∃ i, ∃ hi : i < C.prog.length, i < m ∧
      s ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst := by
  rw [prefixProg, List.map_flatMap, List.mem_flatMap] at hs
  obtain ⟨x, hx, hs⟩ := hs
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take] at hn
  refine ⟨n, by omega, by omega, ?_⟩
  rwa [List.getElem_take] at hs

/-- The sites of the part replacing the location at position `i` lie in the first `i + 1`
parts. -/
theorem mem_prefixProg_succ {i : ℕ} (hi : i < C.prog.length) {s : Site C.prog}
    (hs : s ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst) :
    s ∈ (prefixProg C.prog C.basis zf (i + 1)).map Prod.fst := by
  rw [prefixProg_succ (P := C.prog) (β := C.basis) (zf := zf) hi, List.map_append]
  exact List.mem_append_right _ hs

/-- **The record of a site in the first `m` parts reads the faults there only.** -/
theorem record_congr_prefixProg {F F' : Site C.prog → CSSTower.Fault} (ω : Site C.prog → Bool)
    {m : ℕ} (h : ∀ s ∈ (prefixProg C.prog C.basis zf m).map Prod.fst, F s = F' s)
    {s : Site C.prog} (hs : s ∈ (prefixProg C.prog C.basis zf m).map Prod.fst) :
    (ft C zf).record F ω s = (ft C zf).record F' ω s := by
  obtain ⟨i, hi, him, hsb⟩ := exists_mem_blockProg zf hs
  rw [record_eq_picRun, record_eq_picRun]
  set p := ownPic ((ft C zf).basis s)
  have e1 : (picRun C zf p F ω (ft C zf).prog).r s = (CSSTower.run
      (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
      (fun s => pic p (F s)) ω 0).r s :=
    run_r_ftProg C.basis zf C.nodup hi hsb _ _ ω 0
  have e2 : (picRun C zf p F' ω (ft C zf).prog).r s = (CSSTower.run
      (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
      (fun s => pic p (F' s)) ω 0).r s :=
    run_r_ftProg C.basis zf C.nodup hi hsb _ _ ω 0
  have e3 : CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf (i + 1)) (fun s => pic p (F s)) ω 0 =
      CSSTower.run (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
        (fun s => pic p (F' s)) ω 0 :=
    CSSTower.run_congr (fun (x : Site C.prog × CSSTower.Op (FQ C.prog)) hx => ⟨rfl,
      congrArg (pic p) (h x.1 (mem_prefixProg_mono zf (show i + 1 ≤ m by omega)
        (List.mem_map_of_mem hx))), rfl⟩) 0
  exact e1.trans ((congrArg (fun st => CSSTower.PSt.r st s) e3).trans e2.symm)

/-- **The decoded value of a link reads the faults in the parts up to the location it
leaves.** -/
theorem decAp_congr {F F' : Site C.prog → CSSTower.Fault} (ω : Site C.prog → Bool) (p : Pic)
    (k : Lnk C.prog)
    (h : ∀ s ∈ (prefixProg C.prog C.basis zf (BitTower.lpos C.prog k.val.1 + 1)).map Prod.fst,
      F s = F' s) :
    decAp C zf F ω p k = decAp C zf F' ω p k := by
  unfold decAp
  rw [trackUpto_congr p zf _ fun s hs => record_congr_prefixProg zf ω h hs]
  congr 2
  funext c
  simp only [blockWord, picRun]
  have e3 : CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf (BitTower.lpos C.prog k.val.1 + 1))
      (fun s => pic p (F s)) ω 0 = CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf (BitTower.lpos C.prog k.val.1 + 1))
      (fun s => pic p (F' s)) ω 0 :=
    CSSTower.run_congr (fun (x : Site C.prog × CSSTower.Op (FQ C.prog)) hx => ⟨rfl,
      congrArg (pic p) (h x.1 (List.mem_map_of_mem hx)), rfl⟩) 0
  exact congrArg (fun st => CSSTower.PSt.v st _) e3

/-- The sites before the part replacing a location are no sites of the EC gadgets of its
outgoing links. -/
theorem notMem_ecProg_of_prefixProg {i : ℕ} (hi : i < C.prog.length) (k' : Lnk C.prog)
    (hk' : C.prog[i].1 = k'.val.1) {s : Site C.prog}
    (hs : s ∈ (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf k'.val.1).map
      Prod.fst) :
    s ∉ (ecProg C.prog C.basis zf k').map Prod.fst := by
  intro he
  rw [List.map_append] at hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    exact notMem_prefixProg_of_mem_blockProg C.basis zf C.nodup hi
      (List.mem_map_of_mem (ecProg_subset_blockProg C.basis zf C.nodup hi k' hk' hy)) hs
  · rw [ecProg_fst] at he
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp he
    exact ec_notMem_gadProg C.basis zf k' e _ hs

/-- Two links out of the same location on the same qubit are equal. -/
theorem lnk_eq_of_fst_eq {k k' : Lnk C.prog} (h1 : k.val.1 = k'.val.1) (h2 : k.val.2 = k'.val.2) :
    k = k' :=
  Subtype.ext (Prod.ext h1 h2)

variable {F F' : Site C.prog → CSSTower.Fault} (ω : Site C.prog → Bool) {i : ℕ}
  (hi : i < C.prog.length) (K : Lnk C.prog → Bool)
  (hK : ∀ k', K k' = true → C.prog[i].1 = k'.val.1)
  (h : ∀ s, (∀ k', K k' = true → s ∉ (ecProg C.prog C.basis zf k').map Prod.fst) → F s = F' s)
include hi hK h

/-- **Faults in the EC gadgets of some links out of a location** (those of `K`): after the part
replacing it, the runs agree off the blocks of these links and off the records of their EC
gadgets. -/
theorem run_prefixProg_agree_off (p : Pic) :
    (∀ a, (∀ k', K k' = true → ecQubits C.prog k' a = false) →
      (CSSTower.run (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
        (fun s => pic p (F s)) ω 0).v a =
      (CSSTower.run (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
        (fun s => pic p (F' s)) ω 0).v a) ∧
    ∀ s, (∀ k', K k' = true → s ∉ (ecProg C.prog C.basis zf k').map Prod.fst) →
      (CSSTower.run (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
        (fun s => pic p (F s)) ω 0).r s =
      (CSSTower.run (fun s => p.basis ((ft C zf).basis s)) (prefixProg C.prog C.basis zf (i + 1))
        (fun s => pic p (F' s)) ω 0).r s := by
  have hpre : ∀ s ∈ (prefixProg C.prog C.basis zf i ++
      gadProg C.prog C.basis zf C.prog[i].1).map Prod.fst,
      ∀ k', K k' = true → s ∉ (ecProg C.prog C.basis zf k').map Prod.fst := fun s hs k' hk' =>
    notMem_ecProg_of_prefixProg zf hi k' (hK k' hk') (by rw [← hK k' hk']; exact hs)
  have e0 : CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1)
      (fun s => pic p (F s)) ω 0 = CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1)
      (fun s => pic p (F' s)) ω 0 :=
    CSSTower.run_congr (fun x hx => ⟨rfl, by
      rw [h x.1 (hpre x.1 (List.mem_map_of_mem hx))], rfl⟩) 0
  have hsplit : prefixProg C.prog C.basis zf (i + 1) =
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1) ++
        DagExRec.trailingECs (ecProg C.prog C.basis zf) C.prog[i].1 C.prog[i].2.supp := by
    rw [prefixProg_succ (P := C.prog) (β := C.basis) (zf := zf) hi, blockProg, List.append_assoc]
  have key := CSSTower.run_agree_off
    (fun a => decide (∃ k', K k' = true ∧ ecQubits C.prog k' a = true))
    (fun l => decide (∃ k', K k' = true ∧ l ∈ (ecProg C.prog C.basis zf k').map Prod.fst))
    (fun s => p.basis ((ft C zf).basis s))
    (DagExRec.trailingECs (ecProg C.prog C.basis zf) C.prog[i].1 C.prog[i].2.supp)
    (fun y hy => ?_) (G := fun s => pic p (F s)) (G' := fun s => pic p (F' s)) (ω := ω)
    (ω' := ω) (fun y _ hT => ⟨by
      rw [h y.1 fun k' hk' hm => by
        simp only [decide_eq_false_iff_not] at hT
        exact hT ⟨k', hk', hm⟩], rfl⟩)
    (s := CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1)
      (fun s => pic p (F s)) ω 0)
    (s' := CSSTower.run (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1)
      (fun s => pic p (F' s)) ω 0) (fun _ _ => congrArg (fun st => CSSTower.PSt.v st _) e0)
    (fun _ _ => congrArg (fun st => CSSTower.PSt.r st _) e0)
  · rw [hsplit]
    have a1 := CSSTower.run_append (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1)
      (DagExRec.trailingECs (ecProg C.prog C.basis zf) C.prog[i].1 C.prog[i].2.supp)
      (fun s => pic p (F s)) ω 0
    have a2 := CSSTower.run_append (fun s => p.basis ((ft C zf).basis s))
      (prefixProg C.prog C.basis zf i ++ gadProg C.prog C.basis zf C.prog[i].1)
      (DagExRec.trailingECs (ecProg C.prog C.basis zf) C.prog[i].1 C.prog[i].2.supp)
      (fun s => pic p (F' s)) ω 0
    refine ⟨fun a ha => (congrArg (fun st => CSSTower.PSt.v st a) a1).trans ((key.1 a ?_).trans
      (congrArg (fun st => CSSTower.PSt.v st a) a2).symm), fun s hs =>
      (congrArg (fun st => CSSTower.PSt.r st s) a1).trans ((key.2 s ?_).trans
      (congrArg (fun st => CSSTower.PSt.r st s) a2).symm)⟩
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      exact fun k' hk' e => by rw [ha k' hk'] at e; exact absurd e (by decide)
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      exact hs
  · obtain ⟨k'', hk1, -, hy2⟩ := mem_trailingECs_ecProg C.basis zf hy
    by_cases hKk : K k'' = true
    · exact Or.inl ⟨decide_eq_true ⟨k'', hKk, List.mem_map_of_mem (f := Prod.fst) hy2⟩,
        fun q hq => decide_eq_true ⟨k'', hKk, ecQubits_ecProg C.basis zf hy2 hq⟩⟩
    · have hne : ∀ k', K k' = true → k''.val.2 ≠ k'.val.2 := fun k' hk' he =>
        hKk (lnk_eq_of_fst_eq (hk1.trans (hK k' hk')) he ▸ hk')
      refine Or.inr ⟨?_, fun q hq => ?_⟩
      · simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro k' hk' hm
        rw [ecProg_fst] at hm
        obtain ⟨e, -, he'⟩ := List.mem_map.mp hm
        have hm2 := List.mem_map_of_mem (f := Prod.fst) hy2
        rw [ecProg_fst] at hm2
        obtain ⟨e2, -, he2⟩ := List.mem_map.mp hm2
        rw [← he2] at he'
        exact hne k' hk' (by rw [(DagExRec.Site.ec_injective2 he').1])
      · simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro k' hk' e
        rw [ecQubits_ecProg_of_ne C.basis zf (hne k' hk') hy2 hq] at e
        exact absurd e (by decide)

/-- **A record off the EC gadgets of the links of `K`** reads the faults off them. -/
theorem record_congr_of_ecProg {s : Site C.prog}
    (hs : s ∈ (prefixProg C.prog C.basis zf (i + 1)).map Prod.fst)
    (hs' : ∀ k', K k' = true → s ∉ (ecProg C.prog C.basis zf k').map Prod.fst) :
    (ft C zf).record F ω s = (ft C zf).record F' ω s := by
  obtain ⟨i', hi', hii, hsb⟩ := exists_mem_blockProg zf hs
  rcases Nat.lt_or_ge i' i with hlt | hge
  · refine record_congr_prefixProg zf ω (m := i) (fun s' hs'' => h s' fun k' hk' => ?_)
      (mem_prefixProg_mono zf (by omega) (mem_prefixProg_succ zf hi' hsb))
    exact notMem_ecProg_of_prefixProg zf hi k' (hK k' hk')
      (by rw [List.map_append]; exact List.mem_append_left _ hs'')
  · have hii' : i' = i := by omega
    subst hii'
    rw [record_eq_picRun, record_eq_picRun]
    exact (run_r_ftProg C.basis zf C.nodup hi hsb _ (fun l => pic (ownPic ((ft C zf).basis s))
      (F l)) ω 0).trans (((run_prefixProg_agree_off zf ω hi K hK h
        (ownPic ((ft C zf).basis s))).2 s hs').trans
          (run_r_ftProg C.basis zf C.nodup hi hsb _ _ ω 0).symm)

/-- **The decoded value of a link out of the location that is not in `K`** reads no fault of the
EC gadgets of the links of `K`. -/
theorem decAp_congr_of_ecProg (p : Pic) (k : Lnk C.prog) (hk : C.prog[i].1 = k.val.1)
    (hKk : K k = false) : decAp C zf F ω p k = decAp C zf F' ω p k := by
  have hne : ∀ k', K k' = true → k.val.2 ≠ k'.val.2 := fun k' hk' he => by
    rw [lnk_eq_of_fst_eq (hk.symm.trans (hK k' hk')) he, hk'] at hKk
    exact absurd hKk (by decide)
  have hl : BitTower.lpos C.prog k.val.1 = i := by rw [← hk, lpos_getElem C.nodup hi]
  have hkq : k.val.2 ∈ C.prog[i].2.supp := by
    rw [← outs_getElem C.nodup hi, hk]
    exact k.property.1
  unfold decAp
  rw [hl]
  rw [trackUpto_succ p ((ft C zf).record F ω) hi, trackUpto_succ p ((ft C zf).record F' ω) hi]
  rw [est_trStep_of_link p ((ft C zf).record F ω) _ _ k hk.symm hkq,
    est_trStep_of_link p ((ft C zf).record F' ω) _ _ k hk.symm hkq]
  have hrec : ∀ s ∈ (prefixProg C.prog C.basis zf (i + 1)).map Prod.fst,
      (∀ k', K k' = true → s ∉ (ecProg C.prog C.basis zf k').map Prod.fst) →
        (ft C zf).record F ω s = (ft C zf).record F' ω s :=
    fun s hs hs' => record_congr_of_ecProg zf ω hi K hK h hs hs'
  have hbl : ∀ s ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst,
      s ∈ (prefixProg C.prog C.basis zf (i + 1)).map Prod.fst :=
    fun s hs => mem_prefixProg_succ zf hi hs
  have hpre : ∀ s ∈ (prefixProg C.prog C.basis zf i).map Prod.fst,
      (ft C zf).record F ω s = (ft C zf).record F' ω s := fun s hs =>
    record_congr_prefixProg zf ω (fun s' hs' => h s' fun k' hk' =>
      notMem_ecProg_of_prefixProg zf hi k' (hK k' hk')
        (by rw [List.map_append]; exact List.mem_append_left _ hs')) hs
  rw [trackUpto_congr p zf i hpre]
  have hgad : ∀ g : Fin (gadLen (C.prog.lookup C.prog[i].1)),
      (ft C zf).record F ω (DagExRec.Site.gad C.prog[i].1 g) =
      (ft C zf).record F' ω (DagExRec.Site.gad C.prog[i].1 g) := fun g => by
    have hm : DagExRec.Site.gad C.prog[i].1 g ∈ (blockProg C.prog C.basis zf C.prog[i]).map
        Prod.fst := by
      rw [blockProg, List.map_append]
      exact List.mem_append_left _ (mem_gadProg_fst C.basis zf _ g)
    refine hrec _ (hbl _ hm) fun k' _ he => ?_
    rw [ecProg_fst] at he
    obtain ⟨e, -, he⟩ := List.mem_map.mp he
    simp [DagExRec.Site.ec, DagExRec.Site.gad] at he
  have hec : ∀ e, (ft C zf).record F ω (DagExRec.Site.ec k e) =
      (ft C zf).record F' ω (DagExRec.Site.ec k e) := fun e => by
    have hm : DagExRec.Site.ec k e ∈ (blockProg C.prog C.basis zf C.prog[i]).map Prod.fst := by
      obtain ⟨y, hy, he⟩ := List.mem_map.mp (mem_ecProg_fst C.basis zf k e)
      exact he ▸ List.mem_map_of_mem (ecProg_subset_blockProg C.basis zf C.nodup hi k hk hy)
    refine hrec _ (hbl _ hm) fun k' hk' he => ?_
    rw [ecProg_fst] at he
    obtain ⟨e', -, he'⟩ := List.mem_map.mp he
    exact hne k' hk' (by rw [← (DagExRec.Site.ec_injective2 he').1])
  rw [trGad_congr_on p _ _ _ _ hgad, ecWord_congr p k hec]
  congr 2
  funext c
  exact (run_prefixProg_agree_off zf ω hi K hK h p).1 _ fun k' hk' => by
    simp [ecQubits, hne k' hk']

end Faults

end Compile

end AGP
