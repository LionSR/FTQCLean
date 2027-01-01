/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Step
import FTQCLean.FT.Threshold.AGP.Compiled.TapeShift

/-!
# The postselected `[[4, 2, 2]]` simulation is exact

For every fault path `Φ` and tape `ω` of `FT(C)` (`PostSelC4.Compile.ft`), the run of `FT(C)` is
the run of `C` with the faults `G Φ` (`PostSelC4.Compile.simF`) and the tape `π Φ ω`
(`PostSelC4.Compile.simW`) when the predicted parity checks all vanish
(`PostSelC4.Compile.AccF`), and is rejected otherwise:

* `PostSelC4.Compile.outcome_ft_of_accF`: accepted runs simulate `C`;
* `PostSelC4.Compile.outcome_ft_of_not_accF`: the other runs are rejected.

This holds for every circuit `C` of the circuit model of P. Aliferis, D. Gottesman and
J. Preskill, in which every qubit begins with a preparation and measurements are destructive
(`CSSTower.Circuit.IsPrepInit`, `CSSTower.Circuit.IsMeasDestructive`). The proof runs the
simulation of the step (`PostSelC4.Compile.step_link`, `PostSelC4.Compile.step_rec`) along the
program of `C`, in each picture.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§11.1, 12.1; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Definition 10.6.
-/

open CSSTower

namespace PostSelC4.Compile

/-! ### Records at locations that do not measure -/

/-- A run leaves the record of a location that does not measure. -/
theorem run_r_of_mem_not_meas {X L' : Type} [DecidableEq X] [DecidableEq L']
    {Pf : List (L' × CSSTower.Op X)} (hP : (Pf.map Prod.fst).Nodup) {l : L'} {o : CSSTower.Op X}
    (hl : (l, o) ∈ Pf)
    (ho : ∀ q, o ≠ .meas q) (β : L' → Bool) (F : L' → PF) (ω : L' → Bool) (s : PSt X L') :
    (run β Pf F ω s).r l = s.r l := by
  induction Pf generalizing s with
  | nil => simp at hl
  | cons y Pf ih =>
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [run_cons]
    rcases List.mem_cons.mp hl with rfl | hl'
    · rw [run_r_of_notMem hP.1]
      cases o with
      | meas q => exact absurd rfl (ho q)
      | prep q => rfl
      | wait q => rfl
      | cnot a c h =>
        simp only [step]
        split_ifs <;> rfl
    · have hne : y.1 ≠ l := fun h => hP.1 (h ▸ List.mem_map_of_mem hl')
      rw [ih hP.2 hl', step_r_of_ne (Ne.symm hne)]

/-- Whether an elementary location measures. -/
def measA : AGP.Op → Bool
  | .measZ _ => true
  | .measX _ => true
  | _ => false

theorem place_ne_meas {X : Type} [DecidableEq X] (ι : ℕ → X) {o : AGP.Op} (ho : measA o = false)
    (q : X) : o.place ι ≠ .meas q := by
  cases o with
  | cnot c t =>
    by_cases h : ι c = ι t <;> simp [AGP.Op.place, h]
  | measZ _ => exact absurd ho (by simp [measA])
  | measX _ => exact absurd ho (by simp [measA])
  | _ => simp [AGP.Op.place]

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool)

/-- The locations of a gadget that is not a measurement do not measure. -/
theorem gadLoc_ne_meas (j : L) (b : Bool) :
    ∀ (o : Option (CSSTower.Op Q)), (∀ q, o ≠ some (.meas q)) →
      ∀ (g : Fin (gadLen o)) (q' : FQ P), gadLoc P j b o g ≠ .meas q'
  | some (.prep _), _, g, q' => place_ne_meas _ (by
      have h : ∀ a < 6, measA ((prepOps b).getD a (.restG 0)) = false := by
        cases b <;> decide +kernel
      exact h g g.isLt) q'
  | some (.cnot _ _ _), _, g, q' => place_ne_meas _ (by
      have h : ∀ a < 4, measA (cnotOps.getD a (.restG 0)) = false := by decide +kernel
      exact h g g.isLt) q'
  | some (.meas q), h, _, _ => absurd rfl (h q)
  | some (.wait _), _, g, q' => place_ne_meas _ (by
      have h : ∀ a < 4, measA (waitOps.getD a (.restG 0)) = false := by decide +kernel
      exact h g g.isLt) q'
  | none, _, g, _ => g.elim0

/-- Every location of `FT(C)` is the location of its site. -/
theorem snd_eq_siteLoc_of_mem {y : Site P × CSSTower.Op (FQ P)} (hy : y ∈ ftProg P β) :
    y.2 = siteLoc P β y.1 := by
  obtain ⟨x, -, hy⟩ := List.mem_flatMap.mp hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rfl
  · obtain ⟨q, -, hy⟩ := List.mem_flatMap.mp hy
    split_ifs at hy
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
      rfl
    · simp at hy

/-! ### The runs along the program of `C` -/

/-- The run of `FT(C)` in the picture `p` through the parts replacing the first `m` locations
of `C`. -/
def ftRunP (p : AGP.Pic) (Φ : Site P → Fault) (ω : Site P → Bool) (m : ℕ) :
    PSt (FQ P) (Site P) :=
  run (ftB P β p) ((P.take m).flatMap (segFT β)) (picFs p Φ) ω 0

/-- The run of `C` in the picture `p` through its first `m` locations, with the faults `G Φ` and
the tape `π Φ ω`. -/
def dRunP (p : AGP.Pic) (Φ : Site P → Fault) (ω : Site P → Bool) (m : ℕ) : PSt Q L :=
  run (fun l => p.basis (β l)) (P.take m) (fun l => simFP β p Φ l) (simW β Φ ω) 0

/-- The decoder of the picture `p` through the first `m` locations of `C`. -/
def trkP (p : AGP.Pic) (r : Site P → Bool) (m : ℕ) : TrSt Q L :=
  (P.take m).foldl (trStep P p β r) (0, 0)

theorem take_succ_eq {α : Type*} (l : List α) {m : ℕ} (hm : m < l.length) :
    l.take (m + 1) = l.take m ++ [l[m]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm]
  rfl

theorem ftRunP_succ (p : AGP.Pic) (Φ : Site P → Fault) (ω : Site P → Bool) {m : ℕ}
    (hm : m < P.length) :
    ftRunP β p Φ ω (m + 1) =
      run (ftB P β p) (segFT β P[m]) (picFs p Φ) ω (ftRunP β p Φ ω m) := by
  rw [ftRunP, take_succ_eq P hm, List.flatMap_append, run_append]
  simp [ftRunP]

theorem dRunP_succ (p : AGP.Pic) (Φ : Site P → Fault) (ω : Site P → Bool) {m : ℕ}
    (hm : m < P.length) :
    dRunP β p Φ ω (m + 1) = step (p.basis (β P[m].1)) P[m].1 P[m].2 (simFP β p Φ P[m].1)
      (simW β Φ ω P[m].1) (dRunP β p Φ ω m) := by
  rw [dRunP, take_succ_eq P hm, run_append, run_cons, run_nil]
  rfl

theorem trkP_succ (p : AGP.Pic) (r : Site P → Bool) {m : ℕ} (hm : m < P.length) :
    trkP β p r (m + 1) = trStep P p β r (trkP β p r m) P[m] := by
  rw [trkP, take_succ_eq P hm, List.foldl_append]
  rfl

/-! ### The sites of the part replacing one location -/

theorem mem_segFT_gad (x : L × CSSTower.Op Q) (g : Fin (gadLen (P.lookup x.1))) :
    gadS P x.1 g ∈ (segFT β x).map Prod.fst := by
  rw [segFT, List.map_append, gadProg_fst]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange g))

theorem mem_segFT_ec (hP : (P.map Prod.fst).Nodup) {x : L × CSSTower.Op Q} (hx : x ∈ P)
    (k : EdLnk P) (hk : k.val.1 = x.1) (e : Fin 28) :
    DagExRec.Site.ec k e ∈ (segFT β x).map Prod.fst := by
  have hs := EdLnk.mem_supp hP k (op := x.2) (by rw [hk]; exact hx)
  obtain ⟨⟨j, q⟩, h⟩ := k
  simp only at hk hs
  subst hk
  rw [segFT, List.map_append]
  refine List.mem_append_right _ (List.mem_map.mpr ⟨(DagExRec.Site.ec ⟨(x.1, q), h⟩ e,
    siteLoc P β (DagExRec.Site.ec ⟨(x.1, q), h⟩ e)), ?_, rfl⟩)
  refine List.mem_flatMap.mpr ⟨q, hs, ?_⟩
  rw [dite_eq_left h]
  exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩

/-- The sites of the part replacing the location at position `m` occur neither before nor after
it. -/
theorem seg_disjoint (hP : (P.map Prod.fst).Nodup) {m : ℕ} (hm : m < P.length) {s : Site P}
    (hs : s ∈ (segFT β P[m]).map Prod.fst) :
    s ∉ ((P.take m).flatMap (segFT β)).map Prod.fst ∧
      s ∉ ((P.drop (m + 1)).flatMap (segFT β)).map Prod.fst := by
  have h := nodup_ftProg β hP
  have e : P.flatMap (segFT (P := P) β) =
      (P.take m ++ P[m] :: P.drop (m + 1)).flatMap (segFT (P := P) β) :=
    congrArg (fun l : List (L × CSSTower.Op Q) => l.flatMap (segFT (P := P) β))
      (AGP.Compile.eq_around hm)
  rw [ftProg_eq_flatMap, e, List.flatMap_append, List.flatMap_cons, List.map_append,
    List.map_append] at h
  refine ⟨fun h1 => List.disjoint_of_nodup_append h h1 (List.mem_append_left _ hs), fun h2 => ?_⟩
  exact List.disjoint_of_nodup_append (List.nodup_append.mp h).2.1 hs h2

theorem ftRunP_r_seg (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (ω : Site P → Bool) {m : ℕ} (hm : m < P.length) {s : Site P}
    (hs : s ∈ (segFT β P[m]).map Prod.fst) : (ftRunP β p Φ ω m).r s = false :=
  run_r_of_notMem (seg_disjoint β hP hm hs).1 _

theorem ftRunP_length_r_seg (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (ω : Site P → Bool) {m : ℕ} (hm : m < P.length) {s : Site P}
    (hs : s ∈ (segFT β P[m]).map Prod.fst) :
    (ftRunP β p Φ ω P.length).r s = (ftRunP β p Φ ω (m + 1)).r s := by
  have e : ftRunP β p Φ ω P.length = run (ftB P β p) ((P.drop (m + 1)).flatMap (segFT β))
      (picFs p Φ) ω (ftRunP β p Φ ω (m + 1)) := by
    rw [ftRunP, ftRunP, List.take_length, ← run_append, ← List.flatMap_append,
      List.take_append_drop]
  rw [e]
  exact run_r_of_notMem (seg_disjoint β hP hm hs).2 _

/-! ### The invariant -/

/-- **The invariant of the simulation** after the first `m` locations of `C`, in the picture
`p`: the decoder has decoded the record of `C` so far, and the block of the consumer of every
live link holds, with the frame of the decoder, the bit of `C` on the link and the parity left by
its error detection. -/
def SimInv (p : AGP.Pic) (Φ : Site P → Fault) (ω : Site P → Bool) (r : Site P → Bool)
    (m : ℕ) : Prop :=
  (∀ l, (trkP β p r m).2 l = (dRunP β p Φ ω m).r l) ∧
    ∀ k : EdLnk P, BitTower.lpos P k.val.1 < m → m ≤ BitTower.lpos P k.cons →
      blkL p (ftRunP β p Φ ω m) (Sum.inl (k.cons, k.val.2)) + (trkP β p r m).1 k.val.2 =
          (dRunP β p Φ ω m).v k.val.2 ∧
        blkP (ftRunP β p Φ ω m) (Sum.inl (k.cons, k.val.2)) = edPar p (edF p Φ k)

variable (P) in
/-- The conditions on `C` used by the simulation: measured qubits are not used again but by a
preparation, and every location that is not a preparation has an incoming link with an error
detection on each of its qubits. -/
def SimHyp : Prop :=
  (∀ j q, (j, CSSTower.Op.meas q) ∈ P → edAt P (j, q) = false) ∧
    ∀ j op, (j, op) ∈ P → op.isPrep = false → ∀ q ∈ op.supp,
      ∃ k : EdLnk P, k.cons = j ∧ k.val.2 = q

/-- The inputs of the location at position `m`, from the invariant. -/
theorem hin_of_simInv (hP : (P.map Prod.fst).Nodup) {p : AGP.Pic} {Φ : Site P → Fault}
    {ω : Site P → Bool} {r : Site P → Bool} {m : ℕ} (hm : m < P.length)
    (hI : SimInv β p Φ ω r m) (k : EdLnk P) (hk : k.cons = P[m].1) :
    blkL p (ftRunP β p Φ ω m) (Sum.inl (P[m].1, k.val.2)) + (trkP β p r m).1 k.val.2 =
        (dRunP β p Φ ω m).v k.val.2 ∧
      blkP (ftRunP β p Φ ω m) (Sum.inl (P[m].1, k.val.2)) = edPar p (edF p Φ k) := by
  have hl : BitTower.lpos P k.cons = m := by rw [hk, AGP.Compile.lpos_getElem hP hm]
  have h := hI.2 k (hl ▸ EdLnk.lpos_lt hP k) hl.ge
  rwa [hk] at h

/-- **The invariant holds along the whole program of `C`**, when the record `r` read by the
decoder is the record of the picture `p` at the sites of `p`. -/
theorem simInv_all (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) (p : AGP.Pic)
    (Φ : Site P → Fault) (ω : Site P → Bool) (r : Site P → Bool)
    (hrec : ∀ s, ftB P β p s = false → r s = (ftRunP β p Φ ω P.length).r s) :
    ∀ m ≤ P.length, SimInv β p Φ ω r m := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ => rfl, fun k h _ => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm1
    have hm : m < P.length := hm1
    have hI := ih hm.le
    have hx : (P[m].1, P[m].2) ∈ P := List.getElem_mem hm
    have hlp := AGP.Compile.lpos_getElem hP hm
    have hin := hin_of_simInv β hP hm hI
    have hr : ∀ g : Fin (gadLen (P.lookup P[m].1)),
        (ftRunP β p Φ ω m).r (gadS P P[m].1 g) = false := fun g =>
      ftRunP_r_seg β hP p Φ ω hm (mem_segFT_gad β _ g)
    have hre : ∀ k : EdLnk P, k.val.1 = P[m].1 → ∀ e,
        (ftRunP β p Φ ω m).r (DagExRec.Site.ec k e) = false := fun k hk e =>
      ftRunP_r_seg β hP p Φ ω hm (mem_segFT_ec β hP hx k hk e)
    have hRe : ∀ k : EdLnk P, k.val.1 = P[m].1 → ∀ e,
        ftB P β p (DagExRec.Site.ec k e) = false → r (DagExRec.Site.ec k e) =
          (run (ftB P β p) (segFT β (P[m].1, P[m].2)) (picFs p Φ) ω
            (ftRunP β p Φ ω m)).r (DagExRec.Site.ec k e) := fun k hk e hb => by
      rw [hrec _ hb, ftRunP_length_r_seg β hP p Φ ω hm (mem_segFT_ec β hP hx k hk e),
        ftRunP_succ β p Φ ω hm]
    have hRg : ∀ g : Fin (gadLen (P.lookup P[m].1)), ftB P β p (gadS P P[m].1 g) = false →
        r (gadS P P[m].1 g) = (run (ftB P β p) (segFT β (P[m].1, P[m].2)) (picFs p Φ) ω
          (ftRunP β p Φ ω m)).r (gadS P P[m].1 g) := fun g hb => by
      rw [hrec _ hb, ftRunP_length_r_seg β hP p Φ ω hm (mem_segFT_gad β _ g),
        ftRunP_succ β p Φ ω hm]
    have hmd : ∀ q, P[m].2 = .meas q → edAt P (P[m].1, q) = false := fun q hq =>
      hH.1 _ q (hq ▸ hx)
    have hlink := hH.2 _ _ hx
    refine ⟨fun l => ?_, fun k hk1 hk2 => ?_⟩
    · rw [trkP_succ β p r hm, dRunP_succ β p Φ ω hm]
      exact step_rec β hP p Φ ω r hx hlink _ _ _ hin hr hRg hI.1 l
    · rw [trkP_succ β p r hm, dRunP_succ β p Φ ω hm, ftRunP_succ β p Φ ω hm]
      by_cases hkj : k.val.1 = P[m].1
      · obtain ⟨h1, h2, -⟩ := step_link β hP p Φ ω r hx hmd hlink _ _ _ hin hr hre hRe k hkj
        exact ⟨h1, h2⟩
      · have hsrc : k.val.1 ∈ P.map Prod.fst := by
          obtain ⟨op, hop⟩ := EdLnk.exists_mem k
          exact List.mem_map_of_mem hop
        have hlt : BitTower.lpos P k.val.1 < m := by
          refine lt_of_le_of_ne (Nat.lt_succ_iff.mp hk1) fun he => hkj ?_
          exact BitTower.lpos_injOn hsrc (List.mem_map_of_mem hx) (he.trans hlp.symm)
        have hcons : k.cons ≠ P[m].1 := fun he => by
          rw [he, hlp] at hk2
          omega
        have hq : k.val.2 ∉ P[m].2.supp :=
          AGP.Compile.notMem_supp_of_lt_cons hP ⟨k.val, isLink_of_edAt k.property⟩ hm hlt
            (show m < BitTower.lpos P k.cons by omega)
        have hl : P.lookup P[m].1 = some P[m].2 := AGP.Compile.lookup_eq_of_mem hP hx
        obtain ⟨h1, h2⟩ := hI.2 k hlt (by omega)
        refine ⟨?_, ?_⟩
        · rw [blkL_congr p (fun i => run_segFT_v β hP p _ ω hl _ k hkj hcons i),
            trStep_fst_of_notMem β p r _ hq, step_v_of_notMem hq]
          exact h1
        · rw [blkP_congr (fun i => run_segFT_v β hP p _ ω hl _ k hkj hcons i)]
          exact h2

/-- **The checks of the error detections take the predicted values.** -/
theorem chkEd_all (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) (p : AGP.Pic)
    (Φ : Site P → Fault) (ω : Site P → Bool) (r : Site P → Bool)
    (hrec : ∀ s, ftB P β p s = false → r s = (ftRunP β p Φ ω P.length).r s) (k : EdLnk P) :
    bits (edChkA p) (edRec (ftRunP β p Φ ω P.length).r k) = chkEd β p Φ k := by
  obtain ⟨op, hop⟩ := EdLnk.exists_mem k
  obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp hop
  have hx : (P[m].1, P[m].2) ∈ P := List.getElem_mem hm
  have hk : k.val.1 = P[m].1 := by rw [he]
  have hI := simInv_all β hP hH p Φ ω r hrec m hm.le
  have hRe : ∀ k' : EdLnk P, k'.val.1 = P[m].1 → ∀ e,
      ftB P β p (DagExRec.Site.ec k' e) = false → r (DagExRec.Site.ec k' e) =
        (run (ftB P β p) (segFT β (P[m].1, P[m].2)) (picFs p Φ) ω
          (ftRunP β p Φ ω m)).r (DagExRec.Site.ec k' e) := fun k' hk' e hb => by
    rw [hrec _ hb, ftRunP_length_r_seg β hP p Φ ω hm (mem_segFT_ec β hP hx k' hk' e),
      ftRunP_succ β p Φ ω hm]
  have h := (step_link β hP p Φ ω r hx (fun q hq => hH.1 _ q (hq ▸ hx)) (hH.2 _ _ hx) _ _ _
    (hin_of_simInv β hP hm hI) (fun g => ftRunP_r_seg β hP p Φ ω hm (mem_segFT_gad β _ g))
    (fun k' hk' e => ftRunP_r_seg β hP p Φ ω hm (mem_segFT_ec β hP hx k' hk' e)) hRe k hk).2.2
  rw [← h]
  congr 1
  funext n
  unfold edRec
  split_ifs with hn
  · rw [ftRunP_length_r_seg β hP p Φ ω hm (mem_segFT_ec β hP hx k hk ⟨n, hn⟩),
      ftRunP_succ β p Φ ω hm]
  · rfl

/-- **The checks of the measurement gadgets take the predicted values**, in the picture in which
each is read. -/
theorem chkMeas_all (hP : (P.map Prod.fst).Nodup) (hH : SimHyp P) (p : AGP.Pic)
    (Φ : Site P → Fault) (ω : Site P → Bool) (r : Site P → Bool)
    (hrec : ∀ s, ftB P β p s = false → r s = (ftRunP β p Φ ω P.length).r s) {j : L} {q : Q}
    (hx : (j, CSSTower.Op.meas q) ∈ P) (hb : p.basis (β j) = false) :
    bits [0, 1, 2, 3] (gadRec (ftRunP β p Φ ω P.length).r j) = chkMeas β Φ j := by
  obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp hx
  have hj : P[m].1 = j := by rw [he]
  have hq : P[m].2 = .meas q := by rw [he]
  subst hj
  have hI := simInv_all β hP hH p Φ ω r hrec m hm.le
  obtain ⟨k, hk1, hk2⟩ := hH.2 _ _ hx rfl q (by simp [Op.supp])
  have h := step_meas β hP p Φ ω hx hb ⟨k, hk1, hk2⟩ (ftRunP β p Φ ω m)
    (fun k' hk' => (hin_of_simInv β hP hm hI k' hk').2)
    (fun g => ftRunP_r_seg β hP p Φ ω hm (mem_segFT_gad β _ g))
  rw [← h]
  have hseg : segFT β P[m] = segFT (P := P) β (P[m].1, .meas q) := by rw [← hq]
  congr 1
  funext n
  unfold gadRec
  split_ifs with hn
  · rw [ftRunP_length_r_seg β hP p Φ ω hm (mem_segFT_gad β _ ⟨n, hn⟩), ftRunP_succ β p Φ ω hm,
      hseg]
  · rfl

/-- A list of labelled entries holds the entry its lookup finds. -/
theorem mem_of_lookup_eq_some {X : Type} {P' : List (L × X)} {j : L} {x : X}
    (h : P'.lookup j = some x) : (j, x) ∈ P' := by
  induction P' with
  | nil => simp [List.lookup] at h
  | cons y P' ih =>
    obtain ⟨l, o⟩ := y
    by_cases hl : j = l
    · subst hl
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [List.lookup, beq_false_of_ne hl] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **The gadgets that do not measure record nothing.** -/
theorem ftRunP_r_gad_of_not_meas (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic)
    (Φ : Site P → Fault) (ω : Site P → Bool) {j : L} (hnm : ∀ q, P.lookup j ≠ some (.meas q))
    (g : Fin (gadLen (P.lookup j))) : (ftRunP β p Φ ω P.length).r (gadS P j g) = false := by
  obtain ⟨op, hop⟩ : ∃ op, P.lookup j = some op := by
    cases h : P.lookup j with
    | none =>
      have := g.isLt
      simp only [h, gadLen] at this
      omega
    | some op => exact ⟨op, rfl⟩
  have hmem : (gadS P j g, siteLoc P β (gadS P j g)) ∈ ftProg P β := by
    rw [ftProg_eq_flatMap]
    refine List.mem_flatMap.mpr ⟨(j, op), mem_of_lookup_eq_some hop, ?_⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_finRange g, rfl⟩)
  rw [ftRunP, List.take_length, ← ftProg_eq_flatMap]
  exact run_r_of_mem_not_meas (nodup_ftProg β hP) hmem
    (fun q => gadLoc_ne_meas j (β j) (P.lookup j) hnm g q) _ _ _ _

/-- The parity of four records, as a sum. -/
theorem par4_eq_bits (f : ℕ → Bool) (n : ℕ) : par4 f n = bits [n, n + 1, n + 2, n + 3] f := by
  simp only [par4, bits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    add_assoc]

/-! ### Circuits -/

theorem any_filter_eq_lookup {X : Type} (P' : List (L × CSSTower.Op X))
    (hP : (P'.map Prod.fst).Nodup) (j : L) :
    (P'.filter fun x => decide (x.1 = j)).any (fun x => x.2.isPrep) =
      (P'.lookup j).any Op.isPrep := by
  induction P' with
  | nil => rfl
  | cons y P' ih =>
    obtain ⟨l, o⟩ := y
    simp only [List.map_cons, List.nodup_cons] at hP
    by_cases hl : l = j
    · subst hl
      have h0 : P'.filter (fun x => decide (x.1 = l)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx hj =>
          hP.1 (of_decide_eq_true hj ▸ List.mem_map_of_mem hx)
      simp [List.lookup, h0]
    · have hl' : j ≠ l := Ne.symm hl
      simp only [List.filter_cons, hl, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.lookup, beq_false_of_ne hl']
      exact ih hP.2

theorem isPrepAt_eq_lookup {Out : Type} (D : CSSTower.Circuit Out) (j : D.L) :
    D.isPrepAt j = (D.prog.lookup j).any Op.isPrep :=
  any_filter_eq_lookup D.prog D.nodup j

/-- **The circuit model of P. Aliferis, D. Gottesman and J. Preskill gives the conditions of the
simulation**: when every qubit begins with a preparation and measurements are destructive, a
measured qubit carries no error detection, and every location that does not prepare has an
incoming link with an error detection on each of its qubits. -/
theorem simHyp_of {Out : Type} (D : CSSTower.Circuit Out) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) : SimHyp D.prog := by
  refine ⟨fun j q hx => ?_, fun j op hx hp q hq => ?_⟩
  · by_contra h
    rw [Bool.not_eq_false] at h
    let k : EdLnk D.prog := ⟨(j, q), h⟩
    have hm : D.isMeasAt j = true := by
      obtain ⟨pre, rest, hs⟩ := List.append_of_mem hx
      rw [CSSTower.Circuit.isMeasAt_eq hs]
      rfl
    have hc := hMD ⟨(j, q), isLink_of_edAt h⟩ hm
    have he := h
    unfold edAt at he
    rw [k.nextUse_eq] at he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
    rw [isPrepAt_eq_lookup] at hc
    exact absurd hc (by rw [Bool.not_eq_true]; exact he.2)
  · have hl : D.prog.lookup j = some op := AGP.Compile.lookup_eq_of_mem D.nodup hx
    have hp' : D.isPrepAt j = false := by
      rw [isPrepAt_eq_lookup, hl]
      exact hp
    obtain ⟨k, hk1, hk2⟩ := CSSTower.Circuit.exists_link_cons hPI hx hp' hq
    have hed : edAt D.prog k.val = true := by
      unfold edAt
      rw [k.nextUse_eq, hk1]
      simp only [hl, Bool.and_eq_true, decide_eq_true_eq, Option.any_some, Bool.not_eq_true']
      exact ⟨k.property.1, hp⟩
    exact ⟨⟨k.val, hed⟩, hk1, hk2⟩

variable {Out : Type}

theorem xRun_ft (D : CSSTower.Circuit (Option Out)) (Φ : (ft D).L → Fault)
    (ω : (ft D).L → Bool) : (ft D).xRun Φ ω = ftRunP D.basis .X Φ ω D.prog.length := by
  unfold ftRunP
  rw [List.take_length]
  rfl

theorem zRun_ft (D : CSSTower.Circuit (Option Out)) (Φ : (ft D).L → Fault)
    (ω : (ft D).L → Bool) : (ft D).zRun Φ ω = ftRunP D.basis .Z Φ ω D.prog.length := by
  unfold ftRunP
  rw [List.take_length]
  rfl

/-- The record of `FT(C)` at the sites of the picture `p` is the record of the run of `p`. -/
theorem record_ft_eq (D : CSSTower.Circuit (Option Out)) (Φ : (ft D).L → Fault)
    (ω : (ft D).L → Bool) (p : AGP.Pic) (s : Site D.prog) (hs : ftB D.prog D.basis p s = false) :
    (ft D).record Φ ω s = (ftRunP D.basis p Φ ω D.prog.length).r s := by
  cases p with
  | X =>
    have hb : (ft D).basis s = false := hs
    simp only [CSSTower.Circuit.record, hb, Bool.false_eq_true, ↓reduceIte, xRun_ft]
  | Z =>
    have hb : (ft D).basis s = true := by
      change (!(siteOp D.prog D.basis s).basis) = false at hs
      change (siteOp D.prog D.basis s).basis = true
      simpa using hs
    simp only [CSSTower.Circuit.record, hb, ↓reduceIte, zRun_ft]

/-- **Acceptance by `FT(C)` is the predicted acceptance.** -/
theorem accepts_ft_iff (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) (Φ : (ft D).L → Fault) (ω : (ft D).L → Bool) :
    Accepts ((ft D).record Φ ω) ↔ AccF D.prog D.basis Φ := by
  have hH := simHyp_of D hPI hMD
  have hrec := record_ft_eq D Φ ω
  have hed : ∀ (p : AGP.Pic) (k : EdLnk D.prog),
      bits (edChkA p) (edRec ((ft D).record Φ ω) k) = chkEd D.basis p Φ k := by
    intro p k
    rw [← chkEd_all D.basis D.nodup hH p Φ ω _ (hrec p) k]
    refine bits_congr fun n hn => ?_
    unfold edRec
    split_ifs with h
    · exact hrec p _ (edChkA_basis p n hn h)
    · rfl
  have hX : ∀ k : EdLnk D.prog, par4 (edRec ((ft D).record Φ ω) k) 24 = chkEd D.basis .X Φ k :=
    fun k => by rw [par4_eq_bits, ← hed .X k]; rfl
  have hZ : ∀ k : EdLnk D.prog, par4 (edRec ((ft D).record Φ ω) k) 20 = chkEd D.basis .Z Φ k :=
    fun k => by rw [par4_eq_bits, ← hed .Z k]; rfl
  have hM : ∀ j : D.L, par4 (gadRec ((ft D).record Φ ω) j) 0 = chkMeas D.basis Φ j := by
    intro j
    rw [par4_eq_bits]
    by_cases hj : ∃ q, D.prog.lookup j = some (.meas q)
    · obtain ⟨q, hq⟩ := hj
      have hx := mem_of_lookup_eq_some hq
      rw [← chkMeas_all D.basis D.nodup hH (AGP.Compile.readPic (D.basis j)) Φ ω _
        (hrec (AGP.Compile.readPic (D.basis j))) hx (AGP.Compile.basis_readPic _)]
      refine bits_congr fun n _ => ?_
      unfold gadRec
      split_ifs with h
      · refine hrec _ _ ?_
        rw [ftB_gad_meas D.basis hq]
        exact AGP.Compile.basis_readPic _
      · rfl
    · simp only [not_exists] at hj
      have h0 : gadRec ((ft D).record Φ ω) j = fun _ => false := by
        funext n
        unfold gadRec
        split_ifs with h
        · change (if (ft D).basis _ then _ else _) = false
          split_ifs
          · rw [zRun_ft]
            exact ftRunP_r_gad_of_not_meas D.basis D.nodup .Z Φ ω hj ⟨n, h⟩
          · rw [xRun_ft]
            exact ftRunP_r_gad_of_not_meas D.basis D.nodup .X Φ ω hj ⟨n, h⟩
        · rfl
      have hc : chkMeas D.basis Φ j = false := by
        unfold chkMeas
        split
        · rename_i q hq
          exact absurd hq (hj q)
        · rfl
      rw [h0, hc]
      rfl
  simp only [Accepts, AccF, hX, hZ, hM]

/-- **The decoded record of `FT(C)` is the record of `C` with the faults `G Φ` and the tape
`π Φ ω`.** -/
theorem decode_ft_eq (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) (Φ : (ft D).L → Fault) (ω : (ft D).L → Bool) :
    decode D.prog D.basis ((ft D).record Φ ω) =
      D.record (simF D.basis Φ) (simW D.basis Φ ω) := by
  have hH := simHyp_of D hPI hMD
  have ht : ∀ p : AGP.Pic, ∀ l, (track D.prog p D.basis ((ft D).record Φ ω)).2 l =
      (dRunP D.basis p Φ ω D.prog.length).r l := by
    intro p l
    have h := (simInv_all D.basis D.nodup hH p Φ ω _ (record_ft_eq D Φ ω p) _ le_rfl).1 l
    unfold trkP at h
    rwa [List.take_length] at h
  funext l
  have e : decode D.prog D.basis ((ft D).record Φ ω) l =
      if D.basis l then (track D.prog .Z D.basis ((ft D).record Φ ω)).2 l
      else (track D.prog .X D.basis ((ft D).record Φ ω)).2 l := rfl
  rw [e, ht .X, ht .Z]
  unfold dRunP
  rw [List.take_length]
  rfl

/-- **The postselected simulation by the `[[4, 2, 2]]` code is exact on accepted runs**: for a
circuit `C` in which every qubit begins with a preparation and measurements are destructive, a run
of `FT(C)` with the faults `Φ` and the tape `ω` whose predicted checks all vanish gives the
outcome of `C` with the faults `G Φ` and the tape `π Φ ω`. -/
theorem outcome_ft_of_accF (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) (Φ : (ft D).L → Fault) (ω : (ft D).L → Bool)
    (hA : AccF D.prog D.basis Φ) :
    (ft D).outcome Φ ω = D.outcome (simF D.basis Φ) (simW D.basis Φ ω) := by
  have hA' := (accepts_ft_iff D hPI hMD Φ ω).mpr hA
  unfold CSSTower.Circuit.outcome
  rw [← decode_ft_eq D hPI hMD Φ ω]
  classical
  change ite _ _ _ = _
  simp only [hA', ↓reduceIte]

/-- **The postselected simulation rejects the other runs.** -/
theorem outcome_ft_of_not_accF (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) (Φ : (ft D).L → Fault) (ω : (ft D).L → Bool)
    (hA : ¬ AccF D.prog D.basis Φ) : (ft D).outcome Φ ω = none := by
  have hA' : ¬ Accepts ((ft D).record Φ ω) := fun h => hA ((accepts_ft_iff D hPI hMD Φ ω).mp h)
  unfold CSSTower.Circuit.outcome
  classical
  change ite _ _ _ = _
  simp only [hA', ↓reduceIte]

/-! ### The law of the outcome -/

/-- **The tape bit of a gadget that carries the simulated tape bit**: the first bit of
`prepTapeA b` in a preparation gadget, the first location of any other gadget. -/
def tapeIdx (b : Bool) : Option (CSSTower.Op Q) → ℕ
  | some (.prep _) => if b then 0 else 1
  | _ => 0

omit [DecidableEq Q] in
theorem tapeIdx_lt (b : Bool) {o : Option (CSSTower.Op Q)} (h : o ≠ none) :
    tapeIdx b o < gadLen o := by
  rcases o with _ | (_ | _ | _ | _)
  · exact absurd rfl h
  all_goals cases b <;> simp [tapeIdx, gadLen]

theorem gadS_eq_gadS_iff {j j' : L} (g : Fin (gadLen (P.lookup j)))
    (g' : Fin (gadLen (P.lookup j'))) : gadS P j g = gadS P j' g' ↔ j = j' ∧ (g : ℕ) = g' := by
  constructor
  · intro h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj (Sum.inr_injective h)
    exact ⟨rfl, congrArg Fin.val (eq_of_heq h3)⟩
  · rintro ⟨rfl, h⟩
    exact congrArg _ (Fin.ext h)

/-- Flipping one tape bit of the gadget of `j` flips one bit of its local tape. -/
theorem pullW_gadS_add_single (ω : Site P → Bool) {j : L} (i : Fin (gadLen (P.lookup j)))
    (j' : L) : pullW (gadS P j') (ω + Pi.single (gadS P j i) true) =
      pullW (gadS P j') ω + fun n : ℕ => decide (j' = j ∧ n = (i : ℕ)) := by
  funext n
  simp only [pullW, Pi.add_apply]
  split_ifs with hn
  · rw [Pi.single_apply]
    by_cases h : j' = j ∧ n = (i : ℕ)
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [decide_eq_false h]
      split_ifs with h'
      · exact absurd ((gadS_eq_gadS_iff ⟨n, hn⟩ i).mp h') h
      · rfl
  · have h : ¬ (j' = j ∧ n = (i : ℕ)) := by
      rintro ⟨rfl, rfl⟩
      exact hn i.isLt
    rw [decide_eq_false h]
    rfl

omit [DecidableEq Q] in
theorem tapeIdx_of_not_prep (b : Bool) {o : Option (CSSTower.Op Q)}
    (h : ∀ q, o ≠ some (.prep q)) : tapeIdx b o = 0 := by
  rcases o with _ | (q | _ | _ | _)
  · rfl
  · exact absurd rfl (h q)
  all_goals rfl

section SimW

variable (β : L → Bool) (Φ : Site P → Fault) (ω : Site P → Bool)

theorem simW_of_prep {j : L} {q : Q} (h : P.lookup j = some (.prep q)) :
    simW β Φ ω j = bits (prepTapeA (β j)) (gadW ω j) +
      gadLam (prepOps (β j)) 6 (AGP.Compile.randPic (β j)) 0 (gadF (AGP.Compile.randPic
        (β j)) Φ j) := by
  unfold simW
  split
  · rfl
  · rename_i hne
    exact absurd h (hne q)

theorem simW_of_not_prep {j : L} (h : ∀ q, P.lookup j ≠ some (.prep q)) :
    simW β Φ ω j = gadW ω j 0 := by
  unfold simW
  split
  · rename_i q hq
    exact absurd hq (h q)
  · rfl

/-- **Flipping the carrying tape bit of the gadget of `j` flips the simulated tape bit of `j` and
no other.** -/
theorem simW_add_single {j : L} (hj : P.lookup j ≠ none) :
    simW β Φ (ω + Pi.single (gadS P j ⟨tapeIdx (β j) (P.lookup j), tapeIdx_lt _ hj⟩) true) =
      simW β Φ ω + Pi.single j true := by
  funext j'
  rw [Pi.add_apply, Pi.single_apply, Bool.zero_eq_false]
  by_cases hp : ∃ q, P.lookup j' = some (.prep q)
  · obtain ⟨q, hq⟩ := hp
    rw [simW_of_prep β Φ _ hq, simW_of_prep β Φ _ hq]
    unfold gadW
    rw [pullW_gadS_add_single, bits_add]
    dsimp only [Fin.val_mk]
    by_cases hjj : j' = j
    · subst hjj
      have hb : bits (prepTapeA (β j'))
          (fun n : ℕ => decide (j' = j' ∧ n = tapeIdx (β j') (P.lookup j'))) = true := by
        rw [hq]
        cases β j' <;> simp [prepTapeA, tapeIdx, bits, Bool.zero_eq_false]
      rw [hb]
      simp only [↓reduceIte]
      ring
    · rw [bits_of_forall (qs := prepTapeA (β j'))
        (x := fun n : ℕ => decide (j' = j ∧ n = tapeIdx (β j) (P.lookup j))) fun n _ => by
          simp [hjj]]
      simp only [hjj, ↓reduceIte, Bool.add_false]
  · have hp' : ∀ q, P.lookup j' ≠ some (.prep q) := fun q h => hp ⟨q, h⟩
    rw [simW_of_not_prep β Φ _ hp', simW_of_not_prep β Φ _ hp']
    unfold gadW
    rw [pullW_gadS_add_single, Pi.add_apply]
    dsimp only [Fin.val_mk]
    by_cases hjj : j' = j
    · subst hjj
      simp [tapeIdx_of_not_prep _ hp']
    · simp [hjj]

end SimW

theorem lookup_ne_none_of_complete {Out : Type} (D : CSSTower.Circuit Out) (j : D.L) :
    D.prog.lookup j ≠ none := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete j)
  rw [AGP.Compile.lookup_eq_of_mem D.nodup hx]
  simp

/-- **The law of an accepted run of `FT(C)`** is the law of the outcome of `C` with the faults
`G Φ`: the simulated tape is uniform. -/
theorem lawOf_ft_of_accF [DecidableEq Out] (D : CSSTower.Circuit (Option Out))
    (hPI : D.IsPrepInit) (hMD : D.IsMeasDestructive) (Φ : (ft D).L → Fault)
    (hA : AccF D.prog D.basis Φ) :
    lawOf ((ft D).outcome Φ) = lawOf (D.outcome (simF D.basis Φ)) := by
  have e : (ft D).outcome Φ = fun ω => D.outcome (simF D.basis Φ) (simW D.basis Φ ω) :=
    funext fun ω => outcome_ft_of_accF D hPI hMD Φ ω hA
  rw [e]
  exact lawOf_comp_of_flip (simW D.basis Φ)
    (fun j => gadS D.prog j ⟨_, tapeIdx_lt _ (lookup_ne_none_of_complete D j)⟩)
    (fun ω j => simW_add_single D.basis Φ ω (lookup_ne_none_of_complete D j)) _

end PostSelC4.Compile
