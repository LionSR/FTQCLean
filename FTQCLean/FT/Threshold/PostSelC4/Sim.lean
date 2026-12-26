/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Segments
import FTQCLean.FT.Threshold.AGP.CSSLeadingEC

/-!
# The postselected `[[4, 2, 2]]` simulation of one location

This file defines, for faults `Φ` of `FT(C)` (`PostSelC4.Compile.ft`), the faults `G Φ` of `C`
that `FT(C)` simulates (`PostSelC4.Compile.simF`), the tape of `C` (`PostSelC4.Compile.simW`), and
the parity checks they predict (`PostSelC4.Compile.AccF`), and proves the step of the simulation:
the part of `FT(C)` replacing one location of `C` acts on the data blocks, read through their
logical bits, as that location of `C` with the faults `G Φ`, and its parity checks take the
predicted values (`PostSelC4.Compile.step_sim`).

The faults `G Φ` of a location are the effects of the faults of its gadget and of its trailing
error detections on the logical bits it outputs, computed in each picture by the identities of
`FTQCLean.FT.Threshold.PostSelC4.Local`. The data of one qubit of `C` after a location lies, in
`FT(C)`, in the block that the error detection of its link teleports it to, which is the input
block of the next location on the qubit; the decoder of `FT(C)` (`PostSelC4.Compile.track`) adds
the logical outcomes of the Bell measurements to its frame.

## Main definitions

* `PostSelC4.Compile.simF`, `PostSelC4.Compile.simW`: the faults and the tape of `C`.
* `PostSelC4.Compile.chkEd`, `PostSelC4.Compile.chkMeas`, `PostSelC4.Compile.AccF`: the predicted
  parity checks and the predicted acceptance.

## Main statements

* `PostSelC4.Compile.run_trailing`: the trailing error detections of a location.
* `PostSelC4.Compile.step_sim`: the step of the simulation.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§11.1, 12.1 and Fig. 14; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 10.6.
-/

open CSSTower

namespace PostSelC4.Compile

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-! ### Links -/

/-- **One link with an error detection enters a location on a qubit.** -/
theorem EdLnk.eq_of_cons_eq (hP : (P.map Prod.fst).Nodup) {k k' : EdLnk P}
    (hq : k.val.2 = k'.val.2) (hc : k.cons = k'.cons) : k = k' := by
  have h := BitTower.link_eq_of_cons_eq (P := skel P) (by rwa [map_fst_skel])
    (k := ⟨k.val, isLink_of_edAt k.property⟩) (k' := ⟨k'.val, isLink_of_edAt k'.property⟩) hq hc
  have h2 := congrArg Subtype.val h
  exact Subtype.ext h2

/-- The time step of the source of a link with an error detection comes before its consumer. -/
theorem EdLnk.lpos_lt (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) :
    BitTower.lpos P k.val.1 < BitTower.lpos P k.cons := by
  have h := BitTower.lpos_lt_of_nextUse (by rwa [map_fst_skel]) k.nextUse_eq
  rwa [AGP.Compile.lpos_skel, AGP.Compile.lpos_skel] at h

/-- The qubit of a link with an error detection is a qubit of its source. -/
theorem EdLnk.mem_supp (hP : (P.map Prod.fst).Nodup) (k : EdLnk P) {op : CSSTower.Op Q}
    (h : (k.val.1, op) ∈ P) : k.val.2 ∈ op.supp := by
  have hk := (isLink_of_edAt k.property).1
  have hs : (k.val.1, op.toBit) ∈ skel P := List.mem_map.mpr ⟨_, h, rfl⟩
  rwa [BitTower.outs_eq_of_mem (by rwa [map_fst_skel]) hs, Op.supp_toBit] at hk

/-- The source of a link with an error detection is a location of the program. -/
theorem EdLnk.exists_mem (k : EdLnk P) : ∃ op, (k.val.1, op) ∈ P := by
  obtain ⟨x, hx, h1, -⟩ := CSSTower.exists_mem_of_isLink (isLink_of_edAt k.property)
  exact ⟨x.2, h1 ▸ hx⟩

/-! ### The faults and the tape of `C` -/

/-- The faults of `FT(C)` in the picture `p`. -/
abbrev picFs (p : AGP.Pic) (Φ : Site P → Fault) : Site P → PF :=
  fun s => picF p (Φ s)

/-- The faults of the error detection of `k` in the picture `p`, by local location. -/
abbrev edF (p : AGP.Pic) (Φ : Site P → Fault) (k : EdLnk P) : ℕ → PF :=
  pullF (DagExRec.Site.ec k : Fin 28 → Site P) (picFs p Φ)

/-- The faults of the gadget of `j` in the picture `p`, by local location. -/
abbrev gadF (p : AGP.Pic) (Φ : Site P → Fault) (j : L) : ℕ → PF :=
  pullF (gadS P j) (picFs p Φ)

/-- The tape of the gadget of `j`, by local location. -/
abbrev gadW (ω : Site P → Bool) (j : L) : ℕ → Bool :=
  pullW (gadS P j) ω

/-- The picture in which a preparation of the basis `b` is random. -/
def rndPic (b : Bool) : AGP.Pic :=
  if b then .X else .Z

/-- The picture in which a measurement of the basis `b` is read. -/
def mPic (b : Bool) : AGP.Pic :=
  if b then .Z else .X

theorem basis_rndPic (b : Bool) : (rndPic b).basis b = true := by
  cases b <;> rfl

theorem basis_mPic (b : Bool) : (mPic b).basis b = false := by
  cases b <;> rfl

theorem eq_rndPic {p : AGP.Pic} {b : Bool} (h : p.basis b = true) : p = rndPic b := by
  cases p <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem eq_mPic {p : AGP.Pic} {b : Bool} (h : p.basis b = false) : p = mPic b := by
  cases p <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The effect of the faults on the logical bit of `q` leaving `j`**: the effect `lam` of the
faults of the gadget plus the effect of the faults of the trailing error detection, when there is
one; nothing otherwise, the qubit being then not used again or prepared afresh. -/
def outF (p : AGP.Pic) (Φ : Site P → Fault) (j : L) (q : Q) (lam : Bool) : Bool :=
  if h : edAt P (j, q) = true then lam + edTau p (edF p Φ ⟨(j, q), h⟩) else false

/-- The qubit of the block `i` of a `CNOT` gadget of basis `b`. -/
def cq (b : Bool) (a c : Q) (i : ℕ) : Q :=
  if i = 0 then (if b then c else a) else (if b then a else c)

variable (β : L → Bool)

/-- **The fault of the location `j` of `C` in the picture `p`** simulated by the faults `Φ` of
`FT(C)`. -/
def simFP (p : AGP.Pic) (Φ : Site P → Fault) (j : L) : PF :=
  match P.lookup j with
  | some (.prep q) =>
    ((outF p Φ j q (if p.basis (β j) then false else gadLam (prepOps (β j)) 6 p 0 (gadF p Φ j)),
      false), false)
  | some (.cnot a c _) =>
    ((outF p Φ j a (gadLam cnotOps 4 p (if β j then 1 else 0) (gadF p Φ j)),
      outF p Φ j c (gadLam cnotOps 4 p (if β j then 0 else 1) (gadF p Φ j))), false)
  | some (.meas _) =>
    ((false, false), if p.basis (β j) then false else measLam (β j) p (gadF p Φ j))
  | some (.wait q) => ((outF p Φ j q (gadLam waitOps 4 p 0 (gadF p Φ j)), false), false)
  | none => 0

/-- **The faults of `C` simulated by the faults `Φ` of `FT(C)`.** -/
def simF (Φ : Site P → Fault) (j : L) : Fault :=
  (simFP β .X Φ j, simFP β .Z Φ j)

/-- **The tape of `C` simulated by the tape `ω` of `FT(C)`**: at a preparation, the logical bit
of the tape of its gadget in the picture in which it is random, plus the effect of the faults of
the gadget; elsewhere a bit of the tape of the gadget. -/
def simW (Φ : Site P → Fault) (ω : Site P → Bool) (j : L) : Bool :=
  match P.lookup j with
  | some (.prep _) => bits (prepTapeA (β j)) (gadW ω j) +
      gadLam (prepOps (β j)) 6 (rndPic (β j)) 0 (gadF (rndPic (β j)) Φ j)
  | _ => gadW ω j 0

/-! ### The predicted checks -/

open Classical in
/-- **The parity of the block entering `j` on `q`**: the parity left by the error detection of the
link entering `j` on `q`. -/
noncomputable def pIn (p : AGP.Pic) (Φ : Site P → Fault) (j : L) (q : Q) : Bool :=
  if h : ∃ k : EdLnk P, k.cons = j ∧ k.val.2 = q then edPar p (edF p Φ h.choose) else false

theorem pIn_eq (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault) (k : EdLnk P) :
    pIn p Φ k.cons k.val.2 = edPar p (edF p Φ k) := by
  have h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = k.val.2 := ⟨k, rfl, rfl⟩
  rw [pIn, dite_eq_left h]
  rw [EdLnk.eq_of_cons_eq hP h.choose_spec.2 h.choose_spec.1]

/-- **The parity of the block leaving `j` on `q`**, after the gadget of `j`. -/
noncomputable def pOut (p : AGP.Pic) (Φ : Site P → Fault) (j : L) (q : Q) : Bool :=
  match P.lookup j with
  | some (.prep _) => gadMu (prepOps (β j)) 6 p 0 (gadF p Φ j)
  | some (.cnot a c _) =>
    let i := if q = cq (β j) a c 0 then 0 else 1
    pIn p Φ j (cq (β j) a c i) +
      (if p.basis false = decide (i = 0) then pIn p Φ j (cq (β j) a c (1 - i)) else false) +
      gadMu cnotOps 4 p i (gadF p Φ j)
  | some (.wait _) => pIn p Φ j q + gadMu waitOps 4 p 0 (gadF p Φ j)
  | _ => false

/-- **The predicted check of the error detection of `k`** in the picture `p`. -/
noncomputable def chkEd (p : AGP.Pic) (Φ : Site P → Fault) (k : EdLnk P) : Bool :=
  pOut β p Φ k.val.1 k.val.2 + edSig p (edF p Φ k)

/-- **The predicted check of the measurement gadget of `j`**, in the picture in which it is
read. -/
noncomputable def chkMeas (Φ : Site P → Fault) (j : L) : Bool :=
  match P.lookup j with
  | some (.meas q) => pIn (mPic (β j)) Φ j q + measMu (β j) (mPic (β j)) (gadF (mPic (β j)) Φ j)
  | _ => false

variable (P) in
/-- **The predicted acceptance**: every predicted check vanishes. -/
def AccF (Φ : Site P → Fault) : Prop :=
  (∀ k : EdLnk P, chkEd β .X Φ k = false ∧ chkEd β .Z Φ k = false) ∧
    ∀ j : L, chkMeas β Φ j = false

/-! ### The trailing error detections of a location -/

theorem trailingECs_cons (j : L) (q : Q) (qs : List Q) :
    DagExRec.trailingECs (edProg P β) j (q :: qs) =
      (if h : edAt P (j, q) = true then edProg P β ⟨(j, q), h⟩ else []) ++
        DagExRec.trailingECs (edProg P β) j qs :=
  List.flatMap_cons ..

theorem trEds_cons (p : AGP.Pic) (j : L) (r : Site P → Bool) (st : TrSt Q L) (q : Q)
    (qs : List Q) :
    trEds p j r st (q :: qs) =
      trEds p j r (if h : edAt P (j, q) = true then trEd p ⟨(j, q), h⟩ r st else st) qs :=
  rfl

theorem trEds_snd (p : AGP.Pic) (j : L) (r : Site P → Bool) (qs : List Q) (st : TrSt Q L) :
    (trEds p j r st qs).2 = st.2 := by
  induction qs generalizing st with
  | nil => rfl
  | cons q qs ih =>
    rw [trEds_cons, ih]
    split_ifs <;> rfl

theorem trEds_fst_of_notMem (p : AGP.Pic) (j : L) (r : Site P → Bool) {qs : List Q} {u : Q}
    (hu : u ∉ qs) (st : TrSt Q L) : (trEds p j r st qs).1 u = st.1 u := by
  induction qs generalizing st with
  | nil => rfl
  | cons q qs ih =>
    rw [List.mem_cons, not_or] at hu
    rw [trEds_cons, ih hu.2]
    split_ifs
    · exact Function.update_of_ne hu.1 _ _
    · rfl

/-- The trailing error detections of `j` change no qubit outside their blocks. -/
theorem run_trailing_v (p : AGP.Pic) (j : L) (F : Site P → PF) (ω : Site P → Bool)
    {qs : List Q} {B : Blk P}
    (hB : ∀ k : EdLnk P, k.val.1 = j → k.val.2 ∈ qs →
      B ≠ Sum.inl k.val ∧ B ≠ Sum.inr k ∧ B ≠ Sum.inl (k.cons, k.val.2))
    (S : PSt (FQ P) (Site P)) (i : Fin 4) :
    (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S).v (B, i) = S.v (B, i) := by
  induction qs generalizing S with
  | nil => rfl
  | cons q qs ih =>
    rw [trailingECs_cons, run_append,
      ih (fun k h1 h2 => hB k h1 (List.mem_cons_of_mem _ h2))]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := hB ⟨(j, q), h⟩ rfl List.mem_cons_self
      exact run_edProg_v β p _ F ω S h1 h2 h3 i
    · rfl

/-- The trailing error detections of `j` change no record but at their sites. -/
theorem run_trailing_r (p : AGP.Pic) (j : L) (F : Site P → PF) (ω : Site P → Bool)
    {qs : List Q} {s : Site P}
    (hs : ∀ k : EdLnk P, k.val.1 = j → k.val.2 ∈ qs → ∀ e, DagExRec.Site.ec k e ≠ s)
    (S : PSt (FQ P) (Site P)) :
    (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S).r s = S.r s := by
  induction qs generalizing S with
  | nil => rfl
  | cons q qs ih =>
    rw [trailingECs_cons, run_append,
      ih (fun k h1 h2 => hs k h1 (List.mem_cons_of_mem _ h2))]
    split_ifs with h
    · exact run_edProg_r β p _ F ω S (hs ⟨(j, q), h⟩ rfl List.mem_cons_self)
    · rfl

theorem ec_ne_ec {k k' : EdLnk P} (h : k ≠ k') (e e' : Fin 28) :
    (DagExRec.Site.ec k e : Site P) ≠ DagExRec.Site.ec k' e' :=
  fun he => h (DagExRec.Site.ec_injective2 he).1

/-- **The trailing error detections of a location**: each teleports the logical bit of its data
block, with the frame of the decoder, to the block of the consumer of its link, up to the effect of
its faults; leaves there a parity given by its faults; and checks the parity of its data block, up
to the effect of its faults. -/
theorem run_trailing (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (j : L) (F : Site P → PF)
    (ω : Site P → Bool) (r : Site P → Bool) {qs : List Q} (hqs : qs.Nodup)
    (S : PSt (FQ P) (Site P)) (T : TrSt Q L)
    (hr : ∀ k : EdLnk P, k.val.1 = j → k.val.2 ∈ qs → ∀ e, S.r (DagExRec.Site.ec k e) = false)
    (hR : ∀ k : EdLnk P, k.val.1 = j → k.val.2 ∈ qs →
      edLogical p r k = bits (edLogA p)
        (edRec (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S).r k))
    (k : EdLnk P) (hk1 : k.val.1 = j) (hk2 : k.val.2 ∈ qs) :
    blkL p (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S)
          (Sum.inl (k.cons, k.val.2)) + (trEds p j r T qs).1 k.val.2 =
        blkL p S (Sum.inl k.val) + T.1 k.val.2 + edTau p (pullF (DagExRec.Site.ec k) F) ∧
      blkP (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S)
          (Sum.inl (k.cons, k.val.2)) = edPar p (pullF (DagExRec.Site.ec k) F) ∧
      bits (edChkA p)
          (edRec (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S).r k) =
        blkP S (Sum.inl k.val) + edSig p (pullF (DagExRec.Site.ec k) F) := by
  induction qs generalizing S T with
  | nil => exact absurd hk2 List.not_mem_nil
  | cons q qs ih =>
    rw [List.nodup_cons] at hqs
    simp only [trailingECs_cons, run_append, trEds_cons] at hR ⊢
    by_cases hkq : k.val.2 = q
    · obtain ⟨⟨j', q'⟩, hk⟩ := k
      simp only at hk1 hkq
      subst hk1 hkq
      simp only [hk, ↓reduceDIte] at hR ⊢
      set k : EdLnk P := ⟨(j', q'), hk⟩
      set S₁ := run (ftB P β p) (edProg P β k) F ω S
      have hE := run_edProg β hP p k F ω S (hr k rfl List.mem_cons_self)
      have hv : ∀ i, (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j' qs) F ω S₁).v
          (Sum.inl (k.cons, q'), i) = S₁.v (Sum.inl (k.cons, q'), i) :=
        run_trailing_v β p j' F ω (fun k' h1 h2 => by
          have hne : k'.val.2 ≠ q' := fun h => hqs.1 (h ▸ h2)
          refine ⟨fun he => hne ?_, Sum.inl_ne_inr, fun he => hne ?_⟩
          · exact (congrArg Prod.snd (Sum.inl_injective he)).symm
          · exact (congrArg Prod.snd (Sum.inl_injective he)).symm) S₁
      have hrec : edRec (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j' qs) F ω S₁).r k =
          edRec S₁.r k := by
        funext n
        unfold edRec
        split_ifs
        · refine run_trailing_r β p j' F ω (fun k' h1 h2 e => ec_ne_ec (fun he => ?_) e _) S₁
          rw [he] at h2
          exact hqs.1 h2
        · rfl
      have hfr : (trEds p j' r (trEd p k r T) qs).1 q' = T.1 q' + edLogical p r k := by
        rw [trEds_fst_of_notMem p j' r hqs.1]
        exact Function.update_self ..
      refine ⟨?_, ?_, ?_⟩
      · rw [blkL_congr p hv, hfr, hR k rfl List.mem_cons_self, hrec]
        have h1 := hE.1
        calc blkL p S₁ (Sum.inl (k.cons, k.val.2)) + (T.1 q' + bits (edLogA p) (edRec S₁.r k))
            = (blkL p S₁ (Sum.inl (k.cons, k.val.2)) + bits (edLogA p) (edRec S₁.r k)) +
                T.1 q' := by ring
          _ = _ := by rw [h1]; ring
      · rw [blkP_congr hv]
        exact hE.2.1
      · rw [hrec]
        exact hE.2.2
    · have hk2' : k.val.2 ∈ qs := (List.mem_cons.mp hk2).resolve_left hkq
      set S₁ := run (ftB P β p) (if h : edAt P (j, q) = true then edProg P β ⟨(j, q), h⟩ else [])
        F ω S
      set T₁ := if h : edAt P (j, q) = true then trEd p ⟨(j, q), h⟩ r T else T
      have hr₁ : ∀ k' : EdLnk P, k'.val.1 = j → k'.val.2 ∈ qs → ∀ e,
          S₁.r (DagExRec.Site.ec k' e) = false := by
        intro k' h1 h2 e
        have hS : S₁.r (DagExRec.Site.ec k' e) = S.r (DagExRec.Site.ec k' e) := by
          simp only [S₁]
          split_ifs with h
          · refine run_edProg_r β p _ F ω S fun e' => ec_ne_ec (fun he => ?_) e' e
            have := congrArg (fun k : EdLnk P => k.val.2) he
            simp only at this
            exact hqs.1 (this ▸ h2)
          · rfl
        rw [hS]
        exact hr k' h1 (List.mem_cons_of_mem _ h2) e
      have hIH := ih hqs.2 S₁ T₁ hr₁ (fun k' h1 h2 => hR k' h1 (List.mem_cons_of_mem _ h2)) hk2'
      have hv : ∀ i, S₁.v (Sum.inl k.val, i) = S.v (Sum.inl k.val, i) := by
        intro i
        simp only [S₁]
        split_ifs with h
        · refine run_edProg_v β p _ F ω S (fun he => hkq ?_) Sum.inl_ne_inr
            (fun he => hkq ?_) i
          · exact congrArg Prod.snd (Sum.inl_injective he)
          · exact congrArg Prod.snd (Sum.inl_injective he)
        · rfl
      have hT : T₁.1 k.val.2 = T.1 k.val.2 := by
        simp only [T₁]
        split_ifs
        · exact Function.update_of_ne hkq _ _
        · rfl
      refine ⟨?_, hIH.2.1, ?_⟩
      · rw [hIH.1, hT, blkL_congr p hv]
      · rw [hIH.2.2, blkP_congr hv]

end PostSelC4.Compile
