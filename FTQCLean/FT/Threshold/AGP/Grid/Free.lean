/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Recast

/-!
# Lemma 14.5 for the placed simulation with arriving states and free bases

The sites at which raw states arrive in the simulation `FT(C)` carry the bits of the states: a bit
at the arrival of a raw state in a gadget is the same bit at the arrival of the encoded state, and
nothing else changes (`AGP.Grid.defectAt_add_upB`). So for the faults `F` of `FT(C)` there are
faults `G` of `C` at the bad locations such that, for all bits of the arriving states and every
tape, the decoded record is the record of `C` with the faults `G`; and this in both pictures at
once, the free locations being read in the basis of each picture (`AGP.Grid.exists_simF`). The
faults `G` depend neither on the state nor on the choice of the bases.

## Main definitions

* `AGP.Grid.bitF`, `AGP.Grid.upB`: the bits of the arriving states as flips; those of the raw
  states.
* `AGP.Grid.bpc`: the bases read in a picture.
* `AGP.Grid.badF`: the bad locations.
* `AGP.Grid.tapeF`: the random bits of the locations of `C`.

## Main statements

* `AGP.Grid.exists_simF`: **Lemma 14.5**, for both pictures.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, Lemma 14.5, Procedure 14.1, Sections 13.2 and 13.4; K. M. Svore,
D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 3.
-/

open Finset
open CSSTower (wir)

namespace AGP

namespace Grid

variable {Q L : Type}

/-! ### The bits of the arriving states -/

/-- **The bits `b` as flips** of the bit of a picture. -/
def bitF {X : Type} (b : X → Bool) : X → CSSTower.PF := fun x => ((b x, false), false)

theorem nev_add_bit (t : Row) (f : CSSTower.PF) (x w : Bool) :
    nev t (f + ((x, false), false)) w = nev t f w ^^^ if x then t.1 else 0 := by
  obtain ⟨⟨f1, f2⟩, f3⟩ := f
  have h : (((f1, f2), f3) + ((x, false), false) : CSSTower.PF) = ((f1 ^^ x, f2), f3) := by
    simp [Prod.mk_add_mk, Bool.add_eq_xor]
  rw [h]
  cases f1 <;> cases x <;> simp [nev, Nat.xor_comm, Nat.xor_left_comm]

/-- The value of flips at the arrivals of raw states in a list of locations. -/
def rawVal (p : Pic) (E : List ℕ) (l : List Ent) : ℕ :=
  xsum ((List.finRange l.length).map fun i =>
    if arrE (l.get i) then ((gadRows p E l).getD i.val (0, 0, 0, 0)).1 else 0)

/-- **A flip at the arrival of the raw state is the logical flip.** -/
theorem rawVal_check : ∀ tw b : Bool, ∀ d : Option (Fin 4), d ≠ none → ∀ p ∈ [Pic.X, Pic.Z],
    rawVal p labs (prepG tw b d) = 8 := by
  decide +kernel

section Prog

variable [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {β : L → Bool}
  {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-- **The bits of the raw states** for the bits `b` of the arriving states of `C`. -/
def upB (b : L → Bool) (s : Site P β g tw) : Bool := arrE (siteEnt P β g tw s) && b (ownS s)

/-- The bits `b` are bits of arriving states. -/
def OnArr (P : List (L × CSSTower.Op Q)) (g : L → Option (Fin 4) × Bool) (b : L → Bool) : Prop :=
  ∀ l op, (l, op) ∈ P → b l = true → arrives (g l).1 op = true

theorem ecVal_add_upB (p : Pic) (φ : Site P β g tw → CSSTower.PF) (b : L → Bool)
    (k : CSSTower.Lnk P) : ecVal p (φ + bitF (upB b)) k = ecVal p φ k := by
  refine ecVal_congr fun e => ?_
  have h : arrE (siteEnt P β g tw (DagExRec.Site.ec k e)) = false := by
    rw [arrE_eq, show inPlace (siteEnt P β g tw (DagExRec.Site.ec k e)) = true from
      List.all_eq_true.mp (inPlace_check.1 tw) _ (List.get_mem (ecL tw) e)]
    rfl
  have h' : bitF (upB b) (DagExRec.Site.ec k e : Site P β g tw) = 0 := by
    rw [bitF, upB, h]; rfl
  rw [Pi.add_apply, h', add_zero]

theorem lead_add_upB (p : Pic) (φ : Site P β g tw → CSSTower.PF) (b : L → Bool) :
    lead p (φ + bitF (upB b)) = lead p φ := by
  funext l q
  unfold lead
  split_ifs
  · exact ecVal_add_upB p φ b _
  · rfl

theorem trail_add_upB (p : Pic) (φ : Site P β g tw → CSSTower.PF) (b : L → Bool) :
    trail p (φ + bitF (upB b)) = trail p φ := by
  funext l q
  unfold trail
  split_ifs
  · exact ecVal_add_upB p φ b _
  · rfl

/-- The bits of the raw states change the value of the gadget of an arriving state by the logical
operator, and no other value. -/
theorem gadVal_add_upB (hP : (P.map Prod.fst).Nodup) (p : Pic) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) {b : L → Bool} (hb : OnArr P g b) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) :
    gadVal p (φ + bitF (upB b)) ω l = gadVal p φ ω l ^^^ if b l then 8 else 0 := by
  have h1 : gadVal p (φ + bitF (upB b)) ω l = gadVal p φ ω l ^^^
      xsum ((List.finRange (gadAt P β g tw l).length).map fun i =>
        if arrE ((gadAt P β g tw l).get i) && b l then
          ((gadRows p (gadOutAt (P := P) l) (gadAt P β g tw l)).getD i.val (0, 0, 0, 0)).1
        else 0) := by
    rw [gadVal, gadVal, ← xsum_map_xor]
    refine congrArg xsum (List.map_congr_left fun i _ => ?_)
    exact nev_add_bit _ _ _ _
  rw [h1]
  congr 1
  cases hbl : b l with
  | false =>
    refine xsum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp
  | true =>
    have ha := hb l op hx hbl
    cases op with
    | prep q =>
      have hd : (g l).1 ≠ none := by simpa [arrives, Option.isSome_iff_ne_none] using ha
      simp only [Bool.and_true]
      change rawVal p (gadOutAt (P := P) l) (gadAt P β g tw l) = 8
      rw [gadOutAt_eq hP hx, gadAt_eq hP hx]
      exact rawVal_check tw (β l) _ hd p (by cases p <;> simp)
    | _ => simp [arrives] at ha

/-- **The defects with the bits of the raw states** are the defects with the bits of the encoded
states. -/
theorem defectAt_add_upB (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst) (p : Pic)
    (φ : Site P β g tw → CSSTower.PF) {b : L → Bool} (hb : OnArr P g b)
    (hβ : ∀ l, b l = true → p.basis (β l) = false) :
    defectAt p (φ + bitF (upB b)) = defectAt p φ + bitF b := by
  funext l
  obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (hc l)
  rw [Pi.add_apply]
  simp only [defectAt, Compile.lookup_eq_of_mem hP hx]
  have hG := gadVal_add_upB hP p φ 0 hb hx
  cases hbl : b l with
  | false =>
    have h0 : bitF b l = 0 := by rw [bitF, hbl]; rfl
    rw [hbl] at hG
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero] at hG
    rw [h0, add_zero]
    cases op <;> cases p <;> simp only [defect, lead_add_upB, trail_add_upB, hG]
  | true =>
    have ha := hb l op hx hbl
    cases op with
    | prep q =>
      rw [hbl] at hG
      simp only [↓reduceIte] at hG
      simp only [defect, hβ l hbl, Bool.false_eq_true, ↓reduceIte, trail_add_upB, hG,
        dfO_xor_eight, bitF, hbl]
      cases dfO p 0 (gadVal p φ 0 l) (trail p φ l q) <;> rfl
    | _ => simp [arrives] at ha

/-- The random bits that a picture uses do not depend on the bits of the raw states. -/
theorem tapeAt_add_upB (hP : (P.map Prod.fst).Nodup) (p : Pic) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) {b : L → Bool} (hb : OnArr P g b)
    (hβ : ∀ l, b l = true → p.basis (β l) = false) {l : L} {op : CSSTower.Op Q}
    (hx : (l, op) ∈ P) (hl : p.basis (β l) = true) :
    tapeAt p (φ + bitF (upB b)) ω l = tapeAt p φ ω l := by
  have hbl : b l = false := by
    by_contra h
    exact absurd (hβ l (by simpa using h)) (by simp [hl])
  have hG := gadVal_add_upB hP p φ ω hb hx
  rw [hbl] at hG
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero] at hG
  simp only [tapeAt, Compile.lookup_eq_of_mem hP hx]
  cases op with
  | prep q => simp only [tapeOf, trail_add_upB, hG]
  | _ => rfl

/-- **Lemma 14.5 in one picture, for all bits of the arriving states**: if no location outside of
`B` has a defect on a qubit that does not enter a location of `B`, there are faults of `C` at the
locations of `B` with which the record of `C` is the decoded record, for all bits of the arriving
states and every tape. -/
theorem sim_pic_arr (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst)
    (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ P → β l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ P → ¬ BitTower.IsLink (CSSTower.skel P) (l, q))
    (p : Pic) (φ : Site P β g tw → CSSTower.PF) (B : Finset L)
    (hB : ∀ l op q, (l, op) ∈ P → l ∉ B → q ∈ op.supp →
      (∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q),
        BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (CSSTower.skel P)) ∉ B) →
      dfAt p φ l op q = false) :
    ∃ G : L → CSSTower.PF, (∀ l, l ∉ B → G l = 0) ∧
      ∀ b : L → Bool, OnArr P g b → (∀ l, b l = true → p.basis (β l) = false) →
        ∀ (ω : Site P β g tw → Bool) (l : L), p.basis (β l) = false →
          track P p (CSSTower.run (bas P β g tw p) (ftProg P β g tw) (φ + bitF (upB b)) ω 0).r l =
          (CSSTower.run (fun l => p.basis (β l)) P (G + bitF b) (tapeAt p φ ω) 0).r l := by
  have hdf : ∀ x ∈ P, defectAt p φ x.1 = defect p φ x.1 x.2 := fun x hx => by
    rw [defectAt, Compile.lookup_eq_of_mem hP hx]
  obtain ⟨G, hG, h⟩ := CSSTower.exists_run_push hP (fun l => p.basis (β l)) B
    (δ := defectAt p φ)
    (fun x hx hl q hq hk hc => by
      rw [hdf x hx, step_defect_v p _ _ _ (fun q' hq' => ?_) hq]
      · exact hB x.1 x.2 q hx hl hq fun _ => hc
      · rw [hq'] at hq
        obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
        exact hms x.1 q (hq' ▸ hx) hk)
    (fun x hx hl q hq hb => by
      obtain ⟨l, op⟩ := x
      simp only at hq hb hl ⊢
      subst hq
      rw [hdf _ hx, hb, step_defect_r]
      exact hB l _ q hx hl (by simp [CSSTower.Op.supp]) fun hk => absurd hk (hms l q hx))
  refine ⟨G, hG, fun b hb hβ ω l hl => ?_⟩
  rw [run_exact hP hcn hms p _ ω hl, defectAt_add_upB hP hc p φ hb hβ,
    CSSTower.run_congr_w (τ' := tapeAt p φ ω) fun x hx hl => tapeAt_add_upB hP p φ ω hb hβ hx hl]
  have hsplit : ∀ G : L → CSSTower.PF,
      CSSTower.run (fun l => p.basis (β l)) P (G + bitF b) (tapeAt p φ ω) 0 =
        CSSTower.run (fun l => p.basis (β l)) P G (tapeAt p φ ω) 0 +
          CSSTower.run (fun l => p.basis (β l)) P (bitF b) 0 0 := fun G => by
    rw [← CSSTower.run_add, add_zero]
    congr 1
  rw [hsplit, hsplit, CSSTower.PSt.add_r, CSSTower.PSt.add_r, Pi.add_apply, Pi.add_apply,
    h _ l hl]

end Prog

/-! ### Both pictures -/

/-- **The bases read in a picture**: the free locations are read in the basis `Z` in the picture
`X` and in the basis `X` in the picture `Z`. -/
def bpc (β fr : L → Bool) : Pic → L → Bool
  | .X => β
  | .Z => freeB β fr

section Both

variable [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {β : L → Bool}
  {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-- The faults of the simulation in a picture, on the locations for the bases of the picture. -/
def picF (fr : L → Bool) (F : Site P β g tw → CSSTower.Fault) (p : Pic) :
    Site P (bpc β fr p) g tw → CSSTower.PF :=
  fun s => p.part (F ((recast β (bpc β fr p)).symm s))

/-- **The malignant sets** in one of the two pictures. -/
def MalF (fr : L → Bool) (l : L) (cut : CSSTower.Lnk P → Bool) (S : Finset (Site P β g tw)) :
    Prop :=
  ∃ p : Pic, Mal l cut (S.map (recast β (bpc β fr p)).toEmbedding)

theorem MalF.mono {fr : L → Bool} {l : L} {cut cut' : CSSTower.Lnk P → Bool}
    (hc : ∀ k, cut' k = true → cut k = true) {S : Finset (Site P β g tw)} (h : MalF fr l cut S) :
    MalF fr l cut' S :=
  h.imp fun _ h => h.mono hc

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup) (fr : L → Bool)

/-- The criterion of Procedure 14.1: a malignant set of locations of the exRec. -/
def BadF (l : L) (cut : CSSTower.Lnk P → Bool) (S : Finset (Site P β g tw)) : Prop :=
  S ⊆ (wir hP).exRec l (fun _ => false) ∧ MalF fr l cut S

open Classical in
/-- **The bad locations** of a fault path (Gottesman, Procedure 14.1): those whose exRec contains a
malignant set of faults, the exRecs being truncated from the end of the circuit. -/
noncomputable def badF (Φ : Finset (Site P β g tw)) : Finset L :=
  (wir hP).badBy (BadF hP fr) Φ

/-- A location that is not bad has no defect on a qubit that does not enter a bad location. -/
theorem dfAt_picF_eq_false {Φ : Finset (Site P β g tw)} {F : Site P β g tw → CSSTower.Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (p : Pic) {l : L} {op : CSSTower.Op Q} {q : Q}
    (hx : (l, op) ∈ P) (hl : l ∉ badF hP fr Φ) (hq : q ∈ op.supp)
    (hk : ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q),
      BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (CSSTower.skel P)) ∉ badF hP fr Φ) :
    dfAt p (picF fr F p) l op q = false := by
  classical
  have hcut : ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q),
      (wir hP).cutBy (BadF hP fr) Φ l ⟨(l, q), hk⟩ = false := fun hk' => by
    rw [Bool.eq_false_iff]
    intro h
    exact hk hk' ((wir hP).cutBy_eq_true_iff.mp h).2
  rw [badF, (wir hP).mem_badBy_iff] at hl
  by_contra hd
  rw [Bool.not_eq_false] at hd
  set cut := (wir hP).cutBy (BadF hP fr) Φ l with hcdef
  set e := recast (P := P) (g := g) (tw := tw) β (bpc β fr p) with he
  refine hl ⟨fun s hs => (wir hP).mem_exRec.mpr ((wir hP).inExRec_mono (mem_filter.mp hs).2),
    p, fun s => if e.symm s ∈ (wir hP).faultsIn Φ l cut then F (e.symm s) else 0, fun s hs => ?_,
    p, op, q, hx, hq, ?_, hcut⟩
  · refine ite_eq_right fun h => hs ?_
    exact mem_map.mpr ⟨e.symm s, h, e.apply_symm_apply s⟩
  · rw [← hd]
    refine dfAt_congr hP hq cut hcut fun s hs => ?_
    have hin : (wir hP).inExRec l cut (e.symm s) = true := by
      rw [← inExRec_recast β (bpc β fr p), ← he, e.apply_symm_apply]
      exact hs
    have hiff : e.symm s ∈ (wir hP).faultsIn Φ l cut ↔ e.symm s ∈ Φ := by
      rw [DagExRec.Wiring.faultsIn, mem_filter]
      exact and_iff_left hin
    refine congrArg p.part ?_
    simp only [hiff]
    split_ifs with hsΦ
    · rfl
    · exact (hF _ hsΦ).symm

omit [Fintype Q] [Fintype L] in
/-- **The random bits of the locations of `C`**: those of the picture that uses them; the random
bit of a free location is not used, and it is that of the first location of its gadget. -/
noncomputable def tapeF (F : Site P β g tw → CSSTower.Fault) (ω : Site P β g tw → Bool)
    (l : L) : Bool :=
  if fr l then
    if h : 0 < (gadAt P β g tw l).length then ω (DagExRec.Site.gad l ⟨0, h⟩) else false
  else if β l then tapeAt .X (picF fr F .X) (ω ∘ (recast β (bpc β fr .X)).symm) l
  else tapeAt .Z (picF fr F .Z) (ω ∘ (recast β (bpc β fr .Z)).symm) l

omit [Fintype Q] [Fintype L] in
theorem flipGad_comp (β' : L → Bool) (l : L) :
    (flipGad l : Site P β g tw → Bool) ∘ (recast β β').symm = flipGad l := by
  funext s
  rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl

theorem length_prepG_pos : ∀ tw u : Bool, ∀ d, 0 < (prepG tw u d).length := by
  decide +kernel

omit [Fintype Q] [Fintype L] in
include hP in
theorem tapeF_flip (hc : ∀ l : L, l ∈ P.map Prod.fst) (F : Site P β g tw → CSSTower.Fault)
    (ω : Site P β g tw → Bool) (l : L) :
    tapeF fr F (ω + flipGad l) = tapeF fr F ω + Pi.single l true := by
  funext l'
  rw [Pi.add_apply, tapeF, tapeF]
  have h : ∀ β' : L → Bool, (ω + flipGad l) ∘ (recast β β').symm =
      ω ∘ (recast (P := P) (g := g) (tw := tw) β β').symm + flipGad l := fun β' => by
    rw [← flipGad_comp β']
    rfl
  split_ifs with hf h0 hb
  · rw [Pi.add_apply]
    congr 1
    by_cases hl : l' = l
    · subst hl
      rw [Pi.single_eq_same]
      exact decide_eq_true rfl
    · rw [Pi.single_eq_of_ne hl]
      exact decide_eq_false hl
  · exfalso
    obtain ⟨⟨l₀, op⟩, hx, rfl⟩ := List.mem_map.mp (hc l')
    refine h0 ?_
    rw [gadAt_eq hP hx]
    cases op with
    | prep q => exact length_prepG_pos tw _ _
    | cnot a c h => exact (length_gad_pos tw _).2.1 _
    | wait q => exact (length_gad_pos tw _).1 _
    | meas q => exact (length_gad_pos tw _).2.2
  · rw [h]
    exact tapeAt_flip hP hc .X _ _ l l' hb
  · rw [h]
    exact tapeAt_flip hP hc .Z _ _ l l' (by simp [bpc, freeB, Pic.basis, hf, hb])

/-- **Lemma 14.5 for the placed gadgets with arriving states and free bases** (Gottesman,
Lemma 14.5): for the faults `F` of `FT(C)` confined to `Φ` there are faults `G` of `C` confined to
the bad locations such that in both pictures, for all bits of the arriving states and every tape,
the decoded record is the record of `C` with the faults `G`. -/
theorem exists_simF (hc : ∀ l : L, l ∈ P.map Prod.fst) (hf : Free P β g fr)
    (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ P → β l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ P → ¬ BitTower.IsLink (CSSTower.skel P) (l, q))
    {Φ : Finset (Site P β g tw)} {F : Site P β g tw → CSSTower.Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : L → CSSTower.Fault, (∀ l, l ∉ badF hP fr Φ → G l = 0) ∧
      ∀ (p : Pic) (b : L → Bool), OnArr P g b → ∀ (ω : Site P β g tw → Bool) (l : L),
        p.basis (bpc β fr p l) = false →
        track P p ((CSSTower.run (bas P (bpc β fr p) g tw p ∘ recast β (bpc β fr p))
          (ftProg P β g tw) (fun s => p.part (F s) + bitF (upB b) s) ω 0).r ∘
            (recast β (bpc β fr p)).symm) l =
        (CSSTower.run (fun l => p.basis (bpc β fr p l)) P (fun l => p.part (G l) + bitF b l)
          (tapeF fr F ω) 0).r l := by
  have hcn' : ∀ p l a c h, (l, CSSTower.Op.cnot a c h) ∈ P → bpc β fr p l = false := by
    intro p l a c h hx
    have h1 : fr l = false := by
      by_contra hn
      rcases ((hf l _ hx).1 (by simpa using hn)).2 with ⟨q, h2⟩ | h2
      · cases h2
      · simp [arrives] at h2
    cases p <;> simp [bpc, freeB, h1, hcn l a c h hx]
  have key := fun p : Pic => sim_pic_arr hP hc (hcn' p) hms p (picF fr F p) (badF hP fr Φ)
    fun l op q hx hl hq hk => dfAt_picF_eq_false hP fr hF p hx hl hq hk
  obtain ⟨GX, hGX, hX⟩ := key .X
  obtain ⟨GZ, hGZ, hZ⟩ := key .Z
  refine ⟨fun l => (GX l, GZ l), fun l hl => Prod.ext (hGX l hl) (hGZ l hl),
    fun p b hb ω l hl => ?_⟩
  have hβ : ∀ l, b l = true → p.basis (bpc β fr p l) = false := fun l hbl => by
    obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (hc l)
    have h1 := (hf l op hx).2 (hb l op hx hbl)
    have h2 := ((hf l op hx).1 h1).1
    cases p <;> simp [bpc, freeB, Pic.basis, h1, h2]
  have hr : (CSSTower.run (bas P (bpc β fr p) g tw p ∘ recast β (bpc β fr p))
      (ftProg P β g tw) (fun s => p.part (F s) + bitF (upB b) s) ω 0).r ∘
        (recast β (bpc β fr p)).symm =
      (CSSTower.run (bas P (bpc β fr p) g tw p) (ftProg P (bpc β fr p) g tw)
        (picF fr F p + bitF (upB b)) (ω ∘ (recast β (bpc β fr p)).symm) 0).r := by
    funext s
    obtain ⟨s, rfl⟩ := (recast (P := P) (g := g) (tw := tw) β (bpc β fr p)).surjective s
    refine Eq.trans ?_ (run_recast β (bpc β fr p) _ _ _ 0 s).symm
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    congr 3
    · funext s
      simp only [Function.comp_apply, Pi.add_apply, picF, Equiv.symm_apply_apply]
      congr 1
      have h1 : upB b (recast β (bpc β fr p) s) = upB b s := by
        have h2 := flat_siteEnt β (bpc β fr p) s
        have h3 : ∀ e : Ent, arrE (flat e) = arrE e := fun e => by
          obtain ⟨o, r⟩ := e
          cases o <;> rfl
        rw [upB, upB, ← h3, h2, h3]
        congr 1
        rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl
      rw [bitF, bitF, h1]
    · funext s
      simp
  rw [hr]
  have ht : ∀ l op, (l, op) ∈ P → p.basis (bpc β fr p l) = true →
      tapeF fr F ω l = tapeAt p (picF fr F p) (ω ∘ (recast β (bpc β fr p)).symm) l := by
    intro l op _ hl
    have h1 : fr l = false := by
      by_contra hn
      have h1 : fr l = true := by simpa using hn
      have h2 : β l = false := by
        obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (hc l)
        exact ((hf l op hx).1 h1).1
      revert hl
      cases p <;> simp [bpc, freeB, Pic.basis, h1, h2]
    rw [tapeF, h1]
    cases p with
    | X => simp only [Bool.false_eq_true, ↓reduceIte, show β l = true from hl]
    | Z =>
      have h2 : β l = false := by simpa [bpc, freeB, Pic.basis, h1] using hl
      simp only [Bool.false_eq_true, ↓reduceIte, h2]
  rw [CSSTower.run_congr_w (τ' := tapeAt p (picF fr F p) (ω ∘ (recast β (bpc β fr p)).symm))
    fun x hx hl => ht x.1 x.2 hx hl]
  cases p with
  | X => exact hX b hb hβ _ l hl
  | Z => exact hZ b hb hβ _ l hl

end Both

end Grid

end AGP
