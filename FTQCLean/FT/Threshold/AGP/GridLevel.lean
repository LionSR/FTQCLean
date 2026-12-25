/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSDecoder
import FTQCLean.FT.Threshold.AGP.GridTrack
import FTQCLean.FT.Tower.DefectPush

/-!
# Level reduction for the placed gadgets

One level of the simulation with the placed gadgets of the `[[7, 1, 3]]` code (`AGP.Grid.ft`) is a
`LevelReduction` (`AGP.Grid.levelReduction`). A set of locations of an exRec is *malignant* when
some Pauli errors on them give the location a defect in one of the two pictures
(`AGP.Grid.Mal`). The family of a location consists of the malignant sets of at most two locations
of its exRec, and of all sets of three of its locations.

The circuits are those whose `CNOT`s have the control in the basis `false` and where a measured
qubit is not used again.

## Main definitions

* `AGP.Grid.dfAt`, `AGP.Grid.Flip`: the defect of a location on one of its qubits.
* `AGP.Grid.Mal`, `AGP.Grid.malFam`: the malignant sets.
* `AGP.Grid.levelReduction`: **one level of the simulation.**

## Main statements

* `AGP.Grid.exists_sim`: Lemma 14.5 for the placed gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.7, Lemma 14.5, Procedure 14.1 and Theorem 14.6; P. Aliferis,
D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§3, 5.
-/

open Finset

namespace AGP

namespace Grid

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  {β : L → Bool} {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-! ### The random bits -/

theorem nev_flip (t : Row) (f : CSSTower.PF) (w : Bool) :
    nev t f (w + true) = nev t f w ^^^ t.2.2.2 := by
  cases w <;> simp [nev, Bool.add_eq_xor, Nat.xor_assoc]

/-- The flip of the random bits of the gadget of `l`. -/
def flipGad (l : L) : Site P β g tw → Bool
  | Sum.inl _ => false
  | Sum.inr ⟨j, _⟩ => decide (j = l)

theorem map_getD_finRange {A B : Type} {n : ℕ} {l : List A} (hl : l.length = n) (d : A)
    (f : A → B) : (List.finRange n).map (fun i => f (l.getD i.val d)) = l.map f := by
  subst hl
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem length_gadRows (p : Pic) (E : List ℕ) (l : List Ent) :
    (gadRows p E l).length = l.length := by
  rw [gadRows, length_sweep_snd, withLab, List.length_map]

/-- Flipping the random bits of a preparation gadget flips the logical value it prepares. -/
theorem gadVal_flip (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} (hj : (l, .prep q) ∈ P)
    {p : Pic} (hb : p.basis (β l) = true) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) : gadVal p φ (ω + flipGad l) l = gadVal p φ ω l ^^^ 8 := by
  have h := ((prep_check tw (β l)).2 p (by cases p <;> simp)).2
  simp only [hb, ↓reduceIte] at h
  have h1 : gadRows p (gadOutAt (P := P) l) (gadAt P β g tw l) = gadRows p labs (prepL tw (β l)) :=
    by rw [gadOutAt_eq hP hj, gadAt_eq hP hj]; rfl
  have h2 : xsum ((List.finRange (gadAt P β g tw l).length).map fun i =>
      ((gadRows p (gadOutAt (P := P) l) (gadAt P β g tw l)).getD i.val (0, 0, 0, 0)).2.2.2) =
      8 := by
    rw [map_getD_finRange (length_gadRows _ _ _) _ (fun t : Row => t.2.2.2), h1, h]
    decide
  rw [gadVal, gadVal, ← h2, ← xsum_map_xor]
  refine congrArg xsum (List.map_congr_left fun i _ => ?_)
  rw [Pi.add_apply, show flipGad l (DagExRec.Site.gad l i) = true from decide_eq_true rfl,
    nev_flip]

theorem gadVal_flip_ne {l l' : L} (h : l' ≠ l) (p : Pic) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) : gadVal p φ (ω + flipGad l) l' = gadVal p φ ω l' := by
  refine congrArg xsum (List.map_congr_left fun i _ => ?_)
  rw [Pi.add_apply, show flipGad l (DagExRec.Site.gad l' i) = false from decide_eq_false h]
  congr 1
  exact Bool.xor_false _

theorem length_gad_pos : ∀ tw u : Bool, (∀ d, 0 < (goL tw d u).length) ∧
    (∀ d, 0 < (cnotL tw d u).length) ∧ 0 < (measL tw u).length := by
  decide +kernel

/-- **The flip of the random bits of the gadget of `l` flips the random bit of `l`** and of no
other location. -/
theorem tapeAt_flip (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst) (p : Pic)
    (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool) (l l' : L)
    (hb : p.basis (β l') = true) :
    tapeAt p φ (ω + flipGad l) l' = tapeAt p φ ω l' + (Pi.single l true : L → Bool) l' := by
  obtain ⟨⟨l₀, op⟩, hx, rfl⟩ := List.mem_map.mp (hc l')
  have hfb : ∀ h : 0 < (gadAt P β g tw l₀).length, (ω + flipGad l : Site P β g tw → Bool)
      (DagExRec.Site.gad l₀ ⟨0, h⟩) =
        ω (DagExRec.Site.gad l₀ ⟨0, h⟩) + (Pi.single l true : L → Bool) l₀ := fun h => by
    rw [Pi.add_apply]
    congr 1
    by_cases hl : l₀ = l
    · subst hl
      rw [Pi.single_eq_same]
      exact decide_eq_true rfl
    · rw [Pi.single_eq_of_ne hl]
      exact decide_eq_false hl
  simp only [tapeAt, Compile.lookup_eq_of_mem hP hx]
  have hA := gadAt_eq (β := β) (g := g) (tw := tw) hP hx
  cases op with
  | prep q =>
    by_cases hl : l₀ = l
    · subst hl
      simp only [tapeOf]
      rw [gadVal_flip hP hx hb, dfO_xor_eight, Pi.single_eq_same, Bool.add_eq_xor, Bool.xor_true]
    · simp only [tapeOf]
      rw [gadVal_flip_ne hl, Pi.single_eq_of_ne hl]
      exact (Bool.xor_false _).symm
  | cnot a c h =>
    have h0 : 0 < (gadAt P β g tw l₀).length := by
      rw [hA]
      exact (length_gad_pos tw (g l₀).2).2.1 _
    simp only [tapeOf, h0, ↓reduceDIte, hfb]
  | wait q =>
    have h0 : 0 < (gadAt P β g tw l₀).length := by
      rw [hA]
      exact (length_gad_pos tw (g l₀).2).1 _
    simp only [tapeOf, h0, ↓reduceDIte, hfb]
  | meas q =>
    have h0 : 0 < (gadAt P β g tw l₀).length := by
      rw [hA]
      exact (length_gad_pos tw (β l₀)).2.2
    simp only [tapeOf, h0, ↓reduceDIte, hfb]

/-! ### The malignant sets -/

/-- **The defect of a location on its qubit `q`** in the picture `p`; for a measurement, the
defect of its record. -/
noncomputable def dfAt (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) (op : CSSTower.Op Q)
    (q : Q) : Bool :=
  match op with
  | .cnot a _ _ => if q = a then (defect p φ l op).1.1 else (defect p φ l op).1.2
  | .meas _ => (defect p φ l op).2
  | _ => (defect p φ l op).1.1

/-- The defect on a qubit after a location that is not a measurement. -/
theorem step_defect_v (p : Pic) (φ : Site P β g tw → CSSTower.PF) (b : Bool) (l : L)
    {op : CSSTower.Op Q} (hm : ∀ q, op ≠ .meas q) {q : Q} (hq : q ∈ op.supp) :
    (CSSTower.step b l op (defect p φ l op) 0 0).v q = dfAt p φ l op q := by
  cases op with
  | meas q => exact absurd rfl (hm q)
  | cnot a c h =>
    simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases b <;> simp [CSSTower.step, dfAt, h]
    · cases b <;> simp [CSSTower.step, dfAt, h.symm]
  | prep q' | wait q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    cases b <;> simp [CSSTower.step, dfAt]

/-- The defect of the record of a measurement. -/
theorem step_defect_r (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) (q : Q) :
    (CSSTower.step false l (.meas q) (defect p φ l (.meas q)) 0 0).r l =
      dfAt p φ l (.meas q) q := by
  simp [CSSTower.step, dfAt]

/-- **The location `l` has a defect** in the picture `p`, on its record or on a qubit whose
trailing EC gadget is not removed by `cut`. -/
def Flip (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) (cut : CSSTower.Lnk P → Bool) :
    Prop :=
  ∃ op q, (l, op) ∈ P ∧ q ∈ op.supp ∧ dfAt p φ l op q = true ∧
    ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q), cut ⟨(l, q), hk⟩ = false

/-- **The malignant sets of locations of the exRec of `l`** (Gottesman, Definition 14.7), its
trailing EC gadgets being removed by `cut`: some Pauli errors on them give the location a
defect. -/
def Mal (l : L) (cut : CSSTower.Lnk P → Bool) (S : Finset (Site P β g tw)) : Prop :=
  ∃ F : Site P β g tw → CSSTower.Fault, (∀ s, s ∉ S → F s = 0) ∧
    ∃ p : Pic, Flip p (fun s => p.part (F s)) l cut

theorem Mal.mono {l : L} {cut cut' : CSSTower.Lnk P → Bool}
    (hc : ∀ k, cut' k = true → cut k = true) {S : Finset (Site P β g tw)} (h : Mal l cut S) :
    Mal l cut' S := by
  obtain ⟨F, hF, p, op, q, h1, h2, h3, h4⟩ := h
  refine ⟨F, hF, p, op, q, h1, h2, h3, fun hk => ?_⟩
  cases hc' : cut' ⟨(l, q), hk⟩ with
  | false => rfl
  | true => exact absurd (hc _ hc') (by simp [h4 hk])

/-! ### The defect depends on the exRec only -/

theorem ecVal_congr {p : Pic} {φ φ' : Site P β g tw → CSSTower.PF} {k : CSSTower.Lnk P}
    (h : ∀ e, φ (DagExRec.Site.ec k e) = φ' (DagExRec.Site.ec k e)) :
    ecVal p φ k = ecVal p φ' k :=
  congrArg xsum (List.map_congr_left fun e _ => by rw [h e])

theorem gadVal_congr {p : Pic} {φ φ' : Site P β g tw → CSSTower.PF} {j : L}
    (h : ∀ i, φ (DagExRec.Site.gad j i) = φ' (DagExRec.Site.gad j i)) :
    gadVal p φ 0 j = gadVal p φ' 0 j :=
  congrArg xsum (List.map_congr_left fun i _ => by rw [h i])

/-- The wiring of the program. -/
abbrev wir (hP : (P.map Prod.fst).Nodup) : DagExRec.Wiring L (CSSTower.Lnk P) :=
  BitTower.wiring (CSSTower.skel P) (nodup_skel_fst hP)

/-- **The defect of a location on a qubit depends on the faults of its exRec only**, its trailing
EC gadgets on the other qubits removed. -/
theorem dfAt_congr (hP : (P.map Prod.fst).Nodup) {p : Pic} {φ φ' : Site P β g tw → CSSTower.PF}
    {l : L} {op : CSSTower.Op Q} {q : Q} (hq : q ∈ op.supp) (cut : CSSTower.Lnk P → Bool)
    (hcut : ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q), cut ⟨(l, q), hk⟩ = false)
    (h : ∀ s, (wir hP).inExRec l cut s = true → φ s = φ' s) :
    dfAt p φ l op q = dfAt p φ' l op q := by
  have hL : ∀ q, lead p φ l q = lead p φ' l q := fun q => by
    unfold lead
    split_ifs with hk
    · exact ecVal_congr fun e => h _ (((wir hP).inExRec_ec _ _ _ _).mpr (Or.inl hk.choose_spec.1))
    · rfl
  have hG : gadVal p φ 0 l = gadVal p φ' 0 l :=
    gadVal_congr fun i => h _ (((wir hP).inExRec_gad _ _ _ _).mpr rfl)
  have hT : trail p φ l q = trail p φ' l q := by
    unfold trail
    split_ifs with hk
    · exact ecVal_congr fun e =>
        h _ (((wir hP).inExRec_ec _ _ _ _).mpr (Or.inr ⟨rfl, hcut hk⟩))
    · rfl
  cases op with
  | cnot a c hac =>
    simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases p <;> simp only [dfAt, ↓reduceIte, defect, hL, hG, hT]
    · cases p <;> simp only [dfAt, hac.symm, ↓reduceIte, defect, hL, hG, hT]
  | prep q' | wait q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    simp only [dfAt, defect, hL, hG, hT]
  | meas q' => simp only [dfAt, defect, hL, hG]

/-! ### Lemma 14.5 -/

section Level

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup)

/-- The criterion of Procedure 14.1: a malignant set of locations of the exRec. -/
def BadAt (l : L) (cut : CSSTower.Lnk P → Bool) (S : Finset (Site P β g tw)) : Prop :=
  S ⊆ (wir hP).exRec l (fun _ => false) ∧ Mal l cut S

open Classical in
/-- **The bad locations** of a fault path (Gottesman, Procedure 14.1): those whose exRec contains a
malignant set of faults, the exRecs being truncated from the end of the circuit. -/
noncomputable def badSet (Φ : Finset (Site P β g tw)) : Finset L :=
  (wir hP).badBy (BadAt hP) Φ

open Classical in
/-- **The malignant family of a location**: the malignant sets of at most two locations of its
exRec, and all sets of three of its locations. -/
noncomputable def malFam (l : L) : Finset (Finset (Site P β g tw)) :=
  ((wir hP).exRec l fun _ => false).powerset.filter fun S =>
    (#S ≤ 2 ∧ Mal l (fun _ => false) S) ∨ #S = 3

/-- The bad locations have pairwise disjoint witnesses in their families. -/
theorem exists_disjoint_witness (Φ : Finset (Site P β g tw)) :
    ∃ w : L → Finset (Site P β g tw), (∀ l ∈ badSet hP Φ, w l ∈ malFam hP l ∧ w l ⊆ Φ) ∧
      ∀ l ∈ badSet hP Φ, ∀ l' ∈ badSet hP Φ, l ≠ l' → Disjoint (w l) (w l') := by
  classical
  obtain ⟨w, hw, hd⟩ := (wir hP).exists_disjoint_witnessBy (Bad := BadAt hP)
    (fam := malFam (β := β) (g := g) (tw := tw) hP) (fun l cut S hS => by
      obtain ⟨hE, hS⟩ := hS
      rcases Nat.lt_or_ge 2 #S with hc | hc
      · obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (s := S) (n := 3) hc
        exact ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (hU.trans hE), Or.inr hc⟩, hU⟩
      · exact ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hE, Or.inl ⟨hc, hS.mono (by simp)⟩⟩,
          Subset.rfl⟩) Φ
  exact ⟨w, fun l hl => ⟨(hw l hl).1, (hw l hl).2.trans ((wir hP).faultsIn_subset _ _ _)⟩, hd⟩

/-- A location that is not bad has no defect on a qubit that does not enter a bad location. -/
theorem dfAt_eq_false {Φ : Finset (Site P β g tw)} {F : Site P β g tw → CSSTower.Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (p : Pic) {l : L} {op : CSSTower.Op Q} {q : Q}
    (hx : (l, op) ∈ P) (hl : l ∉ badSet hP Φ) (hq : q ∈ op.supp)
    (hk : ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q),
      BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (CSSTower.skel P)) ∉ badSet hP Φ) :
    dfAt p (fun s => p.part (F s)) l op q = false := by
  classical
  have hcut : ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q),
      (wir hP).cutBy (BadAt hP) Φ l ⟨(l, q), hk⟩ = false := fun hk' => by
    rw [Bool.eq_false_iff]
    intro h
    exact hk hk' ((wir hP).cutBy_eq_true_iff.mp h).2
  rw [badSet, (wir hP).mem_badBy_iff] at hl
  by_contra hd
  rw [Bool.not_eq_false] at hd
  set cut := (wir hP).cutBy (BadAt hP) Φ l with hcdef
  refine hl ⟨fun s hs => (wir hP).mem_exRec.mpr ((wir hP).inExRec_mono (mem_filter.mp hs).2),
    fun s => if s ∈ (wir hP).faultsIn Φ l cut then F s else 0, fun s hs => by
      simp [hs], p, op, q, hx, hq, ?_, hcut⟩
  rw [← hd]
  refine dfAt_congr hP hq cut hcut fun s hs => ?_
  have hiff : s ∈ (wir hP).faultsIn Φ l cut ↔ s ∈ Φ := by
    rw [DagExRec.Wiring.faultsIn, mem_filter]
    exact and_iff_left hs
  refine congrArg p.part ?_
  simp only [hiff]
  split_ifs with hsΦ
  · rfl
  · exact (hF s hsΦ).symm

/-- **Lemma 14.5 for the placed gadgets, in one picture**: for the faults `F` of `FT(C)` confined to
`Φ` there are faults of `C` at the bad locations such that, for every tape, the decoded record is
the record of `C` with these faults. -/
theorem sim_pic (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ P → β l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ P → ¬ BitTower.IsLink (CSSTower.skel P) (l, q))
    {Φ : Finset (Site P β g tw)} {F : Site P β g tw → CSSTower.Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (p : Pic) :
    ∃ G : L → CSSTower.PF, (∀ l, l ∉ badSet hP Φ → G l = 0) ∧
      ∀ (ω : Site P β g tw → Bool) (l : L), p.basis (β l) = false →
        track P p (CSSTower.run (bas P β g tw p) (ftProg P β g tw)
          (fun s => p.part (F s)) ω 0).r l =
        (CSSTower.run (fun l => p.basis (β l)) P G (tapeAt p (fun s => p.part (F s)) ω) 0).r l := by
  have hdf : ∀ x ∈ P, defectAt p (fun s => p.part (F s)) x.1 =
      defect p (fun s => p.part (F s)) x.1 x.2 := fun x hx => by
    rw [defectAt, Compile.lookup_eq_of_mem hP hx]
  obtain ⟨G, hG, h⟩ := CSSTower.exists_run_push hP (fun l => p.basis (β l))
    (badSet hP Φ) (δ := defectAt p fun s => p.part (F s))
    (fun x hx hl q hq hk hc => by
      rw [hdf x hx, step_defect_v p _ _ _ (fun q' hq' => ?_) hq]
      · exact dfAt_eq_false hP hF p hx hl hq fun _ => hc
      · rw [hq'] at hq
        obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
        exact hms x.1 q (hq' ▸ hx) hk)
    (fun x hx hl q hq hb => by
      obtain ⟨l, op⟩ := x
      simp only at hq hb hl ⊢
      subst hq
      rw [hdf _ hx, hb, step_defect_r]
      exact dfAt_eq_false hP hF p hx hl (by simp [CSSTower.Op.supp]) fun hk =>
        absurd hk (hms l q hx))
  exact ⟨G, hG, fun ω l hl => (run_exact hP hcn hms p _ ω hl).trans (h _ l hl)⟩

omit [Fintype Q] [Fintype L] in
/-- **The random bits of the locations of `C`**: those of the picture that reads them. -/
noncomputable def tapeMap (F : Site P β g tw → CSSTower.Fault) (ω : Site P β g tw → Bool)
    (l : L) : Bool :=
  if β l then tapeAt .X (fun s => (F s).1) ω l else tapeAt .Z (fun s => (F s).2) ω l

omit [Fintype Q] [Fintype L] in
include hP in
theorem tapeMap_flip (hc : ∀ l : L, l ∈ P.map Prod.fst) (F : Site P β g tw → CSSTower.Fault)
    (ω : Site P β g tw → Bool) (l : L) :
    tapeMap F (ω + flipGad l) = tapeMap F ω + Pi.single l true := by
  funext l'
  rw [Pi.add_apply, tapeMap, tapeMap]
  split_ifs with hb
  · exact tapeAt_flip hP hc .X _ ω l l' hb
  · exact tapeAt_flip hP hc .Z _ ω l l' (by simpa [Pic.basis] using hb)

end Level

section Circ

variable {Out : Type} (C : CSSTower.Circuit Out) (g : C.L → Option (Fin 4) × Bool) (tw : Bool)

/-- **Lemma 14.5 for the placed gadgets** (Gottesman, Lemma 14.5): for the faults `F` of `FT(C)`
confined to `Φ` there are faults `G` of `C` confined to the bad locations such that the outcome of
`FT(C)` with the tape `ω` is that of `C` with the faults `G` and the tape `tapeMap F ω`, up to a
translation. -/
theorem exists_sim (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ C.prog →
      ¬ BitTower.IsLink (CSSTower.skel C.prog) (l, q))
    {Φ : Finset (Site C.prog C.basis g tw)} {F : Site C.prog C.basis g tw → CSSTower.Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → CSSTower.Fault, (∀ l, l ∉ badSet C.nodup Φ → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω : Site C.prog C.basis g tw → Bool,
        (ft C g tw).outcome F ω = C.outcome G (tapeMap F ω + h) := by
  obtain ⟨GX, hGX, hX⟩ := sim_pic C.nodup hcn hms hF .X
  obtain ⟨GZ, hGZ, hZ⟩ := sim_pic C.nodup hcn hms hF .Z
  refine CSSTower.Circuit.exists_sim_of_pictures C (T := Site C.prog C.basis g tw → Bool)
    (B := badSet C.nodup Φ) (π := tapeMap F)
    (πx := tapeAt .X fun s => (F s).1) (πz := tapeAt .Z fun s => (F s).2)
    (rX := fun ω => track C.prog .X ((ft C g tw).xRun F ω).r)
    (rZ := fun ω => track C.prog .Z ((ft C g tw).zRun F ω).r)
    (fun ω l hl => ite_eq_left hl) (fun ω l hl => ite_eq_right (by simp [hl]))
    ⟨GX, 0, hGX, fun ω l hl => ?_⟩ ⟨GZ, 0, hGZ, fun ω l hl => ?_⟩ |>.imp fun G h =>
      ⟨h.1, h.2.imp fun a ha ω => (ft_outcome C g tw F ω).trans (ha ω)⟩
  · rw [add_zero]
    exact hX ω l hl
  · rw [add_zero]
    exact hZ ω l hl

variable [Fintype Out] [DecidableEq Out]

/-- **One level of the simulation with the placed gadgets** (Gottesman, Lemma 14.5 and
Theorem 14.6): the bad locations are those of Procedure 14.1 for the malignant sets of the
truncated exRecs. -/
noncomputable def levelReduction
    (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ C.prog →
      ¬ BitTower.IsLink (CSSTower.skel C.prog) (l, q)) :
    LevelReduction (CSSTower.noisy (ft C g tw)) (CSSTower.noisy C) where
  bad := badSet (P := C.prog) (β := C.basis) (g := g) (tw := tw) C.nodup
  malignant := malFam (P := C.prog) (β := C.basis) (g := g) (tw := tw) C.nodup
  sim {Φ} F := by
    obtain ⟨F, hF⟩ := F
    obtain ⟨G, hG, h, hout⟩ := exists_sim C g tw hcn hms hF
    refine ⟨⟨G, hG⟩, ?_⟩
    change CSSTower.lawOf (C.outcome G) = CSSTower.lawOf ((ft C g tw).outcome F)
    rw [show (ft C g tw).outcome F = fun ω => C.outcome G (tapeMap F ω + h) from funext hout]
    exact (CSSTower.lawOf_comp_of_shift
      (fun ω : Site C.prog C.basis g tw → Bool => tapeMap F ω + h) flipGad
      (fun ω l => (congrArg (· + h) (tapeMap_flip C.nodup C.complete F ω l)).trans (by abel))
      (C.outcome G)).symm
  exists_disjoint_witness := exists_disjoint_witness C.nodup

end Circ

end Grid

end AGP
