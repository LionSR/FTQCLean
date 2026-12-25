/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5EC

/-!
# The threshold theorem for CSS circuits with a distance-5 code (`t = 2`), unconditionally

The tower `C_0 = C`, `C_{k+1} = FT(C_k)` of `FTQCLean.FT.Tower.BaconShor5Tower` (the
`[[25, 1, 5]]` Bacon–Shor code, transversal gadgets, nine rounds of gauge checks with a window
decoder on every link) satisfies the threshold theorem with `t = 2`: every exRec with at most two
faults is correct, the malignant sets of a location are the triples of locations of its exRec.

## Main statements

* `BS5Tower.inv_step` (**Lemma 14.5 for `t = 2`**, X picture): one step of the simulation. The
  invariant `BS5Tower.Inv` says that on every qubit whose next location `j` is good, the line
  parities of the data block corrected by the decoder frame are within `nL` errors of the
  codeword of the bit of `C`, `nL` being the number of faults of the leading EC gadget of `j` on
  that qubit. The faults of a good exRec are counted by `BS5Tower.budget`.
* `BS5Tower.track_add`: the decoder is additive along the records of an ideal run (the frame
  decomposition), although the anchored decoders do not keep the frames at zero.
* `BS5Tower.exists_sim` (**Lemma 14.5, both pictures**): the outcome of `FT(C)` is that of `C`
  with faults at the bad locations only (Procedure 14.1, Definition 14.4, `t = 2`) and a shifted
  tape.
* `BS5Tower.levelReduction`: `FT(C)` and `C` form a `LevelReduction` with malignant sets of size
  three.
* `BS5Tower.tower_statDist_le`, `BS5Tower.tower_toleratesRate` (**Theorems 10.4 and 14.7 with
  `t = 2`**): below `p_th = C(5785, 3) ^ (-1/2)` the level `l` simulation of a CSS circuit with
  `T` locations is within `T p_th (p / p_th) ^ (3 ^ l)` of the ideal distribution, and every
  such rate is tolerated; `BS5Tower.tower_toleratesRate'`: every `p ≤ 1 / 179584` is tolerated
  (`BS5Tower.lt_towerThreshold`, `C(5785, 3) = 32250287420 < 179584²`).
* `BS5Tower.bell_tower`: non-vacuity, the Bell circuit under the tower.

## Model and restrictions

Pauli faults on CSS circuits (the phase-space model of `FTQCLean.FT.Tower.PauliCircuit`), every
fault path, adversarial local stochastic noise. Decoding is classical and adaptive-free: the
record of `FT(C)` is decoded picture by picture.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.2 (Procedure 14.1, Definition 14.4, Lemma 14.5, Theorems 14.6, 14.7), Section 15.2
(the single-line architecture needs `t = 2`); P. Aliferis, D. Gottesman, J. Preskill, Quant. Inf.
Comput. 6, 97 (2006).
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BS5Tower

open CSSTower PhaseTower

/-! ### Counting the faults of a good exRec -/

section Good

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The site lies in the exRec of `l`, truncated as Procedure 14.1 decides (`t = 2`). -/
def InS (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) (l : L) (s : Site P) : Prop :=
  (wir hP).inExRec l ((wir hP).cutOf 2 Φ l) s = true

/-- The faulty sites satisfying `S`. -/
noncomputable def cntSet (Φ : Finset (Site P)) (F : Site P → PF) (S : Site P → Prop) :
    Finset (Site P) :=
  @Finset.filter _ (fun s => F s ≠ 0 ∧ S s) (Classical.decPred _) Φ

/-- The number of faulty sites satisfying `S`. -/
noncomputable def cnt (Φ : Finset (Site P)) (F : Site P → PF) (S : Site P → Prop) : ℕ :=
  #(cntSet Φ F S)

theorem mem_cntSet {Φ : Finset (Site P)} {F : Site P → PF} {S : Site P → Prop} {s : Site P} :
    s ∈ cntSet Φ F S ↔ s ∈ Φ ∧ F s ≠ 0 ∧ S s := by
  unfold cntSet
  exact @mem_filter _ _ (Classical.decPred _) _ _

/-- The site is in the leading EC gadget of `j` on the qubit `q`. -/
def IsLead (j : L) (q : Q) (s : Site P) : Prop :=
  ∃ (k : Lnk P) (e : ELab), k.cons = j ∧ k.val.2 = q ∧ s = es P k e

/-- **The faults of the leading EC gadget of `j` on `q`.** -/
noncomputable def nL (Φ : Finset (Site P)) (F : Site P → PF) (j : L) (q : Q) : ℕ :=
  cnt Φ F (IsLead j q)

variable {hP : (P.map Prod.fst).Nodup} {Φ : Finset (Site P)} {F : Site P → PF}

theorem cnt_congr {S T : Site P → Prop} (h : ∀ s, F s ≠ 0 → (S s ↔ T s)) :
    cnt Φ F S = cnt Φ F T := by
  unfold cnt
  congr 1
  ext s
  rw [mem_cntSet, mem_cntSet]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, (h s b).mp c⟩, fun ⟨a, b, c⟩ => ⟨a, b, (h s b).mpr c⟩⟩

theorem cnt_mono {S T : Site P → Prop} (h : ∀ s, F s ≠ 0 → S s → T s) :
    cnt Φ F S ≤ cnt Φ F T := by
  unfold cnt
  refine card_le_card fun s hs => ?_
  rw [mem_cntSet] at hs ⊢
  exact ⟨hs.1, hs.2.1, h s hs.2.1 hs.2.2⟩

theorem cnt_add {S T : Site P → Prop} (h : ∀ s, F s ≠ 0 → S s → T s → False) :
    cnt Φ F S + cnt Φ F T = cnt Φ F fun s => S s ∨ T s := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_union, mem_cntSet]
    tauto
  · rw [disjoint_left]
    intro s h1 h2
    rw [mem_cntSet] at h1 h2
    exact h s h1.2.1 h1.2.2 h2.2.2

theorem cnt_empty (S : Site P → Prop) : cnt ∅ F S = 0 := by
  unfold cnt
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem fun s hs => ?_
  rw [mem_cntSet] at hs
  exact notMem_empty s hs.1

theorem cnt_false : cnt Φ F (fun _ => False) = 0 := by
  unfold cnt
  rw [card_eq_zero]
  refine eq_empty_of_forall_notMem fun s hs => ?_
  rw [mem_cntSet] at hs
  exact hs.2.2

theorem nE_zero (k : Lnk P) : nE (0 : Site P → PF) k = 0 := by
  simp [nE]

theorem nG_zero (l : L) : nG (0 : Site P → PF) l = 0 := by
  simp [nG]

set_option maxRecDepth 100000 in
theorem cnt_ec (hF : ∀ s, s ∉ Φ → F s = 0) (k : Lnk P) :
    cnt Φ F (fun s => ∃ e, s = es P k e) = nE F k := by
  unfold cnt nE
  symm
  refine card_bij (fun e _ => es P k e) (fun e he => ?_) (fun _ _ _ _ h => es_injective P k h)
    fun s hs => ?_
  · rw [mem_filter] at he
    rw [mem_cntSet]
    exact ⟨by_contra fun h => he.2 (hF _ h), he.2, e, rfl⟩
  · rw [mem_cntSet] at hs
    obtain ⟨-, hs, e, rfl⟩ := hs
    exact ⟨e, by simpa using hs, rfl⟩

theorem cnt_gad (hF : ∀ s, s ∉ Φ → F s = 0) (l : L) :
    cnt Φ F (fun s => ∃ p, s = gs P l p) = nG F l := by
  unfold cnt nG
  symm
  refine card_bij (fun p _ => gs P l p) (fun p hp => ?_) (fun _ _ _ _ h => gs_injective P l h)
    fun s hs => ?_
  · rw [mem_filter] at hp
    rw [mem_cntSet]
    exact ⟨by_contra fun h => hp.2 (hF _ h), hp.2, p, rfl⟩
  · rw [mem_cntSet] at hs
    obtain ⟨-, hs, p, rfl⟩ := hs
    exact ⟨p, by simpa using hs, rfl⟩

theorem nL_eq (hP : (P.map Prod.fst).Nodup) (hF : ∀ s, s ∉ Φ → F s = 0) (k : Lnk P) :
    nL Φ F k.cons k.val.2 = nE F k := by
  rw [← cnt_ec hF k, nL]
  refine cnt_congr fun s _ => ⟨fun ⟨k', e, hc, hq, hs⟩ => ?_, fun ⟨e, hs⟩ => ⟨k, e, rfl, rfl, hs⟩⟩
  rw [BitTower.link_eq_of_cons_eq (nodup_skel' hP) hq hc] at hs
  exact ⟨e, hs⟩

theorem sum_nL (l : L) : ∀ qs : List Q, qs.Nodup →
    (qs.map (nL Φ F l)).sum = cnt Φ F fun s => ∃ q ∈ qs, IsLead l q s
  | [], _ => by
    rw [List.map_nil, List.sum_nil, ← cnt_false (Φ := Φ) (F := F)]
    exact cnt_congr fun s _ => by simp
  | q :: qs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, sum_nL l qs hnd.2, nL, cnt_add]
    · refine cnt_congr fun s _ => ?_
      simp only [List.mem_cons, exists_eq_or_imp]
    · rintro s - ⟨k, e, -, hq, rfl⟩ ⟨q', hq', k', e', -, hq'', he⟩
      have := (DagExRec.Site.ec_injective2 he).1
      subst this
      exact hnd.1 (hq ▸ hq'' ▸ hq')

theorem inS_gad (l : L) (p : Pos) : InS hP Φ l (gs P l p) :=
  ((wir hP).inExRec_gad (Le := ELab) (Lg := fun _ => Pos) l _ l p).mpr rfl

theorem inS_lead {l : L} {k : Lnk P} (hk : k.cons = l) (e : ELab) : InS hP Φ l (es P k e) :=
  ((wir hP).inExRec_ec (Lg := fun _ => Pos) l _ k e).mpr (Or.inl (by simpa using hk))

variable [Fintype L]

/-- **The bad locations** of Procedure 14.1 with the criterion of Definition 14.4, `t = 2`. -/
abbrev badS (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) : Finset L :=
  (wir hP).bad (Le := ELab) (Lg := fun _ => Pos) 2 Φ

theorem badS_empty (hP : (P.map Prod.fst).Nodup) : badS hP (∅ : Finset (Site P)) = ∅ :=
  (wir hP).bad_empty 2

theorem inS_trail {l : L} {k : Lnk P} (hk : k.val.1 = l) (hc : k.cons ∉ badS hP Φ) (e : ELab) :
    InS hP Φ l (es P k e) := by
  refine ((wir hP).inExRec_ec (Lg := fun _ => Pos) l _ k e).mpr (Or.inr ⟨by simpa using hk, ?_⟩)
  cases h : (wir hP).cutOf 2 Φ l k with
  | false => rfl
  | true =>
    exact absurd (by simpa using ((wir hP).cutBy_eq_true_iff.mp h).2) hc

/-- **A good exRec has at most two faulty locations.** -/
theorem cnt_le_two {l : L} (hl : l ∉ badS hP Φ) {S : Site P → Prop}
    (hS : ∀ s, F s ≠ 0 → S s → InS hP Φ l s) : cnt Φ F S ≤ 2 := by
  refine le_trans ?_ ((wir hP).card_faultsIn_le_of_notMem_bad hl)
  unfold cnt
  refine card_le_card fun s hs => ?_
  rw [mem_cntSet] at hs
  exact mem_filter.mpr ⟨hs.1, hS s hs.2.1 hs.2.2⟩

/-- An EC gadget leading into a good location has at most two faults. -/
theorem nE_le_two (hF : ∀ s, s ∉ Φ → F s = 0) {k : Lnk P} (hc : k.cons ∉ badS hP Φ) :
    nE F k ≤ 2 := by
  rw [← cnt_ec hF k]
  exact cnt_le_two hc fun s _ ⟨e, hs⟩ => hs ▸ inS_lead rfl e

/-- **The budget of a good exRec**: the faults of the leading EC gadgets, of the gadget and of a
trailing EC gadget into a good location are at most two. -/
theorem budget (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {qs : List Q}
    (hqs : qs.Nodup) {k : Lnk P} (hk : k.val.1 = l) (hc : k.cons ∉ badS hP Φ) :
    (qs.map (nL Φ F l)).sum + nG F l + nE F k ≤ 2 := by
  rw [sum_nL l qs hqs, ← cnt_gad hF l, ← cnt_ec hF k, cnt_add, cnt_add]
  · refine cnt_le_two hl fun s _ hs => ?_
    rcases hs with (⟨q, -, k', e, hk', -, rfl⟩ | ⟨p, rfl⟩) | ⟨e, rfl⟩
    · exact inS_lead hk' e
    · exact inS_gad l p
    · exact inS_trail hk hc e
  · rintro s - (⟨q, -, k', e, hk', -, rfl⟩ | ⟨p, rfl⟩) ⟨e', he⟩
    · have := (DagExRec.Site.ec_injective2 he).1
      subst this
      exact prod_ne_cons hP k' (hk.trans hk'.symm)
    · exact DagExRec.Site.ec_ne_gad _ _ _ _ he.symm
  · rintro s - ⟨q, -, k', e, -, -, rfl⟩ ⟨p, he⟩
    exact DagExRec.Site.ec_ne_gad _ _ _ _ he

/-- The faults of the leading EC gadgets and of the gadget of a good location are at most two. -/
theorem budget0 (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {qs : List Q}
    (hqs : qs.Nodup) : (qs.map (nL Φ F l)).sum + nG F l ≤ 2 := by
  rw [sum_nL l qs hqs, ← cnt_gad hF l, cnt_add]
  · refine cnt_le_two hl fun s _ hs => ?_
    rcases hs with ⟨q, -, k', e, hk', -, rfl⟩ | ⟨p, rfl⟩
    · exact inS_lead hk' e
    · exact inS_gad l p
  · rintro s - ⟨q, -, k', e, -, -, rfl⟩ ⟨p, he⟩
    exact DagExRec.Site.ec_ne_gad _ _ _ _ he

end Good

/-! ### The simulation along the circuit, with a validity depending on the decoder -/

section Gen

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The validity `V` holds at every step of the fold of `trS` along `xs` from `t`. -/
def AllV {T X : Type} (V : T → X → Prop) (trS : T → X → T) : List X → T → Prop
  | [], _ => True
  | x :: xs, t => V t x ∧ AllV V trS xs (trS t x)

/-- **Lemma 14.5 along the circuit, abstractly**: a step lemma for a simulation invariant gives a
run of `C` with faults at the locations of `B` only, whose final state is related to the final
decoder state; in the ideal case the tape is `pT` and the validity `V` (which may depend on the
decoder state) holds along the run. -/
theorem exists_run_gen {Qf Lf T : Type} [DecidableEq Qf] [DecidableEq Lf]
    {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (β : L → Bool)
    (blk : L × Op Q → List (Lf × Op Qf)) (βf : Lf → Bool) (Ff : Lf → PF) (ωf : Lf → Bool)
    (r' : Lf → Bool)
    (Inv : List (L × Op Q) → PSt Q L → PSt Qf Lf → T → Prop) (trS : T → L × Op Q → T)
    (B : Finset L) (pT : L → Bool) (V : T → L × Op Q → Prop) (I : Prop)
    (Rel : PSt Q L → T → Prop)
    (hstep : ∀ {pre rest : List (L × Op Q)} {l : L} {op : Op Q} {sC : PSt Q L}
      {sF : PSt Qf Lf} {tr : T}, pre ++ (l, op) :: rest = P → Inv ((l, op) :: rest) sC sF tr →
      (∀ s ∈ (blk (l, op)).map Prod.fst, r' s = (run βf (blk (l, op)) Ff ωf sF).r s) →
      ∃ (f : PF) (w : Bool), (l ∉ B → f = 0) ∧ (I → w = pT l ∧ V tr (l, op)) ∧
        Inv rest (step (β l) l op f w sC) (run βf (blk (l, op)) Ff ωf sF) (trS tr (l, op)))
    (hend : ∀ sC sF tr, Inv [] sC sF tr → Rel sC tr)
    (hblk : ∀ x y, x ∈ P → y ∈ P → x.1 ≠ y.1 → ∀ s ∈ (blk x).map Prod.fst,
      s ∉ (blk y).map Prod.fst) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L) (sF : PSt Qf Lf) (tr : T),
      Inv rest sC sF tr → (∀ s, r' s = (run βf (rest.flatMap blk) Ff ωf sF).r s) →
      ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
        Rel (run β rest G τ sC) (rest.foldl trS tr) ∧
        (I → (∀ x ∈ rest, τ x.1 = pT x.1) ∧ AllV V trS rest tr) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _ sC sF tr hinv _
    exact ⟨0, 0, fun _ _ => rfl, hend _ _ _ hinv, fun _ => ⟨by simp, trivial⟩⟩
  | cons x rest ih =>
    intro pre hpre sC sF tr hinv hr'
    obtain ⟨l, op⟩ := x
    have hlrest := (link_facts hP hpre).2.2
    have hmemP : ∀ y ∈ rest, y ∈ P := fun y hy =>
      hpre ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have hlP : (l, op) ∈ P := hpre ▸ List.mem_append_right _ List.mem_cons_self
    have hrB : ∀ s ∈ (blk (l, op)).map Prod.fst,
        r' s = (run βf (blk (l, op)) Ff ωf sF).r s := by
      intro s hs
      rw [hr' s, List.flatMap_cons, run_append, run_r_of_notMem]
      intro hm
      rw [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨y, hy, hsy⟩ := hm
      exact hblk (l, op) y hlP (hmemP y hy)
        (fun he => hlrest (List.mem_map.mpr ⟨y, hy, he.symm⟩)) s hs hsy
    obtain ⟨f, w, hf, hw, hinv'⟩ := hstep hpre hinv hrB
    obtain ⟨G, τ, hG, hrun, hid⟩ := ih (pre ++ [(l, op)]) (by simpa using hpre) _ _ _ hinv'
      (fun s => by rw [hr' s, List.flatMap_cons, run_append])
    have hne : ∀ y ∈ rest, y.1 ≠ l := fun y hy he =>
      hlrest (he ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨Function.update G l f, Function.update τ l w, fun l' hl' => ?_, ?_,
      fun hI => ⟨fun y hy => ?_, ⟨(hw hI).2, (hid hI).2⟩⟩⟩
    · by_cases h : l' = l
      · subst h
        simp [hf hl']
      · simp [h, hG l' hl']
    · rw [run_cons, List.foldl_cons]
      simp only [Function.update_self]
      rw [run_congr (β' := β) (F' := G) (ω' := τ) fun y hy => ⟨rfl, ?_, ?_⟩]
      · exact hrun
      · simp [hne y hy]
      · simp [hne y hy]
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp [(hw hI).1]
      · simp only [Function.update_of_ne (hne y hy)]
        exact (hid hI).1 y hy

end Gen

/-! ### Lemma 14.5 for `t = 2` in the X picture -/

section Sim

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF} {ω : Site P → Bool}

variable (hP β o Φ F) in
/-- **The invariant of Lemma 14.5 for `t = 2`** (X picture, orientation `o`), between the run of
`C` (state `sC`), the run of `FT(C)` (state `sF`) and the decoder (`tr`), before the locations
`rest`: the decoded record is the record of `C`; on every qubit whose next location `j` is good,
the line parities of the data block corrected by the frame are within `nL` errors of the codeword
of the bit of `C`, `nL` being the number of faults of the leading EC gadget of `j` on that
qubit. -/
def Inv (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (BQ P) (Site P)) (tr : Tr5 Q L) :
    Prop :=
  (∀ l, β l = false → sC.r l = tr.reg l) ∧
  ∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ badS hP Φ →
    wt (cw o sF tr q + cst5 (sC.v q)) ≤ nL Φ F j q

omit [Fintype L] in
variable (Φ F) in
/-- The faults of the leading EC gadgets and of the gadget of `l`. -/
noncomputable def Nin (l : L) (op : Op Q) : ℕ :=
  (op.supp.map (nL Φ F l)).sum + nG F l

omit [Fintype L] in
variable (o) in
/-- **The records of the EC gadget of `k` are valid** relative to the frame `e` of its block: the
corrected syndromes of the nine rounds agree, and vanish unless the decoder is anchored. -/
def ValidEC (anch : Bool) (k : Lnk P) (ρ : Site P → Bool) (e : W5) : Prop :=
  (∀ i < 9, eSyn P o k i ρ + synW5 e = eSyn P o k 0 ρ + synW5 e) ∧
  (anch = false → eSyn P o k 0 ρ + synW5 e = 0)

omit [Fintype L] in
variable (o) in
/-- The records of the gadget of `l` are valid relative to the frames `C`: a `Z` measurement
records a codeword. -/
def ValidGad (b : Bool) (l : L) (ρ : Site P → Bool) (C : Tr5 Q L) (op : Op Q) : Prop :=
  ∀ q, op = .meas q → b = false → ∃ c, mRec P o l ρ + C.est q = cst5 c

omit [Fintype L] in
variable (P) in
/-- The fresh logical bit of the gadget of `l` in the orientation `o`: the parity of the first
line of its tape. -/
def phT (o : Bool) (ω : Site P → Bool) (l : L) : Bool :=
  lp o (ωG ω l) 0

theorem eq_of_add_eq_zero5 {u v : W5} (h : u + v = 0) : u = v := by
  rw [← add_zero u, ← h, ← add_assoc, add_self5, zero_add]

omit [Fintype L] in
theorem nin_zero (hΦ : Φ = ∅) (hF : ∀ s, s ∉ Φ → F s = 0) (l : L) (op : Op Q) :
    Nin Φ F l op = 0 := by
  have hF0 : F = 0 := funext fun s => hF s (by simp [hΦ])
  subst hF0 hΦ
  have h : ∀ q, nL ∅ (0 : Site P → PF) l q = 0 := fun q => cnt_empty _
  rw [Nin, nG_zero, add_zero, show nL ∅ (0 : Site P → PF) l = fun _ => 0 from funext h]
  simp

omit [Fintype L] in
theorem lead_le_Nin {l : L} {op : Op Q} {q : Q} (hq : q ∈ op.supp) :
    nL Φ F l q ≤ Nin Φ F l op := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := nL Φ F l) hq)
  unfold Nin
  omega

omit [Fintype L] in
theorem gad_le_Nin {l : L} {op : Op Q} : nG F l ≤ Nin Φ F l op :=
  Nat.le_add_left _ _

theorem wt_add3_le (x y z : W5) : wt (x + y + z) ≤ wt x + wt y + wt z :=
  (wt_add_le _ _).trans (Nat.add_le_add_right (wt_add_le _ _) _)

/-- **The end of one step at a good location**: from what the gadget does to the data blocks
(`hword`), the EC gadgets of the outgoing links (anchored if `anch`) restore the invariant; without
faults their records are valid. -/
theorem finish_good (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ badS hP Φ) (anch : Bool)
    {sC sC' : PSt Q L} {sF sG : PSt (BQ P) (Site P)} {tr trG : Tr5 Q L} {r' : Site P → Bool}
    (hinv : Inv hP β o Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hword : ∀ q ∈ op.supp,
      (anch = false → wt (cw o sG trG q + cst5 (sC'.v q)) ≤ Nin Φ F l op) ∧
      (anch = true → BitTower.IsLink (skel P) (l, q) →
        sC'.v q = maj5 (cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
          (trEcs P anch o l r' trG op.supp) q)))
    (hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e)) :
    Inv hP β o Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P anch o l r' trG op.supp) ∧
      (Φ = ∅ → ∀ q ∈ op.supp, ∀ hk, ValidEC o anch ⟨(l, q), hk⟩ r' (trG.est q)) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) anch l op.supp
    op.supp_nodup sG trG r' hr
  refine ⟨⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_⟩, fun hΦ q hq hk => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      have hn : nL Φ F j q = nE F ⟨(l, q), hk⟩ := by
        rw [← hkc]
        exact nL_eq hP hF _
      have hb := budget hF hl op.supp_nodup (k := ⟨(l, q), hk⟩) rfl (hkc ▸ hjg)
      obtain ⟨S1, S2, -⟩ := E4 q hq hk
      rw [hn]
      cases anch
      · have h1 := (hword q hq).1 rfl
        unfold Nin at h1
        exact S2 rfl _ (by omega)
      · rw [(hword q hq).2 rfl hk]
        exact S1 (by omega)
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      have hc : cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
          (trEcs P anch o l r' trG op.supp) q = cw o sF tr q := by
        unfold cw
        rw [e1, e2, g1, g2]
      rw [hc, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2 q j hfu hjg
  · have hF0 : F = 0 := funext fun s => hF s (by simp [hΦ])
    have h0 : nE F ⟨(l, q), hk⟩ = 0 := by
      rw [hF0]
      exact nE_zero _
    obtain ⟨-, -, S3⟩ := E4 q hq hk
    obtain ⟨hσ0, -⟩ := S3 h0
    have hσ : ∀ i < 9, eSyn P o ⟨(l, q), hk⟩ i r' + synW5 (trG.est q) =
        synW5 (cw o sG trG q) := hσ0
    refine ⟨fun i hi => by rw [hσ i hi, hσ 0 (by norm_num)], fun ha => ?_⟩
    rw [hσ 0 (by norm_num)]
    have h1 := (hword q hq).1 ha
    rw [nin_zero hΦ hF] at h1
    have hz := eq_zero_of_wt (cw o sG trG q + cst5 (sC'.v q)) (by omega)
    rw [eq_of_add_eq_zero5 hz, synW5_cst5]

/-- **The end of one step at a bad location**: `C` is given the decoded output (`hval`), and the
EC gadgets of the outgoing links restore the invariant (ECRP). -/
theorem finish_bad (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (anch : Bool) {sC sC' : PSt Q L}
    {sF sG : PSt (BQ P) (Site P)} {tr trG : Tr5 Q L} {r' : Site P → Bool}
    (hinv : Inv hP β o Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hval : ∀ q ∈ op.supp, BitTower.IsLink (skel P) (l, q) →
      sC'.v q = maj5 (cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P anch o l r' trG op.supp) q))
    (hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e)) :
    Inv hP β o Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
      (trEcs P anch o l r' trG op.supp) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) anch l op.supp
    op.supp_nodup sG trG r' hr
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_⟩
  by_cases hq : q ∈ op.supp
  · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
    have hn : nL Φ F j q = nE F ⟨(l, q), hk⟩ := by
      rw [← hkc]
      exact nL_eq hP hF _
    rw [hval q hq hk, hn]
    exact (E4 q hq hk).1 (nE_le_two hF (hkc ▸ hjg))
  · obtain ⟨g1, g2, g3⟩ := hloc q hq
    obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
    have hc : cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P anch o l r' trG op.supp) q = cw o sF tr q := by
      unfold cw
      rw [e1, e2, g1, g2]
    rw [hc, g3]
    have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
      simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
    exact hinv.2 q j hfu hjg

omit [Fintype L] in
/-- Without faults, the EC gadgets output the decoded word: anchored, the first line. -/
theorem ideal_out (hF : ∀ s, s ∉ Φ → F s = 0) (hΦ : Φ = ∅) (anch : Bool) (l : L) (op : Op Q)
    {sG : PSt (BQ P) (Site P)} {trG : Tr5 Q L} {r' : Site P → Bool}
    (hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e))
    {q : Q} (hq : q ∈ op.supp) (hk : BitTower.IsLink (skel P) (l, q)) :
    maj5 (cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
      (trEcs P anch o l r' trG op.supp) q) =
      if anch then cw o sG trG q 0 else maj5 (cw o sG trG q) := by
  obtain ⟨-, -, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) anch l op.supp
    op.supp_nodup sG trG r' hr
  have hF0 : F = 0 := funext fun s => hF s (by simp [hΦ])
  have h0 : nE F ⟨(l, q), hk⟩ = 0 := by
    rw [hF0]
    exact nE_zero _
  rw [((E4 q hq hk).2.2 h0).2, maj5_cst5]

end Sim

/-! ### The gadget phase at a good location -/

section Gad

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF} {ω : Site P → Bool}

omit [Fintype L] in
theorem trGad_est_of_notMem (b o : Bool) (l : L) (r : Site P → Bool) (tr : Tr5 Q L)
    {op : Op Q} {q : Q} (hq : q ∉ op.supp) : (trGad P b o l r tr op).est q = tr.est q := by
  cases op with
  | prep q₀ =>
    have : q ≠ q₀ := by simpa [Op.supp] using hq
    simp [trGad, this]
  | cnot a c h =>
    have ha : q ≠ a := fun he => hq (by simp [Op.supp, he])
    have hc : q ≠ c := fun he => hq (by simp [Op.supp, he])
    cases b <;> simp [trGad, ha, hc]
  | meas q₀ => cases b <;> simp [trGad]
  | wait q₀ => rfl

omit [Fintype L] in
theorem trGad_reg_ne (b o : Bool) (l : L) (r : Site P → Bool) (tr : Tr5 Q L) (op : Op Q)
    {l' : L} (h : l' ≠ l) : (trGad P b o l r tr op).reg l' = tr.reg l' := by
  cases op <;> cases b <;> simp [trGad, h]

omit [Fintype L] in
theorem trGad_reg_self (b o : Bool) (l : L) (r : Site P → Bool) (tr : Tr5 Q L) (op : Op Q)
    (h : ∀ q, op = .meas q → b = true) : (trGad P b o l r tr op).reg l = tr.reg l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => cases b <;> rfl

omit [Fintype L] in
variable (β o F ω) in
/-- The decoded word on the qubit `q` after the EC gadgets of the outgoing links of `l`. -/
def outW (anch : Bool) (l : L) (op : Op Q) (sG : PSt (BQ P) (Site P)) (trG : Tr5 Q L)
    (r' : Site P → Bool) (q : Q) : W5 :=
  cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG) (trEcs P anch o l r' trG op.supp) q

omit [Fintype L] in
variable (β o F ω) in
/-- **The logical bit given to `C` on a fresh block**: the decoded bit after the (anchored) EC
gadget, the first line without one. -/
def fbit (anch : Bool) (l : L) (op : Op Q) (sG : PSt (BQ P) (Site P)) (trG : Tr5 Q L)
    (r' : Site P → Bool) (q : Q) : Bool :=
  if BitTower.IsLink (skel P) (l, q) then maj5 (outW β o F ω anch l op sG trG r' q)
  else cw o sG trG q 0

variable (β o Φ F ω) in
/-- What the gadget of a good location does (the hypotheses of `finish_good`). -/
def GadOK (anch : Bool) (l : L) (op : Op Q) (sC sC' : PSt Q L) (sF sG : PSt (BQ P) (Site P))
    (tr trG : Tr5 Q L) (r' : Site P → Bool) : Prop :=
  (∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q) ∧
  (∀ l', β l' = false → sC'.r l' = trG.reg l') ∧
  (∀ q ∈ op.supp,
    (anch = false → wt (cw o sG trG q + cst5 (sC'.v q)) ≤ Nin Φ F l op) ∧
    (anch = true → BitTower.IsLink (skel P) (l, q) →
      sC'.v q = maj5 (outW β o F ω anch l op sG trG r' q)))

omit [Fintype L] in
variable (o) in
/-- The input of a location: what the invariant says about its qubits. -/
def Input (Φ : Finset (Site P)) (F : Site P → PF) (l : L) (op : Op Q) (sC : PSt Q L)
    (sF : PSt (BQ P) (Site P)) (tr : Tr5 Q L) : Prop :=
  ∀ q ∈ op.supp, wt (cw o sF tr q + cst5 (sC.v q)) ≤ nL Φ F l q

omit [Fintype L] in
theorem input_zero (hΦ : Φ = ∅) {l : L} {op : Op Q} {sC : PSt Q L}
    {sF : PSt (BQ P) (Site P)} {tr : Tr5 Q L} (hin : Input o Φ F l op sC sF tr) {q : Q}
    (hq : q ∈ op.supp) : cw o sF tr q = cst5 (sC.v q) := by
  have h := hin q hq
  rw [hΦ, nL, cnt_empty] at h
  exact eq_of_add_eq_zero5 (eq_zero_of_wt _ (by omega))

omit [Fintype L] in
theorem fX1_eq_zero (hF0 : ∀ s, F s = 0) (l : L) : fX1 F l = 0 :=
  funext fun p => by simp [fX1, hF0]

omit [Fintype L] in
theorem fR_eq_zero (hF0 : ∀ s, F s = 0) (l : L) : fR F l = 0 :=
  funext fun p => by simp [fR, hF0]

omit [Fintype L] in
theorem fresh_meas_step (a x : Bool) : a + (x + a) + (0 : PF).1.1 = x := by
  cases a <;> cases x <;> rfl

omit [Fintype L] in
theorem good_prep (q : Q) {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : Tr5 Q L}
    {r' : Site P → Bool} (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l')
    (hF : ∀ s, s ∉ Φ → F s = 0) {l : L}
    (hid : Φ = ∅ → BitTower.IsLink (skel P) (l, q) →
      maj5 (outW β o F ω (fresh (β l) (Op.prep q)) l (.prep q)
        (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF)
        (trGad P (β l) o l r' tr (.prep q)) r' q) =
      if fresh (β l) (Op.prep q) then
        cw o (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF)
          (trGad P (β l) o l r' tr (.prep q)) q 0
      else maj5 (cw o (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF)
          (trGad P (β l) o l r' tr (.prep q)) q)) :
    ∃ w, GadOK β o Φ F ω (fresh (β l) (.prep q)) l (.prep q) sC (step (β l) l (.prep q) 0 w sC)
      sF (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF) tr
      (trGad P (β l) o l r' tr (.prep q)) r' ∧ (Φ = ∅ → w = phT P o ω l) := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  rw [hb] at hid ⊢
  have hw := gad_prep (βf := ftBasis P β o) (F := F) (ω := ω) (l := l) (b := b) (fun _ => hb) q sF
  set sG := run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF
  set trG := trGad P b o l r' tr (.prep q)
  have hcw : cw o sG trG q = lp o ((if b then ωG ω l else 0) + fX1 F l) := by
    unfold cw
    rw [hw]
    simp [trG, trGad]
  have hloc : ∀ w, ∀ q', q' ∉ (Op.prep q).supp → bw sG q' = bw sF q' ∧ trG.est q' = tr.est q' ∧
      (step b l (.prep q) 0 w sC).v q' = sC.v q' := fun w q' hq' =>
    ⟨gad_bw_of_notMem l _ hq' sF, trGad_est_of_notMem _ _ _ _ _ hq', step_v_of_notMem hq'⟩
  have hreg : ∀ w, ∀ l', β l' = false → (step b l (.prep q) 0 w sC).r l' = trG.reg l' :=
    fun w l' hl' => hreg0 l' hl'
  cases b
  · refine ⟨phT P o ω l, ⟨hloc _, hreg _, fun q' hq' => ⟨fun _ => ?_, fun h => absurd h
      (by simp [fresh])⟩⟩, fun _ => rfl⟩
    simp only [Op.supp, List.mem_singleton] at hq'
    subst hq'
    have hv : (step false l (.prep q') 0 (phT P o ω l) sC).v q' = false := by
      simp only [step, Function.update_self]
      rfl
    rw [hv, hcw, show cst5 false = 0 from rfl, add_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    exact (wt_fX1 o l).trans gad_le_Nin
  · refine ⟨fbit β o F ω true l (.prep q) sG trG r' q, ⟨hloc _, hreg _, fun q' hq' =>
      ⟨fun h => absurd h (by simp [fresh]), fun _ hk => ?_⟩⟩, fun hΦ => ?_⟩
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      simp [step, fbit, hk, fresh]
    · have hF0 : ∀ s, F s = 0 := fun s => hF s (by simp [hΦ])
      unfold fbit
      split_ifs with hk
      · rw [show fresh true (Op.prep q) = true from rfl] at hid
        rw [hid hΦ hk]
        simp [hcw, fX1_eq_zero hF0, phT]
      · simp [hcw, fX1_eq_zero hF0, phT]

omit [Fintype L] in
theorem cnot_Nin {l : L} {a c : Q} (h : a ≠ c) :
    Nin Φ F l (.cnot a c h) = nL Φ F l a + nL Φ F l c + nG F l := by
  simp [Nin, Op.supp, add_assoc]

omit [Fintype L] in
theorem good_cnot {l : L} (a c : Q) (h : a ≠ c) {sC : PSt Q L} {sF : PSt (BQ P) (Site P)}
    {tr : Tr5 Q L} {r' : Site P → Bool} (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l')
    (hin : Input o Φ F l (.cnot a c h) sC sF tr) :
    GadOK β o Φ F ω (fresh (β l) (.cnot a c h)) l (.cnot a c h) sC
      (step (β l) l (.cnot a c h) 0 (phT P o ω l) sC) sF
      (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω sF) tr
      (trGad P (β l) o l r' tr (.cnot a c h)) r' := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  rw [hb]
  obtain ⟨wa, wc⟩ := gad_cnot (βf := ftBasis P β o) (F := F) (ω := ω) (l := l) (b := b)
    (fun _ => hb) a c h sF
  set sG := run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω sF
  have ina := hin a (by simp [Op.supp])
  have inc := hin c (by simp [Op.supp])
  set Da := cw o sF tr a + cst5 (sC.v a)
  set Dc := cw o sF tr c + cst5 (sC.v c)
  have hca : cw o sG (trGad P b o l r' tr (.cnot a c h)) a +
      cst5 ((step b l (.cnot a c h) 0 (phT P o ω l) sC).v a) =
      Da + (if b then Dc else 0) + lp o (fX1 F l) := by
    simp only [Da, Dc, cw]
    rw [wa]
    cases b <;> simp [trGad, step, h, lp_add, cst5_add] <;> abel
  have hcc : cw o sG (trGad P b o l r' tr (.cnot a c h)) c +
      cst5 ((step b l (.cnot a c h) 0 (phT P o ω l) sC).v c) =
      Dc + (if b then 0 else Da) + lp o (fX2 F l) := by
    simp only [Da, Dc, cw]
    rw [wc]
    cases b <;> simp [trGad, step, Ne.symm h, lp_add, cst5_add] <;> abel
  have hN := cnot_Nin (Φ := Φ) (F := F) (l := l) h
  refine ⟨fun q hq => ⟨gad_bw_of_notMem l _ hq sF, trGad_est_of_notMem _ _ _ _ _ hq,
    step_v_of_notMem hq⟩, fun l' hl' => by cases b <;> exact hreg0 l' hl', fun q hq =>
    ⟨fun _ => ?_, fun hf => absurd hf (by simp [fresh])⟩⟩
  have g1 := wt_fX1 (F := F) o l
  have g2 := wt_fX2 (F := F) o l
  simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hca]
    refine (wt_add3_le _ _ _).trans ?_
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, wt_zero] <;> omega
  · rw [hcc]
    refine (wt_add3_le _ _ _).trans ?_
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, wt_zero] <;> omega

omit [Fintype L] in
theorem good_wait {l : L} (q : Q) {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : Tr5 Q L}
    {r' : Site P → Bool} (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l')
    (hin : Input o Φ F l (.wait q) sC sF tr) :
    GadOK β o Φ F ω (fresh (β l) (.wait q)) l (.wait q) sC
      (step (β l) l (.wait q) 0 (phT P o ω l) sC) sF
      (run (ftBasis P β o) (gadProg P l (.wait q)) F ω sF) tr
      (trGad P (β l) o l r' tr (.wait q)) r' := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  rw [hb]
  have hw := gad_wait (βf := ftBasis P β o) (F := F) (ω := ω) (l := l) (b := b) (fun _ => hb)
    q sF
  refine ⟨fun q' hq' => ⟨gad_bw_of_notMem l _ hq' sF, trGad_est_of_notMem _ _ _ _ _ hq',
    step_v_of_notMem hq'⟩, fun l' hl' => hreg0 l' hl', fun q' hq' =>
    ⟨fun _ => ?_, fun hf => absurd hf (by simp [fresh])⟩⟩
  simp only [Op.supp, List.mem_singleton] at hq'
  subst hq'
  have e : cw o (run (ftBasis P β o) (gadProg P l (.wait q')) F ω sF)
      (trGad P b o l r' tr (.wait q')) q' + cst5 ((step b l (.wait q') 0 (phT P o ω l) sC).v q') =
      (cw o sF tr q' + cst5 (sC.v q')) + lp o (fX1 F l) := by
    unfold cw
    rw [hw]
    simp [trGad, step, lp_add]
    abel
  rw [e]
  have h1 := hin q' (by simp [Op.supp])
  have h2 := lead_le_Nin (Φ := Φ) (F := F) (l := l) (op := .wait q') (q := q') (by simp [Op.supp])
  have h3 := wt_fX1 (F := F) o l
  have h4 := gad_le_Nin (Φ := Φ) (F := F) (l := l) (op := .wait q')
  unfold Nin at h2 h4 ⊢
  simp only [Op.supp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 h4 ⊢
  exact (wt_add_le _ _).trans (by omega)

theorem good_meas (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : Tr5 Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input o Φ F l (.meas q) sC sF tr)
    (hrG : ∀ p, r' (gs P l p) =
      (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF).r (gs P l p))
    (hid : Φ = ∅ → BitTower.IsLink (skel P) (l, q) →
      maj5 (outW β o F ω (fresh (β l) (Op.meas q)) l (.meas q)
        (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF)
        (trGad P (β l) o l r' tr (.meas q)) r' q) =
      if fresh (β l) (Op.meas q) then
        cw o (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF)
          (trGad P (β l) o l r' tr (.meas q)) q 0
      else maj5 (cw o (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF)
          (trGad P (β l) o l r' tr (.meas q)) q)) :
    ∃ w, GadOK β o Φ F ω (fresh (β l) (.meas q)) l (.meas q) sC (step (β l) l (.meas q) 0 w sC)
      sF (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF) tr
      (trGad P (β l) o l r' tr (.meas q)) r' ∧
      (Φ = ∅ → w = phT P o ω l ∧ ValidGad o (β l) l r' tr (.meas q)) := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  rw [hb] at hid ⊢
  obtain ⟨hd, hm⟩ := gad_meas (βf := ftBasis P β o) (F := F) (ω := ω) (l := l) (b := b)
    (fun _ => hb) q sF
  set sG := run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF
  have inq := hin q (by simp [Op.supp])
  have hNq : nL Φ F l q + nG F l = Nin Φ F l (.meas q) := by simp [Nin, Op.supp]
  have hloc : ∀ w, ∀ q', q' ∉ (Op.meas q).supp → bw sG q' = bw sF q' ∧
      (trGad P b o l r' tr (.meas q)).est q' = tr.est q' ∧
      (step b l (.meas q) 0 w sC).v q' = sC.v q' := fun w q' hq' =>
    ⟨gad_bw_of_notMem l _ hq' sF, trGad_est_of_notMem _ _ _ _ _ hq', step_v_of_notMem hq'⟩
  have g1 := wt_fX1 (F := F) o l
  cases b
  · -- a `Z` measurement: the decoded record is the bit of the data
    have hmr : mRec P o l r' = lp o (bw sF q) + lp o (fR F l) := by
      rw [← lp_add, ← hm rfl]
      exact congrArg (lp o) (funext hrG)
    have hb2 := budget0 hF hl (Op.meas q).supp_nodup (Φ := Φ) (F := F)
    simp only [Op.supp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hb2
    have hreg : (trGad P false o l r' tr (.meas q)).reg l = sC.v q := by
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, Function.update_self, hmr]
      refine maj5_of_wt _ _ ?_
      have e : lp o (bw sF q) + lp o (fR F l) + tr.est q + cst5 (sC.v q) =
          (cw o sF tr q + cst5 (sC.v q)) + lp o (fR F l) := by
        unfold cw
        abel
      rw [e]
      exact (wt_add_le _ _).trans (by have := wt_fR (F := F) o l; omega)
    refine ⟨phT P o ω l, ⟨hloc _, fun l' hl' => ?_, fun q' hq' => ⟨fun _ => ?_,
      fun hf => absurd hf (by simp [fresh])⟩⟩, fun hΦ => ⟨rfl, fun q' hq' _ => ?_⟩⟩
    · by_cases hll : l' = l
      · subst hll
        rw [hreg]
        simp [step]
      · rw [trGad_reg_ne _ _ _ _ _ _ hll, ← hreg0 l' hl']
        simp [step, hll]
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      have e : cw o sG (trGad P false o l r' tr (.meas q')) q' +
          cst5 ((step false l (.meas q') 0 (phT P o ω l) sC).v q') =
          (cw o sF tr q' + cst5 (sC.v q')) + lp o (fX1 F l) := by
        unfold cw
        rw [hd]
        simp [trGad, step, lp_add]
        abel
      rw [e, ← hNq]
      exact (wt_add_le _ _).trans (by omega)
    · cases hq'
      have hF0 : ∀ s, F s = 0 := fun s => hF s (by simp [hΦ])
      refine ⟨sC.v q, ?_⟩
      rw [hmr, fR_eq_zero hF0, lp_zero, add_zero]
      exact input_zero hΦ hin (by simp [Op.supp])
  · -- an `X` measurement: the data receives a fresh logical bit
    set trG := trGad P true o l r' tr (.meas q)
    have htr : trG = tr := rfl
    refine ⟨fbit β o F ω true l (.meas q) sG trG r' q + sC.v q, ⟨hloc _, fun l' hl' => ?_,
      fun q' hq' => ⟨fun h => absurd h (by simp [fresh]), fun _ hk => ?_⟩⟩,
      fun hΦ => ⟨?_, fun _ _ h => absurd h (by simp)⟩⟩
    · rw [htr, ← hreg0 l' hl']
      rfl
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      simp only [step, ↓reduceIte, Function.update_self]
      rw [fresh_meas_step]
      simp [fbit, hk, fresh]
    · have hF0 : ∀ s, F s = 0 := fun s => hF s (by simp [hΦ])
      have hcw : cw o sG trG q 0 = sC.v q + phT P o ω l := by
        have hx := input_zero (q := q) hΦ hin (by simp [Op.supp])
        unfold cw at hx ⊢
        rw [hd, htr]
        simp only [↓reduceIte, fX1_eq_zero hF0, add_zero, lp_add]
        rw [add_right_comm, hx]
        rfl
      unfold fbit
      split_ifs with hk
      · rw [show fresh true (Op.meas q) = true from rfl] at hid
        rw [hid hΦ hk, hcw]
        cases sC.v q <;> cases phT P o ω l <;> rfl
      · rw [hcw]
        cases sC.v q <;> cases phT P o ω l <;> rfl

end Gad

/-! ### One step of Lemma 14.5 -/

section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF} {ω : Site P → Bool}

omit [Fintype L] in
variable (β o) in
/-- **The records of the block of a location are valid** relative to the decoder state `C`
before it. -/
abbrev ValidBlock (x : L × Op Q) (ρ : Site P → Bool) (C : Tr5 Q L) : Prop :=
  ValidGad o (β x.1) x.1 ρ C x.2 ∧ ∀ q ∈ x.2.supp, ∀ hk,
    ValidEC o (fresh (β x.1) x.2) ⟨(x.1, q), hk⟩ ρ ((trGad P (β x.1) o x.1 ρ C x.2).est q)

omit [Fintype L] in
theorem mem_block_gs (x : L × Op Q) (p : Pos) : gs P x.1 p ∈ (blockProg P x).map Prod.fst := by
  rw [blockProg_fst, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩)

/-- **One step of Lemma 14.5 for `t = 2`** (with Theorem 14.1 for a good exRec): the invariant
is kept through a location of `C` and its block in `FT(C)`; a good location is ideal in `C` (with
the fresh bit `w` of its tape), a bad one gets the outputs decoded from `FT(C)` as its fault;
without faults the tape is `phT` and the records are valid. -/
theorem inv_step (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L} {sF : PSt (BQ P) (Site P)}
    {tr : Tr5 Q L} {r' : Site P → Bool} (hinv : Inv hP β o Φ F ((l, op) :: rest) sC sF tr)
    (hrB : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
      r' s = (run (ftBasis P β o) (blockProg P (l, op)) F ω sF).r s) :
    ∃ f : PF, ∃ w : Bool, (l ∉ badS hP Φ → f = 0) ∧
      (Φ = ∅ → w = phT P o ω l ∧ ValidBlock β o (l, op) r' tr) ∧
      Inv hP β o Φ F rest (step (β l) l op f w sC)
        (run (ftBasis P β o) (blockProg P (l, op)) F ω sF) (trStep P β o r' tr (l, op)) := by
  set sG := run (ftBasis P β o) (gadProg P l op) F ω sF
  set trG := trGad P (β l) o l r' tr op
  have hblk : run (ftBasis P β o) (blockProg P (l, op)) F ω sF =
      run (ftBasis P β o) (ecsOf P l op.supp) F ω sG := by
    rw [blockProg, run_append]
  have htr : trStep P β o r' tr (l, op) = trEcs P (fresh (β l) op) o l r' trG op.supp := rfl
  rw [hblk, htr]
  rw [hblk] at hrB
  have hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e) := by
    intro k e hk hq
    refine hrB _ ?_
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq e)
  obtain ⟨-, -, E3, -⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) (fresh (β l) op) l op.supp
    op.supp_nodup sG trG r' hr
  have hrG : ∀ p, r' (gs P l p) = sG.r (gs P l p) := by
    intro p
    rw [hrB _ (mem_block_gs (l, op) p)]
    exact E3 _ fun k e _ _ => (DagExRec.Site.ec_ne_gad _ _ _ _).symm
  have hreg0 := hinv.1
  by_cases hl : l ∈ badS hP Φ
  · -- a bad location: `C` gets the decoded outputs as its fault
    obtain ⟨f, hf1, hf2⟩ := exists_fault (β l) l op (phT P o ω l) sC
      (fun q => maj5 (outW β o F ω (fresh (β l) op) l op sG trG r' q)) (trG.reg l)
    refine ⟨f, phT P o ω l, fun h => absurd hl h, fun hΦ => ?_, ?_⟩
    · subst hΦ
      rw [badS_empty] at hl
      exact absurd hl (Finset.notMem_empty l)
    refine finish_bad hF hpre (fresh (β l) op) hinv (fun q hq => ⟨gad_bw_of_notMem l op hq sF,
      trGad_est_of_notMem _ _ _ _ _ hq, step_v_of_notMem hq⟩) (fun l' hl' => ?_)
      (fun q hq _ => hf1 q hq) hr
    by_cases hll : l' = l
    · subst hll
      by_cases hm : ∃ q, op = .meas q ∧ β l' = false
      · obtain ⟨q, hq, hb⟩ := hm
        exact hf2 q hq hb
      · have hm' : ∀ q, op = .meas q → β l' = true := fun q hq => by
          by_contra hb
          exact hm ⟨q, hq, by simpa using hb⟩
        rw [step_r_self _ _ _ _ _ _ hm', trGad_reg_self _ _ _ _ _ _ hm', hreg0 l' hl']
    · rw [step_r_of_ne hll, trGad_reg_ne _ _ _ _ _ _ hll, hreg0 l' hl']
  · -- a good location: `C` is ideal
    have hin : Input o Φ F l op sC sF tr := fun q hq => by
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some l := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq]
      exact hinv.2 q l hfu hl
    have hid : Φ = ∅ → ∀ q ∈ op.supp, BitTower.IsLink (skel P) (l, q) →
        maj5 (outW β o F ω (fresh (β l) op) l op sG trG r' q) =
          if fresh (β l) op then cw o sG trG q 0 else maj5 (cw o sG trG q) :=
      fun hΦ q hq hk => ideal_out hF hΦ (fresh (β l) op) l op hr hq hk
    have fin := fun {sC' : PSt Q L}
        (hg : GadOK β o Φ F ω (fresh (β l) op) l op sC sC' sF sG tr trG r') =>
      finish_good (ω := ω) hF hpre hl (fresh (β l) op) hinv hg.1 hg.2.1 hg.2.2 hr
    cases op with
    | prep q =>
      obtain ⟨w, hg, hw⟩ := good_prep (o := o) (Φ := Φ) (ω := ω) (r' := r') q hreg0 hF
        fun hΦ hk => hid hΦ q (by simp [Op.supp]) hk
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hΦ => ⟨hw hΦ, fun _ h => (by cases h), h2 hΦ⟩, h1⟩
    | cnot a c h =>
      obtain ⟨h1, h2⟩ := fin (good_cnot (o := o) (ω := ω) (r' := r') a c h hreg0 hin)
      exact ⟨0, phT P o ω l, fun _ => rfl, fun hΦ => ⟨rfl, fun _ h => (by cases h), h2 hΦ⟩, h1⟩
    | meas q =>
      obtain ⟨w, hg, hw⟩ := good_meas (o := o) hF hl q hreg0 hin hrG
        fun hΦ hk => hid hΦ q (by simp [Op.supp]) hk
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hΦ => ⟨(hw hΦ).1, (hw hΦ).2, h2 hΦ⟩, h1⟩
    | wait q =>
      obtain ⟨h1, h2⟩ := fin (good_wait (o := o) (ω := ω) (r' := r') q hreg0 hin)
      exact ⟨0, phT P o ω l, fun _ => rfl, fun hΦ => ⟨rfl, fun _ h => (by cases h), h2 hΦ⟩, h1⟩

end Step

/-! ### The decoder is additive along valid records -/

section Frame

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}
  {o : Bool}

/-- The decoders of `φ + ρ` (`A`), `φ` (`B`) and `ρ` (`C`) are related additively. -/
def TrRel (A B C : Tr5 Q L) : Prop :=
  A.est = B.est + C.est ∧ A.reg = B.reg + C.reg

theorem mRec_add (l : L) (φ ρ : Site P → Bool) :
    mRec P o l (φ + ρ) = mRec P o l φ + mRec P o l ρ :=
  lp_add o _ _

theorem eSyn_add (k : Lnk P) (i : ℕ) (φ ρ : Site P → Bool) :
    eSyn P o k i (φ + ρ) = eSyn P o k i φ + eSyn P o k i ρ :=
  rSyn_add o (rd i) (fun e => φ (es P k e)) (fun e => ρ (es P k e))

theorem trGad_rel (b : Bool) (l : L) (op : Op Q) (φ ρ : Site P → Bool) {A B C : Tr5 Q L}
    (hv : ValidGad o b l ρ C op) (h : TrRel A B C) :
    TrRel (trGad P b o l (φ + ρ) A op) (trGad P b o l φ B op) (trGad P b o l ρ C op) := by
  obtain ⟨h1, h2⟩ := h
  cases op with
  | prep q =>
    refine ⟨?_, h2⟩
    simp only [trGad, h1]
    funext q'
    by_cases hq : q' = q <;> simp [hq]
  | cnot a c hac =>
    cases b
    · refine ⟨?_, h2⟩
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1]
      funext q'
      by_cases hq : q' = c
      · simp only [hq, Function.update_self, Pi.add_apply]
        abel
      · simp [hq]
    · refine ⟨?_, h2⟩
      simp only [trGad, ↓reduceIte, h1]
      funext q'
      by_cases hq : q' = a
      · simp only [hq, Function.update_self, Pi.add_apply]
        abel
      · simp [hq]
  | meas q =>
    cases b
    · obtain ⟨c, hc⟩ := hv q rfl rfl
      refine ⟨by simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1], ?_⟩
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, mRec_add, h1, h2]
      funext l'
      by_cases hl : l' = l
      · subst hl
        simp only [Function.update_self, Pi.add_apply]
        have e : mRec P o l' φ + mRec P o l' ρ + (B.est q + C.est q) =
            (mRec P o l' φ + B.est q) + (mRec P o l' ρ + C.est q) := by abel
        rw [e, hc, maj5_add_cst5, maj5_cst5]
      · simp [hl]
    · exact ⟨h1, h2⟩
  | wait q => cases b <;> exact ⟨h1, h2⟩

theorem trEC_rel (anch : Bool) (k : Lnk P) (φ ρ : Site P → Bool) {A B C : Tr5 Q L}
    (hv : ValidEC o anch k ρ (C.est k.val.2)) (hr : TrRel A B C) :
    TrRel (trEC P anch o k (φ + ρ) A) (trEC P anch o k φ B) (trEC P anch o k ρ C) := by
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨v0, v1⟩ := hv
  have hA : pick (fun i => eSyn P o k i (φ + ρ) + synW5 (A.est k.val.2)) =
      pick (fun i => eSyn P o k i φ + synW5 (B.est k.val.2)) +
        (eSyn P o k 0 ρ + synW5 (C.est k.val.2)) := by
    rw [← pick_add_const]
    unfold pick
    refine pickAux_congr _ _ (fun i hi => ?_) 7 0 le_rfl
    rw [eSyn_add, h1, Pi.add_apply, synW5_add, ← v0 i hi]
    abel
  have hC : pick (fun i => eSyn P o k i ρ + synW5 (C.est k.val.2)) =
      eSyn P o k 0 ρ + synW5 (C.est k.val.2) := by
    rw [show pick (fun i => eSyn P o k i ρ + synW5 (C.est k.val.2)) =
      pick (fun _ => eSyn P o k 0 ρ + synW5 (C.est k.val.2)) from
      pickAux_congr _ _ v0 7 0 le_rfl, pick_const]
  refine ⟨?_, h2⟩
  simp only [trEC]
  rw [hA, hC, h1]
  funext q'
  by_cases hq : q' = k.val.2
  · rw [hq]
    simp only [Function.update_self, Pi.add_apply]
    cases anch
    · rw [v1 rfl, add_zero]
      simp only [cor, Bool.false_eq_true, ↓reduceIte, corr5_zero, add_zero]
      abel
    · simp only [cor, ↓reduceIte, corrA_add]
      abel
  · simp [Function.update_of_ne hq]

theorem trEcs_rel (anch : Bool) (l : L) (φ ρ : Site P → Bool) :
    ∀ (qs : List Q), qs.Nodup → ∀ {A B C : Tr5 Q L},
      (∀ q ∈ qs, ∀ hk, ValidEC o anch ⟨(l, q), hk⟩ ρ (C.est q)) → TrRel A B C →
      TrRel (trEcs P anch o l (φ + ρ) A qs) (trEcs P anch o l φ B qs)
        (trEcs P anch o l ρ C qs)
  | [], _, _, _, _, _, hr => hr
  | q :: qs, hnd, A, B, C, hv, hr => by
    rw [List.nodup_cons] at hnd
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · have e : ∀ (r : Site P → Bool) (X : Tr5 Q L), trEcs P anch o l r X (q :: qs) =
          trEcs P anch o l r (trEC P anch o ⟨(l, q), hk⟩ r X) qs := fun r X => by
        simp only [trEcs, List.foldl_cons, dite_eq_left hk]
      rw [e, e, e]
      refine trEcs_rel anch l φ ρ qs hnd.2 (fun q' hq' hk' => ?_)
        (trEC_rel anch _ φ ρ (hv q List.mem_cons_self hk) hr)
      have hne : q' ≠ q := fun h => hnd.1 (h ▸ hq')
      have hc : (trEC P anch o ⟨(l, q), hk⟩ ρ C).est q' = C.est q' := by
        simp [trEC, Function.update_of_ne hne]
      rw [hc]
      exact hv q' (List.mem_cons_of_mem _ hq') hk'
    · have e : ∀ (r : Site P → Bool) (X : Tr5 Q L), trEcs P anch o l r X (q :: qs) =
          trEcs P anch o l r X qs := fun r X => by
        simp only [trEcs, List.foldl_cons, dite_eq_right hk]
      rw [e, e, e]
      exact trEcs_rel anch l φ ρ qs hnd.2
        (fun q' hq' hk' => hv q' (List.mem_cons_of_mem _ hq') hk') hr

/-- **The decoder is additive along valid records**: on `φ + ρ`, with `ρ` the records of an ideal
run (valid relative to the decoder states of `ρ`), it decodes the sum of the decoded records,
although the anchored EC gadgets move the frames of the ideal run. -/
theorem track_add (φ ρ : Site P → Bool)
    (hv : AllV (fun C x => ValidBlock β o x ρ C) (trStep P β o ρ) P ⟨0, 0⟩) :
    (track P β o (φ + ρ)).reg = (track P β o φ).reg + (track P β o ρ).reg := by
  have key : ∀ (xs : List (L × Op Q)) {A B C : Tr5 Q L}, TrRel A B C →
      AllV (fun C x => ValidBlock β o x ρ C) (trStep P β o ρ) xs C →
      TrRel (xs.foldl (trStep P β o (φ + ρ)) A) (xs.foldl (trStep P β o φ) B)
        (xs.foldl (trStep P β o ρ) C) := by
    intro xs
    induction xs with
    | nil => exact fun h _ => h
    | cons x xs ih =>
      intro A B C hr hx
      simp only [List.foldl_cons]
      obtain ⟨⟨hg, he⟩, hrest⟩ := hx
      exact ih (trEcs_rel _ x.1 φ ρ x.2.supp x.2.supp_nodup he (trGad_rel _ _ _ φ ρ hg hr))
        hrest
  exact (key P ⟨by funext q; simp, by funext l; simp⟩ hv).2

/-- The decoder of the X picture reads only the records of the `Z` measurements of `FT(C)`. -/
theorem track_congr {r r' : Site P → Bool} (h : ∀ s, ftBasis P β o s = false → r s = r' s) :
    track P β o r = track P β o r' := by
  have hm : ∀ l, β l = false → mRec P o l r = mRec P o l r' := fun l hb =>
    congrArg (lp o) (funext fun p => h _ hb)
  have he : ∀ k i, eSyn P o k i r = eSyn P o k i r' := fun k i => by
    have hh : ∀ k' m, r (es P k ((rd i, o, k', m), 3)) = r' (es P k ((rd i, o, k', m), 3)) :=
      fun k' m => h _ (by change ecBasisL o _ = false; simp [ecBasisL])
    funext k'
    simp only [eSyn, rSyn, hh]
  have hec : ∀ anch k tr', trEC P anch o k r tr' = trEC P anch o k r' tr' := fun anch k tr' => by
    unfold trEC
    simp only [he]
  have step_eq : ∀ (tr : Tr5 Q L) (x : L × Op Q), trStep P β o r tr x = trStep P β o r' tr x := by
    rintro tr ⟨l, op⟩
    have hgad : trGad P (β l) o l r tr op = trGad P (β l) o l r' tr op := by
      cases op with
      | meas q =>
        cases hb : β l
        · simp only [trGad, Bool.false_eq_true, ↓reduceIte, hm l hb]
        · rfl
      | _ => rfl
    simp only [trStep, trEcs, hgad, hec]
  unfold track
  rw [show trStep P β o r = trStep P β o r' from funext fun tr => funext fun x => step_eq tr x]

end Frame

/-! ### One picture, then the circuit -/

section Pic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

theorem inv_init (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) (Φ : Finset (Site P))
    (F : Site P → PF) : Inv hP β o Φ F P 0 0 ⟨0, 0⟩ := by
  refine ⟨fun _ _ => rfl, fun q j _ _ => ?_⟩
  have h0 : cw o (0 : PSt (BQ P) (Site P)) (⟨0, 0⟩ : Tr5 Q L) q + cst5 ((0 : PSt Q L).v q) = 0 := by
    unfold cw
    rw [show bw (0 : PSt (BQ P) (Site P)) q = 0 from rfl, lp_zero]
    rfl
  rw [h0, wt_zero]
  exact Nat.zero_le _

omit [Fintype L] in
theorem blk_disj (x y : L × Op Q) (hne : x.1 ≠ y.1) (s : Site P)
    (hs : s ∈ (blockProg P x).map Prod.fst) : s ∉ (blockProg P y).map Prod.fst :=
  fun hs' => hne ((owner_of_mem_block hs).symm.trans (owner_of_mem_block hs'))

/-- **Lemma 14.5 along the circuit** (X picture, `t = 2`): the run of `C` with faults at bad
locations only (and the tape `τ`) has the decoded record of `FT(C)` as its record; without faults
(`Φ = ∅`) the tape is `phT` and the records are valid along the decoder. -/
theorem exists_run (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    {Φ : Finset (Site P)} {F : Site P → PF} (ω : Site P → Bool) (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ badS hP Φ → G l = 0) ∧
      (∀ l, β l = false → (run β P G τ 0).r l =
        (track P β o (run (ftBasis P β o) (ftProg P) F ω 0).r).reg l) ∧
      (Φ = ∅ → (∀ x ∈ P, τ x.1 = phT P o ω x.1) ∧
        AllV (fun C x => ValidBlock β o x (run (ftBasis P β o) (ftProg P) F ω 0).r C)
          (trStep P β o (run (ftBasis P β o) (ftProg P) F ω 0).r) P ⟨0, 0⟩) := by
  set r' := (run (ftBasis P β o) (ftProg P) F ω 0).r
  exact exists_run_gen hP β (blockProg P) (ftBasis P β o) F ω r' (Inv hP β o Φ F)
    (trStep P β o r') (badS hP Φ) (phT P o ω) (fun C x => ValidBlock β o x r' C) (Φ = ∅)
    (fun sC tr => ∀ l, β l = false → sC.r l = tr.reg l)
    (fun hpre hinv hrB => inv_step hF hpre hinv hrB)
    (fun _ _ _ hinv => hinv.1) (fun x y _ _ hne s hs => blk_disj x y hne s hs) P [] rfl 0 0
    ⟨0, 0⟩ (inv_init hP β o Φ F) (fun _ => rfl)

omit [Fintype L] in
variable (P) in
/-- The fresh logical bits of one orientation, an additive map of the tape of `FT(C)`. -/
def phHom (o : Bool) : (Site P → Bool) →+ (L → Bool) where
  toFun ω := phT P o ω
  map_zero' := by
    funext l
    simp only [phT, Pi.zero_apply]
    rw [show ωG (0 : Site P → Bool) l = 0 from rfl, lp_zero]
    rfl
  map_add' a b := by
    funext l
    simp only [phT, Pi.add_apply]
    rw [show ωG (a + b) l = ωG a l + ωG b l from rfl, lp_add]
    rfl

/-- **Lemma 14.5 and the frame decomposition in one picture**: the decoded record of `FT(C)` (X
picture), for the faults `F` confined to `Φ` and every tape `ω`, is the record of `C` with faults
`G` at the bad locations and the tape `phHom ω + h`, where `G` and `h` depend on the faults
only. -/
theorem sim_pic (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) {Φ : Finset (Site P)}
    {F : Site P → PF} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : L → PF) (h : L → Bool), (∀ l, l ∉ badS hP Φ → G l = 0) ∧
      ∀ (ω : Site P → Bool) (l : L), β l = false →
        (track P β o (run (ftBasis P β o) (ftProg P) F ω 0).r).reg l =
          (run β P G (phHom P o ω + h) 0).r l := by
  obtain ⟨G, τ0, hG, hrun0, -⟩ := exists_run hP β o 0 hF
  refine ⟨G, τ0, hG, fun ω l hl => ?_⟩
  obtain ⟨G0, τ1, hG0, hrun1, hid⟩ := exists_run hP β o (Φ := ∅) (F := 0) ω fun _ _ => rfl
  have hGz : ∀ l, G0 l = 0 := fun l => hG0 l (by rw [badS_empty]; exact Finset.notMem_empty l)
  obtain ⟨hτ, hval⟩ := hid rfl
  have hsplit : (run (ftBasis P β o) (ftProg P) F ω 0).r =
      (run (ftBasis P β o) (ftProg P) F 0 0).r + (run (ftBasis P β o) (ftProg P) 0 ω 0).r := by
    have := run_add (ftBasis P β o) (ftProg P) F 0 0 ω (0 : PSt (BQ P) (Site P)) 0
    simp only [add_zero, zero_add, pst_zero_add_zero] at this
    rw [this]
    rfl
  rw [hsplit, track_add _ _ hval, Pi.add_apply]
  have e0 : (track P β o (run (ftBasis P β o) (ftProg P) F 0 0).r).reg l =
      (run β P G τ0 0).r l := (hrun0 l hl).symm
  have e1 : (track P β o (run (ftBasis P β o) (ftProg P) 0 ω 0).r).reg l =
      (run β P 0 (phHom P o ω) 0).r l :=
    (hrun1 l hl).symm.trans (congrArg (fun s : PSt Q L => s.r l)
      (run_congr (β := β) (β' := β) (P := P) (F := G0) (F' := 0) (ω := τ1) (ω' := phHom P o ω)
        (fun x hx => ⟨rfl, hGz x.1, hτ x hx⟩) 0))
  rw [e0, e1]
  have := run_add β P G 0 τ0 (phHom P o ω) (0 : PSt Q L) 0
  simp only [add_zero, pst_zero_add_zero] at this
  rw [add_comm (phHom P o ω), this]
  rfl

omit [Fintype L] in
variable (P) in
/-- **The coupling of the tapes**: the fresh logical bit of the gadget of every location, in the
orientation of the picture that reads it. -/
def piHom (β : L → Bool) (o : Bool) : (Site P → Bool) →+ (L → Bool) where
  toFun ω l := if β l then phHom P o ω l else phHom P (!o) ω l
  map_zero' := by
    funext l
    simp
  map_add' a b := by
    funext l
    simp only [map_add, Pi.add_apply]
    split_ifs <;> rfl

omit [Fintype L] in
theorem piHom_surjective (β : L → Bool) (o : Bool) : Function.Surjective (piHom P β o) := by
  intro τ
  set oo : L → Bool := fun l => if β l then o else !o
  refine ⟨fun s => decide (s = gs P (owner P s) (cell (oo (owner P s)) 0 0)) && τ (owner P s),
    ?_⟩
  have key : ∀ l o', o' = oo l → phT P o' (fun s => decide (s = gs P (owner P s)
      (cell (oo (owner P s)) 0 0)) && τ (owner P s)) l = τ l := by
    intro l o' ho'
    subst ho'
    unfold phT lp ωG
    have hown : ∀ p, owner P (gs P l p) = l := fun _ => rfl
    simp only [hown]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp
    · intro m _ hm
      have hne : gs P l (cell (oo l) 0 m) ≠ gs P l (cell (oo l) 0 0) := fun he =>
        hm (cell_injective _ 0 (gs_injective P l he))
      simp only [hne, decide_false, Bool.false_and]
      rfl
    · simp
  funext l
  change (if β l then phT P o _ l else phT P (!o) _ l) = τ l
  split_ifs with hb
  · exact key l o (by simp [oo, hb])
  · exact key l (!o) (by simp [oo, hb])

end Pic

section Circ

variable {Out : Type}

theorem ft_readout (o : Bool) (C : Circuit Out) (r : (ft o C).L → Bool) :
    (ft o C).readout r = C.readout fun l =>
      if C.basis l then (track C.prog (fun l => !C.basis l) (!o) r).reg l
      else (track C.prog C.basis o r).reg l := rfl

/-- **The outcome of `FT(C)`**: the readout of `C` on the record decoded from the X picture (for
the `Z` measurements) and from the Z picture, which is the X picture of the opposite orientation
(for the `X` measurements). -/
theorem ft_outcome (o : Bool) (C : Circuit Out) (F : (ft o C).L → Fault)
    (ω : (ft o C).L → Bool) : (ft o C).outcome F ω = C.readout fun l =>
      if C.basis l then (track C.prog (fun l => !C.basis l) (!o)
        (run (ftBasis C.prog (fun l => !C.basis l) (!o)) (ftProg C.prog) (fun s => (F s).2) ω
          0).r).reg l
      else (track C.prog C.basis o (run (ftBasis C.prog C.basis o) (ftProg C.prog)
        (fun s => (F s).1) ω 0).r).reg l := by
  have hdual : (fun s => !(ft o C).basis s) = ftBasis C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (ftBasis_dual C.prog C.basis o s).symm
  have hz : (ft o C).zRun F ω = run (ftBasis C.prog (fun l => !C.basis l) (!o))
      (ftProg C.prog) (fun s => (F s).2) ω 0 := by
    rw [Circuit.zRun, hdual]
    rfl
  have hx : (ft o C).xRun F ω = run (ftBasis C.prog C.basis o) (ftProg C.prog)
      (fun s => (F s).1) ω 0 := rfl
  have tz : track C.prog (fun l => !C.basis l) (!o) ((ft o C).record F ω) =
      track C.prog (fun l => !C.basis l) (!o) (run (ftBasis C.prog (fun l => !C.basis l) (!o))
        (ftProg C.prog) (fun s => (F s).2) ω 0).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = true := by
      rw [ftBasis_dual] at hs
      have h2 : ftBasis C.prog C.basis o s = true := by simpa using hs
      exact h2
    simp only [Circuit.record, hb, ↓reduceIte, hz]
  have tx : track C.prog C.basis o ((ft o C).record F ω) = track C.prog C.basis o
      (run (ftBasis C.prog C.basis o) (ftProg C.prog) (fun s => (F s).1) ω 0).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = false := hs
    simp only [Circuit.record, hb, Bool.false_eq_true, ↓reduceIte, hx]
  rw [Circuit.outcome, ft_readout, tz, tx]

/-- **Lemma 14.5 for CSS circuits and a distance-5 code** (both pictures, with the frame
decomposition): for every fault path `Φ` of `FT(C)` and Pauli faults `F` confined to it, there
are Pauli faults `G` of `C` confined to the bad locations (Procedure 14.1, Definition 14.4,
`t = 2`) and a tape shift `h` such that for every random tape `ω` of `FT(C)` the outcome of
`FT(C)` is the outcome of `C` with the faults `G` and the tape `piHom ω + h`. -/
theorem exists_sim (o : Bool) (C : Circuit Out) {Φ : Finset (ft o C).L}
    {F : (ft o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup Φ → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω, (ft o C).outcome F ω = C.outcome G (piHom C.prog C.basis o ω + h) := by
  obtain ⟨Gx, hx, cx, ex⟩ := sim_pic C.nodup C.basis o (Φ := Φ) (F := fun s => (F s).1)
    fun s hs => by rw [hF s hs]; rfl
  obtain ⟨Gz, hz, cz, ez⟩ := sim_pic C.nodup (fun l => !C.basis l) (!o) (Φ := Φ)
    (F := fun s => (F s).2) fun s hs => by rw [hF s hs]; rfl
  refine ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then hx l else hz l, fun ω => ?_⟩
  rw [ft_outcome]
  unfold Circuit.outcome
  congr 1
  funext l
  simp only [Circuit.record, Circuit.xRun, Circuit.zRun]
  split_ifs with hb
  · rw [ez ω l (by simp [hb])]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    have : C.basis x.1 = false := by simpa using hx'
    simp [piHom, this]
  · rw [ex ω l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    simp [piHom, hx']

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for CSS circuits and the `[[25, 1, 5]]` code** (Gottesman, Lemma 14.5 and
Theorem 14.6, `t = 2`): `FT(C)` and `C` form a `LevelReduction`, the bad locations being those of
Procedure 14.1 with the criterion of Definition 14.4 and the malignant sets of a location the
triples of locations of its exRec. -/
noncomputable def levelReduction (o : Bool) (C : Circuit Out) :
    LevelReduction (noisy (ft o C)) (noisy C) where
  bad Φ := badS C.nodup Φ
  malignant j :=
    ((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j fun _ => false).powersetCard 3
  sim {Φ} F := by
    obtain ⟨G, hG, h, hout⟩ := exists_sim o C (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((ft o C).outcome F.val)
    have e : (ft o C).outcome F.val = fun ω : Site C.prog → Bool =>
        C.outcome G (piHom C.prog C.basis o ω + h) := funext hout
    rw [e]
    exact (lawOf_comp_add (piHom C.prog C.basis o) (piHom_surjective C.basis o) h
      (C.outcome G)).symm
  exists_disjoint_witness Φ := (wir C.nodup).exists_disjoint_witness_full (t := 2) Φ

/-- Without faults, `FT(C)` has the ideal outcome distribution of `C`. -/
theorem ideal_ft (o : Bool) (C : Circuit Out) : (noisy (ft o C)).ideal = (noisy C).ideal := by
  obtain ⟨G, hG, h, hout⟩ := exists_sim o C (Φ := ∅) (F := 0) fun _ _ => rfl
  have hbad : badS C.nodup (∅ : Finset (ft o C).L) = ∅ := badS_empty C.nodup
  have hG0 : G = 0 := funext fun l => hG l (by rw [hbad]; exact Finset.notMem_empty l)
  change lawOf ((ft o C).outcome 0) = lawOf (C.outcome 0)
  have e : (ft o C).outcome 0 = fun ω : Site C.prog → Bool =>
      C.outcome G (piHom C.prog C.basis o ω + h) := funext hout
  rw [e, ← hG0]
  exact lawOf_comp_add (piHom C.prog C.basis o) (piHom_surjective C.basis o) h (C.outcome G)

end Circ

/-! ### The tower and the threshold theorem with `t = 2` -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The concatenated `[[25, 1, 5]]` tower** (Gottesman, Definition 14.9): `C_0 = C` and
`C_{k+1} = FT(C_k)`. Every level is a CSS circuit. -/
noncomputable def tower (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => ft false (tower C k)

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_zero (C : Circuit Out) : tower C 0 = C := rfl

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_succ (C : Circuit Out) (k : ℕ) : tower C (k + 1) = ft false (tower C k) := rfl

/-- The threshold `p_th = C(A, 3) ^ (-1/2)` of the tower, `A = 5785` (eq. (14.50) with
`t = 2`). -/
noncomputable abbrev towerThreshold : ℝ :=
  thresholdRate ((5785 : ℕ).choose 3) 2

theorem choose_5785 : (5785 : ℕ).choose 3 = 32250287420 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-- **The threshold is above `1 / 179584`** (`179584 ^ 2 ≥ C(5785, 3)`). -/
theorem lt_towerThreshold : (1 / 179584 : ℝ) < towerThreshold := by
  have hc : (0 : ℝ) < ((5785 : ℕ).choose 3 : ℕ) := by rw [choose_5785]; norm_num
  rw [towerThreshold, lt_thresholdRate_iff hc two_ne_zero (by norm_num), choose_5785]
  norm_num

/-- Every level of the tower computes, without faults, the ideal outcome distribution of the
original circuit. -/
theorem noisy_tower_ideal (C : Circuit Out) (l : ℕ) :
    (noisy (tower C l)).ideal = (noisy C).ideal := by
  induction l with
  | zero => rfl
  | succ l ih => rw [tower_succ, ideal_ft, ih]

omit [DecidableEq Out] [Fintype Out] in
/-- **The overhead of the tower**: the level `l` has at most `2905 ^ l` times as many locations as
the original circuit. -/
theorem card_tower_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (tower C l).L ≤ 2905 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (tower C k).L) (fun k => card_ft_le false (tower C k)) l

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for CSS circuits with a distance-5 code, unconditionally** (Gottesman, p. 273,
with eqs. (14.49), (14.50), (14.57), `t = 2`). Let `C` be any CSS circuit with `T` locations and
`0 ≤ p ≤ p_th = C(5785, 3) ^ (-1/2)`. Under every adversarial local stochastic noise of rate at
most `p` (Pauli faults) on the level `l` simulation of `C` with the `[[25, 1, 5]]` Bacon–Shor
code, the outcome distribution is within `T * p_th * (p / p_th) ^ (3 ^ l)` of the ideal outcome
distribution of `C`. Every level is `BS5Tower.levelReduction`. -/
theorem tower_statDist_le (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (3 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (tower C k).L) (A := 5785) (t := 2)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) two_ne_zero
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp l ν hν

/-- **Theorem 10.4 for CSS circuits with a distance-5 code, unconditionally** (Gottesman, p. 173,
`t = 2`): every physical rate below `p_th = C(5785, 3) ^ (-1/2)` is tolerated. -/
theorem tower_toleratesRate (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => noisy (tower C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (tower C k).L) (A := 5785) (t := 2)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) two_ne_zero
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp

/-- **The threshold theorem with a number**: every rate `p < 1 / 179584` is tolerated by the
`[[25, 1, 5]]` tower of any CSS circuit. -/
theorem tower_toleratesRate' (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 179584) :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => noisy (tower C k)) p :=
  tower_toleratesRate C hp0 (hp.trans_lt lt_towerThreshold)

/-- **The Bell circuit under the `[[25, 1, 5]]` tower**: for `p ≤ p_th`, the level `l` simulation
of the Bell circuit outputs `(0, 0)` and `(1, 1)` with probability `1 / 2` each, up to
`5 * p_th * (p / p_th) ^ (3 ^ l)` in statistical distance. -/
theorem bell_tower (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (noisy (tower bell l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤
      5 * (towerThreshold * (p / towerThreshold) ^ (3 ^ l)) := by
  have h := tower_statDist_le bell hp0 hp l ν hν
  rwa [bell_ideal, show Fintype.card bell.L = 5 from rfl, Nat.cast_ofNat] at h

end Tower

end BS5Tower
