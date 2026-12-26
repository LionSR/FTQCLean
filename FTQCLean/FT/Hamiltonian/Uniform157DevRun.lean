/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSLine
import FTQCLean.FT.Tower.QuantumLocalTower
import FTQCLean.FT.Hamiltonian.Uniform157DevRead
/-!
# Lemma 15.7: Lemma 14.5 at every cut of the run

`STower.exists_run_s` runs Lemma 14.5 through the program of `E` and returns classical gauge
faults of `E` whose records are the decoded records. The deviation of Lemma 15.7 needs more of
the same run: the invariants of Lemma 14.5 at every cut of the program (to read the
preparation blocks of the preparations of `E`), the gauge bit of every good measurement (the
decoded word of its measured ancilla in the picture of its sign), and the data blocks at the
end, which no EC gadget follows.

## Main statements

* `QHam.runInv_step`: Lemma 14.5 through one location, with the gauge bit of a good
  measurement named and the data blocks left by their last location decoded.
* `QHam.untouched_of_notMem`: the blocks of later locations leave a data block, its tracked
  frames and its classical bits alone.
* `QHam.exists_runInv`: Lemma 14.5 along the whole run (`QHam.RunInv`).

They are the instances for `E` of statements about any program `P`: `QHam.exists_step_named` and
`QHam.exists_step_at_cut` (one location), `QHam.exists_run_cuts` (the whole run). The gauge bit
of a good measurement is read by `QHam.dec_anc_measX`: with at most one fault in its gadget, the
word its ancilla is left in decodes as the word added to the data. At a bad location the
outputs that no later location uses do not enter the invariants, so the fault of `C` can be
changed to give them the decoded values (`QHam.exists_fault_unused`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5; Section 14.4.2; Lemma 15.7 (L15755).
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

/-! ### The blocks of later locations -/

section Block

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The qubits of the block of a location: the data blocks of its qubits, the ancilla copies of
its gadget and the ancilla copies of the EC gadgets of its outgoing links. -/
theorem supp_blockProg_cases (x : L × Op Q) {y : Site P × Op (FQ P)} (hy : y ∈ blockProg P x)
    {z : FQ P} (hz : z ∈ y.2.supp) :
    (∃ q ∈ x.2.supp, ∃ i, z = (Sum.inl q, i)) ∨ (∃ c i, z = (gb x.1 c, i)) ∨
      ∃ k h c i, z = (eb k h c, i) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rcases QLocal.supp_gadOp x.1 x.2 g hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
    by_cases hl : BitTower.IsLink (skel P) (x.1, q)
    · rw [dite_eq_left hl] at hy
      rcases List.mem_append.mp hy with hy | hy <;>
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
        rcases QLocal.supp_ecOp _ _ _ g hz with ⟨i, h⟩ | ⟨c, i, h⟩
        · exact Or.inl ⟨q, hq, i, h⟩
        · exact Or.inr (Or.inr ⟨_, _, c, i, h⟩)
    · rw [dite_eq_right hl] at hy
      exact absurd hy List.not_mem_nil

/-- The blocks of locations not acting on `q` do not act on the data block of `q`. -/
theorem data_notMem_blocks {B : List (L × Op Q)} {q : Q} (hq : ∀ y ∈ B, q ∉ y.2.supp)
    (i : Fin 7) : ∀ z ∈ B.flatMap (blockProg P), ((Sum.inl q, i) : FQ P) ∉ z.2.supp := by
  intro z hz hm
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  rcases supp_blockProg_cases x hzx hm with ⟨q', hq', j, h⟩ | ⟨c, j, h⟩ | ⟨k, b, c, j, h⟩
  · have h1 : q = q' := Sum.inl_injective (congrArg Prod.fst h)
    exact hq x hx (h1 ▸ hq')
  · exact Sum.inl_ne_inr (congrArg Prod.fst h)
  · exact Sum.inl_ne_inr (congrArg Prod.fst h)

/-- The blocks of locations other than `l` do not act on the ancilla copies of the gadget of
`l`. -/
theorem anc_notMem_blocks {B : List (L × Op Q)} {l : L} (hl : ∀ y ∈ B, y.1 ≠ l) (c : Fin 3)
    (i : Fin 7) : ∀ z ∈ B.flatMap (blockProg P), ((gb l c, i) : FQ P) ∉ z.2.supp := by
  intro z hz hm
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.mp hz
  rcases supp_blockProg_cases x hzx hm with ⟨q', hq', j, h⟩ | ⟨c', j, h⟩ | ⟨k, b, c', j, h⟩
  · exact Sum.inr_ne_inl (congrArg Prod.fst h)
  · have h1 := Sum.inl_injective (Sum.inr_injective (congrArg Prod.fst h))
    exact hl x hx (congrArg Prod.fst h1).symm
  · exact Sum.inl_ne_inr (Sum.inr_injective (congrArg Prod.fst h))

/-- The EC gadgets of `l` do not act on the ancilla copies of the gadget of a location. -/
theorem anc_notMem_ecsOf (l l' : L) (qs : List Q) (c : Fin 3) (i : Fin 7) :
    ∀ z ∈ ecsOf P l' qs, ((gb l c, i) : FQ P) ∉ z.2.supp := by
  intro z hz hm
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hz
  by_cases hl : BitTower.IsLink (skel P) (l', q)
  · rw [dite_eq_left hl] at hy
    rcases List.mem_append.mp hy with hy | hy <;>
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      rcases QLocal.supp_ecOp _ _ _ g hm with ⟨i, h⟩ | ⟨c', i, h⟩
      · exact Sum.inr_ne_inl (congrArg Prod.fst h)
      · exact Sum.inl_ne_inr (Sum.inr_injective (congrArg Prod.fst h))
  · rw [dite_eq_right hl] at hy
    exact absurd hy List.not_mem_nil

/-- The EC trackers of the links of the qubits `qs` change the tracked frames of `qs` only. -/
theorem trEcs_est_of_notMem (o : Bool) (l : L) (r : Site P → Bool) {q : Q} :
    ∀ {qs : List Q} (tr : TrSt Q L), q ∉ qs → (trEcs P o l r tr qs).est q = tr.est q
  | [], _, _ => rfl
  | q₀ :: qs, tr, hq => by
    rw [List.mem_cons, not_or] at hq
    refine (trEcs_est_of_notMem o l r _ hq.2).trans ?_
    beta_reduce
    split_ifs
    · simp only [trEC, trHalf]
      split_ifs <;> simp [Function.update_of_ne hq.1]
    · rfl

/-- The trackers through a location not acting on `q` leave the tracked frames of `q` alone. -/
theorem trStepS_est_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) {x : L × Op Q} {q : Q} (hq : q ∉ x.2.supp) :
    (trStepS P had ph β o rX rZ t x).1.est q = t.1.est q ∧
      (trStepS P had ph β o rX rZ t x).2.est q = t.2.est q := by
  have hc : ∀ (b : L → Bool) (o' : Bool) (r : Site P → Bool) (tr : TrSt Q L),
      (trStep P b o' r tr x).est q = tr.est q := fun b o' r tr =>
    (trEcs_est_of_notMem o' x.1 r _ hq).trans (trGad_est_of_notMem _ _ r tr hq)
  obtain ⟨l, op⟩ := x
  cases op with
  | wait q₀ =>
    have hq' : q ∉ [q₀] := hq
    have hne : q ≠ q₀ := by simpa using hq'
    simp only [trStepS, trStepH]
    split_ifs
    · exact ⟨trEcs_est_of_notMem _ _ _ _ hq', by
        rw [trEcs_est_of_notMem _ _ _ _ hq']; simp [Function.update_of_ne hne]⟩
    · constructor <;> rw [trEcs_est_of_notMem _ _ _ _ hq'] <;> simp [Function.update_of_ne hne]
    · exact ⟨hc β o rX t.1, hc (fun l => !β l) (!o) rZ t.2⟩
  | _ => exact ⟨hc β o rX t.1, hc (fun l => !β l) (!o) rZ t.2⟩

/-- The trackers through locations not acting on `q` leave the tracked frames of `q` alone. -/
theorem trackS_est_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) {q : Q} :
    ∀ {B : List (L × Op Q)} (t : TrSt Q L × TrSt Q L), (∀ y ∈ B, q ∉ y.2.supp) →
      (trackS P had ph β o rX rZ B t).1.est q = t.1.est q ∧
        (trackS P had ph β o rX rZ B t).2.est q = t.2.est q
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: B, t, hq => by
    obtain ⟨h1, h2⟩ := trackS_est_of_notMem had ph β o rX rZ (B := B)
      (trStepS P had ph β o rX rZ t x) fun y hy => hq y (List.mem_cons_of_mem _ hy)
    obtain ⟨h3, h4⟩ := trStepS_est_of_notMem had ph β o rX rZ t (hq x List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

end Block

/-! ### Lemma 14.5 at a good location, with the gauge bit named -/

section Meas

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}
  {o : Bool} {F : Site P → PF}

/-- **The measured ancilla of a measurement**, in the picture where it is an `X` measurement: if
the gadget has at most one fault, the word of the ancilla left by the gadget decodes to the same
bit as its word before the transversal `CNOT`. -/
theorem dec_anc_measX (l : L) (q : Q) (hb : β l = true) (hs : Single F (gs P l))
    (s : PSt (FQ P) (Site P)) :
    dec (fun i => (run (ftBasis P β o) (gadProg P l (.meas q)) F 0 s).v (gb l 0, i)) =
      dec fun i => (run (ftBasis P β o) (pList (gb l) (gb_injective l) (gs P l ∘ Sum.inl)) F 0
        s).v (gb l 0, i) := by
  have hβ : ∀ g, ftBasis P β o (gs P l g) = hBasis true true g := fun g => by
    change hBasis (β l) (β l) g = _
    rw [hb]
  have hd : ∀ c, (Sum.inl q : BN Q L (Lnk P)) ≠ gb l c := fun c he => by simp [gb] at he
  set sP := run (ftBasis P β o) (pList (gb l) (gb_injective l) (gs P l ∘ Sum.inl)) F 0 s
  set A : W7 := fun i => sP.v (gb l 0, i)
  obtain ⟨-, cb, -, -⟩ := run_coupC (β := ftBasis P β o) (F := F) (ω := 0) true (Sum.inl q)
    (gb l) hd (gs P l) (gs_injective l) (fun i => hβ _) sP
  set sC := run (ftBasis P β o) (coupC (Sum.inl q) (gb l) hd (gs P l)) F 0 sP
  obtain ⟨m, -, -, -⟩ := run_tmeas (β := ftBasis P β o) (F := F) (ω := 0) true
    (gb (Q := Q) (Lk := Lnk P) l 0) (fun i => gs P l (Sum.inr (true, i)))
    (fun i i' h => by simpa using gs_injective l h) (fun i => hβ _) sC
  have hs' : run (ftBasis P β o) (gadProg P l (.meas q)) F 0 s =
      run (ftBasis P β o) (coupM (gb l) (gs P l)) F 0 sC := by
    rw [gadProg_meas, hList_eq, run_append, run_append]
  set f : W7 := fun i => (F (gs P l (Sum.inr (true, i)))).1.1
  have hw : (fun i => (run (ftBasis P β o) (gadProg P l (.meas q)) F 0 s).v (gb l 0, i)) =
      A + (fN (gs P l) F + f) := by
    funext i
    rw [hs']
    refine (m i).trans ?_
    rw [cb i]
    simp only [↓reduceIte, Pi.zero_apply, Pi.add_apply, A, f, add_zero, add_assoc]
  rw [hw]
  obtain ⟨g₀, hg⟩ := hs
  rcases g₀ with p₀ | ⟨b, i₀⟩
  · have e : fN (gs P l) F + f = 0 := vec_eq_zero _ fun i => by
      simp [fN, f, hg (Sum.inr (false, i)) (by simp), hg (Sum.inr (true, i)) (by simp)]
    rw [e, add_zero]
  · have hA : Exact A (pVal (gs P l ∘ Sum.inl) 0) :=
      pplus_run_clean (gb l) (gb_injective l) _ ((gs_injective l).comp Sum.inl_injective)
        (fun p => hβ _) (fun p => hg _ (by simp)) s
    have e := vec_eq_sing (fN (gs P l) F + f) i₀ fun i hi => by
      simp [fN, f, hg (Sum.inr (false, i)) (by simp [hi]), hg (Sum.inr (true, i)) (by simp [hi])]
    rw [e, hA.near_add_sing, hA.near]

end Meas

section GoodStep

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF}

/-- **One step of Lemma 14.5 at a good location in one picture**, with the fresh bit named at a
measurement that is an `X` measurement in this picture (the decoded word of the measured ancilla),
and with the decoded data blocks of the qubits without outgoing link. -/
theorem good_step_named (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ badX hP Φ) {sC : PSt Q L}
    {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L} {r' : Site P → Bool}
    (hinv : Inv hP β Φ F ((l, op) :: rest) sC sF tr)
    (hrB : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
      r' s = (run (ftBasis P β o) (blockProg P (l, op)) F 0 sF).r s) :
    ∃ w : Bool,
      (∀ q, op = .meas q → β l = true → w = dec fun i =>
        (run (ftBasis P β o) (blockProg P (l, op)) F 0 sF).v (gb l 0, i)) ∧
      Inv hP β Φ F rest (step (β l) l op 0 w sC) (run (ftBasis P β o) (blockProg P (l, op)) F 0 sF)
        (trStep P β o r' tr (l, op)) ∧
      ∀ q ∈ op.supp, ¬BitTower.IsLink (skel P) (l, q) →
        dec (CSSTower.bw (run (ftBasis P β o) (blockProg P (l, op)) F 0 sF) q +
          (trStep P β o r' tr (l, op)).est q) = (step (β l) l op 0 w sC).v q := by
  set sG := run (ftBasis P β o) (gadProg P l op) F 0 sF
  set trG := trGad P (β l) l r' tr op
  have hblk : run (ftBasis P β o) (blockProg P (l, op)) F 0 sF =
      run (ftBasis P β o) (ecsOf P l op.supp) F 0 sG := by
    rw [blockProg, run_append]
  have htr : trStep P β o r' tr (l, op) = trEcs P o l r' trG op.supp := rfl
  rw [hblk, htr]
  rw [hblk] at hrB
  have hr : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → r' (DagExRec.Site.ec k a) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F 0 sG).r (DagExRec.Site.ec k a) :=
    fun k a hk hq => hrB _ (by
      rw [blockProg_fst, List.mem_append]
      exact Or.inr (mem_ecsOf_of hk hq a))
  obtain ⟨E1, -, E3, -⟩ := ecs_x (β := β) (o := o) (F := F) (ω := 0) l op.supp op.supp_nodup
    sG trG r' hr
  have hrG : ∀ g, r' (gs P l g) = sG.r (gs P l g) := by
    intro g
    rw [hrB _ (by
      rw [blockProg_fst, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩))]
    exact E3 _ fun k a _ _ => (DagExRec.Site.ec_ne_gad _ _ _ _).symm
  have hreg0 := hinv.1
  have hest0 := hinv.2.2
  have hin : Input F l op sC sF tr := fun q hq => by
    have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some l := by
      simp [skel_cons, BitTower.firstUse_cons, Op.toBit_supp, hq]
    exact hinv.2.1 q l hfu hl
  -- the end of the step, from what the gadget does
  have fin : ∀ w, GadGood β Φ F l op sC (step (β l) l op 0 w sC) sF sG tr trG →
      Inv hP β Φ F rest (step (β l) l op 0 w sC)
          (run (ftBasis P β o) (ecsOf P l op.supp) F 0 sG) (trEcs P o l r' trG op.supp) ∧
        ∀ q ∈ op.supp, ¬BitTower.IsLink (skel P) (l, q) →
          dec (CSSTower.bw (run (ftBasis P β o) (ecsOf P l op.supp) F 0 sG) q +
            (trEcs P o l r' trG op.supp).est q) = (step (β l) l op 0 w sC).v q := fun w hg => by
    refine ⟨(finish_good (o := o) (ω := 0) hF hpre hl hinv hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hr).1,
      fun q hq hk => ?_⟩
    obtain ⟨e1, e2⟩ := E1 q (Or.inr hk)
    rw [e1, e2]
    exact (hg.2.2.1 q hq).1
  cases op with
  | prep q =>
    obtain ⟨w, hg, -⟩ := good_prep (o := o) (ω := 0) hF hl q hreg0 hrG
    exact ⟨w, fun _ h => (by cases h), fin w hg⟩
  | cnot a c h =>
    exact ⟨_, fun _ h => (by cases h),
      fin _ (good_cnot (o := o) (ω := 0) (r' := r') hF hl a c h hreg0 hin hest0)⟩
  | wait q =>
    exact ⟨_, fun _ h => (by cases h),
      fin _ (good_wait (o := o) (ω := 0) (r' := r') hF hl q hreg0 hin hest0)⟩
  | meas q =>
    obtain ⟨w, hg, -⟩ := good_meas (o := o) (ω := 0) hF hl q hreg0 hin hest0 hrG
    refine ⟨w, fun _ _ hb => ?_, fin w hg⟩
    -- the ancilla word is left alone by the EC gadgets
    have hanc : (fun i => (run (ftBasis P β o) (ecsOf P l (Op.meas q).supp) F 0 sG).v
        (gb l 0, i)) = fun i => sG.v (gb l 0, i) :=
      funext fun i => run_v_of_notMem (anc_notMem_ecsOf l l _ 0 i) _
    rw [hanc, dec_anc_measX (o := o) l q hb (gad_single hF hl) sF]
    -- the decoded data block names the fresh bit
    have hβ : ∀ g, ftBasis P β o (gs P l g) = hBasis true true g := fun g => by
      change hBasis (β l) (β l) g = _
      rw [hb]
    obtain ⟨mc, ms⟩ := gad_measX (F := F) (ω := 0) (Sum.inl q) (gb l) (gb_injective l)
      (fun c he => by simp [gb] at he) (gs P l) (gs_injective l) hβ sF (tr.est q)
    set A : W7 := fun i =>
      (run (ftBasis P β o) (pList (gb l) (gb_injective l) (gs P l ∘ Sum.inl)) F 0 sF).v (gb l 0, i)
    obtain ⟨inq, enq⟩ := hin q (by simp [Op.supp])
    have h1 : dec (CSSTower.bw sG q + trG.est q) = sC.v q + w := by
      have := (hg.2.2.1 q (by simp [Op.supp])).1
      rw [Near] at this
      rw [this]
      simp [step, hb]
    have htrG : trG.est q = tr.est q := by simp [trG, trGad, hb]
    have h2 : dec (CSSTower.bw sG q + tr.est q) = sC.v q + dec A := by
      by_cases hc : Clean F (gs P l)
      · obtain ⟨hA, hout⟩ := mc hc
        have hout' : CSSTower.bw sG q + tr.est q = CSSTower.bw sF q + tr.est q + A := hout
        rw [hout', dec_of_syn hA.1, hA.2]
        exact Near.exact_add inq hA
      · exact ms (gad_single hF hl) _ (enq (lead_of_gad hF hl hc q))
    rw [htrG, h2] at h1
    exact (add_left_cancel h1).symm

end GoodStep


/-! ### The outputs of a bad location -/

/-- A qubit on which none of the locations acts has no first location among them. -/
theorem firstUse_skel_eq_none {Q L : Type} [DecidableEq Q] :
    ∀ (rest : List (L × Op Q)) (q : Q), (∀ y ∈ rest, q ∉ y.2.supp) →
      BitTower.firstUse (skel rest) q = none
  | [], _, _ => rfl
  | (l, op) :: rest, q, h => by
    rw [skel_cons, BitTower.firstUse_cons, Op.hasSupp_toBit, ite_eq_right (h _ List.mem_cons_self)]
    exact firstUse_skel_eq_none rest q fun y hy => h y (List.mem_cons_of_mem _ hy)

section Bad

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {Φ : Finset (Site P)} {F : Site P → PF}

/-- The invariant of Lemma 14.5 reads the bits of `C` only on the qubits that a later location
uses. -/
theorem inv_congr_state {rest : List (L × Op Q)} {s s' : PSt Q L} {sF : PSt (FQ P) (Site P)}
    {tr : TrSt Q L} (h : Inv hP β Φ F rest s sF tr) (hr : s'.r = s.r)
    (hv : ∀ q j, BitTower.firstUse (skel rest) q = some j → s'.v q = s.v q) :
    Inv hP β Φ F rest s' sF tr := by
  refine ⟨fun l hl => by rw [hr, h.1 l hl], fun q j hj hjg => ?_, h.2.2⟩
  rw [hv q j hj]
  exact h.2.1 q j hj hjg

omit [Fintype L] in
/-- **A fault can give a location any output bits in both pictures**, with the records of a given
fault `g`. -/
theorem exists_fault_fstepS (b h p : Bool) (l : L) (op : Op Q) (g : Fault)
    (s : PSt Q L × PSt Q L) (dx dz : Q → Bool) :
    ∃ g' : Fault, (∀ q ∈ op.supp, (fstepS b h p l op g' s).1.v q = dx q ∧
        (fstepS b h p l op g' s).2.v q = dz q) ∧
      (fstepS b h p l op g' s).1.r = (fstepS b h p l op g s).1.r ∧
      (fstepS b h p l op g' s).2.r = (fstepS b h p l op g s).2.r := by
  have hc : ∀ x y : Bool, x + (y + x) = y := by decide
  -- the locations acting picture by picture
  have key : ∀ b', ∀ f : PF, ∀ s' : PSt Q L, ∀ d : Q → Bool, ∃ f' : PF,
      (∀ q ∈ op.supp, (step b' l op f' false s').v q = d q) ∧
        (step b' l op f' false s').r = (step b' l op f false s').r := fun b' f s' d => by
    cases op with
    | meas q =>
      refine ⟨((d q + s'.v q, false), f.2), fun q' hq => ?_, ?_⟩
      · simp only [Op.supp, List.mem_singleton] at hq
        subst hq
        cases b' <;> simp [step, hc]
      · cases b' <;> simp [step]
    | _ =>
      obtain ⟨f', h1, -⟩ := exists_fault b' l _ false s' d false
      exact ⟨f', h1, by cases b' <;> rfl⟩
  have hcss : (∀ f, fstepS b h p l op f s = pstep b l op f false s) → ∃ g' : Fault,
      (∀ q ∈ op.supp, (fstepS b h p l op g' s).1.v q = dx q ∧
        (fstepS b h p l op g' s).2.v q = dz q) ∧
      (fstepS b h p l op g' s).1.r = (fstepS b h p l op g s).1.r ∧
      (fstepS b h p l op g' s).2.r = (fstepS b h p l op g s).2.r := fun he => by
    obtain ⟨f1, h1, r1⟩ := key b g.1 s.1 dx
    obtain ⟨f2, h2, r2⟩ := key (!b) g.2 s.2 dz
    refine ⟨(f1, f2), ?_⟩
    rw [he, he]
    exact ⟨fun q hq => ⟨h1 q hq, h2 q hq⟩, r1, r2⟩
  cases op with
  | wait q =>
    by_cases hp : p = true
    · subst hp
      refine ⟨(((dx q + s.1.v q, false), false), ((dz q + (s.2.v q + s.1.v q), false), false)),
        fun q' hq => ?_, rfl, rfl⟩
      simp only [Op.supp, List.mem_singleton] at hq
      subst hq
      simp [fstepS, hc]
    · by_cases hh : h = true
      · subst hh
        refine ⟨(((dx q + s.2.v q, false), false), ((dz q + s.1.v q, false), false)),
          fun q' hq => ?_, ?_, ?_⟩
        · simp only [Op.supp, List.mem_singleton] at hq
          subst hq
          simp [fstepS, HTower.fstep, hp, hc]
        · simp [fstepS, HTower.fstep, hp]
        · simp [fstepS, HTower.fstep, hp]
      · exact hcss fun f => by simp [fstepS, HTower.fstep, hp, hh]
  | _ => exact hcss fun f => rfl

omit [Fintype L] in
/-- **A fault can give the unused outputs of a location any bits in both pictures**: with the
records of a given fault `g` and its bits on the qubits that a location of `rest` uses. -/
theorem exists_fault_unused (b h p : Bool) (l : L) (op : Op Q) (rest : List (L × Op Q))
    (g : Fault) (s : PSt Q L × PSt Q L) (dx dz : Q → Bool) :
    ∃ g' : Fault,
      (∀ q ∈ op.supp, BitTower.firstUse (skel rest) q = none →
        (fstepS b h p l op g' s).1.v q = dx q ∧ (fstepS b h p l op g' s).2.v q = dz q) ∧
      (∀ q j, BitTower.firstUse (skel rest) q = some j →
        (fstepS b h p l op g' s).1.v q = (fstepS b h p l op g s).1.v q ∧
          (fstepS b h p l op g' s).2.v q = (fstepS b h p l op g s).2.v q) ∧
      (fstepS b h p l op g' s).1.r = (fstepS b h p l op g s).1.r ∧
      (fstepS b h p l op g' s).2.r = (fstepS b h p l op g s).2.r := by
  obtain ⟨g', h1, r1, r2⟩ := exists_fault_fstepS b h p l op g s
    (fun q => if BitTower.firstUse (skel rest) q = none then dx q
      else (fstepS b h p l op g s).1.v q)
    (fun q => if BitTower.firstUse (skel rest) q = none then dz q
      else (fstepS b h p l op g s).2.v q)
  refine ⟨g', fun q hq hn => ?_, fun q j hqj => ?_, r1, r2⟩
  · obtain ⟨e1, e2⟩ := h1 q hq
    rw [e1, e2]
    simp only [hn, ↓reduceIte, and_self]
  · by_cases hq : q ∈ op.supp
    · obtain ⟨e1, e2⟩ := h1 q hq
      rw [e1, e2]
      simp only [hqj, reduceCtorEq, ↓reduceIte, and_self]
    · obtain ⟨a1, a2⟩ := QLocal.fstepS_v_notMem b h p l op g s hq
      obtain ⟨b1, b2⟩ := QLocal.fstepS_v_notMem b h p l op g' s hq
      exact ⟨b1.trans a1.symm, b2.trans a2.symm⟩

end Bad

/-! ### One location in both pictures -/

section Css

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **A location that is neither a Hadamard nor a phase gate acts picture by picture**: the block
of `FT(C)`, the trackers and the step of `C`. -/
theorem css_split (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool) (F : Site P → Fault) {l : L}
    {op : Op Q} (hmem : (l, op) ∈ P) (hS0 : isHAt P ph l = false) (hH0 : isHAt P had l = false)
    (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) :
    STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF =
        (run (ftBasis P β false) (blockProg P (l, op)) (fun s => (F s).1) 0 sF.1,
          run (ftBasis P (fun l => !β l) true) (blockProg P (l, op)) (fun s => (F s).2) 0 sF.2) ∧
      trStepS P had ph β false rX rZ t (l, op) =
        (trStep P β false rX t.1 (l, op), trStep P (fun l => !β l) true rZ t.2 (l, op)) ∧
      ∀ (fx fz : PF) (wx wz : Bool) (s : PSt Q L × PSt Q L),
        fstepS (β l) (had l) (ph l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz) s =
          (step (β l) l op fx wx s.1, step (!β l) l op fz wz s.2) := by
  have hflag : ∀ a : L → Bool, isHAt P a l = false → a l = false ∨ opWait op = false := by
    intro a h
    rw [isHAt_of_mem hP a hmem] at h
    cases h1 : a l
    · exact Or.inl rfl
    · rw [h1] at h
      exact Or.inr (by simpa using h)
  have hnP := hflag ph hS0
  have hnH := hflag had hH0
  refine ⟨?_, ?_, fun fx fz wx wz s => ?_⟩
  · rw [frun_noPh _ _ _ _ _ (HTower.ftHad_block (had := ph) hS0) sF,
      frun_css _ _ _ _ (HTower.ftHad_block hH0) sF]
    have hdual : (fun s => !ftBasis P β false s) = ftBasis P (fun l => !β l) true :=
      funext fun s => (ftBasis_dual P β false s).symm
    rw [hdual]
  · rw [trStepS_of_not P had ph β false rX rZ _ _ hnP]
    cases op with
    | wait q =>
      rcases hnH with h | h
      · simp [trStepH, h]
      · simp [opWait] at h
    | _ => rfl
  · rw [fstepS_of_not _ _ _ _ _ _ _ hnP]
    have : HTower.fstep (β l) (had l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz) s =
        pstep (β l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz) false s := by
      cases op with
      | wait q =>
        rcases hnH with h | h
        · simp only [HTower.fstep, h]; rfl
        · simp [opWait] at h
      | _ => rfl
    rw [this]
    simp only [pstep, step_gauge]

end Css


section Step

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β had ph : L → Bool} {Φ : Finset (Site P)}
  {F : Site P → Fault}

/-- One step of Lemma 14.5 in both pictures at any location: the invariants are kept, and the
fault of a good location is a gauge fault. -/
theorem step_inv_all (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L × PSt Q L}
    {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {t : TrSt Q L × TrSt Q L}
    {rX rZ : Site P → Bool}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, op) :: rest) sC.1 sF.1 t.1)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, op) :: rest) sC.2 sF.2 t.2)
    (hj : JInv hP Φ ((l, op) :: rest) sF t.1 t.2)
    (hrX : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rX s = (STower.frun (ftBasis P β false)
      (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).1.r s)
    (hrZ : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rZ s = (STower.frun (ftBasis P β false)
      (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).2.r s) :
    ∃ g : Fault, (l ∉ badX hP Φ → ∃ b, g = gaugeF (β l) op b) ∧
      Inv hP β Φ (fun s => (F s).1) rest (fstepS (β l) (had l) (ph l) l op g sC).1
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).1
        (trStepS P had ph β false rX rZ t (l, op)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstepS (β l) (had l) (ph l) l op g sC).2
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).2
        (trStepS P had ph β false rX rZ t (l, op)).2 ∧
      JInv hP Φ rest
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF)
        (trStepS P had ph β false rX rZ t (l, op)).1
        (trStepS P had ph β false rX rZ t (l, op)).2 := by
  have hmem : (l, op) ∈ P := by rw [← hpre]; simp
  have hFX : ∀ s, s ∉ Φ → (fun s => (F s).1) s = 0 := fun s hs => by simp only [hF s hs]; rfl
  have hFZ : ∀ s, s ∉ Φ → (fun s => (F s).2) s = 0 := fun s hs => by simp only [hF s hs]; rfl
  have hwait : ∀ a : L → Bool, isHAt P a l = true → a l = true ∧ ∃ q, op = .wait q := by
    intro a h
    rw [isHAt_of_mem hP a hmem, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases op with
    | wait q => exact ⟨q, rfl⟩
    | _ => simp [opWait] at h
  by_cases hS : isHAt P ph l = true
  · obtain ⟨hp, q, rfl⟩ := hwait ph hS
    obtain ⟨g, hg0, i1, i2, i3⟩ := inv_step_s (hP := hP) (had := had) hF hpre hp hS hix hiz hj
      hrX hrZ
    exact ⟨g, fun hl => ⟨false, by rw [hg0 hl]; rfl⟩, i1, i2, i3⟩
  have hS0 : isHAt P ph l = false := by simpa using hS
  by_cases hH : isHAt P had l = true
  · obtain ⟨hh, q, rfl⟩ := hwait had hH
    have hnP : ph l = false := by
      rw [isHAt_of_mem hP ph hmem] at hS0
      simpa [opWait] using hS0
    rw [frun_noPh _ _ _ _ _ (HTower.ftHad_block (had := ph) hS0) sF] at hrX hrZ ⊢
    rw [trStepS_of_not P had ph β false rX rZ t (l, .wait q) (Or.inl hnP)]
    simp only [fstepS_of_not _ _ _ _ _ _ _ (Or.inl hnP)]
    obtain ⟨g, hg0, i1, i2⟩ := inv_step_had (hP := hP) hF hpre hh hH hix hiz hrX hrZ
    exact ⟨g, fun hl => ⟨false, by rw [hg0 hl]; rfl⟩, i1, i2,
      jinv_had (hP := hP) β had hF hpre hh hH hj hrX hrZ⟩
  have hH0 : isHAt P had l = false := by simpa using hH
  obtain ⟨c1, c2, c3⟩ := css_split hP β had ph F hmem hS0 hH0 sF rX rZ t
  rw [c1] at hrX hrZ ⊢
  rw [c2]
  obtain ⟨fx, wx, hfx, -, ix⟩ := inv_step (o := false) (ω := 0) hFX hpre hix (r' := rX) hrX
  obtain ⟨fz, wz, hfz, -, iz⟩ := inv_step (o := true) (ω := 0) hFZ hpre hiz (r' := rZ) hrZ
  refine ⟨(fx + gw (β l) op wx, fz + gw (!β l) op wz), fun hl => ?_, ?_, ?_, ?_⟩
  · rw [hfx hl, hfz hl, zero_add, zero_add]
    exact gw_gauge _ _ _ _
  · rw [c3]
    exact ix
  · rw [c3]
    exact iz
  · exact jinv_css (hP := hP) β hF hpre hj hrX hrZ

/-- **The data block after a good Hadamard or phase gate that nothing follows on its qubit**
decodes, in the tracked frame, to the bit of `C`, in both pictures. -/
theorem good_flag_word (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L} {q : Q}
    (hpre : pre ++ (l, .wait q) :: rest = P) (hl : l ∉ badX hP Φ)
    (hflag : isHAt P ph l = true ∨ isHAt P ph l = false ∧ isHAt P had l = true)
    {sC : PSt Q L × PSt Q L} {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)}
    {t : TrSt Q L × TrSt Q L} (rX rZ : Site P → Bool)
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, .wait q) :: rest) sC.1 sF.1 t.1)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, .wait q) :: rest) sC.2 sF.2 t.2)
    (hj : JInv hP Φ ((l, .wait q) :: rest) sF t.1 t.2)
    (hk : ¬BitTower.IsLink (skel P) (l, q)) :
    dec (CSSTower.bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, .wait q)) sF).1 q +
          (trStepS P had ph β false rX rZ t (l, .wait q)).1.est q) =
        (fstepS (β l) (had l) (ph l) l (.wait q) 0 sC).1.v q ∧
      dec (CSSTower.bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, .wait q)) sF).2 q +
          (trStepS P had ph β false rX rZ t (l, .wait q)).2.est q) =
        (fstepS (β l) (had l) (ph l) l (.wait q) 0 sC).2.v q := by
  have hmem : (l, Op.wait q) ∈ P := by rw [← hpre]; simp
  have hblk : blockProg P (l, .wait q) = gadProg P l (.wait q) := by
    simp [blockProg, ecsOf, Op.supp, hk]
  have htr : ∀ (o : Bool) (r : Site P → Bool) (tr : TrSt Q L), trEcs P o l r tr [q] = tr :=
    fun o r tr => by simp [trEcs, hk]
  have hfu : BitTower.firstUse (skel ((l, Op.wait q) :: rest)) q = some l := by
    simp [skel_cons, BitTower.firstUse_cons, Op.toBit_supp, Op.supp]
  have hG : ∀ s, s ∉ Φ → indF F s = 0 := fun s hs => by simp [indF, hF s hs]
  have hGX : ∀ s, indF F s = 0 → (fun s => (F s).1) s = 0 := fun s h => by
    simp only [indF_zero h]; rfl
  have hGZ : ∀ s, indF F s = 0 → (fun s => (F s).2) s = 0 := fun s h => by
    simp only [indF_zero h]; rfl
  have hix' := hix.2.1 q l hfu hl
  have hiz' := hiz.2.1 q l hfu hl
  rcases hflag with hS | ⟨hS0, hH⟩
  · have hp : ph l = true := by
      have h := hS
      rw [isHAt_of_mem hP ph hmem] at h
      simpa [opWait] using h
    obtain ⟨-, g2, g3, -, -⟩ := frun_gadS β had ph F l q hS sF
    have e : trStepS P had ph β false rX rZ t (l, .wait q) =
        (t.1, ⟨Function.update t.2.est q (t.2.est q + t.1.est q), t.2.reg⟩) := by
      simp [trStepS, hp, htr]
    rw [hblk, e, g2, g3, hp]
    simp only [fstepS, ↓reduceIte, Function.update_self, Prod.fst_zero, Prod.snd_zero, add_zero]
    refine ⟨(hword_had (hP := hP) hG hGX hGX hl q hix').1, ?_⟩
    rw [sword]
    exact (sword_good (hP := hP) hG hGZ hGX hGZ hl q (hj q l hfu hl).symm hix' hiz').1
  · have hh : had l = true := by
      have h := hH
      rw [isHAt_of_mem hP had hmem] at h
      simpa [opWait] using h
    have hnP : ph l = false := by
      rw [isHAt_of_mem hP ph hmem] at hS0
      simpa [opWait] using hS0
    obtain ⟨-, g2, g3, -, -⟩ := frun_gadH β had F l q hH sF
    have e : trStepS P had ph β false rX rZ t (l, .wait q) =
        (⟨Function.update t.1.est q (t.2.est q), t.1.reg⟩,
          ⟨Function.update t.2.est q (t.1.est q), t.2.reg⟩) := by
      simp [trStepS, trStepH, hnP, hh, htr]
    rw [frun_noPh _ _ _ _ _ (HTower.ftHad_block (had := ph) hS0) sF, hblk, e, g2, g3, hnP, hh]
    simp only [fstepS, HTower.fstep, Bool.false_eq_true, ↓reduceIte, Function.update_self,
      Prod.fst_zero, Prod.snd_zero, add_zero]
    exact ⟨(hword_had (hP := hP) hG hGX hGZ hl q hiz').1,
      (hword_had (hP := hP) hG hGZ hGX hl q hix').1⟩

/-- **Lemma 14.5 through one location**, in both pictures, with the gauge bit of a good
measurement named by the word its measured ancilla is left in, and with the data blocks of the
qubits that no later location uses. -/
theorem exists_step_named (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L × PSt Q L}
    {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {t : TrSt Q L × TrSt Q L}
    {rX rZ : Site P → Bool}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, op) :: rest) sC.1 sF.1 t.1)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, op) :: rest) sC.2 sF.2 t.2)
    (hj : JInv hP Φ ((l, op) :: rest) sF t.1 t.2)
    (hrX : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rX s = (STower.frun (ftBasis P β false)
      (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).1.r s)
    (hrZ : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rZ s = (STower.frun (ftBasis P β false)
      (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).2.r s) :
    ∃ g : Fault, (l ∉ badX hP Φ → ∃ b, g = gaugeF (β l) op b) ∧
      (∀ q, op = .meas q → l ∉ badX hP Φ → g = gaugeF (β l) (.meas q) (dec fun i =>
        if β l then (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          (blockProg P (l, op)) sF).1.v (gb l 0, i)
        else (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          (blockProg P (l, op)) sF).2.v (gb l 0, i))) ∧
      Inv hP β Φ (fun s => (F s).1) rest (fstepS (β l) (had l) (ph l) l op g sC).1
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).1
        (trStepS P had ph β false rX rZ t (l, op)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstepS (β l) (had l) (ph l) l op g sC).2
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF).2
        (trStepS P had ph β false rX rZ t (l, op)).2 ∧
      JInv hP Φ rest
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op)) sF)
        (trStepS P had ph β false rX rZ t (l, op)).1
        (trStepS P had ph β false rX rZ t (l, op)).2 ∧
      ∀ q ∈ op.supp, (∀ y ∈ rest, q ∉ y.2.supp) →
        dec (CSSTower.bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
            (blockProg P (l, op)) sF).1 q + (trStepS P had ph β false rX rZ t (l, op)).1.est q) =
          (fstepS (β l) (had l) (ph l) l op g sC).1.v q ∧
        dec (CSSTower.bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
            (blockProg P (l, op)) sF).2 q + (trStepS P had ph β false rX rZ t (l, op)).2.est q) =
          (fstepS (β l) (had l) (ph l) l op g sC).2.v q := by
  have hmem : (l, op) ∈ P := by rw [← hpre]; simp
  obtain ⟨g, hg, ix, iz, ij⟩ := step_inv_all hF hpre hix hiz hj hrX hrZ
  have hnone : ∀ q, (∀ y ∈ rest, q ∉ y.2.supp) → BitTower.firstUse (skel rest) q = none :=
    firstUse_skel_eq_none rest
  by_cases hl : l ∈ badX hP Φ
  · -- a bad location: the unused outputs are the decoded data blocks
    obtain ⟨g', h1, h2, r1, r2⟩ := exists_fault_unused (β l) (had l) (ph l) l op rest g sC
      (fun q => dec (CSSTower.bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, op)) sF).1 q + (trStepS P had ph β false rX rZ t (l, op)).1.est q))
      (fun q => dec (CSSTower.bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, op)) sF).2 q + (trStepS P had ph β false rX rZ t (l, op)).2.est q))
    exact ⟨g', fun h => absurd hl h, fun _ _ h => absurd hl h,
      inv_congr_state ix r1 fun q j h => (h2 q j h).1,
      inv_congr_state iz r2 fun q j h => (h2 q j h).2, ij, fun q hq hrest =>
        ⟨(h1 q hq (hnone q hrest)).1.symm, (h1 q hq (hnone q hrest)).2.symm⟩⟩
  · -- a good location
    have hlink : ∀ q, (∀ y ∈ rest, q ∉ y.2.supp) → ¬BitTower.IsLink (skel P) (l, q) :=
      fun q h hk => by
        have h2 := hk.2
        simp only [(link_facts hP hpre).1 q, hnone q h] at h2
        exact absurd h2 (by simp)
    by_cases hflag : isHAt P ph l = true ∨ isHAt P ph l = false ∧ isHAt P had l = true
    · -- a Hadamard or a phase gate
      obtain ⟨q₀, rfl⟩ : ∃ q, op = .wait q := by
        rw [isHAt_of_mem hP ph hmem, isHAt_of_mem hP had hmem] at hflag
        cases op with
        | wait q => exact ⟨q, rfl⟩
        | _ => simp [opWait] at hflag
      obtain ⟨b, hb⟩ := hg hl
      have h0 : g = 0 := by rw [hb]; rfl
      subst h0
      refine ⟨0, fun _ => ⟨b, hb⟩, fun q h => (by cases h), ix, iz, ij, fun q hq hrest => ?_⟩
      simp only [Op.supp, List.mem_singleton] at hq
      subst hq
      exact good_flag_word hF hpre hl hflag rX rZ hix hiz hj (hlink q hrest)
    · -- a location acting picture by picture
      have hS0 : isHAt P ph l = false := by
        by_contra h
        exact hflag (Or.inl (by simpa using h))
      have hH0 : isHAt P had l = false := by
        by_contra h
        exact hflag (Or.inr ⟨hS0, by simpa using h⟩)
      have hFX : ∀ s, s ∉ Φ → (fun s => (F s).1) s = 0 := fun s hs => by simp only [hF s hs]; rfl
      have hFZ : ∀ s, s ∉ Φ → (fun s => (F s).2) s = 0 := fun s hs => by simp only [hF s hs]; rfl
      obtain ⟨c1, c2, c3⟩ := css_split hP β had ph F hmem hS0 hH0 sF rX rZ t
      rw [c1] at hrX hrZ ij ⊢
      rw [c2] at ij ⊢
      obtain ⟨wx, nx, ix', ex⟩ := good_step_named (o := false) hFX hpre hl hix (r' := rX) hrX
      obtain ⟨wz, nz, iz', ez⟩ := good_step_named (o := true) hFZ hpre hl hiz (r' := rZ) hrZ
      have hgw : fstepS (β l) (had l) (ph l) l op (gw (β l) op wx, gw (!β l) op wz) sC =
          (step (β l) l op 0 wx sC.1, step (!β l) l op 0 wz sC.2) := by
        rw [← c3, zero_add, zero_add]
      refine ⟨(gw (β l) op wx, gw (!β l) op wz), fun _ => gw_gauge _ _ _ _, fun q hq _ => ?_,
        ?_, ?_, ij, fun q hq hrest => ?_⟩
      · subst hq
        cases hb : β l
        · have := nz q rfl (by simp [hb])
          simp only [Bool.false_eq_true, ↓reduceIte, ← this]
          simp [gw, gaugeF, isPM]
        · have := nx q rfl hb
          simp only [↓reduceIte, ← this]
          simp [gw, gaugeF, isPM]
      · rw [hgw]
        exact ix'
      · rw [hgw]
        exact iz'
      · rw [hgw]
        exact ⟨ex q hq (hlink q hrest), ez q hq (hlink q hrest)⟩

end Step

/-! ### Lemma 14.5 at every cut of the program -/

section Cuts

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The Pauli frame of `FT(C)` (both pictures) after the blocks of the locations `A`, from the
trivial frame. -/
def blockRun (P : List (L × Op Q)) (β had ph : L → Bool) (F : Site P → Fault)
    (A : List (L × Op Q)) : PSt (FQ P) (Site P) × PSt (FQ P) (Site P) :=
  STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (A.flatMap (blockProg P)) 0

/-- The trackers of `FT(C)` (both pictures) after the locations `A`, from the trivial trackers,
on the records of the whole run. -/
def blockTrack (P : List (L × Op Q)) (β had ph : L → Bool) (F : Site P → Fault)
    (A : List (L × Op Q)) : TrSt Q L × TrSt Q L :=
  trackS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r A
    (⟨0, 0⟩, ⟨0, 0⟩)

variable {β had ph : L → Bool} {F : Site P → Fault}

/-- The frame of `FT(C)` after two lists of locations. -/
theorem blockRun_append (A B : List (L × Op Q)) : blockRun P β had ph F (A ++ B) =
    STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (B.flatMap (blockProg P))
      (blockRun P β had ph F A) := by
  rw [blockRun, List.flatMap_append, STower.frun_append, blockRun]

/-- The trackers of `FT(C)` after two lists of locations. -/
theorem blockTrack_append (A B : List (L × Op Q)) : blockTrack P β had ph F (A ++ B) =
    trackS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r B
      (blockTrack P β had ph F A) := by
  rw [blockTrack, blockTrack, trackS, trackS, trackS, List.foldl_append]

/-- **Choices along a program**: if at every location of the program and from every state some
fault has the property `R`, then one choice of faults has it at every location, from the state
that the choice reaches there. -/
theorem exists_faults_along (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool)
    {R : List (L × Op Q) → L × Op Q → List (L × Op Q) → PSt Q L × PSt Q L → Fault → Prop}
    (hR : ∀ pre x rest, pre ++ x :: rest = P → ∀ s, ∃ g, R pre x rest s g) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ G₀ : L → Fault,
      ∃ G : L → Fault, (∀ x ∈ pre, G x.1 = G₀ x.1) ∧
        ∀ mid x rest', mid ++ x :: rest' = rest → R (pre ++ mid) x rest'
          (STower.frun β had ph G (pre ++ mid) 0) (G x.1)
  | [], _, _, G₀ => ⟨G₀, fun _ _ => rfl, fun mid x rest' h => by simp at h⟩
  | y :: rest, pre, hpre, G₀ => by
    have hnd : ((pre ++ y :: rest).map Prod.fst).Nodup := hpre ▸ hP
    have hy : ∀ x ∈ pre, x.1 ≠ y.1 := fun x hx he => by
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (by simp) he
    obtain ⟨g, hg⟩ := hR pre y rest hpre (STower.frun β had ph G₀ pre 0)
    obtain ⟨G, hG, hs⟩ := exists_faults_along hP β had ph hR rest (pre ++ [y])
      (by simpa using hpre) (Function.update G₀ y.1 g)
    have hGpre : ∀ x ∈ pre, G x.1 = G₀ x.1 := fun x hx => by
      rw [hG x (List.mem_append_left _ hx), Function.update_of_ne (hy x hx)]
    have hGy : G y.1 = g := by
      rw [hG y (by simp), Function.update_self]
    refine ⟨G, hGpre, fun mid x rest' h => ?_⟩
    cases mid with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [List.append_nil, hGy, frunS_congr β had ph hGpre]
      exact hg
    | cons z mid =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      have := hs mid x rest' h'
      rwa [List.append_assoc] at this

variable [Fintype L] {Φ : Finset (Site P)}

/-- The invariants of Lemma 14.5 (both pictures and the joint one) at the cut `pre ++ rest`,
between the frame `s` of `C` and the frame of `FT(C)`. -/
def CutInv (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool) (Φ : Finset (Site P))
    (F : Site P → Fault) (pre rest : List (L × Op Q)) (s : PSt Q L × PSt Q L) : Prop :=
  Inv hP β Φ (fun s => (F s).1) rest s.1 (blockRun P β had ph F pre).1
      (blockTrack P β had ph F pre).1 ∧
    Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest s.2 (blockRun P β had ph F pre).2
      (blockTrack P β had ph F pre).2 ∧
    JInv hP Φ rest (blockRun P β had ph F pre) (blockTrack P β had ph F pre).1
      (blockTrack P β had ph F pre).2

/-- What a fault `g` of the location `x`, from the frame `s` of `C`, gives through its block. -/
def CutStep (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool) (Φ : Finset (Site P))
    (F : Site P → Fault) (pre : List (L × Op Q)) (x : L × Op Q) (rest : List (L × Op Q))
    (s : PSt Q L × PSt Q L) (g : Fault) : Prop :=
  (x.1 ∉ badX hP Φ → ∃ b, g = gaugeF (β x.1) x.2 b) ∧
    (∀ q, x.2 = Op.meas q → x.1 ∉ badX hP Φ → g = gaugeF (β x.1) (Op.meas q) (dec fun i =>
      if β x.1 then (blockRun P β had ph F P).1.v (gb x.1 0, i)
      else (blockRun P β had ph F P).2.v (gb x.1 0, i))) ∧
    CutInv hP β had ph Φ F (pre ++ [x]) rest
      (fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 g s) ∧
    ∀ q ∈ x.2.supp, (∀ y ∈ rest, q ∉ y.2.supp) →
      dec (CSSTower.bw (blockRun P β had ph F (pre ++ [x])).1 q +
        (blockTrack P β had ph F (pre ++ [x])).1.est q) =
          (fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 g s).1.v q ∧
      dec (CSSTower.bw (blockRun P β had ph F (pre ++ [x])).2 q +
        (blockTrack P β had ph F (pre ++ [x])).2.est q) =
          (fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 g s).2.v q

/-- **Lemma 14.5 through one location of the run**: from the invariants before `(l, op)`, with the
records of the whole run in the trackers `t`, a fault `g` of `l` gives the invariants after its
block, the gauge bit of a good measurement being the decoded word its ancilla has at the end of
the run; the data blocks that no later location uses decode to the bits of `C`. -/
theorem exists_step_at_cut (hP : (P.map Prod.fst).Nodup) (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (L × Op Q)} {l : L} {op : Op Q} (hpre : pre ++ (l, op) :: rest = P)
    {sC : PSt Q L × PSt Q L} {t : TrSt Q L × TrSt Q L}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, op) :: rest) sC.1 (blockRun P β had ph F pre).1 t.1)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, op) :: rest) sC.2
      (blockRun P β had ph F pre).2 t.2)
    (hj : JInv hP Φ ((l, op) :: rest) (blockRun P β had ph F pre) t.1 t.2) :
    ∃ g : Fault,
      (l ∉ badX hP Φ → ∃ b, g = gaugeF (β l) op b) ∧
      (∀ q, op = Op.meas q → l ∉ badX hP Φ → g = gaugeF (β l) (Op.meas q) (dec fun i =>
        if β l then (blockRun P β had ph F P).1.v (gb l 0, i)
        else (blockRun P β had ph F P).2.v (gb l 0, i))) ∧
      Inv hP β Φ (fun s => (F s).1) rest (fstepS (β l) (had l) (ph l) l op g sC).1
        (blockRun P β had ph F (pre ++ [(l, op)])).1
        (trStepS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r t
          (l, op)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstepS (β l) (had l) (ph l) l op g sC).2 (blockRun P β had ph F (pre ++ [(l, op)])).2
        (trStepS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r t
          (l, op)).2 ∧
      JInv hP Φ rest (blockRun P β had ph F (pre ++ [(l, op)]))
        (trStepS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r t
          (l, op)).1
        (trStepS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r t
          (l, op)).2 ∧
      ∀ q ∈ op.supp, (∀ y ∈ rest, q ∉ y.2.supp) →
        dec (CSSTower.bw (blockRun P β had ph F (pre ++ [(l, op)])).1 q +
          (trStepS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r t
            (l, op)).1.est q) = (fstepS (β l) (had l) (ph l) l op g sC).1.v q ∧
        dec (CSSTower.bw (blockRun P β had ph F (pre ++ [(l, op)])).2 q +
          (trStepS P had ph β false (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r t
            (l, op)).2.est q) = (fstepS (β l) (had l) (ph l) l op g sC).2.v q := by
  have hlrest := (link_facts hP hpre).2.2
  have hB : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, op))
      (blockRun P β had ph F pre) = blockRun P β had ph F (pre ++ [(l, op)]) := by
    rw [blockRun_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hend : blockRun P β had ph F P = STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph)
      F (rest.flatMap (blockProg P)) (blockRun P β had ph F (pre ++ [(l, op)])) := by
    rw [← blockRun_append, List.append_assoc, List.singleton_append]
    exact congrArg (blockRun P β had ph F) hpre.symm
  -- the later blocks leave the records of the block of `l` and the ancilla of its gadget alone
  have hrec : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
      (blockRun P β had ph F P).1.r s = (blockRun P β had ph F (pre ++ [(l, op)])).1.r s ∧
        (blockRun P β had ph F P).2.r s =
          (blockRun P β had ph F (pre ++ [(l, op)])).2.r s := fun s hs => by
    rw [hend]
    refine STower.frun_r_notMem _ _ _ _ (fun hm => ?_) _
    rw [List.map_flatMap, List.mem_flatMap] at hm
    obtain ⟨y, hy, hsy⟩ := hm
    have h1 : owner P s = l := owner_of_mem_block hs
    have h2 : owner P s = y.1 := owner_of_mem_block hsy
    exact hlrest (List.mem_map.mpr ⟨y, hy, h2.symm.trans h1⟩)
  have hanc : ∀ i, (blockRun P β had ph F P).1.v (gb l 0, i) =
        (blockRun P β had ph F (pre ++ [(l, op)])).1.v (gb l 0, i) ∧
      (blockRun P β had ph F P).2.v (gb l 0, i) =
        (blockRun P β had ph F (pre ++ [(l, op)])).2.v (gb l 0, i) := fun i => by
    rw [hend]
    exact QLocal.frun_v_notMem _ _ _ _ _ _ (anc_notMem_blocks (fun y hy he =>
      hlrest (List.mem_map.mpr ⟨y, hy, he⟩)) 0 i)
  have h := exists_step_named (had := had) (ph := ph) (rX := (blockRun P β had ph F P).1.r)
    (rZ := (blockRun P β had ph F P).2.r) hF hpre hix hiz hj
    (fun s hs => by rw [hB]; exact (hrec s hs).1) (fun s hs => by rw [hB]; exact (hrec s hs).2)
  rw [hB] at h
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g, h1, fun q hq hl => ?_, h3⟩
  simp only [(hanc _).1, (hanc _).2]
  exact h2 q hq hl

/-- One step of the run from the invariants at a cut (`QHam.exists_step_at_cut`). -/
theorem exists_cutStep {hP : (P.map Prod.fst).Nodup} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre : List (L × Op Q)} {x : L × Op Q} {rest : List (L × Op Q)}
    (hpre : pre ++ x :: rest = P) {s : PSt Q L × PSt Q L}
    (h : CutInv hP β had ph Φ F pre (x :: rest) s) :
    ∃ g, CutStep hP β had ph Φ F pre x rest s g := by
  obtain ⟨l, op⟩ := x
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_step_at_cut hP hF hpre h.1 h.2.1 h.2.2
  have ht : blockTrack P β had ph F (pre ++ [(l, op)]) = trStepS P had ph β false
      (blockRun P β had ph F P).1.r (blockRun P β had ph F P).2.r (blockTrack P β had ph F pre)
        (l, op) := blockTrack_append pre [(l, op)]
  refine ⟨g, h1, h2, ?_, ?_⟩
  · rw [CutInv, ht]
    exact ⟨h3, h4, h5⟩
  · rw [ht]
    exact h6

/-- **Lemma 14.5 along the whole run**, at every cut of the program. -/
theorem exists_run_cuts (hP : (P.map Prod.fst).Nodup) (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : L → Fault,
      (∀ x ∈ P, x.1 ∉ badX hP Φ → ∃ b, G x.1 = gaugeF (β x.1) x.2 b) ∧
      (∀ (l : L) (q : Q), (l, Op.meas q) ∈ P → l ∉ badX hP Φ →
        G l = gaugeF (β l) (Op.meas q) (dec fun i =>
          if β l then (blockRun P β had ph F P).1.v (gb l 0, i)
          else (blockRun P β had ph F P).2.v (gb l 0, i))) ∧
      (∀ pre rest, pre ++ rest = P →
        CutInv hP β had ph Φ F pre rest (STower.frun β had ph G pre 0)) ∧
      ∀ q, dec (CSSTower.bw (blockRun P β had ph F P).1 q +
          (blockTrack P β had ph F P).1.est q) = (STower.frun β had ph G P 0).1.v q ∧
        dec (CSSTower.bw (blockRun P β had ph F P).2 q +
          (blockTrack P β had ph F P).2.est q) = (STower.frun β had ph G P 0).2.v q := by
  classical
  obtain ⟨G, -, hG⟩ := exists_faults_along hP β had ph
    (R := fun pre x rest s g => CutInv hP β had ph Φ F pre (x :: rest) s →
      CutStep hP β had ph Φ F pre x rest s g)
    (fun pre x rest hpre s => by
      by_cases h : CutInv hP β had ph Φ F pre (x :: rest) s
      · obtain ⟨g, hg⟩ := exists_cutStep hF hpre h
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h' => absurd h' h⟩) P [] rfl 0
  simp only [List.nil_append] at hG
  have hinv : ∀ pre rest, pre ++ rest = P →
      CutInv hP β had ph Φ F pre rest (STower.frun β had ph G pre 0) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro rest hrest
      rw [List.nil_append] at hrest
      subst hrest
      exact ⟨inv_init _ _ _ _, inv_init _ _ _ _, jinv_init _ _⟩
    | append_singleton pre x ih =>
      intro rest hrest
      rw [List.append_assoc] at hrest
      rw [STower.frun_snoc]
      exact (hG pre x rest hrest (ih _ hrest)).2.2.1
  refine ⟨G, fun x hx hb => ?_, fun l q hm hb => ?_, hinv, fun q => ?_⟩
  · obtain ⟨pre, rest, h⟩ := List.append_of_mem hx
    exact (hG pre x rest h.symm (hinv _ _ h.symm)).1 hb
  · obtain ⟨pre, rest, h⟩ := List.append_of_mem hm
    exact (hG pre _ rest h.symm (hinv _ _ h.symm)).2.1 q rfl hb
  · -- a location acting on `q` last, and nothing after it
    obtain ⟨A, B, hAB, hB, e⟩ : ∃ A B, P = A ++ B ∧ (∀ y ∈ B, q ∉ y.2.supp) ∧
        dec (CSSTower.bw (blockRun P β had ph F A).1 q + (blockTrack P β had ph F A).1.est q) =
          (STower.frun β had ph G A 0).1.v q ∧
        dec (CSSTower.bw (blockRun P β had ph F A).2 q + (blockTrack P β had ph F A).2.est q) =
          (STower.frun β had ph G A 0).2.v q := by
      by_cases hq : ∃ y ∈ P, q ∈ y.2.supp
      · obtain ⟨pre, x, rest, h, hqx, hrest⟩ := CSSLine.exists_last_touch hq
        have e := (hG pre x rest h.symm (hinv _ _ h.symm)).2.2.2 q hqx hrest
        rw [← STower.frun_snoc] at e
        exact ⟨pre ++ [x], rest, by rw [h]; simp, hrest, e⟩
      · simp only [not_exists, not_and] at hq
        exact ⟨[], P, rfl, hq, (exact_zero).near, (exact_zero).near⟩
    have hd := fun i => QLocal.frun_v_notMem (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (B.flatMap (blockProg P)) (blockRun P β had ph F A) (data_notMem_blocks hB i)
    obtain ⟨t1, t2⟩ := trackS_est_of_notMem had ph β false (blockRun P β had ph F P).1.r
      (blockRun P β had ph F P).2.r (blockTrack P β had ph F A) hB
    obtain ⟨c1, c2⟩ := QLocal.frun_v_notMem β had ph G B (STower.frun β had ph G A 0) hB
    have r : blockRun P β had ph F P = _ :=
      (congrArg (blockRun P β had ph F) hAB).trans (blockRun_append A B)
    have t : blockTrack P β had ph F P = _ :=
      (congrArg (blockTrack P β had ph F) hAB).trans (blockTrack_append A B)
    have c : STower.frun β had ph G P 0 = _ :=
      (congrArg (fun A => STower.frun β had ph G A 0) hAB).trans
        (STower.frun_append β had ph G A B 0)
    have w1 : CSSTower.bw (blockRun P β had ph F P).1 q =
        CSSTower.bw (blockRun P β had ph F A).1 q := by
      rw [r]
      exact funext fun i => (hd i).1
    have w2 : CSSTower.bw (blockRun P β had ph F P).2 q =
        CSSTower.bw (blockRun P β had ph F A).2 q := by
      rw [r]
      exact funext fun i => (hd i).2
    rw [w1, w2, t, t1, t2, c, c1, c2]
    exact e

end Cuts

variable {Out : Type}

/-- **Lemma 14.5 through one location**: from the invariants before `(l, op)`, a fault `g` of
`l` (a gauge fault if `l` is good, with the decoded word of the measured ancilla as gauge bit
at a good measurement) gives the invariants after the block of `l`, and every data block that
no later location uses decodes, in the tracked frame, to the bit of `E`. -/
theorem runInv_step (E : STower.Circuit Out) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (E.L × Op E.Q)} {l : E.L} {op : Op E.Q}
    (hpre : pre ++ (l, op) :: rest = E.fixC.prog) {sC : PSt E.Q E.L × PSt E.Q E.L}
    {t : TrSt E.Q E.L × TrSt E.Q E.L}
    (hix : Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) ((l, op) :: rest) sC.1
      (clSft E F pre).1 t.1)
    (hiz : Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) ((l, op) :: rest)
      sC.2 (clSft E F pre).2 t.2)
    (hj : JInv E.fixC.nodup Φ ((l, op) :: rest) (clSft E F pre) t.1 t.2) :
    ∃ g : Fault,
      (l ∉ badX E.fixC.nodup Φ → ∃ b, g = gaugeF (E.fixC.basis l) op b) ∧
      (∀ q, op = Op.meas q → l ∉ badX E.fixC.nodup Φ →
        g = gaugeF (E.fixC.basis l) (Op.meas q) (dec fun i =>
          if E.fixC.basis l then
            (clSft E F E.fixC.prog).1.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog)
          else (clSft E F E.fixC.prog).2.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog))) ∧
      Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) rest
        (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).1
        (clSft E F (pre ++ [(l, op)])).1
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1 ∧
      Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) rest
        (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).2
        (clSft E F (pre ++ [(l, op)])).2
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2 ∧
      JInv E.fixC.nodup Φ rest (clSft E F (pre ++ [(l, op)]))
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2 ∧
      ∀ q ∈ op.supp, (∀ y ∈ rest, q ∉ y.2.supp) →
        dec (CSSTower.bw (clSft E F (pre ++ [(l, op)])).1 q +
          (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1.est q) =
          (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).1.v q ∧
        dec (CSSTower.bw (clSft E F (pre ++ [(l, op)])).2 q +
          (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2.est q) =
          (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).2.v q := by
  exact exists_step_at_cut E.fixC.nodup hF hpre hix hiz hj

/-- **Later locations leave a data block alone**: the blocks of locations not acting on `q`
change neither the data block of `q`, nor its tracked frames, nor its classical bits. -/
theorem untouched_of_notMem (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    (G : E.L → Fault) {B : List (E.L × Op E.Q)} {q : E.Q} (hq : ∀ y ∈ B, q ∉ y.2.supp)
    (rX rZ : Site E.fixC.prog → Bool)
    (sF : PSt (FQ E.fixC.prog) (Site E.fixC.prog) × PSt (FQ E.fixC.prog) (Site E.fixC.prog))
    (t : TrSt E.Q E.L × TrSt E.Q E.L) (sC : PSt E.Q E.L × PSt E.Q E.L) :
    CSSTower.bw (STower.frun (ftBasis E.fixC.prog E.fixC.basis false)
        (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
        (B.flatMap (blockProg E.fixC.prog)) sF).1 q = CSSTower.bw sF.1 q ∧
      CSSTower.bw (STower.frun (ftBasis E.fixC.prog E.fixC.basis false)
        (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
        (B.flatMap (blockProg E.fixC.prog)) sF).2 q = CSSTower.bw sF.2 q ∧
      (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false rX rZ B t).1.est q =
        t.1.est q ∧
      (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false rX rZ B t).2.est q =
        t.2.est q ∧
      (STower.frun E.fixC.basis E.fixC.had E.fixC.ph G B sC).1.v q = sC.1.v q ∧
      (STower.frun E.fixC.basis E.fixC.had E.fixC.ph G B sC).2.v q = sC.2.v q := by
  have h := fun i => QLocal.frun_v_notMem (ftBasis E.fixC.prog E.fixC.basis false)
    (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
    (B.flatMap (blockProg E.fixC.prog)) sF (data_notMem_blocks hq i)
  obtain ⟨t1, t2⟩ := trackS_est_of_notMem E.fixC.had E.fixC.ph E.fixC.basis false rX rZ t hq
  obtain ⟨c1, c2⟩ := QLocal.frun_v_notMem E.fixC.basis E.fixC.had E.fixC.ph G B sC hq
  exact ⟨funext fun i => (h i).1, funext fun i => (h i).2, t1, t2, c1, c2⟩

/-- **Lemma 14.5 along the whole run**: classical faults of `E` satisfying `QHam.RunInv`. -/
theorem exists_runInv (E : STower.Circuit Out) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : E.L → Fault, RunInv E Φ F G := by
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_run_cuts (β := E.fixC.basis) (had := E.fixC.had)
    (ph := E.fixC.ph) E.fixC.nodup hF
  exact ⟨G, h1, h2, h3, fun q _ => h4 q⟩

end QHam
