/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsAcc
import FTQCLean.FT.Threshold.AGP.GridRun

/-!
# The simulation with the placed gadgets, written exactly

Fix the faults `φ` of the simulation `FT(C)` (`AGP.Grid.ft`) and one picture. The record decoded
from `FT(C)` is the record of `C` with a fault `AGP.Grid.defect` at every location and with the
tape `AGP.Grid.tapeOf`, for every tape of `FT(C)` (`AGP.Grid.run_exact`). The fault at a location
depends on the faults of its exRec only: on its leading EC gadgets, its gadget and its trailing EC
gadgets.

## Main definitions

* `AGP.Grid.lead`, `AGP.Grid.trail`: the values of the faults of the EC gadget of the link into a
  location, and out of a location, on a qubit.
* `AGP.Grid.defect`: the fault of `C` at a location.
* `AGP.Grid.tapeOf`: the random bit of a location of `C`.

## Main statements

* `AGP.Grid.run_exact`: **the decoded record is the record of `C` with the defects.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5; P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §3.
-/

open Finset

namespace AGP

namespace Grid

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  {β : L → Bool} {g : L → Option (Fin 4) × Bool} {tw : Bool}

/-! ### Locality -/

/-- The EC gadget of a link acts on the data block of its qubit only. -/
theorem wd_ecProg (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (k : CSSTower.Lnk P) (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) {q : Q}
    (hq : q ≠ k.val.2) :
    wd (CSSTower.run (bas P β g tw p) (ecProg P β g tw k) φ ω s) q = wd s q := by
  funext n
  refine CSSTower.run_v_of_notMem (fun x hx hm => ?_) s
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m, -, hm⟩ := (Compile.mem_supp_place _ _).mp hm
  have h1 : ecBlk k.val.2 k (m / 7) = Sum.inl q := congrArg Prod.fst hm
  rcases h : m / 7 with _ | _ | n <;> rw [h] at h1
  · exact hq (Sum.inl.inj h1).symm
  · exact Sum.inr_ne_inl h1
  · exact Sum.inr_ne_inl h1

/-- The gadget of a location acts on the data blocks of the qubits of the location only. -/
theorem wd_gadProg (hP : (P.map Prod.fst).Nodup) {j : L} {op : CSSTower.Op Q} (hj : (j, op) ∈ P)
    (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) {q : Q} (hq : q ∉ op.supp) :
    wd (CSSTower.run (bas P β g tw p) (gadProg P β g tw j) φ ω s) q = wd s q := by
  funext n
  refine CSSTower.run_v_of_notMem (fun x hx hm => ?_) s
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨m, -, hm⟩ := (Compile.mem_supp_place _ _).mp hm
  have h1 : gadBlkAt P j (m / 7) = Sum.inl q := congrArg Prod.fst hm
  rw [gadBlkAt_eq hP hj] at h1
  refine hq ?_
  cases op with
  | cnot a c h =>
    have h2 := Sum.inl.inj h1
    split_ifs at h2
    · simp [CSSTower.Op.supp, h2]
    · simp [CSSTower.Op.supp, h2]
  | _ => simp [CSSTower.Op.supp, Sum.inl.inj h1]

/-- The record of an EC gadget is read at its sites. -/
theorem ecRec_congr {p : Pic} {r r' : Site P β g tw → Bool} {k : CSSTower.Lnk P}
    (h : ∀ e, r (DagExRec.Site.ec k e) = r' (DagExRec.Site.ec k e)) :
    ecRec p r k = ecRec p r' k :=
  congrArg xsum (List.map_congr_left fun e _ => by rw [h e])

/-- The record of a measurement gadget is read at its sites. -/
theorem measRec_congr {p : Pic} {r r' : Site P β g tw → Bool} {j : L}
    (h : ∀ i, r (DagExRec.Site.gad j i) = r' (DagExRec.Site.gad j i)) :
    measRec p r j = measRec p r' j :=
  congrArg xsum (List.map_congr_left fun i _ => by rw [h i])

/-! ### The trailing EC gadgets -/

/-- What an EC gadget with the faults `y` does to a block of the class `c`: the new class and the
record. -/
def EcStep (y c c' r : ℕ) : Prop :=
  c' = c ^^^ y % 16 ∧ (r >>> 4) % 8 = c % 8 ^^^ (y >>> 4) % 8 ∧ r >>> 7 = y >>> 7

/-- **The trailing EC gadgets of a location**: each acts on its block, and the decoder reads its
record. -/
theorem trail_run (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool) (l : L)
    (r' : Site P β g tw → Bool) : ∀ (qs : List Q), qs.Nodup →
    ∀ (s : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) (est : Q → ℕ × ℕ × ℕ),
      (∀ x ∈ (DagExRec.trailingECs (ecProg P β g tw) l qs).map Prod.fst, r' x =
        (CSSTower.run (bas P β g tw p) (DagExRec.trailingECs (ecProg P β g tw) l qs) φ ω s).r x) →
      ∀ q, (q ∉ qs → wd (CSSTower.run (bas P β g tw p)
          (DagExRec.trailingECs (ecProg P β g tw) l qs) φ ω s) q = wd s q ∧
          trEcs P p l r' est qs q = est q) ∧
        (q ∈ qs → ∀ hk : BitTower.IsLink (CSSTower.skel P) (l, q), ∃ r,
          EcStep (ecVal p φ ⟨(l, q), hk⟩) (cls (wd s q)) (cls (wd (CSSTower.run (bas P β g tw p)
            (DagExRec.trailingECs (ecProg P β g tw) l qs) φ ω s) q)) r ∧
          trEcs P p l r' est qs q = nx p r (est q))
  | [], _, s, est, _, q => ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp)⟩
  | q₀ :: qs, hnd, s, est, hr, q => by
    obtain ⟨hq₀, hnd⟩ := List.nodup_cons.mp hnd
    have hsplit : DagExRec.trailingECs (ecProg P β g tw) l (q₀ :: qs) =
        DagExRec.trailingECs (ecProg P β g tw) l [q₀] ++
          DagExRec.trailingECs (ecProg P β g tw) l qs := by
      simp [DagExRec.trailingECs]
    rw [hsplit, List.map_append] at hr
    rw [hsplit, CSSTower.run_append]
    set s₁ := CSSTower.run (bas P β g tw p) (DagExRec.trailingECs (ecProg P β g tw) l [q₀]) φ ω s
      with hs₁
    have ih := trail_run p φ ω l r' qs hnd s₁ (if h : BitTower.IsLink (CSSTower.skel P) (l, q₀)
      then Function.update est q₀ (nx p (ecRec p r' ⟨(l, q₀), h⟩) (est q₀)) else est)
      (fun x hx => by
        rw [hr x (List.mem_append_right _ hx), CSSTower.run_append]) q
    have hfold : trEcs P p l r' est (q₀ :: qs) = trEcs P p l r'
        (if h : BitTower.IsLink (CSSTower.skel P) (l, q₀) then
          Function.update est q₀ (nx p (ecRec p r' ⟨(l, q₀), h⟩) (est q₀)) else est) qs := rfl
    rw [hfold]
    by_cases hk₀ : BitTower.IsLink (CSSTower.skel P) (l, q₀)
    · have hone : DagExRec.trailingECs (ecProg P β g tw) l [q₀] =
          ecProg P β g tw ⟨(l, q₀), hk₀⟩ := by
        simp [DagExRec.trailingECs, hk₀]
      rw [dite_eq_left hk₀] at ih ⊢
      by_cases hqq : q = q₀
      · subst hqq
        refine ⟨fun h => absurd List.mem_cons_self h, fun _ hk => ?_⟩
        obtain ⟨h1, h2⟩ := ih.1 hq₀
        rw [h1, h2, Function.update_self]
        obtain ⟨c1, c2, c3⟩ := ec_class p φ ω ⟨(l, q), hk⟩ s
        have hrec : ecRec p r' ⟨(l, q), hk⟩ = ecRec p s₁.r ⟨(l, q), hk⟩ := ecRec_congr fun e => by
          have hmem : DagExRec.Site.ec ⟨(l, q), hk⟩ e ∈
              (DagExRec.trailingECs (ecProg P β g tw) l [q]).map Prod.fst :=
            (DagExRec.mem_trailingECs (ecProg_fst β g tw)).mpr
              ⟨_, e, List.mem_finRange _, rfl, by simp, rfl⟩
          rw [hr _ (List.mem_append_left _ hmem), CSSTower.run_append,
            CSSTower.run_r_of_notMem fun hm => ?_]
          obtain ⟨k', e', -, -, hk', he⟩ :=
            (DagExRec.mem_trailingECs (ecProg_fst β g tw)).mp hm
          have h3 := (DagExRec.Site.ec_injective2 he).1
          exact hq₀ (by rw [← h3] at hk'; exact hk')
        refine ⟨_, ?_, by rw [hrec]⟩
        rw [hs₁, hone]
        exact ⟨c1, c2, c3⟩
      · have hw : wd s₁ q = wd s q := by
          rw [hs₁, hone]
          exact wd_ecProg p φ ω _ s hqq
        rw [Function.update_of_ne hqq, hw] at ih
        exact ⟨fun h => ih.1 fun h' => h (List.mem_cons_of_mem _ h'),
          fun h => ih.2 ((List.mem_cons.mp h).resolve_left hqq)⟩
    · have hone : DagExRec.trailingECs (ecProg P β g tw) l [q₀] = [] := by
        simp [DagExRec.trailingECs, hk₀]
      have hw : s₁ = s := by rw [hs₁, hone]; rfl
      rw [dite_eq_right hk₀, hw] at ih
      rw [dite_eq_right hk₀, hw]
      refine ⟨fun h => ih.1 fun h' => h (List.mem_cons_of_mem _ h'), fun h hk => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hk hk₀
      · exact ih.2 h hk

/-! ### The defects -/

open Classical in
/-- The values of the faults of the leading EC gadget of `j` on the qubit `q`: that of the link
into `j` on this qubit. -/
noncomputable def lead (p : Pic) (φ : Site P β g tw → CSSTower.PF) (j : L) (q : Q) : ℕ :=
  if h : ∃ k : CSSTower.Lnk P, BitTower.Link.cons k = j ∧ k.val.2 = q then ecVal p φ h.choose
  else 0

open Classical in
/-- The values of the faults of the trailing EC gadget of `l` on the qubit `q`. -/
noncomputable def trail (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) (q : Q) : ℕ :=
  if h : BitTower.IsLink (CSSTower.skel P) (l, q) then ecVal p φ ⟨(l, q), h⟩ else 0

omit [DecidableEq Q] [DecidableEq L] in
theorem nodup_skel_fst (hP : (P.map Prod.fst).Nodup) :
    ((CSSTower.skel P).map Prod.fst).Nodup := by
  rwa [CSSTower.map_fst_skel]

theorem lead_cons (hP : (P.map Prod.fst).Nodup) (p : Pic) (φ : Site P β g tw → CSSTower.PF)
    (k : CSSTower.Lnk P) : lead p φ (BitTower.Link.cons k) k.val.2 = ecVal p φ k := by
  have h : ∃ k' : CSSTower.Lnk P, BitTower.Link.cons k' = BitTower.Link.cons k ∧
      k'.val.2 = k.val.2 := ⟨k, rfl, rfl⟩
  rw [lead, dite_eq_left h]
  congr 1
  exact BitTower.link_eq_of_cons_eq (nodup_skel_fst hP) h.choose_spec.2 h.choose_spec.1

theorem trail_link (p : Pic) (φ : Site P β g tw → CSSTower.PF) {l : L} {q : Q}
    (hk : BitTower.IsLink (CSSTower.skel P) (l, q)) : trail p φ l q = ecVal p φ ⟨(l, q), hk⟩ :=
  dite_eq_left hk

/-- **The defect of a location** in the picture `p`: the fault of `C` that reproduces the
simulation of the location with the faults `φ`. In the `Z` picture the control and the target of a
`CNOT` are exchanged. -/
noncomputable def defect (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) :
    CSSTower.Op Q → CSSTower.PF
  | .prep q =>
    ((if p.basis (β l) then false else dfO p 0 (gadVal p φ 0 l) (trail p φ l q), false), false)
  | .cnot a c _ => match p with
    | .X => ((dfO .X (lead .X φ l a) (gadVal .X φ 0 l % 16) (trail .X φ l a),
        dfT .X (lead .X φ l a) (lead .X φ l c) (gadVal .X φ 0 l >>> 4) (trail .X φ l c)), false)
    | .Z => ((dfT .Z (lead .Z φ l c) (lead .Z φ l a) (gadVal .Z φ 0 l % 16) (trail .Z φ l a),
        dfO .Z (lead .Z φ l c) (gadVal .Z φ 0 l >>> 4) (trail .Z φ l c)), false)
  | .wait q => ((dfO p (lead p φ l q) (gadVal p φ 0 l) (trail p φ l q), false), false)
  | .meas q =>
    ((false, false), if p.basis (β l) then false else dfO p (lead p φ l q) (gadVal p φ 0 l) 0)

/-- **The random bit of a location** in the picture `p`: a preparation gives its block a random
logical value, read by the decoder. The random bit of any other location has no effect; here it is
the one of the first location of the gadget. -/
noncomputable def tapeOf (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (l : L) : CSSTower.Op Q → Bool
  | .prep q => dfO p 0 (gadVal p φ ω l) (trail p φ l q)
  | _ => if h : 0 < (gadAt P β g tw l).length then ω (DagExRec.Site.gad l ⟨0, h⟩) else false

/-! ### The exact simulation -/

/-- **The invariant** before the locations `rest`: the decoded record is the record of `C`, and on
every qubit that is used again the logical value of the block is the bit of `C`, and the state of
the decoder is the one after the last EC gadget. -/
def Inv (p : Pic) (φ : Site P β g tw → CSSTower.PF) (rest : List (L × CSSTower.Op Q))
    (sC : CSSTower.PSt Q L) (sF : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw))
    (tr : (Q → ℕ × ℕ × ℕ) × (L → Bool)) : Prop :=
  (∀ l, p.basis (β l) = false → sC.r l = tr.2 l) ∧
    ∀ q j, BitTower.firstUse (CSSTower.skel rest) q = some j →
      sC.v q = logic (cls (wd sF q)) (tr.1 q) ∧
        ((cls (wd sF q) ^^^ (tr.1 q).1) % 8, (tr.1 q).2) = hd p (lead p φ j q)

/-- **The end of one step**: the invariant is kept if the trailing EC gadgets give every outgoing
block the bit of `C`. -/
theorem inv_finish (hP : (P.map Prod.fst).Nodup) {p : Pic} {φ : Site P β g tw → CSSTower.PF}
    {ω : Site P β g tw → Bool} {pre rest : List (L × CSSTower.Op Q)} {l : L} {op : CSSTower.Op Q}
    {sC sC' : CSSTower.PSt Q L} {sF : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)}
    {tr : (Q → ℕ × ℕ × ℕ) × (L → Bool)} {r' : Site P β g tw → Bool}
    (hpre : pre ++ (l, op) :: rest = P) (hinv : Inv p φ ((l, op) :: rest) sC sF tr)
    (hr : ∀ s ∈ (blkProg P β g tw (l, op)).map Prod.fst, r' s =
      (CSSTower.run (bas P β g tw p) (blkProg P β g tw (l, op)) φ ω sF).r s)
    (hreg : ∀ l', p.basis (β l') = false → sC'.r l' = (trGad P p (β l) l r' tr op).2 l')
    (hloc : ∀ q, q ∉ op.supp → sC'.v q = sC.v q ∧ (trGad P p (β l) l r' tr op).1 q = tr.1 q)
    (hout : ∀ q ∈ op.supp, BitTower.IsLink (CSSTower.skel P) (l, q) → ∀ c' r,
      EcStep (trail p φ l q) (cls (wd (CSSTower.run (bas P β g tw p) (gadProg P β g tw l) φ ω sF)
        q)) c' r → sC'.v q = logic c' (nx p r ((trGad P p (β l) l r' tr op).1 q)) ∧
        ((c' ^^^ (nx p r ((trGad P p (β l) l r' tr op).1 q)).1) % 8,
          (nx p r ((trGad P p (β l) l r' tr op).1 q)).2) = hd p (trail p φ l q)) :
    Inv p φ rest sC' (CSSTower.run (bas P β g tw p) (blkProg P β g tw (l, op)) φ ω sF)
      (trStep P p r' tr (l, op)) := by
  have hx : (l, op) ∈ P := hpre ▸ by simp
  refine ⟨hreg, fun q j hj => ?_⟩
  have hsub : ∀ s ∈ (DagExRec.trailingECs (ecProg P β g tw) l op.supp).map Prod.fst, r' s =
      (CSSTower.run (bas P β g tw p) (DagExRec.trailingECs (ecProg P β g tw) l op.supp) φ ω
        (CSSTower.run (bas P β g tw p) (gadProg P β g tw l) φ ω sF)).r s := fun s hs => by
    rw [hr s (by rw [blkProg, List.map_append]; exact List.mem_append_right _ hs), blkProg,
      CSSTower.run_append]
  obtain ⟨h1, h2⟩ := trail_run p φ ω l r' op.supp (CSSTower.Op.supp_nodup op)
    (CSSTower.run (bas P β g tw p) (gadProg P β g tw l) φ ω sF)
    (trGad P p (β l) l r' tr op).1 hsub q
  rw [blkProg, CSSTower.run_append]
  change _ = logic _ (trEcs P p l r' (trGad P p (β l) l r' tr op).1 op.supp q) ∧
    ((_ ^^^ (trEcs P p l r' (trGad P p (β l) l r' tr op).1 op.supp q).1) % 8,
      (trEcs P p l r' (trGad P p (β l) l r' tr op).1 op.supp q).2) = _
  by_cases hq : q ∈ op.supp
  · obtain ⟨hk, hc⟩ := CSSTower.link_of hP hpre hq hj
    obtain ⟨r, hE, hT⟩ := h2 hq hk
    have hy := trail_link p φ hk
    rw [hT, ← hc, show lead p φ _ q = ecVal p φ ⟨(l, q), hk⟩ from lead_cons hP p φ ⟨(l, q), hk⟩,
      ← hy]
    exact hout q hq hk _ r (hy ▸ hE)
  · obtain ⟨h3, h4⟩ := h1 hq
    obtain ⟨h5, h6⟩ := hloc q hq
    rw [h3, h4, h5, h6, wd_gadProg hP hx p φ ω sF hq]
    exact hinv.2 q j (by rw [CSSTower.firstUse_skel_cons, ite_eq_right hq, hj])

/-- What the invariant gives on the qubits of the next location. -/
theorem Inv.head {p : Pic} {φ : Site P β g tw → CSSTower.PF} {rest : List (L × CSSTower.Op Q)}
    {l : L} {op : CSSTower.Op Q} {sC : CSSTower.PSt Q L}
    {sF : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)} {tr : (Q → ℕ × ℕ × ℕ) × (L → Bool)}
    (hinv : Inv p φ ((l, op) :: rest) sC sF tr) {q : Q} (hq : q ∈ op.supp) :
    sC.v q = logic (cls (wd sF q)) (tr.1 q) ∧
      ((cls (wd sF q) ^^^ (tr.1 q).1) % 8, (tr.1 q).2) = hd p (lead p φ l q) :=
  hinv.2 q l (by rw [CSSTower.firstUse_skel_cons, ite_eq_left hq])

/-- In the picture of its basis a preparation gadget has no random bit. -/
theorem gadVal_prep (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} (hj : (l, .prep q) ∈ P)
    {p : Pic} (hb : p.basis (β l) = false) (φ : Site P β g tw → CSSTower.PF)
    (ω : Site P β g tw → Bool) : gadVal p φ ω l = gadVal p φ 0 l := by
  refine gadVal_tape hP hj ?_ φ ω
  have h := ((prep_check tw (β l)).2 p (by cases p <;> simp)).2
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
  refine List.all_eq_true.mpr fun t ht => ?_
  have h1 : t.2.2.2 ∈ List.replicate 7 0 := by
    rw [← h]
    exact List.mem_map_of_mem (f := (·.2.2.2)) ht
  simpa using (List.mem_replicate.mp h1).2

/-- **One step of the simulation**: a location of `C` with its defect and its random bit, and the
part of `FT(C)` that replaces it, keep the invariant. -/
theorem inv_step (hP : (P.map Prod.fst).Nodup)
    (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ P → β l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ P → ¬ BitTower.IsLink (CSSTower.skel P) (l, q))
    {p : Pic} {φ : Site P β g tw → CSSTower.PF}
    {ω : Site P β g tw → Bool} {pre rest : List (L × CSSTower.Op Q)} {l : L} {op : CSSTower.Op Q}
    {sC : CSSTower.PSt Q L} {sF : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)}
    {tr : (Q → ℕ × ℕ × ℕ) × (L → Bool)} {r' : Site P β g tw → Bool}
    (hpre : pre ++ (l, op) :: rest = P) (hinv : Inv p φ ((l, op) :: rest) sC sF tr)
    (hr : ∀ s ∈ (blkProg P β g tw (l, op)).map Prod.fst, r' s =
      (CSSTower.run (bas P β g tw p) (blkProg P β g tw (l, op)) φ ω sF).r s) :
    Inv p φ rest (CSSTower.step (p.basis (β l)) l op (defect p φ l op) (tapeOf p φ ω l op) sC)
      (CSSTower.run (bas P β g tw p) (blkProg P β g tw (l, op)) φ ω sF)
      (trStep P p r' tr (l, op)) := by
  have hx : (l, op) ∈ P := hpre ▸ by simp
  cases op with
  | prep q =>
    have hst : ∀ b, (CSSTower.step b l (.prep q) (defect p φ l (.prep q))
        (tapeOf p φ ω l (.prep q)) sC).r = sC.r := fun b => by cases b <;> rfl
    refine inv_finish hP hpre hinv hr (fun l' hl' => by rw [hst]; exact hinv.1 l' hl')
      (fun q' hq' => ⟨CSSTower.step_v_of_notMem hq', Function.update_of_ne ?_ _ _⟩)
      fun q' hq' hk c' r hE => ?_
    · simpa [CSSTower.Op.supp] using hq'
    · obtain rfl : q' = q := by simpa [CSSTower.Op.supp] using hq'
      rw [gad_prep hP hx] at hE
      obtain ⟨h1, h2⟩ := logic_dfO_fresh (p := p) hE.1 hE.2.1 hE.2.2
      simp only [trGad, Function.update_self]
      refine ⟨?_, h2⟩
      rw [h1]
      simp only [CSSTower.step, Function.update_self, defect, tapeOf, Bool.add_eq_xor]
      cases hb : p.basis (β l)
      · rw [gadVal_prep hP hx hb φ ω]
        exact Bool.false_xor _
      · simp
  | wait q =>
    refine inv_finish hP hpre hinv hr hinv.1
      (fun q' hq' => ⟨CSSTower.step_v_of_notMem hq', rfl⟩) fun q' hq' hk c' r hE => ?_
    obtain rfl : q' = q := by simpa [CSSTower.Op.supp] using hq'
    obtain ⟨h3, h4⟩ := hinv.head hq'
    rw [gad_wait hP hx] at hE
    obtain ⟨h1, h2⟩ := logic_dfO h4 hE.1 hE.2.1 hE.2.2
    refine ⟨?_, h2⟩
    rw [show (trGad P p (β l) l r' tr (.wait q')).1 q' = tr.1 q' from rfl, h1, ← h3]
    simp only [CSSTower.step, Function.update_self, defect, Bool.add_eq_xor]
  | meas q =>
    refine inv_finish hP hpre hinv hr (fun l' hl' => ?_)
      (fun q' hq' => ⟨CSSTower.step_v_of_notMem hq', by rw [trGad]; split_ifs <;> rfl⟩)
      fun q' hq' hk => ?_
    · by_cases hll : l' = l
      · subst hll
        obtain ⟨h3, h4⟩ := hinv.head (q := q) (by simp [CSSTower.Op.supp])
        have hrec : measRec p r' l' = measRec p
            (CSSTower.run (bas P β g tw p) (gadProg P β g tw l') φ ω sF).r l' :=
          measRec_congr fun i => by
            rw [hr, blkProg, CSSTower.run_append, CSSTower.run_r_of_notMem fun hm => ?_]
            · obtain ⟨k, e, -, -, -, he⟩ :=
                (DagExRec.mem_trailingECs (ecProg_fst β g tw)).mp hm
              exact DagExRec.Site.ec_ne_gad _ _ _ _ he.symm
            · rw [blkProg, List.map_append, gadProg_fst]
              exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
        simp only [trGad, hl', Bool.false_eq_true, ↓reduceIte, Function.update_self,
          CSSTower.step, defect, Bool.add_eq_xor]
        rw [hrec, gad_meas hP hx hl', logic_dfO_zero h4, h3]
      · rw [CSSTower.step_r_of_ne hll, hinv.1 l' hl', trGad]
        split_ifs
        · rfl
        · exact (Function.update_of_ne hll _ _).symm
    · obtain rfl : q' = q := by simpa [CSSTower.Op.supp] using hq'
      exact absurd hk (hms l q' hx)
  | cnot a c hac =>
    have hβ : β l = false := hcn l a c hac hx
    have hst : ∀ b, (CSSTower.step b l (.cnot a c hac) (defect p φ l (.cnot a c hac))
        (tapeOf p φ ω l (.cnot a c hac)) sC).r = sC.r := fun b => by cases b <;> rfl
    obtain ⟨ha1, ha2⟩ := hinv.head (q := a) (by simp [CSSTower.Op.supp])
    obtain ⟨hc1, hc2⟩ := hinv.head (q := c) (by simp [CSSTower.Op.supp])
    cases p with
    | X =>
      have htr : trGad P .X (β l) l r' tr (.cnot a c hac) = (Function.update tr.1 c
          ((tr.1 c).1 ^^^ (tr.1 a).1, (tr.1 c).2.1, (tr.1 a).2.1), tr.2) := by
        rw [hβ]; rfl
      refine inv_finish hP hpre hinv hr
        (fun l' hl' => by rw [hst, htr]; exact hinv.1 l' hl')
        (fun q' hq' => ⟨CSSTower.step_v_of_notMem hq', ?_⟩) fun q' hq' hk c' r hE => ?_
      · rw [htr]
        exact Function.update_of_ne (by simp_all [CSSTower.Op.supp]) _ _
      · obtain ⟨hga, hgc⟩ := gad_cnot_x hP hx φ ω sF
        rw [htr, hβ]
        simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · rw [hga] at hE
          obtain ⟨h1, h2⟩ := logic_dfO ha2 hE.1 hE.2.1 hE.2.2
          simp only [Function.update_of_ne hac]
          refine ⟨?_, h2⟩
          rw [h1, ← ha1]
          simp only [CSSTower.step, Pic.basis, Bool.false_eq_true, ↓reduceIte,
            Function.update_of_ne hac, Function.update_self, defect, Bool.add_eq_xor]
        · rw [hgc] at hE
          obtain ⟨h1, h2⟩ := logic_dfT ha2 hc2 hE.1 hE.2.1 hE.2.2
          simp only [Function.update_self]
          refine ⟨?_, h2⟩
          rw [h1, ← ha1, ← hc1]
          simp only [CSSTower.step, Pic.basis, Bool.false_eq_true, ↓reduceIte,
            Function.update_self, defect, Bool.add_eq_xor]
    | Z =>
      have htr : trGad P .Z (β l) l r' tr (.cnot a c hac) = (Function.update tr.1 a
          ((tr.1 a).1 ^^^ (tr.1 c).1, (tr.1 a).2.1, (tr.1 c).2.1), tr.2) := by
        rw [hβ]; rfl
      refine inv_finish hP hpre hinv hr
        (fun l' hl' => by rw [hst, htr]; exact hinv.1 l' hl')
        (fun q' hq' => ⟨CSSTower.step_v_of_notMem hq', ?_⟩) fun q' hq' hk c' r hE => ?_
      · rw [htr]
        exact Function.update_of_ne (by simp_all [CSSTower.Op.supp]) _ _
      · obtain ⟨hga, hgc⟩ := gad_cnot_z hP hx φ ω sF
        rw [htr, hβ]
        simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · rw [hga] at hE
          obtain ⟨h1, h2⟩ := logic_dfT hc2 ha2 hE.1 hE.2.1 hE.2.2
          simp only [Function.update_self]
          refine ⟨?_, h2⟩
          rw [h1, ← ha1, ← hc1]
          simp only [CSSTower.step, Pic.basis, Bool.not_false, ↓reduceIte,
            Function.update_of_ne hac, Function.update_self, defect, Bool.add_eq_xor]
        · rw [hgc] at hE
          obtain ⟨h1, h2⟩ := logic_dfO hc2 hE.1 hE.2.1 hE.2.2
          simp only [Function.update_of_ne hac.symm]
          refine ⟨?_, h2⟩
          rw [h1, ← hc1]
          simp only [CSSTower.step, Pic.basis, Bool.not_false, ↓reduceIte,
            Function.update_self, defect, Bool.add_eq_xor]

/-- The defect of the location `l` of the program. -/
noncomputable def defectAt (p : Pic) (φ : Site P β g tw → CSSTower.PF) (l : L) : CSSTower.PF :=
  match P.lookup l with
  | some op => defect p φ l op
  | none => 0

/-- The random bit of the location `l` of the program. -/
noncomputable def tapeAt (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool)
    (l : L) : Bool :=
  match P.lookup l with
  | some op => tapeOf p φ ω l op
  | none => false

theorem inv_init (hP : (P.map Prod.fst).Nodup) (p : Pic) (φ : Site P β g tw → CSSTower.PF) :
    Inv p φ P 0 0 (fun _ => (0, 0, 0), fun _ => false) := by
  refine ⟨fun _ _ => rfl, fun q j hj => ?_⟩
  have h0 : cls (wd (0 : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw)) q) = 0 := by
    refine xsum_eq_zero fun x hx => ?_
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    rfl
  have h1 : lead p φ j q = 0 := by
    refine dite_eq_right fun h => ?_
    obtain ⟨k, hk, rfl⟩ := h
    have hn := BitTower.Link.nextUse_eq k
    have h2 := BitTower.lpos_lt_of_nextUse (nodup_skel_fst hP) hn
    have h3 := BitTower.lpos_firstUse_le (nodup_skel_fst hP) hj k.property.1
    rw [hk] at h2
    omega
  rw [h0, h1]
  exact ⟨(show logic 0 (0, 0, 0) = false by decide).symm, by cases p <;> rfl⟩

/-- **The decoded record is the record of `C` with the defects**: for the faults `φ` in the picture
`p` and every tape `ω` of `FT(C)`. -/
theorem run_exact (hP : (P.map Prod.fst).Nodup)
    (hcn : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ P → β l = false)
    (hms : ∀ l q, (l, CSSTower.Op.meas q) ∈ P → ¬ BitTower.IsLink (CSSTower.skel P) (l, q))
    (p : Pic) (φ : Site P β g tw → CSSTower.PF) (ω : Site P β g tw → Bool) {l : L}
    (hl : p.basis (β l) = false) :
    track P p (CSSTower.run (bas P β g tw p) (ftProg P β g tw) φ ω 0).r l =
      (CSSTower.run (fun l => p.basis (β l)) P (defectAt p φ) (tapeAt p φ ω) 0).r l := by
  have key : ∀ (rest pre : List (L × CSSTower.Op Q)), pre ++ rest = P →
      ∀ (sC : CSSTower.PSt Q L) (sF : CSSTower.PSt (CSSTower.FQ P) (Site P β g tw))
        (tr : (Q → ℕ × ℕ × ℕ) × (L → Bool)) (r' : Site P β g tw → Bool), Inv p φ rest sC sF tr →
      (r' = (CSSTower.run (bas P β g tw p) (rest.flatMap (blkProg P β g tw)) φ ω sF).r) →
      (CSSTower.run (fun l => p.basis (β l)) rest (defectAt p φ) (tapeAt p φ ω) sC).r l =
        (rest.foldl (trStep P p r') tr).2 l := by
    intro rest
    induction rest with
    | nil => exact fun _ _ sC _ tr _ hinv _ => hinv.1 l hl
    | cons x rest ih =>
      intro pre hpre sC sF tr r' hinv hr'
      obtain ⟨l₀, op⟩ := x
      have hx : (l₀, op) ∈ P := hpre ▸ by simp
      have hD : defectAt p φ l₀ = defect p φ l₀ op := by
        rw [defectAt, Compile.lookup_eq_of_mem hP hx]
      have hT : tapeAt p φ ω l₀ = tapeOf p φ ω l₀ op := by
        rw [tapeAt, Compile.lookup_eq_of_mem hP hx]
      rw [CSSTower.run_cons, List.foldl_cons, hD, hT]
      refine ih (pre ++ [(l₀, op)]) (by simpa using hpre) _ _ _ r'
        (inv_step hP hcn hms hpre hinv (ω := ω) fun s hs => ?_) ?_
      · rw [hr', List.flatMap_cons, CSSTower.run_append, CSSTower.run_r_of_notMem
          (CSSTower.block_notMem_rest hP hpre
            (fun x y _ _ h s hs => blkProg_disjoint β g tw h hs) s hs)]
      · rw [hr', List.flatMap_cons, CSSTower.run_append]
  exact (key P [] rfl 0 0 _ _ (inv_init hP p φ) rfl).symm

end Grid

end AGP
