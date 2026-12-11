/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputBorn
import FTQCLean.FT.Tower.PhaseCodeAdaptive

/-!
# The phase code in time order: a causal decoder and the Born rule with chosen gadgets

Gottesman's Section 15.7.2 runs the phase code below a general code. When the logical circuit
has classical feed-forward (the `T` gate by injection with its `S` correction, Section 13.2),
the controller of the bottom of the tower reads the physical outcomes of the phase code, decodes
the logical record in time order and chooses the later gadgets on it. On the phase code a choice
of basis is a choice of **gadget**: the `X` measurement of a block is its transversal `X`
measurement, the `Z` measurement a parity ancilla with three `CNOT`s (`PhaseTower.measOpL`); the
two preparations differ in the same way. So the physical circuit run by the controller is a
circuit whose *operations* (not only its bases) depend on earlier outcomes. This file proves the
two facts that make such a controller physical:

* **the decoder of `PFT(D)` reads the record in time order** (`PhaseCausal.decR_causal`): if the
  program of `D` is sorted by a rank `f`, the decoded record of `D` at `l` depends only on the
  bases of the locations of rank at most `f l` and on the outcomes of the sites of `PFT(D)` owned
  by them (the frames of the EC gadgets, `PhaseTower.trackZ`, are carried forward only);
* **the Born rule with causally chosen operations is normalized**
  (`PhaseCausal.sum_adaptiveP`): for a family of CSS programs on the same labels, the operation
  and basis of every location depending only on the records of the locations of smaller rank,
  the Born probabilities of the records, each computed in the program chosen on that record, sum
  to `tr ρ`. This extends `CSSInput.sum_adaptive_recDistI` (bases only).

From these, `PhaseCausal.PBot` is the bottom of a tower over the phase code: a CSS circuit
whose bases are chosen on a logical record, simulated by `PFT`, with the controller decoding the
logical record from the physical record in time order (`PBot.dec`, the unique fixed point of a
causal decoder, `PBot.dec_congr`). Its physical outcome distribution (`PBot.physLaw`) is a
probability distribution (`PBot.isProbDist_physLaw`) and equals the outcome distribution summed
over logical records slice by slice (`PBot.lawG_const`), which is what the level reductions
compute.

## Main statements

* `PhaseCausal.foldl_causal`: a generic time-order lemma for decoders written as folds.
* `PhaseCausal.trackZ_causal`, `PhaseCausal.trackX_causal`, `PhaseCausal.decR_causal`,
  `PhaseCausal.pairwise_ftProg`, `PhaseCausal.mem_ftProg_of`.
* `PhaseCausal.sum_adaptiveO`, `PhaseCausal.sum_adaptiveP` (**Born rule with causally chosen
  operations**).
* `PhaseCausal.recDistI_css`: on a CSS circuit of `STower` the Born rule of `MTower` is that of
  `CSSInput`.
* `PhaseCausal.PBot`, `PBot.dec`, `PBot.dec_congr`, `PBot.isProbDist_physLaw`,
  `PBot.lawG_const`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Section 13.2 (classically controlled corrections), Section 12.5.2
(the Pauli frame), Section 2.3 (the Born rule).
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhaseCausal

open PhaseTower
open CSSTower (Op Fault Circuit Lnk skel)

/-! ### Folds read in time order -/

section Fold

variable {L S X α : Type}

/-- **A fold read in time order.** Two folds along a list sorted by `f` whose steps write the
cell `rd · j` only at the key `j` of the step, and agree on the steps of rank at most `f l`, end
with the same cell `l`. -/
theorem foldl_causal (f : L → ℕ) (key : X → L) (rd : S → L → α) (stp stp' : S → X → S)
    (hne : ∀ s x j, j ≠ key x → rd (stp s x) j = rd s j)
    (hne' : ∀ s x j, j ≠ key x → rd (stp' s x) j = rd s j) (l : L) :
    ∀ (xs : List X), xs.Pairwise (fun x y => f (key x) ≤ f (key y)) →
      (∀ x ∈ xs, f (key x) ≤ f l → ∀ s, stp s x = stp' s x) →
      ∀ t t' : S, (t = t' ∨ (rd t l = rd t' l ∧ ∀ x ∈ xs, f l < f (key x))) →
      rd (xs.foldl stp t) l = rd (xs.foldl stp' t') l
  | [], _, _, t, t', ht => by
    rcases ht with h | ⟨h, -⟩
    · subst h; rfl
    · exact h
  | x :: xs, hs, hag, t, t', ht => by
    rw [List.pairwise_cons] at hs
    simp only [List.foldl_cons]
    refine foldl_causal f key rd stp stp' hne hne' l xs hs.2
      (fun y hy => hag y (List.mem_cons_of_mem _ hy)) _ _ ?_
    by_cases hfx : f (key x) ≤ f l
    · rcases ht with h | ⟨-, hlt⟩
      · rw [h]
        exact Or.inl (hag x List.mem_cons_self hfx t')
      · exact absurd (hlt x List.mem_cons_self) (Nat.not_lt.mpr hfx)
    · have hk : l ≠ key x := fun he => hfx (he ▸ le_rfl)
      have hlx : f l < f (key x) := Nat.lt_of_not_le hfx
      refine Or.inr ⟨?_, fun y hy => Nat.lt_of_lt_of_le hlx (hs.1 y hy)⟩
      rw [hne _ _ _ hk, hne' _ _ _ hk]
      rcases ht with h | ⟨h, -⟩
      · rw [h]
      · exact h

end Fold

/-! ### The decoder of `PFT(D)` reads the record in time order -/

section Decoder

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trEcsZ_reg (l : L) (r : PSite P → Bool) :
    ∀ (qs : List Q) (tr : TrZ Q L), (trEcsZ P l r tr qs).reg = tr.reg
  | [], _ => rfl
  | q :: qs, tr => by
    simp only [trEcsZ, List.foldl_cons]
    rw [show qs.foldl _ _ = trEcsZ P l r _ qs from rfl, trEcsZ_reg l r qs]
    split_ifs <;> rfl

theorem trStepZ_reg_ne (β : L → Bool) (r : PSite P → Bool) (tr : TrZ Q L) (x : L × Op Q)
    {j : L} (hj : j ≠ x.1) : (trStepZ P β r tr x).reg j = tr.reg j := by
  obtain ⟨l, op⟩ := x
  simp only [trStepZ, trEcsZ_reg]
  cases op with
  | meas q =>
    simp only [trGadZ]
    split_ifs
    · exact Function.update_of_ne hj _ _
    · rfl
  | prep q => rfl
  | cnot a c h => simp only [trGadZ]; split_ifs <;> rfl
  | wait q => rfl

theorem trEcsZ_congr (l : L) {r r' : PSite P → Bool}
    (h : ∀ (k : Lnk P) e, k.val.1 = l → r (pe P k e) = r' (pe P k e)) (qs : List Q)
    (tr : TrZ Q L) : trEcsZ P l r tr qs = trEcsZ P l r' tr qs := by
  have hF : (fun (tr : TrZ Q L) q => if hk : BitTower.IsLink (skel P) (l, q) then
      trECZ P ⟨(l, q), hk⟩ r tr else tr) = (fun (tr : TrZ Q L) q =>
        if hk : BitTower.IsLink (skel P) (l, q) then trECZ P ⟨(l, q), hk⟩ r' tr else tr) := by
    funext tr q
    split_ifs with hk
    · have he : ecRec P ⟨(l, q), hk⟩ r = ecRec P ⟨(l, q), hk⟩ r' :=
        funext fun i => h _ _ rfl
      simp only [trECZ, he]
    · rfl
  unfold trEcsZ
  rw [hF]

/-- **The decoder step of the Z picture through the block of `x` reads the records of that
block and the basis of `x` only.** -/
theorem trStepZ_congr {β β' : L → Bool} {r r' : PSite P → Bool} (tr : TrZ Q L)
    (x : L × Op Q) (hb : β x.1 = β' x.1) (hr : ∀ s, owner P s = x.1 → r s = r' s) :
    trStepZ P β r tr x = trStepZ P β' r' tr x := by
  obtain ⟨l, op⟩ := x
  simp only at hb hr
  have hg : trGadZ P (β' l) l r tr op = trGadZ P (β' l) l r' tr op := by
    cases op with
    | meas q =>
      have hm : gRec P l r = gRec P l r' := funext fun i => hr _ rfl
      simp only [trGadZ, hm]
    | _ => rfl
  simp only [trStepZ]
  rw [hb, hg]
  exact trEcsZ_congr l (fun k e hk => hr _ hk) _ _

theorem trStepX_reg_ne (β : L → Bool) (r : PSite P → Bool) (reg : L → Bool) (x : L × Op Q)
    {j : L} (hj : j ≠ x.1) : trStepX P β r reg x j = reg j := by
  obtain ⟨l, op⟩ := x
  cases op with
  | meas q =>
    simp only [trStepX, trGadX]
    split_ifs
    · rfl
    · exact Function.update_of_ne hj _ _
  | _ => rfl

theorem trStepX_congr {β β' : L → Bool} {r r' : PSite P → Bool} (reg : L → Bool)
    (x : L × Op Q) (hb : β x.1 = β' x.1) (hr : ∀ s, owner P s = x.1 → r s = r' s) :
    trStepX P β r reg x = trStepX P β' r' reg x := by
  obtain ⟨l, op⟩ := x
  simp only at hb hr
  cases op with
  | meas q => simp only [trStepX, trGadX, hb, hr (pg P l 6) rfl]
  | _ => rfl

variable (f : L → ℕ)

/-- **The decoder of the Z picture is causal**: if the program is sorted by `f`, the decoded
record at `l` depends only on the bases and the records of the blocks of the locations `x` with
`f x ≤ f l`. -/
theorem trackZ_causal (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) {β β' : L → Bool}
    {r r' : PSite P → Bool} (l : L)
    (h : ∀ x ∈ P, f x.1 ≤ f l → β x.1 = β' x.1 ∧ ∀ s, owner P s = x.1 → r s = r' s) :
    (trackZ P β r).reg l = (trackZ P β' r').reg l :=
  foldl_causal f Prod.fst TrZ.reg (trStepZ P β r) (trStepZ P β' r')
    (fun _ x _ hj => trStepZ_reg_ne β r _ x hj) (fun _ x _ hj => trStepZ_reg_ne β' r' _ x hj) l
    P hs (fun x hx hfx t => trStepZ_congr t x (h x hx hfx).1 (h x hx hfx).2) _ _ (Or.inl rfl)

/-- **The decoder of the X picture is causal.** -/
theorem trackX_causal (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) {β β' : L → Bool}
    {r r' : PSite P → Bool} (l : L)
    (h : ∀ x ∈ P, f x.1 ≤ f l → β x.1 = β' x.1 ∧ ∀ s, owner P s = x.1 → r s = r' s) :
    trackX P β r l = trackX P β' r' l :=
  foldl_causal f Prod.fst (fun reg => reg) (trStepX P β r) (trStepX P β' r')
    (fun _ x _ hj => trStepX_reg_ne β r _ x hj) (fun _ x _ hj => trStepX_reg_ne β' r' _ x hj) l
    P hs (fun x hx hfx t => trStepX_congr t x (h x hx hfx).1 (h x hx hfx).2) _ _ (Or.inl rfl)

/-- The bases of the sites of `PFT(D)` are those of their owners. -/
theorem ftBasis_congr {β β' : L → Bool} (s : PSite P) (h : β (owner P s) = β' (owner P s)) :
    ftBasis P β s = ftBasis P β' s := by
  rcases s with ⟨k, e⟩ | ⟨l, g⟩
  · rfl
  · change gBasis (β l) g = gBasis (β' l) g
    rw [show β l = β' l from h]

/-- **The decoder of `PFT(D)` is causal**: if the program of `D` is sorted by `f`, the decoded
record of `D` at `l` depends only on the bases of the locations of rank at most `f l` and on the
outcomes of the sites owned by them. -/
theorem decR_causal (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) {β β' : L → Bool}
    {r r' : PSite P → Bool} (l : L) (hb : ∀ y : L, f y ≤ f l → β y = β' y)
    (hr : ∀ s, f (owner P s) ≤ f l → r s = r' s) :
    PhaseInput.decR P β r l = PhaseInput.decR P β' r' l := by
  have hm : ∀ c, ∀ x ∈ P, f x.1 ≤ f l → β x.1 = β' x.1 ∧ ∀ s, owner P s = x.1 →
      mask P (ftBasis P β) c r s = mask P (ftBasis P β') c r' s := by
    intro c x _ hx
    refine ⟨hb x.1 hx, fun s hs => ?_⟩
    have hs' : f (owner P s) ≤ f l := hs ▸ hx
    simp only [mask, ftBasis_congr s (hb _ hs'), hr s hs']
  unfold PhaseInput.decR
  rw [hb l le_rfl]
  split_ifs
  · exact trackZ_causal f hs l (hm true)
  · exact trackX_causal f hs l (hm false)

/-- **The program of `PFT(D)` is sorted by the rank of the owners of its sites.** -/
theorem pairwise_ftProg (β : L → Bool) (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) :
    (ftProg P β).Pairwise fun x y => f (owner P x.1) ≤ f (owner P y.1) := by
  rw [ftProg, List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, hs.imp fun {x y} hxy a ha b hb => ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    rw [owner_of_mem_block (List.mem_map_of_mem ha), owner_of_mem_block (List.mem_map_of_mem hb)]
  · rw [owner_of_mem_block (List.mem_map_of_mem ha), owner_of_mem_block (List.mem_map_of_mem hb)]
    exact hxy

/-- The block of a location depends only on its basis. -/
theorem blockProg_congr {β β' : L → Bool} (x : L × Op Q) (h : β x.1 = β' x.1) :
    blockProg P β x = blockProg P β' x := by
  simp only [blockProg, h]

/-- **A location of `PFT(D)` with the bases `β` is one with the bases `β'`** if the two agree at
its owner. -/
theorem mem_ftProg_of {β β' : L → Bool} {x : PSite P × Op (PQ P)} (hx : x ∈ ftProg P β)
    (h : β (owner P x.1) = β' (owner P x.1)) : x ∈ ftProg P β' := by
  rw [ftProg, List.mem_flatMap] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  have ho : owner P x.1 = y.1 := owner_of_mem_block (List.mem_map_of_mem hxy)
  refine ⟨y, hy, ?_⟩
  rw [← blockProg_congr y (ho ▸ h)]
  exact hxy

/-- The labels of `PFT(D)`, in order, do not depend on the bases. -/
theorem ftProg_fst (β β' : L → Bool) :
    (ftProg P β).map Prod.fst = (ftProg P β').map Prod.fst := by
  simp only [ftProg, List.map_flatMap, PhaseTower.blockProg_fst]

end Decoder

/-! ### The Born rule with causally chosen operations -/

section Adaptive

open CSSTower

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
theorem qupd_ne {l j : L} (hj : j ≠ l) (op : Op Q) (c : Bool) (r : L → Bool) :
    qupd l op c r j = r j := by
  cases op <;> simp [qupd, Function.update_of_ne hj]

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
theorem foldl_qupd_notMem (g : L → Bool) {P : List (L × Op Q)} {j : L}
    (hj : j ∉ P.map Prod.fst) (r₀ : L → Bool) :
    (P.foldl (fun r x => qupd x.1 x.2 (g x.1) r) r₀) j = r₀ j := by
  induction P generalizing r₀ with
  | nil => rfl
  | cons y P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    simp only [List.foldl_cons]
    rw [ih hj.2, qupd_ne hj.1]

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
/-- The record of a location of a program with distinct labels is written at that location
only. -/
theorem foldl_qupd_of_mem (g : L → Bool) {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    {x : L × Op Q} (hx : x ∈ P) (r₀ : L → Bool) :
    (P.foldl (fun r y => qupd y.1 y.2 (g y.1) r) r₀) x.1 = qupd x.1 x.2 (g x.1) r₀ x.1 := by
  induction P generalizing r₀ with
  | nil => simp at hx
  | cons y P ih =>
    rw [List.map_cons, List.nodup_cons] at hP
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact foldl_qupd_notMem g hP.1 _
    · rw [ih hP.2 hx]
      have hne : x.1 ≠ y.1 := fun he => hP.1 (he ▸ List.mem_map_of_mem hx)
      obtain ⟨l, op⟩ := x
      cases op <;> simp only [qupd, Function.update_self] <;> exact qupd_ne hne _ _ _

variable (ls : List L) (opr : (L → Bool) → L → Op Q) (bas : (L → Bool) → L → Bool)
  (rk : L → ℕ)

/-- The program with the operations chosen on the record `r`, in the order `ls`. -/
def progO (r : L → Bool) : List (L × Op Q) := ls.map fun l => (l, opr r l)

/-- **Causally chosen operations**: the order `ls` lists every label once, sorted by the rank
`rk`, and the operation and basis of every location depend only on the records of the locations
of smaller rank. -/
structure CausalO : Prop where
  nodup : ls.Nodup
  complete : ∀ l, l ∈ ls
  sorted : ls.Pairwise fun a b => rk a ≤ rk b
  op : ∀ r r' l, (∀ j, rk j < rk l → r j = r' j) → opr r l = opr r' l
  bas : ∀ r r' l, (∀ j, rk j < rk l → r j = r' j) → bas r l = bas r' l

variable {ls opr bas rk}

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem progO_fst (r : L → Bool) : (progO ls opr r).map Prod.fst = ls := by
  simp [progO, Function.comp_def]

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
theorem qrec_progO (hc : CausalO ls opr bas rk) (F : L → Fault) (r m : L → Bool) (l : L) :
    qrec (bas r) F (progO ls opr r) m l =
      qupd l (opr r l) (m l + flipOf (bas r l) (F l)) 0 l := by
  have hx : (l, opr r l) ∈ progO ls opr r := List.mem_map.mpr ⟨l, hc.complete l, rfl⟩
  have hnd : ((progO ls opr r).map Prod.fst).Nodup := by rw [progO_fst]; exact hc.nodup
  exact foldl_qupd_of_mem (fun j => m j + flipOf (bas r j) (F j)) hnd hx 0

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
theorem existsUnique_rsO [Finite L] (hc : CausalO ls opr bas rk) (F : L → Fault) (m : L → Bool) :
    ∃! r, qrec (bas r) F (progO ls opr r) m = r :=
  ATower.existsUnique_fix rk (fun r => qrec (bas r) F (progO ls opr r) m) fun r r' j h => by
    simp only [qrec_progO hc, hc.op r r' j h, hc.bas r r' j h]

variable (ls opr bas) in
/-- **The record of the branch `m` under feed-forward**: the record of `m` in the program chosen
on that record (the unique fixed point). -/
noncomputable def rsO (F : L → Fault) (m : L → Bool) : L → Bool :=
  if h : ∃ r, qrec (bas r) F (progO ls opr r) m = r then h.choose else 0

omit [Fintype Q] [DecidableEq Q] in
theorem rsO_spec (hc : CausalO ls opr bas rk) (F : L → Fault) (m : L → Bool) :
    qrec (bas (rsO ls opr bas F m)) F (progO ls opr (rsO ls opr bas F m)) m =
      rsO ls opr bas F m := by
  have h : ∃ r, qrec (bas r) F (progO ls opr r) m = r := (existsUnique_rsO hc F m).exists
  rw [rsO, dite_eq_left h]
  exact h.choose_spec

omit [Fintype Q] [DecidableEq Q] in
theorem qrecO_eq_iff (hc : CausalO ls opr bas rk) (F : L → Fault) (m r : L → Bool) :
    qrec (bas r) F (progO ls opr r) m = r ↔ r = rsO ls opr bas F m :=
  ⟨fun h => (existsUnique_rsO hc F m).unique h (rsO_spec hc F m),
    fun h => h ▸ rsO_spec hc F m⟩

omit [Fintype Q] [DecidableEq Q] in
/-- The record under feed-forward up to the rank `n` depends only on the branch up to `n`. -/
theorem rsO_congr (hc : CausalO ls opr bas rk) (F : L → Fault) {m m' : L → Bool} (n : ℕ)
    (h : ∀ i, rk i ≤ n → m i = m' i) :
    ∀ j, rk j ≤ n → rsO ls opr bas F m j = rsO ls opr bas F m' j := by
  have key : ∀ k, ∀ j, rk j = k → rk j ≤ n →
      rsO ls opr bas F m j = rsO ls opr bas F m' j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hj hjn
      rw [← rsO_spec hc F m, ← rsO_spec hc F m', qrec_progO hc, qrec_progO hc]
      have hr : ∀ i, rk i < rk j → rsO ls opr bas F m i = rsO ls opr bas F m' i :=
        fun i hi => ih (rk i) (hj ▸ hi) i rfl (by omega)
      rw [hc.op _ _ j hr, hc.bas _ _ j hr, h j hjn]
  exact fun j hj => key _ j rfl hj

omit [Fintype L] [DecidableEq L] in
theorem kprod_congr_bas {β β' : L → Bool} (F : L → Fault) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, β x.1 = β' x.1) (m : L → Bool) :
    kprod β F P m = kprod β' F P m := by
  unfold kprod
  exact foldl_congr_mem (fun x hx M => by rw [h x hx]) 1

/-- **The chain rule with causally chosen operations**: summed over all branches, the traces of
the evolved input by the Kraus operators of the first `n` locations, each in the program chosen
on the record of its branch, make `2 ^ (|L| - n) tr ρ`. -/
theorem chainO (hc : CausalO ls opr bas rk) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (F : L → Fault) :
    ∀ n ≤ ls.length,
      (∑ m : L → Bool, trace (kprod (bas (rsO ls opr bas F m)) F
          ((ls.take n).map fun l => (l, opr (rsO ls opr bas F m) l)) m * ρ *
        (kprod (bas (rsO ls opr bas F m)) F
          ((ls.take n).map fun l => (l, opr (rsO ls opr bas F m) l)) m)ᴴ)) * 2 ^ n =
        2 ^ Fintype.card L * trace ρ
  | 0, _ => by
    simp only [List.take_zero, List.map_nil, kprod, List.foldl_nil, Matrix.one_mul,
      conjTranspose_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, nsmul_eq_mul, pow_zero, mul_one]
    push_cast
    rfl
  | n + 1, hn => by
    have hlt : n < ls.length := hn
    have ih := chainO hc ρ F n hlt.le
    set l := ls[n] with hl
    have htake : ls.take (n + 1) = ls.take n ++ [l] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    have hpre : ∀ y ∈ ls.take n, rk y ≤ rk l ∧ y ≠ l := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_take] at hi
      have hi' : i < n := lt_of_lt_of_le hi (min_le_left _ _)
      rw [List.getElem_take]
      refine ⟨List.pairwise_iff_getElem.mp hc.sorted i n (by omega) hlt hi', fun he => ?_⟩
      have := (List.Nodup.getElem_inj_iff hc.nodup).mp he
      omega
    have hnot : ∀ R : L → Bool, l ∉ ((ls.take n).map fun y => (y, opr R y)).map Prod.fst := by
      intro R hm
      simp only [List.map_map, Function.comp_def, List.map_id'] at hm
      exact (hpre l hm).2 rfl
    -- the records below the rank of `l` do not see the branch at `l`
    have hrs : ∀ (m : L → Bool) (b : Bool) (j : L), rk j < rk l →
        rsO ls opr bas F (Function.update m l b) j = rsO ls opr bas F m j := by
      intro m b j hj
      refine rsO_congr hc F (rk j) (fun i hi => ?_) j le_rfl
      rw [Function.update_of_ne]
      rintro rfl
      omega
    have hag : ∀ (m : L → Bool) (b : Bool) (y : L), rk y ≤ rk l →
        opr (rsO ls opr bas F (Function.update m l b)) y = opr (rsO ls opr bas F m) y ∧
        bas (rsO ls opr bas F (Function.update m l b)) y = bas (rsO ls opr bas F m) y :=
      fun m b y hy => ⟨hc.op _ _ y fun j hj => hrs m b j (by omega),
        hc.bas _ _ y fun j hj => hrs m b j (by omega)⟩
    have hK : ∀ (m : L → Bool) (b : Bool),
        kprod (bas (rsO ls opr bas F (Function.update m l b))) F
          ((ls.take n).map fun y => (y, opr (rsO ls opr bas F (Function.update m l b)) y))
          (Function.update m l b) =
        kprod (bas (rsO ls opr bas F m)) F
          ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m := by
      intro m b
      rw [kprod_update _ _ (hnot _)]
      have hl' : ((ls.take n).map fun y =>
          (y, opr (rsO ls opr bas F (Function.update m l b)) y)) =
          (ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y) :=
        List.map_congr_left fun y hy => by rw [(hag m b y (hpre y hy).1).1]
      rw [hl']
      refine kprod_congr_bas F (fun x hx => ?_) m
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hag m b y (hpre y hy).1).2
    have hstep : ∀ m : L → Bool,
        ∑ b : Bool, trace (kprod (bas (rsO ls opr bas F (Function.update m l b))) F
          ((ls.take (n + 1)).map fun y =>
            (y, opr (rsO ls opr bas F (Function.update m l b)) y)) (Function.update m l b) * ρ *
          (kprod (bas (rsO ls opr bas F (Function.update m l b))) F
          ((ls.take (n + 1)).map fun y =>
            (y, opr (rsO ls opr bas F (Function.update m l b)) y)) (Function.update m l b))ᴴ) =
        trace (kprod (bas (rsO ls opr bas F m)) F
            ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m * ρ *
          (kprod (bas (rsO ls opr bas F m)) F
            ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m)ᴴ) := by
      intro m
      rw [htake]
      simp only [List.map_append, List.map_cons, List.map_nil, kprod_snoc,
        Function.update_self, hK, (hag m _ l le_rfl).1, (hag m _ l le_rfl).2]
      set M := kprod (bas (rsO ls opr bas F m)) F
          ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m * ρ *
        (kprod (bas (rsO ls opr bas F m)) F
          ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m)ᴴ
      set k := kraus (bas (rsO ls opr bas F m) l) (opr (rsO ls opr bas F m) l) (F l)
      have e : ∀ b, trace (k b * kprod (bas (rsO ls opr bas F m)) F
            ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m * ρ *
          (k b * kprod (bas (rsO ls opr bas F m)) F
            ((ls.take n).map fun y => (y, opr (rsO ls opr bas F m) y)) m)ᴴ) =
          trace ((k b)ᴴ * k b * M) := by
        intro b
        rw [CSSTower.conj_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simp only [e]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_kraus_conjTranspose_mul, Matrix.one_mul]
    have h2 : ∀ g : (L → Bool) → ℂ, ∑ m, ∑ b : Bool, g (Function.update m l b) =
        2 * ∑ m, g m := by
      intro g
      let e : (L → Bool) ≃ (L → Bool) :=
        ⟨fun m => Function.update m l (!m l), fun m => Function.update m l (!m l),
          fun m => by funext j; by_cases hj : j = l <;> simp [Function.update, hj],
          fun m => by funext j; by_cases hj : j = l <;> simp [Function.update, hj]⟩
      have h1 : ∀ m, ∑ b : Bool, g (Function.update m l b) = g m + g (e m) := by
        intro m
        rw [Fintype.sum_bool]
        cases hm : m l
        · simp only [e, Equiv.coe_fn_mk, hm, Bool.not_false]
          rw [show Function.update m l false = m from by
            rw [← hm]; exact Function.update_eq_self _ m]
          ring
        · simp only [e, Equiv.coe_fn_mk, hm, Bool.not_true]
          rw [show Function.update m l true = m from by
            rw [← hm]; exact Function.update_eq_self _ m]
      simp only [h1, Finset.sum_add_distrib]
      rw [Equiv.sum_comp e g]
      ring
    have h3 := h2 fun m => trace (kprod (bas (rsO ls opr bas F m)) F
        ((ls.take (n + 1)).map fun y => (y, opr (rsO ls opr bas F m) y)) m * ρ *
      (kprod (bas (rsO ls opr bas F m)) F
        ((ls.take (n + 1)).map fun y => (y, opr (rsO ls opr bas F m) y)) m)ᴴ)
    simp only [hstep] at h3
    rw [← ih, pow_succ, h3]
    ring

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem length_eq_card (hc : CausalO ls opr bas rk) : ls.length = Fintype.card L := by
  classical
  rw [← List.toFinset_card_of_nodup hc.nodup]
  congr 1
  ext l
  simp [hc.complete l]

/-- **The Born rule with causally chosen operations is normalized**: the Born probabilities of
the records, each computed in the program (operations and bases) chosen on that record, sum to
`Re tr ρ`, for every Pauli fault pattern. -/
theorem sum_adaptiveO (hc : CausalO ls opr bas rk) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (F : L → Fault) :
    ∑ r, (trace (∑ m, if qrec (bas r) F (progO ls opr r) m = r then
      kprod (bas r) F (progO ls opr r) m * ρ * (kprod (bas r) F (progO ls opr r) m)ᴴ
        else 0)).re = (trace ρ).re := by
  rw [← Complex.re_sum]
  congr 1
  simp only [Matrix.trace_sum]
  rw [Finset.sum_comm]
  have e : ∀ m : L → Bool, (∑ r, trace (if qrec (bas r) F (progO ls opr r) m = r then
      kprod (bas r) F (progO ls opr r) m * ρ * (kprod (bas r) F (progO ls opr r) m)ᴴ
        else 0)) =
      trace (kprod (bas (rsO ls opr bas F m)) F (progO ls opr (rsO ls opr bas F m)) m * ρ *
        (kprod (bas (rsO ls opr bas F m)) F (progO ls opr (rsO ls opr bas F m)) m)ᴴ) := by
    intro m
    rw [Finset.sum_eq_single (rsO ls opr bas F m) (fun r _ hr => ?_) (by simp)]
    · rw [ite_eq_left (rsO_spec hc F m)]
    · rw [ite_eq_right (fun h => hr ((qrecO_eq_iff hc F m r).mp h)), Matrix.trace_zero]
  simp only [e]
  have h := chainO hc ρ F ls.length le_rfl
  rw [List.take_length, length_eq_card hc] at h
  have hp : (2 : ℂ) ^ Fintype.card L ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_comm] at h
  exact mul_left_cancel₀ hp h

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem eq_of_mem_of_fst {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {x y : L × Op Q}
    (hx : x ∈ P) (hy : y ∈ P) (h : x.1 = y.1) : x = y :=
  List.inj_on_of_nodup_map hP hx hy h

/-- **The Born rule with causally chosen programs is normalized** (`sum_adaptiveO` for programs
given as lists): if the programs `P r` list the labels in the same order `ls` (every label once,
sorted by `rk`) and their locations and bases depend only on the records of the locations of
smaller rank, the Born probabilities of the records, each computed in the program chosen on that
record, sum to `Re tr ρ`. -/
theorem sum_adaptiveP (P : (L → Bool) → List (L × Op Q)) (hfst : ∀ r, (P r).map Prod.fst = ls)
    (hnd : ls.Nodup) (hcomp : ∀ l, l ∈ ls) (hsort : ls.Pairwise fun a b => rk a ≤ rk b)
    (hop : ∀ r r' x, x ∈ P r → (∀ j, rk j < rk x.1 → r j = r' j) → x ∈ P r')
    (hbas : ∀ r r' l, (∀ j, rk j < rk l → r j = r' j) → bas r l = bas r' l)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (F : L → Fault) :
    ∑ r, (trace (∑ m, if qrec (bas r) F (P r) m = r then
      kprod (bas r) F (P r) m * ρ * (kprod (bas r) F (P r) m)ᴴ else 0)).re = (trace ρ).re := by
  have hex : ∀ r l, ∃ o, (l, o) ∈ P r := by
    intro r l
    have hl : l ∈ (P r).map Prod.fst := (hfst r).symm ▸ hcomp l
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact ⟨x.2, hx⟩
  choose opr hopr using hex
  have hnd' : ∀ r, ((P r).map Prod.fst).Nodup := fun r => (hfst r).symm ▸ hnd
  have hP : ∀ r, P r = progO ls opr r := by
    intro r
    have e1 : P r = (P r).map fun x => (x.1, opr r x.1) := by
      conv_lhs => rw [← List.map_id (P r)]
      exact List.map_congr_left fun x hx =>
        eq_of_mem_of_fst (hnd' r) hx (hopr r x.1) rfl
    rw [e1, progO, ← hfst r, List.map_map]
    rfl
  have hc : CausalO ls opr bas rk :=
    { nodup := hnd
      complete := hcomp
      sorted := hsort
      op := fun r r' l h => by
        have hm := hop r r' (l, opr r l) (hopr r l) h
        exact (congrArg Prod.snd (eq_of_mem_of_fst (hnd' r') hm (hopr r' l) rfl) :)
      bas := hbas }
  simp only [hP]
  exact sum_adaptiveO hc ρ F

end Adaptive

/-! ### The Born rule of `MTower` on CSS circuits -/

section Bridge

open CSSTower

variable {Out : Type}

theorem skraus_css {Q : Type} [Fintype Q] [DecidableEq Q] (β d : Bool) (op : Op Q) (f : Fault)
    (m : Bool) : STower.skraus β false false d op f m = kraus β op f m := by
  cases op <;> rfl

/-- **On a CSS circuit of `STower` the Born rule of `MTower` is that of `CSSInput`.** -/
theorem recDistI_css (D : STower.Circuit Out) (hD : PhaseInput.IsCSS D)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (F : D.L → Fault) (r : D.L → Bool) :
    MTower.recDistI D ρ F r = CSSInput.recDistI D.toHCircuit.toCircuit ρ F r := by
  have hK : ∀ m, D.krausOf F m = D.toHCircuit.toCircuit.krausOf F m := by
    intro m
    unfold STower.Circuit.krausOf CSSTower.Circuit.krausOf STower.skprod kprod
    exact foldl_congr_mem (fun x _ M => by rw [(hD x.1).1, (hD x.1).2, skraus_css]) 1
  unfold MTower.recDistI CSSInput.recDistI
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hK]
  change (if D.toHCircuit.toCircuit.qrecord F m = r then _ else _) = _
  split_ifs <;> simp

theorem bornLawI_css [DecidableEq Out] (D : STower.Circuit Out) (hD : PhaseInput.IsCSS D)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (F : D.L → Fault) :
    MTower.bornLawI D ρ F = CSSInput.bornLawI D.toHCircuit.toCircuit ρ F := by
  funext x
  unfold MTower.bornLawI CSSInput.bornLawI
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [recDistI_css D hD]

end Bridge

/-! ### The bottom of a tower over the phase code, in time order -/

section Bot

open CSSTower

variable {K : Type}

variable (K) in
/-- **The bottom of a tower over the phase code**: a CSS circuit `C` (its program fixed, its
bases `β κ` and its readout `Ro κ` chosen on the logical record `κ`), the logical location
owning each location, and the input of `PFT(C)`. The slice on `κ` is `PFT` of `C` with the bases
`β κ`; since the gadgets of `PFT` depend on the bases, its operations depend on `κ`. -/
structure PBot where
  /-- The circuit simulated by the phase code (its bases and readout are not used). -/
  C : Circuit (K → Bool)
  /-- The bases on a logical record. -/
  β : (K → Bool) → C.L → Bool
  /-- The decoder of the logical record from the record of `C`. -/
  Ro : (K → Bool) → (C.L → Bool) → K → Bool
  /-- The logical location owning a location. -/
  own : C.L → K
  /-- The input of `PFT(C)`. -/
  inp : Matrix (PQ C.prog → F2) (PQ C.prog → F2) ℂ

namespace PBot

variable (b : PBot K)

/-- The circuit `C` with the bases and readout chosen on `κ`. -/
abbrev cut (κ : K → Bool) : Circuit (K → Bool) where
  Q := b.C.Q
  L := b.C.L
  prog := b.C.prog
  nodup := b.C.nodup
  complete := b.C.complete
  basis := b.β κ
  readout := b.Ro κ

/-- **The slice on the logical record `κ`**: `PFT` of the circuit with the bases chosen on
`κ`, its readout the logical record decoded through the phase-code decoder. -/
noncomputable abbrev slice (κ : K → Bool) : Circuit (K → Bool) := pft (b.cut κ)

variable (rk : K → ℕ)

/-- The invariants of a bottom: the bases are causal, the program is sorted by the ranks of the
owners, the decoder is causal, and the input is a density matrix. -/
structure Good : Prop where
  β : ∀ κ κ' l, (∀ i, rk i < rk (b.own l) → κ i = κ' i) → b.β κ l = b.β κ' l
  sorted : b.C.prog.Pairwise fun x y => rk (b.own x.1) ≤ rk (b.own y.1)
  ro : ∀ κ κ' r r' i, (∀ j, rk j < rk i → κ j = κ' j) →
    (∀ t, rk (b.own t) ≤ rk i → r t = r' t) → b.Ro κ r i = b.Ro κ' r' i
  inp : MTower.IsDensity b.inp

/-- The rank of a site of `PFT(C)`: that of the logical owner of its owner. -/
abbrev srk (s : PSite b.C.prog) : ℕ := rk (b.own (owner b.C.prog s))

variable {b rk}

/-- **The decoder of the bottom reads the physical record in time order.** -/
theorem roK_causal (hg : b.Good rk) (κ κ' : K → Bool) (ρ ρ' : PSite b.C.prog → Bool) (i : K)
    (hκ : ∀ j, rk j < rk i → κ j = κ' j) (hρ : ∀ s, b.srk rk s ≤ rk i → ρ s = ρ' s) :
    (b.slice κ).readout ρ i = (b.slice κ').readout ρ' i := by
  change b.Ro κ (PhaseInput.decR b.C.prog (b.β κ) ρ) i =
    b.Ro κ' (PhaseInput.decR b.C.prog (b.β κ') ρ') i
  refine hg.ro _ _ _ _ i hκ fun t ht => ?_
  exact decR_causal (fun l => rk (b.own l)) hg.sorted t
    (fun y hy => hg.β κ κ' y fun j hj => hκ j (by omega)) (fun s hs => hρ s (le_trans hs ht))

variable [Finite K]

open Classical in
variable (b) in
/-- **The logical record decoded from the physical record `ρ`** (the fixed point of the decoder
of the bottom: the record decoded by a controller that decodes and acts in time order). -/
noncomputable def dec (ρ : PSite b.C.prog → Bool) : K → Bool :=
  if h : ∃ κ, (b.slice κ).readout ρ = κ then h.choose else 0

theorem existsUnique_roK (hg : b.Good rk) (ρ : PSite b.C.prog → Bool) :
    ∃! κ, (b.slice κ).readout ρ = κ :=
  ATower.existsUnique_fix rk (fun κ => (b.slice κ).readout ρ) fun κ κ' j h =>
    roK_causal hg κ κ' ρ ρ j h fun _ _ => rfl

theorem roK_dec (hg : b.Good rk) (ρ : PSite b.C.prog → Bool) :
    (b.slice (b.dec ρ)).readout ρ = b.dec ρ := by
  have h : ∃ κ, (b.slice κ).readout ρ = κ := (existsUnique_roK hg ρ).exists
  rw [dec, dite_eq_left h]
  exact h.choose_spec

theorem roK_eq_iff (hg : b.Good rk) (ρ : PSite b.C.prog → Bool) (κ : K → Bool) :
    (b.slice κ).readout ρ = κ ↔ κ = b.dec ρ :=
  ⟨fun h => (existsUnique_roK hg ρ).unique h (roK_dec hg ρ), fun h => h ▸ roK_dec hg ρ⟩

/-- **The decoded logical outcome of `j` depends only on the physical outcomes of the sites of
rank at most that of `j`.** -/
theorem dec_congr (hg : b.Good rk) {ρ ρ' : PSite b.C.prog → Bool} (j : K)
    (h : ∀ t, b.srk rk t ≤ rk j → ρ t = ρ' t) : b.dec ρ j = b.dec ρ' j := by
  have key : ∀ n, ∀ i, rk i = n → rk i ≤ rk j → b.dec ρ i = b.dec ρ' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hij
      rw [← roK_dec hg ρ, ← roK_dec hg ρ']
      exact roK_causal hg _ _ _ _ i (fun i' hi' => ih _ (hi ▸ hi') i' rfl (by omega))
        fun t ht => h t (le_trans ht hij)
  exact key _ j rfl le_rfl

/-- **The physical Born rule of the bottom is normalized**: the Born probabilities of the
physical records, each computed in `PFT` of the circuit with the bases (hence the gadgets) chosen
on the logical record decoded from that record, sum to one, for every Pauli fault pattern. -/
theorem sum_recDistI_dec (hg : b.Good rk) (F : PSite b.C.prog → Fault) :
    ∑ ρ, CSSInput.recDistI (b.slice (b.dec ρ)) b.inp F ρ = 1 := by
  have h := sum_adaptiveP (rk := b.srk rk) (ls := (ftProg b.C.prog (b.β 0)).map Prod.fst)
    (bas := fun ρ => ftBasis b.C.prog (b.β (b.dec ρ)))
    (fun ρ => ftProg b.C.prog (b.β (b.dec ρ))) (fun ρ => ftProg_fst _ _)
    (nodup_ftProg _ b.C.nodup) (mem_ftProg _ b.C.complete)
    (List.pairwise_map.mpr (pairwise_ftProg (fun l => rk (b.own l)) _ hg.sorted))
    (fun ρ ρ' x hx h => mem_ftProg_of hx (hg.β _ _ _ fun i hi =>
      dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi)))
    (fun ρ ρ' s h => ftBasis_congr s (hg.β _ _ _ fun i hi =>
      dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi))) b.inp F
  rw [hg.inp.trace_eq, Complex.one_re] at h
  exact h

variable {Out : Type} [DecidableEq Out] (out : (K → Bool) → Out)

variable (b) in
/-- **The physical outcome distribution of the bottom** under the Pauli faults `F`: the physical
record `ρ` has the Born probability of `ρ` on the input, in `PFT` of the circuit with the bases
chosen on the logical record `dec ρ`; the outcome is read from `dec ρ`. -/
noncomputable def physLaw (F : PSite b.C.prog → Fault) (x : Out) : ℝ :=
  ∑ ρ, if out (b.dec ρ) = x then CSSInput.recDistI (b.slice (b.dec ρ)) b.inp F ρ else 0

/-- **The physical outcome distribution of the bottom is a probability distribution.** -/
theorem isProbDist_physLaw [Fintype Out] (hg : b.Good rk) (F : PSite b.C.prog → Fault) :
    IsProbDist (b.physLaw out F) where
  nonneg x := Finset.sum_nonneg fun ρ _ => by
    split_ifs
    · exact CSSInput.recDistI_nonneg (b.slice (b.dec ρ)) hg.inp.psd F ρ
    · exact le_rfl
  sum_eq_one := by
    unfold physLaw
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact sum_recDistI_dec hg F

variable [Fintype K] [DecidableEq K]

variable (b) in
/-- The outcome distribution of the bottom with faults `G κ` depending on the logical record. -/
noncomputable def lawG (G : (K → Bool) → PSite b.C.prog → Fault) (x : Out) : ℝ :=
  ∑ κ, if out κ = x then CSSInput.bornLawI (b.slice κ) b.inp (G κ) κ else 0

/-- **With faults not depending on the logical record, `lawG` is the physical outcome
distribution.** -/
theorem lawG_const (hg : b.Good rk) (F : PSite b.C.prog → Fault) :
    b.lawG out (fun _ => F) = b.physLaw out F := by
  funext x
  unfold lawG physLaw
  have e : ∀ κ, (if out κ = x then CSSInput.bornLawI (b.slice κ) b.inp F κ else 0) =
      ∑ ρ, if κ = b.dec ρ then
        (if out κ = x then CSSInput.recDistI (b.slice κ) b.inp F ρ else 0) else 0 := by
    intro κ
    unfold CSSInput.bornLawI
    split_ifs with hx
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hk : κ = b.dec ρ
      · have h1 : (b.slice κ).readout ρ = κ := (roK_eq_iff hg ρ κ).mpr hk
        rw [ite_eq_left h1, ite_eq_left hk]
      · have h1 : ¬ (b.slice κ).readout ρ = κ := fun h => hk ((roK_eq_iff hg ρ κ).mp h)
        rw [ite_eq_right h1, ite_eq_right hk]
    · simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (b.dec ρ), ite_eq_left (Finset.mem_univ _)]

variable [Fintype Out]

variable (b) in
/-- **The noisy bottom, adversarial form**: biased fault patterns confined to `Φ` that may
depend on the logical record, with a normalized outcome distribution. -/
noncomputable def anoisy (hg : b.Good rk) :
    NoisyCircuit (PSite b.C.prog ⊕ PSite b.C.prog) Out where
  Real Φ := {G : (K → Bool) → PSite b.C.prog → Fault //
    (∀ κ, PhaseAdaptive.BConf Φ (G κ)) ∧ IsProbDist (b.lawG out G)}
  out G := b.lawG out G.val
  ideal := b.lawG out fun _ => 0
  isProbDist_out G := G.property.2
  isProbDist_ideal := by
    rw [lawG_const out hg]
    exact isProbDist_physLaw out hg 0
  out_empty G := by
    have : G.val = fun _ => 0 := funext fun κ => funext fun l =>
      (G.property.1 κ l).2 (Finset.notMem_empty _) (Finset.notMem_empty _)
    change b.lawG out G.val = _
    rw [this]

variable (b) in
/-- **The physical noisy bottom**: biased fault patterns fixed in advance, confined to the fault
path, and the physical outcome distribution (the controller decoding in time order and choosing
the gadgets on the decoded record). -/
noncomputable def pnoisy (hg : b.Good rk) :
    NoisyCircuit (PSite b.C.prog ⊕ PSite b.C.prog) Out where
  Real Φ := {F : PSite b.C.prog → Fault // PhaseAdaptive.BConf Φ F}
  out F := b.physLaw out F.val
  ideal := b.physLaw out 0
  isProbDist_out F := isProbDist_physLaw out hg F.val
  isProbDist_ideal := isProbDist_physLaw out hg 0
  out_empty F := by
    have : F.val = 0 :=
      funext fun l => (F.property l).2 (Finset.notMem_empty _) (Finset.notMem_empty _)
    change b.physLaw out F.val = _
    rw [this]

variable {I : Type} [Fintype I]

/-- **Physical noise is adversarial noise**: a local stochastic noise of the physical bottom is
one of the adversarial bottom with the same weights, paths and rates, and the same outcome
distribution. -/
noncomputable def advOf (hg : b.Good rk) (ν : AdvNoise (b.pnoisy out hg) I) :
    AdvNoise (b.anoisy out hg) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path := ν.path
  real i := ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
    rw [lawG_const out hg]; exact isProbDist_physLaw out hg _⟩
  rate := ν.rate
  sum_superset_le := ν.sum_superset_le

theorem advOf_out (hg : b.Good rk) (ν : AdvNoise (b.pnoisy out hg) I) :
    (advOf out hg ν).out = ν.out := by
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  change ν.w i * b.lawG out (fun _ => (ν.real i).val) x = _
  rw [lawG_const out hg]
  rfl

theorem advOf_rate (hg : b.Good rk) (ν : AdvNoise (b.pnoisy out hg) I) :
    (advOf out hg ν).rate = ν.rate := rfl

end PBot

end Bot

end PhaseCausal
