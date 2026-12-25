/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSTrackTape
import FTQCLean.FT.Threshold.CSSCircuitEnds

/-!
# The decoder of `FT(C)` on records of zero syndrome on the live blocks

`AGP.Compile.track_add` adds to the records `r` of `FT(C)` records `r'` whose syndrome words have
zero syndrome on the EC gadgets of all links of `C`. The records of the tape alone need not have
it on a link out of a measurement: a measurement of `C` in the basis that a picture does not see
draws a fresh bit of the tape on every qubit of its block in that picture, and the EC gadget of a
link out of it reads that word. In the circuit model of P. Aliferis, D. Gottesman and J. Preskill
measurements are destructive (`CSSTower.Circuit.IsMeasDestructive`, arXiv:quant-ph/0504218, §2):
a measured qubit is next used only by a preparation, and the decoder resets the frame of a
prepared block (`AGP.Compile.trGad`). So the frame that the EC gadget of a link out of a
measurement estimates is never read, and the decoded records stay additive when the records added
have zero syndrome on the EC gadgets of the links out of the other locations and on the words of
the measurements (`AGP.Compile.track_add_of_live`).

The proof follows the live blocks, those whose last location so far is not a measurement
(`AGP.Compile.deadStep`): on them the decoders on `r + r'` and on `r` have the same frame and the
decoder on `r'` has the zero frame (`AGP.Compile.LiveRel`).

## Main definitions

* `AGP.Compile.deadStep`: the blocks whose last location is a measurement.
* `AGP.Compile.LiveRel`: the decoders on `r + r'`, `r` and `r'` agree on the live blocks.

## Main statements

* `AGP.Compile.liveRel_foldl_trStep`: the relation along a part of `C`.
* `AGP.Compile.track_add_of_live`: **the decoded records are additive** in records of zero
  syndrome on the live blocks.
* `AGP.Compile.decR_add_tape_of_live`, `AGP.Compile.outcome_ft_add_tape_of_live`: the decoded
  records and the outcome of `FT(C)` are additive in a tape whose records have zero syndrome on
  the EC gadgets of the links out of locations other than measurements and on the words of the
  measurements.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2, §§5, 8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Definition 10.6.
-/

namespace AGP

namespace Compile

section Live

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)} {p : Pic}

/-- **The blocks whose last location is a measurement**, after the location `x`: the blocks of `x`
if `x` is a measurement, and no block of `x` otherwise. -/
def deadStep (dead : Q → Bool) (x : L × CSSTower.Op Q) (q : Q) : Bool :=
  if q ∈ x.2.supp then x.2.isMeas else dead q

/-- **The first location of `xs` acting on `q`, if any, is a preparation.** -/
def FirstPrep (xs : List (L × CSSTower.Op Q)) (q : Q) : Prop :=
  ∀ y ∈ xs.find? (fun y => decide (q ∈ y.2.supp)), y.2.isPrep = true

/-- **The decoders on `r + r'`, `r` and `r'` agree on the live blocks**: the decoded records add
up, and on every block not marked dead the frame of the decoder on `r + r'` is that on `r` and the
frame of the decoder on `r'` is zero. -/
def LiveRel (dead : Q → Bool) (s t t' : CSSTower.TrSt Q L) : Prop :=
  s.reg = t.reg + t'.reg ∧ ∀ q, dead q = false → s.est q = t.est q ∧ t'.est q = 0

variable {r r' : Site P → Bool}

/-- The EC gadgets of a location change only the frames of its blocks. -/
theorem trEcs_est_of_notMem (l : L) (rr : Site P → Bool) (tr : CSSTower.TrSt Q L) {qs : List Q}
    {q : Q} (hq : q ∉ qs) : (trEcs P p l rr tr qs).est q = tr.est q := by
  induction qs generalizing tr with
  | nil => rfl
  | cons a qs ih =>
    simp only [List.mem_cons, not_or] at hq
    simp only [trEcs, List.foldl_cons] at ih ⊢
    split_ifs
    · rw [ih _ hq.2]
      exact Function.update_of_ne hq.1 _ _
    · exact ih _ hq.2

/-- The EC gadgets of a location keep the decoded records. -/
theorem trEcs_reg (l : L) (rr : Site P → Bool) (tr : CSSTower.TrSt Q L) (qs : List Q) :
    (trEcs P p l rr tr qs).reg = tr.reg := by
  induction qs generalizing tr with
  | nil => rfl
  | cons a qs ih =>
    simp only [trEcs, List.foldl_cons] at ih ⊢
    split_ifs
    · rw [ih]
      rfl
    · exact ih _

/-- **The EC gadgets of a location keep the relation** when the records added have zero syndrome
on them. -/
theorem liveRel_trEcs (dead : Q → Bool) (l : L) (qs : List Q)
    (hE : ∀ k : CSSTower.Lnk P, k.val.1 = l → CSSTower.syn (ecWord p r' k) = 0)
    (hq : ∀ q ∈ qs, dead q = false) {s t t' : CSSTower.TrSt Q L} (h : LiveRel dead s t t') :
    LiveRel dead (trEcs P p l (r + r') s qs) (trEcs P p l r t qs) (trEcs P p l r' t' qs) := by
  induction qs generalizing s t t' with
  | nil => exact h
  | cons a qs ih =>
    simp only [trEcs, List.foldl_cons] at ih ⊢
    refine ih (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) ?_
    split_ifs with hl
    · obtain ⟨h1, h2⟩ := h.2 a (hq a (List.mem_cons_self ..))
      refine ⟨h.1, fun q hd => ?_⟩
      simp only [trEC, Function.update_apply]
      split_ifs with hqa
      · subst hqa
        simp only [ecWord_add, CSSTower.syn_add, h1, h2, hE ⟨(l, q), hl⟩ rfl, add_zero,
          CSSTower.corr_zero, and_self]
      · exact h.2 q hd
    · exact h

/-- **The gadget of a location keeps the relation**, its blocks becoming live, when the blocks it
reads are live and the word it measures in the records added has zero syndrome. -/
theorem liveRel_trGad (dead : Q → Bool) (b : Bool) (l : L) (op : CSSTower.Op Q)
    (hlive : op.isPrep = false → ∀ q ∈ op.supp, dead q = false)
    (hM : op.isMeas = true → CSSTower.syn (measWord r' l) = 0) {s t t' : CSSTower.TrSt Q L}
    (h : LiveRel dead s t t') :
    LiveRel (fun q => if q ∈ op.supp then false else dead q) (trGad P p b l (r + r') s op)
      (trGad P p b l r t op) (trGad P p b l r' t' op) := by
  cases op with
  | prep a =>
    refine ⟨h.1, fun q hd => ?_⟩
    simp only [trGad, Function.update_apply]
    split_ifs with hqa
    · exact ⟨rfl, rfl⟩
    · simp only [CSSTower.Op.supp, List.mem_singleton, hqa, ↓reduceIte] at hd
      exact h.2 q hd
  | cnot a c hac =>
    have ha := h.2 a (hlive rfl a (by simp [CSSTower.Op.supp]))
    have hc := h.2 c (hlive rfl c (by simp [CSSTower.Op.supp]))
    refine ⟨?_, fun q hd => ?_⟩
    · unfold trGad
      split_ifs <;> exact h.1
    · have hq : q ∈ [a, c] ∨ dead q = false := by
        by_cases hm : q ∈ [a, c]
        · exact Or.inl hm
        · simp only [CSSTower.Op.supp, hm, ↓reduceIte] at hd
          exact Or.inr hd
      have hq' : dead q = false ∨ q = a ∨ q = c := by
        rcases hq with hm | hm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          exact Or.inr hm
        · exact Or.inl hm
      unfold trGad
      split_ifs <;> simp only [Function.update_apply] <;> split_ifs with e
      · subst e
        rw [ha.1, hc.1, ha.2, hc.2, add_zero]
        exact ⟨rfl, rfl⟩
      · rcases hq' with hq' | rfl | rfl
        · exact h.2 q hq'
        · exact absurd rfl e
        · exact hc
      · subst e
        rw [ha.1, hc.1, ha.2, hc.2, add_zero]
        exact ⟨rfl, rfl⟩
      · rcases hq' with hq' | rfl | rfl
        · exact h.2 q hq'
        · exact ha
        · exact absurd rfl e
  | meas a =>
    have ha := h.2 a (hlive rfl a (by simp [CSSTower.Op.supp]))
    have hm := hM rfl
    refine ⟨?_, fun q hd => ?_⟩
    · unfold trGad
      split_ifs
      · exact h.1
      · simp only [h.1, ha.1, ha.2, add_zero, measWord_add, add_comm (measWord r l), add_assoc,
          CSSTower.dec_add_of_syn hm, CSSTower.dec_of_syn hm]
        rw [← update_add, add_comm (CSSTower.par (measWord r' l))]
    · have hq : dead q = false ∨ q = a := by
        by_cases e : q = a
        · exact Or.inr e
        · simp only [CSSTower.Op.supp, List.mem_singleton, e, ↓reduceIte] at hd
          exact Or.inl hd
      unfold trGad
      rcases hq with hq | rfl
      · split_ifs <;> exact h.2 q hq
      · split_ifs <;> exact ha
  | wait a =>
    have ha := h.2 a (hlive rfl a (by simp [CSSTower.Op.supp]))
    refine ⟨h.1, fun q hd => ?_⟩
    by_cases e : q = a
    · subst e
      exact ha
    · simp only [CSSTower.Op.supp, List.mem_singleton, e, ↓reduceIte] at hd
      exact h.2 q hd

omit [DecidableEq Q] [DecidableEq L] in
/-- A relation for fewer dead blocks gives the relation for more. -/
theorem LiveRel.mono {dead dead' : Q → Bool} (hd : ∀ q, dead' q = false → dead q = false)
    {s t t' : CSSTower.TrSt Q L} (h : LiveRel dead s t t') : LiveRel dead' s t t' :=
  ⟨h.1, fun q hq => h.2 q (hd q hq)⟩

/-- **The part of `FT(C)` replacing one location keeps the relation**, with the dead blocks
updated (`AGP.Compile.deadStep`). -/
theorem liveRel_trStep (dead : Q → Bool) (β : L → Bool) (x : L × CSSTower.Op Q)
    (hlive : x.2.isPrep = false → ∀ q ∈ x.2.supp, dead q = false)
    (hE : x.2.isMeas = false → ∀ k : CSSTower.Lnk P, k.val.1 = x.1 →
      CSSTower.syn (ecWord p r' k) = 0)
    (hM : x.2.isMeas = true → CSSTower.syn (measWord r' x.1) = 0) {s t t' : CSSTower.TrSt Q L}
    (h : LiveRel dead s t t') :
    LiveRel (deadStep dead x) (trStep P p β (r + r') s x) (trStep P p β r t x)
      (trStep P p β r' t' x) := by
  have hg := liveRel_trGad (p := p) (r := r) dead (β x.1) x.1 x.2 hlive hM h
  unfold trStep
  cases hm : x.2.isMeas
  · refine (liveRel_trEcs _ x.1 x.2.supp (hE hm) (fun q hq => by simp [hq]) hg).mono ?_
    intro q hq
    simp only [deadStep, hm] at hq ⊢
    split_ifs at hq ⊢ <;> simp_all
  · refine ⟨by rw [trEcs_reg, trEcs_reg, trEcs_reg]; exact hg.1, fun q hq => ?_⟩
    have hq' : q ∉ x.2.supp := fun hm' => by simp [deadStep, hm', hm] at hq
    rw [trEcs_est_of_notMem _ _ _ hq', trEcs_est_of_notMem _ _ _ hq',
      trEcs_est_of_notMem _ _ _ hq']
    refine hg.2 q ?_
    simp only [deadStep, hq', ↓reduceIte] at hq
    simp [hq', hq]

/-- **The decoders along a part of `C`**: when every block marked dead is next used by a
preparation, every measured block is next used by a preparation, and the records added have zero
syndrome on the EC gadgets of the links out of the locations other than measurements and on the
words of the measurements, the relation is kept. -/
theorem liveRel_foldl_trStep (β : L → Bool) (xs : List (L × CSSTower.Op Q)) (dead : Q → Bool)
    (hdead : ∀ q, dead q = true → FirstPrep xs q)
    (hD : ∀ pre x rest, xs = pre ++ x :: rest → x.2.isMeas = true → ∀ q ∈ x.2.supp,
      FirstPrep rest q)
    (hE : ∀ x ∈ xs, x.2.isMeas = false → ∀ k : CSSTower.Lnk P, k.val.1 = x.1 →
      CSSTower.syn (ecWord p r' k) = 0)
    (hM : ∀ x ∈ xs, x.2.isMeas = true → CSSTower.syn (measWord r' x.1) = 0)
    {s t t' : CSSTower.TrSt Q L} (h : LiveRel dead s t t') :
    LiveRel (xs.foldl deadStep dead) (xs.foldl (trStep P p β (r + r')) s)
      (xs.foldl (trStep P p β r) t) (xs.foldl (trStep P p β r') t') := by
  induction xs generalizing dead s t t' with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hlive : x.2.isPrep = false → ∀ q ∈ x.2.supp, dead q = false := by
      intro hp q hq
      by_contra hd
      have := hdead q (Bool.eq_true_of_not_eq_false hd) x (by simp [hq])
      simp [hp] at this
    refine ih _ (fun q hq => ?_) (fun pre y rest e => hD (x :: pre) y rest (by simp [e]))
      (fun y hy => hE y (List.mem_cons_of_mem _ hy)) (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      (liveRel_trStep dead β x hlive (hE x (by simp)) (hM x (by simp)) h)
    by_cases hqx : q ∈ x.2.supp
    · simp only [deadStep, hqx, ↓reduceIte] at hq
      exact hD [] x xs rfl hq q hqx
    · simp only [deadStep, hqx, ↓reduceIte] at hq
      intro y hy
      refine hdead q hq y ?_
      simp [hqx, hy]

/-- **The decoder of `FT(C)` on records of zero syndrome on the live blocks**: when every measured
block is next used by a preparation, and the records `r'` have zero syndrome on the EC gadgets of
the links out of the locations other than measurements and on the words of the measurements, the
decoded records on `r + r'` are those on `r` plus those on `r'`. -/
theorem track_add_of_live (β : L → Bool)
    (hD : ∀ pre x rest, P = pre ++ x :: rest → x.2.isMeas = true → ∀ q ∈ x.2.supp,
      FirstPrep rest q)
    (hE : ∀ x ∈ P, x.2.isMeas = false → ∀ k : CSSTower.Lnk P, k.val.1 = x.1 →
      CSSTower.syn (ecWord p r' k) = 0)
    (hM : ∀ x ∈ P, x.2.isMeas = true → CSSTower.syn (measWord r' x.1) = 0) :
    (track P p β (r + r')).reg = (track P p β r).reg + (track P p β r').reg :=
  (liveRel_foldl_trStep (r := r) β P (fun _ => false) (fun _ h => by simp at h) hD hE hM
    (s := ⟨0, 0⟩) (t := ⟨0, 0⟩) (t' := ⟨0, 0⟩) ⟨(add_zero 0).symm, fun _ _ => ⟨rfl, rfl⟩⟩).1

end Live

end Compile

end AGP

namespace CSSTower

namespace Circuit

variable {Out : Type} {C : Circuit Out}

/-- The first location of a skeleton acting on a qubit is the first location acting on it. -/
theorem firstUse_skel (xs : List (C.L × Op C.Q)) (q : C.Q) :
    BitTower.firstUse (skel xs) q =
      (xs.find? fun y => decide (q ∈ y.2.supp)).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    simp only [skel, List.map_cons, BitTower.firstUse_cons, Op.supp_toBit, List.find?_cons] at ih ⊢
    split_ifs with hq <;> simp_all

/-- **A measured block is next used by a preparation**, in the form of `AGP.Compile.FirstPrep`,
when measurements are destructive. -/
theorem firstPrep_of_isMeasDestructive (hC : C.IsMeasDestructive) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (h : C.prog = pre ++ x :: rest) (hm : x.2.isMeas = true) {q : C.Q}
    (hq : q ∈ x.2.supp) : AGP.Compile.FirstPrep rest q := by
  intro y hy
  have hy' : y ∈ rest := List.mem_of_find?_eq_some hy
  have hnext : BitTower.nextUse (skel C.prog) x.1 q = some y.1 := by
    obtain ⟨h1, -⟩ := notMem_of_split (show C.prog = pre ++ (x.1, x.2) :: rest from h)
    rw [h, skel, List.map_append, List.map_cons,
      BitTower.nextUse_append _ (by rwa [← skel, map_fst_skel]), ← skel, firstUse_skel, hy]
    rfl
  have hx : (x.1, x.2) ∈ C.prog := by
    rw [h]
    simp
  have hout : q ∈ BitTower.outs (skel C.prog) x.1 := by
    rw [BitTower.outs_eq_of_mem C.nodup_skel (mem_skel hx), Op.hasSupp_toBit]
    exact hq
  let k : C.Link := ⟨(x.1, q), hout, by simp [hnext]⟩
  have hk : k.cons = y.1 :=
    Option.some.inj ((BitTower.Link.nextUse_eq (P := skel C.prog) k).symm.trans hnext)
  have hmk : C.isMeasAt k.val.1 = true := by
    rw [isMeasAt_eq (show C.prog = pre ++ (x.1, x.2) :: rest from h)]
    exact hm
  have hp := hC k hmk
  rw [hk] at hp
  obtain ⟨pre', rest', h'⟩ := List.append_of_mem hy'
  have hsplit : C.prog = (pre ++ x :: pre') ++ (y.1, y.2) :: rest' := by
    rw [h, h']
    simp
  simpa [isPrepAt, locProg_eq hsplit] using hp

end Circuit

end CSSTower

namespace AGP

namespace Compile

section Decoded

variable {Out : Type} (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool)

/-- **The decoded records of `FT(C)` are additive in a tape whose records have zero syndrome on
the live blocks**: when measurements are destructive, and the records of the tape `ω'` alone have
zero syndrome on the EC gadgets of the links out of the locations of `C` other than measurements
and on the words of the measurements of `C`. -/
theorem decR_add_tape_of_live (hC : C.IsMeasDestructive) (F : (ft C zf).L → CSSTower.Fault)
    (ω ω' : (ft C zf).L → Bool)
    (hE : ∀ p (k : CSSTower.Lnk C.prog), C.isMeasAt k.val.1 = false →
      CSSTower.syn (ecWord p ((ft C zf).record 0 ω') k) = 0)
    (hM : ∀ l, C.isMeasAt l = true → CSSTower.syn (measWord ((ft C zf).record 0 ω') l) = 0)
    (l : C.L) : decR C zf F (ω + ω') l = decR C zf F ω l + decR C zf 0 ω' l := by
  have key : ∀ p, decRp C zf F (ω + ω') p l = decRp C zf F ω p l + decRp C zf 0 ω' p l := by
    intro p
    simp only [decRp, CSSTower.Circuit.record_add_tape]
    have hD : ∀ pre x rest, C.prog = pre ++ x :: rest → x.2.isMeas = true → ∀ q ∈ x.2.supp,
        FirstPrep rest q := fun pre x rest h hm q hq =>
      CSSTower.Circuit.firstPrep_of_isMeasDestructive hC h hm hq
    have hmeas : ∀ x ∈ C.prog, C.isMeasAt x.1 = x.2.isMeas := fun x hx => by
      obtain ⟨pre, rest, h⟩ := List.append_of_mem hx
      exact CSSTower.Circuit.isMeasAt_eq (show C.prog = pre ++ (x.1, x.2) :: rest from h)
    have h := track_add_of_live (P := C.prog) (p := p) (r := (ft C zf).record F ω)
      (r' := (ft C zf).record 0 ω') C.basis hD
      (fun x hx hm k hk => hE p k (by rw [hk, hmeas x hx, hm]))
      (fun x hx hm => hM x.1 (by rw [hmeas x hx, hm]))
    exact congrFun h l
  unfold decR
  split_ifs
  · exact key .Z
  · exact key .X

/-- **The outcome of `FT(C)` with a tape of zero syndrome on the live blocks added**: the readout
of `C` applied to the decoded records without it plus those of the tape alone. -/
theorem outcome_ft_add_tape_of_live (hC : C.IsMeasDestructive)
    (F : (ft C zf).L → CSSTower.Fault) (ω ω' : (ft C zf).L → Bool)
    (hE : ∀ p (k : CSSTower.Lnk C.prog), C.isMeasAt k.val.1 = false →
      CSSTower.syn (ecWord p ((ft C zf).record 0 ω') k) = 0)
    (hM : ∀ l, C.isMeasAt l = true → CSSTower.syn (measWord ((ft C zf).record 0 ω') l) = 0) :
    (ft C zf).outcome F (ω + ω') =
      C.readout fun l => C.isMeasAt l && (decR C zf F ω l + decR C zf 0 ω' l) := by
  rw [outcome_ft]
  simp only [decR_add_tape_of_live C zf hC F ω ω' hE hM]

end Decoded

end Compile

end AGP
