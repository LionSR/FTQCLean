/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.State
import FTQCLean.FT.Tower.Magic.Inject

/-!
# The error of the output blocks of the Steane simulation

Lemma 14.5 of Gottesman compares the records of `FT(C)` and `C`. For a circuit that delivers a
quantum state the errors left on the output are needed too. This file proves that, if the last
location of `C` on the output qubit `q` is a wait, and this wait is good and has no fault in its
gadget and its leading error correction, then the error of the data block of `q` after `FT(C)`,
corrected by the estimate that the decoder tracks, is the logical error that the simulated faults
leave on `q` in `C`.

## Main statements

* `STower.outEst`: the estimates of the errors of the data blocks, read from the record of `FT(C)`.
* `STower.frame_simS_out` (**Lemma 14.5 for the output**).

## Restrictions

As in `FTQCLean.FT.Tower.Clifford.PhaseStep`: Clifford circuits, the Steane code, Pauli faults fixed
in advance. The decoding circuit that turns a data block into one qubit is not treated here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5 and Procedure 14.1.
-/

open Finset

namespace STower

open CSSTower HTower

section Last

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The trackers of the EC gadgets change the estimates of their qubits only. -/
theorem trEcs_est_of_notMem (o : Bool) (l : L) (r : Site P → Bool) (qs : List Q) (tr : TrSt Q L)
    {q : Q} (hq : ∀ q' ∈ qs, BitTower.IsLink (skel P) (l, q') → q' ≠ q) :
    (trEcs P o l r tr qs).est q = tr.est q := by
  induction qs generalizing tr with
  | nil => rfl
  | cons q' qs ih =>
    have h1 := ih (if h : BitTower.IsLink (skel P) (l, q') then trEC P o ⟨(l, q'), h⟩ r tr else tr)
      fun q'' h => hq q'' (List.mem_cons_of_mem _ h)
    refine Eq.trans h1 ?_
    split_ifs with h
    · have hne := (hq q' List.mem_cons_self h).symm
      simp only [trEC, trHalf]
      split_ifs <;> simp [Function.update_of_ne hne]
    · rfl

/-- The decoder changes the estimates of the qubits of a location only. -/
theorem trStepS_est_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) (x : L × Op Q) {q : Q} (hq : q ∉ x.2.supp) :
    (trStepS P had ph β o rX rZ t x).1.est q = t.1.est q ∧
      (trStepS P had ph β o rX rZ t x).2.est q = t.2.est q := by
  obtain ⟨l, op⟩ := x
  have hs : ∀ (o b : Bool) (r : Site P → Bool) (t : TrSt Q L),
      (trEcs P o l r (trGad P b l r t op) op.supp).est q = t.est q := fun o b r t =>
    (trEcs_est_of_notMem o l r _ _ fun q' h _ he => hq (by rw [← he]; exact h)).trans
      (trGad_est_of_notMem b l r t hq)
  cases op with
  | wait q' =>
    have hne : q ≠ q' := by simpa [Op.supp] using hq
    have he : ∀ q'' ∈ [q'], BitTower.IsLink (skel P) (l, q'') → q'' ≠ q := fun q'' h _ => by
      rw [List.mem_singleton.1 h]; exact hne.symm
    simp only [trStepS, trStepH]
    split_ifs
    · simp [trEcs_est_of_notMem _ _ _ _ _ he, Function.update_of_ne hne]
    · simp [trEcs_est_of_notMem _ _ _ _ _ he, Function.update_of_ne hne]
    · exact ⟨hs _ _ _ _, hs _ _ _ _⟩
  | _ => exact ⟨hs _ _ _ _, hs _ _ _ _⟩

/-- The estimates of a qubit do not change along locations that do not act on it. -/
theorem trackS_est_of_notMem (had ph β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (B : List (L × Op Q)) (t : TrSt Q L × TrSt Q L) {q : Q} (hq : ∀ y ∈ B, q ∉ y.2.supp) :
    (trackS P had ph β o rX rZ B t).1.est q = t.1.est q ∧
      (trackS P had ph β o rX rZ B t).2.est q = t.2.est q := by
  induction B generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons y B ih =>
    obtain ⟨h1, h2⟩ := ih (trStepS P had ph β o rX rZ t y) fun y' h =>
      hq y' (List.mem_cons_of_mem _ h)
    obtain ⟨h3, h4⟩ := trStepS_est_of_notMem had ph β o rX rZ t y (hq y List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- The frame of a data block does not change along the blocks of locations that do not act on its
qubit. -/
theorem bw_frun_of_notMem (β had ph : Site P → Bool) (F : Site P → Fault) (B : List (L × Op Q))
    (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) {q : Q} (hq : ∀ y ∈ B, q ∉ y.2.supp) :
    bw (STower.frun β had ph F (B.flatMap (blockProg P)) s).1 q = bw s.1 q ∧
      bw (STower.frun β had ph F (B.flatMap (blockProg P)) s).2 q = bw s.2 q := by
  have h : ∀ i, ∀ y ∈ B.flatMap (blockProg P), ((Sum.inl q, i) : FQ P) ∉ y.2.supp := by
    intro i y hy hz
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    rcases MInj.supp_blockProg x hy hz with ⟨q', hq', j, he⟩ | ⟨b, j, hb⟩
    · have : q = q' := Sum.inl_injective (congrArg Prod.fst he)
      exact hq x hx (this ▸ hq')
    · exact Sum.inl_ne_inr (congrArg Prod.fst hb)
  exact ⟨funext fun i => (QLocal.frun_v_notMem β had ph F _ s (h i)).1,
    funext fun i => (QLocal.frun_v_notMem β had ph F _ s (h i)).2⟩

/-- **The block of a wait without a fault, the last location on its qubit `q`**, does not change the
frame of the data block of `q`, in one picture. -/
theorem bw_run_last_wait (β : L → Bool) (o : Bool) {F : Site P → PF} {l : L} {q : Q}
    (hk : ¬ BitTower.IsLink (skel P) (l, q)) (hF : ∀ g, F (gs P l g) = 0)
    (s : PSt (FQ P) (Site P)) :
    bw (run (ftBasis P β o) (blockProg P (l, .wait q)) F 0 s) q = bw s q := by
  rw [blockProg, run_append]
  obtain ⟨h1, -⟩ := ecs_x (β := β) (o := o) (F := F) (ω := 0) l [q] (List.nodup_singleton q)
    (run (ftBasis P β o) (gProg (gs P l) (gadOp l (.wait q))) F 0 s) ⟨0, 0⟩
    (run (ftBasis P β o) (ecsOf P l [q]) F 0
      (run (ftBasis P β o) (gProg (gs P l) (gadOp l (.wait q))) F 0 s)).r fun _ _ _ _ => rfl
  obtain ⟨-, -, -, h2⟩ := gad_wait_x (β := β) (o := o) (F := F) (ω := 0) l q s ⟨0, 0⟩ 0
  refine (h1 q (Or.inr hk)).1.trans (h2.trans ?_)
  rw [(clean_split hF).2.1, add_zero]

/-- **The block of a plain wait without a fault, the last location on its qubit `q`**, changes
neither the frame of the data block of `q` nor its estimate. -/
theorem last_wait (β had ph : L → Bool) {F : Site P → Fault} (rX rZ : Site P → Bool) {l : L} {q : Q}
    (hl : (l, Op.wait q) ∈ P) (hP : (P.map Prod.fst).Nodup) (hh : had l = false)
    (hp : ph l = false) (hk : ¬ BitTower.IsLink (skel P) (l, q)) (hF : ∀ g, F (gs P l g) = 0)
    (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (t : TrSt Q L × TrSt Q L) :
    (bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, .wait q)) s).1 q = bw s.1 q ∧
      bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, .wait q)) s).2 q = bw s.2 q) ∧
      (trStepS P had ph β false rX rZ t (l, .wait q)).1.est q = t.1.est q ∧
      (trStepS P had ph β false rX rZ t (l, .wait q)).2.est q = t.2.est q := by
  constructor
  · have h1 : isHAt P ph l = false := by rw [isHAt_of_mem hP ph hl, hp]; rfl
    have h2 : isHAt P had l = false := by rw [isHAt_of_mem hP had hl, hh]; rfl
    have e := (frun_noPh _ (ftHad P had) _ F _ (HTower.ftHad_block (had := ph) h1) s).trans
      (HTower.frun_css_block (β := β) (op := .wait q) F h2 s)
    have e1 := bw_run_last_wait (F := fun s => (F s).1) β false hk (fun g => by rw [hF g]; rfl) s.1
    have e2 := bw_run_last_wait (F := fun s => (F s).2) (fun l => !β l) true hk
      (fun g => by rw [hF g]; rfl) s.2
    have key : ∀ z a b : PSt (FQ P) (Site P) × PSt (FQ P) (Site P), z = (a.1, b.2) →
        bw a.1 q = bw s.1 q → bw b.2 q = bw s.2 q → bw z.1 q = bw s.1 q ∧ bw z.2 q = bw s.2 q := by
      rintro _ a b rfl h1 h2
      exact ⟨h1, h2⟩
    exact key _ (_, 0) (0, _) e e1 e2
  · have he : ∀ (o : Bool) (r : Site P → Bool) (t : TrSt Q L),
        (trEcs P o l r t [q]).est q = t.est q := fun o r t =>
      trEcs_est_of_notMem o l r _ _ fun q' h hk' => by
        rw [List.mem_singleton.1 h] at hk'; exact absurd hk' hk
    rw [trStepS_of_not P had ph β false rX rZ t _ (Or.inl hp),
      HTower.trStepH_of_not (P := P) false rX rZ t (x := (l, .wait q)) (Or.inl hh)]
    exact ⟨he _ _ _, he _ _ _⟩

omit [DecidableEq L] in
theorem firstUse_eq_none {B : List (L × Op Q)} {q : Q} (h : ∀ y ∈ B, q ∉ y.2.supp) :
    BitTower.firstUse (skel B) q = none := by
  induction B with
  | nil => rfl
  | cons y B ih =>
    rw [skel_cons, BitTower.firstUse_cons, Op.supp_toBit,
      ite_eq_right (h y List.mem_cons_self), ih fun y' hy' => h y' (List.mem_cons_of_mem _ hy')]

/-- **After the last location on `q`**, a plain wait without a fault, the frame of the data block of
`q` and its estimate are those before it. -/
theorem last_block (β had ph : L → Bool) {F : Site P → Fault} (rX rZ : Site P → Bool)
    {A B : List (L × Op Q)} {l : L} {q : Q} (hP : (P.map Prod.fst).Nodup)
    (hAB : A ++ (l, .wait q) :: B = P) (hB : ∀ y ∈ B, q ∉ y.2.supp) (hh : had l = false)
    (hp : ph l = false) (hF : ∀ g, F (gs P l g) = 0)
    (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (t : TrSt Q L × TrSt Q L) :
    (bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (P.flatMap (blockProg P)) s).1 q = bw (STower.frun (ftBasis P β false) (ftHad P had)
          (ftHad P ph) F (A.flatMap (blockProg P)) s).1 q ∧
      bw (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (P.flatMap (blockProg P)) s).2 q = bw (STower.frun (ftBasis P β false) (ftHad P had)
          (ftHad P ph) F (A.flatMap (blockProg P)) s).2 q) ∧
      (trackS P had ph β false rX rZ P t).1.est q = (trackS P had ph β false rX rZ A t).1.est q ∧
      (trackS P had ph β false rX rZ P t).2.est q =
        (trackS P had ph β false rX rZ A t).2.est q := by
  have hmem : (l, Op.wait q) ∈ P := by rw [← hAB]; simp
  have hnl : ¬ BitTower.IsLink (skel P) (l, q) := by
    rintro ⟨-, h⟩
    simp only [(link_facts hP hAB).1 q, firstUse_eq_none hB] at h
    exact absurd h (by simp)
  obtain ⟨⟨a1, a2⟩, -⟩ := last_wait β had ph rX rZ hmem hP hh hp hnl hF
    (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (A.flatMap (blockProg P)) s) t
  obtain ⟨-, a3, a4⟩ := last_wait β had ph rX rZ hmem hP hh hp hnl hF s
    (trackS P had ph β false rX rZ A t)
  have e1 : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (P.flatMap (blockProg P)) s =
      STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (B.flatMap (blockProg P))
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, .wait q))
          (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
            (A.flatMap (blockProg P)) s)) := by
    have h : P.flatMap (blockProg P) =
        A.flatMap (blockProg P) ++ (blockProg P (l, .wait q) ++ B.flatMap (blockProg P)) := by
      conv_lhs => rw [show P.flatMap (blockProg P) =
        (A ++ (l, .wait q) :: B).flatMap (blockProg P) from congrArg _ hAB.symm]
      rw [List.flatMap_append, List.flatMap_cons]
    rw [h, STower.frun_append, STower.frun_append]
  have e2 : trackS P had ph β false rX rZ P t = trackS P had ph β false rX rZ B
      (trStepS P had ph β false rX rZ (trackS P had ph β false rX rZ A t) (l, .wait q)) := by
    have h : trackS P had ph β false rX rZ P t =
      trackS P had ph β false rX rZ (A ++ (l, .wait q) :: B) t := congrArg (fun Z =>
        trackS P had ph β false rX rZ Z t) hAB.symm
    rw [h]
    simp only [trackS, List.foldl_append, List.foldl_cons]
  obtain ⟨b1, b2⟩ := bw_frun_of_notMem (ftBasis P β false) (ftHad P had) (ftHad P ph) F B
    (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P (l, .wait q))
      (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (A.flatMap (blockProg P)) s)) hB
  obtain ⟨b3, b4⟩ := trackS_est_of_notMem had ph β false rX rZ B
    (trStepS P had ph β false rX rZ (trackS P had ph β false rX rZ A t) (l, .wait q)) hB
  rw [e1, e2]
  exact ⟨⟨b1.trans a1, b2.trans a2⟩, b3.trans a3, b4.trans a4⟩

/-- The same for the circuit `C` itself. -/
theorem last_v (β had ph : L → Bool) (G : L → Fault) {A B : List (L × Op Q)} {l : L} {q : Q}
    (hB : ∀ y ∈ B, q ∉ y.2.supp) (hh : had l = false) (hp : ph l = false) (hG : G l = 0)
    (s : PSt Q L × PSt Q L) :
    (STower.frun β had ph G (A ++ (l, .wait q) :: B) s).1.v q =
        (STower.frun β had ph G A s).1.v q ∧
      (STower.frun β had ph G (A ++ (l, .wait q) :: B) s).2.v q =
        (STower.frun β had ph G A s).2.v q := by
  rw [STower.frun_append]
  obtain ⟨h1, h2⟩ := QLocal.frun_v_notMem β had ph G B
    (fstepS (β l) (had l) (ph l) l (.wait q) (G l) (STower.frun β had ph G A s)) hB
  have h3 : ∀ s : PSt Q L × PSt Q L, (fstepS (β l) (had l) (ph l) l (.wait q) (G l) s).1.v q =
      s.1.v q ∧ (fstepS (β l) (had l) (ph l) l (.wait q) (G l) s).2.v q = s.2.v q := by
    intro s
    rw [hh, hp, hG]
    cases β l <;> simp [fstepS, fstep, pstep, step]
  exact ⟨h1.trans (h3 _).1, h2.trans (h3 _).2⟩

end Last

section Main

variable {Out : Type}

/-- **The estimate of the output**: the frames of the data blocks after `FT(C)`, in the two
pictures, that the decoder tracks from the record `r`. -/
def outEst (C : Circuit Out) (r : (sft C).L → Bool) : (C.Q → W7) × (C.Q → W7) :=
  ((trackS C.prog C.had C.ph C.basis false r r C.prog (⟨0, 0⟩, ⟨0, 0⟩)).1.est,
    (trackS C.prog C.had C.ph C.basis false r r C.prog (⟨0, 0⟩, ⟨0, 0⟩)).2.est)

/-- The exact part of Lemma 14.5 for the output, from the invariants at every time. -/
theorem exact_of_inv (C : Circuit Out) {Φ : Finset (sft C).L} {F : (sft C).L → Fault}
    {G : C.L → Fault} (hG : ∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ →
      ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b)
    (hr : ∀ A B, A ++ B = C.prog →
      Inv C.nodup C.basis Φ (fun s => (F s).1) B (STower.frun C.basis C.had C.ph G A 0).1
        (STower.frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph) F
          (A.flatMap (blockProg C.prog)) 0).1
        (trackS C.prog C.had C.ph C.basis false ((sft C).frec F) ((sft C).frec F) A
          (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
      Inv C.nodup (fun l => !C.basis l) Φ (fun s => (F s).2) B
        (STower.frun C.basis C.had C.ph G A 0).2
        (STower.frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph) F
          (A.flatMap (blockProg C.prog)) 0).2
        (trackS C.prog C.had C.ph C.basis false ((sft C).frec F) ((sft C).frec F) A
          (⟨0, 0⟩, ⟨0, 0⟩)).2) (A B : List (C.L × Op C.Q)) (l : C.L) (q : C.Q)
    (hAB : A ++ (l, .wait q) :: B = C.prog) (hB : ∀ y ∈ B, q ∉ y.2.supp)
    (hh : C.had l = false) (hp : C.ph l = false) (hl : l ∉ badX C.nodup Φ)
    (hg : ∀ g, F (gs C.prog l g) = 0)
    (hk : ∀ k : Lnk C.prog, k.cons = l → k.val.2 = q → ∀ a, F (DagExRec.Site.ec k a) = 0) :
    Exact ((fun i => ((sft C).endFrame F).1 (Sum.inl q, i)) +
        (outEst C ((sft C).frec F)).1 q) ((C.endFrame G).1 q) ∧
      Exact ((fun i => ((sft C).endFrame F).2 (Sum.inl q, i)) +
        (outEst C ((sft C).frec F)).2 q) ((C.endFrame G).2 q) := by
  obtain ⟨h1, h2⟩ := hr A _ hAB
  have hfu : BitTower.firstUse (skel ((l, .wait q) :: B)) q = some l := by
    simp [skel_cons, BitTower.firstUse_cons, Op.toBit_supp, Op.supp]
  have x1 := (h1.2.1 q l hfu hl).2 fun k h1 h2 a => congrArg Prod.fst (hk k h1 h2 a)
  have x2 := (h2.2.1 q l hfu hl).2 fun k h1 h2 a => congrArg Prod.snd (hk k h1 h2 a)
  obtain ⟨b, hb⟩ := hG (l, .wait q) (by rw [← hAB]; simp) hl
  have hg0 : G l = 0 := hb.trans (by simp [gaugeF, isPM])
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := last_block C.basis C.had C.ph (F := F) ((sft C).frec F)
    ((sft C).frec F) C.nodup hAB hB hh hp hg 0 (⟨0, 0⟩, ⟨0, 0⟩)
  obtain ⟨v1, v2⟩ := last_v C.basis C.had C.ph G (A := A) hB hh hp hg0 0
  rw [hAB] at v1 v2
  rw [← f1, ← f3, ← v1] at x1
  rw [← f2, ← f4, ← v2] at x2
  exact ⟨x1, x2⟩

/-- **Lemma 14.5 for the output** (on the Pauli frames): for the faults `F` of `FT(C)` there are
faults `G` of `C`, trivial (`gaugeF`) at the good locations, whose record is the decoded record of
`FT(C)`, and whose final error is the error of the output of `FT(C)`: if the last location on the
qubit `q` is a wait that is good and has no fault in its gadget and in its leading EC gadget, then
the final error of the data block of `q`, corrected by the tracked estimate, is the codeword of the
final error of `C` on `q`, in both pictures. -/
theorem frame_simS_out (C : Circuit Out) {Φ : Finset (sft C).L} {F : (sft C).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ →
      ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) ∧
      C.frec G = decRecS C.prog C.had C.ph C.basis false ((sft C).frec F) ∧
      ∀ A B l q, A ++ (l, .wait q) :: B = C.prog → (∀ y ∈ B, q ∉ y.2.supp) →
        C.had l = false → C.ph l = false → l ∉ badX C.nodup Φ → (∀ g, F (gs C.prog l g) = 0) →
        (∀ k : Lnk C.prog, k.cons = l → k.val.2 = q → ∀ a, F (DagExRec.Site.ec k a) = 0) →
        Exact ((fun i => ((sft C).endFrame F).1 (Sum.inl q, i)) +
            (outEst C ((sft C).frec F)).1 q) ((C.endFrame G).1 q) ∧
          Exact ((fun i => ((sft C).endFrame F).2 (Sum.inl q, i)) +
            (outEst C ((sft C).frec F)).2 q) ((C.endFrame G).2 q) := by
  obtain ⟨G, hG, hfr, hr⟩ := frame_simS_inv C hF
  exact ⟨G, hG, hfr, exact_of_inv C hG hr⟩

end Main
end STower
