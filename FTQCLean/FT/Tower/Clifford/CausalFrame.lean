/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistillTower

/-!
# Lemma 14.5 in time order: the simulated faults are causal

`STower.exists_run_inv` (Lemma 14.5 on the Pauli frames) and `STower.frame_simS` give, for every
Pauli fault pattern `F` of `FT(C)`, faults `G` of `C` at the bad locations whose Pauli frame has
the decoded record of `FT(C)`. They choose `G` location by location, but by `obtain`: nothing says
that the fault `G l` depends only on what happened up to the block of `l`. For circuits whose
gates are chosen on earlier outcomes (feed-forward), and for the tower of
`FTQCLean.FT.Tower.Magic.DistillTower`, this is needed: the faults the level reduction produces must
be causal.

This file re-runs the induction of Lemma 14.5 as a definition, `CFrame.simRun`: the fault of the
location `l` is chosen (by `Classical.epsilon`) among the faults satisfying the step of the
induction at `l`, a predicate (`CFrame.StepOK`) of the states reached before `l`, of the faults
and records of the blocks up to `l`, and of the flags at `l`. Two runs whose data agree on a
prefix of the program then choose the same faults on that prefix.

## Main statements

* `CFrame.simRun_spec`: the deterministic run satisfies the conclusion of
  `STower.exists_run_inv` (Lemma 14.5 on the Pauli frames).
* `CFrame.frame_simG_inv`: the invariants of Lemma 14.5 hold at every time for `CFrame.simG`.
* `CFrame.frame_simG` (**Lemma 14.5, deterministic form**): `CFrame.simG`, a function of the
  program, the flags and the faults, is trivial (`gaugeF`) at the good locations and its Pauli
  frame has the decoded record of `FT(C)`, as in `STower.frame_simS`.
* `CFrame.simG_local` (**the simulated faults are causal**): if the program is sorted by a rank
  `rk`, the fault `simG … l` depends only on the Hadamard and phase flags of the locations of rank
  at most `rk l` and on the faults of the sites of `FT(C)` whose owners have rank at most `rk l`.
* `CFrame.inv_congr_F`: the invariant of Lemma 14.5 before the locations `rest` reads the faults
  of `FT(C)` only on the blocks before `rest` (`CSSTower.prod_mem_pre_of`: the producer of the link
  entering the first use of a qubit in `rest` is not in `rest`).

## The model

As in `FTQCLean.FT.Tower.Clifford.PhaseStep`: Clifford circuits (preparations, `CNOT`s, Hadamard and
phase gates, waits, `Z`/`X` measurements) and their Steane simulations `FT(C)`, Pauli faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5, Procedure 14.1, Sections 13.2 and 14.4.
-/

open Finset

namespace CFrame

open CSSTower HTower STower ATower

/-! ### The data read by one step -/

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The Pauli frame along a program reads the faults and the flags of its locations only.** -/
theorem frun_congr_mem (β : L → Bool) {had ph had' ph' : L → Bool} {F F' : L → Fault} :
    ∀ (P' : List (L × Op Q)), (∀ x ∈ P', F x.1 = F' x.1 ∧ had x.1 = had' x.1 ∧
      ph x.1 = ph' x.1) → ∀ s, STower.frun β had ph F P' s = STower.frun β had' ph' F' P' s
  | [], _, _ => rfl
  | x :: P', h, s => by
    simp only [STower.frun, List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self
    rw [h1, h2, h3]
    exact frun_congr_mem β P' (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

variable [Fintype L]

/-- **The invariant of Lemma 14.5 before `rest` reads the faults of `FT(C)` only on the blocks
before `rest`** (through the leading EC gadgets of the first uses in `rest`). -/
theorem inv_congr_F {β : L → Bool} {Φ : Finset (Site P)} (hP : (P.map Prod.fst).Nodup)
    {F F' : Site P → PF} {pre rest : List (L × Op Q)} (hpre : pre ++ rest = P)
    (hF : ∀ k : Lnk P, k.val.1 ∈ pre.map Prod.fst →
      ∀ a, F (DagExRec.Site.ec k a) = F' (DagExRec.Site.ec k a))
    {sC : PSt Q L} {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L} :
    CSSTower.Inv hP β Φ F rest sC sF tr ↔ CSSTower.Inv hP β Φ F' rest sC sF tr := by
  have hL : ∀ q j, BitTower.firstUse (skel rest) q = some j →
      (LeadClean F j q ↔ LeadClean F' j q) := by
    intro q j hj
    refine forall_congr' fun k => imp_congr_right fun hc => imp_congr_right fun hq => ?_
    have hm : k.val.1 ∈ pre.map Prod.fst := by
      refine prod_mem_pre_of hP hpre (q := q) (j := j) ?_ ?_ hj
      · rw [← hq, ← hc]
        exact k.nextUse_eq
      · rw [← hq]
        exact k.property.1
    exact forall_congr' fun a => by rw [hF k hm a]
  unfold CSSTower.Inv
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact forall_congr' fun q => forall_congr' fun j => imp_congr_right fun hj =>
    imp_congr_right fun _ => and_congr Iff.rfl (imp_congr (hL q j hj) Iff.rfl)

end Local

/-! ### The deterministic run of Lemma 14.5 -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

/-- The state of `FT(C)` after the block of `x`. -/
def blk (β had ph : L → Bool) (F : Site P → Fault) (x : L × Op Q)
    (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) :
    PSt (FQ P) (Site P) × PSt (FQ P) (Site P) :=
  STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (blockProg P x) sF

/-- **The step of Lemma 14.5 at the location `l`**: the fault `g` of `l` is trivial if `l` is
good, and the invariants of both pictures and the joint invariant hold before `rest`, with the
states of `C` after `l` (fault `g`), of `FT(C)` after the block of `l`, and of the decoder. -/
def StepOK (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool) (Φ : Finset (Site P))
    (F : Site P → Fault) (rX rZ : Site P → Bool) (l : L) (op : Op Q)
    (rest : List (L × Op Q)) (sC : PSt Q L × PSt Q L)
    (sB : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (tr : TrSt Q L × TrSt Q L) (g : Fault) :
    Prop :=
  (l ∉ badX hP Φ → ∃ b, g = gaugeF (β l) op b) ∧
    CSSTower.Inv hP β Φ (fun s => (F s).1) rest (fstepS (β l) (had l) (ph l) l op g sC).1
      sB.1 (trStepS P had ph β false rX rZ tr (l, op)).1 ∧
    CSSTower.Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
      (fstepS (β l) (had l) (ph l) l op g sC).2 sB.2
      (trStepS P had ph β false rX rZ tr (l, op)).2 ∧
    JInv hP Φ rest sB (trStepS P had ph β false rX rZ tr (l, op)).1
      (trStepS P had ph β false rX rZ tr (l, op)).2

/-- The fault chosen at the location `x`. -/
noncomputable def stepG (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool)
    (Φ : Finset (Site P)) (F : Site P → Fault) (rX rZ : Site P → Bool) (x : L × Op Q)
    (rest : List (L × Op Q)) (sC : PSt Q L × PSt Q L)
    (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (tr : TrSt Q L × TrSt Q L) : Fault :=
  Classical.epsilon (StepOK hP β had ph Φ F rX rZ x.1 x.2 rest sC (blk β had ph F x sF) tr)

/-- **The deterministic run of Lemma 14.5**: along the locations `rest`, from the states `sC` of
`C`, `sF` of `FT(C)` and `tr` of the decoder, the fault of every location is the one chosen by
its step (`CFrame.stepG`), and the states are updated. -/
noncomputable def simRun (hP : (P.map Prod.fst).Nodup) (β had ph : L → Bool)
    (Φ : Finset (Site P)) (F : Site P → Fault) (rX rZ : Site P → Bool) :
    List (L × Op Q) → PSt Q L × PSt Q L → PSt (FQ P) (Site P) × PSt (FQ P) (Site P) →
      TrSt Q L × TrSt Q L → L → Fault
  | [], _, _, _ => 0
  | x :: rest, sC, sF, tr =>
    Function.update (simRun hP β had ph Φ F rX rZ rest
      (fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2
        (stepG hP β had ph Φ F rX rZ x rest sC sF tr) sC)
      (blk β had ph F x sF) (trStepS P had ph β false rX rZ tr x)) x.1
      (stepG hP β had ph Φ F rX rZ x rest sC sF tr)

variable {hP : (P.map Prod.fst).Nodup} {β had ph : L → Bool} {Φ : Finset (Site P)}
  {F : Site P → Fault}

theorem simRun_notMem (rX rZ : Site P → Bool) {l : L} :
    ∀ (rest : List (L × Op Q)) sC sF tr, l ∉ rest.map Prod.fst →
      simRun hP β had ph Φ F rX rZ rest sC sF tr l = 0
  | [], _, _, _, _ => rfl
  | x :: rest, sC, sF, tr, hl => by
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [simRun]
    rw [Function.update_of_ne hl.1]
    exact simRun_notMem rX rZ rest _ _ _ hl.2

set_option linter.longDeclaration false in
/-- **Lemma 14.5 on the Pauli frames, deterministic form**: the conclusion of
`STower.exists_run_inv` holds for the faults of the deterministic run `CFrame.simRun`. -/
theorem simRun_spec (hF : ∀ s, s ∉ Φ → F s = 0) (rX rZ : Site P → Bool) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L × PSt Q L)
      (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (tr : TrSt Q L × TrSt Q L),
      CSSTower.Inv hP β Φ (fun s => (F s).1) rest sC.1 sF.1 tr.1 →
      CSSTower.Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest sC.2 sF.2 tr.2 →
      JInv hP Φ rest sF tr.1 tr.2 →
      rX = (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (rest.flatMap (blockProg P)) sF).1.r →
      rZ = (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (rest.flatMap (blockProg P)) sF).2.r →
      (∀ x ∈ rest, x.1 ∉ badX hP Φ → ∃ b,
        simRun hP β had ph Φ F rX rZ rest sC sF tr x.1 = gaugeF (β x.1) x.2 b) ∧
      ∀ A B, A ++ B = rest →
        CSSTower.Inv hP β Φ (fun s => (F s).1) B
          (STower.frun β had ph (simRun hP β had ph Φ F rX rZ rest sC sF tr) A sC).1
          (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
            (A.flatMap (blockProg P)) sF).1 (trackS P had ph β false rX rZ A tr).1 ∧
        CSSTower.Inv hP (fun l => !β l) Φ (fun s => (F s).2) B
          (STower.frun β had ph (simRun hP β had ph Φ F rX rZ rest sC sF tr) A sC).2
          (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
            (A.flatMap (blockProg P)) sF).2 (trackS P had ph β false rX rZ A tr).2 ∧
        JInv hP Φ B (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
            (A.flatMap (blockProg P)) sF) (trackS P had ph β false rX rZ A tr).1
          (trackS P had ph β false rX rZ A tr).2
  | [], _, _, sC, sF, tr, hix, hiz, hj, _, _ =>
    ⟨fun _ h _ => absurd h List.not_mem_nil, fun A B h => by
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
      exact ⟨hix, hiz, hj⟩⟩
  | (l, op) :: rest, pre, hpre, sC, sF, tr, hix, hiz, hj, hrX, hrZ => by
    have hlrest := (link_facts hP hpre).2.2
    have hpre' : (pre ++ [(l, op)]) ++ rest = P := by simpa using hpre
    have hsplit : ∀ A : List (L × Op Q), STower.frun (ftBasis P β false) (ftHad P had)
        (ftHad P ph) F (((l, op) :: A).flatMap (blockProg P)) sF = STower.frun
          (ftBasis P β false) (ftHad P had) (ftHad P ph) F (A.flatMap (blockProg P))
          (blk β had ph F (l, op) sF) := by
      intro A
      rw [List.flatMap_cons, STower.frun_append]
      rfl
    have hex : ∃ g, StepOK hP β had ph Φ F rX rZ l op rest sC (blk β had ph F (l, op) sF) tr g :=
      exists_inv_step hF hpre hix hiz hj hrX hrZ rfl
    obtain ⟨hg0, hix0, hiz0, hj0⟩ := Classical.epsilon_spec hex
    change (_ → ∃ b, stepG hP β had ph Φ F rX rZ (l, op) rest sC sF tr = _) at hg0
    change CSSTower.Inv hP β Φ _ rest (fstepS (β l) (had l) (ph l) l op
      (stepG hP β had ph Φ F rX rZ (l, op) rest sC sF tr) sC).1 _ _ at hix0
    change CSSTower.Inv hP _ Φ _ rest (fstepS (β l) (had l) (ph l) l op
      (stepG hP β had ph Φ F rX rZ (l, op) rest sC sF tr) sC).2 _ _ at hiz0
    have e : simRun hP β had ph Φ F rX rZ ((l, op) :: rest) sC sF tr =
        Function.update (simRun hP β had ph Φ F rX rZ rest
          (fstepS (β l) (had l) (ph l) l op
            (stepG hP β had ph Φ F rX rZ (l, op) rest sC sF tr) sC)
          (blk β had ph F (l, op) sF) (trStepS P had ph β false rX rZ tr (l, op))) l
          (stepG hP β had ph Φ F rX rZ (l, op) rest sC sF tr) := rfl
    rw [e]
    generalize stepG hP β had ph Φ F rX rZ (l, op) rest sC sF tr = g at hg0 hix0 hiz0
    obtain ⟨hG, hr⟩ := simRun_spec hF rX rZ rest (pre ++ [(l, op)]) hpre' _ _ _ hix0 hiz0 hj0
      (by rw [hrX, hsplit]) (by rw [hrZ, hsplit])
    generalize simRun hP β had ph Φ F rX rZ rest _ _ _ = G at hG hr
    refine ⟨fun x hx hxb => ?_, fun A B hAB => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hg0 hxb
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [Function.update_of_ne this]
        exact hG x hx hxb
    · rcases A with _ | ⟨y, A⟩
      · obtain rfl : B = (l, op) :: rest := hAB
        exact ⟨hix, hiz, hj⟩
      · rw [List.cons_append, List.cons.injEq] at hAB
        obtain ⟨rfl, hAB⟩ := hAB
        have hcong : STower.frun β had ph (Function.update G l g) ((l, op) :: A) sC =
            STower.frun β had ph G A (fstepS (β l) (had l) (ph l) l op g sC) := by
          simp only [STower.frun, List.foldl_cons, Function.update_self]
          rw [← STower.frun]
          exact frunS_congr β had ph (fun x hx => by
            have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr
              ⟨x, hAB ▸ List.mem_append_left _ hx, rfl⟩)
            simp [this]) _
        rw [hcong, hsplit]
        exact hr A B hAB

/-! ### Two runs agreeing on a prefix -/

/-- **Two runs whose data agree on a prefix `A` of the program choose the same faults on `A`**:
the flags at the locations of `A`, the faults and the records of the sites of their blocks. -/
theorem simRun_local {had' ph' : L → Bool} {F' : Site P → Fault}
    {rX rZ rX' rZ' : Site P → Bool} {A B : List (L × Op Q)} (hAB : A ++ B = P)
    (hf : ∀ x ∈ A, had x.1 = had' x.1 ∧ ph x.1 = ph' x.1)
    (hF : ∀ s, owner P s ∈ A.map Prod.fst → F s = F' s)
    (hX : ∀ s, owner P s ∈ A.map Prod.fst → rX s = rX' s)
    (hZ : ∀ s, owner P s ∈ A.map Prod.fst → rZ s = rZ' s) :
    ∀ (A' pre : List (L × Op Q)), pre ++ A' = A → ∀ sC sF tr, ∀ l ∈ A'.map Prod.fst,
      simRun hP β had ph Φ F rX rZ (A' ++ B) sC sF tr l =
        simRun hP β had' ph' Φ F' rX' rZ' (A' ++ B) sC sF tr l
  | [], _, _, _, _, _, l, hl => absurd hl (by simp)
  | x :: A', pre, hpre, sC, sF, tr, l, hl => by
    have hxA : x ∈ A := by rw [← hpre]; simp
    have hxA' : x.1 ∈ A.map Prod.fst := List.mem_map_of_mem hxA
    have hb : blk β had ph F x sF = blk β had' ph' F' x sF := by
      unfold blk
      refine frun_congr_mem _ (blockProg P x) (fun y hy => ?_) sF
      have ho : owner P y.1 = x.1 := owner_of_mem_block (List.mem_map_of_mem hy)
      refine ⟨hF _ (ho ▸ hxA'), ftHad_congr _ _ _ ?_, ftHad_congr _ _ _ ?_⟩
      · rw [ho]
        exact (hf x hxA).1
      · rw [ho]
        exact (hf x hxA).2
    have ht : trStepS P had ph β false rX rZ tr x = trStepS P had' ph' β false rX' rZ' tr x :=
      trStepS_congr_block β false tr x (hf x hxA).1 (hf x hxA).2
        (fun s hs => hX s (hs ▸ hxA')) (fun s hs => hZ s (hs ▸ hxA'))
    have ht' : trStepS P had ph β false rX rZ tr (x.1, x.2) =
        trStepS P had' ph' β false rX' rZ' tr (x.1, x.2) := ht
    have hpre2 : (pre ++ [x]) ++ (A' ++ B) = P := by rw [← hAB, ← hpre]; simp
    have hsub : ∀ k : Lnk P, k.val.1 ∈ (pre ++ [x]).map Prod.fst →
        ∀ a, F (DagExRec.Site.ec k a) = F' (DagExRec.Site.ec k a) := by
      intro k hk a
      refine hF _ ?_
      change k.val.1 ∈ A.map Prod.fst
      rw [← hpre]
      simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons, List.map_nil,
        List.not_mem_nil, or_false] at hk ⊢
      tauto
    have hstep : StepOK hP β had ph Φ F rX rZ x.1 x.2 (A' ++ B) sC (blk β had ph F x sF) tr =
        StepOK hP β had' ph' Φ F' rX' rZ' x.1 x.2 (A' ++ B) sC (blk β had' ph' F' x sF) tr := by
      funext g
      apply propext
      unfold StepOK
      rw [hb, ht', (hf x hxA).1, (hf x hxA).2]
      exact and_congr Iff.rfl (and_congr
        (inv_congr_F hP hpre2 fun k hk a => congrArg Prod.fst (hsub k hk a))
        (and_congr (inv_congr_F hP hpre2 fun k hk a => congrArg Prod.snd (hsub k hk a))
          Iff.rfl))
    have hg : stepG hP β had ph Φ F rX rZ x (A' ++ B) sC sF tr =
        stepG hP β had' ph' Φ F' rX' rZ' x (A' ++ B) sC sF tr := by
      unfold stepG
      rw [hstep]
    simp only [List.cons_append, simRun]
    rw [hg, hb, ht, (hf x hxA).1, (hf x hxA).2]
    by_cases hlx : l = x.1
    · subst hlx
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hlx, Function.update_of_ne hlx]
      have hl' : l ∈ A'.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hl
        exact hl.resolve_left hlx
      exact simRun_local hAB hf hF hX hZ A' (pre ++ [x]) (by rw [← hpre]; simp) _ _ _ l hl'

/-! ### The deterministic simulation of `FT(C)` -/

variable (β had ph) in
/-- The Pauli frame of `FT(C)` with the faults `F`, from the start. -/
def ftFrame (F : Site P → Fault) : PSt (FQ P) (Site P) × PSt (FQ P) (Site P) :=
  STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (P.flatMap (blockProg P)) 0

variable (hP β had ph Φ F) in
/-- **The faults of `C` simulating the faults `F` of `FT(C)`** (Lemma 14.5, deterministic form):
the deterministic run along the whole program, on the records of the Pauli frame of `FT(C)`. -/
noncomputable def simG : L → Fault :=
  simRun hP β had ph Φ F (ftFrame β had ph F).1.r (ftFrame β had ph F).2.r P (0, 0) 0
    (⟨0, 0⟩, ⟨0, 0⟩)

/-- **The simulated faults are causal.** If the program is sorted by the rank `rk`, the fault
`simG … l` depends only on the Hadamard and phase flags of the locations of rank at most `rk l`
and on the faults of `FT(C)` at the sites whose owners have rank at most `rk l`. -/
theorem simG_local (rk : L → ℕ) (hs : P.Pairwise fun x y => rk x.1 ≤ rk y.1)
    {had' ph' : L → Bool} {F' : Site P → Fault} (l0 : L)
    (hf : ∀ l, rk l ≤ rk l0 → had l = had' l ∧ ph l = ph' l)
    (hF : ∀ s, rk (owner P s) ≤ rk l0 → F s = F' s) :
    simG hP β had ph Φ F l0 = simG hP β had' ph' Φ F' l0 := by
  by_cases hl : l0 ∈ P.map Prod.fst
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨S, T, hST⟩ := List.append_of_mem hx
    have hAB : (S ++ [x]) ++ T = P := by rw [hST]; simp
    have hA : ∀ y ∈ S ++ [x], rk y.1 ≤ rk x.1 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · have hs' := hST ▸ hs
        exact (List.pairwise_append.mp hs').2.2 y hy x List.mem_cons_self
      · rw [List.mem_singleton.mp hy]
    have hAo : ∀ s, owner P s ∈ (S ++ [x]).map Prod.fst → rk (owner P s) ≤ rk x.1 :=
      fun s hs => by
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hs
        rw [← he]
        exact hA y hy
    have hFA : ∀ s, owner P s ∈ (S ++ [x]).map Prod.fst → F s = F' s :=
      fun s hs => hF s (hAo s hs)
    have hflat : P.flatMap (blockProg P) =
        (S ++ [x]).flatMap (blockProg P) ++ T.flatMap (blockProg P) := by
      rw [← List.flatMap_append, hAB]
    have hdisj : ∀ s, owner P s ∈ (S ++ [x]).map Prod.fst →
        s ∉ (T.flatMap (blockProg P)).map Prod.fst := by
      intro s hs hm
      rw [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨z, hz, hsz⟩ := hm
      have ho := owner_of_mem_block hsz
      have hnd : (((S ++ [x]) ++ T).map Prod.fst).Nodup := hAB ▸ hP
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ hs _ (List.mem_map_of_mem hz) ho
    have hpref : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        ((S ++ [x]).flatMap (blockProg P)) 0 = STower.frun (ftBasis P β false) (ftHad P had')
          (ftHad P ph') F' ((S ++ [x]).flatMap (blockProg P)) 0 := by
      refine frun_congr_mem _ _ (fun y hy => ?_) 0
      obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy
      have ho : owner P y.1 = z.1 := owner_of_mem_block (List.mem_map_of_mem hyz)
      have hzA : owner P y.1 ∈ (S ++ [x]).map Prod.fst := ho ▸ List.mem_map_of_mem hz
      refine ⟨hFA _ hzA, ftHad_congr _ _ _ (hf _ (hAo _ hzA)).1,
        ftHad_congr _ _ _ (hf _ (hAo _ hzA)).2⟩
    have hrec : ∀ s, owner P s ∈ (S ++ [x]).map Prod.fst →
        (ftFrame β had ph F).1.r s = (ftFrame β had' ph' F').1.r s ∧
          (ftFrame β had ph F).2.r s = (ftFrame β had' ph' F').2.r s := by
      intro s hs
      unfold ftFrame
      rw [hflat, STower.frun_append, STower.frun_append]
      have h1 := STower.frun_r_notMem (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (hdisj s hs) (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          ((S ++ [x]).flatMap (blockProg P)) 0)
      have h2 := STower.frun_r_notMem (ftBasis P β false) (ftHad P had') (ftHad P ph') F'
        (hdisj s hs) (STower.frun (ftBasis P β false) (ftHad P had') (ftHad P ph') F'
          ((S ++ [x]).flatMap (blockProg P)) 0)
      rw [h1.1, h1.2, h2.1, h2.2, hpref]
      exact ⟨rfl, rfl⟩
    have key := simRun_local (hP := hP) (β := β) (had := had) (ph := ph) (Φ := Φ) (F := F)
      (had' := had') (ph' := ph') (F' := F') (rX := (ftFrame β had ph F).1.r)
      (rZ := (ftFrame β had ph F).2.r) (rX' := (ftFrame β had' ph' F').1.r)
      (rZ' := (ftFrame β had' ph' F').2.r) hAB (fun y hy => hf _ (hA y hy)) hFA
      (fun s hs => (hrec s hs).1) (fun s hs => (hrec s hs).2) (S ++ [x]) [] rfl (0, 0) 0
      (⟨0, 0⟩, ⟨0, 0⟩) x.1 (by simp)
    rw [hAB] at key
    exact key
  · unfold simG
    rw [simRun_notMem _ _ P _ _ _ hl, simRun_notMem _ _ P _ _ _ hl]

/-- **Lemma 14.5 for the Pauli frames at every time, deterministic form** (as
`STower.frame_simS_inv`): the faults `simG` are trivial at the good locations, the record of their
Pauli frame is the decoded record of the Pauli frame of `FT(C)`, and the invariants of the two
pictures hold between the two frames at every point of the program. -/
theorem frame_simG_inv {Out : Type} (C : STower.Circuit Out) {Φ : Finset (sft C).L}
    {F : (sft C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    (∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ →
      ∃ b, simG C.nodup C.basis C.had C.ph Φ F x.1 = gaugeF (C.basis x.1) x.2 b) ∧
      C.frec (simG C.nodup C.basis C.had C.ph Φ F) =
        decRecS C.prog C.had C.ph C.basis false ((sft C).frec F) ∧
      ∀ A B, A ++ B = C.prog →
        CSSTower.Inv C.nodup C.basis Φ (fun s => (F s).1) B
          (STower.frun C.basis C.had C.ph (simG C.nodup C.basis C.had C.ph Φ F) A 0).1
          (STower.frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph) F
            (A.flatMap (blockProg C.prog)) 0).1
          (trackS C.prog C.had C.ph C.basis false ((sft C).frec F) ((sft C).frec F) A
            (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
        CSSTower.Inv C.nodup (fun l => !C.basis l) Φ (fun s => (F s).2) B
          (STower.frun C.basis C.had C.ph (simG C.nodup C.basis C.had C.ph Φ F) A 0).2
          (STower.frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph) F
            (A.flatMap (blockProg C.prog)) 0).2
          (trackS C.prog C.had C.ph C.basis false ((sft C).frec F) ((sft C).frec F) A
            (⟨0, 0⟩, ⟨0, 0⟩)).2 := by
  have hfr : (sft C).frec F = crec (ftBasis C.prog C.basis false)
      (ftFrame (P := C.prog) C.basis C.had C.ph F) := rfl
  rw [hfr]
  obtain ⟨hG, hr⟩ := simRun_spec (hP := C.nodup) (β := C.basis) (had := C.had)
    (ph := C.ph) (Φ := Φ) (F := F) hF (ftFrame (P := C.prog) C.basis C.had C.ph F).1.r
    (ftFrame (P := C.prog) C.basis C.had C.ph F).2.r C.prog [] rfl (0, 0) 0 (⟨0, 0⟩, ⟨0, 0⟩)
    (inv_init C.nodup C.basis Φ _) (inv_init C.nodup _ Φ _) (jinv_init C.nodup Φ) rfl rfl
  change ∀ A B, A ++ B = C.prog → CSSTower.Inv C.nodup C.basis Φ _ B (STower.frun C.basis C.had C.ph
    (simG C.nodup C.basis C.had C.ph Φ F) A 0).1 _ _ ∧ CSSTower.Inv C.nodup _ Φ _ B (STower.frun
      C.basis C.had C.ph (simG C.nodup C.basis C.had C.ph Φ F) A 0).2 _ _ ∧ _ at hr
  set S := ftFrame (P := C.prog) C.basis C.had C.ph F with hS
  have hc := trackS_congr (P := C.prog) C.had C.ph C.basis (rX := S.1.r) (rZ := S.2.r)
    (r := crec (ftBasis C.prog C.basis false) S) (fun s hs => by simp [crec, hs])
    (fun s hs => by simp [crec, hs])
  simp only [hc] at hr
  refine ⟨hG, ?_, fun A B hAB => ⟨(hr A B hAB).1, (hr A B hAB).2.1⟩⟩
  obtain ⟨h1, h2, -⟩ := hr C.prog [] (List.append_nil _)
  funext l
  rw [decRecS, STower.Circuit.frec, crec]
  split_ifs with hb
  · exact h2.1 l (by simp [hb])
  · exact h1.1 l (by simpa using hb)

/-- **Lemma 14.5 for the Pauli frames, deterministic form** (as `STower.frame_simS`): the faults
`simG` are trivial at the good locations, and the record of their Pauli frame is the decoded
record of the Pauli frame of `FT(C)`. -/
theorem frame_simG {Out : Type} (C : STower.Circuit Out) {Φ : Finset (sft C).L}
    {F : (sft C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    (∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ →
      ∃ b, simG C.nodup C.basis C.had C.ph Φ F x.1 = gaugeF (C.basis x.1) x.2 b) ∧
      C.frec (simG C.nodup C.basis C.had C.ph Φ F) =
        decRecS C.prog C.had C.ph C.basis false ((sft C).frec F) :=
  let ⟨h1, h2, _⟩ := frame_simG_inv C hF
  ⟨h1, h2⟩

end Run

end CFrame
