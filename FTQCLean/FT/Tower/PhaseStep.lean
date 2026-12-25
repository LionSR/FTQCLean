/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseJoint

/-!
# Lemma 14.5 for circuits with phase gates: the Pauli frames

This file proves the inductive step of Gottesman's Lemma 14.5 for Clifford circuits
(preparations, `CNOT`, Hadamard and phase gates, waits, `Z` and `X` measurements) and their
fault-tolerant simulations `FT(C)` (`STower.sft`), on the Pauli frames of the two pictures.

The invariants of `FTQCLean.FT.Tower.QuantumThreshold` (`CSSTower.Inv`, one per picture) are kept
together with a joint invariant (`STower.JInv`): before a good location, the `X` and `Z` errors
left on each data block are jointly bounded (`STower.JN`). The joint invariant is restored by the
EC gadgets of every location (`STower.jinv_step`, from `STower.ecs_joint`), and it is what the
transversal phase gate `S̄`, which adds the `X` error of its block to its `Z` error, needs to keep
the invariant of the Z picture (`STower.inv_step_s`).

## Main statements

* `STower.frun_gadS`: the transversal phase gate on the frame.
* `STower.jinv_step`: the joint invariant is kept through any location.
* `STower.inv_step_s`: one step of Lemma 14.5 at a phase gate, in both pictures.
* `STower.exists_inv_step`: one step of Lemma 14.5 at any location.
* `STower.exists_run_s` (**Lemma 14.5 on the Pauli frames**): from states satisfying the
  invariants, the Pauli frame of `C` with faults that vanish at the good locations up to trivial
  faults has the records decoded from the Pauli frame of `FT(C)`.

## The model

As in `FTQCLean.FT.Tower.HadamardThreshold`: Pauli faults fixed in advance at every location of
`FT(C)`; one fault counts once for both pictures. A phase gate of `C` is a wait with the phase flag
(`STower.Circuit.ph`); its gadget is the transversal `S̄ = (S†)^⊗7`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5, Section 13.1.2 (transversal gates of the Steane code).
-/

open Finset

namespace STower

open CSSTower HTower

/-! ### The joint invariant -/

section JStep

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {Φ : Finset (Site P)} {F : Site P → Fault}

/-- **The joint invariant**: before a good location, the errors of the two pictures left on the
data block of each of its qubits are jointly bounded. -/
def JInv (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) (rest : List (L × Op Q))
    (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (trx trz : TrSt Q L) : Prop :=
  ∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ badX hP Φ →
    JN (bw sF.1 q + trx.est q) (bw sF.2 q + trz.est q)

theorem jinv_init (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) :
    JInv hP Φ P 0 ⟨0, 0⟩ ⟨0, 0⟩ := fun q _ _ _ => by
  have h0 : bw (0 : PSt (FQ P) (Site P)) q + (0 : Q → W7) q = 0 := by
    funext i
    rfl
  refine Or.inl ?_
  change syn (bw (0 : PSt (FQ P) (Site P)) q + (0 : Q → W7) q) = 0
  rw [h0]
  exact syn_zero

/-- **The joint invariant is kept through any location**: the EC gadgets of its outgoing links
reset the errors on its data blocks, and the other blocks are not touched. -/
theorem jinv_step (β : L → Bool) (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)}
    {l : L} {op : Op Q} (hpre : pre ++ (l, op) :: rest = P)
    {sF sG : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz trGx trGz : TrSt Q L}
    {rX rZ : Site P → Bool} (hj : JInv hP Φ ((l, op) :: rest) sF trx trz)
    (hloc : ∀ q, q ∉ op.supp → bw sG.1 q = bw sF.1 q ∧ bw sG.2 q = bw sF.2 q ∧
      trGx.est q = trx.est q ∧ trGz.est q = trz.est q)
    (hrx : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → rX (DagExRec.Site.ec k a) =
      (run (ftBasis P β false) (ecsOf P l op.supp) (fun s => (F s).1) 0 sG.1).r
        (DagExRec.Site.ec k a))
    (hrz : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → rZ (DagExRec.Site.ec k a) =
      (run (ftBasis P (fun l => !β l) true) (ecsOf P l op.supp) (fun s => (F s).2) 0 sG.2).r
        (DagExRec.Site.ec k a)) :
    JInv hP Φ rest (run (ftBasis P β false) (ecsOf P l op.supp) (fun s => (F s).1) 0 sG.1,
        run (ftBasis P (fun l => !β l) true) (ecsOf P l op.supp) (fun s => (F s).2) 0 sG.2)
      (trEcs P false l rX trGx op.supp) (trEcs P true l rZ trGz op.supp) := by
  intro q j hjq hjg
  by_cases hq : q ∈ op.supp
  · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hjq
    have hG : ∀ s, s ∉ Φ → indF F s = 0 := fun s hs => by simp [indF, hF s hs]
    obtain ⟨a₀, ha₀⟩ := part_single (hP := hP) hG hjg
      (fun a => (DagExRec.Site.ec (⟨(l, q), hk⟩ : Lnk P) a : Site P)) (inX_lead hkc)
      fun _ _ he => (DagExRec.Site.ec_injective2 he).2
    exact ecs_joint β F l op.supp op.supp_nodup sG.1 sG.2 trGx trGz rX rZ hrx hrz q hq hk
      ⟨a₀, fun a ha => indF_zero (ha₀ a ha)⟩
  · obtain ⟨e1, e2, -⟩ := ecs_x (β := β) (o := false) (F := fun s => (F s).1) (ω := 0) l op.supp
      op.supp_nodup sG.1 trGx rX hrx
    obtain ⟨f1, f2, -⟩ := ecs_x (β := fun l => !β l) (o := true) (F := fun s => (F s).2) (ω := 0)
      l op.supp op.supp_nodup sG.2 trGz rZ hrz
    obtain ⟨x1, x2⟩ := e1 q (Or.inl hq)
    obtain ⟨z1, z2⟩ := f1 q (Or.inl hq)
    obtain ⟨g1, g2, g3, g4⟩ := hloc q hq
    simp only
    rw [x1, x2, z1, z2, g1, g2, g3, g4]
    have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
      simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hjq]
    exact hj q j hfu hjg

end JStep

/-! ### One step at a phase gate -/

section SStep

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {Φ : Finset (Site P)}

omit [Fintype L] in
theorem sword (a b c d e : W7) : a + b + c + (d + e) = a + d + (b + e) + c := by
  funext i
  simp only [Pi.add_apply]
  cases a i <;> cases b i <;> cases c i <;> cases d i <;> cases e i <;> rfl

/-- **The `Z` word after the phase gadget** (at a good location): the sum of the two words before
it, jointly bounded, with the faults of the transversal locations, decodes to the sum of the bits
of `C`. -/
theorem sword_good {Gf Fp Fx Fz : Site P → PF} (hG : ∀ s, s ∉ Φ → Gf s = 0)
    (hp : ∀ s, Gf s = 0 → Fp s = 0) (hx : ∀ s, Gf s = 0 → Fx s = 0)
    (hz : ∀ s, Gf s = 0 → Fz s = 0) {l : L} (hl : l ∉ badX hP Φ) (q : Q) {wx wz : W7}
    {a b : Bool} (hjn : JN wz wx) (hix : Near wx a ∧ (LeadClean Fx l q → Exact wx a))
    (hiz : Near wz b ∧ (LeadClean Fz l q → Exact wz b)) :
    Near (wz + wx + fD (gs P l) Fp) (b + a) ∧
      (Clean Gf (gs P l) → (∀ q', LeadClean Gf l q') →
        Exact (wz + wx + fD (gs P l) Fp) (b + a)) := by
  by_cases hc : Clean Gf (gs P l)
  · have h0 : fD (gs P l) Fp = 0 := funext fun i => by
      simp only [fD, hp _ (hc _)]
      rfl
    rw [h0, add_zero]
    exact ⟨near_add_jn hjn hiz.1 hix.1, fun _ hlc => exact_add_jn
      (hiz.2 (leadClean_mono hz (hlc q))) (hix.2 (leadClean_mono hx (hlc q)))⟩
  · obtain ⟨g₀, hg₀⟩ := gad_single (hP := hP) hG hl
    obtain ⟨i, x, -, hD, -⟩ := single_coup (F := Fp) (lab := gs P l)
      ⟨g₀, fun g hg => hp _ (hg₀ g hg)⟩
    rw [hD]
    have hlc := lead_of_gad hG hl hc q
    exact ⟨(exact_add_jn (hiz.2 (leadClean_mono hz hlc))
      (hix.2 (leadClean_mono hx hlc))).near_add_sing i x, fun h => absurd h hc⟩

omit [Fintype L] in
/-- The sites of the EC gadgets carry no phase flag. -/
theorem ftHad_ecs (ph : L → Bool) (l : L) (qs : List Q) :
    ∀ y ∈ ecsOf P l qs, ftHad P ph y.1 = false := by
  intro y hy
  obtain ⟨k, a, -, -, he⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
  rw [he]
  rfl

/-- **One step of Lemma 14.5 at a phase gate**, in both pictures: the invariant of the X picture
is kept as through a wait; the one of the Z picture, whose error gets the error of the X picture,
is kept by the joint invariant; a good phase gate is ideal in `C`, a bad one gets the decoded
outputs as its fault. The joint invariant is kept. -/
theorem inv_step_s {β had ph : L → Bool} {F : Site P → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (L × Op Q)} {l : L} {q : Q}
    (hpre : pre ++ (l, .wait q) :: rest = P) (hp : ph l = true) (hS : isHAt P ph l = true)
    {sCx sCz : PSt Q L} {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz : TrSt Q L}
    {rX rZ : Site P → Bool}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, .wait q) :: rest) sCx sF.1 trx)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, .wait q) :: rest) sCz sF.2 trz)
    (hj : JInv hP Φ ((l, .wait q) :: rest) sF trx trz)
    (hrX : ∀ s ∈ (blockProg P (l, .wait q)).map Prod.fst, rX s =
      (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, .wait q)) sF).1.r s)
    (hrZ : ∀ s ∈ (blockProg P (l, .wait q)).map Prod.fst, rZ s =
      (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, .wait q)) sF).2.r s) :
    ∃ g : Fault, (l ∉ badX hP Φ → g = 0) ∧
      Inv hP β Φ (fun s => (F s).1) rest
        (fstepS (β l) (had l) (ph l) l (.wait q) g (sCx, sCz)).1
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          (blockProg P (l, .wait q)) sF).1
        (trStepS P had ph β false rX rZ (trx, trz) (l, .wait q)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstepS (β l) (had l) (ph l) l (.wait q) g (sCx, sCz)).2
        (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          (blockProg P (l, .wait q)) sF).2
        (trStepS P had ph β false rX rZ (trx, trz) (l, .wait q)).2 ∧
      JInv hP Φ rest (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
          (blockProg P (l, .wait q)) sF)
        (trStepS P had ph β false rX rZ (trx, trz) (l, .wait q)).1
        (trStepS P had ph β false rX rZ (trx, trz) (l, .wait q)).2 := by
  set FX : Site P → PF := fun s => (F s).1
  set FZ : Site P → PF := fun s => (F s).2
  set sG := STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F (gadProg P l (.wait q)) sF
  have hblock : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (blockProg P (l, .wait q)) sF =
      (run (ftBasis P β false) (ecsOf P l [q]) FX 0 sG.1,
        run (ftBasis P (fun l => !β l) true) (ecsOf P l [q]) FZ 0 sG.2) := by
    rw [blockProg, STower.frun_append, frun_noPh _ _ _ _ _ (ftHad_ecs ph l _), frun_ecs]
    rfl
  obtain ⟨g1, g2, g3, -, -⟩ := frun_gadS β had ph F l q hS sF
  have hmemE : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ [q] →
      (DagExRec.Site.ec k a : Site P) ∈ (blockProg P (l, .wait q)).map Prod.fst := by
    intro k a hk hq
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq a)
  have hrx : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ (Op.wait q).supp →
      rX (DagExRec.Site.ec k a) = (run (ftBasis P β false) (ecsOf P l (Op.wait q).supp) FX 0
        sG.1).r (DagExRec.Site.ec k a) := fun k a hk hq => by
    rw [hrX _ (hmemE k a hk hq), hblock]
    rfl
  have hrz : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ (Op.wait q).supp →
      rZ (DagExRec.Site.ec k a) = (run (ftBasis P (fun l => !β l) true)
        (ecsOf P l (Op.wait q).supp) FZ 0 sG.2).r (DagExRec.Site.ec k a) := fun k a hk hq => by
    rw [hrZ _ (hmemE k a hk hq), hblock]
    rfl
  set trGz : TrSt Q L := ⟨Function.update trz.est q (trz.est q + trx.est q), trz.reg⟩
  have htr : trStepS P had ph β false rX rZ (trx, trz) (l, .wait q) =
      (trEcs P false l rX trx [q], trEcs P true l rZ trGz [q]) := by
    simp [trStepS, hp, trGz]
  have hloc' : ∀ q', q' ∉ (Op.wait q).supp → bw sG.1 q' = bw sF.1 q' ∧ bw sG.2 q' = bw sF.2 q' ∧
      trx.est q' = trx.est q' ∧ trGz.est q' = trz.est q' := fun q' hq' => by
    have hne : q' ≠ q := by simpa [Op.supp] using hq'
    exact ⟨(g1 q' hne).1, (g1 q' hne).2, rfl, by simp [trGz, hne]⟩
  have hjs := jinv_step β hF hpre hj hloc' hrx hrz
  rw [hblock, htr, hp]
  have hfu : BitTower.firstUse (skel ((l, Op.wait q) :: rest)) q = some l := by
    simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, Op.supp]
  have hfs : ∀ g : Fault, fstepS (β l) (had l) true l (.wait q) g (sCx, sCz) =
      (⟨Function.update sCx.v q (sCx.v q + g.1.1.1), sCx.r⟩,
        ⟨Function.update sCz.v q (sCz.v q + sCx.v q + g.2.1.1), sCz.r⟩) := fun g => rfl
  have hFX : ∀ s, s ∉ Φ → FX s = 0 := fun s hs => by simp only [FX, hF s hs]; rfl
  have hFZ : ∀ s, s ∉ Φ → FZ s = 0 := fun s hs => by simp only [FZ, hF s hs]; rfl
  have hG : ∀ s, s ∉ Φ → indF F s = 0 := fun s hs => by simp [indF, hF s hs]
  have hGX : ∀ s, indF F s = 0 → FX s = 0 := fun s h => by simp only [FX, indF_zero h]; rfl
  have hGZ : ∀ s, indF F s = 0 → FZ s = 0 := fun s h => by simp only [FZ, indF_zero h]; rfl
  by_cases hl : l ∈ badX hP Φ
  · set Dx := dec (bw (run (ftBasis P β false) (ecsOf P l [q]) FX 0 sG.1) q +
      (trEcs P false l rX trx [q]).est q)
    set Dz := dec (bw (run (ftBasis P (fun l => !β l) true) (ecsOf P l [q]) FZ 0 sG.2) q +
      (trEcs P true l rZ trGz [q]).est q)
    refine ⟨(((Dx + sCx.v q, false), false), ((Dz + sCz.v q + sCx.v q, false), false)),
      fun h => absurd hl h, ?_, ?_, hjs⟩
    · rw [hfs]
      refine finish_bad (o := false) (ω := 0) hpre hl hix (fun q' hq' => ?_) hix.1
        (fun q₀ hq₀ _ => ?_) hrx
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).1, rfl, by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [Function.update_self]
        change sCx.v q₀ + (Dx + sCx.v q₀) = Dx
        cases sCx.v q₀ <;> cases Dx <;> rfl
    · rw [hfs]
      refine finish_bad (o := true) (ω := 0) hpre hl hiz (fun q' hq' => ?_) hiz.1
        (fun q₀ hq₀ _ => ?_) hrz
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).2, by simp [trGz, hne], by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [Function.update_self]
        change sCz.v q₀ + sCx.v q₀ + (Dz + sCz.v q₀ + sCx.v q₀) = Dz
        cases sCx.v q₀ <;> cases sCz.v q₀ <;> cases Dz <;> rfl
  · refine ⟨0, fun _ => rfl, ?_, ?_, hjs⟩
    · rw [hfs]
      refine finish_goodH (o := false) (ω := 0) hFX hG hGX hpre hl hix (fun q' hq' => ?_) hix.1
        (fun q₀ hq₀ => ?_) (fun hΦ q₀ hq₀ => ?_) hrx
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).1, rfl, by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        have e2 : bw sG.1 q₀ = bw sF.1 q₀ + fD (gs P l) FX := g2
        have ev : (⟨Function.update sCx.v q₀ (sCx.v q₀ + (0 : Fault).1.1.1), sCx.r⟩ :
            PSt Q L).v q₀ = sCx.v q₀ := by simp
        rw [ev, e2]
        exact hword_had (hP := hP) hG hGX hGX hl q₀ (hix.2.1 q₀ l hfu hl)
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        exact hix.2.2 hΦ q₀
    · rw [hfs]
      refine finish_goodH (o := true) (ω := 0) hFZ hG hGZ hpre hl hiz (fun q' hq' => ?_) hiz.1
        (fun q₀ hq₀ => ?_) (fun hΦ q₀ hq₀ => ?_) hrz
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).2, by simp [trGz, hne], by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        have e3 : bw sG.2 q₀ = bw sF.2 q₀ + bw sF.1 q₀ + fD (gs P l) FZ := g3
        have ev : (⟨Function.update sCz.v q₀ (sCz.v q₀ + sCx.v q₀ + (0 : Fault).2.1.1), sCz.r⟩ :
            PSt Q L).v q₀ = sCz.v q₀ + sCx.v q₀ := by simp
        have et : trGz.est q₀ = trz.est q₀ + trx.est q₀ := by simp [trGz]
        rw [ev, et, e3, sword]
        exact sword_good (hP := hP) hG hGZ hGX hGZ hl q₀ (hj q₀ l hfu hl).symm
          (hix.2.1 q₀ l hfu hl) (hiz.2.1 q₀ l hfu hl)
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [trGz, Function.update_self, hix.2.2 hΦ q₀, hiz.2.2 hΦ q₀, add_zero]

end SStep

/-! ### The joint invariant at the other locations -/

section JOther

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {Φ : Finset (Site P)}

omit [Fintype L] in
/-- The tracker of a gadget changes the estimates of its qubits only. -/
theorem trGad_est_of_notMem (b : Bool) (l : L) (r : Site P → Bool) (tr : TrSt Q L) {op : Op Q}
    {q : Q} (hq : q ∉ op.supp) : (trGad P b l r tr op).est q = tr.est q := by
  cases op <;> simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq <;>
    simp only [trGad] <;> split_ifs <;> simp [Function.update_of_ne, hq]

omit [Fintype L] in
/-- A gadget changes the data blocks of its qubits only. -/
theorem bw_gad_of_notMem (β : Site P → Bool) (F : Site P → PF) (ω : Site P → Bool) (l : L)
    {op : Op Q} {q : Q} (hq : q ∉ op.supp) (s : PSt (FQ P) (Site P)) :
    bw (run β (gProg (gs P l) (gadOp l op)) F ω s) q = bw s q := by
  funext i
  refine run_v_of_notMem (fun y hy => ?_) s
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  exact gadOp_notMem l op g hq i

/-- **The joint invariant through a location of type `CSS`** (no Hadamard or phase gate). -/
theorem jinv_css (β : L → Bool) {F : Site P → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (L × Op Q)} {l : L} {op : Op Q} (hpre : pre ++ (l, op) :: rest = P)
    {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz : TrSt Q L}
    {rX rZ : Site P → Bool} (hj : JInv hP Φ ((l, op) :: rest) sF trx trz)
    (hrX : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rX s =
      (run (ftBasis P β false) (blockProg P (l, op)) (fun s => (F s).1) 0 sF.1).r s)
    (hrZ : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rZ s =
      (run (ftBasis P (fun l => !β l) true) (blockProg P (l, op)) (fun s => (F s).2) 0 sF.2).r s) :
    JInv hP Φ rest (run (ftBasis P β false) (blockProg P (l, op)) (fun s => (F s).1) 0 sF.1,
        run (ftBasis P (fun l => !β l) true) (blockProg P (l, op)) (fun s => (F s).2) 0 sF.2)
      (trStep P β false rX trx (l, op)) (trStep P (fun l => !β l) true rZ trz (l, op)) := by
  set sG : PSt (FQ P) (Site P) × PSt (FQ P) (Site P) :=
    (run (ftBasis P β false) (gProg (gs P l) (gadOp l op)) (fun s => (F s).1) 0 sF.1,
      run (ftBasis P (fun l => !β l) true) (gProg (gs P l) (gadOp l op)) (fun s => (F s).2) 0
        sF.2)
  have hbX : run (ftBasis P β false) (blockProg P (l, op)) (fun s => (F s).1) 0 sF.1 =
      run (ftBasis P β false) (ecsOf P l op.supp) (fun s => (F s).1) 0 sG.1 := by
    rw [blockProg, run_append]
  have hbZ : run (ftBasis P (fun l => !β l) true) (blockProg P (l, op)) (fun s => (F s).2) 0
      sF.2 = run (ftBasis P (fun l => !β l) true) (ecsOf P l op.supp) (fun s => (F s).2) 0
        sG.2 := by
    rw [blockProg, run_append]
  have hmemE : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp →
      (DagExRec.Site.ec k a : Site P) ∈ (blockProg P (l, op)).map Prod.fst := by
    intro k a hk hq
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq a)
  rw [hbX, hbZ]
  exact jinv_step β hF hpre hj (fun q hq => ⟨bw_gad_of_notMem _ _ _ l hq _,
    bw_gad_of_notMem _ _ _ l hq _, trGad_est_of_notMem _ l rX trx hq,
    trGad_est_of_notMem _ l rZ trz hq⟩)
    (fun k a hk hq => by rw [hrX _ (hmemE k a hk hq), hbX])
    (fun k a hk hq => by rw [hrZ _ (hmemE k a hk hq), hbZ])

/-- **The joint invariant through a Hadamard gate.** -/
theorem jinv_had (β had : L → Bool) {F : Site P → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (L × Op Q)} {l : L} {q : Q} (hpre : pre ++ (l, .wait q) :: rest = P)
    (hh : had l = true) (hH : isHAt P had l = true)
    {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz : TrSt Q L}
    {rX rZ : Site P → Bool} (hj : JInv hP Φ ((l, .wait q) :: rest) sF trx trz)
    (hrX : ∀ s ∈ (blockProg P (l, .wait q)).map Prod.fst, rX s =
      (HTower.frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF).1.r s)
    (hrZ : ∀ s ∈ (blockProg P (l, .wait q)).map Prod.fst, rZ s =
      (HTower.frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF).2.r s) :
    JInv hP Φ rest (HTower.frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF)
      (trStepH P had β false rX rZ (trx, trz) (l, .wait q)).1
      (trStepH P had β false rX rZ (trx, trz) (l, .wait q)).2 := by
  set sG := HTower.frun (ftBasis P β false) (ftHad P had) F (gadProg P l (.wait q)) sF
  have hblock : HTower.frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF =
      (run (ftBasis P β false) (ecsOf P l [q]) (fun s => (F s).1) 0 sG.1,
        run (ftBasis P (fun l => !β l) true) (ecsOf P l [q]) (fun s => (F s).2) 0 sG.2) := by
    rw [blockProg, HTower.frun_append, frun_ecs]
    rfl
  obtain ⟨g1, -⟩ := frun_gadH β had F l q hH sF
  have hmemE : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ [q] →
      (DagExRec.Site.ec k a : Site P) ∈ (blockProg P (l, .wait q)).map Prod.fst := by
    intro k a hk hq
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq a)
  have htr : trStepH P had β false rX rZ (trx, trz) (l, .wait q) =
      (trEcs P false l rX ⟨Function.update trx.est q (trz.est q), trx.reg⟩ [q],
        trEcs P true l rZ ⟨Function.update trz.est q (trx.est q), trz.reg⟩ [q]) := by
    simp [trStepH, hh]
  rw [hblock, htr]
  refine jinv_step (op := .wait q) β hF hpre hj (fun q' hq' => ?_)
    (fun k a hk hq => by rw [hrX _ (hmemE k a hk hq), hblock]; rfl)
    (fun k a hk hq => by rw [hrZ _ (hmemE k a hk hq), hblock]; rfl)
  have hne : q' ≠ q := by simpa [Op.supp] using hq'
  exact ⟨(g1 q' hne).1, (g1 q' hne).2, by simp [hne], by simp [hne]⟩

end JOther

/-! ### Lemma 14.5 on the Pauli frames -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β had ph : L → Bool} {Φ : Finset (Site P)}
  {F : Site P → Fault}

omit [Fintype L] in
theorem frunS_congr {Q' L' : Type} [DecidableEq Q'] [DecidableEq L'] (β had ph : L' → Bool)
    {F G : L' → Fault}
    {P' : List (L' × Op Q')} (h : ∀ x ∈ P', F x.1 = G x.1) (s : PSt Q' L' × PSt Q' L') :
    STower.frun β had ph F P' s = STower.frun β had ph G P' s := by
  induction P' generalizing s with
  | nil => rfl
  | cons x P' ih =>
    simp only [STower.frun, List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- **One step of Lemma 14.5 on the Pauli frames**, at any location `(l, op)`: from states
satisfying the invariants of the two pictures and the joint invariant before `(l, op)`, the block of
`(l, op)` in `FT(C)` leads to states satisfying them before `rest`, for a fault `g` of `C` at `l`
that is trivial (`gaugeF`) when `l` is good. -/
theorem exists_inv_step (hF : ∀ s, s ∉ Φ → F s = 0) {rX rZ : Site P → Bool}
    {rest pre : List (L × Op Q)} {l : L} {op : Op Q} (hpre : pre ++ (l, op) :: rest = P)
    {sCx sCz : PSt Q L} {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz : TrSt Q L}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, op) :: rest) sCx sF.1 trx)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, op) :: rest) sCz sF.2 trz)
    (hj : JInv hP Φ ((l, op) :: rest) sF trx trz)
    (hrX : rX = (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (((l, op) :: rest).flatMap (blockProg P)) sF).1.r)
    (hrZ : rZ = (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (((l, op) :: rest).flatMap (blockProg P)) sF).2.r)
    {sB : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)}
    (hsB : sB = STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (blockProg P (l, op)) sF) :
    ∃ g : Fault, (l ∉ badX hP Φ → ∃ b, g = gaugeF (β l) op b) ∧
      Inv hP β Φ (fun s => (F s).1) rest (fstepS (β l) (had l) (ph l) l op g (sCx, sCz)).1 sB.1
        (trStepS P had ph β false rX rZ (trx, trz) (l, op)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstepS (β l) (had l) (ph l) l op g (sCx, sCz)).2 sB.2
        (trStepS P had ph β false rX rZ (trx, trz) (l, op)).2 ∧
      JInv hP Φ rest sB (trStepS P had ph β false rX rZ (trx, trz) (l, op)).1
        (trStepS P had ph β false rX rZ (trx, trz) (l, op)).2 := by
  have hlrest := (link_facts hP hpre).2.2
  have hmem : (l, op) ∈ P := by rw [← hpre]; simp
  have hsplit : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (((l, op) :: rest).flatMap (blockProg P)) sF = STower.frun (ftBasis P β false)
        (ftHad P had) (ftHad P ph) F (rest.flatMap (blockProg P)) sB := by
    rw [List.flatMap_cons, STower.frun_append, hsB]
  have hnot : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
      s ∉ (rest.flatMap (blockProg P)).map Prod.fst := by
    intro s hs hm
    rw [List.map_flatMap, List.mem_flatMap] at hm
    obtain ⟨y, hy, hsy⟩ := hm
    have h1 : owner P s = l := owner_of_mem_block hs
    have h2 : owner P s = y.1 := owner_of_mem_block hsy
    exact hlrest (List.mem_map.mpr ⟨y, hy, h2.symm.trans h1⟩)
  have hrBX : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rX s = sB.1.r s := by
    intro s hs
    rw [hrX, hsplit]
    exact (STower.frun_r_notMem _ _ _ _ (hnot s hs) sB).1
  have hrBZ : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rZ s = sB.2.r s := by
    intro s hs
    rw [hrZ, hsplit]
    exact (STower.frun_r_notMem _ _ _ _ (hnot s hs) sB).2
  have hFX : ∀ s, s ∉ Φ → (fun s => (F s).1) s = 0 := fun s hs => by
    simp only [hF s hs]; rfl
  have hFZ : ∀ s, s ∉ Φ → (fun s => (F s).2) s = 0 := fun s hs => by
    simp only [hF s hs]; rfl
  by_cases hS : isHAt P ph l = true
  · have hS' := hS
    rw [isHAt_of_mem hP ph hmem] at hS'
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hS'
    have hp : ph l = true := by simpa [opWait] using hS'
    obtain ⟨g, hg0, i1, i2, i3⟩ := inv_step_s (hP := hP) (had := had) (rX := rX) (rZ := rZ)
      hF hpre hp hS hix hiz hj
      (fun s hs => by rw [hrBX s hs, hsB]) (fun s hs => by rw [hrBZ s hs, hsB])
    rw [← hsB] at i1 i2 i3
    exact ⟨g, fun hl => ⟨false, by rw [hg0 hl]; rfl⟩, i1, i2, i3⟩
  have hS0 : isHAt P ph l = false := by simpa using hS
  have hnP : ph l = false ∨ opWait op = false := by
    rw [isHAt_of_mem hP ph hmem] at hS0
    cases h1 : ph l
    · exact Or.inl rfl
    · rw [h1] at hS0
      exact Or.inr (by simpa using hS0)
  have hHf : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
      (blockProg P (l, op)) sF = HTower.frun (ftBasis P β false) (ftHad P had) F
        (blockProg P (l, op)) sF :=
    frun_noPh _ _ _ _ _ (HTower.ftHad_block (had := ph) hS0) sF
  have hfS : ∀ g : Fault, fstepS (β l) (had l) (ph l) l op g (sCx, sCz) =
      fstep (β l) (had l) l op g (sCx, sCz) := fun g =>
    fstepS_of_not _ _ _ _ _ _ _ hnP
  have htS : trStepS P had ph β false rX rZ (trx, trz) (l, op) =
      trStepH P had β false rX rZ (trx, trz) (l, op) :=
    trStepS_of_not P had ph β false rX rZ _ _ hnP
  rw [hHf] at hsB
  simp only [hfS, htS]
  by_cases hH : isHAt P had l = true
  · have hH' := hH
    rw [isHAt_of_mem hP had hmem] at hH'
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hH'
    have hh : had l = true := by simpa [opWait] using hH'
    obtain ⟨g, hg0, i1, i2⟩ := inv_step_had (hP := hP) (rX := rX) (rZ := rZ) hF hpre hh hH
      hix hiz
      (fun s hs => by rw [hrBX s hs, hsB]) (fun s hs => by rw [hrBZ s hs, hsB])
    have i3 := jinv_had (hP := hP) (rX := rX) (rZ := rZ) β had hF hpre hh hH hj
      (fun s hs => by rw [hrBX s hs, hsB]) (fun s hs => by rw [hrBZ s hs, hsB])
    rw [← hsB] at i1 i2 i3
    exact ⟨g, fun hl => ⟨false, by rw [hg0 hl]; rfl⟩, i1, i2, i3⟩
  · have hH0 : isHAt P had l = false := by simpa using hH
    have hcss := frun_css (ftBasis P β false) (ftHad P had) F (blockProg P (l, op))
      (HTower.ftHad_block hH0) sF
    have hdual : (fun s => !ftBasis P β false s) = ftBasis P (fun l => !β l) true :=
      funext fun s => (ftBasis_dual P β false s).symm
    rw [hdual, ← hsB] at hcss
    obtain ⟨fx, wx, hfx, -, ix⟩ := inv_step (o := false) (ω := 0) hFX hpre hix
      (r' := rX) (fun s hs => by rw [hrBX s hs, hcss])
    obtain ⟨fz, wz, hfz, -, iz⟩ := inv_step (o := true) (ω := 0) hFZ hpre hiz
      (r' := rZ) (fun s hs => by rw [hrBZ s hs, hcss])
    have i3 := jinv_css (hP := hP) β hF hpre hj (rX := rX) (rZ := rZ)
      (fun s hs => by rw [hrBX s hs, hcss]) (fun s hs => by rw [hrBZ s hs, hcss])
    have hnH : had l = false ∨ opWait op = false := by
      rw [isHAt_of_mem hP had hmem] at hH0
      cases h1 : had l
      · exact Or.inl rfl
      · rw [h1] at hH0
        exact Or.inr (by simpa using hH0)
    have hfs : fstep (β l) (had l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz)
        (sCx, sCz) = (step (β l) l op fx wx sCx, step (!β l) l op fz wz sCz) := by
      have : fstep (β l) (had l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz)
          (sCx, sCz) = pstep (β l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz) false
            (sCx, sCz) := by
        cases op with
        | wait q =>
          rcases hnH with h | h
          · simp only [fstep, h]; rfl
          · simp [opWait] at h
        | _ => rfl
      rw [this]
      simp only [pstep, step_gauge]
    have htrs : trStepH P had β false rX rZ (trx, trz) (l, op) =
        (trStep P β false rX trx (l, op), trStep P (fun l => !β l) true rZ trz (l, op)) := by
      cases op with
      | wait q =>
        rcases hnH with h | h
        · simp [trStepH, h]
        · simp [opWait] at h
      | _ => rfl
    refine ⟨(fx + gw (β l) op wx, fz + gw (!β l) op wz), fun hl => ?_, ?_, ?_, ?_⟩
    · rw [hfx hl, hfz hl, zero_add, zero_add]
      exact gw_gauge _ _ _ _
    · rw [hfs, htrs, hcss]
      exact ix
    · rw [hfs, htrs, hcss]
      exact iz
    · rw [htrs, hcss]
      exact i3

/-- **Lemma 14.5 for Clifford circuits, on the Pauli frames** (both pictures): from states
satisfying the invariants of the two pictures and the joint invariant before the locations
`rest`, the Pauli frame of `C` with faults `G` that vanish at the good locations up to trivial
faults (`gaugeF`) has the records decoded from the Pauli frame of `FT(C)`. -/
theorem exists_run_s (hF : ∀ s, s ∉ Φ → F s = 0) (rX rZ : Site P → Bool) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sCx sCz : PSt Q L)
      (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (trx trz : TrSt Q L),
      Inv hP β Φ (fun s => (F s).1) rest sCx sF.1 trx →
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest sCz sF.2 trz →
      JInv hP Φ rest sF trx trz →
      rX = (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (rest.flatMap (blockProg P)) sF).1.r →
      rZ = (STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (rest.flatMap (blockProg P)) sF).2.r →
      ∃ G : L → Fault, (∀ x ∈ rest, x.1 ∉ badX hP Φ → ∃ b, G x.1 = gaugeF (β x.1) x.2 b) ∧
        (∀ l, β l = false → (STower.frun β had ph G rest (sCx, sCz)).1.r l =
          (trackS P had ph β false rX rZ rest (trx, trz)).1.reg l) ∧
        (∀ l, β l = true → (STower.frun β had ph G rest (sCx, sCz)).2.r l =
          (trackS P had ph β false rX rZ rest (trx, trz)).2.reg l)
  | [], _, _, sCx, sCz, sF, trx, trz, hix, hiz, _, _, _ =>
    ⟨0, fun _ h _ => absurd h List.not_mem_nil, fun l hl => hix.1 l hl,
      fun l hl => hiz.1 l (by simp [hl])⟩
  | (l, op) :: rest, pre, hpre, sCx, sCz, sF, trx, trz, hix, hiz, hj, hrX, hrZ => by
    have hlrest := (link_facts hP hpre).2.2
    have hpre' : (pre ++ [(l, op)]) ++ rest = P := by simpa using hpre
    obtain ⟨sB, hsB⟩ : ∃ x, x = STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (blockProg P (l, op)) sF := ⟨_, rfl⟩
    have hsplit : STower.frun (ftBasis P β false) (ftHad P had) (ftHad P ph) F
        (((l, op) :: rest).flatMap (blockProg P)) sF = STower.frun (ftBasis P β false)
          (ftHad P had) (ftHad P ph) F (rest.flatMap (blockProg P)) sB := by
      rw [List.flatMap_cons, STower.frun_append, hsB]
    obtain ⟨g, hg, hix', hiz', hj'⟩ := exists_inv_step hF hpre hix hiz hj hrX hrZ hsB
    obtain ⟨G, hG, hrx, hrz⟩ := exists_run_s hF rX rZ rest (pre ++ [(l, op)]) hpre' _ _ sB _ _
      hix' hiz' hj' (by rw [hrX, hsplit]) (by rw [hrZ, hsplit])
    have hcong : STower.frun β had ph (Function.update G l g) rest
        (fstepS (β l) (had l) (ph l) l op g (sCx, sCz)) =
        STower.frun β had ph G rest (fstepS (β l) (had l) (ph l) l op g (sCx, sCz)) :=
      frunS_congr β had ph (fun x hx => by
        have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp [this]) _
    refine ⟨Function.update G l g, fun x hx hxb => ?_, fun l' hl' => ?_, fun l' hl' => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hg hxb
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [Function.update_of_ne this]
        exact hG x hx hxb
    · simp only [STower.frun, List.foldl_cons, Function.update_self]
      rw [← STower.frun, hcong]
      exact hrx l' hl'
    · simp only [STower.frun, List.foldl_cons, Function.update_self]
      rw [← STower.frun, hcong]
      exact hrz l' hl'

end Run

end STower
