/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeSim
import FTQCLean.FT.Assumptions.ErrorClass

/-!
# The phase code feeding the Steane tower, unconditionally

This file completes the whole-circuit simulation of a CSS circuit `D` by the three-qubit phase
code (`PhaseTower.pft`, `FTQCLean.FT.Tower.PhaseCode`) and discharges the level-reduction
hypothesis of `PhaseCodeTower.toleratesRate_phaseCode_steane` (Gottesman, Section 15.7.2,
Figure 15.9: a phase-error-correcting code concatenated with a general code).

* **The X picture** (`PhaseTower.sim_x`): the phase code has distance one for the other faults,
  so a good extended rectangle (truncated as in Procedure 14.1) has no fault in this picture; the
  parity of a block is then the bit of `D`, and the decoder of the `Z` measurements is linear.
* **The outcome of `PFT(D)`** (`PhaseTower.exists_sim`): the readout of `D` on the record decoded
  picture by picture is the outcome of `D` with faults at the bad locations and the tape
  `phHom ω + h`.
* **Biased noise** (`PhaseTower.phaseReduction`): `PFT(D)` under the biased model of
  `CSSTower.biased` (a phase fault `inl x` or any fault `inr x` per location) reduces to `D` under
  `CSSTower.noisy`. A location of `D` is bad (Procedure 14.1) when its truncated extended
  rectangle holds two faulty locations or a non-phase fault (`PhaseTower.critB`); its malignant
  sets are those of `PhaseCodeTower.exMal` with `t = 1` on its extended rectangle of at most `51`
  locations.
* **The threshold** (`PhaseTower.toleratesRate_phaseCode`): the level-`l` Steane simulation of a
  CSS circuit `C`, compiled into the phase code, reaches every accuracy under biased noise with
  `C(51, 2) p_Z² + 51 p_X < 1 / 327645`. No level reduction is assumed. This region contains phase
  rates far above the threshold `1 / 327645` of the Steane tower alone
  (`PhaseTower.exists_rate_above_steane`).

## Restrictions

The phase code is the three-qubit repetition code in the `X` basis (`t = 1`), with Steane-style
EC by a cat ancilla. The model is the phase-space (two-picture) semantics of CSS circuits of
`FTQCLean.FT.Tower.PauliCircuit`; the transversal `CNOT` of the phase code is the logical `CNOT`,
and bias preservation of the `CNOT` is not modelled (a non-phase fault is counted at the rate
`p_X` wherever it occurs).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304, Figure 15.9), Lemma 14.5, Procedure 14.1, Definitions 14.2-14.4,
Theorems 10.4 and 14.6.
-/

open Finset

namespace PhaseTower

open CSSTower

/-! ### The X picture -/

section InvX

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {B : Finset L} {F : PSite P → PF}
  {ω : PSite P → Bool}

/-- **The EC gadgets of the outgoing links of `l` in the X picture**: they act on their blocks
only, write their own records only, and keep the parity of a block when fault-free. -/
theorem ecs_x (l : L) : ∀ (qs : List Q), qs.Nodup → ∀ s : PSt (PQ P) (PSite P),
    (∀ q, (q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q)) →
      bw (run (ftBasis P β) (ecsOf P l qs) F ω s) q = bw s q) ∧
    (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ qs → l' ≠ pe P k e) →
      (run (ftBasis P β) (ecsOf P l qs) F ω s).r l' = s.r l') ∧
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel P) (l, q), (∀ e, F (pe P ⟨(l, q), hk⟩ e) = 0) →
      par3 (bw (run (ftBasis P β) (ecsOf P l qs) F ω s) q) = par3 (bw s q)
  | [], _, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | q₀ :: qs, hnd, s => by
    rw [List.nodup_cons] at hnd
    have hrun : run (ftBasis P β) (ecsOf P l (q₀ :: qs)) F ω s = run (ftBasis P β)
        (ecsOf P l qs) F ω (run (ftBasis P β) (if h : BitTower.IsLink (skel P) (l, q₀) then
          ecProg P ⟨(l, q₀), h⟩ else []) F ω s) := by
      rw [← run_append]
      rfl
    rw [hrun]
    set s1 := run (ftBasis P β) (if h : BitTower.IsLink (skel P) (l, q₀) then
      ecProg P ⟨(l, q₀), h⟩ else []) F ω s
    obtain ⟨i1, i2, i3⟩ := ecs_x l qs hnd.2 s1
    have hfirst : (∀ q, q ≠ q₀ → bw s1 q = bw s q) ∧
        (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 = q₀ → l' ≠ pe P k e) →
          s1.r l' = s.r l') := by
      by_cases hl : BitTower.IsLink (skel P) (l, q₀)
      · have e1 : s1 = run (ftBasis P β) (ecProg P ⟨(l, q₀), hl⟩) F ω s := by
          simp only [s1, dite_eq_left hl]
        obtain ⟨c1, c2⟩ := ec_loc (βf := ftBasis P β) (F := F) (ω := ω) ⟨(l, q₀), hl⟩ s
        rw [e1]
        exact ⟨c1, fun l' hl' => c2 l' fun e => hl' _ e rfl rfl⟩
      · have e1 : s1 = s := by simp only [s1, dite_eq_right hl]; rfl
        rw [e1]
        exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨fun q hq => ?_, fun l' hl' => ?_, fun q hq hk hc => ?_⟩
    · have hq' : q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q) := by
        rcases hq with hq | hq
        · exact Or.inl fun h => hq (List.mem_cons_of_mem _ h)
        · exact Or.inr hq
      rw [i1 q hq']
      by_cases hqq : q = q₀
      · subst hqq
        rcases hq with hq | hq
        · exact absurd List.mem_cons_self hq
        · have e1 : s1 = s := by simp only [s1, dite_eq_right hq]; rfl
          rw [e1]
      · exact hfirst.1 q hqq
    · rw [i2 l' fun k e hk hq => hl' k e hk (List.mem_cons_of_mem _ hq)]
      exact hfirst.2 l' fun k e hk hq => hl' k e hk (hq ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [i1 q (Or.inl hnd.1)]
        have e1 : s1 = run (ftBasis P β) (ecProg P ⟨(l, q), hk⟩) F ω s := by
          simp only [s1, dite_eq_left hk]
        rw [e1]
        exact (ec_x (βf := ftBasis P β) ⟨(l, q), hk⟩ (fun e => rfl) hc s).1
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        rw [i3 q hq hk hc, hfirst.1 q hne]

variable (β B) in
/-- **The invariant of Lemma 14.5 in the X picture**: the decoded record is the record of `D`,
and on every qubit whose next location is good the parity of the data block is the bit of `D`. -/
def InvX (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (PQ P) (PSite P)) (reg : L → Bool) :
    Prop :=
  (∀ l, β l = false → sC.r l = reg l) ∧
  (∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ B → par3 (bw sF q) = sC.v q)

theorem trGadX_reg_ne (b : Bool) {l l' : L} (r : PSite P → Bool) (reg : L → Bool) (op : Op Q)
    (h : l' ≠ l) : trGadX P b l r reg op l' = reg l' := by
  cases op <;> cases b <;> simp [trGadX, h]

theorem trGadX_reg_self (b : Bool) (l : L) (r : PSite P → Bool) (reg : L → Bool) (op : Op Q)
    (h : ∀ q, op = .meas q → b = true) : trGadX P b l r reg op l = reg l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => rfl

/-- **The fault-free gadget of a location in the X picture** acts on the parities of its blocks
as the location acts on the bits of `D`, with the fresh bit `phT ω`. -/
theorem gad_x_good {l : L} (hc : ∀ g, F (pg P l g) = 0) (op : Op Q) {sC : PSt Q L}
    {sF : PSt (PQ P) (PSite P)} (hin : ∀ q ∈ op.supp, par3 (bw sF q) = sC.v q) :
    ∀ q ∈ op.supp, par3 (bw (run (ftBasis P β) (gadProg P l (β l) op) F ω sF) q) =
      (step (β l) l op 0 (phT P β ω l) sC).v q := by
  intro q hq
  cases op with
  | prep q₀ =>
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    rw [gad_prep_x (βf := ftBasis P β) (b := β l) (fun g => rfl) hc]
    cases hb : β l <;> simp [step, phT, hb, add_assoc]
  | cnot a c h =>
    obtain ⟨ga, gc⟩ := gad_cnot_x (βf := ftBasis P β) (F := F) (ω := ω) (b := β l) (l := l)
      (fun g => rfl) hc a c h sF
    have ia := hin a (by simp [Op.supp])
    have ic := hin c (by simp [Op.supp])
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [ga, ia, ic]
      cases hb : β l <;> simp [step, Function.update_of_ne h]
    · rw [gc, ia, ic]
      cases hb : β l <;> simp [step]
  | meas q₀ =>
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    rw [(gad_meas_x (βf := ftBasis P β) (b := β l) (fun g => rfl) hc q sF).1,
      hin q (by simp [Op.supp])]
    cases hb : β l <;> simp [step, phT, hb, add_assoc]
  | wait q₀ =>
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    rw [gad_wait_x (b := β l) hc, hin q (by simp [Op.supp])]
    simp [step]

/-- **One step of Lemma 14.5 in the X picture.** -/
theorem inv_step_x (hG : GoodX hP B F) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L} {sF : PSt (PQ P) (PSite P)}
    {reg : L → Bool} {r' : PSite P → Bool} (hinv : InvX β B ((l, op) :: rest) sC sF reg)
    (hrB : ∀ s ∈ (blockProg P β (l, op)).map Prod.fst, ftBasis P β s = false →
      r' s = (run (ftBasis P β) (blockProg P β (l, op)) F ω sF).r s) :
    ∃ f : PF, ∃ w : Bool, (l ∉ B → f = 0) ∧ (True → w = phT P β ω l ∧ True) ∧
      InvX β B rest (step (β l) l op f w sC) (run (ftBasis P β) (blockProg P β (l, op)) F ω sF)
        (trStepX P β r' reg (l, op)) := by
  set sG := run (ftBasis P β) (gadProg P l (β l) op) F ω sF
  have hblk : run (ftBasis P β) (blockProg P β (l, op)) F ω sF =
      run (ftBasis P β) (ecsOf P l op.supp) F ω sG := by
    rw [blockProg, run_append]
  rw [hblk]
  rw [hblk] at hrB
  obtain ⟨E1, E2, E3⟩ := ecs_x (β := β) (F := F) (ω := ω) l op.supp op.supp_nodup sG
  have hpost : ∀ q ∈ op.supp, ∀ hk : BitTower.IsLink (skel P) (l, q),
      BitTower.Link.cons (⟨(l, q), hk⟩ : Lnk P) ∉ B →
      par3 (bw (run (ftBasis P β) (ecsOf P l op.supp) F ω sG) q) = par3 (bw sG q) :=
    fun q hq hk hc => E3 q hq hk fun e => hG _ hc _ (inB_lead rfl e)
  have hloc : ∀ q, q ∉ op.supp → bw (run (ftBasis P β) (ecsOf P l op.supp) F ω sG) q =
      bw sF q := fun q hq => by rw [E1 q (Or.inl hq), gad_bw_of_notMem l _ _ hq sF]
  have hfin : ∀ {sC' : PSt Q L} {reg' : L → Bool},
      (∀ q, q ∉ op.supp → sC'.v q = sC.v q) → (∀ l', β l' = false → sC'.r l' = reg' l') →
      (∀ q ∈ op.supp, ∀ hk : BitTower.IsLink (skel P) (l, q),
        BitTower.Link.cons (⟨(l, q), hk⟩ : Lnk P) ∉ B →
        par3 (bw (run (ftBasis P β) (ecsOf P l op.supp) F ω sG) q) = sC'.v q) →
      InvX β B rest sC' (run (ftBasis P β) (ecsOf P l op.supp) F ω sG) reg' := by
    intro sC' reg' hv hreg hw
    refine ⟨hreg, fun q j hj hjg => ?_⟩
    by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      exact hw q hq hk (hkc ▸ hjg)
    · rw [hloc q hq, hv q hq]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2 q j hfu hjg
  have htr : trStepX P β r' reg (l, op) = trGadX P (β l) l r' reg op := rfl
  rw [htr]
  by_cases hl : l ∈ B
  · obtain ⟨f, hf1, hf2⟩ := exists_fault (β l) l op (phT P β ω l) sC
      (fun q => par3 (bw (run (ftBasis P β) (ecsOf P l op.supp) F ω sG) q))
      (trGadX P (β l) l r' reg op l)
    refine ⟨f, phT P β ω l, fun h => absurd hl h, fun _ => ⟨rfl, trivial⟩,
      hfin (fun q hq => step_v_of_notMem hq) (fun l' hl' => ?_) fun q hq _ _ => (hf1 q hq).symm⟩
    by_cases hll : l' = l
    · rw [hll]
      by_cases hm : ∃ q, op = .meas q ∧ β l = false
      · obtain ⟨q, hq, hb⟩ := hm
        exact hf2 q hq hb
      · have hm' : ∀ q, op = .meas q → β l = true := fun q hq => by
          by_contra hb
          exact hm ⟨q, hq, by simpa using hb⟩
        rw [step_r_self _ _ _ _ _ _ hm', trGadX_reg_self _ _ _ _ _ hm', hinv.1 l (hll ▸ hl')]
    · rw [step_r_of_ne hll, trGadX_reg_ne _ _ _ _ hll, hinv.1 l' hl']
  · have hc : ∀ g, F (pg P l g) = 0 := fun g => hG l hl _ (inB_gad l g)
    have hin : ∀ q ∈ op.supp, par3 (bw sF q) = sC.v q := fun q hq => by
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some l := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq]
      exact hinv.2 q l hfu hl
    have hg := gad_x_good (β := β) (ω := ω) hc op hin
    refine ⟨0, phT P β ω l, fun _ => rfl, fun _ => ⟨rfl, trivial⟩,
      hfin (fun q hq => step_v_of_notMem hq) (fun l' hl' => ?_)
        fun q hq hk hcons => by rw [hpost q hq hk hcons, hg q hq]⟩
    by_cases hll : l' = l
    · rw [hll]
      by_cases hm : ∃ q, op = .meas q
      · obtain ⟨q, rfl⟩ := hm
        have hb : β l = false := hll ▸ hl'
        have h6 : r' (pg P l 6) = sG.r (pg P l 6) := by
          rw [hrB _ (by
            rw [blockProg_fst, List.mem_append]
            exact Or.inl (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)) (by
            change gBasis (β l) 6 = false
            simp [gBasis, hb])]
          exact E2 _ fun k e _ _ => (DagExRec.Site.ec_ne_gad _ _ _ _).symm
        have e1 : (step (β l) l (.meas q) 0 (phT P β ω l) sC).r l = sC.v q := by
          simp [step, hb]
        have e2 : trGadX P (β l) l r' reg (.meas q) l = r' (pg P l 6) := by
          simp [trGadX, hb]
        rw [e1, e2, h6, (gad_meas_x (βf := ftBasis P β) (b := β l) (fun g => rfl) hc q sF).2 hb,
          hin q (by simp [Op.supp])]
      · have hm' : ∀ q, op = .meas q → β l = true := fun q hq => absurd ⟨q, hq⟩ hm
        rw [step_r_self _ _ _ _ _ _ hm', trGadX_reg_self _ _ _ _ _ hm', hinv.1 l (hll ▸ hl')]
    · rw [step_r_of_ne hll, trGadX_reg_ne _ _ _ _ hll, hinv.1 l' hl']

/-- **Lemma 14.5 along the circuit in the X picture**: the run of `D` with faults at the bad
locations only and the tape `phT ω` has the decoded record of `PFT(D)` as its record of `Z`
measurements. -/
theorem exists_run_x (hP : (P.map Prod.fst).Nodup) (β : L → Bool) {B : Finset L}
    {F : PSite P → PF} (hG : GoodX hP B F) (ω : PSite P → Bool) :
    ∃ G : L → PF, (∀ l, l ∉ B → G l = 0) ∧
      ∀ l, β l = false → (run β P G (phT P β ω) 0).r l =
        trackX P β (mask P (ftBasis P β) false (run (ftBasis P β) (ftProg P β) F ω 0).r) l := by
  set r' := mask P (ftBasis P β) false (run (ftBasis P β) (ftProg P β) F ω 0).r
  obtain ⟨G, τ, hG0, hrun, hid⟩ := exists_run_gen hP β (blockProg P β) (ftBasis P β) F ω
    (fun s => ftBasis P β s = false) r' (InvX β B) (trStepX P β r') B (phT P β ω)
    (fun _ => True) True (fun sC reg => ∀ l, β l = false → sC.r l = reg l)
    (fun hpre hinv hrB => inv_step_x hG hpre hinv hrB) (fun _ _ _ hinv => hinv.1)
    (fun x y _ _ hxy s hs hs' =>
      hxy ((owner_of_mem_block hs).symm.trans (owner_of_mem_block hs')))
    P [] rfl 0 0 0 ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    (fun s hM => by simp [r', mask, hM, ftProg])
  refine ⟨G, hG0, fun l hl => ?_⟩
  rw [← run_congr (fun x hx => ⟨rfl, rfl, (hid trivial).1 x hx⟩) 0]
  exact hrun l hl

/-- **The decoder of the X picture is linear.** -/
theorem trackX_add (φ ρ : PSite P → Bool) :
    trackX P β (φ + ρ) = trackX P β φ + trackX P β ρ := by
  suffices H : ∀ (xs : List (L × Op Q)) (a b : L → Bool),
      xs.foldl (trStepX P β (φ + ρ)) (a + b) =
        xs.foldl (trStepX P β φ) a + xs.foldl (trStepX P β ρ) b by
    have := H P 0 0
    rwa [add_zero] at this
  intro xs
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    intro a b
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    obtain ⟨l, op⟩ := x
    cases op <;> simp only [trStepX, trGadX]
    split_ifs
    · rfl
    · funext l'
      by_cases h : l' = l
      · subst h
        simp
      · simp [h]

/-- **Lemma 14.5 and the frame decomposition in the X picture**: the decoded record of the `Z`
measurements of `PFT(D)`, for faults `F` vanishing in the good exRecs, is the record of `D` with
faults `G` at the locations of `B` and the tape `phT ω`. -/
theorem sim_x (hP : (P.map Prod.fst).Nodup) (β : L → Bool) {B : Finset L} {F : PSite P → PF}
    (hG : GoodX hP B F) :
    ∃ G : L → PF, (∀ l, l ∉ B → G l = 0) ∧ ∀ (ω : PSite P → Bool) (l : L), β l = false →
      trackX P β (mask P (ftBasis P β) false (run (ftBasis P β) (ftProg P β) F ω 0).r) l =
        (run β P G (phT P β ω) 0).r l := by
  obtain ⟨G, hG0, hrun0⟩ := exists_run_x hP β hG 0
  refine ⟨G, hG0, fun ω l hl => ?_⟩
  obtain ⟨G1, hG1, hrun1⟩ := exists_run_x hP β (B := ∅) (F := 0)
    (fun _ _ _ _ => rfl) ω
  have hGz : G1 = 0 := funext fun l => hG1 l (Finset.notMem_empty l)
  have hsplit : (run (ftBasis P β) (ftProg P β) F ω 0).r =
      (run (ftBasis P β) (ftProg P β) F 0 0).r + (run (ftBasis P β) (ftProg P β) 0 ω 0).r := by
    have := run_add (ftBasis P β) (ftProg P β) F 0 0 ω (0 : PSt (PQ P) (PSite P)) 0
    simp only [add_zero, zero_add, pst_zero_add_zero] at this
    rw [this]
    rfl
  have h0 : phT P β (0 : PSite P → Bool) = 0 := (phHom P β).map_zero
  rw [hsplit, mask_add, trackX_add, Pi.add_apply, ← hrun0 l hl, ← hrun1 l hl, hGz, h0]
  have := run_add β P G 0 0 (phT P β ω) (0 : PSt Q L) 0
  simp only [add_zero, zero_add, pst_zero_add_zero] at this
  rw [this]
  rfl

end InvX

/-! ### The outcome of `PFT(D)` -/

section Circ

variable {Out : Type}

/-- **The outcome of `PFT(D)`**: the readout of `D` on the record decoded from the Z picture
(for the `X` measurements) and from the X picture (for the `Z` measurements). -/
theorem pft_outcome (C : Circuit Out) (F : (pft C).L → Fault) (ω : (pft C).L → Bool) :
    (pft C).outcome F ω = C.readout fun l =>
      if C.basis l then (trackZ C.prog C.basis (mask C.prog (ftBasis C.prog C.basis) true
        (run (βZ C.prog C.basis) (ftProg C.prog C.basis) (fun s => (F s).2) ω 0).r)).reg l
      else trackX C.prog C.basis (mask C.prog (ftBasis C.prog C.basis) false
        (run (ftBasis C.prog C.basis) (ftProg C.prog C.basis) (fun s => (F s).1) ω 0).r) l := by
  have hz : mask C.prog (ftBasis C.prog C.basis) true ((pft C).record F ω) =
      mask C.prog (ftBasis C.prog C.basis) true
        (run (βZ C.prog C.basis) (ftProg C.prog C.basis) (fun s => (F s).2) ω 0).r := by
    funext s
    unfold mask
    by_cases h : ftBasis C.prog C.basis s = true
    · simp only [h, ↓reduceIte, Circuit.record, pft_basis]
      rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hx : mask C.prog (ftBasis C.prog C.basis) false ((pft C).record F ω) =
      mask C.prog (ftBasis C.prog C.basis) false
        (run (ftBasis C.prog C.basis) (ftProg C.prog C.basis) (fun s => (F s).1) ω 0).r := by
    funext s
    unfold mask
    by_cases h : ftBasis C.prog C.basis s = true
    · simp only [h, Bool.true_eq_false, ↓reduceIte]
    · have h' : ftBasis C.prog C.basis s = false := by simpa using h
      simp only [h', ↓reduceIte, Circuit.record, pft_basis, Bool.false_eq_true]
      rfl
  rw [Circuit.outcome, ← hz, ← hx]
  rfl

/-- **Lemma 14.5 for CSS circuits and the phase code** (both pictures, with the frame
decomposition): if the exRecs of the locations outside `B`, truncated at the links into `B`, have
at most one location with a phase fault and none with another fault, there are faults `G` of `D`
at the locations of `B` and a tape shift `h` such that for every tape `ω` of `PFT(D)` the outcome
of `PFT(D)` is the outcome of `D` with the faults `G` and the tape `phHom ω + h`. -/
theorem exists_sim (C : Circuit Out) {B : Finset C.L} {F : (pft C).L → Fault}
    (hZ : GoodZ C.nodup B fun s => (F s).2) (hX : GoodX C.nodup B fun s => (F s).1) :
    ∃ G : C.L → Fault, (∀ l, l ∉ B → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω, (pft C).outcome F ω = C.outcome G (phHom C.prog C.basis ω + h) := by
  obtain ⟨Gz, hz, cz, ez⟩ := sim_z C.nodup C.basis hZ
  obtain ⟨Gx, cx, ex⟩ := sim_x C.nodup C.basis hX
  refine ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then 0 else hz l, fun ω => ?_⟩
  rw [pft_outcome]
  unfold Circuit.outcome
  congr 1
  funext l
  simp only [Circuit.record, Circuit.xRun, Circuit.zRun]
  split_ifs with hb
  · rw [ez ω l hb]
    refine congrArg (fun s : PSt C.Q C.L => s.r l) (run_congr_w (fun x _ hx' => ?_) 0)
    have : C.basis x.1 = false := by simpa using hx'
    simp only [Pi.add_apply, this, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [ex ω l (by simpa using hb)]
    refine congrArg (fun s : PSt C.Q C.L => s.r l) (run_congr_w (fun x _ hx' => ?_) 0)
    simp only [Pi.add_apply, hx', ↓reduceIte, add_zero]
    rfl

end Circ

/-! ### Biased noise: the level reduction -/

section Biased

/-- The sites of the biased model of `PFT(D)` have decidable equality. -/
instance instDecidableEqPSiteSum {Q L : Type} [DecidableEq Q] [DecidableEq L]
    {P : List (L × Op Q)} : DecidableEq (PSite P ⊕ PSite P) :=
  fun a b => instDecidableEqSum a b

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The criterion of a bad location under biased noise** (Definition 14.4 for the phase code,
`t = 1`): two faulty locations, or one location with a non-phase fault, in the truncated exRec. -/
def critB {S : Type} (Φ : Finset (S ⊕ S)) (U : Finset S) : Prop :=
  2 ≤ #U ∨ ∃ s ∈ U, Sum.inr s ∈ Φ

instance {S : Type} [DecidableEq S] (Φ : Finset (S ⊕ S)) (U : Finset S) :
    Decidable (critB Φ U) := by
  unfold critB
  infer_instance

/-- The faulty locations of `PFT(D)` of a fault path of the biased model. -/
abbrev flat (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) :
    Finset (PSite C.prog) :=
  Φ.image (Sum.elim id id)

/-- **The bad locations of `D`** for a fault path `Φ` of the biased model (Procedure 14.1 with
the criterion `critB`). -/
noncomputable def badB (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) :
    Finset C.L :=
  (wir C.nodup).badBy (Le := Fin 11) (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U) (flat C Φ)

omit [Fintype Out] [DecidableEq Out] in
theorem cutBy_eq (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) (j : C.L) :
    (wir C.nodup).cutBy (Le := Fin 11) (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U)
      (flat C Φ) j = fun k => decide (k.val.1 = j ∧ k.cons ∈ badB C Φ) := by
  funext k
  rw [Bool.eq_iff_iff, DagExRec.Wiring.cutBy_eq_true_iff, decide_eq_true_iff]
  rfl

omit [Fintype Out] [DecidableEq Out] in
/-- A good location: its truncated exRec does not meet the criterion. -/
theorem not_crit (C : Circuit Out) {Φ : Finset (PSite C.prog ⊕ PSite C.prog)} {j : C.L}
    (hj : j ∉ badB C Φ) : ¬critB Φ ((wir C.nodup).faultsIn (flat C Φ) j
      fun k => decide (k.val.1 = j ∧ k.cons ∈ badB C Φ)) := by
  rw [← cutBy_eq]
  exact fun h => hj ((wir C.nodup).mem_badBy_iff.mpr h)

theorem mem_faultsIn (C : Circuit Out) {Φ : Finset (PSite C.prog ⊕ PSite C.prog)}
    (F : (CSSTower.biased (pft C)).Real Φ) {j : C.L} {s : PSite C.prog}
    (hs : InB C.nodup (badB C Φ) j s) (hF : F.val s ≠ 0) :
    s ∈ (wir C.nodup).faultsIn (flat C Φ) j
      fun k => decide (k.val.1 = j ∧ k.cons ∈ badB C Φ) := by
  refine mem_filter.mpr ⟨?_, hs⟩
  by_contra hn
  exact hF ((F.property s).2 (fun h => hn (mem_image.2 ⟨_, h, rfl⟩))
    (fun h => hn (mem_image.2 ⟨_, h, rfl⟩)))

/-- **Good exRecs carry at most one phase fault** in the Z picture. -/
theorem goodZ_of (C : Circuit Out) {Φ : Finset (PSite C.prog ⊕ PSite C.prog)}
    (F : (CSSTower.biased (pft C)).Real Φ) :
    GoodZ C.nodup (badB C Φ) fun s => (F.val s).2 := by
  intro j hj s₁ s₂ h₁ h₂ f₁ f₂
  have hc := not_crit C hj
  simp only [critB, not_or, not_le] at hc
  have m : ∀ {s}, InB C.nodup (badB C Φ) j s → (F.val s).2 ≠ 0 → s ∈ _ := fun hs fs =>
    mem_faultsIn C F hs fun h => fs (by simp [h])
  exact Finset.card_le_one.mp (Nat.lt_succ_iff.mp hc.1) _ (m h₁ f₁) _ (m h₂ f₂)

/-- **Good exRecs carry no non-phase fault**: the X picture is fault-free there. -/
theorem goodX_of (C : Circuit Out) {Φ : Finset (PSite C.prog ⊕ PSite C.prog)}
    (F : (CSSTower.biased (pft C)).Real Φ) :
    GoodX C.nodup (badB C Φ) fun s => (F.val s).1 := by
  intro j hj s hs
  by_contra hf
  have hr : Sum.inr s ∈ Φ := by
    by_contra hn
    exact hf ((F.property s).1 hn)
  have hc := not_crit C hj
  simp only [critB, not_or] at hc
  exact hc.2 ⟨s, mem_faultsIn C F hs fun h => hf (by simp [h]), hr⟩

omit [Fintype Out] [DecidableEq Out] in
/-- **A malignant witness of a bad location**: a set of faults of the fault path in the malignant
family `exMal` (two phase faults or one other fault) of its exRec, inside its truncated exRec. -/
theorem exists_witness (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) {j : C.L}
    (hj : j ∈ badB C Φ) :
    ∃ U : Finset (PSite C.prog ⊕ PSite C.prog),
      U ∈ PhaseCodeTower.exMal ((wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j
        fun _ => false) 1 ∧ U ⊆ Φ ∧
      ∀ x ∈ U, Sum.elim id id x ∈ (wir C.nodup).faultsIn (flat C Φ) j
        ((wir C.nodup).cutBy (Le := Fin 11) (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U)
          (flat C Φ) j) := by
  have h := (wir C.nodup).mem_badBy_iff.mp hj
  set S := (wir C.nodup).faultsIn (flat C Φ) j ((wir C.nodup).cutBy (Le := Fin 11)
    (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U) (flat C Φ) j)
  have hS : ∀ s ∈ S, s ∈ (wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j
      fun _ => false := fun s hs =>
    (wir C.nodup).mem_exRec.mpr ((wir C.nodup).inExRec_mono (mem_filter.mp hs).2)
  have hSΦ : ∀ s ∈ S, Sum.inl s ∈ Φ ∨ Sum.inr s ∈ Φ := fun s hs => by
    obtain ⟨x, hx, hxs⟩ := mem_image.mp (mem_filter.mp hs).1
    rcases x with x | x
    · exact Or.inl (by simpa [← hxs] using hx)
    · exact Or.inr (by simpa [← hxs] using hx)
  have single : ∀ s ∈ S, Sum.inr s ∈ Φ → ∃ U : Finset (PSite C.prog ⊕ PSite C.prog),
      U ∈ PhaseCodeTower.exMal ((wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j
        fun _ => false) 1 ∧ U ⊆ Φ ∧ ∀ x ∈ U, Sum.elim id id x ∈ S := fun s hs hr =>
    ⟨{Sum.inr s}, mem_union_right _ (mem_image.mpr ⟨s, hS s hs, rfl⟩),
      singleton_subset_iff.mpr hr, fun x hx => by rw [mem_singleton.mp hx]; exact hs⟩
  rcases h with h2 | ⟨s, hs, hr⟩
  · by_cases hr : ∃ s ∈ S, Sum.inr s ∈ Φ
    · obtain ⟨s, hs, hr⟩ := hr
      exact single s hs hr
    · simp only [not_exists, not_and] at hr
      obtain ⟨s₁, h₁, s₂, h₂, hne⟩ := Finset.one_lt_card.mp h2
      have hl : ∀ s ∈ S, Sum.inl s ∈ Φ := fun s hs => (hSΦ s hs).resolve_right (hr s hs)
      have hsub : ({s₁, s₂} : Finset (PSite C.prog)) ⊆
          (wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j fun _ => false := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hS _ h₁
        · rw [mem_singleton.mp hx]
          exact hS _ h₂
      have hU : ({Sum.inl s₁, Sum.inl s₂} : Finset (PSite C.prog ⊕ PSite C.prog)) =
          ({s₁, s₂} : Finset (PSite C.prog)).map Function.Embedding.inl := by
        simp
      refine ⟨{Sum.inl s₁, Sum.inl s₂}, ?_, insert_subset_iff.mpr ⟨hl _ h₁,
        singleton_subset_iff.mpr (hl _ h₂)⟩, fun x hx => ?_⟩
      · rw [hU]
        exact mem_union_left _ (mem_image.mpr ⟨_, mem_powersetCard.mpr ⟨hsub, card_pair hne⟩,
          rfl⟩)
      · rcases mem_insert.mp hx with rfl | hx
        · exact h₁
        · rw [mem_singleton.mp hx]
          exact h₂
  · exact single s hs hr

omit [Fintype Out] [DecidableEq Out] in
theorem disjoint_of_bad (C : Circuit Out) (Φ : Finset (PSite C.prog ⊕ PSite C.prog)) {j j' : C.L}
    (hj : j ∈ badB C Φ) (hj' : j' ∈ badB C Φ) (hne : j ≠ j') :
    Disjoint ((wir C.nodup).faultsIn (flat C Φ) j ((wir C.nodup).cutBy (Le := Fin 11)
        (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U) (flat C Φ) j))
      ((wir C.nodup).faultsIn (flat C Φ) j' ((wir C.nodup).cutBy (Le := Fin 11)
        (Lg := fun _ => Fin 7) (fun _ _ U => critB Φ U) (flat C Φ) j')) :=
  (wir C.nodup).disjoint_faultsIn_of_mem_badBy hj hj' hne

/-- **Biased noise on `PFT(D)` reduces to Pauli noise on `D`** (Gottesman, Lemma 14.5 and
Theorem 14.6 for the phase code, `t = 1`): the bad locations are those of Procedure 14.1 with the
criterion `critB`, and the malignant sets of a location are those of `PhaseCodeTower.exMal` on its
extended rectangle: two phase faults or one other fault. -/
noncomputable def phaseReduction (C : Circuit Out) :
    LevelReduction (CSSTower.biased (pft C)) (noisy C) where
  bad Φ := badB C Φ
  malignant j := PhaseCodeTower.exMal
    ((wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j fun _ => false) 1
  sim {Φ} F := by
    obtain ⟨G, hG, h, hout⟩ := exists_sim C (goodZ_of C F) (goodX_of C F)
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((pft C).outcome F.val)
    have e : (pft C).outcome F.val = fun ω : PSite C.prog → Bool =>
        C.outcome G (phHom C.prog C.basis ω + h) := funext hout
    rw [e]
    exact (lawOf_comp_add (phHom C.prog C.basis) (phHom_surjective _) h (C.outcome G)).symm
  exists_disjoint_witness Φ := by
    refine ⟨fun j => if hj : j ∈ badB C Φ then (exists_witness C Φ hj).choose else ∅,
      fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
    · simp only [hj, ↓reduceDIte]
      exact ⟨(exists_witness C Φ hj).choose_spec.1, (exists_witness C Φ hj).choose_spec.2.1⟩
    · simp only [hj, hj', ↓reduceDIte]
      refine disjoint_left.mpr fun x hx hx' => ?_
      exact disjoint_left.mp (disjoint_of_bad C Φ hj hj' hne)
        ((exists_witness C Φ hj).choose_spec.2.2 x hx)
        ((exists_witness C Φ hj').choose_spec.2.2 x hx')

/-- The malignant sets of `phaseReduction` are those of `exMal` on the exRec. -/
theorem malignant_phaseReduction (C : Circuit Out) (j : C.L) :
    (phaseReduction C).malignant j = PhaseCodeTower.exMal
      ((wir C.nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j fun _ => false) 1 := rfl

/-- Without faults, `PFT(D)` has the ideal outcome distribution of `D`. -/
theorem ideal_pft (C : Circuit Out) :
    (noisy (pft C)).ideal = (noisy C).ideal := by
  obtain ⟨G, hG, h, hout⟩ := exists_sim C (B := ∅) (F := 0) (fun _ _ _ _ _ _ _ h => absurd rfl h)
    (fun _ _ _ _ => rfl)
  have hG0 : G = 0 := funext fun l => hG l (Finset.notMem_empty l)
  change lawOf ((pft C).outcome 0) = lawOf (C.outcome 0)
  have e : (pft C).outcome 0 = fun ω : PSite C.prog → Bool =>
      C.outcome G (phHom C.prog C.basis ω + h) := funext hout
  rw [e, ← hG0]
  exact lawOf_comp_add (phHom C.prog C.basis) (phHom_surjective _) h (C.outcome G)

end Biased

/-! ### The threshold theorem for the phase code feeding the Steane tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

open PhaseCodeThreshold in
/-- **The phase code feeding the Steane tower, unconditionally** (Gottesman, Section 15.7.2,
Figure 15.9; Theorems 10.4 and 14.6). Let `C` be a CSS circuit. Compile its level-`l` Steane
simulation into the three-qubit phase code (`pft`), and run it under adversarial local stochastic
biased noise with rate `p_Z` for phase faults and `p_X` for other faults. If
`C(51, 2) p_Z² + 51 p_X < 1 / 327645`, then for every `ε > 0` all high enough levels are
`ε`-close to the ideal outcome distribution of `C`. No level reduction is assumed: the phase
level is `phaseReduction` and the Steane levels are `CSSTower.levelReduction`. -/
theorem toleratesRate_phaseCode (C : Circuit Out) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (CSSTower.biased (pft (tower C l))) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (noisy C).ideal ≤ ε :=
  PhaseCodeTower.toleratesRate_phaseCode_steane C (fun l => CSSTower.biased (pft (tower C l)))
    (fun l => phaseReduction (tower C l))
    (fun l j => (wir (tower C l).nodup).exRec (Le := Fin 11) (Lg := fun _ => Fin 7) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun l j => card_exRec_le (tower C l) j _) hZ hX hreg

open PhaseCodeThreshold in
/-- **The region of `toleratesRate_phaseCode` exceeds the Steane threshold** for phase noise:
`p_Z = 10⁻⁵` (more than three times `1 / 327645`) with `p_X = 0` satisfies its hypothesis. -/
theorem exists_rate_above_steane :
    towerThreshold < (1 / 100000 : ℝ) ∧ failBound 51 1 (1 / 100000) 0 < towerThreshold := by
  rw [towerThreshold_eq]
  refine ⟨by norm_num, ?_⟩
  simp only [failBound]
  norm_num [Nat.choose_two_right]

end Tower

end PhaseTower
