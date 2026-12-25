/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeGadgets
import FTQCLean.FT.Tower.QuantumThreshold

/-!
# Lemma 14.5 for the phase-code simulation: the Z picture

This file proves the whole-circuit simulation (Gottesman's Lemma 14.5, with the wiring and the
truncation of Procedure 14.1) for the three-qubit phase-code simulation `PFT(D)` of
`FTQCLean.FT.Tower.PhaseCode`, in the picture where the code corrects: the Z picture (phase
errors). The X picture and the assembly into a `LevelReduction` for biased noise are in
`FTQCLean.FT.Tower.PhaseCodeTower`.

## The proof

* **A generic induction along the circuit** (`PhaseTower.exists_run_gen`): any invariant between
  the run of `D`, the run of `PFT(D)` and a decoder, kept by every location (a good one being
  ideal in `D`, a bad one getting a fault of `D`), gives faults of `D` at the bad locations and a
  tape of `D` whose run has the decoded record.
* **Good extended rectangles** are described by a set `B` of bad locations of `D` and the
  extended rectangles truncated at the links into `B` (`PhaseTower.InB`, Definition 14.3):
  `PhaseTower.GoodZ` says that a good exRec has at most one faulty location in the picture.
* **The invariant of the Z picture** (`PhaseTower.InvZ`, as in Gottesman's proof for `t = 1`):
  on every wire entering a good location the data block corrected by the tracked frame decodes
  (by majority) to the bit of `D`, and is exactly the codeword when the leading EC gadget of the
  location is fault-free. It is kept through good gadgets (`PhaseTower.good_prep_z`,
  `PhaseTower.good_cnot_z`, `PhaseTower.good_meas_z`, `PhaseTower.good_wait_z`) and the EC
  gadgets (`PhaseTower.ec_step_z`: ECRP and ECCP for one fault), and a bad location gets the
  decoded output as its fault (`PhaseTower.inv_step_z`).
* **The frame decomposition** (`PhaseTower.trackZ_add`, `PhaseTower.sim_z`): the decoder is
  additive along valid records (the ideal records of the EC gadgets and of the `X` measurements
  are constant words), so the decoded record of `PFT(D)` with faults `F` and tape `ω` is that of
  `D` with faults at the bad locations and the tape `piT ω + h`, with `piT` additive and
  surjective and `h` depending on the faults only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Procedure 14.1, Definitions 14.2–14.4, Theorem 14.1 (for `t = 1` and phase errors),
Section 15.7.2.
-/

open Finset

namespace PhaseTower

open CSSTower

/-! ### Lemma 14.5 along a circuit, for any invariant -/

section Gen

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **Lemma 14.5 along the circuit, for any invariant**: if every location keeps the invariant
`Inv` between the run of `D` (basis `β`), the run of the simulation (blocks `blk`) and the decoder
(steps `trS`), with a fault of `D` only at the bad locations `B`, then from any state satisfying
the invariant the run of `D` with faults at bad locations only (and the tape `τ`) is related by
`Rel` to the decoder; when `I` holds the tape is `pT` and every block satisfies `V`. The records
`r'` read by the decoder are those of the run at the sites `M`. -/
theorem exists_run_gen {Qf Lf T : Type} [DecidableEq Qf] [DecidableEq Lf]
    {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) (β : L → Bool)
    (blk : L × Op Q → List (Lf × Op Qf)) (βf : Lf → Bool) (Ff : Lf → PF) (ωf : Lf → Bool)
    (M : Lf → Prop) (r' : Lf → Bool)
    (Inv : List (L × Op Q) → PSt Q L → PSt Qf Lf → T → Prop) (trS : T → L × Op Q → T)
    (B : Finset L) (pT : L → Bool) (V : L × Op Q → Prop) (I : Prop)
    (Rel : PSt Q L → T → Prop)
    (hstep : ∀ {pre rest : List (L × Op Q)} {l : L} {op : Op Q} {sC : PSt Q L}
      {sF : PSt Qf Lf} {tr : T}, pre ++ (l, op) :: rest = P → Inv ((l, op) :: rest) sC sF tr →
      (∀ s ∈ (blk (l, op)).map Prod.fst, M s → r' s = (run βf (blk (l, op)) Ff ωf sF).r s) →
      ∃ (f : PF) (w : Bool), (l ∉ B → f = 0) ∧ (I → w = pT l ∧ V (l, op)) ∧
        Inv rest (step (β l) l op f w sC) (run βf (blk (l, op)) Ff ωf sF) (trS tr (l, op)))
    (hend : ∀ sC sF tr, Inv [] sC sF tr → Rel sC tr)
    (hblk : ∀ x y, x ∈ P → y ∈ P → x.1 ≠ y.1 → ∀ s ∈ (blk x).map Prod.fst,
      s ∉ (blk y).map Prod.fst) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L) (sF : PSt Qf Lf) (tr : T),
      Inv rest sC sF tr → (∀ s, M s → r' s = (run βf (rest.flatMap blk) Ff ωf sF).r s) →
      ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
        Rel (run β rest G τ sC) (rest.foldl trS tr) ∧
        (I → (∀ x ∈ rest, τ x.1 = pT x.1) ∧ ∀ x ∈ rest, V x) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _ sC sF tr hinv _
    exact ⟨0, 0, fun _ _ => rfl, hend _ _ _ hinv, fun _ => ⟨by simp, by simp⟩⟩
  | cons x rest ih =>
    intro pre hpre sC sF tr hinv hr'
    obtain ⟨l, op⟩ := x
    have hlrest := (link_facts hP hpre).2.2
    have hmemP : ∀ y ∈ rest, y ∈ P := fun y hy =>
      hpre ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy)
    have hlP : (l, op) ∈ P := hpre ▸ List.mem_append_right _ List.mem_cons_self
    have hrB : ∀ s ∈ (blk (l, op)).map Prod.fst, M s →
        r' s = (run βf (blk (l, op)) Ff ωf sF).r s := by
      intro s hs hM
      rw [hr' s hM, List.flatMap_cons, run_append, run_r_of_notMem]
      intro hm
      rw [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨y, hy, hsy⟩ := hm
      exact hblk (l, op) y hlP (hmemP y hy)
        (fun he => hlrest (List.mem_map.mpr ⟨y, hy, he.symm⟩)) s hs hsy
    obtain ⟨f, w, hf, hw, hinv'⟩ := hstep hpre hinv hrB
    obtain ⟨G, τ, hG, hrun, hid⟩ := ih (pre ++ [(l, op)]) (by simpa using hpre) _ _ _ hinv'
      (fun s hM => by rw [hr' s hM, List.flatMap_cons, run_append])
    have hne : ∀ y ∈ rest, y.1 ≠ l := fun y hy he =>
      hlrest (he ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨Function.update G l f, Function.update τ l w, fun l' hl' => ?_, ?_,
      fun hI => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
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
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact (hw hI).2
      · exact (hid hI).2 y hy

end Gen

/-! ### Good extended rectangles -/

section Good

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  (hP : (P.map Prod.fst).Nodup)

/-- The site `s` of `PFT(D)` lies in the exRec of `j`, truncated at the output links whose
consumer lies in `B` (Definitions 14.2 and 14.3). -/
def InB (B : Finset L) (j : L) (s : PSite P) : Prop :=
  (wir hP).inExRec (Le := Fin 11) (Lg := fun _ => Fin 7) j
    (fun k => decide (k.val.1 = j ∧ k.cons ∈ B)) s = true

/-- **Good exRecs in a picture with phase faults**: the exRec of a location outside `B`,
truncated at the links into `B`, has at most one location with a nonzero fault. -/
def GoodZ (B : Finset L) (F : PSite P → PF) : Prop :=
  ∀ j, j ∉ B → ∀ s₁ s₂, InB hP B j s₁ → InB hP B j s₂ → F s₁ ≠ 0 → F s₂ ≠ 0 → s₁ = s₂

/-- **Good exRecs in the picture of non-phase faults**: the exRec of a location outside `B`,
truncated at the links into `B`, has no nonzero fault. -/
def GoodX (B : Finset L) (F : PSite P → PF) : Prop :=
  ∀ j, j ∉ B → ∀ s, InB hP B j s → F s = 0

variable {hP} {B : Finset L}

theorem inB_gad (l : L) (g : Fin 7) : InB hP B l (pg P l g) :=
  ((wir hP).inExRec_gad (Le := Fin 11) (Lg := fun _ => Fin 7) l _ l g).mpr rfl

theorem inB_lead {l : L} {k : Lnk P} (hk : k.cons = l) (e : Fin 11) : InB hP B l (pe P k e) :=
  ((wir hP).inExRec_ec (Lg := fun _ => Fin 7) l _ k e).mpr (Or.inl (by simpa using hk))

theorem inB_trail {l : L} {k : Lnk P} (hk : k.val.1 = l) (hc : k.cons ∉ B) (e : Fin 11) :
    InB hP B l (pe P k e) :=
  ((wir hP).inExRec_ec (Lg := fun _ => Fin 7) l _ k e).mpr
    (Or.inr ⟨by simpa using hk, by simp [hc]⟩)

variable {F : PSite P → PF}

theorem excl (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {s₀ s : PSite P} (h₀ : InB hP B l s₀)
    (f₀ : F s₀ ≠ 0) (hs : InB hP B l s) (hne : s ≠ s₀) : F s = 0 :=
  by_contra fun h => hne (hG l hl s s₀ hs h₀ h f₀)

theorem part_single (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {α : Type} [Inhabited α]
    (σ : α → PSite P) (hσ : ∀ a, InB hP B l (σ a)) (hinj : Function.Injective σ) :
    SingleOn F σ := by
  by_cases h : ∃ a, F (σ a) ≠ 0
  · obtain ⟨a₀, h₀⟩ := h
    exact ⟨a₀, fun a ha => excl hG hl (hσ a₀) h₀ (hσ a) fun he => ha (hinj he)⟩
  · simp only [not_exists, not_not] at h
    exact ⟨default, fun a _ => h a⟩

theorem part_excl (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {α γ : Type}
    (σ : α → PSite P) (τ : γ → PSite P) (hσ : ∀ a, InB hP B l (σ a))
    (hτ : ∀ c, InB hP B l (τ c)) (hd : ∀ a c, σ a ≠ τ c) (h : ∃ a, F (σ a) ≠ 0) :
    ∀ c, F (τ c) = 0 := by
  obtain ⟨a, ha⟩ := h
  exact fun c => excl hG hl (hσ a) ha (hτ c) (hd a c).symm

variable (F) in
/-- The leading EC gadgets of `j` on the qubit `q` are fault-free. -/
def LeadClean (j : L) (q : Q) : Prop :=
  ∀ k : Lnk P, k.cons = j → k.val.2 = q → ∀ e, F (pe P k e) = 0

theorem leadClean_iff (hP : (P.map Prod.fst).Nodup) {k : Lnk P} :
    LeadClean F k.cons k.val.2 ↔ ∀ e, F (pe P k e) = 0 :=
  ⟨fun h => h k rfl rfl, fun h k' hc hq => by
    rw [BitTower.link_eq_of_cons_eq (nodup_skel' hP) hq hc]
    exact h⟩

/-- **The trailing EC gadget of a good location**: if it has a fault, the rest of the exRec has
none. -/
theorem trail_faulty (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {k : Lnk P} (hk : k.val.1 = l)
    (hc : k.cons ∉ B) (hec : ¬∀ e, F (pe P k e) = 0) :
    (∀ g, F (pg P l g) = 0) ∧ ∀ q, LeadClean F l q := by
  have hex : ∃ e, F (pe P k e) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hec h
  refine ⟨part_excl hG hl (pe P k) (pg P l) (inB_trail hk hc) (inB_gad l)
    (fun e g => DagExRec.Site.ec_ne_gad _ _ _ _) hex, fun q k' hk' _ e => ?_⟩
  refine part_excl hG hl (pe P k) (pe P k') (inB_trail hk hc) (inB_lead hk') (fun _ _ he => ?_)
    hex e
  have := (DagExRec.Site.ec_injective2 he).1
  subst this
  exact prod_ne_cons hP k (hk.trans hk'.symm)

theorem trail_single (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {k : Lnk P} (hk : k.val.1 = l)
    (hc : k.cons ∉ B) : SingleOn F (pe P k) :=
  part_single hG hl (pe P k) (inB_trail hk hc) (pe_injective P k)

/-- The gadget of a good location has at most one fault. -/
theorem gad_single (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) : SingleOn F (pg P l) :=
  part_single hG hl (pg P l) (inB_gad l) (pg_injective P l)

/-- If the gadget of a good location has a fault, its leading EC gadgets have none. -/
theorem lead_of_gad (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) (hg : ¬∀ g, F (pg P l g) = 0)
    (q : Q) : LeadClean F l q := by
  have hex : ∃ g, F (pg P l g) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hg h
  intro k hk _ e
  exact part_excl hG hl (pg P l) (pe P k) (inB_gad l) (inB_lead hk)
    (fun g e => (DagExRec.Site.ec_ne_gad _ _ _ _).symm) hex e

/-- If a leading EC gadget of a good location has a fault, the gadget and the other leading EC
gadgets have none. -/
theorem of_lead (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {q : Q} (hq : ¬LeadClean F l q) :
    (∀ g, F (pg P l g) = 0) ∧ ∀ q', q' ≠ q → LeadClean F l q' := by
  have hex : ∃ (k : Lnk P) (e : Fin 11), k.cons = l ∧ k.val.2 = q ∧ F (pe P k e) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hq fun k hk hkq e => h k e hk hkq
  obtain ⟨k, e, hk, hkq, he⟩ := hex
  refine ⟨fun g => part_excl hG hl (fun _ : Unit => pe P k e) (pg P l)
    (fun _ => inB_lead hk e) (inB_gad l) (fun _ g => DagExRec.Site.ec_ne_gad _ _ _ _)
    ⟨(), he⟩ g, fun q' hq' k' hk' hkq' e' => ?_⟩
  refine part_excl hG hl (fun _ : Unit => pe P k e) (pe P k') (fun _ => inB_lead hk e)
    (inB_lead hk') (fun _ e'' he' => ?_) ⟨(), he⟩ e'
  have := (DagExRec.Site.ec_injective2 he').1
  subst this
  exact hq' (hkq'.symm.trans hkq)

end Good

/-! ### The EC gadgets in the Z picture -/

section ECZ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}
  {F : PSite P → PF} {ω : PSite P → Bool}

variable (P β) in
/-- The bases of the Z picture of `PFT(D)`. -/
abbrev βZ : PSite P → Bool := fun s => !ftBasis P β s

/-- The records of the EC gadget of `k` are valid: a constant word. -/
def ValidEC (k : Lnk P) (r : PSite P → Bool) : Prop :=
  ∃ c, ecRec P k r = cst3 c

theorem ecRec_eq_of {k : Lnk P} {r r' : PSite P → Bool} (h : ∀ i, r (pe P k (ecM i)) =
    r' (pe P k (ecM i))) : ecRec P k r = ecRec P k r' :=
  funext fun i => h i

/-- **The EC gadget of `k` in the Z picture, with the decoder**: it changes the corrected word
of its block by `datZ` and by the error of the corrected record relative to its nearest
codeword; nothing else changes but its own records. -/
theorem ec_step_z (k : Lnk P) (s : PSt (PQ P) (PSite P)) (tr : TrZ Q L) (r' : PSite P → Bool)
    (hr : ∀ i, r' (pe P k (ecM i)) = (run (βZ P β) (ecProg P k) F ω s).r (pe P k (ecM i))) :
    (∀ q', q' ≠ k.val.2 → bw (run (βZ P β) (ecProg P k) F ω s) q' = bw s q') ∧
    (∀ q', q' ≠ k.val.2 → (trECZ P k r' tr).est q' = tr.est q') ∧
    (trECZ P k r' tr).reg = tr.reg ∧
    (∀ l', (∀ e, l' ≠ pe P k e) → (run (βZ P β) (ecProg P k) F ω s).r l' = s.r l') ∧
    ((∀ e, F (pe P k e) = 0) →
      bw (run (βZ P β) (ecProg P k) F ω s) k.val.2 + (trECZ P k r' tr).est k.val.2 =
        cst3 (maj3 (bw s k.val.2 + tr.est k.val.2)) ∧
      (tr.est k.val.2 = 0 → (∃ b, bw s k.val.2 = cst3 b) →
        (trECZ P k r' tr).est k.val.2 = 0 ∧ ValidEC k r')) ∧
    (SingleOn F (pe P k) → ∀ b, bw s k.val.2 + tr.est k.val.2 = cst3 b →
      maj3 (bw (run (βZ P β) (ecProg P k) F ω s) k.val.2 + (trECZ P k r' tr).est k.val.2) = b) := by
  obtain ⟨h1, h2, h3, h4⟩ := ec_z (βf := βZ P β) (F := F) (ω := ω) k (fun e => rfl) s
  have hrec : ecRec P k r' = catZ (F ∘ pe P k) (ω (pe P k 0)) + bw s k.val.2 +
      ancZ (F ∘ pe P k) := (ecRec_eq_of hr).trans h2
  have hest : (trECZ P k r' tr).est k.val.2 =
      tr.est k.val.2 + cw3 (ecRec P k r' + tr.est k.val.2) := by
    simp [trECZ]
  have key : bw (run (βZ P β) (ecProg P k) F ω s) k.val.2 + (trECZ P k r' tr).est k.val.2 =
      (bw s k.val.2 + tr.est k.val.2) + datZ (F ∘ pe P k) + cw3 (catZ (F ∘ pe P k) (ω (pe P k 0)) +
        ancZ (F ∘ pe P k) + (bw s k.val.2 + tr.est k.val.2)) := by
    rw [h1, hest, hrec]
    have e : catZ (F ∘ pe P k) (ω (pe P k 0)) + bw s k.val.2 + ancZ (F ∘ pe P k) + tr.est k.val.2 =
        catZ (F ∘ pe P k) (ω (pe P k 0)) + ancZ (F ∘ pe P k) + (bw s k.val.2 + tr.est k.val.2) := by
      abel
    rw [e]
    abel
  refine ⟨h3, fun q' hq' => by simp [trECZ, hq'], rfl, h4, fun hc => ?_, fun hsg b hb => ?_⟩
  · have hF : F ∘ pe P k = 0 := funext hc
    have hk0 : bw (run (βZ P β) (ecProg P k) F ω s) k.val.2 + (trECZ P k r' tr).est k.val.2 =
        cst3 (maj3 (bw s k.val.2 + tr.est k.val.2)) := by
      rw [key, hF, datZ_zero, ancZ_zero, catZ_zero, add_zero, add_zero, add_comm (cst3 _),
        cw3_add_cst3, add_cw3]
    refine ⟨hk0, fun he hex => ?_⟩
    obtain ⟨b, hb⟩ := hex
    have hc' : ecRec P k r' = cst3 (ω (pe P k 0) + b) := by
      rw [hrec, hF, ancZ_zero, catZ_zero, hb, add_zero, cst3_add]
    refine ⟨?_, ⟨_, hc'⟩⟩
    rw [hest, he, hc', zero_add, add_zero, cw3_cst3]
  · rw [key, hb]
    have e : cst3 b + datZ (F ∘ pe P k) + cw3 (catZ (F ∘ pe P k) (ω (pe P k 0)) +
        ancZ (F ∘ pe P k) + cst3 b) = (datZ (F ∘ pe P k) + cw3 (catZ (F ∘ pe P k)
          (ω (pe P k 0)) + ancZ (F ∘ pe P k))) + cst3 b := by
      rw [cw3_add_cst3]
      abel
    rw [e, maj3_add_cst3]
    have := ec_single hsg (ω (pe P k 0))
    simp only [ecCore] at this
    rw [this]
    exact Bool.false_xor b

theorem ec_ne_of_snd_ne {k k' : Lnk P} (h : k.val.2 ≠ k'.val.2) (a a' : Fin 11) :
    (pe P k a : PSite P) ≠ pe P k' a' := fun he =>
  h (by rw [(DagExRec.Site.ec_injective2 he).1])

/-- **The EC gadgets of the outgoing links of `l`** in the Z picture: each acts as `ec_step_z`
on its block, and nothing else changes. -/
theorem ecs_z (l : L) : ∀ (qs : List Q), qs.Nodup → ∀ (s : PSt (PQ P) (PSite P))
    (tr : TrZ Q L) (r' : PSite P → Bool), (∀ (k : Lnk P) i, k.val.1 = l → k.val.2 ∈ qs →
      r' (pe P k (ecM i)) = (run (βZ P β) (ecsOf P l qs) F ω s).r (pe P k (ecM i))) →
    (∀ q, (q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q)) →
      bw (run (βZ P β) (ecsOf P l qs) F ω s) q = bw s q ∧
        (trEcsZ P l r' tr qs).est q = tr.est q) ∧
    (trEcsZ P l r' tr qs).reg = tr.reg ∧
    (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ qs → l' ≠ pe P k e) →
      (run (βZ P β) (ecsOf P l qs) F ω s).r l' = s.r l') ∧
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel P) (l, q),
      ((∀ e, F (pe P ⟨(l, q), hk⟩ e) = 0) →
        bw (run (βZ P β) (ecsOf P l qs) F ω s) q + (trEcsZ P l r' tr qs).est q =
          cst3 (maj3 (bw s q + tr.est q)) ∧
        (tr.est q = 0 → (∃ b, bw s q = cst3 b) →
          (trEcsZ P l r' tr qs).est q = 0 ∧ ValidEC ⟨(l, q), hk⟩ r')) ∧
      (SingleOn F (pe P ⟨(l, q), hk⟩) → ∀ b, bw s q + tr.est q = cst3 b →
        maj3 (bw (run (βZ P β) (ecsOf P l qs) F ω s) q + (trEcsZ P l r' tr qs).est q) = b)
  | [], _, s, tr, r', _ => ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | q₀ :: qs, hnd, s, tr, r', hr => by
    rw [List.nodup_cons] at hnd
    have hrun : run (βZ P β) (ecsOf P l (q₀ :: qs)) F ω s = run (βZ P β)
        (ecsOf P l qs) F ω (run (βZ P β) (if h : BitTower.IsLink (skel P) (l, q₀) then
          ecProg P ⟨(l, q₀), h⟩ else []) F ω s) := by
      rw [← run_append]
      rfl
    have htr : trEcsZ P l r' tr (q₀ :: qs) = trEcsZ P l r'
        (if h : BitTower.IsLink (skel P) (l, q₀) then trECZ P ⟨(l, q₀), h⟩ r' tr else tr) qs :=
      rfl
    rw [hrun, htr]
    set s1 := run (βZ P β) (if h : BitTower.IsLink (skel P) (l, q₀) then
      ecProg P ⟨(l, q₀), h⟩ else []) F ω s
    set tr1 := if h : BitTower.IsLink (skel P) (l, q₀) then trECZ P ⟨(l, q₀), h⟩ r' tr else tr
    obtain ⟨i1, i2, i3, i4⟩ := ecs_z l qs hnd.2 s1 tr1 r' fun k a hk hq => by
      rw [hr k a hk (List.mem_cons_of_mem _ hq), hrun]
    have hfirst : (∀ q, q ≠ q₀ → bw s1 q = bw s q ∧ tr1.est q = tr.est q) ∧ tr1.reg = tr.reg ∧
        (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 = q₀ → l' ≠ pe P k e) →
          s1.r l' = s.r l') := by
      by_cases hl : BitTower.IsLink (skel P) (l, q₀)
      · have e1 : s1 = run (βZ P β) (ecProg P ⟨(l, q₀), hl⟩) F ω s := by
          simp only [s1, dite_eq_left hl]
        have e2 : tr1 = trECZ P ⟨(l, q₀), hl⟩ r' tr := by simp only [tr1, dite_eq_left hl]
        obtain ⟨c1, c2, c3, c4, -, -⟩ := ec_step_z (β := β) (F := F) (ω := ω) ⟨(l, q₀), hl⟩
          s tr r' fun a => by
            rw [hr _ a rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k a' hk hq => ec_ne_of_snd_ne (k := ⟨(l, q₀), hl⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q₀ = k.val.2 from he]; exact hq)) _ a').trans rfl
        rw [e1, e2]
        exact ⟨fun q hq => ⟨c1 q hq, c2 q hq⟩, c3, fun l' hl' => c4 l' fun a => hl' _ a rfl rfl⟩
      · have e1 : s1 = s := by simp only [s1, dite_eq_right hl]; rfl
        have e2 : tr1 = tr := by simp only [tr1, dite_eq_right hl]
        rw [e1, e2]
        exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl⟩
    refine ⟨fun q hq => ?_, by rw [i2, hfirst.2.1], fun l' hl' => ?_, fun q hq hk => ?_⟩
    · have hq' : q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q) := by
        rcases hq with hq | hq
        · exact Or.inl fun h => hq (List.mem_cons_of_mem _ h)
        · exact Or.inr hq
      obtain ⟨j1, j2⟩ := i1 q hq'
      rw [j1, j2]
      by_cases hqq : q = q₀
      · subst hqq
        rcases hq with hq | hq
        · exact absurd List.mem_cons_self hq
        · have e1 : s1 = s := by simp only [s1, dite_eq_right hq]; rfl
          have e2 : tr1 = tr := by simp only [tr1, dite_eq_right hq]
          rw [e1, e2]
          exact ⟨rfl, rfl⟩
      · exact hfirst.1 q hqq
    · rw [i3 l' fun k a hk hq => hl' k a hk (List.mem_cons_of_mem _ hq)]
      exact hfirst.2.2 l' fun k a hk hq => hl' k a hk (hq ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨j1, j2⟩ := i1 q (Or.inl hnd.1)
        rw [j1, j2]
        have e1 : s1 = run (βZ P β) (ecProg P ⟨(l, q), hk⟩) F ω s := by
          simp only [s1, dite_eq_left hk]
        have e2 : tr1 = trECZ P ⟨(l, q), hk⟩ r' tr := by simp only [tr1, dite_eq_left hk]
        obtain ⟨-, -, -, -, c5, c6⟩ := ec_step_z (β := β) (F := F) (ω := ω) ⟨(l, q), hk⟩
          s tr r' fun a => by
            rw [hr _ a rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k a' hk' hq' => ec_ne_of_snd_ne (k := ⟨(l, q), hk⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q = k.val.2 from he]; exact hq')) _ a').trans rfl
        rw [e1, e2]
        exact ⟨c5, c6⟩
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨f1, f2⟩ := hfirst.1 q hne
        obtain ⟨k5, k6⟩ := i4 q hq hk
        rw [f1, f2] at k5 k6
        exact ⟨k5, k6⟩

end ECZ

/-! ### The tape of `D` and the bookkeeping of the decoder -/

section Book

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

variable (P) in
/-- **The fresh bit of `D` at `l`** read off the tape of `PFT(D)`: the fresh bit of the `|0⟩` of
the cat state (`β l = false`, used in the Z picture) or the sum of the fresh bits of the three
`|+⟩` or `X` measurements (`β l = true`, used in the X picture). -/
def phT (β : L → Bool) (ω : PSite P → Bool) (l : L) : Bool :=
  ω (pg P l 2) + if β l then ω (pg P l 3) + ω (pg P l 4) else 0

variable (P) in
/-- `phT` is additive. -/
def phHom (β : L → Bool) : (PSite P → Bool) →+ (L → Bool) where
  toFun := phT P β
  map_zero' := by
    funext l
    simp [phT]
  map_add' a b := by
    funext l
    simp only [phT, Pi.add_apply]
    split_ifs <;> abel

theorem phHom_apply (β : L → Bool) (ω : PSite P → Bool) : phHom P β ω = phT P β ω := rfl

theorem phHom_surjective (β : L → Bool) : Function.Surjective (phHom P β) := by
  intro τ
  refine ⟨fun s => decide (s = pg P (owner P s) 2) && τ (owner P s), ?_⟩
  funext l
  simp [phHom, phT, owner, pg, DagExRec.Site.gad, show (false + false : Bool) = 0 from rfl]

theorem trGadZ_est_of_notMem (b : Bool) (l : L) (r : PSite P → Bool) (tr : TrZ Q L)
    {op : Op Q} {q : Q} (hq : q ∉ op.supp) : (trGadZ P b l r tr op).est q = tr.est q := by
  cases op with
  | prep q₀ =>
    simp only [Op.supp, List.mem_singleton] at hq
    simp [trGadZ, hq]
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    cases b <;> simp [trGadZ, hq.1, hq.2]
  | meas q₀ => cases b <;> simp [trGadZ]
  | wait q₀ => rfl

theorem trGadZ_reg_ne (b : Bool) {l l' : L} (r : PSite P → Bool) (tr : TrZ Q L) (op : Op Q)
    (h : l' ≠ l) : (trGadZ P b l r tr op).reg l' = tr.reg l' := by
  cases op <;> cases b <;> simp [trGadZ, h]

theorem trGadZ_reg_self (b : Bool) (l : L) (r : PSite P → Bool) (tr : TrZ Q L) (op : Op Q)
    (h : ∀ q, op = .meas q → b = false) : (trGadZ P b l r tr op).reg l = tr.reg l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => cases b <;> rfl

/-- The record of `D` and the decoded record agree after a location that records nothing in the
Z picture. -/
theorem reg_keep {β : L → Bool} {l : L} {op : Op Q} {sC : PSt Q L} {tr : TrZ Q L}
    {r : PSite P → Bool} (hreg0 : ∀ l', β l' = true → sC.r l' = tr.reg l')
    (hm : ∀ q, op = .meas q → β l = false) (f : PF) (w : Bool) :
    ∀ l', β l' = true → (step (!β l) l op f w sC).r l' = (trGadZ P (β l) l r tr op).reg l' := by
  intro l' hl'
  by_cases h : l' = l
  · subst h
    rw [step_r_self _ _ _ _ _ _ fun q hq => by simp [hm q hq],
      trGadZ_reg_self _ _ _ _ _ hm, hreg0 _ hl']
  · rw [step_r_of_ne h, trGadZ_reg_ne _ _ _ _ h, hreg0 _ hl']

theorem maj3_sum {x y : W3} {u v : Bool} (hx : maj3 x = u) (hy : maj3 y = v)
    (h : x = cst3 u ∨ y = cst3 v) : maj3 (x + y) = u + v := by
  rcases h with rfl | rfl
  · rw [add_comm, maj3_add_cst3, hy, add_comm]
  · rw [maj3_add_cst3, hx]

theorem maj3_err {x e : W3} {u : Bool} (hx : maj3 x = u) (he : maj3 e = false)
    (h : x = cst3 u ∨ e = 0) : maj3 (x + e) = u := by
  have := maj3_sum hx he (h.imp_right fun h => by rw [h]; rfl)
  rwa [show u + false = u by cases u <;> rfl] at this

end Book

/-! ### The invariant of the Z picture -/

section InvZ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {B : Finset L} {F : PSite P → PF}
  {ω : PSite P → Bool}

variable (β B F) in
/-- **The invariant of Lemma 14.5 in the Z picture**, between the run of `D` (state `sC`), the
run of `PFT(D)` (state `sF`) and the decoder (`tr`), before the locations `rest`: the decoded
record is the record of `D`; on every qubit whose next location `j` is good, the data block
corrected by the tracked frame decodes by majority to the bit of `D`, and is exactly its
codeword when the leading EC gadget of `j` on that qubit is fault-free; without faults and bad
locations the tracked frames vanish. -/
def InvZ (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (PQ P) (PSite P)) (tr : TrZ Q L) :
    Prop :=
  (∀ l, β l = true → sC.r l = tr.reg l) ∧
  (∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ B →
    maj3 (bw sF q + tr.est q) = sC.v q ∧
      (LeadClean F j q → bw sF q + tr.est q = cst3 (sC.v q))) ∧
  (B = ∅ → F = 0 → ∀ q, tr.est q = 0)

variable (β B F) in
/-- What the gadget of a good location does in the Z picture. -/
def GadGoodZ (l : L) (op : Op Q) (sC sC' : PSt Q L) (sF sG : PSt (PQ P) (PSite P))
    (tr trG : TrZ Q L) : Prop :=
  (∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q) ∧
  (∀ l', β l' = true → sC'.r l' = trG.reg l') ∧
  (∀ q ∈ op.supp, maj3 (bw sG q + trG.est q) = sC'.v q ∧
    ((∀ g, F (pg P l g) = 0) → (∀ q', LeadClean F l q') →
      bw sG q + trG.est q = cst3 (sC'.v q))) ∧
  (B = ∅ → F = 0 → ∀ q ∈ op.supp, trG.est q = 0)

/-- The input of a good location in the Z picture. -/
def InputZ (F : PSite P → PF) (l : L) (op : Op Q) (sC : PSt Q L) (sF : PSt (PQ P) (PSite P))
    (tr : TrZ Q L) : Prop :=
  ∀ q ∈ op.supp, maj3 (bw sF q + tr.est q) = sC.v q ∧
    (LeadClean F l q → bw sF q + tr.est q = cst3 (sC.v q))

/-- **The end of one step at a good location** (Z picture): from what the gadget does, the EC
gadgets of the outgoing links restore the invariant (ECRP and ECCP), and without faults their
records are valid. -/
theorem finish_good_z (hG : GoodZ hP B F) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ B) {sC sC' : PSt Q L}
    {sF sG : PSt (PQ P) (PSite P)} {tr trG : TrZ Q L} {r' : PSite P → Bool}
    (hinv : InvZ β B F ((l, op) :: rest) sC sF tr)
    (hg : GadGoodZ β B F l op sC sC' sF sG tr trG)
    (hr : ∀ (k : Lnk P) i, k.val.1 = l → k.val.2 ∈ op.supp → r' (pe P k (ecM i)) =
      (run (βZ P β) (ecsOf P l op.supp) F ω sG).r (pe P k (ecM i))) :
    InvZ β B F rest sC' (run (βZ P β) (ecsOf P l op.supp) F ω sG)
        (trEcsZ P l r' trG op.supp) ∧
      (B = ∅ → F = 0 → ∀ q ∈ op.supp, ∀ hk, ValidEC ⟨(l, q), hk⟩ r') := by
  obtain ⟨hloc, hreg, hword, hideal⟩ := hg
  obtain ⟨E1, E2, -, E4⟩ := ecs_z (β := β) (F := F) (ω := ω) l op.supp op.supp_nodup sG trG r'
    hr
  have hgood : B = ∅ → F = 0 → ∀ q ∈ op.supp, bw sG q = cst3 (sC'.v q) := fun hB hF q hq => by
    have := (hword q hq).2 (fun g => by simp [hF]) fun q' k _ _ e => by simp [hF]
    rwa [hideal hB hF q hq, add_zero] at this
  refine ⟨⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hB hF q => ?_⟩,
    fun hB hF q hq hk => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      obtain ⟨c1, c2⟩ := E4 q hq hk
      obtain ⟨n1, n2⟩ := hword q hq
      have hlc : LeadClean F j q ↔ ∀ e, F (pe P ⟨(l, q), hk⟩ e) = 0 := by
        rw [← hkc]
        exact leadClean_iff hP
      by_cases hec : ∀ e, F (pe P ⟨(l, q), hk⟩ e) = 0
      · have hx := (c1 hec).1
        rw [n1] at hx
        exact ⟨by rw [hx, maj3_cst3], fun _ => hx⟩
      · obtain ⟨hgc, hlc'⟩ := trail_faulty hG hl rfl (hkc ▸ hjg) hec
        exact ⟨c2 (trail_single hG hl rfl (hkc ▸ hjg)) _ (n2 hgc hlc'),
          fun h => absurd (hlc.mp h) hec⟩
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      rw [e1, e2, g1, g2, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2.1 q j hfu hjg
  · by_cases hq : q ∈ op.supp
    · by_cases hk : BitTower.IsLink (skel P) (l, q)
      · exact (((E4 q hq hk).1 fun e => by simp [hF]).2 (hideal hB hF q hq)
          ⟨_, hgood hB hF q hq⟩).1
      · rw [(E1 q (Or.inr hk)).2, hideal hB hF q hq]
    · rw [(E1 q (Or.inl hq)).2, (hloc q hq).2.1, hinv.2.2 hB hF q]
  · exact (((E4 q hq hk).1 fun e => by simp [hF]).2 (hideal hB hF q hq)
      ⟨_, hgood hB hF q hq⟩).2

/-- **The end of one step at a bad location** (Z picture): `D` is given the decoded output
(`hval`), and the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_bad_z (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∈ B) {sC sC' : PSt Q L}
    {sF sG : PSt (PQ P) (PSite P)} {tr trG : TrZ Q L} {r' : PSite P → Bool}
    (hinv : InvZ β B F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = true → sC'.r l' = trG.reg l')
    (hval : ∀ q ∈ op.supp, BitTower.IsLink (skel P) (l, q) →
      sC'.v q = maj3 (bw (run (βZ P β) (ecsOf P l op.supp) F ω sG) q +
        (trEcsZ P l r' trG op.supp).est q))
    (hr : ∀ (k : Lnk P) i, k.val.1 = l → k.val.2 ∈ op.supp → r' (pe P k (ecM i)) =
      (run (βZ P β) (ecsOf P l op.supp) F ω sG).r (pe P k (ecM i))) :
    InvZ β B F rest sC' (run (βZ P β) (ecsOf P l op.supp) F ω sG)
      (trEcsZ P l r' trG op.supp) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_z (β := β) (F := F) (ω := ω) l op.supp op.supp_nodup sG trG r'
    hr
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_,
    fun hB => absurd hl (by simp [hB])⟩
  by_cases hq : q ∈ op.supp
  · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
    rw [hval q hq hk]
    refine ⟨rfl, fun hlc => ?_⟩
    have hec : ∀ e, F (pe P ⟨(l, q), hk⟩ e) = 0 := by
      rw [← hkc] at hlc
      exact (leadClean_iff hP).mp hlc
    have hx := ((E4 q hq hk).1 hec).1
    rw [hx, maj3_cst3]
  · obtain ⟨g1, g2, g3⟩ := hloc q hq
    obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
    rw [e1, e2, g1, g2, g3]
    have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
      simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
    exact hinv.2.1 q j hfu hjg

/-! ### The gadgets of good locations in the Z picture -/

/-- The faults of a good gadget: none, or a single one with fault-free leading EC gadgets. -/
theorem gad_dich (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) :
    (∀ g, F (pg P l g) = 0) ∨ (SingleOn F (pg P l) ∧ ∀ q, LeadClean F l q) := by
  by_cases hgc : ∀ g, F (pg P l g) = 0
  · exact Or.inl hgc
  · exact Or.inr ⟨gad_single hG hl, lead_of_gad hG hl hgc⟩

/-- The error words of the transversal part of a gadget, by part of the fault. -/
abbrev eZ1 (F : PSite P → PF) (l : L) : W3 := fun i => (F (pg P l (tl i))).1.1

abbrev eZ2 (F : PSite P → PF) (l : L) : W3 := fun i => (F (pg P l (tl i))).1.2

abbrev eZr (F : PSite P → PF) (l : L) : W3 := fun i => (F (pg P l (tl i))).2

theorem eZ_of_clean {l : L} (h : ∀ g, F (pg P l g) = 0) :
    eZ1 F l = 0 ∧ eZ2 F l = 0 ∧ eZr F l = 0 :=
  ⟨funext fun i => by simp [eZ1, h], funext fun i => by simp [eZ2, h],
    funext fun i => by simp [eZr, h]⟩

/-- **A word with one error left by a good gadget** decodes to the value of its input. -/
theorem word_err (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) {x : W3} {u : Bool}
    (hx : maj3 x = u ∧ ((∀ q, LeadClean F l q) → x = cst3 u))
    (sel : (PSite P → PF) → L → W3) (hsel : sel = eZ1 ∨ sel = eZ2 ∨ sel = eZr) :
    maj3 (x + sel F l) = u ∧ ((∀ g, F (pg P l g) = 0) → (∀ q, LeadClean F l q) →
      x + sel F l = cst3 u) := by
  have hs : (∀ g, F (pg P l g) = 0) → sel F l = 0 := fun h => by
    obtain ⟨a1, a2, a3⟩ := eZ_of_clean h
    rcases hsel with rfl | rfl | rfl <;> assumption
  refine ⟨?_, fun h hq => by rw [hs h, add_zero]; exact hx.2 hq⟩
  rcases gad_dich hG hl with h | ⟨hsg, hlc⟩
  · rw [hs h, add_zero]
    exact hx.1
  · have ht := single_tl hsg
    refine maj3_err hx.1 ?_ (Or.inl (hx.2 hlc))
    rcases hsel with rfl | rfl | rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2

theorem add_add_cancel (a b : Bool) : b + (a + b) = a := by
  cases a <;> cases b <;> rfl

theorem good_prep_z (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) (q : Q) {sC : PSt Q L}
    {sF : PSt (PQ P) (PSite P)} {tr : TrZ Q L} {r' : PSite P → Bool}
    (hreg0 : ∀ l', β l' = true → sC.r l' = tr.reg l') :
    ∃ w, GadGoodZ β B F l (.prep q) sC (step (!β l) l (.prep q) 0 w sC) sF
      (run (βZ P β) (gadProg P l (β l) (.prep q)) F ω sF) tr
      (trGadZ P (β l) l r' tr (.prep q)) ∧ (B = ∅ → F = 0 → w = phT P β ω l) := by
  set sG := run (βZ P β) (gadProg P l (β l) (.prep q)) F ω sF
  have H := gad_prep_z (βf := βZ P β) (F := F) (ω := ω) (b := β l) (l := l) (fun g => rfl) q sF
  have hloc : ∀ w, ∀ q', q' ∉ (Op.prep q).supp → bw sG q' = bw sF q' ∧
      (trGadZ P (β l) l r' tr (.prep q)).est q' = tr.est q' ∧
      (step (!β l) l (.prep q) 0 w sC).v q' = sC.v q' := fun w q' hq' =>
    ⟨gad_bw_of_notMem l _ _ hq' sF, trGadZ_est_of_notMem _ _ _ _ hq', step_v_of_notMem hq'⟩
  have hest : (trGadZ P (β l) l r' tr (.prep q)).est q = 0 := by simp [trGadZ]
  have hreg := reg_keep (r := r') (l := l) hreg0 (op := .prep q) (fun _ h => by cases h) 0
  by_cases hb : β l = true
  · refine ⟨phT P β ω l, ⟨hloc _, hreg _, fun q' hq' => ?_, fun _ _ q' hq' => ?_⟩,
      fun _ _ => rfl⟩
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      rw [hest, add_zero, H.1 hb]
      simp only [step, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Function.update_self,
        Prod.fst_zero, add_zero]
      have := word_err hG hl (x := 0) (u := 0) ⟨rfl, fun _ => rfl⟩ eZ1 (Or.inl rfl)
      simp only [zero_add] at this
      exact this
    · simp only [Op.supp, List.mem_singleton] at hq'
      rw [hq', hest]
  · have hb : β l = false := by simpa using hb
    refine ⟨maj3 (bw sG q), ⟨hloc _, hreg _, fun q' hq' => ?_, fun _ _ q' hq' => ?_⟩,
      fun _ hF => ?_⟩
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      rw [hest, add_zero]
      simp only [step, hb, Bool.not_false, ↓reduceIte, Function.update_self, Prod.fst_zero,
        add_zero]
      refine ⟨trivial, fun hc _ => ?_⟩
      rw [H.2 hb hc, maj3_cst3]
    · simp only [Op.supp, List.mem_singleton] at hq'
      rw [hq', hest]
    · rw [H.2 hb fun g => by simp [hF], maj3_cst3]
      simp [phT, hb]

theorem good_wait_z (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) (q : Q) (w : Bool)
    {sC : PSt Q L} {sF : PSt (PQ P) (PSite P)} {tr : TrZ Q L} {r' : PSite P → Bool}
    (hreg0 : ∀ l', β l' = true → sC.r l' = tr.reg l') (hin : InputZ F l (.wait q) sC sF tr)
    (hest0 : B = ∅ → F = 0 → ∀ q, tr.est q = 0) :
    GadGoodZ β B F l (.wait q) sC (step (!β l) l (.wait q) 0 w sC) sF
      (run (βZ P β) (gadProg P l (β l) (.wait q)) F ω sF) tr
      (trGadZ P (β l) l r' tr (.wait q)) := by
  refine ⟨fun q' hq' => ⟨gad_bw_of_notMem l _ _ hq' sF, rfl, step_v_of_notMem hq'⟩,
    reg_keep hreg0 (fun _ h => by cases h) 0 w, fun q' hq' => ?_, fun hB hF q' _ => hest0 hB hF q'⟩
  simp only [Op.supp, List.mem_singleton] at hq'
  subst hq'
  have e : bw (run (βZ P β) (gadProg P l (β l) (.wait q')) F ω sF) q' +
      (trGadZ P (β l) l r' tr (.wait q')).est q' = (bw sF q' + tr.est q') + eZ1 F l := by
    rw [gad_wait_z]
    change _ + tr.est q' = _
    abel
  have hv : (step (!β l) l (.wait q') 0 w sC).v q' = sC.v q' := by
    simp [step]
  rw [e, hv]
  obtain ⟨i1, i2⟩ := hin q' (by simp [Op.supp])
  exact word_err hG hl ⟨i1, fun hlc => i2 (hlc q')⟩ eZ1 (Or.inl rfl)

theorem good_cnot_z (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) (a c : Q) (h : a ≠ c) (w : Bool)
    {sC : PSt Q L} {sF : PSt (PQ P) (PSite P)} {tr : TrZ Q L} {r' : PSite P → Bool}
    (hreg0 : ∀ l', β l' = true → sC.r l' = tr.reg l') (hin : InputZ F l (.cnot a c h) sC sF tr)
    (hest0 : B = ∅ → F = 0 → ∀ q, tr.est q = 0) :
    GadGoodZ β B F l (.cnot a c h) sC (step (!β l) l (.cnot a c h) 0 w sC) sF
      (run (βZ P β) (gadProg P l (β l) (.cnot a c h)) F ω sF) tr
      (trGadZ P (β l) l r' tr (.cnot a c h)) := by
  obtain ⟨ga, gc⟩ := gad_cnot_z (βf := βZ P β) (F := F) (ω := ω) (b := β l) (l := l)
    (fun g => rfl) a c h sF
  obtain ⟨ia1, ia2⟩ := hin a (by simp [Op.supp])
  obtain ⟨ic1, ic2⟩ := hin c (by simp [Op.supp])
  have hlead : LeadClean F l a ∨ LeadClean F l c := by
    by_contra hn
    rw [not_or] at hn
    exact hn.2 ((of_lead hG hl hn.1).2 c (Ne.symm h))
  have h' : c ≠ a := Ne.symm h
  have sa : (step (!β l) l (.cnot a c h) 0 w sC).v a =
      sC.v a + (if β l then 0 else sC.v c) := by
    cases hb : β l <;> simp [step, Function.update_of_ne h]
  have sc : (step (!β l) l (.cnot a c h) 0 w sC).v c =
      sC.v c + (if β l then sC.v a else 0) := by
    cases hb : β l <;> simp [step]
  have ta : (trGadZ P (β l) l r' tr (.cnot a c h)).est a =
      tr.est a + (if β l then 0 else tr.est c) := by
    cases hb : β l <;> simp [trGadZ, Function.update_of_ne h]
  have tc : (trGadZ P (β l) l r' tr (.cnot a c h)).est c =
      tr.est c + (if β l then tr.est a else 0) := by
    cases hb : β l <;> simp [trGadZ, Function.update_of_ne h']
  have hxa : maj3 ((bw sF a + tr.est a) + (if β l then 0 else bw sF c + tr.est c)) =
      sC.v a + (if β l then 0 else sC.v c) ∧ ((∀ q, LeadClean F l q) →
        (bw sF a + tr.est a) + (if β l then 0 else bw sF c + tr.est c) =
          cst3 (sC.v a + (if β l then 0 else sC.v c))) := by
    by_cases hb : β l = true
    · simp only [hb, ↓reduceIte, add_zero]
      exact ⟨ia1, fun hl => ia2 (hl a)⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨maj3_sum ia1 ic1 (hlead.imp ia2 ic2), fun hl => by
        rw [ia2 (hl a), ic2 (hl c), cst3_add]⟩
  have hxc : maj3 ((bw sF c + tr.est c) + (if β l then bw sF a + tr.est a else 0)) =
      sC.v c + (if β l then sC.v a else 0) ∧ ((∀ q, LeadClean F l q) →
        (bw sF c + tr.est c) + (if β l then bw sF a + tr.est a else 0) =
          cst3 (sC.v c + (if β l then sC.v a else 0))) := by
    by_cases hb : β l = true
    · simp only [hb, ↓reduceIte]
      exact ⟨maj3_sum ic1 ia1 (hlead.symm.imp ic2 ia2), fun hl => by
        rw [ia2 (hl a), ic2 (hl c), cst3_add]⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨ic1, fun hl => ic2 (hl c)⟩
  refine ⟨fun q hq => ⟨gad_bw_of_notMem l _ _ hq sF, trGadZ_est_of_notMem _ _ _ _ hq,
    step_v_of_notMem hq⟩, reg_keep hreg0 (fun _ h => by cases h) 0 w, fun q hq => ?_,
    fun hB hF q hq => ?_⟩
  · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have e : bw (run (βZ P β) (gadProg P l (β l) (.cnot q c h)) F ω sF) q +
          (trGadZ P (β l) l r' tr (.cnot q c h)).est q =
          ((bw sF q + tr.est q) + (if β l then 0 else bw sF c + tr.est c)) + eZ1 F l := by
        rw [ga, ta]
        split_ifs <;> abel
      rw [e, sa]
      exact word_err hG hl hxa eZ1 (Or.inl rfl)
    · have e : bw (run (βZ P β) (gadProg P l (β l) (.cnot a q h)) F ω sF) q +
          (trGadZ P (β l) l r' tr (.cnot a q h)).est q =
          ((bw sF q + tr.est q) + (if β l then bw sF a + tr.est a else 0)) + eZ2 F l := by
        rw [gc, tc]
        split_ifs <;> abel
      rw [e, sc]
      exact word_err hG hl hxc eZ2 (Or.inr (Or.inl rfl))
  · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [ta, hest0 hB hF, hest0 hB hF]
      simp
    · rw [tc, hest0 hB hF, hest0 hB hF]
      simp

variable (P) in
/-- The records of the gadget of `l` in the Z picture are valid (those of an ideal run). -/
def ValidGadZ (b : Bool) (l : L) (r : PSite P → Bool) : Op Q → Prop
  | .meas _ => b = true → ∃ c, gRec P l r = cst3 c
  | _ => True

theorem good_meas_z (hG : GoodZ hP B F) {l : L} (hl : l ∉ B) (q : Q) {sC : PSt Q L}
    {sF : PSt (PQ P) (PSite P)} {tr : TrZ Q L} {r' : PSite P → Bool}
    (hreg0 : ∀ l', β l' = true → sC.r l' = tr.reg l') (hin : InputZ F l (.meas q) sC sF tr)
    (hest0 : B = ∅ → F = 0 → ∀ q, tr.est q = 0)
    (hrG : β l = true → ∀ i, r' (pg P l (tl i)) =
      (run (βZ P β) (gadProg P l (β l) (.meas q)) F ω sF).r (pg P l (tl i))) :
    ∃ w, GadGoodZ β B F l (.meas q) sC (step (!β l) l (.meas q) 0 w sC) sF
      (run (βZ P β) (gadProg P l (β l) (.meas q)) F ω sF) tr
      (trGadZ P (β l) l r' tr (.meas q)) ∧
      (B = ∅ → F = 0 → w = phT P β ω l ∧ ValidGadZ P (β l) l r' (.meas q)) := by
  set sG := run (βZ P β) (gadProg P l (β l) (.meas q)) F ω sF
  have H := gad_meas_z (βf := βZ P β) (F := F) (ω := ω) (b := β l) (l := l) (fun g => rfl) q sF
  have hloc : ∀ w, ∀ q', q' ∉ (Op.meas q).supp → bw sG q' = bw sF q' ∧
      (trGadZ P (β l) l r' tr (.meas q)).est q' = tr.est q' ∧
      (step (!β l) l (.meas q) 0 w sC).v q' = sC.v q' := fun w q' hq' =>
    ⟨gad_bw_of_notMem l _ _ hq' sF, trGadZ_est_of_notMem _ _ _ _ hq', step_v_of_notMem hq'⟩
  have hest : (trGadZ P (β l) l r' tr (.meas q)).est = tr.est := by
    unfold trGadZ
    split_ifs <;> rfl
  obtain ⟨hx1, hx2⟩ := hin q (by simp [Op.supp])
  have hx : maj3 (bw sF q + tr.est q) = sC.v q ∧
      ((∀ q', LeadClean F l q') → bw sF q + tr.est q = cst3 (sC.v q)) :=
    ⟨hx1, fun h => hx2 (h q)⟩
  by_cases hb : β l = true
  · obtain ⟨h1, h2⟩ := H.1 hb
    have hrec : gRec P l r' = bw sF q + eZr F l := by
      rw [← h2]
      funext i
      exact hrG hb i
    have hv : ∀ w, (step (!β l) l (.meas q) 0 w sC).v q = sC.v q := fun w => by
      simp [step, hb]
    have hw1 := word_err hG hl hx eZ1 (Or.inl rfl)
    have hwr := word_err hG hl hx eZr (Or.inr (Or.inr rfl))
    have ex1 : bw sG q + tr.est q = (bw sF q + tr.est q) + eZ1 F l := by
      rw [h1]
      abel
    have exr : gRec P l r' + tr.est q = (bw sF q + tr.est q) + eZr F l := by
      rw [hrec]
      abel
    refine ⟨phT P β ω l, ⟨hloc _, fun l' hl' => ?_, fun q' hq' => ?_, fun hB hF q' _ => ?_⟩,
      fun hB hF => ⟨rfl, fun _ => ⟨sC.v q, ?_⟩⟩⟩
    · by_cases hll : l' = l
      · rw [hll]
        have e1 : (step (!β l) l (.meas q) 0 (phT P β ω l) sC).r l = sC.v q := by
          simp [step, hb]
        have e2 : (trGadZ P (β l) l r' tr (.meas q)).reg l = maj3 (gRec P l r' + tr.est q) := by
          simp [trGadZ, hb]
        rw [e1, e2, exr, hwr.1]
      · rw [step_r_of_ne hll, trGadZ_reg_ne _ _ _ _ hll, hreg0 _ hl']
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      rw [hest, ex1, hv]
      exact hw1
    · rw [hest]
      exact hest0 hB hF q'
    · have hlc : ∀ q', LeadClean F l q' := fun q' k _ _ e => by simp [hF]
      have e := hx.2 hlc
      rw [hest0 hB hF q, add_zero] at e
      rw [hrec, e, (eZ_of_clean (fun g => by simp [hF])).2.2, add_zero]
  · have hb : β l = false := by simpa using hb
    have htr : trGadZ P (β l) l r' tr (.meas q) = tr := by simp [trGadZ, hb]
    have hv : ∀ w, (step (!β l) l (.meas q) 0 w sC).v q = sC.v q + w := fun w => by
      simp [step, hb]
    refine ⟨maj3 (bw sG q + tr.est q) + sC.v q, ⟨hloc _, reg_keep hreg0 (fun _ _ => hb) 0 _,
      fun q' hq' => ?_, fun hB hF q' _ => ?_⟩, fun hB hF => ⟨?_, fun h => by simp [hb] at h⟩⟩
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      rw [htr, hv, add_add_cancel]
      refine ⟨rfl, fun hc hlc => ?_⟩
      have e : bw sG q' + tr.est q' = cst3 (sC.v q' + ω (pg P l 2)) := by
        rw [H.2 hb hc, cst3_add, ← hx.2 hlc]
        abel
      rw [e, maj3_cst3]
    · rw [htr]
      exact hest0 hB hF q'
    · have hc : ∀ g, F (pg P l g) = 0 := fun g => by simp [hF]
      have hlc : ∀ q', LeadClean F l q' := fun q' k _ _ e => by simp [hF]
      have e : bw sG q + tr.est q = cst3 (sC.v q + ω (pg P l 2)) := by
        rw [H.2 hb hc, cst3_add, ← hx.2 hlc]
        abel
      rw [e, maj3_cst3, show ∀ a b : Bool, a + b + a = b by decide]
      simp [phT, hb]

variable (β) in
/-- The records of the block of a location are valid (Z picture). -/
def ValidBlockZ (x : L × Op Q) (r : PSite P → Bool) : Prop :=
  ValidGadZ P (β x.1) x.1 r x.2 ∧ ∀ q ∈ x.2.supp, ∀ hk, ValidEC ⟨(x.1, q), hk⟩ r

/-- **One step of Lemma 14.5 in the Z picture**: the invariant is kept through a location of `D`
and its block in `PFT(D)`; a good location is ideal in `D`, a bad one gets the outputs decoded
from `PFT(D)` as its fault. -/
theorem inv_step_z (hG : GoodZ hP B F) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L} {sF : PSt (PQ P) (PSite P)}
    {tr : TrZ Q L} {r' : PSite P → Bool} (hinv : InvZ β B F ((l, op) :: rest) sC sF tr)
    (hrB : ∀ s ∈ (blockProg P β (l, op)).map Prod.fst, ftBasis P β s = true →
      r' s = (run (βZ P β) (blockProg P β (l, op)) F ω sF).r s) :
    ∃ f : PF, ∃ w : Bool, (l ∉ B → f = 0) ∧
      (B = ∅ ∧ F = 0 → w = phT P β ω l ∧ ValidBlockZ β (l, op) r') ∧
      InvZ β B F rest (step (!β l) l op f w sC) (run (βZ P β) (blockProg P β (l, op)) F ω sF)
        (trStepZ P β r' tr (l, op)) := by
  set sG := run (βZ P β) (gadProg P l (β l) op) F ω sF
  set trG := trGadZ P (β l) l r' tr op
  have hblk : run (βZ P β) (blockProg P β (l, op)) F ω sF =
      run (βZ P β) (ecsOf P l op.supp) F ω sG := by
    rw [blockProg, run_append]
  have htr : trStepZ P β r' tr (l, op) = trEcsZ P l r' trG op.supp := rfl
  rw [hblk, htr]
  rw [hblk] at hrB
  have hr : ∀ (k : Lnk P) i, k.val.1 = l → k.val.2 ∈ op.supp → r' (pe P k (ecM i)) =
      (run (βZ P β) (ecsOf P l op.supp) F ω sG).r (pe P k (ecM i)) := fun k i hk hq =>
    hrB _ (by rw [blockProg_fst, List.mem_append]; exact Or.inr (mem_ecsOf_of hk hq _))
      (by fin_cases i <;> rfl)
  obtain ⟨-, -, E3, -⟩ := ecs_z (β := β) (F := F) (ω := ω) l op.supp op.supp_nodup sG trG r' hr
  have hrG : β l = true → ∀ i, r' (pg P l (tl i)) = sG.r (pg P l (tl i)) := by
    intro hb i
    rw [hrB _ (by
      rw [blockProg_fst, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)) (by
      change gBasis (β l) (tl i) = true
      fin_cases i <;> simp [gBasis, tl, hb])]
    exact E3 _ fun k e _ _ => (DagExRec.Site.ec_ne_gad _ _ _ _).symm
  have hreg0 := hinv.1
  have hest0 := hinv.2.2
  by_cases hl : l ∈ B
  · obtain ⟨f, hf1, hf2⟩ := exists_fault (!β l) l op (phT P β ω l) sC
      (fun q => maj3 (bw (run (βZ P β) (ecsOf P l op.supp) F ω sG) q +
        (trEcsZ P l r' trG op.supp).est q)) (trG.reg l)
    refine ⟨f, phT P β ω l, fun h => absurd hl h, fun hI => absurd hl (by simp [hI.1]), ?_⟩
    refine finish_bad_z hP hpre hl hinv (fun q hq => ⟨gad_bw_of_notMem l _ _ hq sF,
      trGadZ_est_of_notMem _ _ _ _ hq, step_v_of_notMem hq⟩) (fun l' hl' => ?_)
      (fun q hq _ => hf1 q hq) hr
    by_cases hll : l' = l
    · rw [hll]
      by_cases hm : ∃ q, op = .meas q ∧ (!β l) = false
      · obtain ⟨q, hq, hb⟩ := hm
        exact hf2 q hq hb
      · have hm' : ∀ q, op = .meas q → (!β l) = true := fun q hq => by
          by_contra hb
          exact hm ⟨q, hq, by simpa using hb⟩
        rw [step_r_self _ _ _ _ _ _ hm',
          trGadZ_reg_self _ _ _ _ _ (fun q hq => by simpa using hm' q hq), hreg0 l (hll ▸ hl')]
    · rw [step_r_of_ne hll, trGadZ_reg_ne _ _ _ _ hll, hreg0 l' hl']
  · have hin : InputZ F l op sC sF tr := fun q hq => by
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some l := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq]
      exact hinv.2.1 q l hfu hl
    have fin := fun {sC' : PSt Q L} (hg : GadGoodZ β B F l op sC sC' sF sG tr trG) =>
      finish_good_z (ω := ω) hG hpre hl hinv hg hr
    cases op with
    | prep q =>
      obtain ⟨w, hg, hw⟩ := good_prep_z (ω := ω) (r' := r') hG hl q hreg0
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hI => ⟨hw hI.1 hI.2, trivial, h2 hI.1 hI.2⟩, h1⟩
    | cnot a c h =>
      obtain ⟨h1, h2⟩ := fin (good_cnot_z (ω := ω) (r' := r') hG hl a c h (phT P β ω l) hreg0
        hin hest0)
      exact ⟨0, phT P β ω l, fun _ => rfl, fun hI => ⟨rfl, trivial, h2 hI.1 hI.2⟩, h1⟩
    | meas q =>
      obtain ⟨w, hg, hw⟩ := good_meas_z hG hl q hreg0 hin hest0 hrG
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hI => ⟨(hw hI.1 hI.2).1, (hw hI.1 hI.2).2, h2 hI.1 hI.2⟩,
        h1⟩
    | wait q =>
      obtain ⟨h1, h2⟩ := fin (good_wait_z (ω := ω) (r' := r') hG hl q (phT P β ω l) hreg0 hin
        hest0)
      exact ⟨0, phT P β ω l, fun _ => rfl, fun hI => ⟨rfl, trivial, h2 hI.1 hI.2⟩, h1⟩

end InvZ

/-! ### The decoder of the Z picture is additive along valid records -/

section FrameZ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}

/-- The decoders of `φ + ρ` (`A`), `φ` (`B`) and `ρ` (`C`) are related additively. -/
def TrRelZ (A B C : TrZ Q L) : Prop :=
  A.est = B.est ∧ C.est = 0 ∧ A.reg = B.reg + C.reg

theorem trGadZ_rel (b : Bool) (l : L) (op : Op Q) (φ ρ : PSite P → Bool)
    (hv : ValidGadZ P b l ρ op) {A B C : TrZ Q L} (h : TrRelZ A B C) :
    TrRelZ (trGadZ P b l (φ + ρ) A op) (trGadZ P b l φ B op) (trGadZ P b l ρ C op) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | prep q => exact ⟨by simp [trGadZ, h1], by simp [trGadZ, h2], h3⟩
  | cnot a c hac => cases b <;> exact ⟨by simp [trGadZ, h1], by simp [trGadZ, h2], h3⟩
  | meas q =>
    cases b
    · exact ⟨h1, h2, h3⟩
    · obtain ⟨c, hc⟩ := hv rfl
      refine ⟨h1, h2, ?_⟩
      have hg : gRec P l (φ + ρ) = gRec P l φ + gRec P l ρ := rfl
      have e : gRec P l φ + cst3 c + B.est q = (gRec P l φ + B.est q) + cst3 c := by abel
      simp only [trGadZ, ↓reduceIte, hg, hc, h1, h2, h3, e]
      funext l'
      by_cases hl : l' = l
      · subst hl
        simp [maj3_add_cst3, maj3_cst3]
      · simp [hl]
  | wait q => exact ⟨h1, h2, h3⟩

theorem trECZ_rel (k : Lnk P) (φ ρ : PSite P → Bool) (hv : ValidEC k ρ) {A B C : TrZ Q L}
    (h : TrRelZ A B C) :
    TrRelZ (trECZ P k (φ + ρ) A) (trECZ P k φ B) (trECZ P k ρ C) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c, hc⟩ := hv
  have he : ecRec P k (φ + ρ) = ecRec P k φ + cst3 c := by
    rw [← hc]
    rfl
  refine ⟨?_, ?_, h3⟩
  · have e : ecRec P k φ + cst3 c + B.est k.val.2 = (ecRec P k φ + B.est k.val.2) + cst3 c := by
      abel
    simp only [trECZ, he, h1, e, cw3_add_cst3]
  · simp [trECZ, hc, h2, cw3_cst3]

theorem trEcsZ_rel (l : L) (φ ρ : PSite P → Bool) : ∀ (qs : List Q),
    (∀ q ∈ qs, ∀ hk, ValidEC ⟨(l, q), hk⟩ ρ) → ∀ {A B C : TrZ Q L}, TrRelZ A B C →
      TrRelZ (trEcsZ P l (φ + ρ) A qs) (trEcsZ P l φ B qs) (trEcsZ P l ρ C qs)
  | [], _, _, _, _, h => h
  | q :: qs, hv, A, B, C, h => by
    have e : ∀ (r : PSite P → Bool) (T : TrZ Q L), trEcsZ P l r T (q :: qs) =
        trEcsZ P l r (if hk : BitTower.IsLink (skel P) (l, q) then trECZ P ⟨(l, q), hk⟩ r T
          else T) qs := fun _ _ => rfl
    rw [e, e, e]
    refine trEcsZ_rel l φ ρ qs (fun q' hq' => hv q' (List.mem_cons_of_mem _ hq')) ?_
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · simp only [dite_eq_left hk]
      exact trECZ_rel _ φ ρ (hv q List.mem_cons_self hk) h
    · simp only [dite_eq_right hk]
      exact h

/-- **The decoder of the Z picture is additive** along records `ρ` valid at every block. -/
theorem trackZ_add (φ ρ : PSite P → Bool) (hv : ∀ x ∈ P, ValidBlockZ β x ρ) :
    (trackZ P β (φ + ρ)).reg = (trackZ P β φ).reg + (trackZ P β ρ).reg := by
  suffices H : ∀ (xs : List (L × Op Q)), (∀ x ∈ xs, ValidBlockZ β x ρ) →
      ∀ A B C : TrZ Q L, TrRelZ A B C → TrRelZ (xs.foldl (trStepZ P β (φ + ρ)) A)
        (xs.foldl (trStepZ P β φ) B) (xs.foldl (trStepZ P β ρ) C) from
    (H P hv _ _ _ ⟨rfl, rfl, (add_zero 0).symm⟩).2.2
  intro xs
  induction xs with
  | nil => exact fun _ _ _ _ h => h
  | cons x xs ih =>
    intro hv' A B C h
    simp only [List.foldl_cons]
    refine ih (fun y hy => hv' y (List.mem_cons_of_mem _ hy)) _ _ _ ?_
    obtain ⟨v1, v2⟩ := hv' x List.mem_cons_self
    exact trEcsZ_rel _ φ ρ _ v2 (trGadZ_rel _ _ _ φ ρ v1 h)

theorem mask_add (bas : PSite P → Bool) (c : Bool) (φ ρ : PSite P → Bool) :
    mask P bas c (φ + ρ) = mask P bas c φ + mask P bas c ρ := by
  funext s
  simp only [mask, Pi.add_apply]
  split_ifs <;> rfl

end FrameZ

/-! ### Lemma 14.5 in the Z picture -/

section SimZ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem inv_init_z (β : L → Bool) (B : Finset L) (F : PSite P → PF) :
    InvZ β B F P 0 0 ⟨0, 0⟩ :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, fun _ => funext fun _ => rfl⟩, fun _ _ _ => rfl⟩

/-- **Lemma 14.5 along the circuit in the Z picture**: the run of `D` with faults at the bad
locations only has the decoded record of `PFT(D)` as its record of `X` measurements; without
faults and bad locations the tape of `D` is `phT ω` and the records are valid. -/
theorem exists_run_z (hP : (P.map Prod.fst).Nodup) (β : L → Bool) {B : Finset L}
    {F : PSite P → PF} (hG : GoodZ hP B F) (ω : PSite P → Bool) :
    ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
      (∀ l, β l = true → (run (fun l => !β l) P G τ 0).r l =
        (trackZ P β (mask P (ftBasis P β) true (run (βZ P β) (ftProg P β) F ω 0).r)).reg l) ∧
      (B = ∅ ∧ F = 0 → (∀ x ∈ P, τ x.1 = phT P β ω x.1) ∧
        ∀ x ∈ P, ValidBlockZ β x (mask P (ftBasis P β) true
          (run (βZ P β) (ftProg P β) F ω 0).r)) := by
  set r' := mask P (ftBasis P β) true (run (βZ P β) (ftProg P β) F ω 0).r
  exact exists_run_gen hP (fun l => !β l) (blockProg P β) (βZ P β) F ω
    (fun s => ftBasis P β s = true) r' (InvZ β B F) (trStepZ P β r') B (phT P β ω)
    (fun x => ValidBlockZ β x r') (B = ∅ ∧ F = 0)
    (fun sC tr => ∀ l, β l = true → sC.r l = tr.reg l)
    (fun hpre hinv hrB => inv_step_z hG hpre hinv hrB) (fun _ _ _ hinv => hinv.1)
    (fun x y _ _ hxy s hs hs' =>
      hxy ((owner_of_mem_block hs).symm.trans (owner_of_mem_block hs')))
    P [] rfl 0 0 ⟨0, 0⟩ (inv_init_z β B F) (fun s hM => by simp [r', mask, hM, ftProg])

/-- **Lemma 14.5 and the frame decomposition in the Z picture**: the decoded record of the `X`
measurements of `PFT(D)`, for faults `F` with good exRecs outside `B` and every tape `ω`, is the
record of `D` with faults `G` at the locations of `B` and the tape `phT ω + h`, where `G` and
`h` depend on the faults only. -/
theorem sim_z (hP : (P.map Prod.fst).Nodup) (β : L → Bool) {B : Finset L} {F : PSite P → PF}
    (hG : GoodZ hP B F) :
    ∃ (G : L → PF) (h : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
      ∀ (ω : PSite P → Bool) (l : L), β l = true →
        (trackZ P β (mask P (ftBasis P β) true (run (βZ P β) (ftProg P β) F ω 0).r)).reg l =
          (run (fun l => !β l) P G (phT P β ω + h) 0).r l := by
  obtain ⟨G, τ0, hG0, hrun0, -⟩ := exists_run_z hP β hG 0
  refine ⟨G, τ0, hG0, fun ω l hl => ?_⟩
  obtain ⟨G1, τ1, hG1, hrun1, hid⟩ := exists_run_z hP β (B := ∅) (F := 0)
    (fun _ _ _ _ _ _ h => absurd rfl h) ω
  have hGz : ∀ l, G1 l = 0 := fun l => hG1 l (Finset.notMem_empty l)
  obtain ⟨hτ, hval⟩ := hid ⟨rfl, rfl⟩
  have hsplit : (run (βZ P β) (ftProg P β) F ω 0).r =
      (run (βZ P β) (ftProg P β) F 0 0).r + (run (βZ P β) (ftProg P β) 0 ω 0).r := by
    have := run_add (βZ P β) (ftProg P β) F 0 0 ω (0 : PSt (PQ P) (PSite P)) 0
    simp only [add_zero, zero_add, pst_zero_add_zero] at this
    rw [this]
    rfl
  rw [hsplit, mask_add, trackZ_add _ _ hval, Pi.add_apply]
  have e1 : (trackZ P β (mask P (ftBasis P β) true (run (βZ P β) (ftProg P β) 0 ω 0).r)).reg l =
      (run (fun l => !β l) P 0 (phT P β ω) 0).r l :=
    (hrun1 l hl).symm.trans (congrArg (fun s : PSt Q L => s.r l)
      (run_congr (fun x hx => ⟨rfl, hGz x.1, hτ x hx⟩) 0))
  rw [← hrun0 l hl, e1]
  have := run_add (fun l => !β l) P G 0 τ0 (phT P β ω) (0 : PSt Q L) 0
  simp only [add_zero, pst_zero_add_zero] at this
  rw [add_comm (phT P β ω), this]
  rfl

end SimZ

end PhaseTower
