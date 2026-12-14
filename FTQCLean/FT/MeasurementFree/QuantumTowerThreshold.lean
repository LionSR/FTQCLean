/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.QuantumTower

/-!
# The threshold theorem for measurement-free circuits with dephased classical gates

This file proves Lemma 14.5 for the measurement-free simulation `FT(C)` of
`FTQCLean.FT.MeasurementFree.QuantumTower` (circuits of CSS locations and dephased classical
gates, the `[[9, 1, 3]]` Bacon–Shor code with the measurement-free EC gadget of Section 15.3.1),
combines it with the frame decomposition at both levels into a `LevelReduction`, and concatenates
it into an unconditional threshold theorem for measurement-free circuits.

## The argument

* **The invariant** (`MFQ.InvM`, X picture of orientation `o`): on every qubit whose next
  location is good, the logical word `lp o` of its data block decodes by majority to the bit of
  `C`, exactly when the leading EC gadget is fault-free; the record of `C` is the majority of the
  three records of every measurement gadget. There is no tracked frame: the corrections of the
  measurement-free EC gadget are physical (`MFQ.ecPm_x`). A conjugate-basis gadget (`|+̄⟩`, `X`
  measurement, a classical gate of basis `true`, which dephases its blocks) gives `C` a fresh
  bit absorbing any error: it is chosen as the decoded output and is the coupled tape bit
  `MFQ.piTM ω` without faults.
* **The classical-gate gadget** (`MFQ.good_cgM_false`): one fault, or one wrong line in one input,
  leaves both outputs within one error of the codewords of `g` of the inputs.
* **Deterministic classical inputs** (`MFQ.detIn_ftM`): without faults the logs of `FT(C)` are
  those of `C` placed on the lines of its classical gates (`MFQ.Λm`), the EC logs being `(0, 0)`
  on codewords (`MFQ.ecM_c`); hence `FT(C)` has deterministic classical inputs when `C` has.
* **The frame decomposition** (`MFQ.exists_simM`): the run of `FT(C)` is not linear, but by
  `MFQ.Circuit.record_shift` at both levels its record with faults `F` and tape `ω` is the record
  with tape `0` plus two ideal records, and the majority decoding is additive along ideal
  records (they are codewords).

## Main statements

* `MFQ.sim_picM`, `MFQ.rec_simM`: Lemma 14.5 in one picture and in both.
* `MFQ.detIn_ftM`: `DetIn (FT C)` from `DetIn C`.
* `MFQ.exists_simM`, `MFQ.levelReductionM`, `MFQ.ideal_ftM`: Lemma 14.5 / Theorem 14.6
  (`t = 1`) for measurement-free circuits, as a `LevelReduction`.
* `MFQ.towerM_statDist_le`, `MFQ.towerM_statDist_le'`, `MFQ.towerM_toleratesRate`: Theorems
  14.7 and 10.4 for the measurement-free tower, `p_th = 1 / C(813, 2) = 1 / 330078`;
  `MFQ.card_towerM_le`: at most `429 ^ l` times as many locations.
* `MFQ.towerM_ofCSS`, `MFQ.bell_towerM`: every CSS circuit, and the Bell circuit.
* `MFQ.clsC_towerM`: a circuit with two classical gates (a `NOT` and a classical `CNOT`).

## Restrictions

The semantics is the phase-space model of `FTQCLean.FT.MeasurementFree.QuantumModel` (Pauli
faults fixed per realization, uniform tape); `t = 1` and the `3 × 3` Bacon–Shor code only. The
circuits must have **deterministic classical inputs** (`MFQ.Circuit.DetIn`: in the ideal run the
inputs of every classical gate do not depend on the random tape), which holds for every CSS
circuit and for classical processing of deterministic data (the syndromes of the measurement-free
EC); a classical gate acting on random data (for instance a coherent correction conditioned on a
Bell-measurement outcome) is outside the theorem, since the run is then not additive in the tape.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.3.1 (pp. 286–289), Lemma 14.5, Theorems 14.6, 14.7 and 10.4, eqs. (14.49), (14.50),
(14.57); P. Aliferis, A. W. Cross, Phys. Rev. Lett. 98, 220502 (2007).
-/

open Finset

set_option synthInstance.maxSize 4096

namespace MFQ

open CSSTower PhaseTower BSTower

/-! ### Good exRecs have at most one fault -/

section Good

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × MOp Q)}

/-- The site lies in the exRec of `l`, truncated as Procedure 14.1 decides. -/
def InM (hP : (P.map Prod.fst).Nodup) (Φ : Finset (MSite P)) (l : L) (s : MSite P) : Prop :=
  (wir (nodup_sk hP)).inExRec l ((wir (nodup_sk hP)).cutOf 1 Φ l) s = true

variable {hP : (P.map Prod.fst).Nodup} {Φ : Finset (MSite P)} {F : MSite P → PF}

theorem inM_gad (l : L) (g : CGL) : InM hP Φ l (gsm P l g) :=
  ((wir (nodup_sk hP)).inExRec_gad (Le := ELm) (Lg := fun _ => CGL) l _ l g).mpr rfl

theorem inM_lead {l : L} {k : MLnk P} (hk : k.cons = l) (e : ELm) : InM hP Φ l (esm P k e) :=
  ((wir (nodup_sk hP)).inExRec_ec (Lg := fun _ => CGL) l _ k e).mpr (Or.inl (by simpa using hk))

variable [Fintype L]

/-- **The bad locations** of Procedure 14.1 with the criterion of Definition 14.4, `t = 1`. -/
abbrev badM (hP : (P.map Prod.fst).Nodup) (Φ : Finset (MSite P)) : Finset L :=
  (wir (nodup_sk hP)).bad (Le := ELm) (Lg := fun _ => CGL) 1 Φ

theorem inM_trail {l : L} {k : MLnk P} (hk : k.val.1 = l) (hc : k.cons ∉ badM hP Φ) (e : ELm) :
    InM hP Φ l (esm P k e) := by
  refine ((wir (nodup_sk hP)).inExRec_ec (Lg := fun _ => CGL) l _ k e).mpr
    (Or.inr ⟨by simpa using hk, ?_⟩)
  cases h : (wir (nodup_sk hP)).cutOf 1 Φ l k with
  | false => rfl
  | true =>
    exact absurd (by simpa using ((wir (nodup_sk hP)).cutBy_eq_true_iff.mp h).2) hc

/-- **A good exRec has at most one faulty location.** -/
theorem one_faultM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {s₁ s₂ : MSite P}
    (h₁ : InM hP Φ l s₁) (h₂ : InM hP Φ l s₂) (f₁ : F s₁ ≠ 0) (f₂ : F s₂ ≠ 0) : s₁ = s₂ := by
  have hc := (wir (nodup_sk hP)).card_faultsIn_le_of_notMem_bad hl
  have m : ∀ {s}, InM hP Φ l s → F s ≠ 0 →
      s ∈ (wir (nodup_sk hP)).faultsIn Φ l ((wir (nodup_sk hP)).cutOf 1 Φ l) := fun hs fs =>
    mem_filter.mpr ⟨by_contra fun h => fs (hF _ h), hs⟩
  exact Finset.card_le_one.mp hc _ (m h₁ f₁) _ (m h₂ f₂)

theorem exclM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {s₀ s : MSite P}
    (h₀ : InM hP Φ l s₀) (f₀ : F s₀ ≠ 0) (hs : InM hP Φ l s) (hne : s ≠ s₀) : F s = 0 :=
  by_contra fun h => hne (one_faultM hF hl hs h₀ h f₀)

theorem part_singleM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {α : Type}
    [Inhabited α] (σ : α → MSite P) (hσ : ∀ a, InM hP Φ l (σ a)) (hinj : Function.Injective σ) :
    SingleOn F σ := by
  by_cases h : ∃ a, F (σ a) ≠ 0
  · obtain ⟨a₀, h₀⟩ := h
    exact ⟨a₀, fun a ha => exclM hF hl (hσ a₀) h₀ (hσ a) fun he => ha (hinj he)⟩
  · simp only [not_exists, not_not] at h
    exact ⟨default, fun a _ => h a⟩

theorem part_exclM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {α γ : Type}
    (σ : α → MSite P) (τ : γ → MSite P) (hσ : ∀ a, InM hP Φ l (σ a))
    (hτ : ∀ c, InM hP Φ l (τ c)) (hd : ∀ a c, σ a ≠ τ c) (h : ∃ a, F (σ a) ≠ 0) :
    ∀ c, F (τ c) = 0 := by
  obtain ⟨a, ha⟩ := h
  exact fun c => exclM hF hl (hσ a) ha (hτ c) (hd a c).symm

variable (F) in
/-- The EC gadget of `k` is fault-free. -/
def ECleanM (k : MLnk P) : Prop :=
  ∀ e, F (esm P k e) = 0

variable (F) in
/-- The leading EC gadgets of `j` on the qubit `q` are fault-free. -/
def LeadCleanM (j : L) (q : Q) : Prop :=
  ∀ k : MLnk P, k.cons = j → k.val.2 = q → ECleanM F k

omit [Fintype L] in
theorem leadCleanM_iff (hP : (P.map Prod.fst).Nodup) {k : MLnk P} :
    LeadCleanM F k.cons k.val.2 ↔ ECleanM F k :=
  ⟨fun h => h k rfl rfl, fun h k' hc hq => by
    rw [BitTower.link_eq_of_cons_eq (nodup_skel' (nodup_sk hP)) hq hc]
    exact h⟩

/-- **The trailing EC gadget of a good location**: if it has a fault, the rest of the exRec has
none. -/
theorem trail_faultyM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {k : MLnk P}
    (hk : k.val.1 = l) (hc : k.cons ∉ badM hP Φ) (hec : ¬ECleanM F k) :
    (∀ g, F (gsm P l g) = 0) ∧ ∀ q, LeadCleanM F l q := by
  have hex : ∃ e, F (esm P k e) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hec h
  refine ⟨part_exclM hF hl (esm P k) (gsm P l) (inM_trail hk hc) (inM_gad l)
    (fun e g => DagExRec.Site.ec_ne_gad _ _ _ _) hex, fun q k' hk' _ e => ?_⟩
  refine part_exclM hF hl (esm P k) (esm P k') (inM_trail hk hc) (inM_lead hk')
    (fun _ _ he => ?_) hex e
  have := (DagExRec.Site.ec_injective2 he).1
  subst this
  exact prod_ne_cons (nodup_sk hP) k (hk.trans hk'.symm)

theorem trail_singleM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {k : MLnk P}
    (hk : k.val.1 = l) (hc : k.cons ∉ badM hP Φ) : SingleOn F (esm P k) :=
  part_singleM hF hl (esm P k) (inM_trail hk hc) (esm_injective P k)

/-- The gadget of a good location has at most one fault. -/
theorem gad_singleM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) :
    SingleOn F (gsm P l) :=
  part_singleM hF hl (gsm P l) (inM_gad l) (gsm_injective P l)

/-- If the gadget of a good location has a fault, its leading EC gadgets have none. -/
theorem lead_of_gadM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ)
    (hg : ¬∀ g, F (gsm P l g) = 0) (q : Q) : LeadCleanM F l q := by
  have hex : ∃ g, F (gsm P l g) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hg h
  intro k hk _ e
  exact part_exclM hF hl (gsm P l) (esm P k) (inM_gad l) (inM_lead hk)
    (fun g e => (DagExRec.Site.ec_ne_gad _ _ _ _).symm) hex e

/-- If a leading EC gadget of a good location has a fault, the gadget and the other leading EC
gadgets have none. -/
theorem of_leadM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) {q : Q}
    (hq : ¬LeadCleanM F l q) : (∀ g, F (gsm P l g) = 0) ∧ ∀ q', q' ≠ q → LeadCleanM F l q' := by
  have hex : ∃ (k : MLnk P) (e : ELm), k.cons = l ∧ k.val.2 = q ∧ F (esm P k e) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hq fun k hk hkq e => h k e hk hkq
  obtain ⟨k, e, hk, hkq, he⟩ := hex
  refine ⟨fun g => part_exclM hF hl (fun _ : Unit => esm P k e) (gsm P l)
    (fun _ => inM_lead hk e) (inM_gad l) (fun _ g => DagExRec.Site.ec_ne_gad _ _ _ _)
    ⟨(), he⟩ g, fun q' hq' k' hk' hkq' e' => ?_⟩
  refine part_exclM hF hl (fun _ : Unit => esm P k e) (esm P k') (fun _ => inM_lead hk e)
    (inM_lead hk') (fun _ e'' he' => ?_) ⟨(), he⟩ e'
  have := (DagExRec.Site.ec_injective2 he').1
  subst this
  exact hq' (hkq'.symm.trans hkq)

end Good

/-! ### The EC gadgets of the outgoing links -/

section EC

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × MOp Q)}
  {βf : MSite P → Bool} {o : Bool} {F : MSite P → PF} {ω : MSite P × Bool → Bool}

/-- The logical word of the data block `q` in the orientation `o` (no frame: the corrections of
the measurement-free EC gadget are physical). -/
def cwm (o : Bool) (s : St (MQ P) (MSite P)) (q : Q) : W3 := lp o (bwm s q)

theorem ec_ne_of_snd_neM {k k' : MLnk P} (h : k.val.2 ≠ k'.val.2) (e e' : ELm) :
    esm P k e ≠ esm P k' e' := fun he => h (by rw [(DagExRec.Site.ec_injective2 he).1])

/-- **The EC gadgets of the outgoing links of `l`**, on its qubits `qs`: each acts as `ecPm_x` on
its block, and nothing else changes; no record is written. -/
theorem ecs_xM (hβ : ∀ k e, βf (esm P k e) = ecB o e) (l : L) : ∀ (qs : List Q), qs.Nodup →
    ∀ s : St (MQ P) (MSite P),
    (∀ q, (q ∉ qs ∨ ¬BitTower.IsLink (skel (sk P)) (l, q)) →
      bwm (run βf (ecsOfM P l qs) F ω s) q = bwm s q) ∧
    (run βf (ecsOfM P l qs) F ω s).r = s.r ∧
    (∀ l', (∀ (k : MLnk P) e, k.val.1 = l → k.val.2 ∈ qs → l' ≠ esm P k e) →
      (run βf (ecsOfM P l qs) F ω s).c l' = s.c l') ∧
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel (sk P)) (l, q),
      (ECleanM F ⟨(l, q), hk⟩ →
        Exact3 (cwm o (run βf (ecsOfM P l qs) F ω s) q) (maj3 (cwm o s q)) ∧
        ((∃ x, Exact3 (cwm o s q) x) → (∀ e, s.c (esm P ⟨(l, q), hk⟩ e) = 0) →
          ∀ e, (run βf (ecsOfM P l qs) F ω s).c (esm P ⟨(l, q), hk⟩ e) = 0)) ∧
      (SingleOn F (esm P ⟨(l, q), hk⟩) → ∀ x, Exact3 (cwm o s q) x →
        Near3 (cwm o (run βf (ecsOfM P l qs) F ω s) q) x)
  | [], _, s => ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | q₀ :: qs, hnd, s => by
    rw [List.nodup_cons] at hnd
    have hrun : run βf (ecsOfM P l (q₀ :: qs)) F ω s = run βf (ecsOfM P l qs) F ω
        (run βf (if h : BitTower.IsLink (skel (sk P)) (l, q₀) then ecPm P ⟨(l, q₀), h⟩ else [])
          F ω s) := by
      rw [← run_append]
      rfl
    rw [hrun]
    set s1 := run βf (if h : BitTower.IsLink (skel (sk P)) (l, q₀) then ecPm P ⟨(l, q₀), h⟩
      else []) F ω s
    obtain ⟨i1, i2, i3, i4⟩ := ecs_xM hβ l qs hnd.2 s1
    have hfirst : (∀ q, q ≠ q₀ → bwm s1 q = bwm s q) ∧ s1.r = s.r ∧
        (∀ l', (∀ (k : MLnk P) e, k.val.1 = l → k.val.2 = q₀ → l' ≠ esm P k e) →
          s1.c l' = s.c l') := by
      by_cases hl : BitTower.IsLink (skel (sk P)) (l, q₀)
      · have e1 : s1 = run βf (ecPm P ⟨(l, q₀), hl⟩) F ω s := by simp only [s1, dite_eq_left hl]
        obtain ⟨c1, c2, -, c4⟩ := ecPm_local (βf := βf) (F := F) (ω := ω) ⟨(l, q₀), hl⟩ s
        rw [e1]
        exact ⟨fun q hq => c2 q hq, c1, fun l' hl' => c4 l' fun e => hl' _ e rfl rfl⟩
      · have e1 : s1 = s := by
          simp only [s1, dite_eq_right hl]
          rfl
        rw [e1]
        exact ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
    refine ⟨fun q hq => ?_, by rw [i2, hfirst.2.1], fun l' hl' => ?_, fun q hq hk => ?_⟩
    · have hq' : q ∉ qs ∨ ¬BitTower.IsLink (skel (sk P)) (l, q) := by
        rcases hq with hq | hq
        · exact Or.inl fun h => hq (List.mem_cons_of_mem _ h)
        · exact Or.inr hq
      rw [i1 q hq']
      by_cases hqq : q = q₀
      · subst hqq
        rcases hq with hq | hq
        · exact absurd List.mem_cons_self hq
        · have e1 : s1 = s := by
            simp only [s1, dite_eq_right hq]
            rfl
          rw [e1]
      · exact hfirst.1 q hqq
    · rw [i3 l' fun k e hk hq => hl' k e hk (List.mem_cons_of_mem _ hq)]
      exact hfirst.2.2 l' fun k e hk hq => hl' k e hk (hq ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hq with rfl | hq
      · have j1 := i1 q (Or.inl hnd.1)
        have hcw : cwm o (run βf (ecsOfM P l qs) F ω s1) q = cwm o s1 q := by
          unfold cwm
          rw [j1]
        have e1 : s1 = run βf (ecPm P ⟨(l, q), hk⟩) F ω s := by simp only [s1, dite_eq_left hk]
        obtain ⟨E1, E2, E3⟩ := ecPm_x (βf := βf) (F := F) (ω := ω) ⟨(l, q), hk⟩
          (fun e => hβ _ e) s
        have hcr : ∀ e, (run βf (ecsOfM P l qs) F ω s1).c (esm P ⟨(l, q), hk⟩ e) =
            s1.c (esm P ⟨(l, q), hk⟩ e) := fun e =>
          i3 _ fun k e' _ hq' => ec_ne_of_snd_neM (k := ⟨(l, q), hk⟩) (k' := k)
            (fun he => hnd.1 (by rw [show q = k.val.2 from he]; exact hq')) e e'
        rw [hcw]
        refine ⟨fun hc => ⟨?_, fun hx h0 e => ?_⟩, fun hs x hx => ?_⟩
        · rw [e1]
          exact E1 hc
        · rw [hcr, e1]
          exact E3 hc hx h0 e
        · rw [e1]
          exact E2 x hx hs
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨k5, k6⟩ := i4 q hq hk
        have hc : cwm o s1 q = cwm o s q := by
          unfold cwm
          rw [hfirst.1 q hne]
        have hcs : ∀ e, s1.c (esm P ⟨(l, q), hk⟩ e) = s.c (esm P ⟨(l, q), hk⟩ e) := fun e =>
          hfirst.2.2 _ fun k e' _ hq' => ec_ne_of_snd_neM (k := ⟨(l, q), hk⟩) (k' := k)
            (fun he => hne (he.trans hq')) e e'
        rw [hc] at k5 k6
        exact ⟨fun hcl => ⟨(k5 hcl).1, fun hx h0 => (k5 hcl).2 hx fun e => by rw [hcs]; exact h0 e⟩,
          k6⟩

end EC

/-! ### Lemma 14.5 in the X picture -/

section Sim

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × MOp Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (MSite P)}
  {F : MSite P → PF} {ω : MSite P × Bool → Bool}

variable (P) in
/-- **The log of `FT(C)` determined by the log of `C`**: the classical gate of every line of the
gadget of a location sees the inputs of that location (if it is a classical gate); every other
log is `(0, 0)`. -/
def Λm (c : L → Bool × Bool) : MSite P → Bool × Bool
  | Sum.inl _ => 0
  | Sum.inr ⟨l, g⟩ => if g.2 = 12 then c l else 0

variable (P) in
/-- **The coupling of the tapes**: the fresh logical bits of the gadget of every location. -/
def piTM (ω : MSite P × Bool → Bool) (x : L × Bool) : Bool :=
  if x.2 then phTm3 P ω x.1 else phTm P ω x.1

variable (hP β o Φ F) in
/-- **The invariant of Lemma 14.5** (X picture, orientation `o`), between the run of `C` (state
`sC`) and the run of `FT(C)` (state `sF`), before the locations `rest`: the record of `C` is the
majority of the records of the measurement gadgets of `FT(C)`; on every qubit whose next location
`j` is good, the logical word of its data block decodes by majority to the bit of `C`, and is
exactly its codeword when the leading EC gadget of `j` on that qubit is fault-free; without
faults the logs of `FT(C)` are determined by those of `C` and the records of the measurement
gadgets are codewords. There is no frame: the corrections are physical. -/
def InvM (rest : List (L × MOp Q)) (sC : St Q L) (sF : St (MQ P) (MSite P)) : Prop :=
  (∀ l, β l = false → sC.r l = maj3 (mRecM P l sF.r)) ∧
  (∀ q j, BitTower.firstUse (skel (sk rest)) q = some j → j ∉ badM hP Φ →
    Near3 (cwm o sF q) (sC.v q) ∧ (LeadCleanM F j q → Exact3 (cwm o sF q) (sC.v q))) ∧
  (Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l, ∃ x, mRecM P l sF.r = cst3 x)

omit [Fintype L] in
theorem gsm_ne {l l' : L} (h : l' ≠ l) (x y : CGL) : gsm P l' x ≠ gsm P l y :=
  fun he => h (congrArg (ownerM P) he)

omit [DecidableEq Q] [DecidableEq L] [Fintype L] in
theorem sk_split {pre rest : List (L × MOp Q)} {l : L} {op : MOp Q}
    (hpre : pre ++ (l, op) :: rest = P) : sk pre ++ (l, op.skelOp) :: sk rest = sk P := by
  rw [← hpre, sk_append, sk_cons]

omit [DecidableEq L] [Fintype L] in
theorem firstUse_of_notMem {rest : List (L × MOp Q)} {l : L} {op : MOp Q} {q : Q} {j : L}
    (hq : q ∉ op.supp) (hj : BitTower.firstUse (skel (sk rest)) q = some j) :
    BitTower.firstUse (skel (sk ((l, op) :: rest))) q = some j := by
  simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]

omit [DecidableEq L] [Fintype L] in
theorem firstUse_of_mem {rest : List (L × MOp Q)} {l : L} {op : MOp Q} {q : Q}
    (hq : q ∈ op.supp) : BitTower.firstUse (skel (sk ((l, op) :: rest))) q = some l := by
  simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq]

/-- **The end of one step of Lemma 14.5 at a good location**: from what the gadget does to the
data blocks (`hword`), the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_goodM (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × MOp Q)} {l : L}
    {op : MOp Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ badM hP Φ) {sC sC' : St Q L}
    {sF sG : St (MQ P) (MSite P)} (hinv : InvM hP β o Φ F ((l, op) :: rest) sC sF)
    (hloc : ∀ q, q ∉ op.supp → bwm sG q = bwm sF q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = maj3 (mRecM P l' sG.r))
    (hword : ∀ q ∈ op.supp, Near3 (cwm o sG q) (sC'.v q) ∧
      ((∀ g, F (gsm P l g) = 0) → (∀ q', LeadCleanM F l q') → Exact3 (cwm o sG q) (sC'.v q)))
    (hideal : Φ = ∅ → sG.c = Λm P sC'.c ∧ ∀ l', ∃ x, mRecM P l' sG.r = cst3 x) :
    InvM hP β o Φ F rest sC' (run (ftB P β o) (ecsOfM P l op.supp) F ω sG) := by
  obtain ⟨E1, E2, E3, E4⟩ := ecs_xM (βf := ftB P β o) (o := o) (F := F) (ω := ω)
    (fun _ _ => rfl) l op.supp op.supp_nodup sG
  have hclean : Φ = ∅ → ∀ s, F s = 0 := fun hΦ s => hF s (by simp [hΦ])
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of (nodup_sk hP) (sk_split hpre)
        (by rwa [MOp.supp_skelOp]) hj
      obtain ⟨c1, c2⟩ := E4 q hq hk
      obtain ⟨n1, n2⟩ := hword q hq
      have hlc : LeadCleanM F j q ↔ ECleanM F ⟨(l, q), hk⟩ := by
        rw [← hkc]
        exact leadCleanM_iff hP
      by_cases hec : ECleanM F ⟨(l, q), hk⟩
      · have hx := (c1 hec).1
        rw [show maj3 (cwm o sG q) = sC'.v q from n1] at hx
        exact ⟨hx.near, fun _ => hx⟩
      · obtain ⟨hgc, hlc'⟩ := trail_faultyM hF hl rfl (hkc ▸ hjg) hec
        exact ⟨c2 (trail_singleM hF hl rfl (hkc ▸ hjg)) _ (n2 hgc hlc'),
          fun h => absurd (hlc.mp h) hec⟩
    · obtain ⟨g1, g3⟩ := hloc q hq
      have hc : cwm o (run (ftB P β o) (ecsOfM P l op.supp) F ω sG) q = cwm o sF q := by
        unfold cwm
        rw [E1 q (Or.inl hq), g1]
      rw [hc, g3]
      exact hinv.2.1 q j (firstUse_of_notMem hq hj) hjg
  · obtain ⟨hc, hv⟩ := hideal hΦ
    refine ⟨funext fun s' => ?_, by rw [E2]; exact hv⟩
    by_cases hs : ∃ (k : MLnk P) (e : ELm), k.val.1 = l ∧ k.val.2 ∈ op.supp ∧ s' = esm P k e
    · obtain ⟨⟨⟨l', q⟩, hk⟩, e, hk1, hq, rfl⟩ := hs
      simp only at hk1 hq
      subst hk1
      have hex : ∃ x, Exact3 (cwm o sG q) x :=
        ⟨_, (hword q hq).2 (fun g => hclean hΦ _) fun q' k _ _ e => hclean hΦ _⟩
      rw [((E4 q hq hk).1 fun e => hclean hΦ _).2 hex (fun e => by rw [hc]; rfl) e]
      rfl
    · push Not at hs
      rw [E3 s' fun k e hk hq => hs k e hk hq, hc]

/-- **The end of one step of Lemma 14.5 at a bad location**: `C` is given the outputs decoded by
majority (`hval`), and the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_badM {pre rest : List (L × MOp Q)} {l : L} {op : MOp Q}
    (hpre : pre ++ (l, op) :: rest = P) (hl : l ∈ badM hP Φ) {sC sC' : St Q L}
    {sF sG : St (MQ P) (MSite P)} (hinv : InvM hP β o Φ F ((l, op) :: rest) sC sF)
    (hloc : ∀ q, q ∉ op.supp → bwm sG q = bwm sF q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = maj3 (mRecM P l' sG.r))
    (hval : ∀ q ∈ op.supp, BitTower.IsLink (skel (sk P)) (l, q) →
      sC'.v q = maj3 (cwm o (run (ftB P β o) (ecsOfM P l op.supp) F ω sG) q)) :
    InvM hP β o Φ F rest sC' (run (ftB P β o) (ecsOfM P l op.supp) F ω sG) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_xM (βf := ftB P β o) (o := o) (F := F) (ω := ω)
    (fun _ _ => rfl) l op.supp op.supp_nodup sG
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of (nodup_sk hP) (sk_split hpre)
        (by rwa [MOp.supp_skelOp]) hj
      rw [hval q hq hk]
      refine ⟨rfl, fun hlc => ?_⟩
      have hec : ECleanM F ⟨(l, q), hk⟩ := by
        rw [← hkc] at hlc
        exact (leadCleanM_iff hP).mp hlc
      have hx := ((E4 q hq hk).1 hec).1
      unfold Exact3 at hx ⊢
      rw [hx, maj3_cst3]
    · obtain ⟨g1, g3⟩ := hloc q hq
      have hc : cwm o (run (ftB P β o) (ecsOfM P l op.supp) F ω sG) q = cwm o sF q := by
        unfold cwm
        rw [E1 q (Or.inl hq), g1]
      rw [hc, g3]
      exact hinv.2.1 q j (firstUse_of_notMem hq hj) hjg
  · subst hΦ
    have h0 : badM hP (∅ : Finset (MSite P)) = ∅ := (wir (nodup_sk hP)).bad_empty 1
    rw [h0] at hl
    exact absurd hl (Finset.notMem_empty l)

/-! ### The gadget phase at a good location -/

variable (β o Φ F) in
/-- What the gadget of a good location does (the hypotheses of `finish_goodM`). -/
def GadGoodM (l : L) (op : MOp Q) (sC sC' : St Q L) (sF sG : St (MQ P) (MSite P)) : Prop :=
  (∀ q, q ∉ op.supp → bwm sG q = bwm sF q ∧ sC'.v q = sC.v q) ∧
  (∀ l', β l' = false → sC'.r l' = maj3 (mRecM P l' sG.r)) ∧
  (∀ q ∈ op.supp, Near3 (cwm o sG q) (sC'.v q) ∧
    ((∀ g, F (gsm P l g) = 0) → (∀ q', LeadCleanM F l q') → Exact3 (cwm o sG q) (sC'.v q))) ∧
  (Φ = ∅ → sG.c = Λm P sC'.c ∧ ∀ l', ∃ x, mRecM P l' sG.r = cst3 x)

variable (o) in
/-- The input of a good location: what the invariant says about its qubits. -/
def InputM (F : MSite P → PF) (l : L) (op : MOp Q) (sC : St Q L) (sF : St (MQ P) (MSite P)) :
    Prop :=
  ∀ q ∈ op.supp, Near3 (cwm o sF q) (sC.v q) ∧
    (LeadCleanM F l q → Exact3 (cwm o sF q) (sC.v q))

omit [Fintype L] in
/-- A gadget and a location that keep the records and the logs keep the corresponding parts of
the invariant. -/
theorem keep_rc {sC sC' : St Q L} {sF sG : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x)
    (gr : sG.r = sF.r) (gc : sG.c = sF.c) (cr : sC'.r = sC.r) (cc : sC'.c = sC.c) :
    (∀ l', β l' = false → sC'.r l' = maj3 (mRecM P l' sG.r)) ∧
    (Φ = ∅ → sG.c = Λm P sC'.c ∧ ∀ l', ∃ x, mRecM P l' sG.r = cst3 x) :=
  ⟨fun l' hl' => by rw [cr, gr]; exact hreg0 l' hl', fun hΦ => by rw [gc, cc, gr]; exact hid0 hΦ⟩

omit [Fintype L] in
theorem singleOn_emb {l : L} (h : SingleOn F (gsm P l)) :
    SingleOn F (fun g => gsm P l (emb g)) := by
  obtain ⟨a₀, ha⟩ := h
  by_cases h' : ∃ g₀, emb g₀ = a₀
  · obtain ⟨g₀, rfl⟩ := h'
    exact ⟨g₀, fun g hg => ha _ fun he => hg (emb_injective he)⟩
  · push Not at h'
    exact ⟨default, fun g _ => ha _ (h' g)⟩

omit [Fintype L] in
theorem fe_zero {l : L} (hc : ∀ g, F (gsm P l g) = 0) : Fe F l = 0 :=
  funext fun _ => hc _

theorem near3_line : ∀ (w : W3) (x : Bool), Near3 w x → ∃ ℓ₀, ∀ ℓ, ℓ ≠ ℓ₀ → w ℓ = x := by
  unfold Near3
  decide

theorem near3_of_maj3 {w : W3} {x : Bool} (h : maj3 (w + cst3 x) = false) : Near3 w x := by
  rw [maj3_add_cst3] at h
  unfold Near3
  revert h
  cases maj3 w <;> cases x <;> simp

theorem good_prepM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) (q : Q)
    {sC : St Q L} {sF : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x) :
    ∃ w w', GadGoodM β o Φ F l (.css (.prep q)) sC (step (β l) l (.css (.prep q)) 0 w w' sC) sF
      (run (ftB P β o) (gadM P l (xor (β l) o) (.css (.prep q))) F ω sF) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) := by
  have hclean : Φ = ∅ → ∀ g, F (gsm P l g) = 0 := fun hΦ g => hF _ (by simp [hΦ])
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftB P β o (gsm P l g) = lB b g.2 := fun g => by
    change lB (β l) g.2 = _
    rw [hb]
  have hw := gadM_prep (F := F) (ω := ω) o hβ q sF
  rw [hb]
  set sG := run (ftB P β o) (gadM P l (xor b o) (.css (.prep q))) F ω sF
  obtain ⟨gc, gr⟩ := gadM_css_rc (F := F) (ω := ω) hβ (xor b o) (.prep q) sF
  have hloc : ∀ w, ∀ q', q' ∉ (MOp.css (.prep q) : MOp Q).supp → bwm sG q' = bwm sF q' ∧
      (step b l (.css (.prep q)) 0 w (piTM P ω (l, true)) sC).v q' = sC.v q' := fun w q' hq' =>
    ⟨gadM_bw_of_notMem l _ _ hq' sF, step_v_of_notMem _ _ hq' _ _ _ _⟩
  have hkeep := fun w => keep_rc (sC' := step b l (.css (.prep q)) 0 w (piTM P ω (l, true)) sC)
    hreg0 hid0 (gr fun _ h => by cases h) gc
    (step_r_eq _ _ _ _ _ _ _ fun _ h => by cases h) (step_c_eq _ _ _ _ _ _ _ fun _ _ _ _ h => by
      cases h)
  cases b
  · have herr : Err F (fun g => gsm P l (emb g)) (ePrep o false (Fe F l)) :=
      err_of (ePrep o false) (ePrep_zero o false) (ePrep_single o)
    refine ⟨piTM P ω (l, false), piTM P ω (l, true), ⟨hloc _, (hkeep _).1, ?_, (hkeep _).2⟩,
      fun _ => ⟨rfl, rfl⟩⟩
    simp only [MOp.supp, Op.supp, List.mem_singleton, forall_eq]
    have hv : (step false l (.css (.prep q)) 0 (piTM P ω (l, false)) (piTM P ω (l, true))
        sC).v q = false := by
      simp [step, CSSTower.step, St.toP]
      rfl
    unfold cwm
    rw [hv, hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨(show Exact3 (cst3 0) false from rfl).near_add
      (herr.2 (singleOn_emb (gad_singleM hF hl))),
      fun hc _ => by rw [herr.1 fun g => hc _, add_zero]; rfl⟩
  · have e : (∀ g, F (gsm P l g) = 0) → lp o (bwm sG q) = cst3 (phTm P ω l) := fun hc => by
      rw [hw, fe_zero hc, ePrep_zero, add_zero]
      rfl
    refine ⟨maj3 (lp o (bwm sG q)), piTM P ω (l, true), ⟨hloc _, (hkeep _).1, ?_, (hkeep _).2⟩,
      fun hΦ => ⟨?_, rfl⟩⟩
    · simp only [MOp.supp, Op.supp, List.mem_singleton, forall_eq]
      have hv : (step true l (.css (.prep q)) 0 (maj3 (lp o (bwm sG q))) (piTM P ω (l, true))
          sC).v q = maj3 (lp o (bwm sG q)) := by
        simp [step, CSSTower.step, St.toP]
      rw [hv]
      refine ⟨rfl, fun hc _ => ?_⟩
      unfold Exact3 cwm
      rw [e hc, maj3_cst3]
    · rw [e (hclean hΦ), maj3_cst3]
      rfl

theorem good_cnotM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) (a c : Q)
    (h : a ≠ c) {sC : St Q L} {sF : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x)
    (hin : InputM o F l (.css (.cnot a c h)) sC sF) :
    ∃ w w', GadGoodM β o Φ F l (.css (.cnot a c h)) sC
      (step (β l) l (.css (.cnot a c h)) 0 w w' sC) sF
      (run (ftB P β o) (gadM P l (xor (β l) o) (.css (.cnot a c h))) F ω sF) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftB P β o (gsm P l g) = lB b g.2 := fun g => by
    change lB (β l) g.2 = _
    rw [hb]
  obtain ⟨wa, wc⟩ := gadM_cnot (F := F) (ω := ω) o (xor b o) hβ h sF
  rw [hb]
  set sG := run (ftB P β o) (gadM P l (xor b o) (.css (.cnot a c h))) F ω sF
  obtain ⟨gc, gr⟩ := gadM_css_rc (F := F) (ω := ω) hβ (xor b o) (.cnot a c h) sF
  set sC' := step b l (.css (.cnot a c h)) 0 (piTM P ω (l, false)) (piTM P ω (l, true)) sC
  have hkeep := keep_rc (sC' := sC') hreg0 hid0 (gr fun _ h => by cases h) gc
    (step_r_eq _ _ _ _ _ _ _ fun _ h => by cases h) (step_c_eq _ _ _ _ _ _ _ fun _ _ _ _ h => by
      cases h)
  have hA : Err F (fun g => gsm P l (emb g)) (eCnotA o b (Fe F l)) :=
    err_of (eCnotA o b) (eCnotA_zero o b) fun g x => (eCnot_single o b g x).1
  have hC : Err F (fun g => gsm P l (emb g)) (eCnotC o b (Fe F l)) :=
    err_of (eCnotC o b) (eCnotC_zero o b) fun g x => (eCnot_single o b g x).2
  obtain ⟨ina, ena⟩ := hin a (by simp [MOp.supp, Op.supp])
  obtain ⟨inc, enc⟩ := hin c (by simp [MOp.supp, Op.supp])
  set eA := eCnotA o b (Fe F l)
  set eC := eCnotC o b (Fe F l)
  have key := cnot_near3 (wa := cwm o sF a) (wc := cwm o sF c) (ea := eA) (ec := eC)
    (xa := sC.v a) (xc := sC.v c) (by
      by_cases hg : ∀ g, F (gsm P l g) = 0
      · refine Or.inr ⟨hA.1 fun _ => hg _, hC.1 fun _ => hg _, ?_⟩
        by_cases la : LeadCleanM F l a
        · exact Or.inr ⟨ena la, inc⟩
        · exact Or.inl ⟨ina, enc ((of_leadM hF hl la).2 c (Ne.symm h))⟩
      · exact Or.inl ⟨ena (lead_of_gadM hF hl hg a), enc (lead_of_gadM hF hl hg c),
          hA.2 (singleOn_emb (gad_singleM hF hl)), hC.2 (singleOn_emb (gad_singleM hF hl))⟩)
  have hcwa : cwm o sG a = cwm o sF a + (if b then cwm o sF c else 0) + eA := by
    unfold cwm
    rw [wa]
  have hcwc : cwm o sG c = cwm o sF c + (if b then 0 else cwm o sF a) + eC := by
    unfold cwm
    rw [wc]
  have hva : sC'.v a = sC.v a + if b then sC.v c else 0 := by
    cases b <;> simp [sC', step, CSSTower.step, St.toP, h]
  have hvc : sC'.v c = sC.v c + if b then 0 else sC.v a := by
    cases b <;> simp [sC', step, CSSTower.step, St.toP]
  refine ⟨piTM P ω (l, false), piTM P ω (l, true), ⟨fun q hq =>
    ⟨gadM_bw_of_notMem l _ _ hq sF, step_v_of_notMem _ _ hq _ _ _ _⟩, hkeep.1, fun q hq => ?_,
    hkeep.2⟩, fun _ => ⟨rfl, rfl⟩⟩
  simp only [MOp.supp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hcwa, hva]
    refine ⟨?_, fun hg hlc => ?_⟩
    · cases b
      · simpa using key.1
      · simpa using key.2.2.1
    · rw [hA.1 fun _ => hg _, add_zero]
      cases b
      · simpa using ena (hlc q)
      · simpa using (ena (hlc q)).add (enc (hlc c))
  · rw [hcwc, hvc]
    refine ⟨?_, fun hg hlc => ?_⟩
    · cases b
      · simpa using key.2.1
      · simpa using key.2.2.2
    · rw [hC.1 fun _ => hg _, add_zero]
      cases b
      · simpa using (enc (hlc q)).add (ena (hlc a))
      · simpa using enc (hlc q)

theorem good_waitM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) (q : Q)
    {sC : St Q L} {sF : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x)
    (hin : InputM o F l (.css (.wait q)) sC sF) :
    ∃ w w', GadGoodM β o Φ F l (.css (.wait q)) sC (step (β l) l (.css (.wait q)) 0 w w' sC) sF
      (run (ftB P β o) (gadM P l (xor (β l) o) (.css (.wait q))) F ω sF) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftB P β o (gsm P l g) = lB b g.2 := fun g => by
    change lB (β l) g.2 = _
    rw [hb]
  have hw := gadM_wait (F := F) (ω := ω) o (xor b o) hβ q sF
  rw [hb]
  set sG := run (ftB P β o) (gadM P l (xor b o) (.css (.wait q))) F ω sF
  obtain ⟨gc, gr⟩ := gadM_css_rc (F := F) (ω := ω) hβ (xor b o) (.wait q) sF
  set sC' := step b l (.css (.wait q)) 0 (piTM P ω (l, false)) (piTM P ω (l, true)) sC
  have hkeep := keep_rc (sC' := sC') hreg0 hid0 (gr fun _ h => by cases h) gc
    (step_r_eq _ _ _ _ _ _ _ fun _ h => by cases h) (step_c_eq _ _ _ _ _ _ _ fun _ _ _ _ h => by
      cases h)
  have hW : Err F (fun g => gsm P l (emb g)) (eWait o b (Fe F l)) :=
    err_of (eWait o b) (eWait_zero o b) (eWait_single o b)
  obtain ⟨inq, enq⟩ := hin q (by simp [MOp.supp, Op.supp])
  refine ⟨piTM P ω (l, false), piTM P ω (l, true), ⟨fun q' hq' =>
    ⟨gadM_bw_of_notMem l _ _ hq' sF, step_v_of_notMem _ _ hq' _ _ _ _⟩, hkeep.1, fun q' hq' => ?_,
    hkeep.2⟩, fun _ => ⟨rfl, rfl⟩⟩
  simp only [MOp.supp, Op.supp, List.mem_singleton] at hq'
  subst hq'
  have hv : sC'.v q' = sC.v q' := by simp [sC', step, CSSTower.step, St.toP]
  have hcw : cwm o sG q' = cwm o sF q' + eWait o b (Fe F l) := hw
  rw [hv, hcw]
  by_cases hg : ∀ g, F (gsm P l g) = 0
  · rw [hW.1 fun _ => hg _, add_zero]
    exact ⟨inq, fun _ hlc => enq (hlc q')⟩
  · exact ⟨(enq (lead_of_gadM hF hl hg q')).near_add (hW.2 (singleOn_emb (gad_singleM hF hl))),
      fun h => absurd h hg⟩

theorem good_measM (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) (q : Q)
    {sC : St Q L} {sF : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x)
    (hin : InputM o F l (.css (.meas q)) sC sF) :
    ∃ w w', GadGoodM β o Φ F l (.css (.meas q)) sC (step (β l) l (.css (.meas q)) 0 w w' sC) sF
      (run (ftB P β o) (gadM P l (xor (β l) o) (.css (.meas q))) F ω sF) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) := by
  have hclean : Φ = ∅ → ∀ g, F (gsm P l g) = 0 := fun hΦ g => hF _ (by simp [hΦ])
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftB P β o (gsm P l g) = lB b g.2 := fun g => by
    change lB (β l) g.2 = _
    rw [hb]
  obtain ⟨hd, hm⟩ := gadM_meas (F := F) (ω := ω) o hβ q sF
  obtain ⟨gc, gr⟩ := gadM_css_rc (F := F) (ω := ω) hβ (xor b o) (.meas q) sF
  rw [hb]
  set sG := run (ftB P β o) (gadM P l (xor b o) (.css (.meas q))) F ω sF
  have hD : Err F (fun g => gsm P l (emb g)) (eMeasD o false (Fe F l)) :=
    err_of (eMeasD o false) (eMeasD_zero o false) (eMeasD_single o)
  obtain ⟨inq, enq⟩ := hin q (by simp [MOp.supp, Op.supp])
  have hloc : ∀ w w', ∀ q', q' ∉ (MOp.css (.meas q) : MOp Q).supp → bwm sG q' = bwm sF q' ∧
      (step b l (.css (.meas q)) 0 w w' sC).v q' = sC.v q' := fun w w' q' hq' =>
    ⟨gadM_bw_of_notMem l _ _ hq' sF, step_v_of_notMem _ _ hq' _ _ _ _⟩
  have hcc : ∀ w w', (step b l (.css (.meas q)) 0 w w' sC).c = sC.c := fun w w' =>
    step_c_eq _ _ _ _ _ _ _ fun _ _ _ _ h => by cases h
  cases b
  · -- a `Z` measurement: the record of `C` is the majority of the three records
    have hR : Err F (fun g => gsm P l (emb g)) (eMeasR o (Fe F l)) :=
      err_of (eMeasR o) (eMeasR_zero o) (eMeasR_single o)
    have hmr : mRecM P l sG.r = cwm o sF q + eMeasR o (Fe F l) := hm rfl
    set sC' := step false l (.css (.meas q)) 0 (piTM P ω (l, false)) (piTM P ω (l, true)) sC
    have hrl : sC'.r l = sC.v q := by simp [sC', step, CSSTower.step, St.toP]
    have hrec : maj3 (mRecM P l sG.r) = sC.v q := by
      rw [hmr]
      by_cases hg : ∀ g, F (gsm P l g) = 0
      · rw [hR.1 fun _ => hg _, add_zero]
        exact inq
      · exact (enq (lead_of_gadM hF hl hg q)).near_add (hR.2 (singleOn_emb (gad_singleM hF hl)))
    have hrne : ∀ l', l' ≠ l → mRecM P l' sG.r = mRecM P l' sF.r := fun l' hl' => funext fun ℓ =>
      (gadM_rc_of_ne l _ _ (fun g => gsm_ne hl' _ _) sF).1
    have hcw : cwm o sG q = cwm o sF q + eMeasD o false (Fe F l) := by
      have := hd
      simp only [Bool.false_eq_true, ↓reduceIte, cst3_zero, add_zero] at this
      exact this
    refine ⟨piTM P ω (l, false), piTM P ω (l, true), ⟨hloc _ _, fun l' hl' => ?_,
      fun q' hq' => ?_, fun hΦ => ⟨?_, fun l' => ?_⟩⟩, fun _ => ⟨rfl, rfl⟩⟩
    · by_cases hll : l' = l
      · subst hll
        rw [hrl, hrec]
      · rw [step_r_of_ne _ hll, hrne l' hll]
        exact hreg0 l' hl'
    · simp only [MOp.supp, Op.supp, List.mem_singleton] at hq'
      subst hq'
      have hv : sC'.v q' = sC.v q' := by simp [sC', step, CSSTower.step, St.toP]
      rw [hv, hcw]
      by_cases hg : ∀ g, F (gsm P l g) = 0
      · rw [hD.1 fun _ => hg _, add_zero]
        exact ⟨inq, fun _ hlc => enq (hlc q')⟩
      · exact ⟨(enq (lead_of_gadM hF hl hg q')).near_add
          (hD.2 (singleOn_emb (gad_singleM hF hl))), fun h => absurd h hg⟩
    · rw [gc, hcc]
      exact (hid0 hΦ).1
    · by_cases hll : l' = l
      · subst hll
        have hx := enq fun k _ _ e => hF _ (by simp [hΦ])
        refine ⟨sC.v q, ?_⟩
        rw [hmr, hR.1 fun _ => hclean hΦ _, add_zero]
        exact hx
      · rw [hrne l' hll]
        exact (hid0 hΦ).2 l'
  · -- an `X` measurement: the data receives a fresh logical bit
    have gr' : sG.r = sF.r := gr fun _ _ => rfl
    have e : (∀ g, F (gsm P l g) = 0) → (∀ q', LeadCleanM F l q') →
        cwm o sG q = cst3 (sC.v q + phTm P ω l) := fun hc hlc => by
      have hx := enq (hlc q)
      unfold Exact3 cwm at hx
      unfold cwm
      rw [hd, fe_zero hc, eMeasD_zero, add_zero, hx]
      rfl
    have hlead : Φ = ∅ → ∀ q', LeadCleanM F l q' := fun hΦ q' k _ _ e => hF _ (by simp [hΦ])
    set w := maj3 (cwm o sG q) + sC.v q
    have hkeep := keep_rc (sC' := step true l (.css (.meas q)) 0 w (piTM P ω (l, true)) sC)
      hreg0 hid0 gr' gc (step_r_eq _ _ _ _ _ _ _ fun _ _ => rfl) (hcc _ _)
    refine ⟨w, piTM P ω (l, true), ⟨hloc _ _, hkeep.1, fun q' hq' => ?_, hkeep.2⟩,
      fun hΦ => ⟨?_, rfl⟩⟩
    · simp only [MOp.supp, Op.supp, List.mem_singleton] at hq'
      subst hq'
      have hv : (step true l (.css (.meas q')) 0 w (piTM P ω (l, true)) sC).v q' =
          maj3 (cwm o sG q') := by
        simp only [step, CSSTower.step, St.toP, ↓reduceIte, Function.update_self, Prod.fst_zero,
          add_zero, w]
        grind
      rw [hv]
      refine ⟨rfl, fun hc hlc => ?_⟩
      unfold Exact3
      rw [e hc hlc, maj3_cst3]
    · change maj3 (cwm o sG q) + sC.v q = phTm P ω l
      rw [e (hclean hΦ) (hlead hΦ), maj3_cst3]
      grind

theorem bool_cancel (x y : Bool) : y + (x + y) = x := by
  cases x <;> cases y <;> rfl

/-- **The gadget of a classical gate of basis `false` at a good location** (X picture): every
line computes the gate on its line parities, so that one fault, or one wrong line in one input,
leaves both outputs within one error of the codewords of the outputs of the gate; without fault
its classical gates see the inputs of the gate of `C`. -/
theorem good_cgM_false (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badM hP Φ) (a c : Q)
    (h : a ≠ c) (g : Bool → Bool → Bool × Bool) (hb : β l = false) {sC : St Q L}
    {sF : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x)
    (hin : InputM o F l (.cg a c h g) sC sF) :
    ∃ w w', GadGoodM β o Φ F l (.cg a c h g) sC (step (β l) l (.cg a c h g) 0 w w' sC) sF
      (run (ftB P β o) (gadM P l (xor (β l) o) (.cg a c h g)) F ω sF) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) := by
  have hclean : Φ = ∅ → ∀ x, F (gsm P l x) = 0 := fun hΦ x => hF _ (by simp [hΦ])
  have hβ : ∀ x, ftB P β o (gsm P l x) = lB false x.2 := fun x => by
    change lB (β l) x.2 = _
    rw [hb]
  rw [hb, show xor false o = o from Bool.false_xor o]
  obtain ⟨gr, -, gc⟩ := gadM_cg_rc (F := F) (ω := ω) hβ o h g sF
  set sG := run (ftB P β o) (gadM P l o (.cg a c h g)) F ω sF
  set sl := sF.loc (ιgm P a c l) (gsm P l)
  set F' : CGL → PF := fun x => F (gsm P l x)
  set ω' : CGL × Bool → Bool := fun x => ω (gsm P l x.1, x.2)
  have hloc' : sG.loc (ιgm P a c l) (gsm P l) = run (gB false) (cgProg o g) F' ω' sl :=
    cgGad_loc hβ o h g sF
  have hA : lp o (bwm sG a) = lwA o (run (gB false) (cgProg o g) F' ω' sl).v := by
    rw [← hloc']
    rfl
  have hC : lp o (bwm sG c) = lwC o (run (gB false) (cgProg o g) F' ω' sl).v := by
    rw [← hloc']
    rfl
  obtain ⟨ina, ena⟩ := hin a (by simp [MOp.supp])
  obtain ⟨inc, enc⟩ := hin c (by simp [MOp.supp])
  set sC' := step false l (.cg a c h g) 0 (piTM P ω (l, false)) (piTM P ω (l, true)) sC
  have hva : sC'.v a = (g (sC.v a) (sC.v c)).1 := by
    simp [sC', step, h]
  have hvc : sC'.v c = (g (sC.v a) (sC.v c)).2 := by
    simp [sC', step]
  have hcl : sC'.c l = (sC.v a, sC.v c) := by simp [sC', step]
  have hcne : ∀ l', l' ≠ l → sC'.c l' = sC.c l' := fun l' hl' => step_c_of_ne _ hl' _ _ _ _ _
  have hr : sC'.r = sC.r := rfl
  have near : Near3 (lwA o (run (gB false) (cgProg o g) F' ω' sl).v) (g (sC.v a) (sC.v c)).1 ∧
      Near3 (lwC o (run (gB false) (cgProg o g) F' ω' sl).v) (g (sC.v a) (sC.v c)).2 := by
    obtain ⟨ℓ₀, hgood⟩ : ∃ ℓ₀, ∀ ℓ, ℓ ≠ ℓ₀ → (∀ i, F' (ℓ, i) = 0) ∧ lwA o sl.v ℓ = sC.v a ∧
        lwC o sl.v ℓ = sC.v c := by
      by_cases hg : ∀ x, F (gsm P l x) = 0
      · by_cases la : LeadCleanM F l a
        · have ea : lwA o sl.v = cst3 (sC.v a) := ena la
          obtain ⟨ℓ₀, h₀⟩ := near3_line _ _ inc
          exact ⟨ℓ₀, fun ℓ hℓ => ⟨fun i => hg _, congrFun ea ℓ, h₀ ℓ hℓ⟩⟩
        · have ec : lwC o sl.v = cst3 (sC.v c) := enc ((of_leadM hF hl la).2 c (Ne.symm h))
          obtain ⟨ℓ₀, h₀⟩ := near3_line _ _ ina
          exact ⟨ℓ₀, fun ℓ hℓ => ⟨fun i => hg _, h₀ ℓ hℓ, congrFun ec ℓ⟩⟩
      · obtain ⟨x₀, hx₀⟩ := gad_singleM hF hl
        have ea : lwA o sl.v = cst3 (sC.v a) := ena (lead_of_gadM hF hl hg a)
        have ec : lwC o sl.v = cst3 (sC.v c) := enc (lead_of_gadM hF hl hg c)
        exact ⟨x₀.1, fun ℓ hℓ => ⟨fun i => hx₀ _ (fun he => hℓ (congrArg Prod.fst he)),
          congrFun ea ℓ, congrFun ec ℓ⟩⟩
    obtain ⟨n1, n2⟩ := cg_false_near o g F' ω' sl (sC.v a) (sC.v c) ℓ₀ hgood
    exact ⟨near3_of_maj3 n1, near3_of_maj3 n2⟩
  have exact : (∀ x, F (gsm P l x) = 0) → (∀ q', LeadCleanM F l q') →
      Exact3 (lwA o (run (gB false) (cgProg o g) F' ω' sl).v) (g (sC.v a) (sC.v c)).1 ∧
      Exact3 (lwC o (run (gB false) (cgProg o g) F' ω' sl).v) (g (sC.v a) (sC.v c)).2 := by
    intro hg hlc
    have ea : lwA o sl.v = cst3 (sC.v a) := ena (hlc a)
    have ec : lwC o sl.v = cst3 (sC.v c) := enc (hlc c)
    have hline := fun ℓ => cg_false o g F' ω' sl ℓ fun i => hg _
    refine ⟨funext fun ℓ => ?_, funext fun ℓ => ?_⟩
    · rw [(hline ℓ).1, congrFun ea ℓ, congrFun ec ℓ]
      rfl
    · rw [(hline ℓ).2.1, congrFun ea ℓ, congrFun ec ℓ]
      rfl
  refine ⟨piTM P ω (l, false), piTM P ω (l, true), ⟨fun q hq =>
    ⟨gadM_bw_of_notMem l _ _ hq sF, step_v_of_notMem _ _ hq _ _ _ _⟩,
    fun l' hl' => by rw [hr, gr]; exact hreg0 l' hl', fun q hq => ?_, fun hΦ => ⟨?_, ?_⟩⟩,
    fun _ => ⟨rfl, rfl⟩⟩
  · simp only [MOp.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · unfold cwm
      rw [hA, hva]
      exact ⟨near.1, fun hg hlc => (exact hg hlc).1⟩
    · unfold cwm
      rw [hC, hvc]
      exact ⟨near.2, fun hg hlc => (exact hg hlc).2⟩
  · funext s'
    rcases s' with ⟨k, e⟩ | ⟨l', x⟩
    · rw [show sG.c (Sum.inl (k, e)) = sF.c (Sum.inl (k, e)) from
        (gadM_rc_of_ne l o _ (fun x he => DagExRec.Site.ec_ne_gad (Lg := fun _ : L => CGL)
          k e l x he) sF).2, (hid0 hΦ).1]
      rfl
    · by_cases hll : l' = l
      · subst hll
        by_cases hx : x.2 = 12
        · obtain ⟨ℓ, i⟩ := x
          simp only at hx
          subst hx
          have hline := cg_false o g F' ω' sl ℓ fun i => hclean hΦ _
          have hcc : sG.c (gsm P l' (ℓ, 12)) =
              (run (gB false) (cgProg o g) F' ω' sl).c (ℓ, 12) := by
            rw [← hloc']
            rfl
          have hlead : ∀ q', LeadCleanM F l' q' := fun q' k _ _ e => hF _ (by simp [hΦ])
          have ea : lwA o sl.v = cst3 (sC.v a) := ena (hlead a)
          have ec : lwC o sl.v = cst3 (sC.v c) := enc (hlead c)
          change sG.c (gsm P l' (ℓ, 12)) = Λm P sC'.c (gsm P l' (ℓ, 12))
          rw [hcc, hline.2.2, congrFun ea ℓ, congrFun ec ℓ]
          change _ = sC'.c l'
          rw [hcl]
          rfl
        · change sG.c (gsm P l' x) = Λm P sC'.c (gsm P l' x)
          rw [gc x hx, (hid0 hΦ).1]
          change (if x.2 = 12 then sC.c l' else 0) = if x.2 = 12 then sC'.c l' else 0
          simp only [hx, ↓reduceIte]
      · change sG.c (gsm P l' x) = Λm P sC'.c (gsm P l' x)
        rw [show sG.c (gsm P l' x) = sF.c (gsm P l' x) from
          (gadM_rc_of_ne l o _ (fun y => gsm_ne hll x y) sF).2, (hid0 hΦ).1]
        change (if x.2 = 12 then sC.c l' else 0) = if x.2 = 12 then sC'.c l' else 0
        rw [hcne l' hll]
  · rw [gr]
    exact (hid0 hΦ).2

omit [Fintype L] in
/-- **The gadget of a classical gate of basis `true` at a good location** (X picture): fault-free
it adds a fresh random logical bit to each block (the dephasing of the encoded gate); any error
it leaves is absorbed in the tape of `C`. -/
theorem good_cgM_true (hF : ∀ s, s ∉ Φ → F s = 0) (a c : Q) {l : L}
    (h : a ≠ c) (g : Bool → Bool → Bool × Bool) (hb : β l = true) {sC : St Q L}
    {sF : St (MQ P) (MSite P)}
    (hreg0 : ∀ l', β l' = false → sC.r l' = maj3 (mRecM P l' sF.r))
    (hid0 : Φ = ∅ → sF.c = Λm P sC.c ∧ ∀ l', ∃ x, mRecM P l' sF.r = cst3 x)
    (hin : InputM o F l (.cg a c h g) sC sF) :
    ∃ w w', GadGoodM β o Φ F l (.cg a c h g) sC (step (β l) l (.cg a c h g) 0 w w' sC) sF
      (run (ftB P β o) (gadM P l (xor (β l) o) (.cg a c h g)) F ω sF) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) := by
  have hclean : Φ = ∅ → ∀ x, F (gsm P l x) = 0 := fun hΦ x => hF _ (by simp [hΦ])
  have hlead : Φ = ∅ → ∀ q', LeadCleanM F l q' := fun hΦ q' k _ _ e => hF _ (by simp [hΦ])
  have hβ : ∀ x, ftB P β o (gsm P l x) = lB true x.2 := fun x => by
    change lB (β l) x.2 = _
    rw [hb]
  rw [hb, show xor true o = !o from Bool.true_xor o]
  set sG := run (ftB P β o) (gadM P l (!o) (.cg a c h g)) F ω sF
  set sl := sF.loc (ιgm P a c l) (gsm P l)
  set F' : CGL → PF := fun x => F (gsm P l x)
  set ω' : CGL × Bool → Bool := fun x => ω (gsm P l x.1, x.2)
  have hloc' : sG.loc (ιgm P a c l) (gsm P l) = run (gB true) (cgProg (!o) g) F' ω' sl :=
    cgGad_loc hβ (!o) h g sF
  have hA : lp o (bwm sG a) = lwA o (run (gB true) (cgProg (!o) g) F' ω' sl).v := by
    rw [← hloc']
    rfl
  have hC : lp o (bwm sG c) = lwC o (run (gB true) (cgProg (!o) g) F' ω' sl).v := by
    rw [← hloc']
    rfl
  obtain ⟨gr, gc, -⟩ := gadM_cg_rc (F := F) (ω := ω) hβ (!o) h g sF
  obtain ⟨-, ena⟩ := hin a (by simp [MOp.supp])
  obtain ⟨-, enc⟩ := hin c (by simp [MOp.supp])
  have e : (∀ x, F (gsm P l x) = 0) → (∀ q', LeadCleanM F l q') →
      cwm o sG a = cst3 (sC.v a + phTm P ω l) ∧ cwm o sG c = cst3 (sC.v c + phTm3 P ω l) := by
    intro hg hlc
    have hF0 : F' = 0 := funext fun x => hg x
    have ht := cg_true o g ω' sl
    rw [← hF0] at ht
    have ea : lwA o sl.v = cst3 (sC.v a) := ena (hlc a)
    have ec : lwC o sl.v = cst3 (sC.v c) := enc (hlc c)
    unfold cwm
    rw [hA, hC, ht.1, ht.2, ea, ec]
    exact ⟨rfl, rfl⟩
  set w := maj3 (cwm o sG a) + sC.v a
  set w' := maj3 (cwm o sG c) + sC.v c
  set sC' := step true l (.cg a c h g) 0 w w' sC
  have hva : sC'.v a = maj3 (cwm o sG a) := by
    simp only [sC', step, ↓reduceIte, Function.update_apply, h, Prod.fst_zero, Prod.snd_zero,
      add_zero, w]
    exact bool_cancel _ _
  have hvc : sC'.v c = maj3 (cwm o sG c) := by
    simp only [sC', step, ↓reduceIte, Function.update_self, Prod.snd_zero, Prod.fst_zero,
      add_zero, w']
    exact bool_cancel _ _
  have hkeep := keep_rc (sC' := sC') hreg0 hid0 gr (gc rfl) rfl
    (step_c_eq _ _ _ _ _ _ _ fun _ _ _ _ _ => rfl)
  refine ⟨w, w', ⟨fun q hq =>
    ⟨gadM_bw_of_notMem l _ _ hq sF, step_v_of_notMem _ _ hq _ _ _ _⟩, hkeep.1, fun q hq => ?_,
    hkeep.2⟩, fun hΦ => ⟨?_, ?_⟩⟩
  · simp only [MOp.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hva]
      refine ⟨rfl, fun hg hlc => ?_⟩
      unfold Exact3
      rw [(e hg hlc).1, maj3_cst3]
    · rw [hvc]
      refine ⟨rfl, fun hg hlc => ?_⟩
      unfold Exact3
      rw [(e hg hlc).2, maj3_cst3]
  · change maj3 (cwm o sG a) + sC.v a = phTm P ω l
    rw [(e (hclean hΦ) (hlead hΦ)).1, maj3_cst3]
    cases sC.v a <;> cases phTm P ω l <;> rfl
  · change maj3 (cwm o sG c) + sC.v c = phTm3 P ω l
    rw [(e (hclean hΦ) (hlead hΦ)).2, maj3_cst3]
    cases sC.v c <;> cases phTm3 P ω l <;> rfl

/-- **One step of Lemma 14.5** (with Theorem 14.1 for a good exRec): the invariant is kept through
a location of `C` and its block in `FT(C)`; a good location is ideal in `C` (with the fresh bits
`w`, `w'` of its tape), a bad one gets the outputs decoded by majority from `FT(C)` as its
fault. -/
theorem inv_stepM (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × MOp Q)} {l : L}
    {op : MOp Q} (hpre : pre ++ (l, op) :: rest = P) {sC : St Q L} {sF : St (MQ P) (MSite P)}
    (hinv : InvM hP β o Φ F ((l, op) :: rest) sC sF) :
    ∃ (f : PF) (w w' : Bool), (l ∉ badM hP Φ → f = 0) ∧
      (Φ = ∅ → w = piTM P ω (l, false) ∧ w' = piTM P ω (l, true)) ∧
      InvM hP β o Φ F rest (step (β l) l op f w w' sC)
        (run (ftB P β o) (blockM P (fun l => xor (β l) o) (l, op)) F ω sF) := by
  set sG := run (ftB P β o) (gadM P l (xor (β l) o) op) F ω sF
  have hblk : run (ftB P β o) (blockM P (fun l => xor (β l) o) (l, op)) F ω sF =
      run (ftB P β o) (ecsOfM P l op.supp) F ω sG := by
    rw [blockM, run_append]
  rw [hblk]
  have hβl : ∀ x, ftB P β o (gsm P l x) = lB (β l) x.2 := fun _ => rfl
  have hreg0 := hinv.1
  have hid0 := hinv.2.2
  by_cases hl : l ∈ badM hP Φ
  · -- a bad location: `C` gets the decoded outputs as its fault
    obtain ⟨f, hf1, hf2⟩ := exists_faultM (β l) l op (piTM P ω (l, false)) (piTM P ω (l, true))
      sC (fun q => maj3 (cwm o (run (ftB P β o) (ecsOfM P l op.supp) F ω sG) q))
      (maj3 (mRecM P l sG.r))
    refine ⟨f, piTM P ω (l, false), piTM P ω (l, true), fun h => absurd hl h, fun hΦ => ?_, ?_⟩
    · subst hΦ
      have h0 : badM hP (∅ : Finset (MSite P)) = ∅ := (wir (nodup_sk hP)).bad_empty 1
      rw [h0] at hl
      exact absurd hl (Finset.notMem_empty l)
    refine finish_badM hpre hl hinv (fun q hq => ⟨gadM_bw_of_notMem l _ op hq sF,
      step_v_of_notMem _ _ hq _ _ _ _⟩) (fun l' hl' => ?_) (fun q hq _ => hf1 q hq)
    by_cases hll : l' = l
    · subst hll
      by_cases hm : ∃ q, op = .css (.meas q)
      · obtain ⟨q, hq⟩ := hm
        exact hf2 q hq hl'
      · have hnm : ∀ q, op = .css (.meas q) → β l' = true := fun q hq => absurd ⟨q, hq⟩ hm
        have hgr : sG.r = sF.r := by
          cases op with
          | css op' => exact (gadM_css_rc hβl _ op' sF).2 fun q hq => hnm q (by rw [hq])
          | cg a c h g => exact (gadM_cg_rc hβl _ h g sF).1
        rw [congrFun (step_r_eq _ _ _ _ _ _ _ hnm) l', hreg0 l' hl', hgr]
    · have hm : mRecM P l' sG.r = mRecM P l' sF.r := funext fun ℓ =>
        (gadM_rc_of_ne l _ op (fun g => gsm_ne hll _ g) sF).1
      rw [step_r_of_ne _ hll, hm]
      exact hreg0 l' hl'
  · -- a good location: `C` is ideal
    have hin : InputM o F l op sC sF := fun q hq => hinv.2.1 q l (firstUse_of_mem hq) hl
    have fin := fun {sC' : St Q L} (hg : GadGoodM β o Φ F l op sC sC' sF sG) =>
      finish_goodM (ω := ω) hF hpre hl hinv hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    cases op with
    | css op =>
      cases op with
      | prep q =>
        obtain ⟨w, w', hg, hw⟩ := good_prepM (o := o) (ω := ω) hF hl q hreg0 hid0
        exact ⟨0, w, w', fun _ => rfl, hw, fin hg⟩
      | cnot a c h =>
        obtain ⟨w, w', hg, hw⟩ := good_cnotM (o := o) (ω := ω) hF hl a c h hreg0 hid0 hin
        exact ⟨0, w, w', fun _ => rfl, hw, fin hg⟩
      | meas q =>
        obtain ⟨w, w', hg, hw⟩ := good_measM (o := o) (ω := ω) hF hl q hreg0 hid0 hin
        exact ⟨0, w, w', fun _ => rfl, hw, fin hg⟩
      | wait q =>
        obtain ⟨w, w', hg, hw⟩ := good_waitM (o := o) (ω := ω) hF hl q hreg0 hid0 hin
        exact ⟨0, w, w', fun _ => rfl, hw, fin hg⟩
    | cg a c h g =>
      rcases Bool.eq_false_or_eq_true (β l) with hb | hb
      · obtain ⟨w, w', hg, hw⟩ := good_cgM_true (o := o) (ω := ω) hF a c h g hb hreg0 hid0 hin
        exact ⟨0, w, w', fun _ => rfl, hw, fin hg⟩
      · obtain ⟨w, w', hg, hw⟩ := good_cgM_false (o := o) (ω := ω) hF hl a c h g hb hreg0 hid0
          hin
        exact ⟨0, w, w', fun _ => rfl, hw, fin hg⟩

theorem inv_initM (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (MSite P)) (F : MSite P → PF) : InvM hP β o Φ F P 0 0 := by
  have h0 : ∀ q, cwm o (0 : St (MQ P) (MSite P)) q = cst3 false := fun q => by
    unfold cwm
    rw [show bwm (0 : St (MQ P) (MSite P)) q = 0 from rfl, lp_zero]
    rfl
  refine ⟨fun _ _ => rfl, fun q j _ _ => ?_, fun _ => ⟨funext fun s => ?_, fun _ => ⟨false, rfl⟩⟩⟩
  · rw [h0]
    exact ⟨(show Exact3 (cst3 false) false from rfl).near, fun _ => rfl⟩
  · rcases s with _ | ⟨l, g⟩
    · rfl
    · change (0 : Bool × Bool) = if g.2 = 12 then 0 else 0
      rw [ite_self]

/-- **Lemma 14.5 along the circuit** (X picture): the run of `C` with faults at bad locations only
(and the tape `τ`) has the majorities of the records of the measurement gadgets of `FT(C)` as its
record; without faults the tape is `piTM ω`, the logs of `FT(C)` are determined by those of `C`
and the records of the measurement gadgets are codewords. -/
theorem sim_picM (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst) (β : L → Bool)
    (o : Bool) {Φ : Finset (MSite P)} {F : MSite P → PF} (hF : ∀ s, s ∉ Φ → F s = 0)
    (ω : MSite P × Bool → Bool) :
    ∃ (G : L → PF) (τ : L × Bool → Bool), (∀ l, l ∉ badM hP Φ → G l = 0) ∧
      (∀ l, β l = false → (run β P G τ 0).r l = maj3 (mRecM P l
        (run (ftB P β o) (ftProgM P fun l => xor (β l) o) F ω 0).r)) ∧
      (Φ = ∅ → G = 0 ∧ τ = piTM P ω ∧
        (run (ftB P β o) (ftProgM P fun l => xor (β l) o) F ω 0).c =
          Λm P (run β P 0 (piTM P ω) 0).c ∧
        ∀ l, ∃ x, mRecM P l (run (ftB P β o) (ftProgM P fun l => xor (β l) o) F ω 0).r =
          cst3 x) := by
  obtain ⟨G, τ, hG, hinv, hid⟩ := exists_run_genM hP β (blockM P fun l => xor (β l) o)
    (ftB P β o) F ω (InvM hP β o Φ F) (badM hP Φ) (piTM P ω) (Φ = ∅)
    (fun hpre hinv => inv_stepM hF hpre hinv) P [] rfl 0 0 (inv_initM hP β o Φ F)
  refine ⟨G, τ, hG, hinv.1, fun hΦ => ?_⟩
  have hbad : badM hP Φ = ∅ := by
    subst hΦ
    exact (wir (nodup_sk hP)).bad_empty 1
  have hG0 : G = 0 := funext fun l => hG l (by rw [hbad]; exact Finset.notMem_empty l)
  have hτ : τ = piTM P ω := by
    funext x
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp (hc x.1)
    obtain ⟨h1, h2⟩ := hid hΦ y hy
    rw [hyx] at h1 h2
    obtain ⟨l, b⟩ := x
    cases b
    · exact h1
    · exact h2
  obtain ⟨hcc, hv⟩ := hinv.2.2 hΦ
  subst hG0 hτ
  exact ⟨rfl, rfl, hcc, hv⟩

end Sim

/-! ### Both pictures, then the circuit -/

section Circ

variable {Out : Type}

theorem lB_four (b : Bool) : lB b 4 = b := by
  cases b <;> rfl

/-- The three records of a measurement gadget of `FT(C)`, picture by picture. -/
theorem mRecM_record (o : Bool) (C : Circuit Out) (F : (ftM o C).L → Fault)
    (ω : (ftM o C).L × Bool → Bool) (l : C.L) :
    mRecM C.prog l ((ftM o C).record F ω) =
      if C.basis l then mRecM C.prog l ((ftM o C).zRun F ω).r
      else mRecM C.prog l ((ftM o C).xRun F ω).r := by
  funext ℓ
  have hb : (ftM o C).basis (gsm C.prog l (ℓ, 4)) = C.basis l := lB_four _
  simp only [mRecM, Circuit.record, hb]
  split_ifs <;> rfl

theorem ftM_xRun (o : Bool) (C : Circuit Out) (F : (ftM o C).L → Fault)
    (ω : (ftM o C).L × Bool → Bool) : (ftM o C).xRun F ω = run (ftB C.prog C.basis o)
      (ftProgM C.prog fun l => xor (C.basis l) o) (fun s => (F s).1) ω 0 := rfl

/-- **The Z picture of `FT(C)` is the X picture of the dual orientation.** -/
theorem ftM_zRun (o : Bool) (C : Circuit Out) (F : (ftM o C).L → Fault)
    (ω : (ftM o C).L × Bool → Bool) : (ftM o C).zRun F ω =
      run (ftB C.prog (fun l => !C.basis l) (!o))
        (ftProgM C.prog fun l => xor (!C.basis l) (!o)) (fun s => (F s).2) ω 0 := by
  have hdual : (fun s => !(ftM o C).basis s) = ftB C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (ftB_dual C.prog C.basis o s).symm
  rw [Circuit.zRun, hdual, ftProgM_dual]
  rfl

/-- **Lemma 14.5 for a circuit of the class, both pictures**: for faults `F` of `FT(C)`
confined to `Φ` and a tape `ω`, the majorities of the records of the measurement gadgets of
`FT(C)` are the record of `C` with faults `G` at the bad locations and some tape `τ`; without
faults `G = 0`, `τ = piTM ω` and the records of the measurement gadgets are codewords. -/
theorem rec_simM (o : Bool) (C : Circuit Out) {Φ : Finset (ftM o C).L}
    {F : (ftM o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) (ω : (ftM o C).L × Bool → Bool) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badM C.nodup Φ → G l = 0) ∧ ∃ τ : C.L × Bool → Bool,
      (fun l => maj3 (mRecM C.prog l ((ftM o C).record F ω))) = C.record G τ ∧
      (Φ = ∅ → G = 0 ∧ τ = piTM C.prog ω ∧
        ∀ l, ∃ x, mRecM C.prog l ((ftM o C).record F ω) = cst3 x) := by
  obtain ⟨Gx, τx, hGx, ex, idx⟩ := sim_picM C.nodup C.complete C.basis o (Φ := Φ)
    (F := fun s => (F s).1) (fun s hs => by rw [hF s hs]; rfl) ω
  obtain ⟨Gz, τz, hGz, ez, idz⟩ := sim_picM C.nodup C.complete (fun l => !C.basis l) (!o)
    (Φ := Φ) (F := fun s => (F s).2) (fun s hs => by rw [hF s hs]; rfl) ω
  refine ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [hGx l hl, hGz l hl]; rfl,
    fun x => if C.basis x.1 then τx x else τz x, ?_, fun hΦ => ?_⟩
  · funext l
    rw [mRecM_record, ftM_xRun, ftM_zRun]
    simp only [Circuit.record, Circuit.xRun, Circuit.zRun]
    split_ifs with hb
    · rw [← ez l (by simp [hb])]
      congr 1
      refine run_congr_tape (fun x _ hx' => ?_) 0
      have : C.basis x.1 = false := by simpa using hx'
      simp [this]
    · rw [← ex l (by simpa using hb)]
      congr 1
      refine run_congr_tape (fun x _ hx' => ?_) 0
      simp [hx']
  · obtain ⟨gx, tx, -, vx⟩ := idx hΦ
    obtain ⟨gz, tz, -, vz⟩ := idz hΦ
    refine ⟨funext fun l => ?_, funext fun x => ?_, fun l => ?_⟩
    · rw [gx, gz]
      rfl
    · rw [tx, tz]
      split_ifs <;> rfl
    · rw [mRecM_record, ftM_xRun, ftM_zRun]
      split_ifs
      · exact vz l
      · exact vx l

/-- **Measurement-free `FT(C)` has deterministic classical inputs when `C` has**: without
faults the logs of `FT(C)` are determined by those of `C` (`Λm`), the EC logs being `(0, 0)` on
codewords (`MFQ.ecM_c`). -/
theorem detIn_ftM (o : Bool) (C : Circuit Out) (hD : C.DetIn) : (ftM o C).DetIn := by
  have pic : ∀ (β : C.L → Bool) (o : Bool),
      (∀ τ : C.L × Bool → Bool, (run β C.prog 0 τ 0).c = (run β C.prog 0 0 0).c) →
      ∀ ω, (run (ftB C.prog β o) (ftProgM C.prog fun l => xor (β l) o) 0 ω 0).c =
        (run (ftB C.prog β o) (ftProgM C.prog fun l => xor (β l) o) 0 0 0).c := by
    intro β o h ω
    obtain ⟨G1, τ1, -, -, h1⟩ := sim_picM C.nodup C.complete β o (Φ := ∅)
      (F := (0 : MSite C.prog → PF)) (fun _ _ => rfl) ω
    obtain ⟨G0, τ0, -, -, h0⟩ := sim_picM C.nodup C.complete β o (Φ := ∅)
      (F := (0 : MSite C.prog → PF)) (fun _ _ => rfl) 0
    rw [(h1 rfl).2.2.1, (h0 rfl).2.2.1, h, h (piTM C.prog 0)]
  intro ω
  refine ⟨pic C.basis o (fun τ => (hD τ).1) ω, ?_⟩
  have hdual : (fun s => !(ftM o C).basis s) = ftB C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (ftB_dual C.prog C.basis o s).symm
  change (run (fun s => !(ftM o C).basis s) (ftProgM C.prog fun l => xor (C.basis l) o) 0 ω
    0).c = (run (fun s => !(ftM o C).basis s) (ftProgM C.prog fun l => xor (C.basis l) o) 0 0
    0).c
  rw [hdual, ← ftProgM_dual]
  exact pic (fun l => !C.basis l) (!o) (fun τ => (hD τ).2) ω

theorem piTM_add {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × MOp Q))
    (ω ω' : MSite P × Bool → Bool) : piTM P (ω + ω') = piTM P ω + piTM P ω' := by
  funext x
  obtain ⟨l, b⟩ := x
  cases b <;> simp only [piTM, phTm, phTm3, Pi.add_apply, Bool.false_eq_true, ↓reduceIte] <;>
    abel

end Circ

/-! ### The coupling of the tapes and the level reduction -/

section Circ2

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

variable (P : List (L × MOp Q)) in
/-- **The coupling of the tapes** as an additive map from the tape of `FT(C)` onto that of `C`:
the fresh logical bits of the gadgets. -/
def piHomM : (MSite P × Bool → Bool) →+ (L × Bool → Bool) where
  toFun := piTM P
  map_zero' := by
    funext x
    obtain ⟨l, b⟩ := x
    cases b <;> rfl
  map_add' := piTM_add P

/-- A preimage of a tape of `C` under `piHomM`. -/
def piPre (P : List (L × MOp Q)) (τ : L × Bool → Bool) : MSite P × Bool → Bool
  | (Sum.inr ⟨l, g⟩, false) =>
    if (g : CGL) = ((0 : Fin 3), (0 : Fin 15)) then τ (l, false)
    else if (g : CGL) = ((0 : Fin 3), (3 : Fin 15)) then τ (l, true) else false
  | _ => false

theorem piHomM_surjective (P : List (L × MOp Q)) : Function.Surjective (piHomM P) := by
  intro τ
  refine ⟨piPre P τ, funext fun x => ?_⟩
  obtain ⟨l, b⟩ := x
  cases b <;> simp [piHomM, piTM, phTm, phTm3, piPre, gsm, DagExRec.Site.gad] <;>
    cases τ _ <;> rfl

end Circ2

section Circ3

variable {Out : Type}

/-- **Lemma 14.5 and the frame decomposition for measurement-free circuits** (Gottesman,
Section 15.3.1 with Lemma 14.5): if the classical gates of `C` have deterministic inputs, then
for every fault path `Φ` of `FT(C)` and faults `F` confined to it there are faults `G` of `C`
confined to the bad locations (Procedure 14.1, Definition 14.4, `t = 1`) and a tape shift `h`
such that for every tape `ω` of `FT(C)` the outcome of `FT(C)` is the outcome of `C` with the
faults `G` and the tape `piHomM ω + h`. The nonlinear classical gates are handled by
`MFQ.Circuit.record_shift` at both levels. -/
theorem exists_simM (o : Bool) (C : Circuit Out) (hD : C.DetIn) {Φ : Finset (ftM o C).L}
    {F : (ftM o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badM C.nodup Φ → G l = 0) ∧ ∃ h : C.L × Bool → Bool,
      ∀ ω, (ftM o C).outcome F ω = C.outcome G (piHomM C.prog ω + h) := by
  obtain ⟨G, hG, h, hrec, -⟩ := rec_simM o C hF 0
  refine ⟨G, hG, h, fun ω => ?_⟩
  obtain ⟨G1, -, τ1, hrec1, hid1⟩ := rec_simM o C (Φ := ∅) (F := 0) (fun _ _ => rfl) ω
  obtain ⟨G0, -, τ0, hrec0, hid0⟩ := rec_simM o C (Φ := ∅) (F := 0) (fun _ _ => rfl) 0
  obtain ⟨g1, t1, v1⟩ := hid1 rfl
  obtain ⟨g0, t0, v0⟩ := hid0 rfl
  have hsh := (ftM o C).record_shift (detIn_ftM o C hD) F ω 0
  rw [add_zero] at hsh
  have hdec : ∀ r₁ r₂ : (ftM o C).L → Bool, (∀ l, ∃ x, mRecM C.prog l r₂ = cst3 x) →
      (fun l => maj3 (mRecM C.prog l (r₁ + r₂))) =
        (fun l => maj3 (mRecM C.prog l r₁)) + fun l => maj3 (mRecM C.prog l r₂) := by
    intro r₁ r₂ hv
    funext l
    obtain ⟨x, hx⟩ := hv l
    have e : mRecM C.prog l (r₁ + r₂) = mRecM C.prog l r₁ + mRecM C.prog l r₂ := rfl
    simp only [Pi.add_apply, e, hx, maj3_add_cst3, maj3_cst3]
  change C.readout (fun l => maj3 (mRecM C.prog l ((ftM o C).record F ω))) =
    C.readout (C.record G (piHomM C.prog ω + h))
  congr 1
  rw [hsh, hdec _ _ v0, hdec _ _ v1, hrec, hrec1, hrec0, g1, g0, t1, t0,
    C.record_shift hD G (piHomM C.prog ω) h]
  have hz : piTM C.prog (0 : (ftM o C).L × Bool → Bool) = 0 := (piHomM C.prog).map_zero
  rw [hz]
  rfl

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for measurement-free circuits** (Gottesman, Section 15.3.1 with
Lemma 14.5 and Theorem 14.6, `t = 1`): for a circuit of the class whose classical gates have
deterministic inputs, its measurement-free Bacon–Shor simulation `FT(C)` and `C` form a
`LevelReduction`; the bad locations are those of Procedure 14.1 and the malignant sets of a
location the pairs of locations of its exRec. -/
noncomputable def levelReductionM (o : Bool) (C : Circuit Out) (hD : C.DetIn) :
    LevelReduction (noisy (ftM o C)) (noisy C) where
  bad Φ := badM C.nodup Φ
  malignant j :=
    ((wir (nodup_sk C.nodup)).exRec (Le := ELm) (Lg := fun _ => CGL) j fun _ => false).powersetCard
      2
  sim {Φ} F := by
    obtain ⟨G, hG, h, hout⟩ := exists_simM o C hD (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((ftM o C).outcome F.val)
    have e : (ftM o C).outcome F.val = fun ω : MSite C.prog × Bool → Bool =>
        C.outcome G (piHomM C.prog ω + h) := funext hout
    rw [e]
    exact (lawOf_comp_add (piHomM C.prog) (piHomM_surjective C.prog) h (C.outcome G)).symm
  exists_disjoint_witness Φ := (wir (nodup_sk C.nodup)).exists_disjoint_witness_full (t := 1) Φ

/-- Without faults, `FT(C)` has the ideal outcome distribution of `C`. -/
theorem ideal_ftM (o : Bool) (C : Circuit Out) (hD : C.DetIn) :
    (noisy (ftM o C)).ideal = (noisy C).ideal := by
  obtain ⟨G, hG, h, hout⟩ := exists_simM o C hD (Φ := ∅) (F := 0) fun _ _ => rfl
  have hbad : badM C.nodup (∅ : Finset (ftM o C).L) = ∅ := (wir (nodup_sk C.nodup)).bad_empty 1
  have hG0 : G = 0 := funext fun l => hG l (by rw [hbad]; exact Finset.notMem_empty l)
  change lawOf ((ftM o C).outcome 0) = lawOf (C.outcome 0)
  have e : (ftM o C).outcome 0 = fun ω : MSite C.prog × Bool → Bool =>
      C.outcome G (piHomM C.prog ω + h) := funext hout
  rw [e, ← hG0]
  exact lawOf_comp_add (piHomM C.prog) (piHomM_surjective C.prog) h (C.outcome G)

end Circ3

/-! ### The tower and the threshold theorem -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The concatenated measurement-free Bacon–Shor tower** (Gottesman, Definition 14.9 and
Section 15.3.1): `C_0 = C` and `C_{k+1} = FT(C_k)`. Every level is a circuit of the class (CSS
locations and dephased classical gates) without any measurement before the final readout of the
measurements of `C`. -/
noncomputable def towerM (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => ftM false (towerM C k)

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem towerM_zero (C : Circuit Out) : towerM C 0 = C := rfl

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem towerM_succ (C : Circuit Out) (k : ℕ) : towerM C (k + 1) = ftM false (towerM C k) :=
  rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **Every level of the tower has deterministic classical inputs** if `C` has. -/
theorem detIn_towerM {C : Circuit Out} (hD : C.DetIn) : ∀ k, (towerM C k).DetIn
  | 0 => hD
  | k + 1 => detIn_ftM false _ (detIn_towerM hD k)

/-- The threshold `p_th = 1 / C(A, 2)` of the tower, `A = 4 · 192 + 45 = 813` (eq. (14.50),
`t = 1`). -/
noncomputable abbrev towerThresholdM : ℝ :=
  thresholdRate ((813 : ℕ).choose 2) 1

theorem towerThresholdM_eq : towerThresholdM = 1 / 330078 := by
  rw [towerThresholdM, thresholdRate]
  norm_num [Nat.choose_two_right]

/-- Every level of the tower computes, without faults, the ideal outcome distribution of the
original circuit. -/
theorem noisy_towerM_ideal {C : Circuit Out} (hD : C.DetIn) (l : ℕ) :
    (noisy (towerM C l)).ideal = (noisy C).ideal := by
  induction l with
  | zero => rfl
  | succ l ih => rw [towerM_succ, ideal_ftM _ _ (detIn_towerM hD l), ih]

omit [DecidableEq Out] [Fintype Out] in
/-- **The overhead of the tower**: the level `l` has at most `429 ^ l` times as many locations as
the original circuit. -/
theorem card_towerM_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (towerM C l).L ≤ 429 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (towerM C k).L) (fun k => card_ftM_le false (towerM C k)) l

variable {I : Type} [Fintype I]

/-- **The threshold theorem for measurement-free circuits, unconditionally** (Gottesman,
Section 15.3.1, Theorems 14.7 and 10.4 with eqs. (14.49), (14.50), (14.57), `t = 1`). Let `C` be
a circuit of CSS locations and dephased classical gates whose classical gates have deterministic
inputs, with `T` locations, and `0 ≤ p ≤ p_th = 1 / C(813, 2) = 1 / 330078`. Under every
adversarial local stochastic noise of rate at most `p` (Pauli faults) on the level `l`
measurement-free Bacon–Shor simulation of `C`, the outcome distribution is within
`T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal outcome distribution of `C`. -/
theorem towerM_statDist_le {C : Circuit Out} (hD : C.DetIn) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThresholdM) (l : ℕ) (ν : AdvNoise (noisy (towerM C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThresholdM * (p / towerThresholdM) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (towerM C k).L) (A := 813)
    (fun k => noisy (towerM C k)) (fun k => levelReductionM false (towerM C k) (detIn_towerM hD k))
    one_ne_zero (by norm_num)
    (fun k j => (wir (nodup_sk (towerM C k).nodup)).exRec (Le := ELm) (Lg := fun _ => CGL) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRecM_le (towerM C k) j _) hp0 hp l ν hν

/-- **Theorem 10.4 for measurement-free circuits**: every physical rate below
`p_th = 1 / 330078` is tolerated by the measurement-free tower. -/
theorem towerM_toleratesRate {C : Circuit Out} (hD : C.DetIn) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < towerThresholdM) :
    ToleratesRate (Loc := fun k => (towerM C k).L) I (fun k => noisy (towerM C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (towerM C k).L) (A := 813)
    (fun k => noisy (towerM C k)) (fun k => levelReductionM false (towerM C k) (detIn_towerM hD k))
    one_ne_zero (by norm_num)
    (fun k j => (wir (nodup_sk (towerM C k).nodup)).exRec (Le := ELm) (Lg := fun _ => CGL) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRecM_le (towerM C k) j _) hp0 hp

/-- **The threshold theorem with the numbers**: for `p ≤ 1 / 330078` the level `l`
measurement-free simulation of `C` is within `T * (1 / 330078) * (330078 p) ^ (2 ^ l)` of the
ideal outcome distribution of `C`. -/
theorem towerM_statDist_le' {C : Circuit Out} (hD : C.DetIn) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 330078) (l : ℕ) (ν : AdvNoise (noisy (towerM C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 330078 * (330078 * p) ^ (2 ^ l)) := by
  have h := towerM_statDist_le hD hp0 (towerThresholdM_eq ▸ hp) l ν hν
  rw [towerThresholdM_eq] at h
  convert h using 4
  ring

/-- **CSS circuits under the measurement-free tower**: every CSS circuit of
`FTQCLean.FT.Tower.PauliCircuit` (no classical gate) is simulated by the measurement-free tower
with the bound of `towerM_statDist_le'`, relative to its own ideal outcome distribution. -/
theorem towerM_ofCSS {C : CSSTower.Circuit Out} {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 330078)
    (l : ℕ) (ν : AdvNoise (noisy (towerM (Circuit.ofCSS C) l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (CSSTower.noisy C).ideal ≤
      Fintype.card C.L * (1 / 330078 * (330078 * p) ^ (2 ^ l)) := by
  have h := towerM_statDist_le' (Circuit.detIn_ofCSS C) hp0 hp l ν hν
  rwa [Circuit.noisy_ofCSS_ideal] at h

/-- **The Bell circuit under the measurement-free tower**: for `p ≤ 1 / 330078` the level `l`
measurement-free simulation of the Bell circuit outputs `(0, 0)` and `(1, 1)` with probability
`1 / 2` each, up to `5 * (1 / 330078) * (330078 p) ^ (2 ^ l)`. -/
theorem bell_towerM {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 330078) (l : ℕ)
    (ν : AdvNoise (noisy (towerM (Circuit.ofCSS CSSTower.bell) l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤
      5 * (1 / 330078 * (330078 * p) ^ (2 ^ l)) := by
  have h := towerM_ofCSS hp0 hp l ν hν
  rwa [CSSTower.bell_ideal, show Fintype.card CSSTower.bell.L = 5 from rfl, Nat.cast_ofNat]
    at h

end Tower

/-! ### A circuit with classical gates under the tower -/

section Example

/-- The classical gate `(x, y) ↦ (¬x, y)`. -/
def gNotM : Bool → Bool → Bool × Bool := fun x y => (!x, y)

/-- The classical gate `(x, y) ↦ (x, x xor y)` (a classical `CNOT`). -/
def gXorM : Bool → Bool → Bool × Bool := fun x y => (x, xor x y)

/-- **A circuit with two dephased classical gates**: prepare two qubits in `|0⟩`, apply a
classical `NOT` to the first and a classical `CNOT` from the first to the second (both as
dephased classical gates of the class), and measure both in the `Z` basis. Its classical gates
act on deterministic values. -/
abbrev clsC : Circuit (Bool × Bool) where
  Q := Fin 2
  L := Fin 6
  prog := [(0, .css (.prep 0)), (1, .css (.prep 1)), (2, .cg 0 1 (by decide) gNotM),
    (3, .cg 0 1 (by decide) gXorM), (4, .css (.meas 0)), (5, .css (.meas 1))]
  nodup := by decide
  complete := by decide
  basis _ := false
  readout r := (r 4, r 5)

theorem clsC_detIn : clsC.DetIn := fun ω => by
  refine ⟨congrArg St.c (run_congr_tape (fun x _ hx => absurd hx (by simp)) 0), ?_⟩
  rw [run_c_eq (fun x _ _ _ _ _ _ => rfl), run_c_eq (fun x _ _ _ _ _ _ => rfl)]

theorem clsC_outcome (ω : Fin 6 × Bool → Bool) : clsC.outcome 0 ω = (true, true) := by
  have h : clsC.xRun 0 ω = clsC.xRun 0 0 := run_congr_tape (fun x _ hx => absurd hx (by simp)) 0
  change (clsC.record 0 ω 4, clsC.record 0 ω 5) = _
  simp only [Circuit.record, Bool.false_eq_true, ↓reduceIte, h]
  rfl

theorem clsC_ideal : (noisy clsC).ideal = fun x => if x = (true, true) then 1 else 0 := by
  rw [noisy_ideal]
  funext x
  unfold lawOf
  simp only [clsC_outcome]
  split_ifs with hx
  · subst hx
    norm_num
  · have : ¬(true, true) = x := fun h => hx h.symm
    simp [this]

/-- **A circuit with classical gates under the measurement-free tower**: for `p ≤ 1 / 330078`
the level `l` measurement-free Bacon–Shor simulation of `clsC` outputs `(1, 1)` up to
`6 * (1 / 330078) * (330078 p) ^ (2 ^ l)` in statistical distance, under every adversarial local
stochastic noise of rate `p`. -/
theorem clsC_towerM {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 330078) (l : ℕ)
    (ν : AdvNoise (noisy (towerM clsC l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x = (true, true) then 1 else 0) ≤
      6 * (1 / 330078 * (330078 * p) ^ (2 ^ l)) := by
  have h := towerM_statDist_le' clsC_detIn hp0 hp l ν hν
  rwa [clsC_ideal, show Fintype.card clsC.L = 6 from rfl, Nat.cast_ofNat] at h

end Example

end MFQ
