/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SteaneGadgets

/-!
# An unconditional concatenated threshold theorem for CSS circuits and the Steane code

This file proves the threshold theorem with every level of the tower supplied, for the CSS
circuits of `FTQCLean.FT.Tower.PauliCircuit` (preparations of `|0⟩` and `|+⟩`, `CNOT`s, waits,
non-destructive `Z` and `X` measurements, a classical readout) under Pauli faults, simulated by the
7-qubit Steane code (`FTQCLean.FT.Tower.Steane`, `t = 1`).

The proof follows Gottesman's Section 14.3 picture by picture: the Z picture of `FT(C)` is the X
picture of `FT` of the dual circuit (with the halves of the EC gadgets swapped), so everything is
proved in the X picture for every circuit and both orders of the halves.

## What is proved

* **Lemma 14.5 in the X picture** (`CSSTower.exists_run_x`, with the step `CSSTower.inv_step`
  and the gadget phases `CSSTower.good_prep`, `CSSTower.good_cnot`, `CSSTower.good_meas`,
  `CSSTower.good_wait`): for every fault path `Φ` of `FT(C)`,
  every choice of Pauli faults confined to `Φ` and every random tape of `FT(C)`, there are faults
  of `C` at the bad locations (Procedure 14.1, Definition 14.4, `t = 1`) and a tape of `C` such
  that the decoded record of `FT(C)` is the record of `C`. The invariant (`CSSTower.Inv`) says
  that on every wire entering a good location the data block, corrected by the tracked frame, is
  a codeword of the value carried by `C` up to one error, and exactly a codeword when the leading
  EC gadget of that location is fault-free; the gadget properties used are those of
  `FTQCLean.FT.Tower.SteaneGadgets`.
* **The frame decomposition** (`CSSTower.track_add`, `CSSTower.sim_pic`, `CSSTower.exists_sim`):
  the decoder is additive along valid ideal records, so that the outcome of `FT(C)` is that of `C`
  with the faults of the bad locations and the tape `π ω' + h`, with `π` a fixed surjective
  additive map of tapes (`CSSTower.piHom`) and `h` depending on the faults only. The fresh
  logical randomness of a preparation is absorbed into `h` (the adversary chooses the faults, not
  as functions of the tape).
* **Level reduction** (`CSSTower.levelReduction`): `FT(C)` and `C` form a `LevelReduction` with
  malignant sets the pairs of locations of an exRec (exRecs of at most `A = 810` locations,
  `CSSTower.card_exRec_le`).
* **Theorems 14.7 and 10.4 without per-level hypotheses** (`CSSTower.tower_statDist_le`,
  `CSSTower.tower_toleratesRate`): below `p_th = 1 / C(810, 2) = 1 / 327645`, the outcome
  distribution of the level `l` simulation of `C` is within `T * p_th * (p / p_th) ^ (2 ^ l)` of
  the ideal outcome distribution of `C` (a distribution: the ideal outcomes are random in general,
  `CSSTower.bell_ideal`, `CSSTower.bell_tower`); every level computes the ideal outcome
  distribution of `C` without faults (`CSSTower.noisy_tower_ideal`) and has at most `450 ^ l`
  times its locations (`CSSTower.card_tower_le`).

## Restrictions (explicit)

* **CSS circuits without Hadamard, `S` or non-Clifford gates.** The circuit class has `|0⟩`/`|+⟩`
  preparations, `CNOT`s, waits and non-destructive `Z`/`X` measurements, so that the `X` and `Z`
  frames decouple. Hadamard and `S` are not covered (the Steane code has them transversally, but
  their gadgets would mix the pictures).
* **The phase-space semantics.** The semantics of the class is the two-bit (CSS phase-space)
  sampling model of `FTQCLean.FT.Tower.PauliCircuit`, taken as the definition; it reproduces the
  quantum statistics of these circuits but this is not derived from the Hilbert-space model here.
* **Pauli faults, chosen by the adversary but not as functions of the random tape.** A realization
  fixes an arbitrary Pauli operator (and record flip) at every location of its fault path, chosen
  by the hidden variable of the adversarial local stochastic noise (Definition 14.1); faults that
  depend on the random measurement outcomes are not covered.
* **Classical processing is noiseless and free**: the decoder (syndromes, the Pauli frame of the
  corrections, which are tracked and not applied) is part of the readout, as in Gottesman's model.
* **`t = 1`** (the Steane code), with deterministic verified ancillas (three encoders and two
  comparisons, no post-selection).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definition 10.6, Sections 12.3, 13.1.2, 14.3–14.5, Lemma 14.5,
Procedure 14.1, Theorems 14.6 and 14.7, eqs. (14.49), (14.50), (14.57).
-/

open Finset

namespace CSSTower

/-! ### The EC gadget in the X picture -/

section EC

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The word of the data block `q` in a state of `FT(C)`. -/
def bw (s : PSt (FQ P) (Site P)) (q : Q) : W7 :=
  fun i => s.v (Sum.inl q, i)

variable (P) in
/-- The half `h` of the EC gadget of `k`. -/
abbrev halfProg (k : Lnk P) (h : Bool) : List (Site P × Op (FQ P)) :=
  hList (Sum.inl k.val.2) (eb k h) (eb_injective k h) (fun c he => by simp [eb] at he) (es P k h)

theorem ecProg_eq (k : Lnk P) : ecProg P k = halfProg P k false ++ halfProg P k true := rfl

theorem es_injective (k : Lnk P) (h : Bool) : Function.Injective (es P k h) := fun g g' he => by
  simpa [es, DagExRec.Site.ec] using he

theorem p0est_of_exact' {ρ : Fin 2 → W7} (h : Exact (ρ 0) 0) : p0est ρ = 0 := by
  unfold p0est
  split_ifs
  · exact ldr_of_exact h
  · rfl

/-- The records of the half `h` of the EC gadget of `k` are valid (those of an ideal run). -/
def ValidHalf (o : Bool) (k : Lnk P) (r : Site P → Bool) (h : Bool) : Prop :=
  if o + h then Exact (pRec (es P k h) r 0) 0 ∧ Exact (pRec (es P k h) r 1) 0
  else syn (hRec (es P k h) r) = 0

variable {β : L → Bool} {o : Bool} {F : Site P → PF} {ω : Site P → Bool}

/-- **A half of the EC gadget in the X picture**, with the tracker: the syndrome half (`t = false`)
corrects the frame by the syndrome of its record, the adding half (`t = true`) adds the estimated
frame of its `|0̄⟩`. Without fault the decoded value is kept (and a syndrome half outputs a
codeword); with one fault a codeword stays within one error of its value. -/
theorem half_x (k : Lnk P) (h : Bool) (s : PSt (FQ P) (Site P)) (tr : TrSt Q L)
    (r' : Site P → Bool)
    (hr : ∀ g, r' (es P k h g) = (run (ftBasis P β o) (halfProg P k h) F ω s).r (es P k h g)) :
    (∀ q', q' ≠ k.val.2 → bw (run (ftBasis P β o) (halfProg P k h) F ω s) q' = bw s q') ∧
    (∀ q', q' ≠ k.val.2 → (trHalf P (o + h) k h r' tr).est q' = tr.est q') ∧
    (trHalf P (o + h) k h r' tr).reg = tr.reg ∧
    (∀ l', (∀ g, l' ≠ es P k h g) →
      (run (ftBasis P β o) (halfProg P k h) F ω s).r l' = s.r l') ∧
    (Clean F (es P k h) →
      dec (bw (run (ftBasis P β o) (halfProg P k h) F ω s) k.val.2 +
          (trHalf P (o + h) k h r' tr).est k.val.2) = dec (bw s k.val.2 + tr.est k.val.2) ∧
      (∀ b, Exact (bw s k.val.2 + tr.est k.val.2) b →
        Exact (bw (run (ftBasis P β o) (halfProg P k h) F ω s) k.val.2 +
          (trHalf P (o + h) k h r' tr).est k.val.2) b) ∧
      (o + h = false → Exact (bw (run (ftBasis P β o) (halfProg P k h) F ω s) k.val.2 +
          (trHalf P (o + h) k h r' tr).est k.val.2) (dec (bw s k.val.2 + tr.est k.val.2))) ∧
      (tr.est k.val.2 = 0 → (∃ b, Exact (bw s k.val.2) b) →
        (trHalf P (o + h) k h r' tr).est k.val.2 = 0 ∧ ValidHalf o k r' h)) ∧
    (Single F (es P k h) → ∀ b, Exact (bw s k.val.2 + tr.est k.val.2) b →
      Near (bw (run (ftBasis P β o) (halfProg P k h) F ω s) k.val.2 +
        (trHalf P (o + h) k h r' tr).est k.val.2) b) := by
  have hd : ∀ c, (Sum.inl k.val.2 : BN Q L (Lnk P)) ≠ eb k h c := fun c he => by simp [eb] at he
  have hloc : ∀ q', q' ≠ k.val.2 → bw (run (ftBasis P β o) (halfProg P k h) F ω s) q' = bw s q' :=
    by
    intro q' hq
    have hβ : ∀ g, ftBasis P β o (es P k h g) = hBasis (o + h + 1) (o + h) g := fun g => rfl
    obtain ⟨-, -, -, h4, -⟩ := run_hList (F := F) (ω := ω) (o + h + 1) (o + h) _ _
      (eb_injective k h) hd _ (es_injective k h) hβ s
    funext i
    exact h4 _ (by simpa using hq) fun c he => by simp [eb] at he
  have hrl : ∀ l', (∀ g, l' ≠ es P k h g) →
      (run (ftBasis P β o) (halfProg P k h) F ω s).r l' = s.r l' := by
    intro l' hl
    have hβ : ∀ g, ftBasis P β o (es P k h g) = hBasis (o + h + 1) (o + h) g := fun g => rfl
    obtain ⟨-, -, -, -, h5⟩ := run_hList (F := F) (ω := ω) (o + h + 1) (o + h) _ _
      (eb_injective k h) hd _ (es_injective k h) hβ s
    exact h5 l' hl
  have hrec : hRec (es P k h) r' = hRec (es P k h) (run (ftBasis P β o) (halfProg P k h) F ω s).r :=
    funext fun i => hr _
  have hpr : pRec (es P k h) r' = pRec (es P k h) (run (ftBasis P β o) (halfProg P k h) F ω s).r :=
    funext fun j => funext fun i => hr _
  cases ht : o + h
  · -- the syndrome half
    have hβ : ∀ g, ftBasis P β o (es P k h g) = hBasis true false g := fun g => by
      change hBasis (o + h + 1) (o + h) g = _
      rw [ht]
      rfl
    obtain ⟨hc, hs⟩ := half_rec (F := F) (ω := ω) _ _ (eb_injective k h) hd _ (es_injective k h)
      hβ s (tr.est k.val.2)
    simp only [trHalf, Bool.false_eq_true, ↓reduceIte, Function.update_self]
    refine ⟨hloc, fun q' hq => by simp [hq], trivial, hrl, fun hcl => ?_, fun hsg b hv => ?_⟩
    · obtain ⟨h1, h2⟩ := hc hcl
      rw [hrec]
      refine ⟨(dec_of_syn h1.1).trans h1.2, fun b hv => ?_, fun _ => h1, fun he hex => ?_⟩
      · rw [← (dec_of_syn hv.1).trans hv.2]
        exact h1
      · obtain ⟨b, hb⟩ := hex
        have hsyn : syn (hRec (es P k h) (run (ftBasis P β o) (halfProg P k h) F ω s).r) = 0 := by
          rw [h2]
          exact hb.1
        refine ⟨by rw [he, add_zero, hsyn, corr_zero, add_zero], ?_⟩
        simp only [ValidHalf, ht, Bool.false_eq_true, ↓reduceIte, hrec, hsyn]
    · rw [hrec]
      exact hs hsg b hv
  · -- the adding half
    have hβ : ∀ g, ftBasis P β o (es P k h g) = hBasis false true g := fun g => by
      change hBasis (o + h + 1) (o + h) g = _
      rw [ht]
      rfl
    obtain ⟨hc, hs⟩ := half_add (F := F) (ω := ω) _ _ (eb_injective k h) hd _ (es_injective k h)
      hβ s (tr.est k.val.2)
    simp only [trHalf, ↓reduceIte, Function.update_self]
    refine ⟨hloc, fun q' hq => by simp [hq], trivial, hrl, fun hcl => ?_, fun hsg b hv => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hc hcl
      rw [hpr]
      refine ⟨h1, h2, fun h => absurd h (by simp), fun he _ => ?_⟩
      refine ⟨by rw [p0est_of_exact' h3, he, add_zero], ?_⟩
      simp only [ValidHalf, ht, ↓reduceIte, hpr]
      exact ⟨h3, h4⟩
    · rw [hpr]
      exact hs hsg b hv

/-- No location of the EC gadget of `k` is faulty. -/
def ECClean (F : Site P → PF) (k : Lnk P) : Prop :=
  ∀ a, F (DagExRec.Site.ec k a) = 0

/-- At most one location of the EC gadget of `k` is faulty. -/
def ECSingle (F : Site P → PF) (k : Lnk P) : Prop :=
  ∃ a₀, ∀ a, a ≠ a₀ → F (DagExRec.Site.ec k a) = 0

/-- The records of the EC gadget of `k` are valid. -/
def ValidEC (o : Bool) (k : Lnk P) (r : Site P → Bool) : Prop :=
  ValidHalf o k r false ∧ ValidHalf o k r true

theorem ECClean.single {k : Lnk P} (h : ECClean F k) : ECSingle F k :=
  ⟨(false, Sum.inr (false, 0)), fun a _ => h a⟩

/-- **The EC gadget in the X picture** (ECRP and ECCP for `t = 1`): without fault the output,
corrected by the tracked frame, is a codeword of the decoded value of the input; with at most one
fault a codeword input stays within one error of its value. It acts on its data block, its
ancillas and its records only. -/
theorem ec_x (k : Lnk P) (s : PSt (FQ P) (Site P)) (tr : TrSt Q L) (r' : Site P → Bool)
    (hr : ∀ a, r' (DagExRec.Site.ec k a) =
      (run (ftBasis P β o) (ecProg P k) F ω s).r (DagExRec.Site.ec k a)) :
    (∀ q', q' ≠ k.val.2 → bw (run (ftBasis P β o) (ecProg P k) F ω s) q' = bw s q') ∧
    (∀ q', q' ≠ k.val.2 → (trEC P o k r' tr).est q' = tr.est q') ∧
    (trEC P o k r' tr).reg = tr.reg ∧
    (∀ l', (∀ a, l' ≠ DagExRec.Site.ec k a) →
      (run (ftBasis P β o) (ecProg P k) F ω s).r l' = s.r l') ∧
    (ECClean F k →
      Exact (bw (run (ftBasis P β o) (ecProg P k) F ω s) k.val.2 + (trEC P o k r' tr).est k.val.2)
        (dec (bw s k.val.2 + tr.est k.val.2)) ∧
      (tr.est k.val.2 = 0 → (∃ b, Exact (bw s k.val.2) b) →
        (trEC P o k r' tr).est k.val.2 = 0 ∧ ValidEC o k r')) ∧
    (ECSingle F k → ∀ b, Exact (bw s k.val.2 + tr.est k.val.2) b →
      Near (bw (run (ftBasis P β o) (ecProg P k) F ω s) k.val.2 +
        (trEC P o k r' tr).est k.val.2) b) := by
  set s1 := run (ftBasis P β o) (halfProg P k false) F ω s
  have hs' : run (ftBasis P β o) (ecProg P k) F ω s =
      run (ftBasis P β o) (halfProg P k true) F ω s1 := by
    rw [ecProg_eq, run_append]
  set tr1 := trHalf P o k false r' tr
  have e0 : o + false = o := by cases o <;> rfl
  have e1 : o + true = o + 1 := rfl
  have H2 := half_x (β := β) (o := o) (F := F) (ω := ω) k true s1 tr1 r'
    (fun g => by rw [hr, hs'])
  rw [e1] at H2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H2
  have H1 := half_x (β := β) (o := o) (F := F) (ω := ω) k false s tr r'
    (fun g => by rw [hr, hs', a4 _ fun g' he => by simp [es, DagExRec.Site.ec] at he])
  rw [e0] at H1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := H1
  have htr : trEC P o k r' tr = trHalf P (o + 1) k true r' tr1 := rfl
  rw [htr, hs']
  refine ⟨fun q' hq => by rw [a1 q' hq, b1 q' hq], fun q' hq => by rw [a2 q' hq, b2 q' hq],
    by rw [a3, b3], fun l' hl => ?_, fun hc => ?_, fun hsg b hv => ?_⟩
  · rw [a4 l' fun g => hl _, b4 l' fun g => hl _]
  · have hc1 : Clean F (es P k false) := fun g => hc _
    have hc2 : Clean F (es P k true) := fun g => hc _
    obtain ⟨c1, c2, c3, c4⟩ := b5 hc1
    obtain ⟨d1, d2, d3, d4⟩ := a6 |> fun _ => a5 hc2
    refine ⟨?_, fun he hex => ?_⟩
    · cases o
      · exact d2 _ (c3 rfl)
      · rw [← c1]
        exact d3 rfl
    · obtain ⟨e1', v1⟩ := c4 he hex
      obtain ⟨b, hb⟩ := hex
      have hb' : Exact (bw s k.val.2 + tr.est k.val.2) b := by rw [he, add_zero]; exact hb
      have hx1 := c2 b hb'
      rw [e1', add_zero] at hx1
      obtain ⟨e2', v2⟩ := d4 e1' ⟨b, hx1⟩
      exact ⟨e2', v1, v2⟩
  · obtain ⟨⟨h₀, g₀⟩, ha⟩ := hsg
    cases h₀
    · have hs1 : Single F (es P k false) := ⟨g₀, fun g hg => ha _ (by simpa using hg)⟩
      have hc2 : Clean F (es P k true) := fun g => ha _ (by simp)
      have hn := b6 hs1 b hv
      rw [Near] at hn ⊢
      rw [(a5 hc2).1, hn]
    · have hc1 : Clean F (es P k false) := fun g => ha _ (by simp)
      have hs2 : Single F (es P k true) := ⟨g₀, fun g hg => ha _ (by simpa using hg)⟩
      exact a6 hs2 b ((b5 hc1).2.1 b hv)

theorem ec_ne_of_snd_ne {k k' : Lnk P} (h : k.val.2 ≠ k'.val.2) (a a' : Bool × HLoc) :
    (DagExRec.Site.ec k a : Site P) ≠ DagExRec.Site.ec k' a' := fun he =>
  h (by rw [(DagExRec.Site.ec_injective2 he).1])

/-- **The EC gadgets of the outgoing links of `l`**, on its qubits `qs`: each acts as `ec_x` on its
block, and nothing else changes. -/
theorem ecs_x (l : L) : ∀ (qs : List Q), qs.Nodup → ∀ (s : PSt (FQ P) (Site P)) (tr : TrSt Q L)
    (r' : Site P → Bool), (∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ qs →
      r' (DagExRec.Site.ec k a) =
        (run (ftBasis P β o) (ecsOf P l qs) F ω s).r (DagExRec.Site.ec k a)) →
    (∀ q, (q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q)) →
      bw (run (ftBasis P β o) (ecsOf P l qs) F ω s) q = bw s q ∧
        (trEcs P o l r' tr qs).est q = tr.est q) ∧
    (trEcs P o l r' tr qs).reg = tr.reg ∧
    (∀ l', (∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ qs → l' ≠ DagExRec.Site.ec k a) →
      (run (ftBasis P β o) (ecsOf P l qs) F ω s).r l' = s.r l') ∧
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel P) (l, q),
      (ECClean F ⟨(l, q), hk⟩ →
        Exact (bw (run (ftBasis P β o) (ecsOf P l qs) F ω s) q + (trEcs P o l r' tr qs).est q)
          (dec (bw s q + tr.est q)) ∧
        (tr.est q = 0 → (∃ b, Exact (bw s q) b) →
          (trEcs P o l r' tr qs).est q = 0 ∧ ValidEC o ⟨(l, q), hk⟩ r')) ∧
      (ECSingle F ⟨(l, q), hk⟩ → ∀ b, Exact (bw s q + tr.est q) b →
        Near (bw (run (ftBasis P β o) (ecsOf P l qs) F ω s) q + (trEcs P o l r' tr qs).est q) b)
  | [], _, s, tr, r', _ => ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ h => by simp at h⟩
  | q₀ :: qs, hnd, s, tr, r', hr => by
    rw [List.nodup_cons] at hnd
    have hrun : run (ftBasis P β o) (ecsOf P l (q₀ :: qs)) F ω s = run (ftBasis P β o)
        (ecsOf P l qs) F ω (run (ftBasis P β o) (if h : BitTower.IsLink (skel P) (l, q₀) then
          ecProg P ⟨(l, q₀), h⟩ else []) F ω s) := by
      rw [← run_append]
      rfl
    have htr : trEcs P o l r' tr (q₀ :: qs) = trEcs P o l r'
        (if h : BitTower.IsLink (skel P) (l, q₀) then trEC P o ⟨(l, q₀), h⟩ r' tr else tr) qs :=
      rfl
    rw [hrun, htr]
    set s1 := run (ftBasis P β o) (if h : BitTower.IsLink (skel P) (l, q₀) then
      ecProg P ⟨(l, q₀), h⟩ else []) F ω s
    set tr1 := if h : BitTower.IsLink (skel P) (l, q₀) then trEC P o ⟨(l, q₀), h⟩ r' tr else tr
    obtain ⟨i1, i2, i3, i4⟩ := ecs_x l qs hnd.2 s1 tr1 r' fun k a hk hq => by
      rw [hr k a hk (List.mem_cons_of_mem _ hq), hrun]
    -- the first EC gadget (if any)
    have hfirst : (∀ q, q ≠ q₀ → bw s1 q = bw s q ∧ tr1.est q = tr.est q) ∧ tr1.reg = tr.reg ∧
        (∀ l', (∀ (k : Lnk P) a, k.val.1 = l → k.val.2 = q₀ → l' ≠ DagExRec.Site.ec k a) →
          s1.r l' = s.r l') := by
      by_cases hl : BitTower.IsLink (skel P) (l, q₀)
      · have e1 : s1 = run (ftBasis P β o) (ecProg P ⟨(l, q₀), hl⟩) F ω s := by
          simp only [s1, dite_eq_left hl]
        have e2 : tr1 = trEC P o ⟨(l, q₀), hl⟩ r' tr := by simp only [tr1, dite_eq_left hl]
        obtain ⟨c1, c2, c3, c4, -, -⟩ := ec_x (β := β) (o := o) (F := F) (ω := ω) ⟨(l, q₀), hl⟩
          s tr r' fun a => by
            rw [hr _ a rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k a' hk hq => ec_ne_of_snd_ne (k := ⟨(l, q₀), hl⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q₀ = k.val.2 from he]; exact hq)) a a').trans rfl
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
        have e1 : s1 = run (ftBasis P β o) (ecProg P ⟨(l, q), hk⟩) F ω s := by
          simp only [s1, dite_eq_left hk]
        have e2 : tr1 = trEC P o ⟨(l, q), hk⟩ r' tr := by simp only [tr1, dite_eq_left hk]
        obtain ⟨-, -, -, -, c5, c6⟩ := ec_x (β := β) (o := o) (F := F) (ω := ω) ⟨(l, q), hk⟩
          s tr r' fun a => by
            rw [hr _ a rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k a' hk' hq' => ec_ne_of_snd_ne (k := ⟨(l, q), hk⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q = k.val.2 from he]; exact hq')) a a').trans rfl
        rw [e1, e2]
        exact ⟨c5, c6⟩
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨f1, f2⟩ := hfirst.1 q hne
        obtain ⟨k5, k6⟩ := i4 q hq hk
        rw [f1, f2] at k5 k6
        exact ⟨k5, k6⟩

end EC

/-! ### The gadgets of the locations in the X picture -/

section Gad

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}
  {o : Bool} {F : Site P → PF} {ω : Site P → Bool}

theorem gs_injective (l : L) : Function.Injective (gs P l) :=
  DagExRec.Site.gad_injective (Lk := Lnk P) (Le := Bool × HLoc) (Lg := fun _ => HLoc) l

variable (P) in
/-- The gadget of the location `l` with the shape `op`. -/
abbrev gadProg (l : L) (op : Op Q) : List (Site P × Op (FQ P)) :=
  gProg (gs P l) (gadOp l op)

variable (P) in
/-- **The fresh logical bit of the gadget of `l`**: the logical value of its ancilla preparation
without fault (the sum of nine fresh bits of its encoders). -/
def piT (ω : Site P → Bool) (l : L) : Bool :=
  pVal (gs P l ∘ Sum.inl) ω

variable (P) in
/-- The records of the gadget of `l` are valid (those of an ideal run). -/
def ValidGad (b : Bool) (l : L) (r : Site P → Bool) : Op Q → Prop
  | .prep _ => b = false → Exact (pRec (gs P l) r 0) 0 ∧ Exact (pRec (gs P l) r 1) 0
  | .meas _ => b = false → syn (hRec (gs P l) r) = 0 ∧ Exact (pRec (gs P l) r 0) 0 ∧
      Exact (pRec (gs P l) r 1) 0
  | _ => True

/-- The idle waits of a gadget. -/
abbrev idleW (l : L) (b : Bool) : List (Site P × Op (FQ P)) :=
  (List.finRange 7).map fun i => (gs P l (Sum.inr (b, i)), .wait (idle l))

theorem gadProg_prep (l : L) (q : Q) : gadProg P l (.prep q) =
    pList (prepBlk q l) (prepBlk_injective q l) (gs P l ∘ Sum.inl) ++ idleW l false ++
      idleW l true := by
  simp only [gadProg, gProg, hLabels, List.map_append, List.map_map]
  rfl

theorem inl_ne_idle (q : Q) (i : Fin 7) (l : L) :
    ((Sum.inl q, i) : FQ P) ≠ idle l := fun he => by
  cases he

theorem bw_idle {l : L} {s : PSt (FQ P) (Site P)} (b : Bool) :
    (∀ q, bw (run (ftBasis P β o) (idleW l b) F ω s) q = bw s q) ∧
      (run (ftBasis P β o) (idleW l b) F ω s).r = s.r := by
  obtain ⟨h1, h2⟩ := run_waits (β := ftBasis P β o) (F := F) (ω := ω) (idle l)
    (fun i => gs P l (Sum.inr (b, i))) (List.finRange 7) s
  exact ⟨fun q => funext fun i => h1 _ (inl_ne_idle q i l), h2⟩

/-- **The preparation gadget in the X picture**: for `|0̄⟩` (`β l = false`, the gadget `P0` on the
data block) PPP and PCP with the estimated frame; for `|+̄⟩` (`P+`) a codeword of value `piT`
without fault, the frame being reset. -/
theorem gad_prep_x (l : L) (q : Q) (s : PSt (FQ P) (Site P)) (tr : TrSt Q L)
    (r' : Site P → Bool) (hr : ∀ g, r' (gs P l g) =
      (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s).r (gs P l g)) :
    (∀ q', q' ≠ q → bw (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s) q' = bw s q' ∧
      (trGad P (β l) l r' tr (.prep q)).est q' = tr.est q') ∧
    (trGad P (β l) l r' tr (.prep q)).reg = tr.reg ∧
    (∀ l', (∀ g, l' ≠ gs P l g) →
      (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s).r l' = s.r l') ∧
    (β l = false →
      (Clean F (gs P l) →
        Exact (bw (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s) q +
          (trGad P (β l) l r' tr (.prep q)).est q) 0 ∧
        (trGad P (β l) l r' tr (.prep q)).est q = 0 ∧ ValidGad P (β l) l r' (.prep q)) ∧
      (Single F (gs P l) →
        Near (bw (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s) q +
          (trGad P (β l) l r' tr (.prep q)).est q) 0)) ∧
    (β l = true → (trGad P (β l) l r' tr (.prep q)).est q = 0 ∧
      (Clean F (gs P l) →
        Exact (bw (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s) q) (piT P ω l))) := by
  set sP := run (ftBasis P β o) (pList (prepBlk q l) (prepBlk_injective q l) (gs P l ∘ Sum.inl))
    F ω s
  have hrun : run (ftBasis P β o) (gadProg P l (.prep q)) F ω s =
      run (ftBasis P β o) (idleW l true) F ω (run (ftBasis P β o) (idleW l false) F ω sP) := by
    rw [gadProg_prep, run_append, run_append]
  obtain ⟨w1, w2⟩ := bw_idle (β := β) (o := o) (F := F) (ω := ω) (l := l)
    (s := run (ftBasis P β o) (idleW l false) F ω sP) true
  obtain ⟨w3, w4⟩ := bw_idle (β := β) (o := o) (F := F) (ω := ω) (l := l) (s := sP) false
  have hbw : ∀ q', bw (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s) q' = bw sP q' :=
    fun q' => by rw [hrun, w1, w3]
  have hr' : (run (ftBasis P β o) (gadProg P l (.prep q)) F ω s).r = sP.r := by
    rw [hrun, w2, w4]
  have hlabP : Function.Injective (gs P l ∘ Sum.inl) := (gs_injective l).comp Sum.inl_injective
  have hrec : ∀ j, pRec (gs P l) r' j = pRecP (gs P l ∘ Sum.inl) sP.r j := fun j => by
    funext i
    simp only [pRec, pRecP, Function.comp_apply, hr, hr']
  have hloc : ∀ q', q' ≠ q → bw sP q' = bw s q' := by
    intro q' hq
    obtain ⟨-, -, -, h3, -, -⟩ := run_pList (β := ftBasis P β o) (F := F) (ω := ω) (β l)
      (prepBlk q l) (prepBlk_injective q l) _ hlabP (fun p => rfl) s
    funext i
    refine h3 _ fun c => ?_
    fin_cases c <;> simp [prepBlk, gb, hq]
  have hrl : ∀ l', (∀ g, l' ≠ gs P l g) → sP.r l' = s.r l' := by
    intro l' hl
    obtain ⟨-, -, -, -, -, h5⟩ := run_pList (β := ftBasis P β o) (F := F) (ω := ω) (β l)
      (prepBlk q l) (prepBlk_injective q l) _ hlabP (fun p => rfl) s
    exact h5 l' fun p => hl _
  refine ⟨fun q' hq => ⟨by rw [hbw, hloc q' hq], ?_⟩, ?_, fun l' hl => by rw [hr', hrl l' hl],
    fun hb => ?_, fun hb => ?_⟩
  · unfold trGad
    split_ifs <;> simp [hq]
  · unfold trGad
    split_ifs <;> rfl
  · have hβ : ∀ p, ftBasis P β o ((gs P l ∘ Sum.inl) p) = false + p0Basis p := fun p => by
      change hBasis (β l) (β l) (Sum.inl p) = _
      rw [hb]
      rfl
    obtain ⟨hc, hs⟩ := p0_run (F := F) (ω := ω) (prepBlk q l) (prepBlk_injective q l) _ hlabP hβ s
    have hest : (trGad P (β l) l r' tr (.prep q)).est q = p0est (pRecP (gs P l ∘ Sum.inl) sP.r) :=
      by
      simp only [trGad, hb, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      congr 1
      funext j
      exact hrec j
    rw [hbw, hest]
    refine ⟨fun hcl => ?_, fun hsg => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hc fun p => hcl _
      rw [h4, add_zero]
      refine ⟨h1, rfl, fun _ => ?_⟩
      rw [hrec 0, hrec 1]
      exact ⟨h2, h3⟩
    · obtain ⟨g₀, hg⟩ := hsg
      refine hs ⟨match g₀ with | Sum.inl p₀ => p₀ | Sum.inr _ => Sum.inr (0, false, 0),
        fun p hp => hg _ ?_⟩
      rcases g₀ with p₀ | x
      · simpa using hp
      · simp
  · have hβ : ∀ p, ftBasis P β o ((gs P l ∘ Sum.inl) p) = true + p0Basis p := fun p => by
      change hBasis (β l) (β l) (Sum.inl p) = _
      rw [hb]
      rfl
    refine ⟨by simp [trGad, hb], fun hcl => ?_⟩
    rw [hbw]
    exact pplus_run_clean (prepBlk q l) (prepBlk_injective q l) _ hlabP hβ (fun p => hcl _) s

theorem gadProg_cnot (l : L) (a c : Q) (h : a ≠ c) : gadProg P l (.cnot a c h) =
    pLabels.map (fun p => (gs P l (Sum.inl p), .wait (idle l))) ++
      (List.finRange 7).map (fun i => (gs P l (Sum.inr (false, i)),
        .cnot (Sum.inl a, i) (Sum.inl c, i) fun he => h (Sum.inl_injective (congrArg Prod.fst he))))
      ++ idleW l true := by
  simp only [gadProg, gProg, hLabels, List.map_append, List.map_map]
  rfl

theorem gadProg_wait (l : L) (q : Q) : gadProg P l (.wait q) =
    pLabels.map (fun p => (gs P l (Sum.inl p), .wait (idle l))) ++
      (List.finRange 7).map (fun i => (gs P l (Sum.inr (false, i)), .wait (Sum.inl q, i))) ++
      idleW l true := by
  simp only [gadProg, gProg, hLabels, List.map_append, List.map_map]
  rfl

theorem gadProg_meas (l : L) (q : Q) : gadProg P l (.meas q) =
    hList (Sum.inl q) (gb l) (gb_injective l) (fun c h => by simp [gb] at h) (gs P l) := rfl

theorem run_dummy (l : L) (s : PSt (FQ P) (Site P)) :
    (∀ q, bw (run (ftBasis P β o) (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l)))
      F ω s) q = bw s q) ∧
    (run (ftBasis P β o) (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) F ω s).r =
      s.r := by
  refine ⟨fun q => funext fun i => run_v_of_notMem (fun x hx => ?_) s,
    run_r_of_noMeas _ _ _ _ (fun x hx q h => ?_) s⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    simpa [Op.supp] using inl_ne_idle q i l
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    cases h

theorem single_coup {lab : HLoc → Site P} (h : Single F lab) :
    ∃ i x y, fD lab F = sing i x ∧ fN lab F = sing i y := by
  rcases single_split h with ⟨-, hD, hN, -⟩ | ⟨-, ⟨i, x, y, hD, hN, -⟩ | ⟨i, z, hD, hN, -⟩⟩
  · exact ⟨0, 0, 0, by rw [hD]; funext j; simp [sing], by rw [hN]; funext j; simp [sing]⟩
  · exact ⟨i, x, y, hD, hN⟩
  · exact ⟨0, 0, 0, by rw [hD]; funext j; simp [sing], by rw [hN]; funext j; simp [sing]⟩

/-- **The transversal `CNOT` gadget in the X picture**, with the tracked frames. -/
theorem gad_cnot_x (l : L) (a c : Q) (h : a ≠ c) (s : PSt (FQ P) (Site P)) (tr : TrSt Q L)
    (r' : Site P → Bool) :
    (∀ q', q' ≠ a → q' ≠ c →
      bw (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s) q' = bw s q' ∧
      (trGad P (β l) l r' tr (.cnot a c h)).est q' = tr.est q') ∧
    (trGad P (β l) l r' tr (.cnot a c h)).reg = tr.reg ∧
    (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s).r = s.r ∧
    bw (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s) a +
        (trGad P (β l) l r' tr (.cnot a c h)).est a =
      bw s a + tr.est a + (if β l then bw s c + tr.est c else 0) + fD (gs P l) F ∧
    bw (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s) c +
        (trGad P (β l) l r' tr (.cnot a c h)).est c =
      bw s c + tr.est c + (if β l then 0 else bw s a + tr.est a) + fN (gs P l) F := by
  obtain ⟨d1, d2⟩ := run_dummy (β := β) (o := o) (F := F) (ω := ω) l s
  set s1 := run (ftBasis P β o) (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) F ω s
  have hac : (Sum.inl a : BN Q L (Lnk P)) ≠ Sum.inl c := fun he => h (Sum.inl_injective he)
  obtain ⟨c1, c2, c3, c4⟩ := run_tcnot (β := ftBasis P β o) (F := F) (ω := ω) (β l) (Sum.inl a)
    (Sum.inl c) hac (fun i => gs P l (Sum.inr (false, i)))
    (fun i i' he => by simpa using gs_injective l he) (fun i => rfl) s1
  set s2 := run (ftBasis P β o) ((List.finRange 7).map fun i => (gs P l (Sum.inr (false, i)),
    Op.cnot (Sum.inl a, i) (Sum.inl c, i) fun he => h (Sum.inl_injective (congrArg Prod.fst he))))
    F ω s1
  obtain ⟨w1, w2⟩ := bw_idle (β := β) (o := o) (F := F) (ω := ω) (l := l) (s := s2) true
  have hrun : run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s =
      run (ftBasis P β o) (idleW l true) F ω s2 := by
    rw [gadProg_cnot, run_append, run_append]
  have hA : bw (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s) a =
      bw s a + (if β l then bw s c else 0) + fD (gs P l) F := by
    rw [hrun, w1]
    funext i
    simp only [bw, Pi.add_apply, c1 i, ← d1]
    split_ifs <;> rfl
  have hC : bw (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω s) c =
      bw s c + (if β l then 0 else bw s a) + fN (gs P l) F := by
    rw [hrun, w1]
    funext i
    simp only [bw, Pi.add_apply, c2 i, ← d1]
    split_ifs <;> rfl
  refine ⟨fun q' ha hc => ⟨?_, ?_⟩, ?_, by rw [hrun, w2, c4, d2], ?_, ?_⟩
  · rw [hrun, w1]
    funext i
    change s2.v (Sum.inl q', i) = s.v (Sum.inl q', i)
    rw [c3 _ (fun he => ha (Sum.inl_injective he)) fun he => hc (Sum.inl_injective he)]
    exact congrFun (d1 q') i
  · unfold trGad
    split_ifs <;> simp [ha, hc]
  · unfold trGad
    split_ifs <;> rfl
  · rw [hA]
    unfold trGad
    split_ifs with hb
    · simp only [Function.update_self]
      funext i; simp only [Pi.add_apply]; grind
    · simp only [Function.update_of_ne h]
      funext i; simp only [Pi.add_apply]; grind
  · rw [hC]
    unfold trGad
    split_ifs with hb
    · simp only [Function.update_of_ne (Ne.symm h)]
      funext i; simp only [Pi.add_apply]; grind
    · simp only [Function.update_self]
      funext i; simp only [Pi.add_apply]; grind

/-- The transversal wait gadget in the X picture. -/
theorem gad_wait_x (l : L) (q : Q) (s : PSt (FQ P) (Site P)) (tr : TrSt Q L)
    (r' : Site P → Bool) :
    (∀ q', q' ≠ q → bw (run (ftBasis P β o) (gadProg P l (.wait q)) F ω s) q' = bw s q') ∧
    trGad P (β l) l r' tr (.wait q) = tr ∧
    (run (ftBasis P β o) (gadProg P l (.wait q)) F ω s).r = s.r ∧
    bw (run (ftBasis P β o) (gadProg P l (.wait q)) F ω s) q = bw s q + fD (gs P l) F := by
  obtain ⟨d1, d2⟩ := run_dummy (β := β) (o := o) (F := F) (ω := ω) l s
  set s1 := run (ftBasis P β o) (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) F ω s
  obtain ⟨c1, c2, c3⟩ := run_twait (β := ftBasis P β o) (F := F) (ω := ω) (Sum.inl q)
    (fun i => gs P l (Sum.inr (false, i))) (fun i i' he => by simpa using gs_injective l he) s1
  set s2 := run (ftBasis P β o) ((List.finRange 7).map fun i =>
    (gs P l (Sum.inr (false, i)), Op.wait (Sum.inl q, i))) F ω s1
  obtain ⟨w1, w2⟩ := bw_idle (β := β) (o := o) (F := F) (ω := ω) (l := l) (s := s2) true
  have hrun : run (ftBasis P β o) (gadProg P l (.wait q)) F ω s =
      run (ftBasis P β o) (idleW l true) F ω s2 := by
    rw [gadProg_wait, run_append, run_append]
  refine ⟨fun q' hq => ?_, rfl, by rw [hrun, w2, c3, d2], ?_⟩
  · rw [hrun, w1]
    funext i
    change s2.v (Sum.inl q', i) = s.v (Sum.inl q', i)
    rw [c2 _ fun he => hq (Sum.inl_injective he)]
    exact congrFun (d1 q') i
  · rw [hrun, w1]
    funext i
    simp only [bw, Pi.add_apply, c1 i, ← d1]
    rfl

end Gad

/-! ### Good exRecs have at most one fault -/

section Good

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

omit [DecidableEq Q] [DecidableEq L] in
theorem nodup_skel' (hP : (P.map Prod.fst).Nodup) : ((skel P).map Prod.fst).Nodup := by
  rw [map_fst_skel]
  exact hP

/-- The wiring of the program. -/
abbrev wir (hP : (P.map Prod.fst).Nodup) : DagExRec.Wiring L (Lnk P) :=
  BitTower.wiring (skel P) (nodup_skel' hP)

/-- The site lies in the exRec of `l`, truncated as Procedure 14.1 decides. -/
def InX (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) (l : L) (s : Site P) : Prop :=
  (wir hP).inExRec l ((wir hP).cutOf 1 Φ l) s = true

variable {hP : (P.map Prod.fst).Nodup} {Φ : Finset (Site P)} {F : Site P → PF}

theorem inX_gad (l : L) (g : HLoc) : InX hP Φ l (gs P l g) :=
  ((wir hP).inExRec_gad (Le := Bool × HLoc) (Lg := fun _ => HLoc) l _ l g).mpr rfl

theorem inX_lead {l : L} {k : Lnk P} (hk : k.cons = l) (a : Bool × HLoc) :
    InX hP Φ l (DagExRec.Site.ec k a) :=
  ((wir hP).inExRec_ec (Lg := fun _ => HLoc) l _ k a).mpr (Or.inl (by simpa using hk))

variable [Fintype L]

/-- **The bad locations** of Procedure 14.1 with the criterion of Definition 14.4, `t = 1`. -/
abbrev badX (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) : Finset L :=
  (wir hP).bad (Le := Bool × HLoc) (Lg := fun _ => HLoc) 1 Φ

theorem inX_trail {l : L} {k : Lnk P} (hk : k.val.1 = l) (hc : k.cons ∉ badX hP Φ)
    (a : Bool × HLoc) : InX hP Φ l (DagExRec.Site.ec k a) := by
  refine ((wir hP).inExRec_ec (Lg := fun _ => HLoc) l _ k a).mpr (Or.inr ⟨by simpa using hk, ?_⟩)
  cases h : (wir hP).cutOf 1 Φ l k with
  | false => rfl
  | true =>
    exact absurd (by simpa using ((wir hP).cutBy_eq_true_iff.mp h).2) hc

/-- **A good exRec has at most one faulty location.** -/
theorem one_fault (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {s₁ s₂ : Site P}
    (h₁ : InX hP Φ l s₁) (h₂ : InX hP Φ l s₂) (f₁ : F s₁ ≠ 0) (f₂ : F s₂ ≠ 0) : s₁ = s₂ := by
  have hc := (wir hP).card_faultsIn_le_of_notMem_bad hl
  have m : ∀ {s}, InX hP Φ l s → F s ≠ 0 →
      s ∈ (wir hP).faultsIn Φ l ((wir hP).cutOf 1 Φ l) := fun hs fs =>
    mem_filter.mpr ⟨by_contra fun h => fs (hF _ h), hs⟩
  exact Finset.card_le_one.mp hc _ (m h₁ f₁) _ (m h₂ f₂)

theorem excl (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {s₀ s : Site P}
    (h₀ : InX hP Φ l s₀) (f₀ : F s₀ ≠ 0) (hs : InX hP Φ l s) (hne : s ≠ s₀) : F s = 0 :=
  by_contra fun h => hne (one_fault hF hl hs h₀ h f₀)

theorem part_single (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {α : Type}
    [Inhabited α] (σ : α → Site P) (hσ : ∀ a, InX hP Φ l (σ a)) (hinj : Function.Injective σ) :
    ∃ a₀, ∀ a, a ≠ a₀ → F (σ a) = 0 := by
  by_cases h : ∃ a, F (σ a) ≠ 0
  · obtain ⟨a₀, h₀⟩ := h
    exact ⟨a₀, fun a ha => excl hF hl (hσ a₀) h₀ (hσ a) fun he => ha (hinj he)⟩
  · simp only [not_exists, not_not] at h
    exact ⟨default, fun a _ => h a⟩

theorem part_excl (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {α γ : Type}
    (σ : α → Site P) (τ : γ → Site P) (hσ : ∀ a, InX hP Φ l (σ a)) (hτ : ∀ c, InX hP Φ l (τ c))
    (hd : ∀ a c, σ a ≠ τ c) (h : ∃ a, F (σ a) ≠ 0) : ∀ c, F (τ c) = 0 := by
  obtain ⟨a, ha⟩ := h
  exact fun c => excl hF hl (hσ a) ha (hτ c) (hd a c).symm

variable (F) in
/-- The leading EC gadgets of `j` on the qubit `q` are fault-free. -/
def LeadClean (j : L) (q : Q) : Prop :=
  ∀ k : Lnk P, k.cons = j → k.val.2 = q → ECClean F k

omit [Fintype L] in
theorem leadClean_iff (hP : (P.map Prod.fst).Nodup) {k : Lnk P} :
    LeadClean F k.cons k.val.2 ↔ ECClean F k :=
  ⟨fun h => h k rfl rfl, fun h k' hc hq => by
    rw [BitTower.link_eq_of_cons_eq (nodup_skel' hP) hq hc]
    exact h⟩

omit [Fintype L] in
/-- The location consuming a link comes after the one producing it. -/
theorem prod_ne_cons (hP : (P.map Prod.fst).Nodup) (k : Lnk P) : k.val.1 ≠ k.cons := fun h => by
  have := BitTower.lpos_lt_of_nextUse (nodup_skel' hP) k.nextUse_eq
  rw [h] at this
  exact lt_irrefl _ this

/-- **The trailing EC gadget of a good location**: if it has a fault, the rest of the exRec has
none. -/
theorem trail_faulty (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {k : Lnk P}
    (hk : k.val.1 = l) (hc : k.cons ∉ badX hP Φ) (hec : ¬ECClean F k) :
    Clean F (gs P l) ∧ ∀ q, LeadClean F l q := by
  have hex : ∃ a, F (DagExRec.Site.ec k a) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hec h
  refine ⟨part_excl hF hl (fun a => DagExRec.Site.ec k a) (gs P l) (inX_trail hk hc)
    (inX_gad l) (fun a g => DagExRec.Site.ec_ne_gad _ _ _ _) hex, fun q k' hk' _ a => ?_⟩
  refine part_excl hF hl (fun a => DagExRec.Site.ec k a) (fun a => DagExRec.Site.ec k' a)
    (inX_trail hk hc) (inX_lead hk') (fun _ _ he => ?_) hex a
  have := (DagExRec.Site.ec_injective2 he).1
  subst this
  exact prod_ne_cons hP k (hk.trans hk'.symm)

theorem trail_single (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {k : Lnk P}
    (hk : k.val.1 = l) (hc : k.cons ∉ badX hP Φ) : ECSingle F k :=
  part_single hF hl (fun a => DagExRec.Site.ec k a) (inX_trail hk hc)
    fun _ _ he => (DagExRec.Site.ec_injective2 he).2

/-- The gadget of a good location has at most one fault. -/
theorem gad_single (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) :
    Single F (gs P l) :=
  part_single hF hl (gs P l) (inX_gad l) (gs_injective l)

/-- If the gadget of a good location has a fault, its leading EC gadgets have none. -/
theorem lead_of_gad (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ)
    (hg : ¬Clean F (gs P l)) (q : Q) : LeadClean F l q := by
  have hex : ∃ g, F (gs P l g) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hg h
  intro k hk _ a
  exact part_excl hF hl (gs P l) (fun a => DagExRec.Site.ec k a) (inX_gad l) (inX_lead hk)
    (fun g a => (DagExRec.Site.ec_ne_gad _ _ _ _).symm) hex a

/-- If a leading EC gadget of a good location has a fault, the gadget and the other leading EC
gadgets have none. -/
theorem of_lead (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) {q : Q}
    (hq : ¬LeadClean F l q) : Clean F (gs P l) ∧ ∀ q', q' ≠ q → LeadClean F l q' := by
  have hex : ∃ (k : Lnk P) (a : Bool × HLoc), k.cons = l ∧ k.val.2 = q ∧
      F (DagExRec.Site.ec k a) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hq fun k hk hkq a => h k a hk hkq
  obtain ⟨k, a, hk, hkq, ha⟩ := hex
  refine ⟨fun g => part_excl hF hl (fun _ : Unit => DagExRec.Site.ec k a) (gs P l)
    (fun _ => inX_lead hk a) (inX_gad l) (fun _ g => DagExRec.Site.ec_ne_gad _ _ _ _)
    ⟨(), ha⟩ g, fun q' hq' k' hk' hkq' a' => ?_⟩
  refine part_excl hF hl (fun _ : Unit => DagExRec.Site.ec k a)
    (fun a => DagExRec.Site.ec k' a) (fun _ => inX_lead hk a) (inX_lead hk') (fun _ a'' he => ?_)
    ⟨(), ha⟩ a'
  have := (DagExRec.Site.ec_injective2 he).1
  subst this
  exact hq' (hkq'.symm.trans hkq)

end Good

/-! ### Lemma 14.5 in the X picture -/

section Sim

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF} {ω : Site P → Bool}

variable (hP β Φ F) in
/-- **The invariant of Lemma 14.5** (X picture), between the run of `C` (state `sC`), the run of
`FT(C)` (state `sF`) and the tracker (`tr`), before the locations `rest`: the decoded record is
the record of `C`; on every qubit whose next location `j` is good, the data block corrected by the
tracked frame decodes to the bit of `C`, and is exactly a codeword of it when the leading EC
gadget of `j` on that qubit is fault-free; without faults the tracked frames vanish. -/
def Inv (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (FQ P) (Site P)) (tr : TrSt Q L) :
    Prop :=
  (∀ l, β l = false → sC.r l = tr.reg l) ∧
  (∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ badX hP Φ →
    Near (bw sF q + tr.est q) (sC.v q) ∧
      (LeadClean F j q → Exact (bw sF q + tr.est q) (sC.v q))) ∧
  (Φ = ∅ → ∀ q, tr.est q = 0)

omit [Fintype L] in
theorem link_facts (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) :
    (∀ q, BitTower.nextUse (skel P) l q = BitTower.firstUse (skel rest) q) ∧
      BitTower.outs (skel P) l = op.supp ∧ l ∉ rest.map Prod.fst := by
  have hnd : ((pre ++ (l, op) :: rest).map Prod.fst).Nodup := hpre ▸ hP
  rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
  have hlpre : l ∉ (skel pre).map Prod.fst := by
    rw [map_fst_skel]
    exact fun h => hnd.2.2 l h l (by simp) rfl
  refine ⟨fun q => ?_, ?_, hnd.2.1.1⟩
  · rw [← hpre, skel_append, skel_cons]
    exact BitTower.nextUse_append _ hlpre q
  · rw [← hpre, skel_append, skel_cons, BitTower.outs_append _ hlpre, Op.supp_toBit]

omit [Fintype L] in
theorem link_of (hP : (P.map Prod.fst).Nodup) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {q : Q} {j : L} (hq : q ∈ op.supp)
    (hj : BitTower.firstUse (skel rest) q = some j) :
    ∃ hk : BitTower.IsLink (skel P) (l, q), BitTower.Link.cons (⟨(l, q), hk⟩ : Lnk P) = j := by
  obtain ⟨hn, ho, -⟩ := link_facts hP hpre
  have hk : BitTower.IsLink (skel P) (l, q) := ⟨by rw [ho]; exact hq, by simp [hn, hj]⟩
  refine ⟨hk, Option.some_inj.mp ?_⟩
  rw [← BitTower.Link.nextUse_eq ⟨(l, q), hk⟩]
  exact (hn q).trans hj

/-- **The end of one step of Lemma 14.5 at a good location**: from what the gadget does to the
data blocks (`hword`: they decode to the new bits of `C`, exactly when nothing before has a
fault), the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_good (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ badX hP Φ) {sC sC' : PSt Q L}
    {sF sG : PSt (FQ P) (Site P)} {tr trG : TrSt Q L} {r' : Site P → Bool}
    (hinv : Inv hP β Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hword : ∀ q ∈ op.supp, Near (bw sG q + trG.est q) (sC'.v q) ∧
      (Clean F (gs P l) → (∀ q', LeadClean F l q') →
        Exact (bw sG q + trG.est q) (sC'.v q)))
    (hideal : Φ = ∅ → ∀ q ∈ op.supp, trG.est q = 0)
    (hr : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → r' (DagExRec.Site.ec k a) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (DagExRec.Site.ec k a)) :
    Inv hP β Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P o l r' trG op.supp) ∧
      (Φ = ∅ → ∀ q ∈ op.supp, ∀ hk, ValidEC o ⟨(l, q), hk⟩ r') := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  have hclean : Φ = ∅ → ∀ s, F s = 0 := fun hΦ s => hF s (by simp [hΦ])
  have hgood : Φ = ∅ → ∀ q ∈ op.supp, Exact (bw sG q) (sC'.v q) := fun hΦ q hq => by
    have := (hword q hq).2 (fun g => hclean hΦ _) fun q' k _ _ a => hclean hΦ _
    rwa [hideal hΦ q hq, add_zero] at this
  refine ⟨⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ q => ?_⟩,
    fun hΦ q hq hk => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      obtain ⟨c1, c2⟩ := E4 q hq hk
      obtain ⟨n1, n2⟩ := hword q hq
      have hlc : LeadClean F j q ↔ ECClean F ⟨(l, q), hk⟩ := by
        rw [← hkc]
        exact leadClean_iff hP
      by_cases hec : ECClean F ⟨(l, q), hk⟩
      · have hx := (c1 hec).1
        rw [n1] at hx
        exact ⟨hx.near, fun _ => hx⟩
      · obtain ⟨hgc, hlc'⟩ := trail_faulty hF hl rfl (hkc ▸ hjg) hec
        exact ⟨c2 (trail_single hF hl rfl (hkc ▸ hjg)) _ (n2 hgc hlc'),
          fun h => absurd (hlc.mp h) hec⟩
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      rw [e1, e2, g1, g2, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2.1 q j hfu hjg
  · by_cases hq : q ∈ op.supp
    · by_cases hk : BitTower.IsLink (skel P) (l, q)
      · exact (((E4 q hq hk).1 fun a => hclean hΦ _).2 (hideal hΦ q hq) ⟨_, hgood hΦ q hq⟩).1
      · rw [(E1 q (Or.inr hk)).2, hideal hΦ q hq]
    · rw [(E1 q (Or.inl hq)).2, (hloc q hq).2.1, hinv.2.2 hΦ q]
  · exact (((E4 q hq hk).1 fun a => hclean hΦ _).2 (hideal hΦ q hq) ⟨_, hgood hΦ q hq⟩).2

/-- **The end of one step of Lemma 14.5 at a bad location**: `C` is given the decoded output
(`hval`), and the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_bad {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) (hl : l ∈ badX hP Φ) {sC sC' : PSt Q L}
    {sF sG : PSt (FQ P) (Site P)} {tr trG : TrSt Q L} {r' : Site P → Bool}
    (hinv : Inv hP β Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hval : ∀ q ∈ op.supp, BitTower.IsLink (skel P) (l, q) →
      sC'.v q = dec (bw (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG) q +
        (trEcs P o l r' trG op.supp).est q))
    (hr : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → r' (DagExRec.Site.ec k a) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (DagExRec.Site.ec k a)) :
    Inv hP β Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
      (trEcs P o l r' trG op.supp) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      rw [hval q hq hk]
      refine ⟨rfl, fun hlc => ?_⟩
      have hec : ECClean F ⟨(l, q), hk⟩ := by
        rw [← hkc] at hlc
        exact (leadClean_iff hP).mp hlc
      have hx := ((E4 q hq hk).1 hec).1
      rwa [dec_of_syn hx.1, hx.2]
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      rw [e1, e2, g1, g2, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2.1 q j hfu hjg
  · subst hΦ
    have h0 : badX hP (∅ : Finset (Site P)) = ∅ := (wir hP).bad_empty 1
    rw [h0] at hl
    exact absurd hl (Finset.notMem_empty l)

/-! ### The gadget phase at a good location -/

variable (β Φ F) in
/-- What the gadget of a good location does (the hypotheses of `finish_good`). -/
def GadGood (l : L) (op : Op Q) (sC sC' : PSt Q L) (sF sG : PSt (FQ P) (Site P))
    (tr trG : TrSt Q L) : Prop :=
  (∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q) ∧
  (∀ l', β l' = false → sC'.r l' = trG.reg l') ∧
  (∀ q ∈ op.supp, Near (bw sG q + trG.est q) (sC'.v q) ∧
    (Clean F (gs P l) → (∀ q', LeadClean F l q') → Exact (bw sG q + trG.est q) (sC'.v q))) ∧
  (Φ = ∅ → ∀ q ∈ op.supp, trG.est q = 0)

/-- The input of a good location: what the invariant says about its qubits. -/
def Input (F : Site P → PF) (l : L) (op : Op Q) (sC : PSt Q L) (sF : PSt (FQ P) (Site P))
    (tr : TrSt Q L) : Prop :=
  ∀ q ∈ op.supp, Near (bw sF q + tr.est q) (sC.v q) ∧
    (LeadClean F l q → Exact (bw sF q + tr.est q) (sC.v q))

omit [Fintype L] in
theorem trGad_reg_ne (b : Bool) (l : L) (r : Site P → Bool) (tr : TrSt Q L) (op : Op Q)
    {l' : L} (h : l' ≠ l) : (trGad P b l r tr op).reg l' = tr.reg l' := by
  cases op <;> cases b <;> simp [trGad, h]

theorem good_prep (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l')
    (hrG : ∀ g, r' (gs P l g) =
      (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF).r (gs P l g)) :
    ∃ w, GadGood β Φ F l (.prep q) sC (step (β l) l (.prep q) 0 w sC) sF
      (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF) tr (trGad P (β l) l r' tr (.prep q)) ∧
      (Φ = ∅ → w = piT P ω l ∧ ValidGad P (β l) l r' (.prep q)) := by
  obtain ⟨p1, p2, -, p4, p5⟩ := gad_prep_x (β := β) (o := o) (F := F) (ω := ω) l q sF tr r' hrG
  have hclean : Φ = ∅ → Clean F (gs P l) := fun hΦ g => hF _ (by simp [hΦ])
  set A := bw (run (ftBasis P β o) (gadProg P l (.prep q)) F ω sF) q
  refine ⟨if β l then dec A else piT P ω l, ⟨fun q' hq => ?_, fun l' hl' => ?_, ?_, ?_⟩, ?_⟩
  · have hq' : q' ≠ q := by simpa [Op.supp] using hq
    obtain ⟨h1, h2⟩ := p1 q' hq'
    exact ⟨h1, h2, by simp [step, hq']⟩
  · rw [p2, ← hreg0 l' hl']
    rfl
  · simp only [Op.supp, List.mem_singleton, forall_eq]
    by_cases hb : β l = true
    · obtain ⟨c1, c2⟩ := p5 hb
      rw [c1, add_zero]
      have hv : (step (β l) l (.prep q) 0 (if β l = true then dec A else piT P ω l) sC).v q =
          dec A := by
        simp only [step, hb, ↓reduceIte, Function.update_self, Prod.fst_zero, add_zero]
      rw [hv]
      refine ⟨rfl, fun hc _ => ?_⟩
      have h := c2 hc
      rw [show dec A = piT P ω l from (dec_of_syn h.1).trans h.2]
      exact h
    · have hb' : β l = false := by simpa using hb
      obtain ⟨c1, c2⟩ := p4 hb'
      have hv : (step (β l) l (.prep q) 0 (if β l = true then dec A else piT P ω l) sC).v q =
          0 := by
        simp only [step, hb', Bool.false_eq_true, ↓reduceIte, Function.update_self,
          Prod.fst_zero, add_zero]
      rw [hv]
      exact ⟨c2 (gad_single hF hl), fun hc _ => (c1 hc).1⟩
  · intro hΦ q' hq
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    by_cases hb : β l = true
    · exact (p5 hb).1
    · exact ((p4 (by simpa using hb)).1 (hclean hΦ)).2.1
  · intro hΦ
    by_cases hb : β l = true
    · have h := (p5 hb).2 (hclean hΦ)
      refine ⟨by simp only [hb, ↓reduceIte]; exact (dec_of_syn h.1).trans h.2, ?_⟩
      intro hb'
      rw [hb] at hb'
      exact absurd hb' (by decide)
    · have hb' : β l = false := by simpa using hb
      exact ⟨by simp [hb'], ((p4 hb').1 (hclean hΦ)).2.2⟩

theorem cnot_near {wa wc fD fN : W7} {xa xc : Bool} (b : Bool)
    (h : (Exact wa xa ∧ Exact wc xc ∧ ∃ i x y, fD = sing i x ∧ fN = sing i y) ∨
      (fD = 0 ∧ fN = 0 ∧ ((Near wa xa ∧ Exact wc xc) ∨ (Exact wa xa ∧ Near wc xc)))) :
    Near (wa + (if b then wc else 0) + fD) (xa + if b then xc else 0) ∧
      Near (wc + (if b then 0 else wa) + fN) (xc + if b then 0 else xa) := by
  rcases h with ⟨ha, hc, i, x, y, rfl, rfl⟩ | ⟨rfl, rfl, ⟨ha, hc⟩ | ⟨ha, hc⟩⟩
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨ha.near_add_sing i x, (hc.add ha).near_add_sing i y⟩
    · simp only [↓reduceIte, add_zero]
      exact ⟨(ha.add hc).near_add_sing i x, hc.near_add_sing i y⟩
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨ha, Near.add_exact hc ha⟩
    · simp only [↓reduceIte, add_zero]
      exact ⟨Near.exact_add ha hc, hc.near⟩
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨ha.near, Near.exact_add hc ha⟩
    · simp only [↓reduceIte, add_zero]
      exact ⟨Near.add_exact ha hc, hc⟩

theorem good_cnot (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) (a c : Q)
    (h : a ≠ c) {sC : PSt Q L} {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input F l (.cnot a c h) sC sF tr)
    (hest0 : Φ = ∅ → ∀ q, tr.est q = 0) :
    GadGood β Φ F l (.cnot a c h) sC (step (β l) l (.cnot a c h) 0 (piT P ω l) sC) sF
      (run (ftBasis P β o) (gadProg P l (.cnot a c h)) F ω sF) tr
      (trGad P (β l) l r' tr (.cnot a c h)) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := gad_cnot_x (β := β) (o := o) (F := F) (ω := ω) l a c h sF tr r'
  have hva : (step (β l) l (.cnot a c h) 0 (piT P ω l) sC).v a =
      sC.v a + if β l then sC.v c else 0 := by
    cases β l <;> simp [step, h]
  have hvc : (step (β l) l (.cnot a c h) 0 (piT P ω l) sC).v c =
      sC.v c + if β l then 0 else sC.v a := by
    cases β l <;> simp [step]
  obtain ⟨ina, ena⟩ := hin a (by simp [Op.supp])
  obtain ⟨inc, enc⟩ := hin c (by simp [Op.supp])
  have key : Near (bw sF a + tr.est a + (if β l then bw sF c + tr.est c else 0) + fD (gs P l) F)
        (sC.v a + if β l then sC.v c else 0) ∧
      Near (bw sF c + tr.est c + (if β l then 0 else bw sF a + tr.est a) + fN (gs P l) F)
        (sC.v c + if β l then 0 else sC.v a) := by
    refine cnot_near (β l) ?_
    by_cases hg : Clean F (gs P l)
    · obtain ⟨-, hD, hN, -⟩ := clean_split hg
      refine Or.inr ⟨hD, hN, ?_⟩
      by_cases la : LeadClean F l a
      · exact Or.inr ⟨ena la, inc⟩
      · exact Or.inl ⟨ina, enc ((of_lead hF hl la).2 c (Ne.symm h))⟩
    · exact Or.inl ⟨ena (lead_of_gad hF hl hg a), enc (lead_of_gad hF hl hg c),
        single_coup (gad_single hF hl)⟩
  refine ⟨fun q hq => ?_, fun l' hl' => ?_, fun q hq => ?_, fun hΦ q hq => ?_⟩
  · have ha : q ≠ a := fun he => hq (by simp [Op.supp, he])
    have hc : q ≠ c := fun he => hq (by simp [Op.supp, he])
    obtain ⟨e1, e2⟩ := g1 q ha hc
    refine ⟨e1, e2, ?_⟩
    cases β l <;> simp [step, ha, hc]
  · rw [g2, ← hreg0 l' hl']
    cases β l <;> rfl
  · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [g4, hva]
      refine ⟨key.1, fun hg hlc => ?_⟩
      obtain ⟨-, hD, -, -⟩ := clean_split hg
      rw [hD, add_zero]
      have ea := ena (hlc q)
      have ec := enc (hlc c)
      cases β l
      · simpa using ea
      · simpa using ea.add ec
    · rw [g5, hvc]
      refine ⟨key.2, fun hg hlc => ?_⟩
      obtain ⟨-, -, hN, -⟩ := clean_split hg
      rw [hN, add_zero]
      have ea := ena (hlc a)
      have ec := enc (hlc q)
      cases β l
      · simpa using ec.add ea
      · simpa using ec
  · have h0 := hest0 hΦ
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold trGad
    rcases hq with rfl | rfl <;> split_ifs <;> simp [h0, Function.update_apply]

theorem good_wait (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input F l (.wait q) sC sF tr)
    (hest0 : Φ = ∅ → ∀ q, tr.est q = 0) :
    GadGood β Φ F l (.wait q) sC (step (β l) l (.wait q) 0 (piT P ω l) sC) sF
      (run (ftBasis P β o) (gadProg P l (.wait q)) F ω sF) tr
      (trGad P (β l) l r' tr (.wait q)) := by
  obtain ⟨g1, g2, -, g4⟩ := gad_wait_x (β := β) (o := o) (F := F) (ω := ω) l q sF tr r'
  rw [g2]
  obtain ⟨inq, enq⟩ := hin q (by simp [Op.supp])
  refine ⟨fun q' hq => ?_, fun l' hl' => ?_, fun q' hq => ?_, fun hΦ q' _ => hest0 hΦ q'⟩
  · have hq' : q' ≠ q := by simpa [Op.supp] using hq
    exact ⟨g1 q' hq', rfl, by simp [step]⟩
  · rw [← hreg0 l' hl']
    rfl
  · simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    have hv : (step (β l) l (.wait q') 0 (piT P ω l) sC).v q' = sC.v q' := by simp [step]
    rw [hv, g4]
    by_cases hg : Clean F (gs P l)
    · obtain ⟨-, hD, -, -⟩ := clean_split hg
      rw [hD, add_zero]
      exact ⟨inq, fun _ hlc => enq (hlc q')⟩
    · obtain ⟨i, x, -, hD, -⟩ := single_coup (gad_single hF hl)
      rw [hD, add_right_comm]
      exact ⟨(enq (lead_of_gad hF hl hg q')).near_add_sing i x, fun h => absurd h hg⟩

theorem good_meas (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badX hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (FQ P) (Site P)} {tr : TrSt Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input F l (.meas q) sC sF tr)
    (hest0 : Φ = ∅ → ∀ q, tr.est q = 0)
    (hrG : ∀ g, r' (gs P l g) =
      (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF).r (gs P l g)) :
    ∃ w, GadGood β Φ F l (.meas q) sC (step (β l) l (.meas q) 0 w sC) sF
      (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF) tr (trGad P (β l) l r' tr (.meas q)) ∧
      (Φ = ∅ → w = piT P ω l ∧ ValidGad P (β l) l r' (.meas q)) := by
  have hclean : Φ = ∅ → Clean F (gs P l) := fun hΦ g => hF _ (by simp [hΦ])
  have hd : ∀ c, (Sum.inl q : BN Q L (Lnk P)) ≠ gb l c := fun c he => by simp [gb] at he
  obtain ⟨inq, enq⟩ := hin q (by simp [Op.supp])
  have hloc : ∀ q', q' ≠ q →
      bw (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF) q' = bw sF q' := by
    intro q' hq
    obtain ⟨-, -, -, h4, -⟩ := run_hList (β := ftBasis P β o) (F := F) (ω := ω) (β l) (β l)
      (Sum.inl q) (gb l) (gb_injective l) hd (gs P l) (gs_injective l) (fun g => rfl) sF
    funext i
    exact h4 _ (by simpa using hq) fun c he => by simp [gb] at he
  by_cases hb : β l = true
  · -- an `X` measurement: the data receives a fresh logical bit
    have hβ : ∀ g, ftBasis P β o (gs P l g) = hBasis true true g := fun g => by
      change hBasis (β l) (β l) g = _
      rw [hb]
    obtain ⟨mc, ms⟩ := gad_measX (F := F) (ω := ω) (Sum.inl q) (gb l) (gb_injective l) hd
      (gs P l) (gs_injective l) hβ sF (tr.est q)
    set A : W7 := fun i =>
      (run (ftBasis P β o) (pList (gb l) (gb_injective l) (gs P l ∘ Sum.inl)) F ω sF).v (gb l 0, i)
    have htr : trGad P (β l) l r' tr (.meas q) = tr := by simp [trGad, hb]
    rw [htr]
    have hv : (step (β l) l (.meas q) 0 (dec A) sC).v q = sC.v q + dec A := by
      simp [step, hb]
    refine ⟨dec A, ⟨fun q' hq => ⟨hloc q' (by simpa [Op.supp] using hq), rfl, ?_⟩,
      fun l' hl' => ?_, fun q' hq => ?_, fun hΦ q' _ => hest0 hΦ q'⟩, fun hΦ => ?_⟩
    · have hq' : q' ≠ q := by simpa [Op.supp] using hq
      simp [step, hb, hq']
    · have hne : l' ≠ l := fun he => by rw [he, hb] at hl'; exact absurd hl' (by decide)
      rw [← hreg0 l' hl']
      simp [step, hb]
    · simp only [Op.supp, List.mem_singleton] at hq
      subst hq
      rw [hv]
      by_cases hg : Clean F (gs P l)
      · obtain ⟨hA, hout⟩ := mc hg
        have hdA : dec A = pVal (gs P l ∘ Sum.inl) ω := (dec_of_syn hA.1).trans hA.2
        have hout' : bw (run (ftBasis P β o) (gadProg P l (.meas q')) F ω sF) q' + tr.est q' =
            bw sF q' + tr.est q' + A := hout
        rw [hout', hdA]
        exact ⟨Near.exact_add inq hA, fun _ hlc => (enq (hlc q')).add hA⟩
      · exact ⟨ms (gad_single hF hl) _ (enq (lead_of_gad hF hl hg q')), fun h => absurd h hg⟩
    · have hA := (mc (hclean hΦ)).1
      refine ⟨(dec_of_syn hA.1).trans hA.2, ?_⟩
      simp [ValidGad, hb]
  · -- a `Z` measurement: the decoded record is the bit of the data
    have hb' : β l = false := by simpa using hb
    have hβ : ∀ g, ftBasis P β o (gs P l g) = hBasis false false g := fun g => by
      change hBasis (β l) (β l) g = _
      rw [hb']
    obtain ⟨mc, ms⟩ := gad_measZ (F := F) (ω := ω) (Sum.inl q) (gb l) (gb_injective l) hd
      (gs P l) (gs_injective l) hβ sF (tr.est q)
    have hrec : hRec (gs P l) r' =
        hRec (gs P l) (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF).r :=
      funext fun i => hrG _
    have hprec : pRec (gs P l) r' =
        pRec (gs P l) (run (ftBasis P β o) (gadProg P l (.meas q)) F ω sF).r :=
      funext fun j => funext fun i => hrG _
    have hreg : (trGad P (β l) l r' tr (.meas q)).reg l = sC.v q := by
      simp only [trGad, hb', Bool.false_eq_true, ↓reduceIte, Function.update_self, hrec, hprec]
      by_cases hg : Clean F (gs P l)
      · exact (mc hg).2.1.trans inq
      · exact (ms (gad_single hF hl) _ (enq (lead_of_gad hF hl hg q))).1
    have htr : (trGad P (β l) l r' tr (.meas q)).est = tr.est := by simp [trGad, hb']
    refine ⟨piT P ω l, ⟨fun q' hq => ⟨hloc q' (by simpa [Op.supp] using hq), by rw [htr], ?_⟩,
      fun l' hl' => ?_, fun q' hq => ?_, fun hΦ q' _ => by rw [htr]; exact hest0 hΦ q'⟩,
      fun hΦ => ⟨rfl, fun _ => ?_⟩⟩
    · have hq' : q' ≠ q := by simpa [Op.supp] using hq
      simp [step, hb']
    · by_cases hll : l' = l
      · subst hll
        rw [hreg]
        simp [step, hb']
      · rw [trGad_reg_ne _ _ _ _ _ hll, ← hreg0 l' hl']
        simp [step, hb', hll]
    · simp only [Op.supp, List.mem_singleton] at hq
      subst hq
      rw [htr]
      have hv : (step (β l) l (.meas q') 0 (piT P ω l) sC).v q' = sC.v q' := by simp [step, hb']
      rw [hv]
      by_cases hg : Clean F (gs P l)
      · have h1 : bw (run (ftBasis P β o) (gadProg P l (.meas q')) F ω sF) q' = bw sF q' :=
          (mc hg).1
        rw [h1]
        exact ⟨inq, fun _ hlc => enq (hlc q')⟩
      · exact ⟨(ms (gad_single hF hl) _ (enq (lead_of_gad hF hl hg q'))).2, fun h => absurd h hg⟩
    · obtain ⟨-, -, h3, h4, h5⟩ := mc (hclean hΦ)
      have hsyn : syn (bw sF q) = 0 := by
        have := (enq fun k _ _ a => hF _ (by simp [hΦ]))
        rw [hest0 hΦ q, add_zero] at this
        exact this.1
      refine ⟨by rw [hrec]; exact h3.trans hsyn, by rw [hprec]; exact h4, by rw [hprec]; exact h5⟩

omit [Fintype L] in
/-- A bad location of `C` can be given any outputs by a fault. -/
theorem exists_fault (b : Bool) (l : L) (op : Op Q) (w : Bool) (s : PSt Q L) (dv : Q → Bool)
    (dr : Bool) : ∃ f : PF, (∀ q ∈ op.supp, (step b l op f w s).v q = dv q) ∧
      ∀ q, op = .meas q → b = false → (step b l op f w s).r l = dr := by
  cases op with
  | prep q =>
    refine ⟨((dv q + (if b then w else 0), 0), 0), fun q' hq => ?_, fun _ h => by cases h⟩
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    simp only [step, Function.update_self]
    grind
  | cnot a c h =>
    cases b
    · refine ⟨((dv a + s.v a, dv c + s.v c + s.v a), 0), fun q' hq => ?_, fun _ h => by cases h⟩
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne h,
          Function.update_self]
        grind
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
    · refine ⟨((dv a + s.v a + s.v c, dv c + s.v c), 0), fun q' hq => ?_, fun _ h => by cases h⟩
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [step, ↓reduceIte, Function.update_of_ne h, Function.update_self]
        grind
      · simp only [step, ↓reduceIte, Function.update_self]
        grind
  | meas q =>
    cases b
    · refine ⟨((dv q + s.v q, 0), dr + s.v q), fun q' hq => ?_, fun _ _ _ => ?_⟩
      · simp only [Op.supp, List.mem_singleton] at hq
        subst hq
        simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
      · simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        grind
    · refine ⟨((dv q + s.v q + w, 0), 0), fun q' hq => ?_, fun _ _ h => by cases h⟩
      simp only [Op.supp, List.mem_singleton] at hq
      subst hq
      simp only [step, ↓reduceIte, Function.update_self]
      grind
  | wait q =>
    refine ⟨((dv q + s.v q, 0), 0), fun q' hq => ?_, fun _ h => by cases h⟩
    simp only [Op.supp, List.mem_singleton] at hq
    subst hq
    simp only [step, Function.update_self]
    grind

omit [Fintype L] in
theorem step_r_self (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L)
    (h : ∀ q, op = .meas q → b = true) : (step b l op f w s).r l = s.r l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => cases b <;> rfl

omit [Fintype L] in
theorem trGad_reg_self (b : Bool) (l : L) (r : Site P → Bool) (tr : TrSt Q L) (op : Op Q)
    (h : ∀ q, op = .meas q → b = true) : (trGad P b l r tr op).reg l = tr.reg l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => cases b <;> rfl

omit [Fintype L] in
theorem mem_ecsOf_of {l : L} {qs : List Q} {k : Lnk P} (hk : k.val.1 = l) (hq : k.val.2 ∈ qs)
    (a : Bool × HLoc) : (DagExRec.Site.ec k a : Site P) ∈ (ecsOf P l qs).map Prod.fst := by
  obtain ⟨⟨l', q⟩, hkl⟩ := k
  simp only at hk hq
  subst hk
  have hs : (DagExRec.Site.ec (⟨(l', q), hkl⟩ : Lnk P) a : Site P) ∈
      (ecProg P ⟨(l', q), hkl⟩).map Prod.fst := by
    rw [ecProg_fst, List.mem_append]
    obtain ⟨h, g⟩ := a
    cases h
    · exact Or.inl (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
  obtain ⟨y, hy, hye⟩ := List.mem_map.mp hs
  refine List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨q, hq, ?_⟩, hye⟩
  rw [dite_eq_left hkl]
  exact hy

variable (o) in
/-- The records of the block of a location are valid. -/
def ValidBlock (x : L × Op Q) (r : Site P → Bool) : Prop :=
  ValidGad P (β x.1) x.1 r x.2 ∧ ∀ q ∈ x.2.supp, ∀ hk, ValidEC o ⟨(x.1, q), hk⟩ r

/-- **One step of Lemma 14.5** (with Theorem 14.1 for a good exRec): the invariant is kept through
a location of `C` and its block in `FT(C)`; a good location is ideal in `C` (with the fresh bit
`w` of its tape), a bad one gets the outputs decoded from `FT(C)` as its fault. -/
theorem inv_step (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L} {sF : PSt (FQ P) (Site P)}
    {tr : TrSt Q L} {r' : Site P → Bool} (hinv : Inv hP β Φ F ((l, op) :: rest) sC sF tr)
    (hrB : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
      r' s = (run (ftBasis P β o) (blockProg P (l, op)) F ω sF).r s) :
    ∃ f : PF, ∃ w : Bool, (l ∉ badX hP Φ → f = 0) ∧
      (Φ = ∅ → w = piT P ω l ∧ ValidBlock (β := β) o (l, op) r') ∧
      Inv hP β Φ F rest (step (β l) l op f w sC) (run (ftBasis P β o) (blockProg P (l, op)) F ω sF)
        (trStep P β o r' tr (l, op)) := by
  set sG := run (ftBasis P β o) (gadProg P l op) F ω sF
  set trG := trGad P (β l) l r' tr op
  have hblk : run (ftBasis P β o) (blockProg P (l, op)) F ω sF =
      run (ftBasis P β o) (ecsOf P l op.supp) F ω sG := by
    rw [blockProg, run_append]
  have htr : trStep P β o r' tr (l, op) = trEcs P o l r' trG op.supp := rfl
  rw [hblk, htr]
  rw [hblk] at hrB
  have hmemE : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp →
      (DagExRec.Site.ec k a : Site P) ∈ (blockProg P (l, op)).map Prod.fst := by
    intro k a hk hq
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq a)
  have hmemG : ∀ g, gs P l g ∈ (blockProg P (l, op)).map Prod.fst := by
    intro g
    rw [blockProg_fst, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨g, mem_hLabels g, rfl⟩)
  have hr : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → r' (DagExRec.Site.ec k a) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (DagExRec.Site.ec k a) :=
    fun k a hk hq => hrB _ (hmemE k a hk hq)
  obtain ⟨-, -, E3, -⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  have hrG : ∀ g, r' (gs P l g) = sG.r (gs P l g) := by
    intro g
    rw [hrB _ (hmemG g)]
    exact E3 _ fun k a _ _ => (DagExRec.Site.ec_ne_gad _ _ _ _).symm
  have hreg0 := hinv.1
  have hest0 := hinv.2.2
  by_cases hl : l ∈ badX hP Φ
  · -- a bad location: `C` gets the decoded outputs as its fault
    obtain ⟨f, hf1, hf2⟩ := exists_fault (β l) l op (piT P ω l) sC
      (fun q => dec (bw (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG) q +
        (trEcs P o l r' trG op.supp).est q)) (trG.reg l)
    refine ⟨f, piT P ω l, fun h => absurd hl h, fun hΦ => ?_, ?_⟩
    · subst hΦ
      have h0 : badX hP (∅ : Finset (Site P)) = ∅ := (wir hP).bad_empty 1
      rw [h0] at hl
      exact absurd hl (Finset.notMem_empty l)
    have hlocG : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q := by
      intro q hq
      cases op with
      | prep q₀ =>
        have hq' : q ≠ q₀ := by simpa [Op.supp] using hq
        exact (gad_prep_x (β := β) (o := o) (F := F) (ω := ω) l q₀ sF tr r' hrG).1 q hq'
      | cnot a c h =>
        have ha : q ≠ a := fun he => hq (by simp [Op.supp, he])
        have hc : q ≠ c := fun he => hq (by simp [Op.supp, he])
        exact (gad_cnot_x (β := β) (o := o) (F := F) (ω := ω) l a c h sF tr r').1 q ha hc
      | meas q₀ =>
        refine ⟨?_, by simp only [trG, trGad]; split_ifs <;> rfl⟩
        obtain ⟨-, -, -, h4, -⟩ := run_hList (β := ftBasis P β o) (F := F) (ω := ω) (β l)
          (β l) (Sum.inl q₀) (gb l) (gb_injective l) (fun c he => by simp [gb] at he) (gs P l)
          (gs_injective l) (fun g => rfl) sF
        funext i
        exact h4 _ (by simpa [Op.supp] using hq) fun c he => by simp [gb] at he
      | wait q₀ =>
        have hq' : q ≠ q₀ := by simpa [Op.supp] using hq
        exact ⟨(gad_wait_x (β := β) (o := o) (F := F) (ω := ω) l q₀ sF tr r').1 q hq', rfl⟩
    refine finish_bad hpre hl hinv (fun q hq => ⟨(hlocG q hq).1, (hlocG q hq).2,
      step_v_of_notMem hq⟩) (fun l' hl' => ?_) (fun q hq _ => hf1 q hq) hr
    · by_cases hll : l' = l
      · subst hll
        by_cases hm : ∃ q, op = .meas q ∧ β l' = false
        · obtain ⟨q, hq, hb⟩ := hm
          exact hf2 q hq hb
        · have hm' : ∀ q, op = .meas q → β l' = true := fun q hq => by
            by_contra hb
            exact hm ⟨q, hq, by simpa using hb⟩
          rw [step_r_self _ _ _ _ _ _ hm', trGad_reg_self _ _ _ _ _ hm', hreg0 l' hl']
      · rw [step_r_of_ne hll, trGad_reg_ne _ _ _ _ _ hll, hreg0 l' hl']
  · -- a good location: `C` is ideal
    have hin : Input F l op sC sF tr := fun q hq => by
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some l := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq]
      exact hinv.2.1 q l hfu hl
    have fin := fun {sC' : PSt Q L} (hg : GadGood β Φ F l op sC sC' sF sG tr trG) =>
      finish_good (o := o) (ω := ω) hF hpre hl hinv hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hr
    cases op with
    | prep q =>
      obtain ⟨w, hg, hw⟩ := good_prep (o := o) hF hl q hreg0 hrG
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hΦ => ⟨(hw hΦ).1, (hw hΦ).2, h2 hΦ⟩, h1⟩
    | cnot a c h =>
      obtain ⟨h1, h2⟩ := fin (good_cnot (o := o) (ω := ω) (r' := r') hF hl a c h hreg0 hin hest0)
      exact ⟨0, piT P ω l, fun _ => rfl, fun hΦ => ⟨rfl, trivial, h2 hΦ⟩, h1⟩
    | meas q =>
      obtain ⟨w, hg, hw⟩ := good_meas (o := o) hF hl q hreg0 hin hest0 hrG
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hΦ => ⟨(hw hΦ).1, (hw hΦ).2, h2 hΦ⟩, h1⟩
    | wait q =>
      obtain ⟨h1, h2⟩ := fin (good_wait (o := o) (ω := ω) (r' := r') hF hl q hreg0 hin hest0)
      exact ⟨0, piT P ω l, fun _ => rfl, fun hΦ => ⟨rfl, trivial, h2 hΦ⟩, h1⟩

/-- **Lemma 14.5 along the circuit** (X picture): from a state triple satisfying the invariant
before the locations `rest`, the run of `C` with faults at bad locations only (and the tape `τ`)
has the decoded record of `FT(C)` as its record; without faults (`Φ = ∅`) the tape is `piT` and
the records are valid. -/
theorem exists_run_x (hF : ∀ s, s ∉ Φ → F s = 0) (r' : Site P → Bool) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sC : PSt Q L)
      (sF : PSt (FQ P) (Site P)) (tr : TrSt Q L), Inv hP β Φ F rest sC sF tr →
      r' = (run (ftBasis P β o) (rest.flatMap (blockProg P)) F ω sF).r →
      ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ badX hP Φ → G l = 0) ∧
        (∀ l, β l = false → (run β rest G τ sC).r l = (rest.foldl (trStep P β o r') tr).reg l) ∧
        (Φ = ∅ → (∀ x ∈ rest, τ x.1 = piT P ω x.1) ∧ ∀ x ∈ rest, ValidBlock (β := β) o x r')
  | [], _, _, sC, sF, tr, hinv, _ =>
    ⟨0, fun _ => false, fun _ _ => rfl, fun l hl => hinv.1 l hl, fun _ => ⟨by simp, by simp⟩⟩
  | (l, op) :: rest, pre, hpre, sC, sF, tr, hinv, hr' => by
    have hlrest := (link_facts hP hpre).2.2
    have hrB : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
        r' s = (run (ftBasis P β o) (blockProg P (l, op)) F ω sF).r s := by
      intro s hs
      rw [hr', List.flatMap_cons, run_append, run_r_of_notMem]
      intro hm
      rw [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨y, hy, hsy⟩ := hm
      have h1 : owner P s = l := owner_of_mem_block hs
      have h2 : owner P s = y.1 := owner_of_mem_block hsy
      exact hlrest (List.mem_map.mpr ⟨y, hy, h2.symm.trans h1⟩)
    obtain ⟨f, w, hf, hw, hinv'⟩ := inv_step (o := o) (ω := ω) hF hpre hinv hrB
    obtain ⟨G, τ, hG, hrun, hid⟩ := exists_run_x hF r' rest (pre ++ [(l, op)])
      (by simpa using hpre) _ _ _ hinv' (by rw [hr', List.flatMap_cons, run_append])
    refine ⟨Function.update G l f, Function.update τ l w, fun l' hl' => ?_, fun l' hl' => ?_,
      fun hΦ => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · by_cases h : l' = l
      · subst h
        simp [hf hl']
      · simp [h, hG l' hl']
    · rw [run_cons, List.foldl_cons]
      simp only [Function.update_self]
      rw [run_congr (β' := β) (F' := G) (ω' := τ) fun x hx => ⟨rfl, ?_, ?_⟩]
      · exact hrun l' hl'
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp [this]
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp [this]
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [(hw hΦ).1]
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp only [Function.update_of_ne this]
        exact (hid hΦ).1 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (hw hΦ).2
      · exact (hid hΦ).2 x hx

end Sim

/-! ### The decoder is additive along valid records -/

section Frame

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}
  {o : Bool}

theorem p0est_add (ρ σ : Fin 2 → W7) (h0 : Exact (σ 0) 0) (h1 : Exact (σ 1) 0) :
    p0est (ρ + σ) = p0est ρ := by
  have hs : Exact (σ 0 + σ 1) 0 := by simpa using h0.add h1
  have hiff : Exact ((ρ + σ) 0 + (ρ + σ) 1) 0 ↔ Exact (ρ 0 + ρ 1) 0 := by
    rw [show (ρ + σ) 0 + (ρ + σ) 1 = (σ 0 + σ 1) + (ρ 0 + ρ 1) by
      funext i; simp only [Pi.add_apply]; grind]
    exact exact_add_iff hs _
  have hl : ldr ((ρ + σ) 0) = ldr (ρ 0) := by rw [Pi.add_apply, add_comm, ldr_add_of_exact h0]
  unfold p0est
  split_ifs with h1 h2 h2
  · exact hl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- The trackers of `φ + ρ` (`A`), `φ` (`B`) and `ρ` (`C`) are related additively. -/
def TrRel (A B C : TrSt Q L) : Prop :=
  A.est = B.est ∧ C.est = 0 ∧ A.reg = B.reg + C.reg

theorem trGad_rel (b : Bool) (l : L) (op : Op Q) (φ ρ : Site P → Bool)
    (hv : ValidGad P b l ρ op) {A B C : TrSt Q L} (h : TrRel A B C) :
    TrRel (trGad P b l (φ + ρ) A op) (trGad P b l φ B op) (trGad P b l ρ C op) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | prep q =>
    cases b
    · obtain ⟨v0, v1⟩ := hv rfl
      have hp : pRec (gs P l) (φ + ρ) = pRec (gs P l) φ + pRec (gs P l) ρ := rfl
      refine ⟨?_, ?_, h3⟩
      · simp only [trGad, Bool.false_eq_true, ↓reduceIte, hp, p0est_add _ _ v0 v1, h1]
      · simp only [trGad, Bool.false_eq_true, ↓reduceIte, p0est_of_exact' v0, h2]
        funext q'
        by_cases hq : q' = q <;> simp [hq]
    · refine ⟨?_, ?_, h3⟩
      · simp only [trGad, ↓reduceIte, h1]
      · simp only [trGad, ↓reduceIte, h2]
        funext q'
        by_cases hq : q' = q <;> simp [hq]
  | cnot a c hac =>
    cases b
    · refine ⟨by simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1], ?_, h3⟩
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, h2]
      funext q'
      by_cases hq : q' = c <;> simp [hq]
    · refine ⟨by simp only [trGad, ↓reduceIte, h1], ?_, h3⟩
      simp only [trGad, ↓reduceIte, h2]
      funext q'
      by_cases hq : q' = a <;> simp [hq]
  | meas q =>
    cases b
    · obtain ⟨vs, v0, v1⟩ := hv rfl
      have hp : pRec (gs P l) (φ + ρ) = pRec (gs P l) φ + pRec (gs P l) ρ := rfl
      have hh : hRec (gs P l) (φ + ρ) = hRec (gs P l) φ + hRec (gs P l) ρ := rfl
      refine ⟨by simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1], h2, ?_⟩
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, hp, hh, p0est_add _ _ v0 v1,
        p0est_of_exact' v0, h1, h2, h3]
      funext l'
      by_cases hl : l' = l
      · subst hl
        simp only [Function.update_self, Pi.add_apply, Pi.zero_apply, add_zero]
        rw [show hRec (gs P l') φ + hRec (gs P l') ρ + p0est (pRec (gs P l') φ) + B.est q =
          hRec (gs P l') ρ + (hRec (gs P l') φ + p0est (pRec (gs P l') φ) + B.est q) by
          funext i; simp only [Pi.add_apply]; grind, dec_add_of_syn vs, dec_of_syn vs]
        grind
      · simp [hl]
    · exact ⟨h1, h2, h3⟩
  | wait q => cases b <;> exact ⟨h1, h2, h3⟩

theorem trHalf_rel (t : Bool) (k : Lnk P) (h : Bool) (φ ρ : Site P → Bool)
    (hv : if t then Exact (pRec (es P k h) ρ 0) 0 ∧ Exact (pRec (es P k h) ρ 1) 0
      else syn (hRec (es P k h) ρ) = 0) {A B C : TrSt Q L} (hr : TrRel A B C) :
    TrRel (trHalf P t k h (φ + ρ) A) (trHalf P t k h φ B) (trHalf P t k h ρ C) := by
  obtain ⟨h1, h2, h3⟩ := hr
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv
    have hh : hRec (es P k h) (φ + ρ) = hRec (es P k h) φ + hRec (es P k h) ρ := rfl
    refine ⟨?_, ?_, h3⟩
    · simp only [trHalf, Bool.false_eq_true, ↓reduceIte, hh, h1]
      congr 2
      rw [syn_add, syn_add, syn_add, hv, add_zero]
    · simp only [trHalf, Bool.false_eq_true, ↓reduceIte, h2, Pi.zero_apply, add_zero, hv,
        corr_zero]
      funext q'
      by_cases hq : q' = k.val.2 <;> simp [hq]
  · simp only [↓reduceIte] at hv
    have hp : pRec (es P k h) (φ + ρ) = pRec (es P k h) φ + pRec (es P k h) ρ := rfl
    refine ⟨?_, ?_, h3⟩
    · simp only [trHalf, ↓reduceIte, hp, p0est_add _ _ hv.1 hv.2, h1]
    · simp only [trHalf, ↓reduceIte, h2, p0est_of_exact' hv.1, Pi.zero_apply, add_zero]
      funext q'
      by_cases hq : q' = k.val.2 <;> simp [hq]

theorem trEC_rel (k : Lnk P) (φ ρ : Site P → Bool) (hv : ValidEC o k ρ) {A B C : TrSt Q L}
    (hr : TrRel A B C) : TrRel (trEC P o k (φ + ρ) A) (trEC P o k φ B) (trEC P o k ρ C) := by
  obtain ⟨v0, v1⟩ := hv
  have e0 : o + false = o := by cases o <;> rfl
  have e1 : o + true = o + 1 := rfl
  unfold ValidHalf at v0 v1
  rw [e0] at v0
  rw [e1] at v1
  exact trHalf_rel _ k true φ ρ v1 (trHalf_rel _ k false φ ρ v0 hr)

theorem trEcs_rel (l : L) (φ ρ : Site P → Bool) :
    ∀ (qs : List Q), (∀ q ∈ qs, ∀ hk, ValidEC o ⟨(l, q), hk⟩ ρ) → ∀ {A B C : TrSt Q L},
      TrRel A B C → TrRel (trEcs P o l (φ + ρ) A qs) (trEcs P o l φ B qs) (trEcs P o l ρ C qs)
  | [], _, _, _, _, hr => hr
  | q :: qs, hv, A, B, C, hr => by
    refine trEcs_rel l φ ρ qs (fun q' hq' hk => hv q' (List.mem_cons_of_mem _ hq') hk) ?_
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · simp only [dite_eq_left hk]
      exact trEC_rel _ φ ρ (hv q List.mem_cons_self hk) hr
    · simp only [dite_eq_right hk]
      exact hr

/-- **The decoder is additive along valid records**: on `φ + ρ`, with `ρ` the records of an ideal
run, it tracks the frames of `φ` and decodes the sum of the decoded records. -/
theorem track_add (φ ρ : Site P → Bool) (hv : ∀ x ∈ P, ValidBlock (β := β) o x ρ) :
    (track P β o (φ + ρ)).reg = (track P β o φ).reg + (track P β o ρ).reg := by
  have key : ∀ (xs : List (L × Op Q)), (∀ x ∈ xs, ValidBlock (β := β) o x ρ) →
      ∀ {A B C : TrSt Q L}, TrRel A B C → TrRel (xs.foldl (trStep P β o (φ + ρ)) A)
        (xs.foldl (trStep P β o φ) B) (xs.foldl (trStep P β o ρ) C) := by
    intro xs
    induction xs with
    | nil => exact fun _ _ _ _ h => h
    | cons x xs ih =>
      intro hx A B C hr
      simp only [List.foldl_cons]
      refine ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ?_
      obtain ⟨hg, he⟩ := hx x List.mem_cons_self
      exact trEcs_rel x.1 φ ρ x.2.supp he (trGad_rel _ _ _ φ ρ hg hr)
  exact (key P hv ⟨rfl, rfl, by funext l; simp⟩).2.2

/-- The decoder of the X picture reads only the records of the `Z` measurements of `FT(C)`. -/
theorem track_congr {r r' : Site P → Bool} (h : ∀ s, ftBasis P β o s = false → r s = r' s) :
    track P β o r = track P β o r' := by
  have hg : ∀ (l : L) (g : HLoc), hBasis (β l) (β l) g = false → r (gs P l g) = r' (gs P l g) :=
    fun l g hb => h _ hb
  have he : ∀ (k : Lnk P) (hh : Bool) (g : HLoc), hBasis (o + hh + 1) (o + hh) g = false →
      r (es P k hh g) = r' (es P k hh g) := fun k hh g hb => h _ hb
  have step_eq : ∀ (tr : TrSt Q L) (x : L × Op Q), trStep P β o r tr x = trStep P β o r' tr x := by
    intro tr x
    obtain ⟨l, op⟩ := x
    have hgad : trGad P (β l) l r tr op = trGad P (β l) l r' tr op := by
      cases op with
      | prep q =>
        cases hb : β l
        · have : pRec (gs P l) r = pRec (gs P l) r' := funext fun j => funext fun i =>
            hg l _ (by rw [hb]; rfl)
          simp only [trGad, Bool.false_eq_true, ↓reduceIte, this]
        · simp only [trGad, ↓reduceIte]
      | meas q =>
        cases hb : β l
        · have h1 : pRec (gs P l) r = pRec (gs P l) r' := funext fun j => funext fun i =>
            hg l _ (by rw [hb]; rfl)
          have h2 : hRec (gs P l) r = hRec (gs P l) r' := funext fun i => hg l _ (by rw [hb]; rfl)
          simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1, h2]
        · simp only [trGad, ↓reduceIte]
      | cnot a c hac => simp only [trGad]
      | wait q => simp only [trGad]
    have hhalf : ∀ (t : Bool) (k : Lnk P) (hh : Bool), o + hh = t → ∀ tr' : TrSt Q L,
        trHalf P t k hh r tr' = trHalf P t k hh r' tr' := by
      intro t k hh ht tr'
      cases t
      · have : hRec (es P k hh) r = hRec (es P k hh) r' := funext fun i =>
          he k hh _ (by simp only [hBasis, ht])
        simp only [trHalf, Bool.false_eq_true, ↓reduceIte, this]
      · have : pRec (es P k hh) r = pRec (es P k hh) r' := funext fun j => funext fun i =>
          he k hh _ (by simp only [hBasis, ht]; rfl)
        simp only [trHalf, ↓reduceIte, this]
    have hec : ∀ k tr', trEC P o k r tr' = trEC P o k r' tr' := by
      intro k tr'
      unfold trEC
      rw [hhalf o k false (by cases o <;> rfl), hhalf (o + 1) k true rfl]
    unfold trStep
    rw [hgad]
    unfold trEcs
    suffices H : ∀ (qs : List Q) (t0 : TrSt Q L),
        qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then
          trEC P o ⟨(l, q), h⟩ r tr else tr) t0 =
        qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then
          trEC P o ⟨(l, q), h⟩ r' tr else tr) t0 from H _ _
    intro qs
    induction qs with
    | nil => exact fun _ => by simp only [List.foldl_nil]
    | cons q qs ih =>
      intro t0
      simp only [List.foldl_cons]
      by_cases hk : BitTower.IsLink (skel P) (l, q)
      · rw [dite_eq_left hk, dite_eq_left hk, hec]
        exact ih _
      · rw [dite_eq_right hk, dite_eq_right hk]
        exact ih _
  unfold track
  suffices H : ∀ (xs : List (L × Op Q)) (t0 : TrSt Q L),
      xs.foldl (trStep P β o r) t0 = xs.foldl (trStep P β o r') t0 from H _ _
  intro xs
  induction xs with
  | nil => exact fun _ => by simp only [List.foldl_nil]
  | cons x xs ih =>
    intro t0
    simp only [List.foldl_cons]
    rw [step_eq]
    exact ih _

end Frame

/-! ### One picture, then the circuit -/

section Pic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

theorem inv_init (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (Φ : Finset (Site P))
    (F : Site P → PF) : Inv hP β Φ F P 0 0 ⟨0, 0⟩ := by
  have h0 : ∀ q, bw (0 : PSt (FQ P) (Site P)) q + (0 : Q → W7) q = 0 := fun q => by
    funext i; rfl
  refine ⟨fun _ _ => rfl, fun q j _ _ => ?_, fun _ _ => rfl⟩
  rw [h0]
  exact ⟨exact_zero.near, fun _ => exact_zero⟩

omit [Fintype L] in
/-- A run in a picture ignores the fresh bits of the locations of basis `false`. -/
theorem run_congr_w {β : L → Bool} {P' : List (L × Op Q)} {F : L → PF} {τ τ' : L → Bool}
    (h : ∀ x ∈ P', β x.1 = true → τ x.1 = τ' x.1) (s : PSt Q L) :
    run β P' F τ s = run β P' F τ' s := by
  induction P' generalizing s with
  | nil => rfl
  | cons x P' ih =>
    rw [run_cons, run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    by_cases hb : β x.1 = true
    · rw [h x List.mem_cons_self hb]
    · have hb' : β x.1 = false := by simpa using hb
      obtain ⟨l, op⟩ := x
      simp only at hb' ⊢
      rw [hb']
      cases op <;> rfl

variable (P) in
/-- **The coupling of the tapes**: the fresh logical bit of the gadget of every location, an
additive map of the tape of `FT(C)` onto the tape of `C`. -/
def piHom : (Site P → Bool) →+ (L → Bool) where
  toFun := piT P
  map_zero' := by
    funext l
    simp [piT, pVal, encVal]
  map_add' a b := by
    funext l
    simp only [piT, pVal, encVal, Function.comp_apply, ↓reduceIte, Pi.add_apply]
    grind

omit [Fintype L] in
theorem piHom_surjective : Function.Surjective (piHom P) := by
  intro τ
  refine ⟨fun s => decide (s = gs P (owner P s) (Sum.inl (Sum.inl (0, Sum.inl 2)))) &&
    τ (owner P s), ?_⟩
  funext l
  simp [piHom, piT, pVal, encVal, owner, gs, DagExRec.Site.gad, Bool.add_eq_xor]

omit [DecidableEq Q] [DecidableEq L] [Fintype L] in
theorem pst_zero_add_zero {B L' : Type} : (0 : PSt B L') + 0 = 0 := by
  ext x <;> simp

/-- **Lemma 14.5 and the frame decomposition in one picture**: the decoded record of `FT(C)` (X
picture), for the faults `F` confined to `Φ` and every tape `ω`, is the record of `C` with faults
`G` at the bad locations and the tape `piT ω + h`, where `G` and `h` depend on the faults only. -/
theorem sim_pic (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) {Φ : Finset (Site P)}
    {F : Site P → PF} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : L → PF) (h : L → Bool), (∀ l, l ∉ badX hP Φ → G l = 0) ∧
      ∀ (ω : Site P → Bool) (l : L), β l = false →
        (track P β o (run (ftBasis P β o) (ftProg P) F ω 0).r).reg l =
          (run β P G (piT P ω + h) 0).r l := by
  obtain ⟨G, τ0, hG, hrun0, -⟩ := exists_run_x (hP := hP) (β := β) (o := o) (ω := 0) hF
    (run (ftBasis P β o) (ftProg P) F 0 0).r P [] rfl 0 0 ⟨0, 0⟩ (inv_init hP β Φ F) rfl
  refine ⟨G, τ0, hG, fun ω l hl => ?_⟩
  obtain ⟨G0, τ1, hG0, hrun1, hid⟩ := exists_run_x (hP := hP) (β := β) (o := o) (Φ := ∅)
    (F := 0) (ω := ω) (fun _ _ => rfl) (run (ftBasis P β o) (ftProg P) 0 ω 0).r P [] rfl 0 0
    ⟨0, 0⟩ (inv_init hP β ∅ 0) rfl
  have hbad : badX hP (∅ : Finset (Site P)) = ∅ := (wir hP).bad_empty 1
  have hGz : ∀ l, G0 l = 0 := fun l => hG0 l (by rw [hbad]; exact Finset.notMem_empty l)
  obtain ⟨hτ, hval⟩ := hid rfl
  have hsplit : (run (ftBasis P β o) (ftProg P) F ω 0).r =
      (run (ftBasis P β o) (ftProg P) F 0 0).r + (run (ftBasis P β o) (ftProg P) 0 ω 0).r := by
    have := run_add (ftBasis P β o) (ftProg P) F 0 0 ω (0 : PSt (FQ P) (Site P)) 0
    simp only [add_zero, zero_add, pst_zero_add_zero] at this
    rw [this]
    rfl
  rw [hsplit, track_add _ _ hval, Pi.add_apply]
  have e0 : (track P β o (run (ftBasis P β o) (ftProg P) F 0 0).r).reg l =
      (run β P G τ0 0).r l := (hrun0 l hl).symm
  have e1 : (track P β o (run (ftBasis P β o) (ftProg P) 0 ω 0).r).reg l =
      (run β P 0 (piT P ω) 0).r l :=
    (hrun1 l hl).symm.trans (congrArg (fun s : PSt Q L => s.r l)
      (run_congr (β := β) (β' := β) (P := P) (F := G0) (F' := 0) (ω := τ1) (ω' := piT P ω)
        (fun x hx => ⟨rfl, hGz x.1, hτ x hx⟩) 0))
  rw [e0, e1]
  have := run_add β P G 0 τ0 (piT P ω) (0 : PSt Q L) 0
  simp only [add_zero, pst_zero_add_zero] at this
  rw [add_comm (piT P ω), this]
  rfl

end Pic

section Circ

variable {Out : Type}

theorem ft_readout (o : Bool) (C : Circuit Out) (r : (ft o C).L → Bool) :
    (ft o C).readout r = C.readout fun l =>
      if C.basis l then (track C.prog (fun l => !C.basis l) (!o) r).reg l
      else (track C.prog C.basis o r).reg l := rfl

/-- **The outcome of `FT(C)`**: the readout of `C` on the record decoded from the X picture (for
the `Z` measurements) and from the Z picture, which is the X picture of the dual (for the `X`
measurements). -/
theorem ft_outcome (o : Bool) (C : Circuit Out) (F : (ft o C).L → Fault)
    (ω : (ft o C).L → Bool) : (ft o C).outcome F ω = C.readout fun l =>
      if C.basis l then (track C.prog (fun l => !C.basis l) (!o)
        (run (ftBasis C.prog (fun l => !C.basis l) (!o)) (ftProg C.prog) (fun s => (F s).2) ω
          0).r).reg l
      else (track C.prog C.basis o (run (ftBasis C.prog C.basis o) (ftProg C.prog)
        (fun s => (F s).1) ω 0).r).reg l := by
  have hdual : (fun s => !(ft o C).basis s) = ftBasis C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (ftBasis_dual C.prog C.basis o s).symm
  have hz : (ft o C).zRun F ω =
      run (ftBasis C.prog (fun l => !C.basis l) (!o)) (ftProg C.prog) (fun s => (F s).2) ω 0 :=
    by rw [Circuit.zRun, hdual]; rfl
  have hx : (ft o C).xRun F ω =
      run (ftBasis C.prog C.basis o) (ftProg C.prog) (fun s => (F s).1) ω 0 := rfl
  have tz : track C.prog (fun l => !C.basis l) (!o) ((ft o C).record F ω) =
      track C.prog (fun l => !C.basis l) (!o) (run (ftBasis C.prog (fun l => !C.basis l) (!o))
        (ftProg C.prog) (fun s => (F s).2) ω 0).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = true := by
      rw [ftBasis_dual] at hs
      have h2 : ftBasis C.prog C.basis o s = true := by simpa using hs
      exact h2
    simp only [Circuit.record, hb, ↓reduceIte, hz]
  have tx : track C.prog C.basis o ((ft o C).record F ω) = track C.prog C.basis o
      (run (ftBasis C.prog C.basis o) (ftProg C.prog) (fun s => (F s).1) ω 0).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = false := hs
    simp only [Circuit.record, hb, Bool.false_eq_true, ↓reduceIte, hx]
  rw [Circuit.outcome, ft_readout, tz, tx]

/-- **Lemma 14.5 for CSS circuits and the Steane code** (both pictures, with the frame
decomposition): for every fault path `Φ` of `FT(C)` and Pauli faults `F` confined to it, there
are Pauli faults `G` of `C` confined to the bad locations (Procedure 14.1, Definition 14.4,
`t = 1`) and a tape shift `h` such that for every random tape `ω` of `FT(C)` the outcome of
`FT(C)` is the outcome of `C` with the faults `G` and the tape `piHom ω + h`. -/
theorem exists_sim (o : Bool) (C : Circuit Out) {Φ : Finset (ft o C).L}
    {F : (ft o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badX C.nodup Φ → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω, (ft o C).outcome F ω = C.outcome G (piHom C.prog ω + h) := by
  obtain ⟨Gx, hx, cx, ex⟩ := sim_pic C.nodup C.basis o (Φ := Φ) (F := fun s => (F s).1)
    fun s hs => by rw [hF s hs]; rfl
  obtain ⟨Gz, hz, cz, ez⟩ := sim_pic C.nodup (fun l => !C.basis l) (!o) (Φ := Φ)
    (F := fun s => (F s).2) fun s hs => by rw [hF s hs]; rfl
  refine ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then hx l else hz l, fun ω => ?_⟩
  rw [ft_outcome]
  unfold Circuit.outcome
  congr 1
  funext l
  simp only [Circuit.record, Circuit.xRun, Circuit.zRun]
  split_ifs with hb
  · rw [ez ω l (by simp [hb])]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    have : C.basis x.1 = false := by simpa using hx'
    simp [piHom, this]
  · rw [ex ω l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    simp [piHom, hx']

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for CSS circuits and the Steane code** (Gottesman, Lemma 14.5 and
Theorem 14.6, `t = 1`): `FT(C)` and `C` form a `LevelReduction`, the bad locations being those of
Procedure 14.1 with the criterion of Definition 14.4 and the malignant sets of a location the
pairs of locations of its exRec. -/
noncomputable def levelReduction (o : Bool) (C : Circuit Out) :
    LevelReduction (noisy (ft o C)) (noisy C) where
  bad Φ := badX C.nodup Φ
  malignant j :=
    ((wir C.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j fun _ => false).powersetCard 2
  sim {Φ} F := by
    obtain ⟨G, hG, h, hout⟩ := exists_sim o C (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((ft o C).outcome F.val)
    have e : (ft o C).outcome F.val = fun ω : Site C.prog → Bool =>
        C.outcome G (piHom C.prog ω + h) := funext hout
    rw [e]
    exact (lawOf_comp_add (piHom C.prog) piHom_surjective h (C.outcome G)).symm
  exists_disjoint_witness Φ := (wir C.nodup).exists_disjoint_witness_full (t := 1) Φ

/-- Without faults, `FT(C)` has the ideal outcome distribution of `C`. -/
theorem ideal_ft (o : Bool) (C : Circuit Out) : (noisy (ft o C)).ideal = (noisy C).ideal := by
  obtain ⟨G, hG, h, hout⟩ := exists_sim o C (Φ := ∅) (F := 0) fun _ _ => rfl
  have hbad : badX C.nodup (∅ : Finset (ft o C).L) = ∅ := (wir C.nodup).bad_empty 1
  have hG0 : G = 0 := funext fun l => hG l (by rw [hbad]; exact Finset.notMem_empty l)
  change lawOf ((ft o C).outcome 0) = lawOf (C.outcome 0)
  have e : (ft o C).outcome 0 = fun ω : Site C.prog → Bool =>
      C.outcome G (piHom C.prog ω + h) := funext hout
  rw [e, ← hG0]
  exact lawOf_comp_add (piHom C.prog) piHom_surjective h (C.outcome G)

end Circ

/-! ### The tower and the threshold theorem -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The concatenated tower** (Gottesman, Definition 14.9): `C_0 = C` and `C_{k+1} = FT(C_k)`, the
level `k + 1` simulating the level `k` with the Steane code. Every level is a CSS circuit. -/
noncomputable def tower (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => ft false (tower C k)

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_zero (C : Circuit Out) : tower C 0 = C := rfl

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_succ (C : Circuit Out) (k : ℕ) : tower C (k + 1) = ft false (tower C k) := rfl

/-- The threshold `p_th = 1 / C(A, 2)` of the tower, `A = 810` (eq. (14.50) with `t = 1`). -/
noncomputable abbrev towerThreshold : ℝ :=
  thresholdRate ((810 : ℕ).choose 2) 1

theorem towerThreshold_eq : towerThreshold = 1 / 327645 := by
  rw [towerThreshold, thresholdRate]
  norm_num [Nat.choose_two_right]

/-- Every level of the tower computes, without faults, the ideal outcome distribution of the
original circuit. -/
theorem noisy_tower_ideal (C : Circuit Out) (l : ℕ) :
    (noisy (tower C l)).ideal = (noisy C).ideal := by
  induction l with
  | zero => rfl
  | succ l ih => rw [tower_succ, ideal_ft, ih]

omit [DecidableEq Out] [Fintype Out] in
/-- **The overhead of the tower**: the level `l` has at most `450 ^ l` times as many locations as
the original circuit. -/
theorem card_tower_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (tower C l).L ≤ 450 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (tower C k).L) (fun k => card_ft_le false (tower C k)) l

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for CSS circuits and the Steane code, unconditionally** (Gottesman, p. 273,
with eqs. (14.49), (14.50), (14.57), `t = 1`). Let `C` be any CSS circuit with `T` locations and
`0 ≤ p ≤ p_th = 1 / C(810, 2) = 1 / 327645`. Under every adversarial local stochastic noise of
rate at most `p` (Pauli faults) on the level `l` simulation of `C`, the outcome distribution is
within `T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal outcome distribution of `C` (a
distribution, not a point). No level reduction is assumed: every level is
`CSSTower.levelReduction`. -/
theorem tower_statDist_le (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (tower C k).L) (A := 810)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) one_ne_zero
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp l ν hν

/-- **Theorem 10.4 for CSS circuits and the Steane code, unconditionally** (Gottesman, p. 173):
every physical rate below `p_th = 1 / 327645` is tolerated: for every `ε > 0`, all high enough
levels of the tower are `ε`-close to the ideal outcome distribution of `C` under every adversarial
local stochastic noise of rate `p`. -/
theorem tower_toleratesRate (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => noisy (tower C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (tower C k).L) (A := 810)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) one_ne_zero
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp

/-- **The threshold theorem with the numbers**: for `p ≤ 1 / 327645`, the level `l` simulation of
a CSS circuit `C` with `T` locations is within `T * (1 / 327645) * (327645 p) ^ (2 ^ l)` of the
ideal outcome distribution of `C`. -/
theorem tower_statDist_le' (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  have h := tower_statDist_le C hp0 (towerThreshold_eq ▸ hp) l ν hν
  rw [towerThreshold_eq] at h
  convert h using 4
  ring

/-- **The Bell circuit under the tower**: for `p ≤ 1 / 327645`, the level `l` simulation of the
Bell circuit (`|+⟩`, `|0⟩`, `CNOT`, two `Z` measurements) outputs `(0, 0)` and `(1, 1)` with
probability `1 / 2` each, up to `5 * (1 / 327645) * (327645 p) ^ (2 ^ l)` in statistical
distance, under every adversarial local stochastic noise of rate `p`: the ideal outcome is
random. -/
theorem bell_tower (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645) (l : ℕ)
    (ν : AdvNoise (noisy (tower bell l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤
      5 * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  have h := tower_statDist_le' bell hp0 hp l ν hν
  rwa [bell_ideal, show Fintype.card bell.L = 5 from rfl, Nat.cast_ofNat] at h

end Tower

end CSSTower
