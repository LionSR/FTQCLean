/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShorTowerGadgets

/-!
# The threshold theorem for CSS circuits with the Bacon–Shor code

This file proves Lemma 14.5 of Gottesman for the simulation `FT(C)` of
`FTQCLean.FT.Tower.BaconShorTower` (the `[[9, 1, 3]]` Bacon–Shor subsystem code with the
Aliferis–Cross gauge-check EC gadget), with the frame decomposition, and concatenates it into an
unconditional threshold theorem: the level `l` simulation of any CSS circuit is within
`T * p_th * (p / p_th) ^ (2 ^ l)` of its ideal outcome distribution under every adversarial
local stochastic Pauli noise of rate `p ≤ p_th = 1 / C(399, 2) = 1 / 79401`.

## The argument in one picture

In the X picture of orientation `o`, the state of a data block is its logical word `lp o`
(three line parities), corrected by the frame `est` of the decoder; the gauge degrees of freedom
never enter. The invariant `BSTower.Inv` says, on every qubit whose next location is good, that
the corrected word decodes by majority to the bit of `C` (`Near3`), and is exactly its codeword
(`Exact3`) when the leading EC gadget is fault-free.

* **The EC gadget** (`BSTower.ec_x`): fault-free, it maps any input to the codeword of its
  majority (the error-correction property, ECRP); with one fault, it maps a codeword to a word
  within one error of it (ECCP). This is where the two rounds matter: a faulty first round is
  either ignored (no syndrome) or overridden by the clean second round.
* **The gadgets** (`BSTower.good_prep`, `BSTower.good_cnot`, `BSTower.good_meas`,
  `BSTower.good_wait`): one fault leaves at most one error; a fresh logical bit (`|+̄⟩`, `X`
  measurement) absorbs any error.
* A bad location of `C` gets the decoded outputs as its fault (`BSTower.inv_step`); the decoder
  is additive along the records of an ideal run (`BSTower.track_add`), which gives the frame
  decomposition and the law of the outcome (`BSTower.exists_sim`).

## Main statements

* `BSTower.exists_sim`, `BSTower.levelReduction`: Lemma 14.5 / Theorem 14.6 (`t = 1`) for the
  Bacon–Shor simulation, both pictures, as a `LevelReduction`.
* `BSTower.tower_statDist_le`, `BSTower.tower_toleratesRate`: Theorems 14.7 and 10.4 for CSS
  circuits with the concatenated Bacon–Shor code, unconditionally;
  `BSTower.card_tower_le`: the level `l` has at most `207 ^ l` times as many locations.
* `BSTower.bell_tower`: the Bell circuit under the tower.

## Restrictions

The circuits are CSS circuits (preparations and measurements in the `Z` and `X` bases, `CNOT`,
wait), and the semantics is the phase-space (Pauli-frame) model of `CSSTower`: a run is linear in
the faults and the tape, and an outcome distribution is the law of the readout over a uniform
tape. The code is the `3 × 3` Bacon–Shor code only, with `t = 1`.

Source: P. Aliferis, A. W. Cross, Phys. Rev. Lett. 98, 220502 (2007); D. Gottesman, *Surviving
as a Quantum Computer in a Classical World* (draft of 2026), Section 18.3, Lemma 14.5,
Theorems 14.6, 14.7 and 10.4, eqs. (14.49), (14.50), (14.57).
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BSTower

open CSSTower PhaseTower

/-! ### Words near a codeword -/

/-- The word `w` is the codeword of `x`. -/
def Exact3 (w : W3) (x : Bool) : Prop := w = cst3 x

/-- The word `w` decodes by majority to `x`: it is within one error of the codeword of `x`. -/
def Near3 (w : W3) (x : Bool) : Prop := maj3 w = x

theorem Exact3.near {w : W3} {x : Bool} (h : Exact3 w x) : Near3 w x := by
  rw [Exact3] at h
  rw [Near3, h, maj3_cst3]

theorem Exact3.near_add {w e : W3} {x : Bool} (h : Exact3 w x) (he : maj3 e = false) :
    Near3 (w + e) x := by
  rw [Exact3] at h
  rw [Near3, h, add_comm, maj3_add_cst3, he]
  cases x <;> rfl

theorem Exact3.add {w w' : W3} {x x' : Bool} (h : Exact3 w x) (h' : Exact3 w' x') :
    Exact3 (w + w') (x + x') := by
  rw [Exact3] at h h' ⊢
  rw [h, h']
  rfl

theorem Near3.add_exact {w w' : W3} {x x' : Bool} (h : Near3 w x) (h' : Exact3 w' x') :
    Near3 (w + w') (x + x') := by
  rw [Exact3] at h'
  rw [Near3] at h ⊢
  rw [h', maj3_add_cst3, h]

theorem Near3.exact_add {w w' : W3} {x x' : Bool} (h : Exact3 w x) (h' : Near3 w' x') :
    Near3 (w + w') (x + x') := by
  rw [add_comm w, add_comm x]
  exact h'.add_exact h

/-! ### The decoder of the EC gadget on one block -/

/-- **The frame after the EC gadget** (Aliferis–Cross): if the first syndrome `σ₀`, corrected by
the frame `t`, is trivial nothing is done; otherwise the frame is moved by the correction of the
second syndrome `σ₁`. -/
def ecEst (σ₀ σ₁ : Fin 2 → Bool) (t : W3) : W3 :=
  if σ₀ + synW t = 0 then t else t + corrS (σ₁ + synW t)

theorem synW_zero : synW 0 = 0 := synW_cst3 false

theorem ecEst_zero (σ : Fin 2 → Bool) : ecEst 0 σ 0 = 0 := by
  rw [ecEst, ite_eq_left (by rw [synW_zero, add_zero])]

/-- **Fault-free EC**: any input goes to the codeword of its majority. -/
theorem ec_clean (u t : W3) : u + ecEst (synW u) (synW u) t = cst3 (maj3 (u + t)) := by
  unfold ecEst
  split_ifs with h
  · rw [← synW_add] at h
    exact eq_cst3_of_synW _ h
  · rw [← synW_add, ← add_assoc]
    exact add_corrS_synW _

/-- **One fault in the first round**: a codeword stays within one error. -/
theorem ec_single0 (u t e₀ : W3) (σ₀ : Fin 2 → Bool) (x : Bool) (hx : u + t = cst3 x)
    (he : maj3 e₀ = false) : maj3 (u + e₀ + ecEst σ₀ (synW (u + e₀)) t) = x := by
  have e : u + e₀ + t = cst3 x + e₀ := by rw [add_right_comm, hx]
  unfold ecEst
  split_ifs with h
  · rw [e, add_comm, maj3_add_cst3, he]
    cases x <;> rfl
  · rw [← synW_add, ← add_assoc, e, synW_add, synW_cst3, zero_add, add_assoc,
      add_corrS_of_small _ he, add_zero, maj3_cst3]

/-- **One fault in the second round**: the first round sees no syndrome, and a codeword stays
within one error. -/
theorem ec_single1 (u t e₁ : W3) (σ₁ : Fin 2 → Bool) (x : Bool) (hx : u + t = cst3 x)
    (he : maj3 e₁ = false) : maj3 (u + e₁ + ecEst (synW u) σ₁ t) = x := by
  have h0 : synW u + synW t = 0 := by rw [← synW_add, hx, synW_cst3]
  rw [ecEst, ite_eq_left h0, add_right_comm, hx, add_comm, maj3_add_cst3, he]
  cases x <;> rfl

theorem fin2_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

/-! ### The EC gadget placed in `FT(C)` -/

section EC

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {β : L → Bool} {o : Bool} {F : Site P → PF} {ω : Site P → Bool}

/-- The data block `q`, corrected by the frame of the decoder. -/
def cw (o : Bool) (s : PSt (BQ P) (Site P)) (tr : TrZ Q L) (q : Q) : W3 :=
  lp o (bw s q) + tr.est q

variable (F) in
/-- The EC gadget of `k` is fault-free. -/
def EClean (k : Lnk P) : Prop :=
  ∀ e, F (es P k e) = 0

variable (o) in
/-- The records of the EC gadget of `k` are those of an ideal run on a codeword. -/
def ValidEC (k : Lnk P) (r : Site P → Bool) : Prop :=
  eSyn P o k 0 r = 0 ∧ eSyn P o k 1 r = 0

theorem trEC_est_self (k : Lnk P) (r : Site P → Bool) (tr : TrZ Q L) :
    (trEC P o k r tr).est k.val.2 = ecEst (eSyn P o k 0 r) (eSyn P o k 1 r) (tr.est k.val.2) := by
  unfold trEC ecEst
  split_ifs <;> simp

theorem trEC_est_ne (k : Lnk P) (r : Site P → Bool) (tr : TrZ Q L) {q : Q} (hq : q ≠ k.val.2) :
    (trEC P o k r tr).est q = tr.est q := by
  unfold trEC
  split_ifs <;> simp [Function.update_of_ne hq]

theorem trEC_reg (k : Lnk P) (r : Site P → Bool) (tr : TrZ Q L) :
    (trEC P o k r tr).reg = tr.reg := by
  unfold trEC
  split_ifs <;> rfl

theorem eSyn_congr (k : Lnk P) (rd : Fin 2) {r r' : Site P → Bool}
    (h : ∀ e : ELab, e.1.1 = rd → r (es P k e) = r' (es P k e)) :
    eSyn P o k rd r = eSyn P o k rd r' := by
  funext i
  simp only [eSyn, rSyn]
  rw [h ((rd, o, i, 0), 3) rfl, h ((rd, o, i, 1), 3) rfl, h ((rd, o, i, 2), 3) rfl]

/-- **The EC gadget of the link `k`** in the X picture: fault-free, the data block corrected by
the tracked frame becomes the codeword of the majority of its input, and on an ideal codeword
the frame is kept and the records are valid; with at most one fault a codeword input stays
within one error. It acts on its data block, its ancillas and its records only. -/
theorem ec_x (k : Lnk P) (s : PSt (BQ P) (Site P)) (tr : TrZ Q L) (r' : Site P → Bool)
    (hr : ∀ e, r' (es P k e) = (run (ftBasis P β o) (ecProg P k) F ω s).r (es P k e)) :
    (∀ q', q' ≠ k.val.2 → bw (run (ftBasis P β o) (ecProg P k) F ω s) q' = bw s q') ∧
    (∀ q', q' ≠ k.val.2 → (trEC P o k r' tr).est q' = tr.est q') ∧
    (trEC P o k r' tr).reg = tr.reg ∧
    (∀ l', (∀ e, l' ≠ es P k e) → (run (ftBasis P β o) (ecProg P k) F ω s).r l' = s.r l') ∧
    (EClean F k →
      Exact3 (cw o (run (ftBasis P β o) (ecProg P k) F ω s) (trEC P o k r' tr) k.val.2)
        (maj3 (cw o s tr k.val.2)) ∧
      (tr.est k.val.2 = 0 → synW (lp o (bw s k.val.2)) = 0 →
        (trEC P o k r' tr).est k.val.2 = 0 ∧ ValidEC o k r')) ∧
    (SingleOn F (es P k) → ∀ x, Exact3 (cw o s tr k.val.2) x →
      Near3 (cw o (run (ftBasis P β o) (ecProg P k) F ω s) (trEC P o k r' tr) k.val.2) x) := by
  have hβ : ∀ e, ftBasis P β o (es P k e) = ecBasisL o e := fun _ => rfl
  set s1 := run (ftBasis P β o) (rProg P k 0) F ω s
  have hs : run (ftBasis P β o) (ecProg P k) F ω s = run (ftBasis P β o) (rProg P k 1) F ω s1 := by
    rw [ecProg_eq, run_append]
  rw [hs] at hr ⊢
  obtain ⟨a1, a2, a3, a4⟩ := round_x (F := F) (ω := ω) o k 0 hβ s
  obtain ⟨b1, b2, b3, b4⟩ := round_x (F := F) (ω := ω) o k 1 hβ s1
  set s2 := run (ftBasis P β o) (rProg P k 1) F ω s1
  have hr0 : eSyn P o k 0 r' = rSyn o 0 (fun e => s1.r (es P k e)) := by
    refine eSyn_congr k 0 fun e he => ?_
    rw [hr e]
    refine b4 _ fun e' he' h => ?_
    have := es_injective P k h
    subst this
    rw [he] at he'
    exact absurd he' (by decide)
  have hr1 : eSyn P o k 1 r' = rSyn o 1 (fun e => s2.r (es P k e)) :=
    eSyn_congr k 1 fun e _ => hr e
  set u := lp o (bw s k.val.2)
  have hfin : lp o (bw s2 k.val.2) = u + eRd o 0 (F ∘ es P k) + eRd o 1 (F ∘ es P k) := by
    rw [b1, a1]
  have hest := trEC_est_self (o := o) k r' tr
  refine ⟨fun q' hq' => by rw [b3 q' hq', a3 q' hq'], fun q' hq' => trEC_est_ne k r' tr hq',
    trEC_reg k r' tr, fun l' hl' => by rw [b4 l' fun e _ => hl' e, a4 l' fun e _ => hl' e],
    fun hc => ?_, fun ⟨e₀, he₀⟩ x hx => ?_⟩
  · have z0 : eRd o 0 (F ∘ es P k) = 0 := eRd_zero fun e _ => hc e
    have z1 : eRd o 1 (F ∘ es P k) = 0 := eRd_zero fun e _ => hc e
    have σ0 : eSyn P o k 0 r' = synW u := hr0.trans (a2 fun e _ => hc e)
    have σ1 : eSyn P o k 1 r' = synW u :=
      hr1.trans ((b2 fun e _ => hc e).trans (by rw [a1, z0, add_zero]))
    unfold cw
    rw [hfin, z0, z1, add_zero, add_zero, hest, σ0, σ1]
    refine ⟨ec_clean u (tr.est k.val.2), fun ht hu => ⟨?_, σ0.trans hu, σ1.trans hu⟩⟩
    rw [ht, hu, ecEst_zero]
  · unfold cw at hx ⊢
    rw [hfin, hest]
    rcases fin2_cases e₀.1.1 with h | h
    · have c1 : ∀ e : ELab, e.1.1 = 1 → F (es P k e) = 0 := fun e he => he₀ e fun h' => by
        rw [h', h] at he
        exact absurd he (by decide)
      have z1 : eRd o 1 (F ∘ es P k) = 0 := eRd_zero c1
      have sg : maj3 (eRd o 0 (F ∘ es P k)) = false := eRd_single (e₀ := e₀) fun e _ hne =>
        he₀ e hne
      have σ1 : eSyn P o k 1 r' = synW (u + eRd o 0 (F ∘ es P k)) :=
        hr1.trans ((b2 c1).trans (by rw [a1]))
      rw [z1, add_zero, σ1]
      exact ec_single0 u (tr.est k.val.2) _ _ x hx sg
    · have c0 : ∀ e : ELab, e.1.1 = 0 → F (es P k e) = 0 := fun e he => he₀ e fun h' => by
        rw [h', h] at he
        exact absurd he (by decide)
      have z0 : eRd o 0 (F ∘ es P k) = 0 := eRd_zero c0
      have sg : maj3 (eRd o 1 (F ∘ es P k)) = false := eRd_single (e₀ := e₀) fun e _ hne =>
        he₀ e hne
      have σ0 : eSyn P o k 0 r' = synW u := hr0.trans (a2 c0)
      rw [z0, add_zero, σ0]
      exact ec_single1 u (tr.est k.val.2) _ _ x hx sg

theorem ec_ne_of_snd_ne {k k' : Lnk P} (h : k.val.2 ≠ k'.val.2) (e e' : ELab) :
    es P k e ≠ es P k' e' := fun he => h (by rw [(DagExRec.Site.ec_injective2 he).1])

/-- **The EC gadgets of the outgoing links of `l`**, on its qubits `qs`: each acts as `ec_x` on
its block, and nothing else changes. -/
theorem ecs_x (l : L) : ∀ (qs : List Q), qs.Nodup → ∀ (s : PSt (BQ P) (Site P)) (tr : TrZ Q L)
    (r' : Site P → Bool), (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ qs →
      r' (es P k e) = (run (ftBasis P β o) (ecsOf P l qs) F ω s).r (es P k e)) →
    (∀ q, (q ∉ qs ∨ ¬BitTower.IsLink (skel P) (l, q)) →
      bw (run (ftBasis P β o) (ecsOf P l qs) F ω s) q = bw s q ∧
        (trEcs P o l r' tr qs).est q = tr.est q) ∧
    (trEcs P o l r' tr qs).reg = tr.reg ∧
    (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ qs → l' ≠ es P k e) →
      (run (ftBasis P β o) (ecsOf P l qs) F ω s).r l' = s.r l') ∧
    ∀ q ∈ qs, ∀ hk : BitTower.IsLink (skel P) (l, q),
      (EClean F ⟨(l, q), hk⟩ →
        Exact3 (cw o (run (ftBasis P β o) (ecsOf P l qs) F ω s) (trEcs P o l r' tr qs) q)
          (maj3 (cw o s tr q)) ∧
        (tr.est q = 0 → synW (lp o (bw s q)) = 0 →
          (trEcs P o l r' tr qs).est q = 0 ∧ ValidEC o ⟨(l, q), hk⟩ r')) ∧
      (SingleOn F (es P ⟨(l, q), hk⟩) → ∀ x, Exact3 (cw o s tr q) x →
        Near3 (cw o (run (ftBasis P β o) (ecsOf P l qs) F ω s) (trEcs P o l r' tr qs) q) x)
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
    obtain ⟨i1, i2, i3, i4⟩ := ecs_x l qs hnd.2 s1 tr1 r' fun k e hk hq => by
      rw [hr k e hk (List.mem_cons_of_mem _ hq), hrun]
    have hfirst : (∀ q, q ≠ q₀ → bw s1 q = bw s q ∧ tr1.est q = tr.est q) ∧ tr1.reg = tr.reg ∧
        (∀ l', (∀ (k : Lnk P) e, k.val.1 = l → k.val.2 = q₀ → l' ≠ es P k e) →
          s1.r l' = s.r l') := by
      by_cases hl : BitTower.IsLink (skel P) (l, q₀)
      · have e1 : s1 = run (ftBasis P β o) (ecProg P ⟨(l, q₀), hl⟩) F ω s := by
          simp only [s1, dite_eq_left hl]
        have e2 : tr1 = trEC P o ⟨(l, q₀), hl⟩ r' tr := by simp only [tr1, dite_eq_left hl]
        obtain ⟨c1, c2, c3, c4, -, -⟩ := ec_x (β := β) (o := o) (F := F) (ω := ω) ⟨(l, q₀), hl⟩
          s tr r' fun e => by
            rw [hr _ e rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k e' hk hq => ec_ne_of_snd_ne (k := ⟨(l, q₀), hl⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q₀ = k.val.2 from he]; exact hq)) e e').trans rfl
        rw [e1, e2]
        exact ⟨fun q hq => ⟨c1 q hq, c2 q hq⟩, c3, fun l' hl' => c4 l' fun e => hl' _ e rfl rfl⟩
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
    · rw [i3 l' fun k e hk hq => hl' k e hk (List.mem_cons_of_mem _ hq)]
      exact hfirst.2.2 l' fun k e hk hq => hl' k e hk (hq ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨j1, j2⟩ := i1 q (Or.inl hnd.1)
        have hcw : cw o (run (ftBasis P β o) (ecsOf P l qs) F ω s1) (trEcs P o l r' tr1 qs) q =
            cw o s1 tr1 q := by
          unfold cw
          rw [j1, j2]
        rw [hcw]
        have e1 : s1 = run (ftBasis P β o) (ecProg P ⟨(l, q), hk⟩) F ω s := by
          simp only [s1, dite_eq_left hk]
        have e2 : tr1 = trEC P o ⟨(l, q), hk⟩ r' tr := by simp only [tr1, dite_eq_left hk]
        have hj2 : (trEcs P o l r' tr1 qs).est q = tr1.est q := j2
        obtain ⟨-, -, -, -, c5, c6⟩ := ec_x (β := β) (o := o) (F := F) (ω := ω) ⟨(l, q), hk⟩
          s tr r' fun e => by
            rw [hr _ e rfl List.mem_cons_self, hrun, ← e1]
            exact (i3 _ fun k e' hk' hq' => ec_ne_of_snd_ne (k := ⟨(l, q), hk⟩) (k' := k)
              (fun he => hnd.1 (by rw [show q = k.val.2 from he]; exact hq')) e e').trans rfl
        rw [hj2]
        rw [e1, e2]
        exact ⟨c5, c6⟩
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨f1, f2⟩ := hfirst.1 q hne
        obtain ⟨k5, k6⟩ := i4 q hq hk
        have hc : cw o s1 tr1 q = cw o s tr q := by
          unfold cw
          rw [f1, f2]
        rw [hc, f1, f2] at k5
        rw [hc] at k6
        exact ⟨k5, k6⟩

end EC

/-! ### Good exRecs have at most one fault -/

section Good

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The site lies in the exRec of `l`, truncated as Procedure 14.1 decides. -/
def InS (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) (l : L) (s : Site P) : Prop :=
  (wir hP).inExRec l ((wir hP).cutOf 1 Φ l) s = true

variable {hP : (P.map Prod.fst).Nodup} {Φ : Finset (Site P)} {F : Site P → PF}

theorem inS_gad (l : L) (g : GLab) : InS hP Φ l (gs P l g) :=
  ((wir hP).inExRec_gad (Le := ELab) (Lg := fun _ => GLab) l _ l g).mpr rfl

theorem inS_lead {l : L} {k : Lnk P} (hk : k.cons = l) (e : ELab) : InS hP Φ l (es P k e) :=
  ((wir hP).inExRec_ec (Lg := fun _ => GLab) l _ k e).mpr (Or.inl (by simpa using hk))

variable [Fintype L]

/-- **The bad locations** of Procedure 14.1 with the criterion of Definition 14.4, `t = 1`. -/
abbrev badS (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) : Finset L :=
  (wir hP).bad (Le := ELab) (Lg := fun _ => GLab) 1 Φ

theorem inS_trail {l : L} {k : Lnk P} (hk : k.val.1 = l) (hc : k.cons ∉ badS hP Φ) (e : ELab) :
    InS hP Φ l (es P k e) := by
  refine ((wir hP).inExRec_ec (Lg := fun _ => GLab) l _ k e).mpr (Or.inr ⟨by simpa using hk, ?_⟩)
  cases h : (wir hP).cutOf 1 Φ l k with
  | false => rfl
  | true =>
    exact absurd (by simpa using ((wir hP).cutBy_eq_true_iff.mp h).2) hc

/-- **A good exRec has at most one faulty location.** -/
theorem one_fault (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {s₁ s₂ : Site P}
    (h₁ : InS hP Φ l s₁) (h₂ : InS hP Φ l s₂) (f₁ : F s₁ ≠ 0) (f₂ : F s₂ ≠ 0) : s₁ = s₂ := by
  have hc := (wir hP).card_faultsIn_le_of_notMem_bad hl
  have m : ∀ {s}, InS hP Φ l s → F s ≠ 0 →
      s ∈ (wir hP).faultsIn Φ l ((wir hP).cutOf 1 Φ l) := fun hs fs =>
    mem_filter.mpr ⟨by_contra fun h => fs (hF _ h), hs⟩
  exact Finset.card_le_one.mp hc _ (m h₁ f₁) _ (m h₂ f₂)

theorem excl (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {s₀ s : Site P}
    (h₀ : InS hP Φ l s₀) (f₀ : F s₀ ≠ 0) (hs : InS hP Φ l s) (hne : s ≠ s₀) : F s = 0 :=
  by_contra fun h => hne (one_fault hF hl hs h₀ h f₀)

theorem part_single (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {α : Type}
    [Inhabited α] (σ : α → Site P) (hσ : ∀ a, InS hP Φ l (σ a)) (hinj : Function.Injective σ) :
    SingleOn F σ := by
  by_cases h : ∃ a, F (σ a) ≠ 0
  · obtain ⟨a₀, h₀⟩ := h
    exact ⟨a₀, fun a ha => excl hF hl (hσ a₀) h₀ (hσ a) fun he => ha (hinj he)⟩
  · simp only [not_exists, not_not] at h
    exact ⟨default, fun a _ => h a⟩

theorem part_excl (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {α γ : Type}
    (σ : α → Site P) (τ : γ → Site P) (hσ : ∀ a, InS hP Φ l (σ a)) (hτ : ∀ c, InS hP Φ l (τ c))
    (hd : ∀ a c, σ a ≠ τ c) (h : ∃ a, F (σ a) ≠ 0) : ∀ c, F (τ c) = 0 := by
  obtain ⟨a, ha⟩ := h
  exact fun c => excl hF hl (hσ a) ha (hτ c) (hd a c).symm

variable (F) in
/-- The leading EC gadgets of `j` on the qubit `q` are fault-free. -/
def LeadClean (j : L) (q : Q) : Prop :=
  ∀ k : Lnk P, k.cons = j → k.val.2 = q → EClean F k

omit [Fintype L] in
theorem leadClean_iff (hP : (P.map Prod.fst).Nodup) {k : Lnk P} :
    LeadClean F k.cons k.val.2 ↔ EClean F k :=
  ⟨fun h => h k rfl rfl, fun h k' hc hq => by
    rw [BitTower.link_eq_of_cons_eq (nodup_skel' hP) hq hc]
    exact h⟩

/-- **The trailing EC gadget of a good location**: if it has a fault, the rest of the exRec has
none. -/
theorem trail_faulty (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {k : Lnk P}
    (hk : k.val.1 = l) (hc : k.cons ∉ badS hP Φ) (hec : ¬EClean F k) :
    (∀ g, F (gs P l g) = 0) ∧ ∀ q, LeadClean F l q := by
  have hex : ∃ e, F (es P k e) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hec h
  refine ⟨part_excl hF hl (es P k) (gs P l) (inS_trail hk hc) (inS_gad l)
    (fun e g => DagExRec.Site.ec_ne_gad _ _ _ _) hex, fun q k' hk' _ e => ?_⟩
  refine part_excl hF hl (es P k) (es P k') (inS_trail hk hc) (inS_lead hk') (fun _ _ he => ?_)
    hex e
  have := (DagExRec.Site.ec_injective2 he).1
  subst this
  exact prod_ne_cons hP k (hk.trans hk'.symm)

theorem trail_single (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {k : Lnk P}
    (hk : k.val.1 = l) (hc : k.cons ∉ badS hP Φ) : SingleOn F (es P k) :=
  part_single hF hl (es P k) (inS_trail hk hc) (es_injective P k)

/-- The gadget of a good location has at most one fault. -/
theorem gad_single (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) :
    SingleOn F (gs P l) :=
  part_single hF hl (gs P l) (inS_gad l) (gs_injective P l)

/-- If the gadget of a good location has a fault, its leading EC gadgets have none. -/
theorem lead_of_gad (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ)
    (hg : ¬∀ g, F (gs P l g) = 0) (q : Q) : LeadClean F l q := by
  have hex : ∃ g, F (gs P l g) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hg h
  intro k hk _ e
  exact part_excl hF hl (gs P l) (es P k) (inS_gad l) (inS_lead hk)
    (fun g e => (DagExRec.Site.ec_ne_gad _ _ _ _).symm) hex e

/-- If a leading EC gadget of a good location has a fault, the gadget and the other leading EC
gadgets have none. -/
theorem of_lead (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) {q : Q}
    (hq : ¬LeadClean F l q) : (∀ g, F (gs P l g) = 0) ∧ ∀ q', q' ≠ q → LeadClean F l q' := by
  have hex : ∃ (k : Lnk P) (e : ELab), k.cons = l ∧ k.val.2 = q ∧ F (es P k e) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hq fun k hk hkq e => h k e hk hkq
  obtain ⟨k, e, hk, hkq, he⟩ := hex
  refine ⟨fun g => part_excl hF hl (fun _ : Unit => es P k e) (gs P l)
    (fun _ => inS_lead hk e) (inS_gad l) (fun _ g => DagExRec.Site.ec_ne_gad _ _ _ _)
    ⟨(), he⟩ g, fun q' hq' k' hk' hkq' e' => ?_⟩
  refine part_excl hF hl (fun _ : Unit => es P k e) (es P k') (fun _ => inS_lead hk e)
    (inS_lead hk') (fun _ e'' he' => ?_) ⟨(), he⟩ e'
  have := (DagExRec.Site.ec_injective2 he').1
  subst this
  exact hq' (hkq'.symm.trans hkq)

end Good

/-! ### Lemma 14.5 in the X picture -/

section Sim

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF} {ω : Site P → Bool}

variable (hP β o Φ F) in
/-- **The invariant of Lemma 14.5** (X picture, orientation `o`), between the run of `C` (state
`sC`), the run of `FT(C)` (state `sF`) and the decoder (`tr`), before the locations `rest`: the
decoded record is the record of `C`; on every qubit whose next location `j` is good, the
logical word of the data block corrected by the tracked frame decodes by majority to the bit of
`C`, and is exactly its codeword when the leading EC gadget of `j` on that qubit is fault-free;
without faults the tracked frames vanish. -/
def Inv (rest : List (L × Op Q)) (sC : PSt Q L) (sF : PSt (BQ P) (Site P)) (tr : TrZ Q L) :
    Prop :=
  (∀ l, β l = false → sC.r l = tr.reg l) ∧
  (∀ q j, BitTower.firstUse (skel rest) q = some j → j ∉ badS hP Φ →
    Near3 (cw o sF tr q) (sC.v q) ∧ (LeadClean F j q → Exact3 (cw o sF tr q) (sC.v q))) ∧
  (Φ = ∅ → ∀ q, tr.est q = 0)

/-- **The end of one step of Lemma 14.5 at a good location**: from what the gadget does to the
data blocks (`hword`), the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_good (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L}
    {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ badS hP Φ) {sC sC' : PSt Q L}
    {sF sG : PSt (BQ P) (Site P)} {tr trG : TrZ Q L} {r' : Site P → Bool}
    (hinv : Inv hP β o Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hword : ∀ q ∈ op.supp, Near3 (cw o sG trG q) (sC'.v q) ∧
      ((∀ g, F (gs P l g) = 0) → (∀ q', LeadClean F l q') → Exact3 (cw o sG trG q) (sC'.v q)))
    (hideal : Φ = ∅ → ∀ q ∈ op.supp, trG.est q = 0)
    (hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e)) :
    Inv hP β o Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P o l r' trG op.supp) ∧
      (Φ = ∅ → ∀ q ∈ op.supp, ∀ hk, ValidEC o ⟨(l, q), hk⟩ r') := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  have hclean : Φ = ∅ → ∀ s, F s = 0 := fun hΦ s => hF s (by simp [hΦ])
  have hgood : Φ = ∅ → ∀ q ∈ op.supp, synW (lp o (bw sG q)) = 0 := fun hΦ q hq => by
    have h := (hword q hq).2 (fun g => hclean hΦ _) fun q' k _ _ e => hclean hΦ _
    unfold Exact3 cw at h
    rw [hideal hΦ q hq, add_zero] at h
    rw [h, synW_cst3]
  refine ⟨⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ q => ?_⟩,
    fun hΦ q hq hk => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      obtain ⟨c1, c2⟩ := E4 q hq hk
      obtain ⟨n1, n2⟩ := hword q hq
      have hlc : LeadClean F j q ↔ EClean F ⟨(l, q), hk⟩ := by
        rw [← hkc]
        exact leadClean_iff hP
      by_cases hec : EClean F ⟨(l, q), hk⟩
      · have hx := (c1 hec).1
        rw [show maj3 (cw o sG trG q) = sC'.v q from n1] at hx
        exact ⟨hx.near, fun _ => hx⟩
      · obtain ⟨hgc, hlc'⟩ := trail_faulty hF hl rfl (hkc ▸ hjg) hec
        exact ⟨c2 (trail_single hF hl rfl (hkc ▸ hjg)) _ (n2 hgc hlc'),
          fun h => absurd (hlc.mp h) hec⟩
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      have hc : cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
          (trEcs P o l r' trG op.supp) q = cw o sF tr q := by
        unfold cw
        rw [e1, e2, g1, g2]
      rw [hc, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2.1 q j hfu hjg
  · by_cases hq : q ∈ op.supp
    · by_cases hk : BitTower.IsLink (skel P) (l, q)
      · exact (((E4 q hq hk).1 fun e => hclean hΦ _).2 (hideal hΦ q hq) (hgood hΦ q hq)).1
      · rw [(E1 q (Or.inr hk)).2, hideal hΦ q hq]
    · rw [(E1 q (Or.inl hq)).2, (hloc q hq).2.1, hinv.2.2 hΦ q]
  · exact (((E4 q hq hk).1 fun e => hclean hΦ _).2 (hideal hΦ q hq) (hgood hΦ q hq)).2

/-- **The end of one step of Lemma 14.5 at a bad location**: `C` is given the decoded output
(`hval`), and the EC gadgets of the outgoing links restore the invariant. -/
theorem finish_bad {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) (hl : l ∈ badS hP Φ) {sC sC' : PSt Q L}
    {sF sG : PSt (BQ P) (Site P)} {tr trG : TrZ Q L} {r' : Site P → Bool}
    (hinv : Inv hP β o Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hval : ∀ q ∈ op.supp, BitTower.IsLink (skel P) (l, q) →
      sC'.v q = maj3 (cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P o l r' trG op.supp) q))
    (hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e)) :
    Inv hP β o Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
      (trEcs P o l r' trG op.supp) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      rw [hval q hq hk]
      refine ⟨rfl, fun hlc => ?_⟩
      have hec : EClean F ⟨(l, q), hk⟩ := by
        rw [← hkc] at hlc
        exact (leadClean_iff hP).mp hlc
      have hx := ((E4 q hq hk).1 hec).1
      unfold Exact3 at hx ⊢
      rw [hx, maj3_cst3]
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      have hc : cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
          (trEcs P o l r' trG op.supp) q = cw o sF tr q := by
        unfold cw
        rw [e1, e2, g1, g2]
      rw [hc, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2.1 q j hfu hjg
  · subst hΦ
    have h0 : badS hP (∅ : Finset (Site P)) = ∅ := (wir hP).bad_empty 1
    rw [h0] at hl
    exact absurd hl (Finset.notMem_empty l)

/-! ### The gadget phase at a good location -/

variable (β o Φ F) in
/-- What the gadget of a good location does (the hypotheses of `finish_good`). -/
def GadGood (l : L) (op : Op Q) (sC sC' : PSt Q L) (sF sG : PSt (BQ P) (Site P))
    (tr trG : TrZ Q L) : Prop :=
  (∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q) ∧
  (∀ l', β l' = false → sC'.r l' = trG.reg l') ∧
  (∀ q ∈ op.supp, Near3 (cw o sG trG q) (sC'.v q) ∧
    ((∀ g, F (gs P l g) = 0) → (∀ q', LeadClean F l q') → Exact3 (cw o sG trG q) (sC'.v q))) ∧
  (Φ = ∅ → ∀ q ∈ op.supp, trG.est q = 0)

variable (o) in
/-- The input of a good location: what the invariant says about its qubits. -/
def Input (F : Site P → PF) (l : L) (op : Op Q) (sC : PSt Q L) (sF : PSt (BQ P) (Site P))
    (tr : TrZ Q L) : Prop :=
  ∀ q ∈ op.supp, Near3 (cw o sF tr q) (sC.v q) ∧
    (LeadClean F l q → Exact3 (cw o sF tr q) (sC.v q))

omit [Fintype L] in
theorem trGad_est_of_notMem (b : Bool) (l : L) (r : Site P → Bool) (tr : TrZ Q L) {op : Op Q}
    {q : Q} (hq : q ∉ op.supp) : (trGad P b l r tr op).est q = tr.est q := by
  cases op with
  | prep q₀ =>
    have : q ≠ q₀ := by simpa [Op.supp] using hq
    simp [trGad, this]
  | cnot a c h =>
    have ha : q ≠ a := fun he => hq (by simp [Op.supp, he])
    have hc : q ≠ c := fun he => hq (by simp [Op.supp, he])
    cases b <;> simp [trGad, ha, hc]
  | meas q₀ => cases b <;> simp [trGad]
  | wait q₀ => rfl

omit [Fintype L] in
theorem trGad_reg_ne (b : Bool) (l : L) (r : Site P → Bool) (tr : TrZ Q L) (op : Op Q)
    {l' : L} (h : l' ≠ l) : (trGad P b l r tr op).reg l' = tr.reg l' := by
  cases op <;> cases b <;> simp [trGad, h]

omit [Fintype L] in
theorem trGad_reg_self (b : Bool) (l : L) (r : Site P → Bool) (tr : TrZ Q L) (op : Op Q)
    (h : ∀ q, op = .meas q → b = true) : (trGad P b l r tr op).reg l = tr.reg l := by
  cases op with
  | meas q =>
    rw [h q rfl]
    rfl
  | _ => cases b <;> rfl

theorem cst3_zero : cst3 0 = 0 := rfl

theorem comp_eq_zero {S : Type} {F : S → PF} {lab : GLab → S} (h : ∀ g, F (lab g) = 0) :
    F ∘ lab = 0 :=
  funext h

theorem good_prep (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : TrZ Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') :
    ∃ w, GadGood β o Φ F l (.prep q) sC (step (β l) l (.prep q) 0 w sC) sF
      (run (ftBasis P β o) (gadProg P l (xor (β l) o) (.prep q)) F ω sF) tr
      (trGad P (β l) l r' tr (.prep q)) ∧ (Φ = ∅ → w = phT P ω l) := by
  have hclean : Φ = ∅ → ∀ g, F (gs P l g) = 0 := fun hΦ g => hF _ (by simp [hΦ])
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftBasis P β o (gs P l g) = gBasis b g := fun g => by
    change gBasis (β l) g = _
    rw [hb]
  have hw := gad_prep (F := F) (ω := ω) o hβ q sF
  rw [hb]
  set sG := run (ftBasis P β o) (gadProg P l (xor b o) (.prep q)) F ω sF
  have hcw : cw o sG (trGad P b l r' tr (.prep q)) q = lp o (bw sG q) := by
    simp [cw, trGad]
  have hloc : ∀ q', q' ∉ (Op.prep q).supp → bw sG q' = bw sF q' ∧
      (trGad P b l r' tr (.prep q)).est q' = tr.est q' ∧
      (step b l (.prep q) 0 (phT P ω l) sC).v q' = sC.v q' := fun q' hq' =>
    ⟨gad_bw_of_notMem l _ _ hq' sF, trGad_est_of_notMem _ _ _ _ hq', step_v_of_notMem hq'⟩
  have hideal : Φ = ∅ → ∀ q' ∈ (Op.prep q).supp, (trGad P b l r' tr (.prep q)).est q' = 0 := by
    intro _ q' hq'
    simp only [Op.supp, List.mem_singleton] at hq'
    subst hq'
    simp [trGad]
  cases b
  · have herr := err_of (F := F) (lab := gs P l) (ePrep o false) (ePrep_zero o false)
      (ePrep_single o)
    refine ⟨phT P ω l, ⟨hloc, fun l' hl' => hreg0 l' hl', ?_, hideal⟩, fun _ => rfl⟩
    simp only [Op.supp, List.mem_singleton, forall_eq]
    have hv : (step false l (.prep q) 0 (phT P ω l) sC).v q = 0 := by simp [step]
    rw [hv, hcw, hw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨(show Exact3 (cst3 0) 0 from rfl).near_add (herr.2 (gad_single hF hl)),
      fun hc _ => by rw [herr.1 hc, add_zero]; rfl⟩
  · have e : (∀ g, F (gs P l g) = 0) → lp o (bw sG q) = cst3 (phT P ω l) := fun hc => by
      rw [hw, comp_eq_zero hc, ePrep_zero, add_zero]
      rfl
    refine ⟨maj3 (lp o (bw sG q)), ⟨fun q' hq' => ⟨(hloc q' hq').1, (hloc q' hq').2.1,
      step_v_of_notMem hq'⟩, fun l' hl' => hreg0 l' hl', ?_, hideal⟩, fun hΦ => ?_⟩
    · simp only [Op.supp, List.mem_singleton, forall_eq]
      have hv : (step true l (.prep q) 0 (maj3 (lp o (bw sG q))) sC).v q =
          maj3 (lp o (bw sG q)) := by simp [step]
      rw [hv, hcw]
      refine ⟨rfl, fun hc _ => ?_⟩
      unfold Exact3
      rw [e hc, maj3_cst3]
    · rw [e (hclean hΦ), maj3_cst3]

/-- The four outcomes of a `CNOT` on words near or at codewords. -/
theorem cnot_near3 {wa wc ea ec : W3} {xa xc : Bool}
    (h : (Exact3 wa xa ∧ Exact3 wc xc ∧ maj3 ea = false ∧ maj3 ec = false) ∨
      (ea = 0 ∧ ec = 0 ∧ ((Near3 wa xa ∧ Exact3 wc xc) ∨ (Exact3 wa xa ∧ Near3 wc xc)))) :
    Near3 (wa + ea) xa ∧ Near3 (wc + wa + ec) (xc + xa) ∧ Near3 (wa + wc + ea) (xa + xc) ∧
      Near3 (wc + ec) xc := by
  rcases h with ⟨ha, hc, hea, hec⟩ | ⟨rfl, rfl, ⟨ha, hc⟩ | ⟨ha, hc⟩⟩
  · exact ⟨ha.near_add hea, (hc.add ha).near_add hec, (ha.add hc).near_add hea, hc.near_add hec⟩
  · simp only [add_zero]
    exact ⟨ha, Near3.exact_add hc ha, ha.add_exact hc, hc.near⟩
  · simp only [add_zero]
    exact ⟨ha.near, hc.add_exact ha, Near3.exact_add ha hc, hc⟩

theorem good_cnot (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) (a c : Q)
    (h : a ≠ c) {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : TrZ Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input o F l (.cnot a c h) sC sF tr)
    (hest0 : Φ = ∅ → ∀ q, tr.est q = 0) :
    GadGood β o Φ F l (.cnot a c h) sC (step (β l) l (.cnot a c h) 0 (phT P ω l) sC) sF
      (run (ftBasis P β o) (gadProg P l (xor (β l) o) (.cnot a c h)) F ω sF) tr
      (trGad P (β l) l r' tr (.cnot a c h)) := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftBasis P β o (gs P l g) = gBasis b g := fun g => by
    change gBasis (β l) g = _
    rw [hb]
  obtain ⟨wa, wc⟩ := gad_cnot (F := F) (ω := ω) o (xor b o) hβ a c h sF
  rw [hb]
  set sG := run (ftBasis P β o) (gadProg P l (xor b o) (.cnot a c h)) F ω sF
  have hA := err_of (F := F) (lab := gs P l) (eCnotA o b) (eCnotA_zero o b)
    fun g x => (eCnot_single o b g x).1
  have hC := err_of (F := F) (lab := gs P l) (eCnotC o b) (eCnotC_zero o b)
    fun g x => (eCnot_single o b g x).2
  obtain ⟨ina, ena⟩ := hin a (by simp [Op.supp])
  obtain ⟨inc, enc⟩ := hin c (by simp [Op.supp])
  set eA := eCnotA o b (F ∘ gs P l)
  set eC := eCnotC o b (F ∘ gs P l)
  have key := cnot_near3 (wa := cw o sF tr a) (wc := cw o sF tr c) (ea := eA) (ec := eC)
    (xa := sC.v a) (xc := sC.v c) (by
      by_cases hg : ∀ g, F (gs P l g) = 0
      · refine Or.inr ⟨hA.1 hg, hC.1 hg, ?_⟩
        by_cases la : LeadClean F l a
        · exact Or.inr ⟨ena la, inc⟩
        · exact Or.inl ⟨ina, enc ((of_lead hF hl la).2 c (Ne.symm h))⟩
      · exact Or.inl ⟨ena (lead_of_gad hF hl hg a), enc (lead_of_gad hF hl hg c),
          hA.2 (gad_single hF hl), hC.2 (gad_single hF hl)⟩)
  have hcwa : cw o sG (trGad P b l r' tr (.cnot a c h)) a =
      cw o sF tr a + (if b then cw o sF tr c else 0) + eA := by
    unfold cw
    rw [wa]
    cases b <;> simp [trGad, h] <;> abel
  have hcwc : cw o sG (trGad P b l r' tr (.cnot a c h)) c =
      cw o sF tr c + (if b then 0 else cw o sF tr a) + eC := by
    unfold cw
    rw [wc]
    cases b <;> simp [trGad, Ne.symm h] <;> abel
  have hva : (step b l (.cnot a c h) 0 (phT P ω l) sC).v a = sC.v a + if b then sC.v c else 0 := by
    cases b <;> simp [step, h]
  have hvc : (step b l (.cnot a c h) 0 (phT P ω l) sC).v c = sC.v c + if b then 0 else sC.v a := by
    cases b <;> simp [step]
  refine ⟨fun q hq => ⟨gad_bw_of_notMem l _ _ hq sF, trGad_est_of_notMem _ _ _ _ hq,
    step_v_of_notMem hq⟩, fun l' hl' => by cases b <;> exact hreg0 l' hl', fun q hq => ?_,
    fun hΦ q hq => ?_⟩
  · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hcwa, hva]
      refine ⟨?_, fun hg hlc => ?_⟩
      · cases b
        · simpa using key.1
        · simpa using key.2.2.1
      · rw [hA.1 hg, add_zero]
        cases b
        · simpa using ena (hlc q)
        · simpa using (ena (hlc q)).add (enc (hlc c))
    · rw [hcwc, hvc]
      refine ⟨?_, fun hg hlc => ?_⟩
      · cases b
        · simpa using key.2.1
        · simpa using key.2.2.2
      · rw [hC.1 hg, add_zero]
        cases b
        · simpa using (enc (hlc q)).add (ena (hlc a))
        · simpa using enc (hlc q)
  · have h0 := hest0 hΦ
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    unfold trGad
    rcases hq with rfl | rfl <;> split_ifs <;> simp [h0, Function.update_apply]

theorem good_wait (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : TrZ Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input o F l (.wait q) sC sF tr)
    (hest0 : Φ = ∅ → ∀ q, tr.est q = 0) :
    GadGood β o Φ F l (.wait q) sC (step (β l) l (.wait q) 0 (phT P ω l) sC) sF
      (run (ftBasis P β o) (gadProg P l (xor (β l) o) (.wait q)) F ω sF) tr
      (trGad P (β l) l r' tr (.wait q)) := by
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftBasis P β o (gs P l g) = gBasis b g := fun g => by
    change gBasis (β l) g = _
    rw [hb]
  have hw := gad_wait (F := F) (ω := ω) o (xor b o) hβ q sF
  rw [hb]
  set sG := run (ftBasis P β o) (gadProg P l (xor b o) (.wait q)) F ω sF
  have hW := err_of (F := F) (lab := gs P l) (eWait o b) (eWait_zero o b) (eWait_single o b)
  obtain ⟨inq, enq⟩ := hin q (by simp [Op.supp])
  have hcw : cw o sG (trGad P b l r' tr (.wait q)) q = cw o sF tr q + eWait o b (F ∘ gs P l) := by
    unfold cw
    rw [hw]
    simp only [trGad]
    abel
  refine ⟨fun q' hq' => ⟨gad_bw_of_notMem l _ _ hq' sF, trGad_est_of_notMem _ _ _ _ hq',
    step_v_of_notMem hq'⟩, fun l' hl' => hreg0 l' hl', fun q' hq' => ?_,
    fun hΦ q' _ => hest0 hΦ q'⟩
  simp only [Op.supp, List.mem_singleton] at hq'
  subst hq'
  have hv : (step b l (.wait q') 0 (phT P ω l) sC).v q' = sC.v q' := by simp [step]
  rw [hv, hcw]
  by_cases hg : ∀ g, F (gs P l g) = 0
  · rw [hW.1 hg, add_zero]
    exact ⟨inq, fun _ hlc => enq (hlc q')⟩
  · exact ⟨(enq (lead_of_gad hF hl hg q')).near_add (hW.2 (gad_single hF hl)),
      fun h => absurd h hg⟩

variable (P) in
/-- The records of the gadget of `l` are valid: a `Z` measurement records a codeword. -/
def ValidGad (b : Bool) (l : L) (r : Site P → Bool) (op : Op Q) : Prop :=
  ∀ q, op = .meas q → b = false → ∃ c, mRec P l r = cst3 c

theorem good_meas (hF : ∀ s, s ∉ Φ → F s = 0) {l : L} (hl : l ∉ badS hP Φ) (q : Q)
    {sC : PSt Q L} {sF : PSt (BQ P) (Site P)} {tr : TrZ Q L} {r' : Site P → Bool}
    (hreg0 : ∀ l', β l' = false → sC.r l' = tr.reg l') (hin : Input o F l (.meas q) sC sF tr)
    (hest0 : Φ = ∅ → ∀ q, tr.est q = 0)
    (hrG : ∀ g, r' (gs P l g) =
      (run (ftBasis P β o) (gadProg P l (xor (β l) o) (.meas q)) F ω sF).r (gs P l g)) :
    ∃ w, GadGood β o Φ F l (.meas q) sC (step (β l) l (.meas q) 0 w sC) sF
      (run (ftBasis P β o) (gadProg P l (xor (β l) o) (.meas q)) F ω sF) tr
      (trGad P (β l) l r' tr (.meas q)) ∧
      (Φ = ∅ → w = phT P ω l ∧ ValidGad P (β l) l r' (.meas q)) := by
  have hclean : Φ = ∅ → ∀ g, F (gs P l g) = 0 := fun hΦ g => hF _ (by simp [hΦ])
  obtain ⟨b, hb⟩ : ∃ b, β l = b := ⟨_, rfl⟩
  have hβ : ∀ g, ftBasis P β o (gs P l g) = gBasis b g := fun g => by
    change gBasis (β l) g = _
    rw [hb]
  obtain ⟨hd, hm⟩ := gad_meas (F := F) (ω := ω) o hβ q sF
  rw [hb] at hrG ⊢
  set sG := run (ftBasis P β o) (gadProg P l (xor b o) (.meas q)) F ω sF
  have hD := err_of (F := F) (lab := gs P l) (eMeasD o false) (eMeasD_zero o false)
    (eMeasD_single o)
  obtain ⟨inq, enq⟩ := hin q (by simp [Op.supp])
  have hloc : ∀ w, ∀ q', q' ∉ (Op.meas q).supp → bw sG q' = bw sF q' ∧
      (trGad P b l r' tr (.meas q)).est q' = tr.est q' ∧
      (step b l (.meas q) 0 w sC).v q' = sC.v q' := fun w q' hq' =>
    ⟨gad_bw_of_notMem l _ _ hq' sF, trGad_est_of_notMem _ _ _ _ hq', step_v_of_notMem hq'⟩
  cases b
  · -- a `Z` measurement: the decoded record is the bit of the data
    have hR := err_of (F := F) (lab := gs P l) (eMeasR o) (eMeasR_zero o) (eMeasR_single o)
    have hmr : mRec P l r' = lp o (bw sF q) + eMeasR o (F ∘ gs P l) :=
      (funext fun ℓ => hrG _).trans (hm rfl)
    have hreg : (trGad P false l r' tr (.meas q)).reg l = sC.v q := by
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, Function.update_self, hmr]
      rw [add_right_comm]
      by_cases hg : ∀ g, F (gs P l g) = 0
      · rw [hR.1 hg, add_zero]
        exact inq
      · exact maj3_err inq (hR.2 (gad_single hF hl)) (Or.inl (enq (lead_of_gad hF hl hg q)))
    have hcw : cw o sG (trGad P false l r' tr (.meas q)) q =
        cw o sF tr q + eMeasD o false (F ∘ gs P l) := by
      unfold cw
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte, cst3_zero, add_zero, trGad]
      abel
    refine ⟨phT P ω l, ⟨hloc _, fun l' hl' => ?_, fun q' hq' => ?_, fun hΦ q' _ => hest0 hΦ q'⟩,
      fun hΦ => ⟨rfl, fun q' hq' _ => ?_⟩⟩
    · by_cases hll : l' = l
      · subst hll
        rw [hreg]
        simp [step]
      · rw [trGad_reg_ne _ _ _ _ _ hll, ← hreg0 l' hl']
        simp [step, hll]
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      have hv : (step false l (.meas q') 0 (phT P ω l) sC).v q' = sC.v q' := by simp [step]
      rw [hv, hcw]
      by_cases hg : ∀ g, F (gs P l g) = 0
      · rw [hD.1 hg, add_zero]
        exact ⟨inq, fun _ hlc => enq (hlc q')⟩
      · exact ⟨(enq (lead_of_gad hF hl hg q')).near_add (hD.2 (gad_single hF hl)),
          fun h => absurd h hg⟩
    · cases hq'
      have hx := enq fun k _ _ e => hF _ (by simp [hΦ])
      unfold Exact3 cw at hx
      rw [hest0 hΦ q, add_zero] at hx
      refine ⟨sC.v q, ?_⟩
      rw [hmr, hR.1 (hclean hΦ), add_zero, hx]
  · -- an `X` measurement: the data receives a fresh logical bit
    have htr : trGad P true l r' tr (.meas q) = tr := rfl
    rw [htr]
    have e : (∀ g, F (gs P l g) = 0) → (∀ q', LeadClean F l q') →
        cw o sG tr q = cst3 (sC.v q + phT P ω l) := fun hc hlc => by
      have hx := enq (hlc q)
      unfold Exact3 cw at hx
      unfold cw
      rw [hd, comp_eq_zero hc, eMeasD_zero, add_zero, add_right_comm, hx]
      rfl
    have hlead : Φ = ∅ → ∀ q', LeadClean F l q' := fun hΦ q' k _ _ e => hF _ (by simp [hΦ])
    refine ⟨maj3 (cw o sG tr q) + sC.v q, ⟨hloc _, fun l' hl' => hreg0 l' hl', fun q' hq' => ?_,
      fun hΦ q' _ => hest0 hΦ q'⟩, fun hΦ => ⟨?_, fun _ _ h => absurd h (by decide)⟩⟩
    · simp only [Op.supp, List.mem_singleton] at hq'
      subst hq'
      have hv : (step true l (.meas q') 0 (maj3 (cw o sG tr q') + sC.v q') sC).v q' =
          maj3 (cw o sG tr q') := by
        simp only [step, ↓reduceIte, Function.update_self, Prod.fst_zero, add_zero]
        grind
      rw [hv]
      refine ⟨rfl, fun hc hlc => ?_⟩
      unfold Exact3
      rw [e hc hlc, maj3_cst3]
    · rw [e (hclean hΦ) (hlead hΦ), maj3_cst3]
      grind

omit [Fintype L] in
theorem mem_block_gs (δ : L → Bool) (x : L × Op Q) (g : GLab) :
    gs P x.1 g ∈ (blockProg P δ x).map Prod.fst := by
  rw [blockProg_fst, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨g, mem_gList g, rfl⟩)

variable (o) in
/-- The records of the block of a location are valid. -/
abbrev ValidBlock (x : L × Op Q) (r : Site P → Bool) : Prop :=
  ValidGad P (β x.1) x.1 r x.2 ∧ ∀ q ∈ x.2.supp, ∀ hk, ValidEC o ⟨(x.1, q), hk⟩ r

/-- **One step of Lemma 14.5** (with Theorem 14.1 for a good exRec): the invariant is kept through
a location of `C` and its block in `FT(C)`; a good location is ideal in `C` (with the fresh bit
`w` of its tape), a bad one gets the outputs decoded from `FT(C)` as its fault. -/
theorem inv_step (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L} {op : Op Q}
    (hpre : pre ++ (l, op) :: rest = P) {sC : PSt Q L} {sF : PSt (BQ P) (Site P)}
    {tr : TrZ Q L} {r' : Site P → Bool} (hinv : Inv hP β o Φ F ((l, op) :: rest) sC sF tr)
    (hrB : ∀ s ∈ (blockProg P (fun l => xor (β l) o) (l, op)).map Prod.fst,
      r' s = (run (ftBasis P β o) (blockProg P (fun l => xor (β l) o) (l, op)) F ω sF).r s) :
    ∃ f : PF, ∃ w : Bool, (l ∉ badS hP Φ → f = 0) ∧
      (Φ = ∅ → w = phT P ω l ∧ ValidBlock (β := β) o (l, op) r') ∧
      Inv hP β o Φ F rest (step (β l) l op f w sC)
        (run (ftBasis P β o) (blockProg P (fun l => xor (β l) o) (l, op)) F ω sF)
        (trStep P β o r' tr (l, op)) := by
  set sG := run (ftBasis P β o) (gadProg P l (xor (β l) o) op) F ω sF
  set trG := trGad P (β l) l r' tr op
  have hblk : run (ftBasis P β o) (blockProg P (fun l => xor (β l) o) (l, op)) F ω sF =
      run (ftBasis P β o) (ecsOf P l op.supp) F ω sG := by
    rw [blockProg, run_append]
  have htr : trStep P β o r' tr (l, op) = trEcs P o l r' trG op.supp := rfl
  rw [hblk, htr]
  rw [hblk] at hrB
  have hr : ∀ (k : Lnk P) e, k.val.1 = l → k.val.2 ∈ op.supp → r' (es P k e) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (es P k e) := by
    intro k e hk hq
    refine hrB _ ?_
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq e)
  obtain ⟨-, -, E3, -⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  have hrG : ∀ g, r' (gs P l g) = sG.r (gs P l g) := by
    intro g
    rw [hrB _ (mem_block_gs _ (l, op) g)]
    exact E3 _ fun k e _ _ => (DagExRec.Site.ec_ne_gad _ _ _ _).symm
  have hreg0 := hinv.1
  have hest0 := hinv.2.2
  by_cases hl : l ∈ badS hP Φ
  · -- a bad location: `C` gets the decoded outputs as its fault
    obtain ⟨f, hf1, hf2⟩ := exists_fault (β l) l op (phT P ω l) sC
      (fun q => maj3 (cw o (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P o l r' trG op.supp) q)) (trG.reg l)
    refine ⟨f, phT P ω l, fun h => absurd hl h, fun hΦ => ?_, ?_⟩
    · subst hΦ
      have h0 : badS hP (∅ : Finset (Site P)) = ∅ := (wir hP).bad_empty 1
      rw [h0] at hl
      exact absurd hl (Finset.notMem_empty l)
    refine finish_bad hpre hl hinv (fun q hq => ⟨gad_bw_of_notMem l _ op hq sF,
      trGad_est_of_notMem _ _ _ _ hq, step_v_of_notMem hq⟩) (fun l' hl' => ?_)
      (fun q hq _ => hf1 q hq) hr
    by_cases hll : l' = l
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
    have hin : Input o F l op sC sF tr := fun q hq => by
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some l := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq]
      exact hinv.2.1 q l hfu hl
    have fin := fun {sC' : PSt Q L} (hg : GadGood β o Φ F l op sC sC' sF sG tr trG) =>
      finish_good (ω := ω) hF hpre hl hinv hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hr
    cases op with
    | prep q =>
      obtain ⟨w, hg, hw⟩ := good_prep (o := o) (ω := ω) (r' := r') hF hl q hreg0
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hΦ => ⟨hw hΦ, ⟨fun _ h => (by cases h), h2 hΦ⟩⟩, h1⟩
    | cnot a c h =>
      obtain ⟨h1, h2⟩ := fin (good_cnot (o := o) (ω := ω) (r' := r') hF hl a c h hreg0 hin hest0)
      exact ⟨0, phT P ω l, fun _ => rfl, fun hΦ => ⟨rfl, ⟨fun _ h => (by cases h), h2 hΦ⟩⟩, h1⟩
    | meas q =>
      obtain ⟨w, hg, hw⟩ := good_meas (o := o) hF hl q hreg0 hin hest0 hrG
      obtain ⟨h1, h2⟩ := fin hg
      exact ⟨0, w, fun _ => rfl, fun hΦ => ⟨(hw hΦ).1, (hw hΦ).2, h2 hΦ⟩, h1⟩
    | wait q =>
      obtain ⟨h1, h2⟩ := fin (good_wait (o := o) (ω := ω) (r' := r') hF hl q hreg0 hin hest0)
      exact ⟨0, phT P ω l, fun _ => rfl, fun hΦ => ⟨rfl, ⟨fun _ h => (by cases h), h2 hΦ⟩⟩, h1⟩

end Sim

/-! ### The decoder is additive along valid records -/

section Frame

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)} {β : L → Bool}
  {o : Bool}

/-- The decoders of `φ + ρ` (`A`), `φ` (`B`) and `ρ` (`C`) are related additively. -/
def TrRel (A B C : TrZ Q L) : Prop :=
  A.est = B.est ∧ C.est = 0 ∧ A.reg = B.reg + C.reg

theorem mRec_add (l : L) (φ ρ : Site P → Bool) : mRec P l (φ + ρ) = mRec P l φ + mRec P l ρ :=
  rfl

theorem eSyn_add (k : Lnk P) (rd : Fin 2) (φ ρ : Site P → Bool) :
    eSyn P o k rd (φ + ρ) = eSyn P o k rd φ + eSyn P o k rd ρ :=
  rSyn_add o rd (fun e => φ (es P k e)) (fun e => ρ (es P k e))

theorem trGad_rel (b : Bool) (l : L) (op : Op Q) (φ ρ : Site P → Bool)
    (hv : ValidGad P b l ρ op) {A B C : TrZ Q L} (h : TrRel A B C) :
    TrRel (trGad P b l (φ + ρ) A op) (trGad P b l φ B op) (trGad P b l ρ C op) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | prep q =>
    refine ⟨by simp only [trGad, h1], ?_, h3⟩
    simp only [trGad, h2]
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
    · obtain ⟨c, hc⟩ := hv q rfl rfl
      refine ⟨by simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1], h2, ?_⟩
      simp only [trGad, Bool.false_eq_true, ↓reduceIte, mRec_add, hc, h1, h2, h3]
      funext l'
      by_cases hl : l' = l
      · subst hl
        simp only [Function.update_self, Pi.add_apply, Pi.zero_apply, add_zero, maj3_cst3]
        rw [add_right_comm, maj3_add_cst3]
      · simp [hl]
    · exact ⟨h1, h2, h3⟩
  | wait q => cases b <;> exact ⟨h1, h2, h3⟩

theorem trEC_rel (k : Lnk P) (φ ρ : Site P → Bool) (hv : ValidEC o k ρ) {A B C : TrZ Q L}
    (hr : TrRel A B C) : TrRel (trEC P o k (φ + ρ) A) (trEC P o k φ B) (trEC P o k ρ C) := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨v0, v1⟩ := hv
  have e0 : eSyn P o k 0 (φ + ρ) = eSyn P o k 0 φ := by rw [eSyn_add, v0, add_zero]
  have e1 : eSyn P o k 1 (φ + ρ) = eSyn P o k 1 φ := by rw [eSyn_add, v1, add_zero]
  refine ⟨?_, ?_, by rw [trEC_reg, trEC_reg, trEC_reg, h3]⟩
  · unfold trEC
    rw [e0, e1, h1]
    split_ifs
    · exact h1
    · rfl
  · unfold trEC
    simp [v0, h2, synW_zero]

theorem trEcs_rel (l : L) (φ ρ : Site P → Bool) :
    ∀ (qs : List Q), (∀ q ∈ qs, ∀ hk, ValidEC o ⟨(l, q), hk⟩ ρ) → ∀ {A B C : TrZ Q L},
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
      ∀ {A B C : TrZ Q L}, TrRel A B C → TrRel (xs.foldl (trStep P β o (φ + ρ)) A)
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
  have hm : ∀ l, β l = false → mRec P l r = mRec P l r' := fun l hb => funext fun ℓ =>
    h _ (by change gBasis (β l) (ℓ, 4) = false; simp [gBasis, hb])
  have he : ∀ k rd, eSyn P o k rd r = eSyn P o k rd r' := fun k rd => by
    have hh : ∀ i m, r (es P k ((rd, o, i, m), 3)) = r' (es P k ((rd, o, i, m), 3)) :=
      fun i m => h _ (by change ecBasisL o _ = false; simp [ecBasisL])
    funext i
    simp only [eSyn, rSyn, hh]
  have hec : ∀ k tr', trEC P o k r tr' = trEC P o k r' tr' := fun k tr' => by
    unfold trEC
    rw [he k 0, he k 1]
  have step_eq : ∀ (tr : TrZ Q L) (x : L × Op Q), trStep P β o r tr x = trStep P β o r' tr x := by
    rintro tr ⟨l, op⟩
    have hgad : trGad P (β l) l r tr op = trGad P (β l) l r' tr op := by
      cases op with
      | meas q =>
        cases hb : β l
        · simp only [trGad, Bool.false_eq_true, ↓reduceIte, hm l hb]
        · rfl
      | _ => rfl
    simp only [trStep, trEcs, hgad, hec]
  unfold track
  rw [show trStep P β o r = trStep P β o r' from funext fun tr => funext fun x => step_eq tr x]

end Frame

/-! ### One picture, then the circuit -/

section Pic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

theorem inv_init (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) (Φ : Finset (Site P))
    (F : Site P → PF) : Inv hP β o Φ F P 0 0 ⟨0, 0⟩ := by
  have h0 : ∀ q, cw o (0 : PSt (BQ P) (Site P)) (⟨0, 0⟩ : TrZ Q L) q = cst3 0 := fun q => by
    unfold cw
    rw [show bw (0 : PSt (BQ P) (Site P)) q = 0 from rfl, lp_zero]
    rfl
  refine ⟨fun _ _ => rfl, fun q j _ _ => ?_, fun _ _ => rfl⟩
  rw [h0]
  exact ⟨(show Exact3 (cst3 0) 0 from rfl).near, fun _ => rfl⟩

omit [Fintype L] in
theorem blk_disj (δ : L → Bool) (x y : L × Op Q) (hne : x.1 ≠ y.1) (s : Site P)
    (hs : s ∈ (blockProg P δ x).map Prod.fst) : s ∉ (blockProg P δ y).map Prod.fst :=
  fun hs' => hne ((owner_of_mem_block hs).symm.trans (owner_of_mem_block hs'))

/-- **Lemma 14.5 along the circuit** (X picture): the run of `C` with faults at bad locations
only (and the tape `τ`) has the decoded record of `FT(C)` as its record; without faults
(`Φ = ∅`) the tape is `phT` and the records are valid. -/
theorem exists_run (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    {Φ : Finset (Site P)} {F : Site P → PF} (ω : Site P → Bool) (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ badS hP Φ → G l = 0) ∧
      (∀ l, β l = false → (run β P G τ 0).r l = (track P β o
        (run (ftBasis P β o) (ftProg P fun l => xor (β l) o) F ω 0).r).reg l) ∧
      (Φ = ∅ → (∀ x ∈ P, τ x.1 = phT P ω x.1) ∧ ∀ x ∈ P, ValidBlock (β := β) o x
        (run (ftBasis P β o) (ftProg P fun l => xor (β l) o) F ω 0).r) := by
  set r' := (run (ftBasis P β o) (ftProg P fun l => xor (β l) o) F ω 0).r
  exact exists_run_gen hP β (blockProg P fun l => xor (β l) o) (ftBasis P β o) F ω
    (fun _ => True) r' (Inv hP β o Φ F) (trStep P β o r') (badS hP Φ) (phT P ω)
    (fun x => ValidBlock (β := β) o x r') (Φ = ∅)
    (fun sC tr => ∀ l, β l = false → sC.r l = tr.reg l)
    (fun hpre hinv hrB => inv_step hF hpre hinv fun s hs => hrB s hs trivial)
    (fun _ _ _ hinv => hinv.1) (fun x y _ _ hne s hs => blk_disj _ x y hne s hs) P [] rfl 0 0
    ⟨0, 0⟩ (inv_init hP β o Φ F) (fun _ _ => rfl)

variable (P) in
/-- **The coupling of the tapes**: the fresh logical bit of the gadget of every location, an
additive map of the tape of `FT(C)` onto the tape of `C`. -/
def piHom : (Site P → Bool) →+ (L → Bool) where
  toFun ω := phT P ω
  map_zero' := by
    funext l
    rfl
  map_add' a b := by
    funext l
    exact phL_add (a ∘ gs P l) (b ∘ gs P l)

omit [Fintype L] in
theorem piHom_surjective : Function.Surjective (piHom P) := by
  intro τ
  refine ⟨fun s => decide (s = gs P (owner P s) (0, 0)) && τ (owner P s), ?_⟩
  funext l
  simp [piHom, phT, phL, owner, gs, DagExRec.Site.gad]
  cases τ l <;> rfl

/-- **Lemma 14.5 and the frame decomposition in one picture**: the decoded record of `FT(C)` (X
picture), for the faults `F` confined to `Φ` and every tape `ω`, is the record of `C` with faults
`G` at the bad locations and the tape `piHom ω + h`, where `G` and `h` depend on the faults
only. -/
theorem sim_pic (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool) {Φ : Finset (Site P)}
    {F : Site P → PF} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : L → PF) (h : L → Bool), (∀ l, l ∉ badS hP Φ → G l = 0) ∧
      ∀ (ω : Site P → Bool) (l : L), β l = false →
        (track P β o (run (ftBasis P β o) (ftProg P fun l => xor (β l) o) F ω 0).r).reg l =
          (run β P G (piHom P ω + h) 0).r l := by
  obtain ⟨G, τ0, hG, hrun0, -⟩ := exists_run hP β o 0 hF
  refine ⟨G, τ0, hG, fun ω l hl => ?_⟩
  obtain ⟨G0, τ1, hG0, hrun1, hid⟩ := exists_run hP β o (Φ := ∅) (F := 0) ω fun _ _ => rfl
  have hbad : badS hP (∅ : Finset (Site P)) = ∅ := (wir hP).bad_empty 1
  have hGz : ∀ l, G0 l = 0 := fun l => hG0 l (by rw [hbad]; exact Finset.notMem_empty l)
  obtain ⟨hτ, hval⟩ := hid rfl
  set prog := ftProg P fun l => xor (β l) o
  have hsplit : (run (ftBasis P β o) prog F ω 0).r =
      (run (ftBasis P β o) prog F 0 0).r + (run (ftBasis P β o) prog 0 ω 0).r := by
    have := run_add (ftBasis P β o) prog F 0 0 ω (0 : PSt (BQ P) (Site P)) 0
    simp only [add_zero, zero_add, pst_zero_add_zero] at this
    rw [this]
    rfl
  rw [hsplit, track_add _ _ hval, Pi.add_apply]
  have e0 : (track P β o (run (ftBasis P β o) prog F 0 0).r).reg l =
      (run β P G τ0 0).r l := (hrun0 l hl).symm
  have e1 : (track P β o (run (ftBasis P β o) prog 0 ω 0).r).reg l =
      (run β P 0 (piHom P ω) 0).r l :=
    (hrun1 l hl).symm.trans (congrArg (fun s : PSt Q L => s.r l)
      (run_congr (β := β) (β' := β) (P := P) (F := G0) (F' := 0) (ω := τ1) (ω' := piHom P ω)
        (fun x hx => ⟨rfl, hGz x.1, hτ x hx⟩) 0))
  rw [e0, e1]
  have := run_add β P G 0 τ0 (piHom P ω) (0 : PSt Q L) 0
  simp only [add_zero, pst_zero_add_zero] at this
  rw [add_comm (piHom P ω), this]
  rfl

end Pic

section Circ

variable {Out : Type}

theorem ft_readout (o : Bool) (C : Circuit Out) (r : (ft o C).L → Bool) :
    (ft o C).readout r = C.readout fun l =>
      if C.basis l then (track C.prog (fun l => !C.basis l) (!o) r).reg l
      else (track C.prog C.basis o r).reg l := rfl

/-- **The outcome of `FT(C)`**: the readout of `C` on the record decoded from the X picture (for
the `Z` measurements) and from the Z picture, which is the X picture of the dual orientation
(for the `X` measurements). -/
theorem ft_outcome (o : Bool) (C : Circuit Out) (F : (ft o C).L → Fault)
    (ω : (ft o C).L → Bool) : (ft o C).outcome F ω = C.readout fun l =>
      if C.basis l then (track C.prog (fun l => !C.basis l) (!o)
        (run (ftBasis C.prog (fun l => !C.basis l) (!o))
          (ftProg C.prog fun l => xor (!C.basis l) (!o)) (fun s => (F s).2) ω 0).r).reg l
      else (track C.prog C.basis o (run (ftBasis C.prog C.basis o)
        (ftProg C.prog fun l => xor (C.basis l) o) (fun s => (F s).1) ω 0).r).reg l := by
  have hdual : (fun s => !(ft o C).basis s) = ftBasis C.prog (fun l => !C.basis l) (!o) :=
    funext fun s => (ftBasis_dual C.prog C.basis o s).symm
  have hz : (ft o C).zRun F ω = run (ftBasis C.prog (fun l => !C.basis l) (!o))
      (ftProg C.prog fun l => xor (!C.basis l) (!o)) (fun s => (F s).2) ω 0 := by
    rw [Circuit.zRun, hdual, ftProg_dual]
    rfl
  have hx : (ft o C).xRun F ω = run (ftBasis C.prog C.basis o)
      (ftProg C.prog fun l => xor (C.basis l) o) (fun s => (F s).1) ω 0 := rfl
  have tz : track C.prog (fun l => !C.basis l) (!o) ((ft o C).record F ω) =
      track C.prog (fun l => !C.basis l) (!o) (run (ftBasis C.prog (fun l => !C.basis l) (!o))
        (ftProg C.prog fun l => xor (!C.basis l) (!o)) (fun s => (F s).2) ω 0).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = true := by
      rw [ftBasis_dual] at hs
      have h2 : ftBasis C.prog C.basis o s = true := by simpa using hs
      exact h2
    simp only [Circuit.record, hb, ↓reduceIte, hz]
  have tx : track C.prog C.basis o ((ft o C).record F ω) = track C.prog C.basis o
      (run (ftBasis C.prog C.basis o) (ftProg C.prog fun l => xor (C.basis l) o)
        (fun s => (F s).1) ω 0).r := by
    refine track_congr fun s hs => ?_
    have hb : (ft o C).basis s = false := hs
    simp only [Circuit.record, hb, Bool.false_eq_true, ↓reduceIte, hx]
  rw [Circuit.outcome, ft_readout, tz, tx]

/-- **Lemma 14.5 for CSS circuits and the Bacon–Shor code** (both pictures, with the frame
decomposition): for every fault path `Φ` of `FT(C)` and Pauli faults `F` confined to it, there
are Pauli faults `G` of `C` confined to the bad locations (Procedure 14.1, Definition 14.4,
`t = 1`) and a tape shift `h` such that for every random tape `ω` of `FT(C)` the outcome of
`FT(C)` is the outcome of `C` with the faults `G` and the tape `piHom ω + h`. -/
theorem exists_sim (o : Bool) (C : Circuit Out) {Φ : Finset (ft o C).L}
    {F : (ft o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup Φ → G l = 0) ∧ ∃ h : C.L → Bool,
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
    simp [this]
  · rw [ex ω l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    simp [hx']

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for CSS circuits and the Bacon–Shor code** (Gottesman, Lemma 14.5 and
Theorem 14.6, `t = 1`): `FT(C)` and `C` form a `LevelReduction`, the bad locations being those of
Procedure 14.1 with the criterion of Definition 14.4 and the malignant sets of a location the
pairs of locations of its exRec. -/
noncomputable def levelReduction (o : Bool) (C : Circuit Out) :
    LevelReduction (noisy (ft o C)) (noisy C) where
  bad Φ := badS C.nodup Φ
  malignant j :=
    ((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => GLab) j fun _ => false).powersetCard 2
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
  have hbad : badS C.nodup (∅ : Finset (ft o C).L) = ∅ := (wir C.nodup).bad_empty 1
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

/-- **The concatenated Bacon–Shor tower** (Gottesman, Definition 14.9): `C_0 = C` and
`C_{k+1} = FT(C_k)`, the level `k + 1` simulating the level `k` with the `[[9, 1, 3]]`
Bacon–Shor code. Every level is a CSS circuit. -/
noncomputable def tower (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => ft false (tower C k)

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_zero (C : Circuit Out) : tower C 0 = C := rfl

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_succ (C : Circuit Out) (k : ℕ) : tower C (k + 1) = ft false (tower C k) := rfl

/-- The threshold `p_th = 1 / C(A, 2)` of the tower, `A = 399` (eq. (14.50) with `t = 1`). -/
noncomputable abbrev towerThreshold : ℝ :=
  thresholdRate ((399 : ℕ).choose 2) 1

theorem towerThreshold_eq : towerThreshold = 1 / 79401 := by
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
/-- **The overhead of the tower**: the level `l` has at most `207 ^ l` times as many locations as
the original circuit. -/
theorem card_tower_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (tower C l).L ≤ 207 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (tower C k).L) (fun k => card_ft_le false (tower C k)) l

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for CSS circuits and the Bacon–Shor code, unconditionally** (Gottesman,
p. 273, with eqs. (14.49), (14.50), (14.57), `t = 1`). Let `C` be any CSS circuit with `T`
locations and `0 ≤ p ≤ p_th = 1 / C(399, 2) = 1 / 79401`. Under every adversarial local
stochastic noise of rate at most `p` (Pauli faults) on the level `l` Bacon–Shor simulation of
`C`, the outcome distribution is within `T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal outcome
distribution of `C`. Every level is `BSTower.levelReduction`. -/
theorem tower_statDist_le (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (tower C k).L) (A := 399)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) one_ne_zero
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := ELab) (Lg := fun _ => GLab) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp l ν hν

/-- **Theorem 10.4 for CSS circuits and the Bacon–Shor code, unconditionally** (Gottesman,
p. 173): every physical rate below `p_th = 1 / 79401` is tolerated: for every `ε > 0`, all high
enough levels of the tower are `ε`-close to the ideal outcome distribution of `C` under every
adversarial local stochastic noise of rate `p`. -/
theorem tower_toleratesRate (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => noisy (tower C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (tower C k).L) (A := 399)
    (fun k => noisy (tower C k)) (fun k => levelReduction false (tower C k)) one_ne_zero
    (by norm_num)
    (fun k j => (wir (tower C k).nodup).exRec (Le := ELab) (Lg := fun _ => GLab) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp

/-- **The threshold theorem with the numbers**: for `p ≤ 1 / 79401`, the level `l` Bacon–Shor
simulation of a CSS circuit `C` with `T` locations is within `T * (1 / 79401) * (79401 p) ^ (2 ^ l)`
of the ideal outcome distribution of `C`. -/
theorem tower_statDist_le' (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 79401)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 79401 * (79401 * p) ^ (2 ^ l)) := by
  have h := tower_statDist_le C hp0 (towerThreshold_eq ▸ hp) l ν hν
  rw [towerThreshold_eq] at h
  convert h using 4
  ring

/-- **The Bell circuit under the Bacon–Shor tower**: for `p ≤ 1 / 79401`, the level `l`
simulation of the Bell circuit (`|+⟩`, `|0⟩`, `CNOT`, two `Z` measurements) outputs `(0, 0)` and
`(1, 1)` with probability `1 / 2` each, up to `5 * (1 / 79401) * (79401 p) ^ (2 ^ l)` in
statistical distance, under every adversarial local stochastic noise of rate `p`. -/
theorem bell_tower (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 79401) (l : ℕ)
    (ν : AdvNoise (noisy (tower bell l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤
      5 * (1 / 79401 * (79401 * p) ^ (2 ^ l)) := by
  have h := tower_statDist_le' bell hp0 hp l ν hν
  rwa [bell_ideal, show Fintype.card bell.L = 5 from rfl, Nat.cast_ofNat] at h

end Tower

end BSTower
