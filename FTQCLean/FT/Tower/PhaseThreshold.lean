/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseStep

/-!
# The threshold theorem for Clifford circuits with the Steane code

This file proves the threshold theorem (Gottesman's Theorems 10.4 and 14.7) for the concatenated
Steane code in the Born-rule semantics, for **Clifford circuits**: preparations, `CNOT`s,
Hadamard gates, phase gates `S` and `S†`, waits and measurements, in the `Z` or `X` basis
(`STower.Circuit`). The tower is `C_0 = C`, `C_{k+1} = FT(C_k')` (`STower.towerS`), where `C_k'`
is `C_k` with its waits on unprepared qubits turned into preparations (`STower.fixC`) and `FT`
(`STower.sft`) has the transversal Hadamard `H^⊗7` and the transversal phase gate `(S†)^⊗7`
(for `S`; `S^⊗7` for `S†`) as gadgets. The final theorem has no hypothesis on the levels of the
tower: every level has its Hadamard and phase gates on prepared qubits if `C` does
(`STower.prepFirstH_towerS`).

## Main statements

* `STower.frame_simS` (Lemma 14.5 for the Pauli frames): the decoded Pauli frame of `FT(C)` with
  faults confined to `Φ` is the Pauli frame of `C` with faults that are trivial at the good
  locations.
* `STower.push_sft`: the decoded ideal records of `FT(C)` have the ideal record distribution of
  `C`.
* `STower.bornLaw_sft` (Lemma 14.5 and Theorem 14.6): with faults confined to `Φ`, the Born-rule
  outcome distribution of `FT(C)` is that of `C` with faults confined to the bad locations.
* `STower.levelReductionS`: `FT(D')` and `D` form a level reduction, for every `D` whose
  Hadamard and phase gates act on prepared qubits.
* `STower.towerS_born_statDist_le` (**Theorem 14.7 for Clifford circuits**, no hypothesis on the
  levels) and `STower.towerS_born_toleratesRate` (**Theorem 10.4**), with the threshold
  `p_th = 1 / 327645` and `A = 810`.
* `STower.phaseMinus_towerS_born`: the tower applied to `S² H |0⟩` measured in the `X` basis
  (ideal outcome `1`), which the hypotheses of the theorem allow.

## The model

* Pauli faults fixed in advance by an adversarial local stochastic noise of the locations of the
  circuit (`STower.snoisy`); every location, Hadamard and phase gates included, can fail.
* All qubits start in `|0⟩`; the statistics are those of the Born rule
  (`STower.Circuit.bornLaw`), with the Kraus operators of the gates (`STower.skraus`).

## Restrictions

* Every location of `C` other than a wait acts on prepared qubits, and so does every Hadamard or
  phase gate (`HTower.PrepFirstH` with the flags `STower.Circuit.gates`).
* The gate set is Clifford: no `T` gate (Theorem 14.7 for universal circuits needs magic state
  distillation, which is not formalized here).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definitions 10.6, 14.1, 14.9, Lemma 14.5, Theorems 14.6 and 14.7,
Section 13.1.2 (transversal gates of the Steane code).
-/

open Finset

namespace STower

open CSSTower HTower

/-! ### The decoder reads each picture on its own measurements -/

section Congr

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trStepS_congr (had ph β : L → Bool) {rX rZ r : Site P → Bool}
    (hX : ∀ s, ftBasis P β false s = false → rX s = r s)
    (hZ : ∀ s, ftBasis P β false s = true → rZ s = r s) (t : TrSt Q L × TrSt Q L)
    (x : L × Op Q) : trStepS P had ph β false rX rZ t x = trStepS P had ph β false r r t x := by
  have hZ' : ∀ s, ftBasis P (fun l => !β l) true s = false → rZ s = r s := fun s hs =>
    hZ s (by rw [← Bool.not_eq_false', ← ftBasis_dual]; exact hs)
  by_cases hS : ph x.1 = true ∧ opWait x.2 = true
  · obtain ⟨l, op⟩ := x
    obtain ⟨hp, hw⟩ := hS
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hw
    simp only [trStepS, Bool.not_false, hp, ↓reduceIte]
    rw [trEcs_congr β false hX, trEcs_congr (fun l => !β l) true hZ']
  · have hn : ph x.1 = false ∨ opWait x.2 = false := by
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact hS hc
    rw [trStepS_of_not (h := hn), trStepS_of_not (h := hn)]
    exact trackH_congr had β hX hZ [x] t

/-- **The decoder of `FT(C)` reads the X picture on the `Z` measurements and the Z picture on the
`X` measurements**. -/
theorem trackS_congr (had ph β : L → Bool) {rX rZ r : Site P → Bool}
    (hX : ∀ s, ftBasis P β false s = false → rX s = r s)
    (hZ : ∀ s, ftBasis P β false s = true → rZ s = r s) :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L),
      trackS P had ph β false rX rZ xs t = trackS P had ph β false r r xs t := by
  intro xs
  induction xs with
  | nil => exact fun _ => by simp only [trackS, List.foldl_nil]
  | cons x xs ih =>
    intro t
    simp only [trackS, List.foldl_cons]
    rw [trStepS_congr had ph β hX hZ t x]
    exact ih _

end Congr

/-! ### The decoder on valid records -/

section Additive

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trStepS_rel (had ph β : L → Bool) {φ ρ : Site P → Bool} (hρ : GoodRec P ρ)
    (x : L × Op Q) {A B C : TrSt Q L × TrSt Q L} (h1 : TrRel A.1 B.1 C.1)
    (h2 : TrRel A.2 B.2 C.2) :
    TrRel (trStepS P had ph β false (φ + ρ) (φ + ρ) A x).1 (trStepS P had ph β false φ φ B x).1
        (trStepS P had ph β false ρ ρ C x).1 ∧
      TrRel (trStepS P had ph β false (φ + ρ) (φ + ρ) A x).2
        (trStepS P had ph β false φ φ B x).2 (trStepS P had ph β false ρ ρ C x).2 := by
  by_cases hS : ph x.1 = true ∧ opWait x.2 = true
  · obtain ⟨l, op⟩ := x
    obtain ⟨hp, hw⟩ := hS
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hw
    simp only [trStepS, Bool.not_false, hp, ↓reduceIte]
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    have hu : TrRel ⟨Function.update A.2.est q (A.2.est q + A.1.est q), A.2.reg⟩
        ⟨Function.update B.2.est q (B.2.est q + B.1.est q), B.2.reg⟩
        ⟨Function.update C.2.est q (C.2.est q + C.1.est q), C.2.reg⟩ :=
      ⟨by simp only [a1, b1], by simp only [a2, b2, Pi.zero_apply, add_zero, update_zero_w7],
        b3⟩
    exact ⟨trEcs_rel l φ ρ [q] (fun _ _ _ => validEC_of_good hρ _ _) ⟨a1, a2, a3⟩,
      trEcs_rel l φ ρ [q] (fun _ _ _ => validEC_of_good hρ _ _) hu⟩
  · have hn : ph x.1 = false ∨ opWait x.2 = false := by
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact hS hc
    rw [trStepS_of_not (h := hn), trStepS_of_not (h := hn), trStepS_of_not (h := hn)]
    exact trStepH_rel (φ := φ) had β hρ x h1 h2

theorem trackS_rel (had ph β : L → Bool) {φ ρ : Site P → Bool} (hρ : GoodRec P ρ) :
    ∀ (xs : List (L × Op Q)) {A B C : TrSt Q L × TrSt Q L}, TrRel A.1 B.1 C.1 →
      TrRel A.2 B.2 C.2 →
      TrRel (trackS P had ph β false (φ + ρ) (φ + ρ) xs A).1
          (trackS P had ph β false φ φ xs B).1 (trackS P had ph β false ρ ρ xs C).1 ∧
        TrRel (trackS P had ph β false (φ + ρ) (φ + ρ) xs A).2
          (trackS P had ph β false φ φ xs B).2 (trackS P had ph β false ρ ρ xs C).2
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, _, _, _, h1, h2 => by
    obtain ⟨k1, k2⟩ := trStepS_rel had ph β hρ x h1 h2
    exact trackS_rel had ph β hρ xs k1 k2

/-- **The decoder is additive along valid records**: on `φ + ρ`, with `ρ` valid, it decodes the
sum of the decoded records. -/
theorem decRecS_add (had ph β : L → Bool) (φ ρ : Site P → Bool) (hρ : GoodRec P ρ) :
    decRecS P had ph β false (φ + ρ) = decRecS P had ph β false φ + decRecS P had ph β false ρ := by
  have h0 : TrRel (⟨0, 0⟩ : TrSt Q L) ⟨0, 0⟩ ⟨0, 0⟩ := ⟨rfl, rfl, by funext l; rfl⟩
  obtain ⟨k1, k2⟩ := trackS_rel (φ := φ) had ph β hρ P (A := (⟨0, 0⟩, ⟨0, 0⟩))
    (B := (⟨0, 0⟩, ⟨0, 0⟩)) (C := (⟨0, 0⟩, ⟨0, 0⟩)) h0 h0
  funext l
  simp only [decRecS, Pi.add_apply, k1.2.2, k2.2.2]
  split_ifs <;> rfl

end Additive

section Formula

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trStepS_good (had ph β : L → Bool) {ρ : Site P → Bool} (hρ : GoodRec P ρ) (x : L × Op Q)
    (t : TrSt Q L × TrSt Q L) (h1 : t.1.est = 0) (h2 : t.2.est = 0) :
    (trStepS P had ph β false ρ ρ t x).1.est = 0 ∧ (trStepS P had ph β false ρ ρ t x).2.est = 0 ∧
      ∀ l', comb β (trStepS P had ph β false ρ ρ t x) l' =
        if l' = x.1 ∧ isMeas x.2 = true then par (hRec (gs P x.1) ρ) else comb β t l' := by
  have hrel : TrRel t.1 ⟨t.1.est, 0⟩ t.1 := ⟨rfl, h1, by funext l; simp⟩
  have hrel2 : TrRel t.2 ⟨t.2.est, 0⟩ t.2 := ⟨rfl, h2, by funext l; simp⟩
  obtain ⟨k1, k2⟩ := trStepS_rel (φ := 0) had ph β hρ x (A := t) (B := (⟨t.1.est, 0⟩,
    ⟨t.2.est, 0⟩)) (C := t) hrel hrel2
  refine ⟨k1.2.1, k2.2.1, fun l' => ?_⟩
  by_cases hS : ph x.1 = true ∧ opWait x.2 = true
  · obtain ⟨l, op⟩ := x
    obtain ⟨hp, hw⟩ := hS
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hw
    have e : trStepS P had ph β false ρ ρ t (l, .wait q) = (trEcs P false l ρ t.1 [q],
        trEcs P true l ρ ⟨Function.update t.2.est q (t.2.est q + t.1.est q), t.2.reg⟩ [q]) := by
      simp only [trStepS, Bool.not_false, hp, ↓reduceIte]
    rw [e]
    simp only [comb, trEcs_reg, isMeas, Bool.false_eq_true, and_false, ↓reduceIte]
  · have hn : ph x.1 = false ∨ opWait x.2 = false := by
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact hS hc
    rw [trStepS_of_not (h := hn)]
    exact (trStepH_good had β hρ x t h1 h2).2.2 l'

theorem trackS_good (hP : (P.map Prod.fst).Nodup) (had ph β : L → Bool) {ρ : Site P → Bool}
    (hρ : GoodRec P ρ) : ∀ (xs : List (L × Op Q)), (xs.map Prod.fst).Nodup →
      (∀ x ∈ xs, x ∈ P) → ∀ (t : TrSt Q L × TrSt Q L), t.1.est = 0 → t.2.est = 0 →
      ∀ l, comb β (trackS P had ph β false ρ ρ xs t) l =
        if l ∈ xs.map Prod.fst ∧ isMeasAt P l = true then par (hRec (gs P l) ρ) else comb β t l
  | [], _, _, t, _, _, l => by simp [trackS]
  | x :: xs, hnd, hsub, t, h1, h2, l => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨e1, e2, e3⟩ := trStepS_good had ph β hρ x t h1 h2
    have ih := trackS_good hP had ph β hρ xs hnd.2
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) _ e1 e2 l
    have hx : x ∈ P := hsub x List.mem_cons_self
    change comb β (trackS P had ph β false ρ ρ xs (trStepS P had ph β false ρ ρ t x)) l = _
    rw [ih, e3]
    by_cases hl : l = x.1
    · subst hl
      simp only [hnd.1, List.map_cons, List.mem_cons, true_or, true_and, isMeasAt_of_mem hP hx]
      cases isMeas x.2 <;> simp
    · simp only [hl, false_and, ↓reduceIte, List.map_cons, List.mem_cons, false_or]

theorem decRecS_good (hP : (P.map Prod.fst).Nodup) (had ph β : L → Bool) {ρ : Site P → Bool}
    (hρ : GoodRec P ρ) : decRecS P had ph β false ρ = tm P ρ := by
  funext l
  have h := trackS_good hP had ph β hρ P hP (fun _ h => h) (⟨0, 0⟩, ⟨0, 0⟩) rfl rfl l
  change comb β _ l = _
  rw [h, tm]
  by_cases hm : isMeasAt P l = true
  · have hl : l ∈ P.map Prod.fst := by
      unfold isMeasAt at hm
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨x, hx, hxl, -⟩ := hm
      exact List.mem_map.mpr ⟨x, hx, hxl⟩
    simp [hl, hm]
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, and_false, ↓reduceIte, Bool.false_and, comb]
    split_ifs <;> rfl

end Formula

/-! ### The ideal records of `FT(C)` are valid -/

section Support

variable {Out : Type}

/-- **An admissible character with decoded character `0` is a deterministic parity of the ideal
records of `FT(C)`**: it vanishes on every record of positive Born probability. -/
theorem dot_of_supportS (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (c : (sft C).L → Bool)
    (hc : Adm C.prog c) (ha : aOf C.prog c = fun _ => false) (r : (sft C).L → Bool)
    (hr : (sft C).recDist 0 r ≠ 0) : c ⬝ᵥ r = false := by
  have h1 := fhat_sft C hC c hc
  rw [ha] at h1
  have h2 : fhat (C.recDist 0) (fun _ => false) = 1 := by
    rw [← C.sum_recDist 0]
    simp [fhat, chiR]
  have hsum : ∑ r', (sft C).recDist 0 r' * (1 - chiR c r') = 0 := by
    have := (sft C).sum_recDist 0
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [this, ← fhat, h1, h2, sub_self]
  have hnn : ∀ r', 0 ≤ (sft C).recDist 0 r' * (1 - chiR c r') := by
    intro r'
    refine mul_nonneg ((sft C).recDist_nonneg 0 r') ?_
    rcases chiR_pm c r' with h | h <;> rw [h] <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn r').mp hsum r (Finset.mem_univ r)
  have hchi : chiR c r = 1 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hr
    · linarith
  exact (chiR_eq_one_iff c r).mp hchi

/-- **The ideal records of `FT(C)` are valid.** -/
theorem good_of_supportS (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (r : (sft C).L → Bool)
    (hr : (sft C).recDist 0 r ≠ 0) : GoodRec C.prog r := by
  have d := dot_of_supportS C hC
  refine ⟨fun l => ⟨?_, fun j => ⟨?_, ?_⟩⟩, fun k h => ⟨?_, fun j => ⟨?_, ?_⟩⟩⟩
  · refine (syn_iff_rows _).mpr fun k => ?_
    have := d _ (adm_chkG l (syn_rowW k) (par_rowW k)).1 (adm_chkG l (syn_rowW k) (par_rowW k)).2
      r hr
    exact (chkG_dot _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k => ?_
    have := d _ (adm_chkGP l j (syn_rowW k)).1 (adm_chkGP l j (syn_rowW k)).2 r hr
    exact (chkGP_dot _ _ _ _).symm.trans this
  · rw [par_eq_ones]
    have := d _ (adm_chkGP l j syn_ones).1 (adm_chkGP l j syn_ones).2 r hr
    exact (chkGP_dot _ _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k' => ?_
    have := d _ (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩).1
      (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩).2 r hr
    exact (chkE_dot _ _ _ _).symm.trans this
  · refine (syn_iff_rows _).mpr fun k' => ?_
    have := d _ (adm_chkEP k h j (syn_rowW k')).1 (adm_chkEP k h j (syn_rowW k')).2 r hr
    exact (chkEP_dot _ _ _ _ _).symm.trans this
  · rw [par_eq_ones]
    have := d _ (adm_chkEP k h j syn_ones).1 (adm_chkEP k h j syn_ones).2 r hr
    exact (chkEP_dot _ _ _ _ _).symm.trans this

end Support

/-! ### The record distribution sees the characters on the measurements only -/

section Mask

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem sstep_mask (β h p d c c' : Bool) (op : Op Q) (f : Fault) (w : PV Q)
    (hm : isMeas op = false) : sstep β h p d c op f w = sstep β h p d c' op f w := by
  cases op <;> simp_all [sstep, hstep, fsgn, measFlip, hbase, isMeas]

theorem sback_mask (β had ph dg : L → Bool) {a a' : L → Bool} (F : L → Fault)
    {P : List (L × Op Q)} (h : ∀ x ∈ P, isMeas x.2 = true → a x.1 = a' x.1) (W : PW Q) :
    sback β had ph dg a F P W = sback β had ph dg a' F P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, sback_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rcases sback β had ph dg a' F P W with _ | w
    · rfl
    · cases hm : isMeas x.2
      · exact sstep_mask _ _ _ _ _ _ _ _ _ hm
      · rw [h x List.mem_cons_self hm]

end Mask

/-- **The record distribution of a circuit sees the characters on its measurements only.** -/
theorem fhat_maskS {Out : Type} (C : Circuit Out) (F : C.L → Fault) {a a' : C.L → Bool}
    (h : ∀ x ∈ C.prog, isMeas x.2 = true → a x.1 = a' x.1) :
    fhat (C.recDist F) a = fhat (C.recDist F) a' := by
  apply Complex.ofReal_injective
  rw [C.fourier_recDist, C.fourier_recDist, Circuit.heis, Circuit.heis, sback_mask _ _ _ _ _ h]

/-! ### The simulation -/

section Main

variable {Out : Type}

/-- **The frame of `FT(C)` decodes to a frame of `C`** (Lemma 14.5 for the Pauli frames): the
decoded record of the Pauli frame of `FT(C)` with the faults `F` confined to `Φ` is the record of
the Pauli frame of `C` with faults `G` that are trivial (`gaugeF`) at the good locations. -/
theorem frame_simS (C : Circuit Out) {Φ : Finset (sft C).L} {F : (sft C).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ →
      ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) ∧
      C.frec G = decRecS C.prog C.had C.ph C.basis false ((sft C).frec F) := by
  have hfr : (sft C).frec F = crec (ftBasis C.prog C.basis false)
      (STower.frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph) F
        (C.prog.flatMap (blockProg C.prog)) 0) := rfl
  rw [hfr]
  generalize hS : STower.frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had)
    (ftHad C.prog C.ph) F (C.prog.flatMap (blockProg C.prog)) 0 = S
  obtain ⟨G, hG, h1, h2⟩ := exists_run_s (hP := C.nodup) (β := C.basis) (had := C.had)
    (ph := C.ph) (Φ := Φ) (F := F) hF S.1.r S.2.r C.prog [] rfl 0 0 0 ⟨0, 0⟩ ⟨0, 0⟩
    (inv_init C.nodup C.basis Φ _) (inv_init C.nodup _ Φ _) (jinv_init C.nodup Φ)
    (by rw [← hS]) (by rw [← hS])
  refine ⟨G, hG, ?_⟩
  have hc := trackS_congr (P := C.prog) C.had C.ph C.basis (rX := S.1.r) (rZ := S.2.r)
    (r := crec (ftBasis C.prog C.basis false) S) (fun s hs => by simp [crec, hs])
    (fun s hs => by simp [crec, hs]) C.prog (⟨0, 0⟩, ⟨0, 0⟩)
  funext l
  have e : decRecS C.prog C.had C.ph C.basis false (crec (ftBasis C.prog C.basis false) S) l =
      if C.basis l then (trackS C.prog C.had C.ph C.basis false S.1.r S.2.r C.prog
        (⟨0, 0⟩, ⟨0, 0⟩)).2.reg l
      else (trackS C.prog C.had C.ph C.basis false S.1.r S.2.r C.prog
        (⟨0, 0⟩, ⟨0, 0⟩)).1.reg l := by
    rw [decRecS, hc]
  rw [e, Circuit.frec, crec]
  split_ifs with hb
  · exact h2 l hb
  · exact h1 l (by simpa using hb)

/-- **The decoded ideal records of `FT(C)` have the ideal record distribution of `C`.** -/
theorem push_sft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) :
    (fun m => ∑ ρ, if tm C.prog ρ = m then (sft C).recDist 0 ρ else 0) = C.recDist 0 := by
  refine eq_of_fhat_eq fun a => ?_
  have e1 : fhat (fun m => ∑ ρ, if tm C.prog ρ = m then (sft C).recDist 0 ρ else 0) a =
      fhat ((sft C).recDist 0) (cOf C.prog a) := by
    simp only [fhat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_eq_single (tm C.prog ρ)]
    · simp only [↓reduceIte]
      congr 1
      exact chiR_tm a ρ
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  rw [e1, fhat_sft C hC _ (adm_cOf a).1, (adm_cOf a).2]
  exact fhat_maskS C 0 fun x hx hm => by
    rw [isMeasAt_of_mem C.nodup (l := x.1) (op := x.2) hx, hm, Bool.and_true]

/-- **Trivial faults at the good locations can be removed.** -/
theorem exists_confinedS (C : Circuit Out) (B : Finset C.L) (G : C.L → Fault)
    (hG : ∀ x ∈ C.prog, x.1 ∉ B → ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) :
    ∃ G' : C.L → Fault, (∀ l, l ∉ B → G' l = 0) ∧ C.recDist G' = C.recDist G := by
  have hx : ∀ l, ∃ op, (l, op) ∈ C.prog := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
    exact ⟨x.2, hx⟩
  choose op hop using hx
  have hop' : ∀ y ∈ C.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map C.nodup (hop y.1) hy rfl)
  have hb : ∀ l, l ∉ B → ∃ b, G l = gaugeF (C.basis l) (op l) b := fun l hl =>
    hG (l, op l) (hop l) hl
  choose! b hb using hb
  refine ⟨fun l => if l ∈ B then G l else 0, fun l hl => by simp [hl], ?_⟩
  have e : G = fun l => (if l ∈ B then G l else 0) +
      gaugeF (C.basis l) (op l) (if l ∈ B then false else b l) := by
    funext l
    by_cases hl : l ∈ B
    · simp [hl, gaugeF_false]
    · simp [hl, ← hb l hl]
  have h := C.recDist_gauge (fun l => if l ∈ B then G l else 0)
    (fun l => if l ∈ B then false else b l) op hop'
  rw [← e] at h
  exact h.symm

variable [DecidableEq Out]

/-- **The simulation theorem for Clifford circuits** (Lemma 14.5 and Theorem 14.6 for the Born
rule): with Pauli faults `F` confined to `Φ`, the Born-rule outcome distribution of `FT(C)` is
that of `C` with Pauli faults confined to the bad locations of `Φ`. -/
theorem bornLaw_sft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) {Φ : Finset (sft C).L}
    {F : (sft C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badX C.nodup Φ → G l = 0) ∧
      C.bornLaw G = (sft C).bornLaw F := by
  obtain ⟨G, hG, hfr⟩ := frame_simS C hF
  obtain ⟨G', hG', hd⟩ := exists_confinedS C _ G hG
  refine ⟨G', hG', funext fun x => ?_⟩
  rw [Circuit.bornLaw_eq, Circuit.bornLaw_eq, hd, (sft C).recDist_shift F, C.recDist_shift G]
  set φ := (sft C).frec F
  set R : (C.L → Bool) → Prop := fun m => C.readout (m + C.frec G) = x
  have step1 : ∑ r, (if (sft C).readout r = x then (sft C).recDist 0 (r + φ) else 0) =
      ∑ ρ, if R (tm C.prog ρ) then (sft C).recDist 0 ρ else 0 := by
    refine (Equiv.sum_comp (Equiv.addRight φ) _).symm.trans (Finset.sum_congr rfl fun ρ _ => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc, bvec_add_self, add_zero]
    by_cases h0 : (sft C).recDist 0 ρ = 0
    · simp [h0]
    · have hg := good_of_supportS C hC ρ h0
      have hr : (sft C).readout (ρ + φ) = C.readout (tm C.prog ρ + C.frec G) := by
        rw [sft_readout, add_comm]
        refine congrArg C.readout ((decRecS_add C.had C.ph C.basis φ ρ hg).trans ?_)
        rw [← hfr, decRecS_good C.nodup _ _ _ hg, add_comm]
      simp only [hr, R]
  have step2 : ∑ ρ, (if R (tm C.prog ρ) then (sft C).recDist 0 ρ else 0) =
      ∑ m, if R m then ∑ ρ, (if tm C.prog ρ = m then (sft C).recDist 0 ρ else 0) else 0 := by
    have e : ∀ m, (if R m then ∑ ρ, (if tm C.prog ρ = m then (sft C).recDist 0 ρ else 0)
        else 0) = ∑ ρ, if tm C.prog ρ = m then (if R (tm C.prog ρ) then (sft C).recDist 0 ρ
          else 0) else 0 := by
      intro m
      split_ifs with hR
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs <;> simp_all
      · symm
        refine Finset.sum_eq_zero fun ρ _ => ?_
        split_ifs <;> simp_all
    simp only [e]
    rw [Finset.sum_comm]
    simp
  have step3 : ∑ m, (if R m then C.recDist 0 m else 0) =
      ∑ r, if C.readout r = x then C.recDist 0 (r + C.frec G) else 0 := by
    refine ((Equiv.sum_comp (Equiv.addRight (C.frec G)) _).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_)).symm
    simp only [Equiv.coe_addRight, R, add_assoc, bvec_add_self, add_zero]
  have hp : ∀ m, ∑ ρ, (if tm C.prog ρ = m then (sft C).recDist 0 ρ else 0) = C.recDist 0 m :=
    fun m => congrFun (push_sft C hC) m
  rw [step1, step2]
  simp only [hp]
  exact step3.symm

end Main

/-! ### The tower -/

section STowerSec

variable {Out : Type}

/-- The Hadamard and phase gates of `FT(C)` are the transversal gates of the gadgets of the
Hadamard and phase gates of `C`. -/
theorem ftHad_or {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (had ph : L → Bool) (s : Site P) :
    (ftHad P had s || ftHad P ph s) = ftHad P (fun l => had l || ph l) s := by
  rcases s with ⟨k, a⟩ | ⟨l, (p | ⟨_ | _, i⟩)⟩
  · rfl
  · rfl
  · simp only [ftHad, isHAt]
    cases had l <;> cases ph l <;> simp
  · rfl

/-- **`FT(D')` has its Hadamard and phase gates on prepared qubits**, if `D` does. -/
theorem prepFirstH_sft_fixC (D : Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog) :
    PrepFirstH (sft D.fixC).gates ∅ (sft D.fixC).prog := by
  have e : (sft D.fixC).gates = ftHad D.fixC.prog D.fixC.gates :=
    funext fun s => ftHad_or D.fixC.prog D.fixC.had D.fixC.ph s
  rw [e]
  exact (prepFirstH_flatMap D.fixC.nodup D.fixC.gates D.fixC.prog ∅
    (CSSTower.prepFirstS_fixC D.toHCircuit.toCircuit hD.prepFirst) fun _ h => h).mono
    fun _ hy => by obtain ⟨_, hq, _⟩ := hy; exact hq.elim

/-- **The tower for Clifford circuits**: `C_0 = C` and `C_{k+1} = FT(C_k')`, where `C_k'` is
`C_k` with its waits on unprepared qubits turned into preparations (`STower.Circuit.fixC`), the
Hadamard and phase gates of `C_k` being transversal gates in `FT(C_k')`. -/
noncomputable def towerS (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => sft ((towerS C k).fixC)

@[simp]
theorem towerS_zero (C : Circuit Out) : towerS C 0 = C := rfl

theorem towerS_succ (C : Circuit Out) (k : ℕ) : towerS C (k + 1) = sft ((towerS C k).fixC) :=
  rfl

/-- **Every level of the tower acts on prepared qubits**, Hadamard and phase gates included, if
`C` does. -/
theorem prepFirstH_towerS (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) :
    ∀ k, PrepFirstH (towerS C k).gates ∅ (towerS C k).prog
  | 0 => hC
  | k + 1 => prepFirstH_sft_fixC _ (prepFirstH_towerS C hC k)

/-- **The overhead of the tower**: at most `450 ^ l` times the locations of `C`. -/
theorem card_towerS_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (towerS C l).L ≤ 450 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (towerS C k).L)
    (fun k => card_sft_le ((towerS C k).fixC)) l

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for Clifford circuits** (Theorem 14.6 in the Born-rule semantics): `FT(D')`
and `D` form a `LevelReduction`, with the bad locations and the malignant sets of
`CSSTower.levelReduction` for `D'`. No hypothesis on the faults. -/
noncomputable def levelReductionS (D : Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog) :
    LevelReduction (snoisy (sft D.fixC)) (snoisy D) where
  bad Φ := badX D.fixC.nodup Φ
  malignant := (CSSTower.levelReduction false D.fixC.toHCircuit.toCircuit).malignant
  sim {Φ} F := by
    obtain ⟨G, hG, h⟩ := bornLaw_sft D.fixC
      (CSSTower.prepFirstS_fixC D.toHCircuit.toCircuit hD.prepFirst) (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change D.bornLaw G = (sft D.fixC).bornLaw F.val
    rw [← h]
    exact (D.bornLaw_fixC hD G).symm
  exists_disjoint_witness :=
    (CSSTower.levelReduction false D.fixC.toHCircuit.toCircuit).exists_disjoint_witness

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for Clifford circuits and the Steane code, unconditionally.** Let `C` be a
circuit of preparations, `CNOT`s, Hadamard gates, phase gates `S` and `S†`, waits and
measurements (in the `Z` or `X` basis) with `T` locations, whose locations other than waits act
on prepared qubits, as do its Hadamard and phase gates, and `0 ≤ p ≤ p_th = 1 / 327645`. Under
every adversarial local stochastic noise of rate at most `p` (Pauli faults) on the level `l` of
the tower of `C`, the Born-rule outcome distribution of the noisy level `l` is within
`T * p_th * (p / p_th) ^ (2 ^ l)` of the Born-rule outcome distribution of the ideal circuit `C`
(both on `|0…0⟩`). No hypothesis on the levels. -/
theorem towerS_born_statDist_le (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (towerS C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (towerS C k).L) (A := 810)
    (fun k => snoisy (towerS C k))
    (fun k => levelReductionS (towerS C k) (prepFirstH_towerS C hC k)) one_ne_zero (by norm_num)
    (fun k j => (wir (towerS C k).fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (towerS C k).fixC.toHCircuit.toCircuit j _) hp0 hp l ν hν

/-- **Theorem 10.4 for Clifford circuits and the Steane code, unconditionally**: every rate below
`p_th = 1 / 327645` is tolerated by the tower, in the Born-rule semantics. -/
theorem towerS_born_toleratesRate (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (towerS C k).L) I (fun k => snoisy (towerS C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (towerS C k).L) (A := 810) (I := I)
    (fun k => snoisy (towerS C k))
    (fun k => levelReductionS (towerS C k) (prepFirstH_towerS C hC k)) one_ne_zero (by norm_num)
    (fun k j => (wir (towerS C k).fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl)
    (fun k j => card_exRec_le (towerS C k).fixC.toHCircuit.toCircuit j _) hp0 hp

end STowerSec

/-! ### A circuit with phase gates -/

section Example

/-- **The phase circuit**: prepare `|0⟩`, apply a Hadamard gate and two phase gates `S`, and
measure in the `X` basis; the readout is the outcome. `S² H |0⟩ = Z |+⟩ = |−⟩`, so the outcome is
`1`; with one phase gate it would be uniform, without them `0`. -/
abbrev phaseMinus : Circuit Bool where
  Q := Fin 1
  L := Fin 5
  prog := [(0, .prep 0), (1, .wait 0), (2, .wait 0), (3, .wait 0), (4, .meas 0)]
  nodup := by decide
  complete := by decide
  basis l := l == 4
  readout r := r 4
  had l := l == 1
  ph l := l == 2 || l == 3
  dg _ := false

/-- The phase circuit acts on prepared qubits. -/
theorem prepFirstH_phaseMinus : PrepFirstH phaseMinus.gates ∅ phaseMinus.prog :=
  ⟨fun _ => Set.mem_insert _ _, fun _ => Set.mem_insert _ _, fun _ => Set.mem_insert _ _,
    Set.mem_insert _ _, trivial⟩

theorem phaseMinus_heis (a : phaseMinus.L → Bool) :
    phaseMinus.heis 0 a = some (sgn4 (a 4), 0, 0) := by
  simp only [Circuit.heis, sback, List.foldr, Pi.zero_apply]
  generalize a 4 = c4
  generalize a 3 = c3
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert c0 c1 c2 c3 c4
  decide +kernel

/-- **The ideal outcome of the phase circuit is `1`** (`S² H |0⟩ = |−⟩`). -/
theorem phaseMinus_ideal : (snoisy phaseMinus).ideal = fun b => if b then 1 else 0 := by
  set r₀ : phaseMinus.L → Bool := fun l => decide (l = 4)
  have hrd : phaseMinus.recDist 0 = fun r => if r = r₀ then 1 else 0 := by
    refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
    rw [phaseMinus.fourier_recDist, phaseMinus_heis, phaseMinus.pmatO_apply_zero]
    simp only [↓reduceIte, phaseChar_sgn4, sg_bf, fhat, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, chiR, Fin.prod_univ_five, r₀]
    cases a 4 <;> simp
  rw [snoisy_ideal]
  funext b
  rw [Circuit.bornLaw_eq, hrd, Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr]) (by simp)]
  cases b <;> simp [r₀]

variable {I : Type} [Fintype I]

/-- **The phase circuit under the tower**: for `p ≤ 1 / 327645`, the Born-rule outcome
distribution of the level `l` of the tower of the phase circuit, under every adversarial local
stochastic Pauli noise of rate `p`, gives `1` up to `5 * (1 / 327645) * (327645 p) ^ (2 ^ l)` in
statistical distance. -/
theorem phaseMinus_towerS_born (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645) (l : ℕ)
    (ν : AdvNoise (snoisy (towerS phaseMinus l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun b : Bool => if b then 1 else 0) ≤
      5 * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  have h := towerS_born_statDist_le phaseMinus prepFirstH_phaseMinus hp0
    (towerThreshold_eq ▸ hp) l ν hν
  rw [phaseMinus_ideal, towerThreshold_eq, show Fintype.card phaseMinus.L = 5 from rfl,
    Nat.cast_ofNat] at h
  convert h using 3
  ring

end Example

end STower
