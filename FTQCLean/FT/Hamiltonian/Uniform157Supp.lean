/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Lift
import FTQCLean.FT.Hamiltonian.Uniform157SymFr
import FTQCLean.FT.Hamiltonian.Uniform157Fill
import FTQCLean.FT.Tower.PhaseThreshold

/-!
# Lemma 15.7: the support of the ideal run

On the configurations of the ideal run of the Steane simulation, in the basis of the
\*-decoder, the tracked frame estimates of all the blocks decode to `0` (the records of the
comparisons are words of the simplex code and those of the EC gadgets are words of the Hamming
code).

## Main statements

* `QHam.goodRec_recS`: the records read on the support of the ideal run are valid.
* `QHam.starFam_e_eq_zero`, `QHam.dec_e_of_runB0_ne_zero`: the frame estimates vanish.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The records of the ideal run are valid -/

/-- A branch of positive amplitude in the ideal run has a record of positive probability. -/
theorem recDist_ne_zero_of_runC (D : STower.Circuit Out) {m : D.L → Bool} {y : D.Q → F2}
    (h : runC D.prog (idealM D) (m, y) ≠ 0) : D.recDist 0 (regRec D.prog m) ≠ 0 := by
  rw [runC_idealM_prog] at h
  have hb : 0 < D.branchProb 0 m :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr h)
      (single_le_sum (f := fun u => Complex.normSq (D.krausOf 0 m u 0))
        (fun u _ => Complex.normSq_nonneg _) (mem_univ y))
  refine (lt_of_lt_of_le hb ?_).ne'
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m' =>
    if D.qrecord 0 m' = regRec D.prog m then D.branchProb 0 m' else 0)
    (fun m' _ => by split_ifs <;> simp [D.branchProb_nonneg]) (mem_univ m))
  have hq : D.qrecord 0 m = regRec D.prog m := (regRec_eq_qrec_zero D D.prog m).symm
  simp only [hq, ↓reduceIte]

/-- The cells of the measurements of the simulation are not transformed by the decoder. -/
theorem notMem_prepCells_of_meas (E : STower.Circuit Out) (σ : E.L → ℕ)
    {x : (ftW E σ).L × Op (ftW E σ).Q} (hx : x ∈ (ftW E σ).prog) {q : (ftW E σ).Q}
    (hq : x.2 = .meas q) : x.1 ∉ prepCells E σ := fun hmem => by
  simp only [prepCells, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨y, hy, ⟨q', hq'⟩, i, -, hxi⟩ := hmem
  rcases mem_wprog.mp hx with ⟨z, hz, rfl⟩ | ⟨c, rfl⟩
  · have hmem : (gs E.fixC.prog y.1 (Sum.inl (Sum.inl (0, Sum.inl i))),
        gadOp y.1 y.2 (Sum.inl (Sum.inl (0, Sum.inl i)))) ∈ CSSTower.ftProg E.fixC.prog :=
      List.mem_flatMap.mpr ⟨y, hy, List.mem_append_left _
        (List.mem_map.mpr ⟨_, mem_hLabels _, rfl⟩)⟩
    have hz' := List.inj_on_of_nodup_map (CSSTower.nodup_ftProg E.fixC.nodup) hz hmem
      (Sum.inl_injective hxi)
    subst hz'
    simp only [hq'] at hq
    cases hq
  · exact Sum.inr_ne_inl hxi

/-- **A configuration of the ideal run in the basis of the decoder comes from a configuration
of the ideal run** with the same cells off `QHam.prepCells`. -/
theorem exists_runC_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    ∃ s : (ftW E σ).L → Bool, (∀ l, l ∉ prepCells E σ → s l = p.1 l) ∧
      runC (ftW E σ).prog (idealM (ftW E σ)) (s, p.2 + mCopy E σ p.1) ≠ 0 := by
  rw [runB0_eq_decB] at hp
  have h : cellHad (prepCells E σ) (runC (ftW E σ).prog (idealM (ftW E σ)))
      (p.1, p.2 + mCopy E σ p.1) ≠ 0 := fun h0 => hp (by
    change mSign E σ p * cellHad (prepCells E σ) _ (mShift E σ p) = 0
    rw [mShift, h0, mul_zero])
  rw [cellHad_apply] at h
  obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  split_ifs at hs with hag
  · exact ⟨s, hag, right_ne_zero_of_mul hs⟩
  · exact absurd rfl hs

/-- The record read by the trackers depends on the cells off `QHam.prepCells` only. -/
theorem recS_congr_of_prepCells (E : STower.Circuit Out) (σ : E.L → ℕ)
    {p p' : Cfg (ftW E σ).L (ftW E σ).Q} (h : ∀ l, l ∉ prepCells E σ → p'.1 l = p.1 l) :
    recS E σ p' = recS E σ p := by
  unfold recS
  rw [regRec_congr_of_meas (ftW E σ).prog (s := p'.1) (s' := p.1) fun x hx q hq =>
    h x.1 (notMem_prepCells_of_meas E σ hx hq)]

/-- **The records read on the support of the ideal run in the basis of the decoder are
valid**: the comparisons of every verified ancilla agree and the measurements of the EC
gadgets record words of the Hamming code. -/
theorem goodRec_recS (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    GoodRec E.fixC.prog (recS E σ p) := by
  obtain ⟨s, hs, hrun⟩ := exists_runC_of_runB0_ne_zero E σ p hp
  rw [← recS_congr_of_prepCells E σ (p' := (s, p.2 + mCopy E σ p.1)) hs]
  rw [runC_ftW E σ hE hσ] at hrun
  split_ifs at hrun with hw
  · have hC : PrepFirstS ∅ E.fixC.prog := by
      have := prepFirstS_fixP (T := (∅ : Finset E.Q)) (S := ∅) (by simp) hE.prepFirst
      rwa [Finset.coe_empty] at this
    have hrec : recS E σ (s, p.2 + mCopy E σ p.1) =
        regRec (sft E.fixC).prog fun l => s (Sum.inl l) :=
      funext fun l => regRec_wfill (sft E.fixC) (sftTime E.fixC σ) s l
    rw [hrec]
    exact good_of_supportS E.fixC hC _ (recDist_ne_zero_of_runC (sft E.fixC) hrun)
  · exact absurd rfl hrun

/-! ### The frame estimates vanish on valid records -/

/-- **On a valid record the trackers estimate no frame**: from frames `0`, the frames tracked
along any list of locations are `0`. -/
theorem trackS_est_zero {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (had ph β : L → Bool) {ρ : Site P → Bool} (hρ : GoodRec P ρ) :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L), t.1.est = 0 → t.2.est = 0 →
      (trackS P had ph β false ρ ρ xs t).1.est = 0 ∧
        (trackS P had ph β false ρ ρ xs t).2.est = 0
  | [], _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, t, h1, h2 => by
    obtain ⟨e1, e2, -⟩ := trStepS_good had ph β hρ x t h1 h2
    exact trackS_est_zero had ph β hρ xs _ e1 e2

/-- On the ideal run the frames tracked before every location are `0`. -/
theorem trkBefore_est_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) (l : E.L) :
    (trkBefore E σ l p).1.est = 0 ∧ (trkBefore E σ l p).2.est = 0 :=
  trackS_est_zero _ _ _ (goodRec_recS E σ hE hσ p hp) _ _ rfl rfl

/-- On the ideal run the frames tracked at the end are `0`. -/
theorem trkEnd_est_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0) :
    (trkEnd E σ p).1.est = 0 ∧ (trkEnd E σ p).2.est = 0 :=
  trackS_est_zero _ _ _ (goodRec_recS E σ hE hσ p hp) _ _ rfl rfl

/-- **On the ideal run the frame estimates of the blocks are `0`.** -/
theorem starFam_e_eq_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : (starFam E σ).e i p = 0 := by
  rcases i with ⟨l, -⟩ | q
  · obtain ⟨h1, h2⟩ := trkBefore_est_zero E σ hE hσ p hp l
    change liveEst E σ l p = 0
    unfold liveEst
    split
    · split_ifs
      · rw [h1]; rfl
      · rw [h2]; rfl
    · rfl
  · change (trkEnd E σ p).2.est q = 0
    rw [(trkEnd_est_zero E σ hE hσ p hp).2]
    rfl

/-- **On the ideal run the frame estimates decode to `0`.** -/
theorem dec_e_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (i : {l : E.L // IsLive E l} ⊕ E.Q) : dec ((starFam E σ).e i p) = false := by
  rw [starFam_e_eq_zero E σ hE hσ p hp i]
  decide

/-- On the ideal run the signs of the decoded frame estimates are `1`. -/
theorem sgE_zero_of_runB0_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) (hp : runB0 E σ p ≠ 0)
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (starFam E σ).sgE 0 is p = 1 := by
  simp [BlockFam.sgE, dec_e_of_runB0_ne_zero E σ hE hσ p hp]

end QHam
