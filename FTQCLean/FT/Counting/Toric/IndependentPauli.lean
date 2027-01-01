/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.IndependentScaling
import FTQCLean.FT.Noise.Risk.IndependentDecisions

/-!
# Independent toric sectors and unrestricted joint Pauli recovery

Combine independent histories of the two CSS sectors into a physical
Pauli run. Both sectors can have nonzero data and readout error rates.
Optimal simultaneous success is the product of optimal sector successes,
even for a joint decoder with access to both records. In particular, the
high-noise failure bound approaches `15/16` for the two encoded qubits.
-/

open Finset Toric.Percolation

namespace Toric.Spacetime.Erased

variable {L T B M B' M' : ℕ} {p q p' q' r r' : ℝ}

abbrev Sample (L T : ℕ) := Finset (Location L T)
abbrev Record (L T : ℕ) := Fin (T + 2) → Site L → F2

/-- Draw binary histories in the two isomorphic toric coordinates and
assemble them in physical coordinates. Simultaneous X and Z give Y up to phase. -/
def run (S U : Sample L T) := PauliRun.assemble (ofSet S) (dualHistory (ofSet U))

@[simp] theorem supports_run (S U : Sample L T) : (run S U).sectorSupports = (S,U) := by
  simp [run, PauliRun.sectorSupports, faultVector_ofSet]

private def join (z x : Record L T) (t : Fin (T + 2)) : Site L ⊕ Site L → F2 :=
  Sum.elim (z t) fun v => x t v.swap

private theorem raw_run (hL : 2 ≤ L) (S U : Sample L T) :
    (run S U).raw hL = join (record (ofSet S)) (record (ofSet U)) := by
  funext t v
  rcases v with v | v
  · rw [PauliRun.raw_star]; rfl
  · simp [PauliRun.raw_face,run,join]

open Classical in
/-- Physical failure under the product of the two sector laws. -/
noncomputable def jointFailure (hL : 2 ≤ L) (D : Vote.PauliRecovery L T)
    (w w' : Sample L T → ℝ) : ℝ :=
  ∑ S, ∑ U with Vote.fails hL D (run S U), w S * w' U

open Classical in
private noncomputable def pay (hL : 2 ≤ L) (w : Sample L T → ℝ)
    (S : Sample L T) (e : Edge L → F2) :=
  if project (ofSet S) + e ∈ (toricCode L hL).C_Z then w S else 0

private theorem pay_nonneg (hL : 2 ≤ L) {w : Sample L T → ℝ} (hw : ∀ S, 0 ≤ w S)
    (S : Sample L T) (e : Edge L → F2) : 0 ≤ pay hL w S e := by
  unfold pay
  split
  · exact hw S
  · exact le_rfl

private theorem sum_pay (hL : 2 ≤ L) {w : Sample L T → ℝ} (sum : ∑ S, w S = 1)
    (d : Vote.Recovery L T) :
    ∑ S, pay hL w S (d (record (ofSet S))) = 1 - Vote.failure hL d w := by
  classical
  unfold Vote.failure pay
  rw [sum_filter, ← sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp only [sub_zero, sub_self]

private def dz (D : Vote.PauliRecovery L T) (z x : Record L T) := (D (join z x)).z
private def dx (D : Vote.PauliRecovery L T) (z x : Record L T) := dualChain (D (join z x)).x

private theorem succeeds (hL : 2 ≤ L) (D : Vote.PauliRecovery L T) (S U : Sample L T) :
    ¬Vote.fails hL D (run S U) ↔
      project (ofSet S) + dz D (record (ofSet S)) (record (ofSet U)) ∈ (toricCode L hL).C_Z ∧
      project (ofSet U) + dx D (record (ofSet S)) (record (ofSet U)) ∈ (toricCode L hL).C_Z := by
  simp only [Vote.fails, not_not, ← StabCode.toSymp_mem_hat_iff, CSSCode.mem_hat_toStabCode]
  change (D _).x + (run S U).finalError.x ∈ _ ∧ (D _).z + (run S U).finalError.z ∈ _ ↔ _
  rw [mem_xStabilizers_iff_dual, PauliRun.finalError_x, PauliRun.finalError_z, raw_run]
  have dual_add (a b : Edge L → F2) : dualChain (a + b) = dualChain a + dualChain b := rfl
  simp only [run,PauliRun.faceHistory_assemble,PauliRun.starHistory_assemble,
    project_dualHistory,dual_add,dualChain_dualChain,dz,dx]
  exact (and_comm.trans (and_congr (by rw [add_comm]) (by rw [add_comm])))

private theorem joint_success (hL : 2 ≤ L) (D : Vote.PauliRecovery L T)
    {w w' : Sample L T → ℝ} (hs : ∑ S, w S = 1) (hs' : ∑ S, w' S = 1) :
    1 - jointFailure hL D w w' =
      ∑ S, ∑ U, pay hL w S (dz D (record (ofSet S)) (record (ofSet U))) *
        pay hL w' U (dx D (record (ofSet S)) (record (ofSet U))) := by
  classical
  have he : ∑ S, ∑ U, w S * w' U = 1 := by simp [← mul_sum, hs', hs]
  unfold jointFailure pay
  rw [← he, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  have h := succeeds hL D S U
  split_ifs <;> first | ring1 | tauto

/-- **Any joint Pauli decoder**, under independent sector laws. The
lower bounds `a` and `b` apply to all decoders of each separate record. -/
theorem joint_failure_ge (hL : 2 ≤ L) (D : Vote.PauliRecovery L T)
    {w w' : Sample L T → ℝ} (hw : ∀ S, 0 ≤ w S) (hw' : ∀ S, 0 ≤ w' S)
    (hs : ∑ S, w S = 1) (hs' : ∑ S, w' S = 1)
    {a b : ℝ} (hz : ∀ d, a ≤ Vote.failure hL d w) (hx : ∀ d, b ≤ Vote.failure hL d w') :
    1 - (1 - a) * (1 - b) ≤ jointFailure hL D w w' := by
  have lb : 0 ≤ 1 - b := by
    have h := hx 0
    have hn := sum_nonneg (s := univ) fun S _ =>
      pay_nonneg hL hw' S ((0 : Vote.Recovery L T) (record (ofSet S)))
    rw [sum_pay hL hs' 0] at hn
    linarith
  have h := IndependentDecisions.joint_le (fun S => record (ofSet S))
    (fun U => record (ofSet U)) (pay hL w) (pay hL w')
    (pay_nonneg hL hw) (pay_nonneg hL hw') (b := 1 - a) lb
    (fun d => (sum_pay hL hs d).trans_le (sub_le_sub_left (hz d) _))
    (fun d => (sum_pay hL hs' d).trans_le (sub_le_sub_left (hx d) _)) (dz D) (dx D)
  rw [← joint_success hL D hs hs'] at h
  linarith

/-- Sector-by-sector recovery achieves the product of the two success
probabilities exactly. -/
theorem joint_failure_eq (hL : 2 ≤ L) (z x : Vote.Recovery L T)
    {w w' : Sample L T → ℝ} (hs : ∑ S, w S = 1) (hs' : ∑ S, w' S = 1) :
    jointFailure hL (Vote.correction z x) w w' =
      1 - (1 - Vote.failure hL z w) * (1 - Vote.failure hL x w') := by
  suffices 1 - jointFailure hL (Vote.correction z x) w w' =
      (1 - Vote.failure hL z w) * (1 - Vote.failure hL x w') by linarith
  rw [joint_success hL _ hs hs', ← sum_pay hL hs, ← sum_pay hL hs',sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun U _ => ?_
  have hx : dx (Vote.correction z x) (record (ofSet S)) (record (ofSet U)) =
      x (record (ofSet U)) := by
    change dualChain (dualChain (x _)) = _
    simp [join]
  rw [hx]
  rfl

/-- **Independent sectors at different rates.** This is a lower bound
on failure of a physical correction modulo scalar and stabilizer, with
one factor for each of the two independent records. -/
theorem joint_failure_ge_independent (hL : 2 ≤ L) (D : Vote.PauliRecovery L T)
    (hz : Windows L T B M p q r) (hx : Windows L T B' M' p' q' r') :
    1 - ((1 + 3 * Real.sqrt (r ^ M)) / 4) * ((1 + 3 * Real.sqrt (r' ^ M')) / 4) ≤
      jointFailure hL D (faultWeight (phenomRate p q)) (faultWeight (phenomRate p' q')) := by
  refine le_trans (le_of_eq ?_) (joint_failure_ge hL D
    (faultWeight_nonneg (phenomRate_nonneg hz.data hz.meas) (phenomRate_le_one hz.data' hz.meas'))
    (faultWeight_nonneg (phenomRate_nonneg hx.data hx.meas) (phenomRate_le_one hx.data' hx.meas'))
    (sum_faultWeight _) (sum_faultWeight _) (hz.failure_ge hL) (hx.failure_ge hL))
  ring

/-- Explicit bound without user-specified block parameters, including
independent X and Z errors at each qubit and both readout families. -/
theorem joint_failure_ge_half (hL : 2 ≤ L) (hT : 1 ≤ T) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 64 * (1 / 2 - q) ^ 2 ≤ p)
    (D : Vote.PauliRecovery L T) :
    1 - ((1 + 3 * Real.sqrt (Sites.bound L (1 / 10) ^ ⌊T * p⌋₊)) / 4) ^ 2 ≤
      jointFailure hL D (faultWeight (phenomRate p q)) (faultWeight (phenomRate p q)) := by
  have hz := windows_half hL hT hp hp' hq hq' (Nat.floor_le (by positivity)) hr
  rw [sq]
  exact joint_failure_ge_independent hL D hz hz

open Filter in
/-- **All four logical Pauli bits.** Even unrestricted joint recovery
fails with probability at least `15/16 - o(1)` uniformly in the specified
range. The record contains a perfect terminal measurement. -/
theorem eventually_joint_failure_ge {ε : ℝ} (he : ε < 15 / 16) :
    ∀ᶠ L : ℕ in atTop, ∀ (hL : 2 ≤ L) (T : ℕ) (_ : 1 ≤ T) (p q : ℝ),
      0 < p → p ≤ 1 / 2 → 0 ≤ q → q ≤ 1 →
      max ((1 : ℝ) / T) (25 * (1 / 2 - q) ^ 2) ≤ p → ∀ D : Vote.PauliRecovery L T,
      ε < jointFailure hL D (faultWeight (phenomRate p q)) (faultWeight (phenomRate p q)) := by
  have hsq : 1 / 4 < Real.sqrt (1 - ε) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  obtain ⟨a,ha,ha'⟩ := exists_between (show 1 - Real.sqrt (1 - ε) < 3 / 4 by linarith)
  filter_upwards [eventually_failure_ge ha'] with L hl
  intro hL T hT p q hp hp' hq hq' hr D
  have h := fun d => (hl hL T hT p q hp hp' hq hq' hr d).le
  have hn := faultWeight_nonneg (p := phenomRate (L := L) (T := T) p q) (phenomRate_nonneg hp.le hq)
    (phenomRate_le_one (by linarith) hq')
  refine lt_of_lt_of_le ?_ (joint_failure_ge hL D hn hn (sum_faultWeight _) (sum_faultWeight _) h h)
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - ε by linarith)]

end Toric.Spacetime.Erased
