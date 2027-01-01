/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VoteResources
import FTQCLean.FT.Counting.Toric.PauliFailure

/-!
# Physical Pauli recovery with almost random readouts

Apply the voting decoder to both check families of the same noisy Pauli
run. The output is a single correction in physical qubit coordinates.
The probability bound is on failure modulo phase and stabilizers, and
allows arbitrary dependence between the two sector supports.
-/

open Finset IsLocalStochastic

namespace Toric.Spacetime.Vote

variable {L T : ℕ} {Ω : Type*} [Fintype Ω]

abbrev PauliRecovery (L T : ℕ) :=
  (Fin (T + 2) → Site L ⊕ Site L → F2) → Pauli (Edge L)

/-- Decode separately in the two sectors, undo the dual relabelling of
plaquettes, and output a phase-zero physical Pauli. -/
noncomputable def correction (dz dx : Recovery L T) : PauliRecovery L T := fun r =>
  Pauli.ofSymp (Symp.mk (dualChain (dx fun t v => r t (.inr v.swap)))
    (dz fun t v => r t (.inl v)))

/-- Physical failure, allowing an arbitrary unobservable global scalar. -/
def fails (hL : 2 ≤ L) (D : PauliRecovery L T) (f : PauliRun L T) : Prop :=
  ¬∃ a : ZMod 4, GenPauli.scalar a * (D (f.raw hL) * f.finalError) ∈
    (toricCode L hL).toStabCode

def sectorFails (hL : 2 ≤ L) (d : Recovery L T) (S : Finset (Location L T)) : Prop :=
  project (ofSet S) + d (record (ofSet S)) ∉ (toricCode L hL).C_Z

theorem fails_iff (hL : 2 ≤ L) (dz dx : Recovery L T) (f : PauliRun L T) :
    fails hL (correction dz dx) f ↔ sectorFails hL dz f.sectorSupports.1 ∨
      sectorFails hL dx f.sectorSupports.2 := by
  have star : (fun t v => f.raw hL t (.inl v)) = record f.starHistory :=
    funext fun t => funext fun v => f.raw_star hL t v
  have face : (fun t v : _ => f.raw hL t (.inr v.swap)) =
      record (dualHistory f.faceHistory) := by
    funext t v
    rw [PauliRun.raw_face, Prod.swap_swap]
  simp only [sectorFails, PauliRun.sectorSupports, ofSet_support, fails,
    ← StabCode.toSymp_mem_hat_iff, CSSCode.mem_hat_toStabCode]
  change ¬((correction dz dx (f.raw hL)).x + f.finalError.x ∈ _ ∧
    (correction dz dx (f.raw hL)).z + f.finalError.z ∈ _) ↔ _
  rw [mem_xStabilizers_iff_dual, PauliRun.finalError_x, PauliRun.finalError_z]
  unfold correction
  rw [star, face]
  change ¬(dualChain (dualChain (dx (record (dualHistory f.faceHistory)))) +
      dualChain (project f.faceHistory) ∈ _ ∧
    dz (record f.starHistory) + project f.starHistory ∈ _) ↔ _
  rw [dualChain_dualChain, ← project_dualHistory, add_comm (dx _),
    add_comm (dz _), and_comm, not_and_or]

open Classical in
theorem prob_fails_le (run : Ω → PauliRun L T) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hL : 2 ≤ L) (dz dx : Recovery L T) :
    ∑ ω with fails hL (correction dz dx) (run ω), w ω ≤
      failure hL dz (fiberWeight (fun ω => (run ω).sectorSupports.1) w) +
      failure hL dx (fiberWeight (fun ω => (run ω).sectorSupports.2) w) := by
  classical
  unfold failure
  rw [sum_fiberWeight_filter, sum_fiberWeight_filter, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have h := hw ω
  simp only [fails_iff, sectorFails]
  split_ifs <;> first | linarith | tauto

open Classical in
/-- **Quadratic bound for the physical Pauli memory.** The two hypotheses
are on the actual marginal laws. In particular, a Y fault can contribute to
both supports. No restriction is placed on the phase of a physical fault. -/
theorem prob_fails_le_quadratic (run : Ω → PauliRun L T) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hL : 2 ≤ L) {p q : ℝ}
    (zNoise : IsLocalStochastic (fiberWeight (fun ω => (run ω).sectorSupports.1) w)
      (Sum.elim (fun _ => p) fun _ => q))
    (xNoise : IsLocalStochastic (fiberWeight (fun ω => (run ω).sectorSupports.2) w)
      (Sum.elim (fun _ => p) fun _ => q))
    (hT : 1 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hpq : p ≤ safeRate T q) :
    ∑ ω with fails hL (correction (recover p q) (recover p q)) (run ω), w ω ≤
      4 * L * layers T q * (1 / 2 : ℝ) ^ ((L + 1) / 2) := by
  classical
  refine (prob_fails_le run hw hL _ _).trans ?_
  refine le_trans (add_le_add (failure_recover_le hL hT zNoise hp hq hq' hpq)
    (failure_recover_le hL hT xNoise hp hq hq' hpq)) ?_
  exact le_of_eq (by ring)

/-- Embed a binary history as actual Z errors and noisy star readouts,
with the entire other sector clean. -/
def zOnly (S : Finset (Location L T)) : PauliRun L T :=
  PauliRun.assemble (ofSet S) (dualHistory (ofSet ∅))

@[simp] theorem zOnly_supports (S : Finset (Location L T)) :
    (zOnly S).sectorSupports = (S,∅) := by
  simp [zOnly, PauliRun.sectorSupports, faultVector_ofSet, -F2.indicator_empty]

/-- Read out the Z correction of an arbitrary joint decoder when its
second input is the clean record. -/
def zPart (D : PauliRecovery L T) : Recovery L T := fun r =>
  (D fun t => Sum.elim (r t) (fun v => record (ofSet (∅ : Finset (Location L T))) t v.swap)).z

theorem zOnly_fails (hL : 2 ≤ L) (D : PauliRecovery L T) (S : Finset (Location L T))
    (bad : sectorFails hL (zPart D) S) : fails hL D (zOnly S) := by
  have eq : (D ((zOnly S).raw hL)).z = zPart D (record (ofSet S)) := by
    unfold zPart
    congr 2
    funext t v
    rcases v with v | v
    · rw [PauliRun.raw_star]
      rfl
    · simp only [PauliRun.raw_face, zOnly, PauliRun.faceHistory_assemble,
        dualHistory_involutive, Sum.elim_inr]
  intro h
  rw [← StabCode.toSymp_mem_hat_iff, CSSCode.mem_hat_toStabCode] at h
  have hz : (D ((zOnly S).raw hL)).z + (zOnly S).finalError.z ∈ (toricCode L hL).C_Z := h.2
  rw [eq, PauliRun.finalError_z, add_comm] at hz
  exact bad hz

open Classical in
/-- A binary lower bound holds even against a decoder that can use both
families of checks to choose an arbitrary Pauli. -/
theorem failure_le_pauli (hL : 2 ≤ L) (D : PauliRecovery L T)
    (w : Finset (Location L T) → ℝ) (hw : ∀ S, 0 ≤ w S) :
    failure hL (zPart D) w ≤ ∑ S with fails hL D (zOnly S), w S :=
  sum_le_sum_of_subset_of_nonneg (fun S hS =>
    mem_filter.mpr ⟨mem_univ _, zOnly_fails hL D S (mem_filter.mp hS).2⟩) fun _ _ _ => hw _

open Classical in
/-- Lift the local stochastic obstruction without imposing independence
on the two marginals. -/
theorem Hard.pauli {p q u : ℝ} {hL : 2 ≤ L} (h : Hard hL T p q u) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ w : Finset (Location L T) → ℝ, (∀ S, 0 ≤ w S) ∧
      IsLocalStochastic (fiberWeight (fun S => (zOnly S).sectorSupports.1) w)
        (Sum.elim (fun _ => p) fun _ => q) ∧
      IsLocalStochastic (fiberWeight (fun S => (zOnly S).sectorSupports.2) w)
        (Sum.elim (fun _ => p) fun _ => q) ∧
      ∀ D, u ≤ ∑ S with fails hL D (zOnly S), w S := by
  obtain ⟨w,hw,low⟩ := h
  refine ⟨w,hw.nonneg,?_,?_,fun D =>
    (low (zPart D)).trans (failure_le_pauli hL D w hw.nonneg)⟩
  · suffices fiberWeight (fun S => (zOnly S).sectorSupports.1) w = w by rwa [this]
    funext S
    simp [fiberWeight, sum_filter]
  · refine ⟨fun _ => sum_nonneg fun S _ => hw.nonneg S, ?_, ?_⟩
    · simpa [hw.sum_eq_one] using
        sum_fiberWeight_filter (fun S => (zOnly S).sectorSupports.2) w (fun _ => True)
    intro S
    rw [sum_fiberWeight_filter]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hw.sum_eq_one]
    · simp only [zOnly_supports, subset_empty, hS.ne_empty, filter_false, sum_empty]
      exact prod_nonneg (by rintro (_|_) _ <;> assumption)

end Toric.Spacetime.Vote
