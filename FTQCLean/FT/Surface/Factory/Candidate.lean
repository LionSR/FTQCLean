/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Terminal
import FTQCLean.FT.Surface.Factory.Distillation.Probe
import FTQCLean.FT.Surface.Factory.Distillation.Extract

/-!
# The physical candidate law

A candidate prepares five pluses and a clean work patch, runs fifteen
parity-controlled injections, reads four checks, discards the five
ancillas and tests the remaining code block. For each fixed external
fault draw, the entire fine-grained instrument is trace preserving.
With correctable internal locations, acceptance is safe for up to two
arbitrary child states. Perfect children also guarantee acceptance
on every positive-probability history.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {m : ℕ}

noncomputable def takeTarget (m : ℕ) (y : Four) :
    Batch (SurfReg 6 m) m :=
  ⟨(discard m).Tape, fun _ => decide (y = 0), (discard m).op, (discard m).tp⟩

noncomputable def raw (D : Addr → Device m) (p : Children m) : Batch (SurfReg 6 m) m :=
  (round D p).bind (takeTarget m)

theorem raw_branch {D : Addr → Device m} (ok : ∀ i, ¬ (D i).Bad) (p : Children m)
    (r : (raw D p).Tape) :
    ∃ (y : Four) (f : Factors) (c : ℂ), (raw D p).value r = decide (y = 0) ∧
      Supported p f ∧ (raw D p).run (encode m prep) r = c • decodedKet m (result (post f) y) := by
  unfold raw at *
  obtain ⟨f, c, hf, hc⟩ := round_branch ok p r.1
  let y := (round D p).value r.1
  let q : Spectators m := r.2
  refine ⟨y, f, c * scalar q, rfl, hf, ?_⟩
  rw [Process.run_bind, hc, Process.run_smul, checked_full, mul_smul]
  exact congrArg (c • ·) (discard_decoded q _)

theorem raw_accept {D : Addr → Device m} (ok : ∀ i, ¬ (D i).Bad) {p : Children m}
    {E : Finset QRM15Point} (h : #E ≤ 2) (clean : ∀ u ∉ E, (p u).Perfect)
    (r : (raw D p).Tape) (ha : (raw D p).value r = true) :
    Magic ((raw D p).run (encode m prep) r) := by
  obtain ⟨y, f, c, hy, hf, hc⟩ := raw_branch ok p r
  have hz : y = 0 := of_decide_eq_true (hy.symm.trans ha)
  subst y
  obtain ⟨a, he⟩ := accepted_result h f fun u hu => hf u (clean u hu)
  exact ⟨c * (a / invRoot), by rw [hc, decoded_phase _ _ he, smul_smul]⟩

theorem raw_reject {D : Addr → Device m} (ok : ∀ i, ¬ (D i).Bad) {p : Children m}
    (clean : ∀ u, (p u).Perfect)
    (r : (raw D p).Tape) (ha : (raw D p).value r = false) :
    (raw D p).run (encode m prep) r = 0 := by
  obtain ⟨y, f, c, hy, hf, hc⟩ := raw_branch ok p r
  have hn : y ≠ 0 := of_decide_eq_false (hy.symm.trans ha)
  have he : f = 1 := funext fun u => hf u (clean u)
  rw [hc, he]
  simp [decodedKet, rejected_result hn]

theorem initial_mass (m : ℕ) : mass (encode m prep) = 1 := (encode_mass _ _).trans prep_unit

noncomputable def candidate (D : Addr → Device m) (p : Children m) :
    Draw (Option (Patch m)) :=
  terminal (raw D p) (encode m prep) (initial_mass m)

theorem candidate_safe {D : Addr → Device m} (ok : ∀ i, ¬ (D i).Bad) {p : Children m}
    {E : Finset QRM15Point} (h : #E ≤ 2) (clean : ∀ u ∉ E, (p u).Perfect) :
    (candidate D p).Ensures Safe :=
  terminal_safe _ _ _ (raw_accept ok h clean)

theorem candidate_accepts {D : Addr → Device m} (ok : ∀ i, ¬ (D i).Bad) {p : Children m}
    (clean : ∀ u, (p u).Perfect) : (candidate D p).Ensures (fun s => s ≠ none) :=
  terminal_accepts _ _ _ (raw_accept ok (E := ∅) (by simp) (fun u _ => clean u))
    (raw_reject ok clean)

end LatticeSurgery.Seam.Parallel.Register.Factory
