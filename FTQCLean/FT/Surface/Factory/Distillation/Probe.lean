/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Checks

/-!
# Physically read out the checks

The checks are applied by noisy register Hadamards followed by decoded
destructive Z measurements with reset. We retain every measured spin
and all the private records until after computing the decision.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {m : ℕ}

abbrev ProbeAddr := Fin 4 × (Fin 8 ⊕ Unit)

noncomputable def probe (D : ProbeAddr → Cycle m) (i : Fin 4) : Run 6 m F2 :=
  (had (fun j => D (i, .inl j)) i.succ).thenDo (measure (D (i, .inr ())) i.succ)

theorem probe_branch {D : ProbeAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (i : Fin 4) (ψ : Wave) (r : (probe D i).Tape) :
    ∃ c : ℂ, (probe D i).run (encode m ψ) r =
      c • encode m (testX i.succ ((probe D i).value r) ψ) := by
  unfold probe Process.thenDo at *
  obtain ⟨c, hc⟩ := had_lands (D := fun j => D (i, .inl j))
    (fun j => ok (i, .inl j)) i.succ ψ r.1
  obtain ⟨a, ha⟩ := measure_branch (ok (i, .inr ())) i.succ
    ((Logical.Gate.had i.succ).apply ψ) r.2
  refine ⟨c * a, ?_⟩
  rw [Process.run_bind, hc, Process.run_smul, ha, mul_smul]
  rfl

noncomputable def probes (D : ProbeAddr → Cycle m) : List (Fin 4) → Run 6 m Four
  | [] => Process.ret _ 0
  | i :: l => (probes D l).bind fun y => (probe D i).bind fun b =>
      Process.ret _ (Function.update y i b)

theorem probes_branch {D : ProbeAddr → Cycle m} (ok : ∀ j, (D j).Good)
    (l : List (Fin 4)) (hl : l.Nodup) (ψ : Wave) (r : (probes D l).Tape) :
    ∃ c : ℂ, (probes D l).run (encode m ψ) r =
      c • encode m (checked ψ l.toFinset ((probes D l).value r)) := by
  induction l with
  | nil =>
    rw [List.toFinset_nil, checked_empty]
    exact Process.lands_ret (0 : Four) (encode m ψ) r
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    simp only [probes] at r ⊢
    obtain ⟨c, hc⟩ := ih hn r.1
    obtain ⟨a, ha⟩ := probe_branch ok i (checked ψ l.toFinset ((probes D l).value r.1)) r.2.1
    refine ⟨c * a, ?_⟩
    rw [Process.run_bind, Process.run_bind, hc, Process.run_smul, ha, checked_insert
      _ _ _ (by simpa using hi), List.toFinset_cons, mul_smul]
    exact Matrix.one_mulVec _

abbrev ActiveAddr := DataAddr ⊕ ProbeAddr

/-- A separate address for each of three memory operations per active
command, plus storage for all fifteen waiting children. -/
abbrev Addr := (ActiveAddr × Fin 4) ⊕ (QRM15Point × Fin 1146)

theorem active_card : Fintype.card ActiveAddr = 1146 := by
  simp [ActiveAddr, DataAddr, SegmentAddr, MoveAddr, ToggleAddr, ProbeAddr]

theorem addr_card : Fintype.card Addr = 21774 := by
  rw [Fintype.card_sum, Fintype.card_prod, active_card, Fintype.card_prod, QRM15.card]
  norm_num

/-- A fixed round schedule. The list order is independent of the physical faults. -/
noncomputable def round (D : Addr → Device m) (p : Children m) : Run 6 m Four :=
  (phases (fun j a => D (.inl (.inl j, a))) p).thenDo
    (probes (fun j a => D (.inl (.inr j, a))) univ.toList)

theorem round_branch {D : Addr → Device m} (ok : ∀ j, ¬ (D j).Bad)
    (p : Children m) (r : (round D p).Tape) :
    ∃ (f : Factors) (c : ℂ), Supported p f ∧ (round D p).run (encode m prep) r =
      c • encode m (checked (post f) univ ((round D p).value r)) := by
  unfold round Process.thenDo at *
  obtain ⟨_, c, ⟨f, hf, rfl⟩, hc⟩ := phases_tracks (D := fun j a => D (.inl (.inl j, a)))
    (fun j a => ok (.inl (.inl j, a))) p prep r.1
  obtain ⟨a, ha⟩ := probes_branch (D := fun j a => D (.inl (.inr j, a)))
    (fun j a => ok (.inl (.inr j, a))) univ.toList (Finset.nodup_toList _) (post f) r.2
  rw [Finset.toList_toFinset] at ha
  refine ⟨f, c * a, hf, ?_⟩
  change _ = c • encode m (post f) at hc
  rw [Process.run_bind, hc, Process.run_smul, ha, mul_smul]
  rfl

end LatticeSurgery.Seam.Parallel.Register.Factory
