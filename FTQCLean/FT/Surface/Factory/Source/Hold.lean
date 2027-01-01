/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Terminal
import FTQCLean.FT.Surface.Factory.Distillation.Extract

/-!
# Noisy standby for a child of a 15-to-1 attempt

Pair the encoded child with a fresh zero patch. Each waiting step is
the same two-patch X/Z recovery used by the register, with an
independent address for each step but no independence assumption on
faults. At the end discard the extra patch and run the terminal code
test. A failure of this test is a recorded erasure.

At a fixed physical draw this is a trace-preserving private instrument.
On good locations it returns the input ray on every positive history.
This holds for arbitrary encoded children, even corrupted ones.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Hold

variable {m k : ℕ}

noncomputable def initial (p : Patch m) : Early.Word m → ℂ :=
  tensorSum (Target.ket m .zero) p.ket

theorem initial_mem (p : Patch m) : initial p ∈ (incoming m).codeSpace :=
  tensorSum_mem_codeSpace_sumBlock (Target.mem _ _) p.encoded

theorem initial_unit (p : Patch m) : mass (initial p) = 1 := by
  apply Complex.ofReal_injective
  rw [mass_complex, initial, star_tensorSum_dotProduct, ← mass_complex, ← mass_complex,
    Target.norm, p.unit, Complex.ofReal_one, mul_one]

abbrev PairRun (m : ℕ) := Process (Early.Word m) (Early.Word m) Unit

noncomputable def idle (f : Memory.Fault m m) : PairRun m :=
  ⟨Memory.Tape m m, fun _ => (), f.step.op, f.tp⟩

theorem idle_lands (p : Patch m) {f : Memory.Fault m m} (ok : ¬ f.Fails) :
    (idle f).Lands (initial p) (initial p) := by
  intro r
  obtain ⟨a, h⟩ := f.step.law r ok trivial
  refine ⟨a, (h _ (initial_mem p)).trans ?_⟩
  change a • ((1 : Matrix (Early.Word m) (Early.Word m) ℂ) *ᵥ initial p) = _
  rw [Matrix.one_mulVec]

noncomputable def storage : (k : ℕ) → (Fin k → Memory.Fault m m) → PairRun m
  | 0, _ => Process.ret _ ()
  | k + 1, f => (idle (f 0)).thenDo (storage k fun i => f i.succ)

theorem storage_lands (p : Patch m) (f : Fin k → Memory.Fault m m)
    (ok : ∀ i, ¬ (f i).Fails) : (storage k f).Lands (initial p) (initial p) := by
  induction k with
  | zero => exact Process.lands_ret _ _
  | succ k ih =>
    rw [storage]
    exact (idle_lands p (ok 0)).comp (ih _ fun i => ok i.succ)

def split (m : ℕ) : PatchWord m × PatchWord m ≃ Early.Word m :=
  (Equiv.sumArrowEquivProdArrow (SurfaceQubit m) (SurfaceQubit m) F2).symm

noncomputable def discardZero (m : ℕ) : Batch (Early.Word m) m :=
  ⟨PatchWord m, fun _ => true, select (split m), select_tp _⟩

theorem discard_lands (p : Patch m) : (discardZero m).Lands (initial p) p.ket := by
  intro r
  refine ⟨Target.ket m .zero r, ?_⟩
  funext y
  exact select_apply (split m) r _ y

noncomputable def batch (f : Fin k → Memory.Fault m m) : Batch (Early.Word m) m :=
  (storage k f).thenDo (discardZero m)

noncomputable def release (f : Fin k → Memory.Fault m m) (p : Patch m) :
    Draw (Option (Patch m)) :=
  terminal (batch f) (initial p) (initial_unit p)

theorem correct (p : Patch m) (f : Fin k → Memory.Fault m m) (ok : ∀ i, ¬ (f i).Fails) :
    (release f p).Ensures (fun s => ∃ q : Patch m, s = some q ∧ ∃ a : ℂ, q.ket = a • p.ket) := by
  have h : (batch f).Lands (initial p) p.ket := (storage_lands p f ok).comp (discard_lands p)
  refine terminal_ensures _ _ _ _ fun r b live => ?_
  obtain ⟨a, ha⟩ := h r
  have enc : (batch f).run (initial p) r ∈ (surfaceCode m).toStabCode.codeSpace := by
    rw [ha]
    exact Submodule.smul_mem _ _ p.encoded
  cases b with
  | false => exact (live (test_kill enc)).elim
  | true =>
    let v := (batch f).run (initial p) r
    have nh : v ≠ 0 := by rwa [test_fix enc] at live
    have flag : (batch f).value r = true := rfl
    refine ⟨passed v, by rw [flag]; rfl, ((Real.sqrt (mass v) : ℂ)⁻¹) * a, ?_⟩
    change normalized (testOp m true *ᵥ v) = _
    rw [test_fix enc, normalized, ite_eq_right nh, mul_smul, ← ha]

theorem ready (p : Patch m) (f : Fin k → Memory.Fault m m) (ok : ∀ i, ¬ (f i).Fails) :
    (release f p).Ensures (fun s =>
      s ≠ none ∧ (p.Perfect → (s.getD (resetZero m)).Perfect)) := by
  refine (correct p f ok).mono ?_
  rintro _ ⟨q, rfl, a, ha⟩
  refine ⟨by simp, ?_⟩
  rintro ⟨b, hb⟩
  exact ⟨a * b, by simp only [Option.getD_some, ha, hb, mul_smul]⟩

end Hold

end LatticeSurgery.Seam.Parallel.Register.Factory
