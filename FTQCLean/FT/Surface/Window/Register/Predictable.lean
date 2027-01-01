/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register

/-!
# Which report will be read is fixed before sampling

Even the internal pulse number at which a word is requested
is independent of the reports. Two executions may disagree
on the queue, the residual and the current best candidate.
The fill index, active slice and candidate counter agree.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

private inductive Aligned : A.Machine known b → A.Machine known b → Prop
  | fill (k : Fin (b + 2)) (w v : Queue Q b) : Aligned (.inl (k, w)) (.inl (k, v))
  | test (i : Fin (Fintype.card P + 2)) (u v : A.Work known b i.val)
      (count : u.2.2.1.val = v.2.2.1.val) :
      Aligned (.inr (.inl ⟨i, u⟩)) (.inr (.inl ⟨i, v⟩))
  | final (x y : P → F2) : Aligned (.inr (.inr x)) (.inr (.inr y))

private theorem aligned_launch (i : ℕ) (u v : A.Store known b i) :
    A.Aligned known b (A.launch known b i u) (A.launch known b i v) := by
  by_cases h : i < Fintype.card P + 2
  · rw [launch, launch, dite_eq_left h, dite_eq_left h]
    exact .test _ _ _ rfl
  by_cases he : i = Fintype.card P + 2
  · subst i
    simp only [launch, lt_self_iff_false, ↓reduceDIte]
    exact .final _ _
  simp only [launch, h, he, ↓reduceDIte, idle]
  exact .fill _ _ _

private theorem aligned_pulse {s t : A.Machine known b} (h : A.Aligned known b s t)
    (w v : Q → F2) : A.Aligned known b (A.pulse known b s w) (A.pulse known b t v) := by
  cases h with
  | fill k x y =>
    by_cases h : k.val < b + 1
    · simp only [pulse, dite_eq_left h]
      exact .fill _ _ _
    simp only [pulse, dite_eq_right h]
    exact A.aligned_launch known b _ _ _
  | test i x y h =>
    by_cases lt : y.2.2.1.val < A.tests known b i.val
    · simp only [pulse, h, ite_eq_left lt]
      apply Aligned.test
      unfold tests at lt
      simp only [testNext, Search.tick, h, dite_eq_left lt]
    simp only [pulse, h, ite_eq_right lt]
    exact A.aligned_launch known b _ _ _
  | final _ _ => exact .final _ _

theorem predictable (r s : Reports P Q) (t : ℕ) :
    A.request known b ((A.step known b r)^[t] (A.idle known b)) =
      A.request known b ((A.step known b s)^[t] (A.idle known b)) := by
  have link : A.Aligned known b ((A.step known b r)^[t] (A.idle known b))
      ((A.step known b s)^[t] (A.idle known b)) := by
    induction t with
    | zero => exact .fill _ _ _
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact A.aligned_pulse known b ih _ _
  generalize (A.step known b r)^[t] (A.idle known b) = u at link ⊢
  generalize (A.step known b s)^[t] (A.idle known b) = v at link ⊢
  cases link with
  | fill => rfl
  | final => rfl
  | test i x y h =>
    simp only [request, wants, cursor, h]
    rfl

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
