/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.HistoryMass
import FTQCLean.Machine.Transport.SiteSample
import FTQCLean.Machine.Transport.Time

/-!
# Feedback on measurement outcomes and dephasing flags

The controller chooses one instruction, sees its bits and even the new
complete-dephasing mask, then chooses a continuation. It never sees the
hidden phase word. The result at a leaf can encode a data placement,
a correction rule, an acceptance flag or any other classical output.

`collect` sums *unnormalized* branch tests. The mask probability is
included at each step. The Born probability of the record belongs to
the test at the leaf, since future operations depend on those very bits.
-/

open Finset KrausFamily AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

/-- An adaptive program with classical result in `Ω`. Histories can
have different lengths. Future choices may change any operation. -/
inductive Feedback (A Ω : Type) where
  | stop (out : Ω)
  | act (o : Op A) (next : (A → F2) → List F2 → Feedback A Ω)

namespace Feedback

variable {A Ω : Type} [Fintype A] [DecidableEq A] {params : Params}
  {κ : SiteLaw A} {ν : Conf A → PhaseNoise A} {c : Conf A} {π : Feedback A Ω}
  {u : ℕ} {H : ℕ → ℕ}
  {σ : List (Op A)} {R : List (MaskedLayer A)} {s : List F2} {ω : Ω}

local notation "Layers" => List (MaskedLayer A)
local notation "Test" => Ω → List (Op A) → Layers → List F2 → ℝ

/-- Histories with the correct record length for each chosen operation.
Some paths can have zero probability. -/
inductive Path (K : κ.Split ν params) :
    Conf A → Feedback A Ω → Ω → List (Op A) → Layers → List F2 → Prop where
  | stop (c : Conf A) (ω : Ω) : Path K c (.stop ω) ω [] [] []
  | act {c : Conf A} {o : Op A} {next : (A → F2) → List F2 → Feedback A Ω}
      {ω : Ω} {σ : List (Op A)} {R : Layers} {s : List F2} (j : A → F2)
      (a : Fin (K.layer c o j).gates.numMeas → F2)
      (tail : Path K ((Machine params A).next c o) (next j (List.ofFn a)) ω σ R s) :
      Path K c (.act o next) ω (o :: σ) (K.layer c o j :: R) (List.ofFn a ++ s)

/-- Every reachable instruction is legal and obeys the same motion cap. -/
inductive Legal (K : κ.Split ν params) (u : ℕ) (H : ℕ → ℕ) :
    Conf A → Feedback A Ω → Prop where
  | stop (c : Conf A) (ω : Ω) : Legal K u H c (.stop ω)
  | act {c : Conf A} {o : Op A} {next : (A → F2) → List F2 → Feedback A Ω}
      (hv : (Machine params A).valid c o = true) (hm : MoveLimit u H c o)
      (tail : ∀ j (a : Fin (K.layer c o j).gates.numMeas → F2),
        Legal K u H ((Machine params A).next c o) (next j (List.ofFn a))) :
      Legal K u H c (.act o next)

variable {K : κ.Split ν params}

theorem Path.aligned (hp : Path K c π ω σ R s) : Aligned params c σ R := by
  induction hp with
  | stop => rfl
  | @act c o next ω σ R s j a _ ih =>
    rw [Aligned, List.map_cons, K.emits]
    exact congrArg (List.cons ((Machine params A).emit c o : FlatCircuit A)) ih

theorem Path.run (hp : Path K c π ω σ R s) (hl : Legal K u H c π) :
    ∃ tr, Schedule.run (Machine params A) c σ = some tr := by
  induction hp with
  | stop => exact ⟨_, rfl⟩
  | act j a _ ih =>
    cases hl with
    | act hv _ tail =>
      obtain ⟨tr, hr⟩ := ih (tail j a)
      simp [Schedule.run, hv, hr]

/-- Sum over visible histories, with a trace-decreasing score at each leaf. -/
noncomputable def collect (K : κ.Split ν params) (c : Conf A) :
    Feedback A Ω → Test → ℝ
  | .stop ω, F => F ω [] [] []
  | .act o next, F =>
    ∑ j, κ.masks c o j *
      ∑ a : Fin (K.layer c o j).gates.numMeas → F2,
        collect K ((Machine params A).next c o) (next j (List.ofFn a))
          (fun ω σ R s => F ω (o :: σ) (K.layer c o j :: R) (List.ofFn a ++ s))

theorem collect_le (K : κ.Split ν params) (c : Conf A) (π : Feedback A Ω) (F G : Test)
    (h : ∀ ω σ R s, Path K c π ω σ R s → F ω σ R s ≤ G ω σ R s) :
    collect K c π F ≤ collect K c π G := by
  induction π generalizing c F G with
  | stop ω => exact h _ _ _ _ (.stop ..)
  | act o next ih =>
    rw [collect, collect]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ => ih j _ _ _ _ fun _ _ _ _ hp => h _ _ _ _ (.act j a hp))
      (κ.masks_nonneg ..)

theorem collect_mul (K : κ.Split ν params) (c : Conf A) (π : Feedback A Ω) (b : ℝ)
    (F : Test) : collect K c π (fun ω σ R s => b * F ω σ R s) = b * collect K c π F := by
  induction π generalizing c F with
  | stop => rfl
  | act o next ih =>
    rw [collect, collect, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm b]
    refine congrArg (κ.masks c o j * ·) ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ => ih j _ _ _

theorem collect_mass (K : κ.Split ν params) (c : Conf A) (π : Feedback A Ω)
    (L : Layers) (x : A → F2) (r : List F2) :
    collect K c π (fun _ _ R s => recordMass (L ++ R) x (r ++ s)) = recordMass L x r := by
  induction π generalizing c L r with
  | stop => simp [collect]
  | act o next ih =>
    rw [collect, ← one_mul (recordMass L x r), ← sum_phaseLaw (fun i => 1 - κ.keep c o i),
      sum_mul]
    refine sum_congr rfl fun j _ => congrArg (κ.masks c o j * ·) ?_
    refine Eq.trans ?_ (recordMass_snoc L (K.layer c o j) x r)
    refine sum_congr rfl fun a _ => ?_
    simpa only [List.append_assoc, List.singleton_append] using
      ih j (List.ofFn a) ((Machine params A).next c o) (L ++ [K.layer c o j]) (r ++ List.ofFn a)

/-- The feedback semantics conserves probability for every basis input. -/
theorem normalized (K : κ.Split ν params) (c : Conf A) (π : Feedback A Ω) (x : A → F2) :
    collect K c π (fun _ _ R s => recordMass R x s) = 1 := by
  simpa using collect_mass K c π [] x []

end Feedback

end AtomArray.Transport.PhaseNoise
