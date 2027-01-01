/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.PhysicalLaw
import FTQCLean.FT.Surface.Factory.Source.StorageLaw

/-!
# Protocol 13.2 on the actual repeated physical trial

The input to each round is the fifteen patches after storage, with
the stated replacements for erasures. A storage veto forces rejection
and witnesses a failed node. The failure predicate is defined on the
original physical draw and has the same support bound under the full
joint law of private outcomes. The theorem holds for arbitrary
encoded input states, including the outputs of faulty children.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery

theorem Draw.second_pos {A B : Type} (S : Draw A) (T : A → Draw B) (t : (S.bind T).Tape)
    (h : 0 < (S.bind T).weight t) : 0 < (T (S.value t.1)).weight t.2 :=
  lt_of_le_of_ne ((T _).nonneg _) fun e =>
    h.ne (by change 0 = _ * (T (S.value t.1)).weight t.2; rw [← e, mul_zero])

namespace Plant

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r : ℕ} {N₀ p : ℝ}
  (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)

abbrev Observation := Draw.Observed (records D C)

noncomputable def occurrence (c : Retry) (t : Observation D C) :
    Protocol.Occurrence (K + 1) where
  device := Node.run (D c) (Draw.seed (records D C) t)
  held := flags D C c t
  tape := (t.val.snd c).2
  live := by
    let ω := Draw.seed (records D C) t
    have pos := Draw.all_pos (trials D C ω) t.val.snd t.property c
    exact Draw.second_pos (Draw.all (queued D C ω c))
      (Hold.check (Node.run (D c) ω)) (t.val.snd c) pos

def nodeFail (c : Retry) (t : Observation D C) := Node.Bad (D c) (Draw.seed (records D C) t)

theorem occurrence_clear (c : Retry) (t : Observation D C) (h : ¬ nodeFail D C c t) :
    (occurrence D C c t).Clear := by
  refine ⟨fun i e => h ⟨i, e⟩, ?_⟩
  intro u lost
  obtain ⟨i, hi⟩ := lost_cause D C c u t lost
  exact h ⟨Hold.address u i, hi⟩

noncomputable def rounds (c : Retry) : SurfaceDelivery.Round (Observation D C) (K + 1) :=
  Protocol.physical (occurrence D C c)

noncomputable def children (c : Retry) (u : QRM15Point) (t : Observation D C) :=
  ((flags D C c t u).getD (resetZero (K + 1))).ket

theorem round_law (c : Retry) : (rounds D C c).Law (nodeFail D C c) (children D C c) :=
  Protocol.physical_law _ (occurrence_clear D C c)

theorem flags_eq (c : Retry) (t : Observation D C) :
    (rounds D C c).acc t = (Draw.observed (records D C) t c).isSome := rfl

theorem reject_iff (c : Retry) (t : Observation D C) :
    (rounds D C c).acc t = false ↔ Reject D C c t := by
  rw [flags_eq, Reject]
  cases Draw.observed (records D C) t c <;> simp

theorem no_zero_branch (t : Observation D C) : ¬ ZeroBranch (rounds D C) t :=
  Protocol.nonzero (occurrence D C) t

theorem junk_weight (c : Retry) (t : Observation D C) :
    mass ((rounds D C c).junk t) =
      (Hold.check (Node.run (D c) (Draw.seed (records D C) t)) (flags D C c t)).weight
        (t.val.snd c).2 :=
  (occurrence D C c t).junk_mass

variable [DecidableEq Loc]

theorem round_witness (hp : 0 ≤ p) (small : p < threshold) (c : Retry) :
    Witnessed (path ∘ Draw.seed (records D C)) (fun _ => p) (Node.region (D c))
      (nodeFail D C c) (21774 * cost p (K + 2)) :=
  observed_witness _ (Node.witnessed (D c) hp small)

open scoped Classical in
theorem prob_round_failure [Fintype Ω] [Fintype Loc] {μ : Ω → ℝ}
    (hp : 0 ≤ p) (small : p < threshold) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (c : Retry) :
    ∑ t with nodeFail D C c t, Draw.weightAt (records D C) μ t ≤ 21774 * cost p (K + 2) :=
  Witnessed.prob_le (Draw.weight_nonneg _ hμ) (by rwa [Draw.path_eq])
    (round_witness D C hp small c)

end Plant

end LatticeSurgery.Seam.Parallel.Register.Factory
