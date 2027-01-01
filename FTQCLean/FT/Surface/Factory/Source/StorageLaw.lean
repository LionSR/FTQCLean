/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Rejection

/-!
# Storage erasure on the actual private tape

Read the storage flag of any fixed child directly from a trial of
the retry tree. A positive-weight erasure rejects that attempt and
requires a faulty waiting recovery. Its unconditional probability
is bounded on the original physical law, with no normalization
by the chance of acceptance or by any previous observation.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery

namespace Draw

variable {I A B : Type} [Fintype I] [DecidableEq I]

theorem all_pos (S : I → Draw A) (t : (all S).Tape) (h : 0 < (all S).weight t)
    (i : I) : 0 < (S i).weight (t i) :=
  lt_of_le_of_ne ((S i).nonneg _) fun e =>
    h.ne (prod_eq_zero (mem_univ i) e.symm).symm

theorem first_pos (S : Draw A) (T : A → Draw B) (t : (S.bind T).Tape)
    (h : 0 < (S.bind T).weight t) : 0 < S.weight t.1 :=
  lt_of_le_of_ne (S.nonneg _) fun e =>
    h.ne (by change 0 = S.weight _ * _; rw [← e, zero_mul])

end Draw

namespace Plant

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r : ℕ} {N₀ p : ℝ}
  (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)

noncomputable def queued (ω : Ω) (c : Retry) :=
  Hold.prepare (Node.run (D c) ω) (fun i => (C c i).sample ω)

noncomputable def flags (c : Retry) (t : Draw.Observed (records D C)) :=
  (Draw.all (queued D C (Draw.seed (records D C) t) c)).value (t.val.snd c).1

def Lost (c : Retry) (u : QRM15Point) (t : Draw.Observed (records D C)) : Prop :=
  flags D C c t u = none

theorem lost_reject (c : Retry) (u : QRM15Point) (t : Draw.Observed (records D C))
    (h : Lost D C c u t) : Reject D C c t := by
  let ω := Draw.seed (records D C) t
  let f := flags D C c t
  have lost : f u = none := h
  exact Hold.check_erase (Node.run (D c) ω) lost (t.val.snd c).2

theorem lost_cause (c : Retry) (u : QRM15Point) (t : Draw.Observed (records D C))
    (h : Lost D C c u t) : ∃ i, (D c (Hold.address u i)).Bad (Draw.seed (records D C) t) := by
  let ω := Draw.seed (records D C) t
  let F := Node.run (D c) ω
  let s := queued D C ω c
  let T := t.val.snd c
  have pos := Draw.all_pos (trials D C ω) t.val.snd t.property c
  have base := Draw.first_pos (Draw.all s) (Hold.check F) T pos
  have weight := Draw.all_pos s T.1 base u
  by_contra miss
  have clear (i : Fin (Hold.delay u)) : ¬ (Hold.faults F u i).Fails :=
    fun e => miss ⟨i, Or.inr (Or.inl e)⟩
  have first : ((C c u).sample ω).Ensures (fun _ => True) := fun _ _ => trivial
  have ok : (s u).Ensures (fun x => x ≠ none) :=
    first.bind fun q _ => (Hold.ready q _ clear).mono fun _ e => e.1
  exact ok (T.1 u) weight h

variable [DecidableEq Loc]

noncomputable def reserved (c : Retry) (u : QRM15Point) :=
  univ.biUnion fun i => (D c (Hold.address u i)).region

theorem lost_witness (c : Retry) (u : QRM15Point) (hp : 0 ≤ p) (small : p < threshold) :
    Witnessed (path ∘ Draw.seed (records D C)) (fun _ => p) (reserved D c u)
      (Lost D C c u) (Hold.delay u * cost p (K + 2)) := by
  let H := fun i => D c (Hold.address u i)
  have w := Witnessed.biUnion (path := path) (ρ := fun _ => p) (fun _ => hp) univ
    (R := fun i => (H i).region) (E := fun i => (H i).Bad) (b := fun _ => cost p (K + 2))
    (fun i _ => (H i).witnessed (d := K + 2) (by omega) hp small)
  refine (observed_witness (Draw.seed (records D C)) w).mono subset_rfl ?_ ?_
  · intro t h
    obtain ⟨i, hi⟩ := lost_cause D C c u t h
    exact ⟨i, mem_univ _, hi⟩
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

open scoped Classical in
theorem prob_lost [Fintype Ω] [Fintype Loc] {μ : Ω → ℝ}
    (hp : 0 ≤ p) (small : p < threshold) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (c : Retry) (u : QRM15Point) :
    ∑ t with Lost D C c u t, Draw.weightAt (records D C) μ t ≤
      Hold.delay u * cost p (K + 2) :=
  Witnessed.prob_le (Draw.weight_nonneg _ hμ) (by rwa [Draw.path_eq])
    (lost_witness D C c u hp small)

open scoped Classical in
/-- Joint storage erasure bound for an arbitrary fixed subset of
children in a single physically placed attempt. -/
theorem prob_lost_set [Fintype Ω] [Fintype Loc] {μ : Ω → ℝ} {B : ℕ}
    (L : Layout.Marks Ω Loc (K + 1) B) (e : Layout.Tree B K (r + 1) ↪ Loc)
    (hp : 0 ≤ p) (small : p < threshold) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (c : Retry)
    (S : Finset QRM15Point) :
    let A := Layout.node path L (r := r) e
    ∑ t with ∀ u ∈ S, Lost A C c u t, Draw.weightAt (records A C) μ t ≤
      ∏ u ∈ S, (Hold.delay u * cost p (K + 2)) := by
  intro A
  have sep (i j : QRM15Point) (ne : i ≠ j) : Disjoint (reserved A c i) (reserved A c j) := by
    rw [reserved, reserved, disjoint_biUnion_left]
    intro u _
    rw [disjoint_biUnion_right]
    intro v _
    exact Layout.node_disjoint path L (r := r) e c (Hold.separate ne u v)
  have w := Witnessed.biInter (fun _ => hp) S
    (fun i _ j _ ne => sep i j ne) fun i _ => lost_witness A C c i hp small
  exact Witnessed.prob_le (Draw.weight_nonneg _ hμ) (by rwa [Draw.path_eq]) w

end Plant

end LatticeSurgery.Seam.Parallel.Register.Factory
