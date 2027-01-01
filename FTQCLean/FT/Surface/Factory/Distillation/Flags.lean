/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.SweepThreshold

/-!
# Keep the actual acceptance flags of a physical factory

The register consumes a normalized state on every history. Before
adding that fallback, the plant either accepted a particular patch
or rejected. Erasing only this extra flag gives exactly the existing
draw, with the same weights, tapes and quantum state. An individual
positive-weight rejection is charged under the same physical draw.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


open SurfaceDelivery Distillation

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r m : ℕ} {N₀ : ℝ}

open scoped Classical in
noncomputable def selected (a : Retry → Option (Patch m)) : Option (Patch m) :=
  if ∀ c, a c = none then none else some (first a)

theorem selected_eq_none (a : Retry → Option (Patch m)) :
    selected a = none ↔ ∀ c, a c = none := by
  simp [selected]

theorem selected_getD (a : Retry → Option (Patch m)) :
    (selected a).getD (resetZero m) = first a := by
  rw [selected]
  split_ifs with h
  · simp [first, h]
  · rfl

namespace Plant

variable (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)

noncomputable def trials (ω : Ω) (c : Retry) :=
  attempt (Node.run (D c) ω) (fun i => (C c i).sample ω)

/-- For a single candidate, a rejection needs a failed instruction or
at least one bad child. No conditional probability assumption is used. -/
theorem trial_present (ω : Ω) (c : Retry)
    (clear : ¬ (Node.Bad (D c) ω ∨ ∃ i, (C c i).Bad ω)) :
    (trials D C ω c).Ensures (fun a => a ≠ none) :=
  attempt_present (fun j h => clear (Or.inl ⟨j, h⟩))
    (fun i => (C c i).delivers (fun h => clear (Or.inr ⟨i, h⟩)))

open scoped Classical in
noncomputable def report : {r : ℕ} → Plant path N₀ K r → Ω → Draw (Option (Patch (K + 1)))
  | _, .leaf s, ω =>
    let v := if s.Hit ω then s.damaged ω else magicPatch 1
    terminal (Expansion.finished (s.lines ω)) (normalized v) (normalized_mass v)
  | _, .step D C, ω => (Draw.all (trials D C ω)).map selected

variable (P : Plant path N₀ K r)

theorem forget (ω : Ω) :
    (P.report ω).map (fun a => a.getD (resetZero (K + 1))) = P.sample ω := by
  cases P with
  | leaf s => rfl
  | step D C =>
    change (Draw.all (trials D C ω)).map (fun a => (selected a).getD (resetZero (K + 1))) =
      (Draw.all (trials D C ω)).map first
    simp only [selected_getD]

theorem present {ω : Ω} (ok : ¬ P.Bad ω) : (P.report ω).Ensures (fun a => a ≠ none) := by
  cases P with
  | leaf s =>
    simp only [Bad, Source.Bad, not_or, not_exists] at ok
    simp only [report, ite_eq_right ok.1]
    exact terminal_accepts _ _ _ (fun r _ => Expansion.finished_magic _ ok.2 r)
      (fun _ e => by cases e)
  | step D C =>
    rw [Bad, Unsafe] at ok
    obtain ⟨c, hc⟩ := not_forall.mp (not_or.mp ok).2
    have each (j : Retry) :
        (trials D C ω j).Ensures (fun a => j = c → a ≠ none) := by
      intro t ht e
      subst j
      exact trial_present D C ω c hc t ht
    rw [report]
    refine (Draw.ensures_all (P := fun j a => j = c → a ≠ none) each).map ?_
    intro a ha h
    exact ha c rfl ((selected_eq_none a).mp h c)

theorem accepted {ω : Ω} (ok : ¬ P.Bad ω) :
    (P.report ω).Ensures (fun a => ∃ q, a = some q ∧ q.Perfect) := by
  have good : (P.report ω).Ensures (fun a => (a.getD (resetZero (K + 1))).Perfect) := by
    change ((P.report ω).map (fun a => a.getD (resetZero (K + 1)))).Ensures Patch.Perfect
    rw [forget]
    exact P.delivers ok
  intro t ht
  have ha := P.present ok t ht
  have hg := good t ht
  cases e : (P.report ω).value t with
  | none => exact (ha e).elim
  | some q =>
    rw [e] at hg
    exact ⟨q, rfl, hg⟩

end Plant

end LatticeSurgery.Seam.Parallel.Register.Factory
