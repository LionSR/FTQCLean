/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisComparison

/-!
# Retaining discarded data with the same external loader

The shadow comparison changes only unused continuations. The
repeated input panel and its operation names are identical on
the two sides. The proof treats product replacements and joint
post-gate faults separately.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in12Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

variable [Nonempty S] [Nonempty A] {D : Companion G}
    {u : Net G J A B} {v : Net G J A C} {o : B → C}

omit [Nonempty S] in
theorem step_shadow (h : Shadow D id o u v) (hp : P.Aligned D) (e : A ↪ J)
    (L : Reader G S m) :
    Shadow D id (gridLift S o) (step P L e u) (step P L e v) :=
  (Shadow.same (L.panel e).net).thenDo (h.grow hp)

theorem compile_shadow (h : Shadow D id o u v) (hp : P.Aligned D) (e : A ↪ J)
    (L : Reader G S m) (r : ℕ) :
    Shadow D id (regionMap S r o) (compile P L r e u) (compile P L r e v) := by
  induction r generalizing A B C J with
  | zero => exact h
  | succ r ih => exact ih (step_shadow h hp e L) (L.below e)

variable {a : J → Labels m r}
    {K : Device Q (region S r A) (region S r B)}

def Lifted (P : Book G S m) (L : Reader G S m) (r : ℕ) (e : A ↪ J)
    (v : Net G J A C) (o : B → C) (a : J → Labels m r)
    (K : Device Q (region S r A) (region S r B)) : Prop :=
  ∃ N ∈ cross ((compile P L r e v).path (flatten m r a)),
    ∀ M, N (expose (regionMap S r o) M) = K.adjoint.map M

theorem lifted_joint (h : Shadow D id o u v) (hp : P.Aligned D)
    (hk : K.adjoint.map ∈ (compile P L r e u).response (flatten m r a)) :
    Lifted P L r e v o a K := by
  obtain ⟨N, hn, he⟩ := (compile_shadow h hp e L r).response _ hk
  exact ⟨N, Net.response_le _ _ hn, fun M => (he M).trans (expose_id _)⟩

theorem lifted_local (h : Shadow D id o u v) (hp : P.Aligned D)
    (d : Hardware G (sites m r J)) :
    Lifted P L r e v o a ((compile P L r e u).run (flatten m r a) d) := by
  let b := flatten m r a
  let w := compile P L r e v
  have hm := (compile_shadow h hp e L r).extension.run b d
  exact ⟨_, cross_pull (w.run b d) (w.run_mem b d), fun M => (hm M).trans (expose_id _)⟩

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
