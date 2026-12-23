/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Shadow
import FTQCLean.FT.AharonovBenOr.Network.Response.Masked

/-!
# The restriction to physical labels leaves both hardware models unchanged
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Entrance

variable [Nonempty S] [Nonempty A] {u : Net G J A B} {e : A ↪ J} {p : J → Bool}

theorem paid_scope (P : Book G S m) (L : Reader G S m)
    (hu : ∀ i ∈ u.events, p i) (he : ∀ i, p (e i)) (r : ℕ) :
    ∀ j ∈ (Entrance.compile P L r e u).events, scope m r p j := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih =>
    exact ih (e := L.below e) (scope_step L P hu he) (fun i => he i.1)

def Admitted (u : Net G J A B) (a : J → Bool) (K : Device Q A B) :=
  K.adjoint.map ∈ u.response a ∨ ∃ d : Hardware G J, K = u.run a d

omit [Nonempty S] [Nonempty A] in
theorem Admitted.restrict {a : J → Bool} {K : Device Q A B}
    (h : Admitted u a K) (hp : ∀ i ∈ u.events, p i) :
    Admitted u (retain p a) K := by
  have he : ∀ j ∈ u.events, retain p a (id j) = a j := by
    intro j hj
    simp [retain, hp j hj]
  have hi : u.index id = u := by
    clear h hp he K
    induction u <;> simp_all only [Net.index, id_eq]
  rcases h with h | ⟨d, rfl⟩
  · have hh := u.response_index id _ a he
    rw [hi] at hh
    exact .inl (hh.symm ▸ h)
  have hh := u.run_index id _ a d he
  rw [hi] at hh
  exact .inr ⟨d, hh.symm⟩

omit [Nonempty S] [Nonempty A] in
theorem Admitted.extend {a : J → Bool} {K : Device Q A B}
    {D : Companion G} {y : Net G J A C} {o : B → C}
    (h : Admitted u a K) (hs : Shadow D id o u y) :
    ∃ N ∈ LevelReduction.cross (y.path a), ∀ M, N (expose o M) = K.adjoint.map M := by
  rcases h with h | ⟨d, rfl⟩
  · obtain ⟨N, hn, he⟩ := hs.response _ h
    exact ⟨N, y.response_le _ hn, fun M => (he M).trans (expose_id _)⟩
  have hm := hs.extension.run a d
  exact ⟨_, cross_pull (y.run a d) (y.run_mem a d), fun M => (hm M).trans (expose_id _)⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
