/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Loader
import FTQCLean.FT.AharonovBenOr.Network.Release.Discard
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pure

/-!
# The subspace of admissible external basis inputs

A coarse fault can leave an arbitrary state on its own external
symbol, but cannot change a different symbol. Spanning all such
basis columns allows arbitrary coherence on the damaged inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in6Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def basis (x : Wire A Q) (β : A → Bool) : Space Q A start :=
  Submodule.span ℂ {M | ∃ y, Off β x y ∧ M = loadWord y}

theorem basis_mem {y : Wire A Q} (h : Off β x y) : loadWord y ∈ basis x β :=
  Submodule.subset_span ⟨_, h, rfl⟩

theorem own (x : Wire A Q) (β : A → Bool) : loadWord x ∈ basis x β :=
  basis_mem (fun _ _ => rfl)

theorem from_support {M : Act Q A start}
    (hm : ∀ y, M y default ≠ 0 → Off β x y) : M ∈ basis x β := by
  have he : M = ∑ y, M y default • loadWord y := by
    ext y j
    rw [Subsingleton.elim j default]
    simp [Matrix.sum_apply, loadWord]
  rw [he]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : M i default = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (basis_mem (hm i hi))

theorem mul_word (M : Act Q B A) (x : Wire A Q) (y : Wire B Q) (i : Wire start Q) :
    (M * loadWord x) y i = M y x := by
  simp [Matrix.mul_apply, loadWord]

theorem basis_left (x : Wire A Q) (β : A → Bool) : LeftClosed (basis x β) β := by
  intro T ht L hl
  refine Submodule.span_induction (p := fun (M : Act Q A start) _ => bank L * M ∈ basis x β)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨y, hy, rfl⟩
    apply from_support
    intro z hz
    rw [mul_word] at hz
    exact fun i hi => (hy i hi).trans (off_of_bank hl hz i hi)
  · rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hm hn
  · intro a M _ hm
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ a hm

theorem basis_clean (x : Wire A Q) : basis x (Clean A) ≤ Submodule.span ℂ {loadWord x} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← show x = y from funext fun i => hy i rfl]
  exact Submodule.subset_span (Set.mem_singleton _)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
