/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Recipes

/-!
# Signals for the synchronized book including physically released wires
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

open Target

def Holds (P : Book G S m) (c : Code Q S) (ℓ : ℕ) :=
  ∀ g a, ∃ s, Legal c ℓ (alphabetSpace G g) (P.recipe g) a s

variable (h : Definition20 (alphabet W) W S q ℓ)

variable (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

theorem release {P : Book (alphabet W).clocked S m} (d : Released (P.recipe none))
    (hk : ℓ ≤ q) (hp : Holds P h.code ℓ) : Holds d.book h.code ℓ := by
  intro g a
  rcases g with _ | (x | _ | _ | _)
  · obtain ⟨s, hs, he⟩ := hp none a
    refine ⟨s, hs, fun h₂ => ?_⟩
    rintro _ ⟨M, hm, rfl⟩
    change M ∈ ((P.recipe none).wires (Equiv.refl _) (Equiv.refl _)).path a at hm
    rw [Net.path] at hm
    obtain ⟨N, hn, rfl⟩ := hm
    exact he h₂ (blocks_mem hn)
  · exact hp (some (Instruction.apply x)) a
  · exact hp (some Instruction.wait) a
  · exact hp (some Instruction.fresh) a
  let _ := h.universal.alphabet_size
  exact ⟨.quiet, Nat.zero_le _, fun _ _ _ => dispose h hk _⟩

theorem prepared_holds (hf : W.letters.Finite) (hm : (prepared h hf hl hq).count ≤ m) :
    Holds ((prepared h hf hl hq).matched hm) h.code ℓ := by
  refine release h ((prepared h hf hl hq).released hm) (by omega) ?_
  intro g a
  let L := prepared h hf hl hq
  have he : State h.code ℓ (L.script g) (alphabetSpace (alphabet W).clocked g) :=
    (stations h hl hq g).valid (L.time - (stations h hl hq g).duration)
  exact State.place he ((L.size g).trans hm) a

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
