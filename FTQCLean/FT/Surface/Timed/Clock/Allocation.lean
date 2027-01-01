/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory

/-!
# One injective reservation for the physical schedule

A local operation, a factory seed occurrence and a preparation
operation use different parts of one alphabet. The same index is
used for both outputs of a joint gate. Unused alternatives do not
require an independent fault law.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Seeds PortIndex)
open Route (Space)

namespace Calendar

variable {K r n k : ℕ} {A B : Type}

abbrev Labels (K : ℕ) (A B : Type) :=
  (A × Local K) ⊕ (B × Seed.Sites K) ⊕ Event K A B

noncomputable def allocate : Labels K A B ↪ Space K A B where
  toFun
    | .inl x => Timed.address x
    | .inr (.inl (b, x)) => Seed.address (b, Seed.pack x)
    | .inr (.inr e) => address e
  inj' := by
    rintro (a|⟨b, x⟩|e) (a'|⟨b', y⟩|e') h
    · exact congrArg Sum.inl (Timed.address.injective h)
    · exact (Seed.apart _ _ _ _ h.symm).elim
    · exact (Sum.inl_ne_inr h).elim
    · exact (Seed.apart _ _ _ _ h).elim
    · obtain ⟨rfl, rfl⟩ := Seed.disjoint h
      rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    exact congrArg (Sum.inr ∘ Sum.inr) (address.injective h)

abbrev Key (K r n k : ℕ) := Labels K (PortIndex K r n k) (Seeds r k)

noncomputable def idOf : Key K r n k ↪ Location K r n k := allocate

theorem independent {Ω : Type} (L : Ω → Space K A B → Stamp) (ω : Ω) (x : Labels K A B) :
    fuse L ω (allocate x) = L ω (allocate x) := by
  rcases x with ⟨a, t⟩|⟨b, t⟩|e
  · exact unchanged L ω a t
  · exact Seed.unchanged L ω b _
  rfl

theorem registers (j j' : Fin (8 * k)) (i i' : Fin (n / 2 + 2)) (a b : Local K) :
    idOf (r := r) (.inl (.inl (reserve K r n k (j, i)), a)) =
      idOf (.inl (.inl (reserve K r n k (j', i')), b)) ↔
        j = j' ∧ i = i' ∧ a = b := by
  simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq, and_assoc]

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
