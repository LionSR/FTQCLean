/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.UnflaggedOuter
import FTQCLean.Quantum.Channel.UnusedInputs

/-!
# Interleaved stabilizer outer codes for arbitrary quantum channels

There are b copies of a stabilizer code S. Each of the b qubits in
one row is assigned to the same finite inner code. The logical map
is exactly the one obtained by passing these rows through independent
copies of the inner logical channel. Unused physical inputs are filled
with a fixed state.
-/

open Matrix KrausFamily IndependentNoise

namespace Capacity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b m n : ℕ}

/-- The outer stabilizer and its logical operations. The decoder acts
on complete rows and receives no error flags. -/
structure OuterCode (ι : Type) [Fintype ι] [DecidableEq ι] (b : ℕ) where
  /-- One of the b parallel copies. -/
  base : StabCode ι
  /-- Isometric encoding of the joint logical space. -/
  enc : Encoder (base.copies (Fin b)).codeSpace (Fin (2 ^ (base.copies (Fin b)).numLogical))
  /-- A general joint decoder. -/
  dec : KrausFamily (ι × Fin b → F2) (Fin (2 ^ (base.copies (Fin b)).numLogical))
  /-- The decoder is trace preserving. -/
  isTP_dec : dec.IsTP

namespace OuterCode

variable (O : OuterCode ι b)

/-- All the outer qubits together. -/
abbrev code : StabCode (ι × Fin b) := O.base.copies (Fin b)

theorem isTP_enc : (KrausFamily.single O.enc.toMatrix).IsTP := by
  rw [isTP_iff_effect_eq_one, effect_single, O.enc.isometry]

/-- Fixed labelling of the computational basis of each row. -/
noncomputable def label (b : ℕ) : (Fin b → F2) ≃ Fin (2 ^ b) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card])

/-- Logical map for an inner logical channel K. -/
noncomputable def decoded (K : KrausFamily (Fin (2 ^ b)) (Fin (2 ^ b))) :=
  O.dec.map ∘ₗ ((KrausFamily.pi fun _ : ι => K).reindex
    (groupRows ι (label b)) (groupRows ι (label b))).map ∘ₗ
    (KrausFamily.single O.enc.toMatrix).map

/-- The common decoder corrects all residual channels at once.
The forbidden family can be chosen before specifying the inner code. -/
theorem of_avoiding {S : StabCode ι} {F : BadFamily ι} (h : S.CorrectsAvoiding F) (b : ℕ) :
    ∃ O : OuterCode ι b, O.base = S ∧
      ∀ {K : KrausFamily (Fin (2 ^ b)) (Fin (2 ^ b))} {p : ℝ},
        K.IsTP → 0 ≤ p → p ≤ 1 → IdentityBranch K.map (1 - p) →
        ∃ r : ℝ, 1 - r ≤ F.enumerator (fun _ => p) ∧ IdentityBranch (O.decoded K) r := by
  obtain ⟨U⟩ := QCode.nonempty_encoder (S.copies (Fin b)).codeSpace
  rw [(S.copies (Fin b)).finrank_codeSpace] at U
  obtain ⟨D, hd, hg⟩ := h.amplify (m := Fin (2 ^ b)) U
  exact ⟨⟨S, U, D, hd⟩, rfl, hg (label b)⟩

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
  {N : KrausFamily α β}

/-- The physical code uses disjoint copies of C and pads to n uses. -/
noncomputable def realize (C : CapacityCode N m (2 ^ b)) (h : Fintype.card ι * m ≤ n) :
    CapacityCode N n (2 ^ O.code.numLogical) :=
  (C.blocks (groupRows ι (label b)) O.isTP_enc O.isTP_dec).pad h

theorem realize_channel (C : CapacityCode N m (2 ^ b)) (hN : N.IsTP)
    (h : Fintype.card ι * m ≤ n) :
    (O.realize C h).channel = O.decoded C.logical := by
  rw [realize, CapacityCode.pad_channel _ hN, CapacityCode.blocks_channel]
  rfl

end OuterCode

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {N : KrausFamily α β} {M : ℕ} {p : ℝ}

/-- Record the worst-case error of the realized logical channel. -/
theorem CapacityCode.diamond_of_branch (C : CapacityCode N n M) (hN : N.IsTP)
    (hm : 0 < M) (h : IdentityBranch C.channel p) :
    diamondNorm (LinearMap.id - C.channel) ≤ 2 * (1 - p) := by
  let _ : NeZero M := ⟨hm.ne'⟩
  rw [channel_eq] at h ⊢
  exact h.diamond_le (C.isTP_logical hN)

end Capacity
