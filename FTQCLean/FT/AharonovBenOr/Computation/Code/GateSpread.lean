/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Sent
import FTQCLean.FT.AharonovBenOr.Computation.Code.LocalInputs

/-!
# Spread for several encoded blocks entangled with an arbitrary reference

The weight in this lemma is a sum over input blocks. It will be paid
by the actual faults in the leading correction procedures.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S}

theorem Spread.columns [Nonempty Q] {u : Script G (grid A S) (grid B S)}
    (h : Spread q ℓ (blocksOf A S) (blocksOf B S) (c.columns A) u)
    {E : Act Q B A} {Y : Space Q B A} (he : E ∈ Y)
    (hu : Performs u (c.columns A) (c.columns B * E))
    {M : Act Q (grid B S) (grid A S)} (hm : Branch u n M)
    {w : A → ℕ} {R : A → Act Q S one} (hr : ∀ i, R i ∈ sector c (w i))
    (hw : n + ∑ i, w i ≤ b) (hb : b * ℓ ≤ q) :
    blocks M * bank (fun i => outputBlock (R i)) ∈ (cut c (b * ℓ)).sent Y := by
  let V := (cut c (b * ℓ)).sent Y
  have hh := bank_span (D := fun i => localInputs c (w i)) (fun i => localized (hr i))
  refine Submodule.span_induction (p := fun N _ => blocks M * N ∈ V) ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨T, ht, rfl⟩
    obtain ⟨v, L, hv, hl, e⟩ := local_to_grid ht
    rw [e, ← group_mul]
    exact grouped_neighborhood c he
      (h.banked (c.columns_gram A) hu.channel hm L v hl
        ((Nat.add_le_add_left hv n).trans hw) hb)
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem a hx

theorem through_sent {Y : Space Q B A}
    {M : Matrix (Wire B (words S Q)) (Wire A Q) ℂ} (hm : M ∈ (cut c k).sent Y)
    {L : A → Act Q one S} (hl : ∀ i, Reads c k (L i)) :
    M * bank (fun i => inputBlock (L i)) ∈ (cut c k).through (Clean A) (Clean B) Y := by
  let V := (cut c k).through (Clean A) (Clean B) Y
  refine Submodule.span_induction
    (p := fun T _ => T * bank (fun i => inputBlock (L i)) ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    exact (cut c k).factor (Allows.clean (fun i => ⟨_, hl i, rfl⟩)) (Allows.clean hr) hg
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
