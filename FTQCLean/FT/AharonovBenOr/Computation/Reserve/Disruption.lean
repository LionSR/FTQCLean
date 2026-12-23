/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.First

/-!
# Applying Definition 17 to the whole occupied rectangle
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

variable (h : Definition20 G W S q ℓ)

theorem rectangle_action (g : W.letters) :
    Performs (h.step g) (h.code.columns W.arity)
      (h.code.columns W.arity * g.val.val) := by
  intro M
  have he := LinearMap.congr_fun (h.step_encoded g) M
  rwa [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single] at he

theorem disturbed (hl : 1 < ℓ) {g : W.letters}
    {M : Act (words S Q) W.arity W.arity} (hm : (run h g).act n M)
    {w : W.arity → ℕ} {Y : W.arity → Act Q S one} (hy : ∀ i, Y i ∈ sector h.code (w i))
    (hw : n + ∑ i, w i ≤ b) (hb : b * ℓ ≤ k) (hk : k ≤ q) :
    M * bank (fun i => outputBlock (Y i)) ∈ (cut h.code k).sent (ray g.val.val) := by
  let _ := h.universal.alphabet_size
  obtain ⟨P, hp, rfl⟩ := run_act h g hm
  have hn := (h.rectangleSpread hl g).columns (ray_mem _) (rectangle_action h g)
    hp hy hw (hb.trans hk)
  refine Submodule.span_mono ?_ hn
  rintro _ ⟨L, T, hL, hT, rfl⟩
  refine ⟨L, T, ?_, hT, rfl⟩
  intro i
  obtain ⟨R, hr, he⟩ := hL i
  exact ⟨R, sector_mono _ hb hr, he⟩

theorem disturbed_clean (hl : 1 < ℓ) {g : W.letters} (hn : n * ℓ ≤ q)
    {M : Act (words S Q) W.arity W.arity} (hm : (run h g).act n M) :
    M * encoded h.code W.arity ∈ (cut h.code (n * ℓ)).sent (ray g.val.val) := by
  refine disturbed h hl hm (Y := fun _ => h.code.embed) (w := fun _ => 0)
    (fun _ => sector_own _ _) (b := n) ?_ le_rfl hn
  simp

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
