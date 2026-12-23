/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReadPanel
import FTQCLean.FT.AharonovBenOr.Computation.Code.NoisyRead
import FTQCLean.FT.AharonovBenOr.Network.Read.Install

/-!
# Correcting and decoding from the same occurrence ledger
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem branch_reader {R : Reader G.clocked S m} (hk : 2 * k ≤ q)
    (hf : R.body.forget = h.finish) (hv : R.vote = Reader.voteRow S W.blank) :
    Consistent R h.code k := by
  rintro a ha M hm _ ⟨T, ht, rfl⟩ x i hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at hm
  change (M * T) x ((oneBasis Q).symm i) ≠ 0 at hx
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun N => (N * T) x ((oneBasis Q).symm i)
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, j, rfl⟩, hj⟩ := contributing hm f hx
  have hn := (R.shared a).trans ha
  have hb := R.body.run_branch a d j
  rw [hf] at hb
  have hp := h.finish_branch (by omega : k + R.body.fired a ≤ q) hb ht
  have he := copy_vote W.blank hp x ((oneBasis Q).symm i) hj y (R.damaged a)
    (fun s hs => hy s (by simpa [Reader.damaged] using hs)) (by have := h.margin; omega)
  rw [hv, he, Equiv.apply_symm_apply]

theorem physical_reader (m : ℕ) (hk : 2 * k ≤ q) :
    Consistent (Reader.install h.finish m h.finish_timed W.blank) h.code k := by
  apply h.branch_reader hk _ rfl
  change ((Script.place h.finish _).index (Reader.bodySlot h.finish m)).forget = _
  rw [Net.forget_index, Script.place_forget]

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
