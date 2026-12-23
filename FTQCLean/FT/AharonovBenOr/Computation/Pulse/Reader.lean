/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Recursive
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PhysicalReader
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Tile

/-!
# Decoding from a cooled block and one joint terminal fault
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

theorem cool_reader {R : Reader (alphabet W).clocked S m} (hq : 2 * ℓ ≤ q)
    (hf : R.body.forget = h.decode) (hv : R.vote = Reader.voteRow S W.blank) :
    Consistent R h.code 1 := by
  let _ := h.universal.alphabet_size
  rintro a ha M hm _ ⟨T, ht, rfl⟩ x i hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at hm
  change (M * T) x ((oneBasis Q).symm i) ≠ 0 at hx
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun N => (N * T) x ((oneBasis Q).symm i)
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, j, rfl⟩, hj⟩ := contributing hm f hx
  have hn := scaled_cost h.positive ((R.shared a).trans ha)
  have hc : (R.body.fired a + 1) * ℓ + (R.damaged a).card ≤ q := by
    rw [Nat.add_mul, one_mul]
    omega
  have hb := R.body.run_branch a d j
  rw [hf] at hb
  have hp := h.readSpread.input h.code.gram h.copies.channel hb
    (le_refl (R.body.fired a + 1)) (by omega) ht
  have he := copy_vote W.blank hp x ((oneBasis Q).symm i) hj y (R.damaged a)
    (fun s hs => hy s (by simpa [Reader.damaged] using hs)) (by have := h.margin; omega)
  rw [hv, he, Equiv.apply_symm_apply]

theorem cool_install (m : ℕ) (hq : 2 * ℓ ≤ q) :
    Consistent (Reader.install h.decode m h.readSpread.choose W.blank) h.code 1 := by
  apply h.cool_reader hq _ rfl
  change ((Script.place h.decode _).index (Reader.bodySlot h.decode m)).forget = _
  rw [Net.forget_index, Script.place_forget]

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
