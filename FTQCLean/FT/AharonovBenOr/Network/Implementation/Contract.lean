/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Implementation.Cost
import FTQCLean.FT.AharonovBenOr.Network.Response.Noisy

/-!
# Contract a compiled physical net into effective local channels

Every internal wait and auxiliary preparation remains a charged
location in the implementing circuit. The contracted gate can act
between different input and output spaces.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}
namespace Implementation

variable (L : Implementation G H s)

def contract (d : Hardware H (J × Fin s)) : Hardware G J where
  replace j g := (L.body g).run (fun _ => true) (d.via (Prod.mk j))
  complete _ g := (L.body g).run_tp _ _

theorem run_expand (u : Net G J A B) (d : Hardware H (J × Fin s)) :
    (L.expand u).run (fun _ => true) d = u.run (fun _ => true) (L.contract d) := by
  induction u with
  | gate j g => exact Net.run_index _ _ _ (fun _ => true) _ fun _ _ => rfl
  | thenDo u v ih jh | both u v ih jh => rw [expand, Net.run, Net.run, ih, jh]
  | wires u i o ih => rw [expand, Net.run, Net.run, ih]

theorem ideal_expand (u : Net G J A B) :
    (L.expand u).ideal = u.run (fun _ => true) (L.contract (H.intact _)) := by
  rw [← run_expand]
  suffices he : ∀ {X Y : Ports} (v : Net H (J × Fin s) X Y),
      v.ideal = v.run (fun _ => true) (H.intact _) from he _
  intro X Y v
  induction v with
  | gate => rfl
  | thenDo u v ih jh | both u v ih jh =>
    unfold Net.ideal at *
    rw [Net.run, Net.run, ih, jh]
  | wires u i o ih =>
    unfold Net.ideal at *
    rw [Net.run, Net.run, ih]

variable {L} {d : Hardware H (J × Fin s)}

theorem Fits.contract_close (h : L.Fits t w) (ha : L.Approximates μ)
    (hη : 0 ≤ η) (hd : d.Close η) :
    (L.contract d).Close (s * η + μ) := by
  intro j g
  refine ((L.body g).claim_nine (G.gate g) (hd.via (Prod.mk j)) hη (ha g)).mono ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.count g)) hη) _

theorem Fits.ideal_close (h : L.Fits t w) (ha : L.Approximates μ) :
    (L.contract (H.intact (J × Fin s))).Close μ := by
  have he : (H.intact (J × Fin s)).Close 0 := fun _ g => Diamond.refl (H.gate g).map
  simpa only [mul_zero, zero_add] using h.contract_close ha le_rfl he

theorem Fits.translate (h : L.Fits t w) (ha : L.Approximates μ) (hμ : 0 ≤ μ)
    (u : Net G J A B) :
    Diamond ((L.expand u).ideal.map - u.ideal.map) (u.events.length * μ) := by
  rw [L.ideal_expand]
  exact u.full_error (h.ideal_close ha) hμ

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
