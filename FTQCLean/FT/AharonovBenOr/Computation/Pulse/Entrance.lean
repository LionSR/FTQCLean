/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Reader
import FTQCLean.FT.AharonovBenOr.Computation.Input.Step

/-!
# Separate a damaged input symbol from an internal loader fault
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

variable {L : Reader G S m}

def Careful (L : Reader G S m) (c : Code Q S) :=
  ∀ a, L.body.fired a = 0 → tally a ≤ 1 → ∀ T ∈ L.body.path a,
    ∀ (x : Wire S Q) (b : Q), Off (a ∘ L.last) x (fun _ => b) →
      T * loadWord x ∈ blanks c b 1

open Target

theorem careful_install (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) [Nonempty S] (m : ℕ)
    (hq : 1 ≤ q) (hd : D.Acts h.code W.blank) :
    Careful (Reader.install (h.loader D) m (h.loader_time D) W.blank) h.code := by
  let L := Reader.install (h.loader D) m (h.loader_time D) W.blank
  have he : L.body.forget = h.loader D := by
    change ((Script.place (h.loader D) _).index (Reader.bodySlot (h.loader D) m)).forget = _
    rw [Net.forget_index, Script.place_forget]
  intro a ha hb T ht x b hx
  rw [Net.path_eq_span_histories _ _ L.once] at ht
  let V := blanks h.code b 1
  refine Submodule.span_induction (p := fun M _ => M * loadWord x ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, i, rfl⟩
    have hn := (L.shared a).trans hb
    have ht := L.body.run_branch a d i
    rw [he] at ht
    change L.body.fired a = 0 at ha
    refine h.loader_mixed D hd hq (s := L.damaged a) ?_ ht ?_
    · rw [ha, zero_mul, add_zero]
      omega
    intro j hj
    exact hx j (by simpa [Reader.damaged] using hj)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact V.add_mem hm hn
  · intro z M _ hm
    rw [Matrix.smul_mul]
    exact V.smul_mem z hm

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
