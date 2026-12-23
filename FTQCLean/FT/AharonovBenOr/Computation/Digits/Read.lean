/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Tail

/-!
# The readout identity uses only the decoder projection
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable {E : Ports}

variable [Finite O] [DecidableEq O]

theorem digit_read (a : Adapter Q (words E T)) {z : J → Bool}
    {u : Net G J A B} {w : Terminal G J B} {b : Net G J A B}
    (D : Device Q B C) (x : Wire A Q) (f : Wire C Q → O) (g : Wire B Q → O)
    (hd : Observes w u z (fun i => D.adjoint.map (test f i)) g)
    (hb : (b.guard a).path z ≤ serial ((u.guard a).path z) ⊤)
    (j : InputMap.Plan T (grid A E)) (y : Wire (grid A E) T)
    (hy : InputMap.value j y = a.load x)
    (d : Hardware (InputMap.alphabet (a.gates G)) J) :
    born (g ∘ a.read) ((((a.expand (w.finish b)).primeInputs j).run z d).map (density y)) =
      born f ((extract a D).map ((((a.expand b).primeInputs j).run z d).map (density y))) := by
  let N := ((a.expand b).primeInputs j).run z d
  obtain ⟨M, hm, he⟩ := Net.at_input (a.expand b) j y (Net.run_accounts _ z d)
  rw [hy] at hm he
  have hh := Net.unroll_point (L := G.guard a) (u := b.guard a) hm
  have hk := (b.guard a).full_le _ hh.mem
  rcases w with ⟨_ | t, e⟩
  · change born (g ∘ a.read) (N.map (density y)) = _
    rw [matched_outcome a x g y he]
    funext i
    have hi := (hd.guard a).before_loader (L := .id) (by
      rw [← sandwich_one]
      have h₀ : (1 : Act (words E T) B B) ∈ Submodule.span ℂ {(1 : Act (words E T) B B)} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact cross_mem h₀ h₀) rfl hb hk i
    rw [Point.outcome, extract_at a D x f y he i]
    exact congrArg (fun Z : Act (words E T) A A => (Z (a.input x) (a.input x)).re) hi
  let K := ((a.expand t).primeInputs none).run z d
  change born (g ∘ a.read) ((K.comp N).map (density y)) = _
  rw [matched_outcome a x g y (matched_extend a x y he K), gather_chain]
  funext i
  obtain ⟨hK, h1⟩ := measured_tail a z d t
  have hi := (hd.guard a).before_loader hK h1 hb hk i
  rw [Point.outcome, LinearMap.comp_apply, extract_at a D x f y he i]
  exact congrArg (fun Z : Act (words E T) A A => (Z (a.input x) (a.input x)).re) hi

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
