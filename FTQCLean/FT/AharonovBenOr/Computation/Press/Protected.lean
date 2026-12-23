/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Body

/-!
# Agreement with the packed compiler and arbitrary decoded terminal body
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam

variable (P : Book G S m) (R : Reader G S m) (x : Q)
    [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq (sites m r (J ⊕ B))]
    {u : Net G J start (grid Q A)} {v : Net G J (grid Q A) B}
    {d : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    {p : A → ℕ} {y : B → ℕ} {l k : List (Token G.Symbol)}

theorem protected_script (hp : Numbering (A := A) p)
    (hu : Spells u (position start) (entries (A := A) Q p) l)
    (hv : Spells v (entries (A := A) Q p) y k)
    (hd : (Release.tail P R r (u.thenDo v)).body = some d) :
    let z := cold P r u B x
    ∃ a, Raw A (side (grid z.pins (region S r A)) (region S r start))
      p (fromPin S A r z) a (copiesPer S r (bankOut P r u B).ticks) ∧
      Spells (beforeGates P u v x r d) a (regionOrder S r y)
        (body P R x r (bankOut P r u B).ticks (Fintype.card A) (Fintype.card B) l k) := by
  intro z
  let _ := occupied (A := A) (S := S) r
  have ha := internal_file P (hu.index (Sum.inl : J → J ⊕ B)) r
  have hb := internal_file P (hv.index (Sum.inl : J → J ⊕ B)) r
  have hc := last_script P R hv.numbered.2 hd
  have h₁ := ha.wires (.refl _) (Seam.columns Q S r A)
  have h₂ := hb.wires (Seam.columns Q S r A) (.refl _)
  obtain ⟨a, h, hh⟩ := connect_script x S r hp h₁ h₂ hc
  rw [Entrance.region_count] at hh
  have hz : Fintype.card z.pins = copies (bankOut P r u B).ticks :=
    (memory_script x _).1
  exact ⟨_, raw_pins r z hz p h, hh.index _⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
