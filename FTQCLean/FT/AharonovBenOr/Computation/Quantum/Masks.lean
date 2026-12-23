/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Slots

/-!
# Comparisons on the subsets of a passing draw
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

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} [Finite O] [DecidableEq O]
    [DecidableEq (sites m r J)] {d' : Hardware G (sites m r J)}
    {E F : Finset (sites m r J)} {U : Finset J} {s : Chain m w r U}
    {t : Chain m w r (univ : Finset J)}

theorem Visible.subset (hs : Visible c v P R u o s)
    (hF : s.coarse (slotsWire m r J) F = ∅) (hE : E ⊆ F)
    (ρ : Act Q (region S r A) (region S r A)) (f : Wire B Q → O) :
    let b := P.compile r u
    let T := (Terminal.root G o).compile P R r
    (T.finish b).reports d' ρ (f ∘ R.ballot r B) (mask (active _) E) =
      measuredAfter b d' ρ (repeatedRead c v r B) f (mask (active _) E) := by
  intro b T
  rw [Net.reports, measuredAfter, enlarge (inside_slots hE) (T.finish b),
    enlarge (inside_slots hE) b]
  exact hs.mass (F := pull (slotsWire m r J) F) hF ρ f _

omit [Nonempty B] [Nonempty S] [Finite O] in
theorem Logical.subset (ht : Logical c v P u t)
    (hF : t.coarse (slotsWire m r J) F = ∅) (hE : E ⊆ F)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    measuredAfter (P.compile r u) d' ((repeatedEncode c r A).map ρ) (repeatedRead c v r B) f
      (mask (active _) E) = born f (u.ideal.map ρ) := by
  rw [measuredAfter, enlarge (inside_slots hE)]
  exact ht.mass (F := pull (slotsWire m r J) F) hF ((P.compile r u).run_tp _ _)
    (.inr ⟨_, rfl⟩) ρ f

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
