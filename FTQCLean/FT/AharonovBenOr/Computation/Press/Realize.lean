/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Installation

/-!
# The one printed file and parsed table work for every chosen layout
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

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

open CircuitCode.Concise

variable {M : Printer G H} {L R : Processor}

theorem Installed.delivered (hz : Z.Ready h) (hg : G.Bounded k) (ht : u.Timed)
    (hp : Precision j ε)
    (hh : M.Halts (query (compact u) j) (emit Z D k (query (compact u) j)))
    (hs : spent M L R (query (compact u) j) (emit Z D k (query (compact u) j)) ≤ n)
    (he : Ends Z M L R w d k)
    (hi : Installed Z D k j (compact u) z) :
    ∃ p, Delivery M L R (bill Z k w d) u j n
      (emit Z D k (query (compact u) j)) p z Z.device.threshold ε ∧
      p.inputs = Fintype.card A * pins Z w d k (query (compact u) j) ∧
      p.outputs = Fintype.card B * Fintype.card S ^ height w d k j u.events.length := by
  obtain ⟨hb, hy⟩ := hi.certified hz hg ((compact_cost u).2.2.2.mpr ht) hp
  obtain ⟨p, a, b, hr, hl, hf, ho⟩ := hi.matches.parse he hb.once
  rw [(compact_cost u).1] at ho
  exact ⟨p, ⟨hh, hs, hr, ⟨a, b, hl⟩, hb, hy⟩, hf, ho⟩

omit [Nonempty S] [Nonempty A] [Nonempty B] in
theorem Delivery.unique {l l' : List (Token H.Symbol)} {p p' : CircuitCode.Wiring H}
    {C : Launch.Cost} (hd : Delivery M L R C u j n l p z μ ε)
    (hh : M.Halts (query (compact u) j) l')
    (ht : l'.foldl CircuitCode.Wiring.next [] = [p']) : l' = l ∧ p' = p := by
  have he := hh.canonical hd.machine
  rw [he, hd.table []] at ht
  exact ⟨he, (List.cons.inj ht).1.symm⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
