/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Parsing
import FTQCLean.FT.AharonovBenOr.Computation.Press.Realize

/-!
# Execution of the serialized two-dimensional computation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]
    {M : Printer V Y} {P R : Processor} {j : ℕ} {u : Net V J A B}
    {z : Seam.Panel Y A B} {l : List (Token Y.Symbol)}

open CircuitCode.Concise

variable [Nonempty A] [Nonempty B] {h : Definition20 (Target.alphabet W) W S q ℓ}
    {L : Synthesis W (a.gates V) w d}

theorem Installed.delivered (hz : Z.Ready h) (hd : Vacant D.compiler)
    (hg : V.Bounded k) (ht : u.Timed) (hp : Precision j ε)
    (hh : M.Halts (query (compact u) j) (emit D a L k (query (compact u) j)))
    (hs : spent M P R (query (compact u) j) (emit D a L k (query (compact u) j)) ≤ n)
    (he : Ends D a M P R w d k)
    (hi : Installed D a L k j (compact u) z) :
    let r := height w d (k * Fintype.card X) j u.events.length
    ∃ p, Delivery M P R (bill D X k w d) u j n
      (emit D a L k (query (compact u) j)) p z D.threshold ε ∧
      p.inputs = Fintype.card A * pins Z X E w d k (query (compact u) j) ∧
      p.outputs = Fintype.card B * Fintype.card X * Fintype.card S ^ r * Fintype.card E := by
  intro r
  obtain ⟨hb, hy⟩ := hi.certified hz hg ((compact_cost u).2.2.2.mpr ht) hp
  obtain ⟨p, i, b, hr, hl, hf, ho⟩ := (hi.matches hd hb.once).parse he
  rw [(compact_cost u).1] at ho
  exact ⟨p, ⟨hh, hs, hr, ⟨i, b, hl⟩, hb, hy⟩, hf, ho⟩

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
