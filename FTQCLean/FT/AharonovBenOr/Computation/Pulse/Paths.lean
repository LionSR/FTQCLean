/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Compiler
import FTQCLean.FT.AharonovBenOr.Network.Basis.Circuit

/-!
# Both projections are fixed before the input, noise, and observed function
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

open Target Entrance

variable {h : Definition20 (alphabet W) W S q ℓ} {Y : InputCompiler W S 1}
    [Fintype J] [DecidableEq J] [Nonempty A] [Nonempty B] [Nonempty S]

theorem Valid.retained (hv : Valid Y h w) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (u : Net (alphabet W).clocked J A B) (hn : u.Numbered) (ht : u.Timed) (r : ℕ) :
    ∃ (t : Chain Y.slots w r (Seam.gates (initial J A B)))
      (s : Chain Y.slots w r (Seam.gates (final J A B))),
      Retains h.code h.recovery Y.book Y.loader (front u) (initial J A B) t ∧
      Observed h.code h.recovery Y.book Y.reader (front u)
        (Terminal.root _ (final J A B)) s := by
  let _ := h.universal.alphabet_size
  have hp := Entrance.paid u hn.once ht
  obtain ⟨t, ht⟩ := retention_recursion h.corrects hl (by omega)
    hv.gates hv.input hv.bound (by have := hv.large; omega) Y.schedule hv.align
    r (source_completed _) hp
  obtain ⟨s, hs⟩ := read_recursion h.corrects h.range hl (by omega)
    hv.gates hv.output hv.bound hv.large Y.schedule r hp.right
  exact ⟨t, s, ht, hs⟩

theorem Valid.pair (hv : Valid Y h w) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    (u : Net (alphabet W).clocked J A B) (hn : u.Numbered) (ht : u.Timed) (r : ℕ) :
    ∃ (t : Chain Y.slots w r (Seam.gates (initial J A B)))
      (s : Chain Y.slots w r (Seam.gates (final J A B))),
      Compares h.code h.recovery Y.book Y.loader (front u) (initial J A B) t ∧
      Observed h.code h.recovery Y.book Y.reader (front u)
        (Terminal.root _ (final J A B)) s := by
  let _ := h.universal.alphabet_size
  obtain ⟨t, s, h₁, h₂⟩ := hv.retained hl hq u hn ht r
  exact ⟨t, s, h₁.compares h.range, h₂⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
