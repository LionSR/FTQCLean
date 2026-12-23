/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Cost
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Precision

/-!
# Uniformity in the input state, outcome and physical noise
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

open PhysicalClock Release Target

variable {Y : NativeCompiler W S 1} {h : Definition20 (alphabet W) W S q ℓ}
    [Nonempty B] [Nonempty S] [Fintype I] {ε : ℝ}

def Encoded (z : LoadedRun W S A B) (c : Code Q S) (u : Net G J A B) (μ ε : ℝ) :=
  ∀ (ρ : Act Q A A), ρ.PosSemidef → ρ.trace.re = 1 →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
      let M := (repeatedEncode c z.level A).map ρ
      let g := f ∘ z.vote
      let p := born f (u.ideal.map ρ)
      StateBound z.rows M g p μ (ε / 2) ∧ StateLocal z.rows.net M g p μ (ε / 2)

theorem Certified.encoded (hy : Certified Y h w)
    (u : Net (alphabet W).clocked I A B) (hn : u.Numbered) (ht : u.Timed) (hε : 0 < ε) :
    Encoded (stage Y u hn ht ε) h.code u (strength Y.slots w) ε := by
  classical
  let _ := h.universal.alphabet_size
  let r := depth 1 (volume u) (precision ε)
  let ho := expense Y u hn ht ε
  have ha := hy I A B u hn ht r
  have hm := amount_at_depth Y.slots w (volume u) hε
  have hc : 2 * amount Y.slots w r (Fintype.card (I ⊕ B)) ≤ ε / 2 := by
    rw [← volume_eq u hn]
    exact hm
  intro ρ hp hs O _ _ f M g p
  have he : p = born f ((front u).ideal.map ρ) := by
    rw [front, Net.ideal_index]
  rw [he]
  constructor
  · intro Ω _ law hl d
    obtain ⟨hd, hd'⟩ := ha.stochastic ρ hp hs f ho.timed Ω law hl d
    exact ⟨hd, hd'.trans hc⟩
  intro d hd
  obtain ⟨hp', hl⟩ := ha.local_bound h.range ρ hp hs f ho.once ho.timed d hd
  exact ⟨hp', hl.trans hc⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
