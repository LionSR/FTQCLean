/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Charges

/-!
# Translation in diamond norm with an arbitrary quantum input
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

open Entrance Target

variable {W : SetUp Q} {ε μ : ℝ} {Y : NativeCompiler W S 1}
    {u : Net K J A B} {y : Net (alphabet W).clocked I A B}
    {c : Code Q S} {v : Script H S S}

theorem source_mass (h : Diamond (y.ideal.map - u.ideal.map) ε)
    {ρ : Act Q A A} (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    [Fintype O] [DecidableEq O] (f : Wire B Q → O) :
    statDist (born f (y.ideal.map ρ)) (born f (u.ideal.map ρ)) ≤ ε / 2 := by
  change (1 / 2 : ℝ) * (SignedClock.variation O).size
    (born f (y.ideal.map ρ) - born f (u.ideal.map ρ)) ≤ _
  rw [← read_sub, show ε / 2 = 1 / 2 * ε by ring]
  have he := h.plain ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, ht, mul_one, LinearMap.sub_apply] at he
  exact mul_le_mul_of_nonneg_left ((read_variation _ _).trans he) (by norm_num)

theorem Encoded.translate [Fintype I] {z : LoadedRun W S A B}
    (h : Encoded z c y μ (ε / 2)) (he : Translation u y w d (min (ε / 2) 1)) :
    Encoded z c u μ ε := by
  intro ρ hp ht O _ _ f
  obtain ⟨hl, hr⟩ := h ρ hp ht O f
  have hx := source_mass he.close hp ht f
  have hb : ε / 2 / 2 + min (ε / 2) 1 / 2 ≤ ε / 2 := by
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  constructor
  · intro Ω _ law hq e
    obtain ⟨hd, hs⟩ := hl Ω law hq e
    exact ⟨hd, (statDist_triangle _ _ _).trans ((add_le_add hs hx).trans hb)⟩
  intro d hd
  obtain ⟨hh, hs⟩ := hr d hd
  exact ⟨hh, (statDist_triangle _ _ _).trans ((add_le_add hs hx).trans hb)⟩

theorem EncodedMap.translate [Fintype I] [DecidableEq L]
    {x : Rows G L (region S r A) (region S r B)}
    (h : EncodedMap x c v y μ (ε / 2 / 2)) (he : Translation u y w d (min (ε / 2) 1))
    (hε : 0 < ε) : EncodedMap x c v u μ ε := by
  have hb : ε / 2 / 2 + min (ε / 2) 1 ≤ ε := by
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  exact h.move he.close hb

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
