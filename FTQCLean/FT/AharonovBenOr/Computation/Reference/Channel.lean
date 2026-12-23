/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Sum

/-!
# Complete maps on open circuits with two specified comparison channels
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

variable {E : Device Q A C} {D : Device Q F B} {u : Net K J A B}
    {x : Rows G I C F} {η μ ε : ℝ}

def through (E : Device Q A C) (D : Device Q F B) (M : Device Q C F) :=
  D.map.comp (M.map.comp E.map)

theorem through_bound (he : E.IsTP) (hd : D.IsTP)
    {M : Device Q C F} (hm : M.IsTP) : Diamond (through E D M) 1 := by
  have hh := (Diamond.tp hm).comp (Diamond.tp he) zero_le_one
  simpa only [one_mul, through] using (Diamond.tp hd).comp hh zero_le_one

theorem through_exact {M : Device Q C F}
    (h : ∀ L, E.adjoint.map (M.adjoint.map (D.adjoint.map L)) = u.ideal.adjoint.map L) :
    through E D M = u.ideal.map := by
  have he : (D.comp (M.comp E)).adjoint.map = u.ideal.adjoint.map := by
    refine LinearMap.ext fun L => ?_
    rw [pull_comp, pull_comp, h L]
  exact LinearMap.ext fun L => by
    rw [← map_of_pull he]
    simp only [through, LinearMap.comp_apply, KrausFamily.map_comp]

variable [DecidableEq I]

def averageMap {Ω : Type} [Fintype Ω] (E : Device Q A C) (D : Device Q F B)
    (x : Rows G I C F) (p : FaultRecordLaw x.net.Live Ω) (d : ∀ s, Ω → x.Fault s) :=
  combine (fun y : Finset x.net.Live × Ω => p.joint y.1 y.2)
    fun y => through E D (x.operate (x.flags y.1) (d y.1 y.2))

structure Channel (E : Device Q A C) (D : Device Q F B) (x : Rows G I C F)
    (u : Net K J A B) (μ ε : ℝ) : Prop where
  timed : x.net.Timed
  once : x.net.events.Nodup
  joint : ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω),
    (∀ i, p.rates i ≤ μ) → ∀ d,
    Diamond (averageMap E D x p d - u.ideal.map) ε
  coherent : ∀ d : Hardware G I, d.Close μ →
    Diamond (through E D (x.net.run (fun _ => true) d) - u.ideal.map) ε

theorem Channel.move (h : Channel E D x u μ η) {v : Net H L A B} {δ : ℝ}
    (he : Diamond (u.ideal.map - v.ideal.map) δ) (hp : η + δ ≤ ε) :
    Channel E D x v μ ε := by
  refine ⟨h.timed, h.once, ?_, ?_⟩
  · intro Ω _ p hq d
    exact ((h.joint Ω p hq d).triangle he).mono hp
  intro d hd
  exact ((h.coherent d hd).triangle he).mono hp

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
