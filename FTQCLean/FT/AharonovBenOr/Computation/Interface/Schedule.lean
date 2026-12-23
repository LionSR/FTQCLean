/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Boundary

/-!
# A single schedule with stochastic and signed channel estimates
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

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}

variable [DecidableEq J] [Fintype J]

theorem raw_complete {b : Net W J C F} (ho : b.events.Nodup)
    {d : Hardware W J} (hd : d.Close η) (hη : 0 ≤ η) :
    Complete (fun x => (b.run (enabled x) d).map) η := by
  have he (x : J → Mode) :
      guarded b d (KrausFamily.single (1 : Act T C C))
        (KrausFamily.single (1 : Act T F F)) x = (b.run (enabled x) d).map := by
    apply LinearMap.ext
    intro M
    simp only [guarded, LinearMap.comp_apply, KrausFamily.map_single,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hv := guarded_complete ho hd hη (Coding.identity_tp _ _) (Coding.identity_tp _ _)
  rwa [funext he] at hv

variable [DecidableEq I]

def averageBoundary (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) (x : Rows W I C F)
    {Ω : Type} [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω) (d : ∀ s, Ω → x.Fault s) :=
  combine (fun y : Finset x.net.Live × Ω => p.joint y.1 y.2)
    fun y => bridgeMap E D (x.operate (x.flags y.1) (d y.1 y.2)).map

structure Implemented (E : KrausFamily (Wire A Q) (Wire C T))
    (D : KrausFamily (Wire F T) (Wire B Q)) (x : Rows W I C F)
    (u : Net G J A B) (μ ε : ℝ) : Prop where
  encoder : E.IsTP
  decoder : D.IsTP
  timed : x.net.Timed
  once : x.net.events.Nodup
  joint : ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw x.net.Live Ω),
    (∀ i, p.rates i ≤ μ) → ∀ d,
    Diamond (averageBoundary E D x p d - u.ideal.map) ε
  coherent : ∀ d : Hardware W I, d.Close μ →
    Diamond (bridgeMap E D (x.net.run (fun _ => true) d).map - u.ideal.map) ε

omit [DecidableEq J] [Fintype J] in
theorem Implemented.move {x : Rows W I C F} {u : Net G J A B} {v : Net H L A B}
    (h : Implemented E D x u μ η) (he : Diamond (u.ideal.map - v.ideal.map) δ)
    (hp : η + δ ≤ ε) : Implemented E D x v μ ε := by
  exact ⟨h.encoder, h.decoder, h.timed, h.once, fun Ω _ p hq d =>
    ((h.joint Ω p hq d).triangle he).mono hp, fun d hd =>
      ((h.coherent d hd).triangle he).mono hp⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
