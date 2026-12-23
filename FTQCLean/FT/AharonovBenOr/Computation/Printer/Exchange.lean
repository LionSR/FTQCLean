/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Pins
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Billing

/-!
# The stochastic map and local perturbations transport to every realization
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

open CircuitCode

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W : Alphabet T} {μ ε : ℝ} {i : C ≃ X} {o : F ≃ Y}
variable {f : I → ℕ} {g : J → ℕ} {u : Rows W I C F} {v : Rows W J X Y}

theorem pin_coherent (h : Exchange u v i o f g n)
    (d : Hardware W J) (hd : d.Close μ) :
    ∃ c : Hardware W I, c.Close μ ∧
      bridgeMap E D (u.net.run (fun _ => true) c).map =
        bridgeMap (inputPins E i) (outputPins D o) (v.net.run (fun _ => true) d).map := by
  obtain ⟨r, hr⟩ := event_inverse h.right
  refine ⟨(d.via r).via f, (hd.via r).via f, same_bridge ?_⟩
  have he : v.net.run (fun _ => true) ((d.via r).via g) = v.net.run (fun _ => true) d := by
    refine v.net.run_congr fun j hj k => ?_
    change d.replace (r (g j)) k = d.replace j k
    rw [hr j hj]
  rw [← he]
  exact h.sync.local_channels true (d.via r)

variable [DecidableEq I] [DecidableEq J]

theorem pin_mixture (h : Exchange u v i o f g n)
    {Ω : Type} [Fintype Ω] (P : FaultRecordLaw v.net.Live Ω)
    (hr : ∀ j, P.rates j ≤ μ) (d : ∀ F, Ω → v.Fault F) :
    ∃ (R : FaultRecordLaw u.net.Live Ω) (c : ∀ F, Ω → u.Fault F),
      (∀ j, R.rates j ≤ μ) ∧ averageBoundary E D u R c =
        averageBoundary (inputPins E i) (outputPins D o) v P d := by
  obtain ⟨e, hk⟩ := h.locations
  obtain ⟨r, hb⟩ := event_inverse h.right
  have copy (F : Finset u.net.Live) (a : Ω) :
      ∃ c : u.Fault F, SameChannel (u.operate (u.flags F) c)
        (v.operate (v.flags (e.finsetCongr F)) (d (e.finsetCongr F) a)) i o := by
    let b := v.flags (e.finsetCongr F)
    exact h.sync.operate (b ∘ r) (u.flags F) b (same_flags e hk hb F)
      (fun j hj => congrArg b (hb j hj)) _
  choose c hc using copy
  refine ⟨pullLaw e P, c, fun j => hr (e j), ?_⟩
  unfold averageBoundary combine
  apply Fintype.sum_equiv (Equiv.prodCongr e.finsetCongr (Equiv.refl Ω))
  rintro ⟨S, a⟩
  exact congrArg ((P.joint (e.finsetCongr S) a : ℂ) • ·) (same_bridge (hc S a))

theorem Implemented.rewire (h : Exchange u v i o f g n)
    {b : Net G L A B} (hz : Implemented E D u b μ ε) :
    Implemented (inputPins E i) (outputPins D o) v b μ ε := by
  refine ⟨hz.encoder.reindex _ _, hz.decoder.reindex _ _, h.sync.resources.1,
    List.Nodup.of_map g (h.right.nodup_iff.mpr List.nodup_range), ?_, ?_⟩
  · intro Ω _ p hp d
    obtain ⟨R, c, hr, he⟩ := pin_mixture (E := E) (D := D) h p hp d
    rw [← he]
    exact hz.joint Ω R hr c
  intro d hd
  obtain ⟨c, hc, he⟩ := pin_coherent (E := E) (D := D) h d hd
  rw [← he]
  exact hz.coherent c hc

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
