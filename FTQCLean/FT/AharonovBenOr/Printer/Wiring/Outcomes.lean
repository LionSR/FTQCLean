/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Events
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Born
import FTQCLean.FT.AharonovBenOr.Network.Induction.Install
import FTQCLean.FT.AharonovBenOr.Network.Response.MixedBound

/-!
# Equality of noisy readout statistics for two realizations

The entire side record is retained. The diamond model uses a separate
transport of local post-gate maps with unchanged error bounds.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}
    {O : Type} [DecidableEq O] {η : ℝ}

open PhysicalClock SupportedChannel

namespace Exchange

theorem stochastic [DecidableEq J] [DecidableEq I] (h : Exchange u v i o f g n)
    (x : Wire A Q) (p : Wire B Q → O) (q : Wire D Q → O)
    (he : ∀ y, p y = q (move Q o y))
    {Ω : Type} [Fintype Ω] (P : FaultRecordLaw v.net.Live Ω)
    (hr : ∀ j, P.rates j ≤ η) (d : ∀ F, Ω → v.Fault F) :
    ∃ (R : FaultRecordLaw u.net.Live Ω) (c : ∀ F, Ω → u.Fault F),
      (∀ j, R.rates j ≤ η) ∧ u.law x p R c = v.law (move Q i x) q P d := by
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
  unfold Rows.law
  apply pullLaw_mix
  intro F a
  exact (hc F a).born x p q he

theorem local_noise (h : Exchange u v i o f g n) (d : PostGate G I) (hd : d.Within η) :
    ∃ c : PostGate G J, c.Within η ∧
      SameChannel (u.net.run (fun _ => true) c.after) (v.net.run (fun _ => true) d.after) i o := by
  obtain ⟨r, hb⟩ := event_inverse h.right
  let c : PostGate G J := ⟨fun j => d.noise (r (f j)), fun j => d.complete (r (f j))⟩
  refine ⟨c, fun j => hd (r (f j)), ?_⟩
  have he : v.net.run (fun _ => true) ((d.after.via r).via g) =
      v.net.run (fun _ => true) d.after := by
    refine v.net.run_congr fun j hj k => ?_
    change d.after.replace (r (g j)) k = d.after.replace j k
    rw [hb j hj]
  rw [← he]
  exact h.sync.local_channels true (d.after.via r)

theorem coherent (h : Exchange u v i o f g n)
    (x : Wire A Q) (p : Wire B Q → O) (q : Wire D Q → O)
    (he : ∀ y, p y = q (move Q o y)) (d : PostGate G I) (hd : d.Within η) :
    ∃ c : PostGate G J, c.Within η ∧
      u.net.noisy c.after (Entrance.density x) p =
        v.net.noisy d.after (Entrance.density (move Q i x)) q := by
  obtain ⟨c, hc, hh⟩ := h.local_noise d hd
  exact ⟨c, hc, hh.born x p q he⟩

end Exchange

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
