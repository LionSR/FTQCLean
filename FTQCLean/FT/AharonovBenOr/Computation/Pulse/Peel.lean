/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Endpoint

/-!
# One map of the entire physical record lifts every output observable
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

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty B]
    {u : Net G J A B} {s : Terminal G J B}

def Preserves (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (s : Terminal G J B) (z : J → Rule J m w) :=
  ∀ (a : Record J m) (O : Type) (D : O → Act Q B B) (g : Wire B Q → O),
    Observes s u (flags z a) D g →
    Observes (s.expand P R) (P.grow u) a
      (fun z => (compareBlocks c v B).adjoint.map (D z)) (g ∘ voted R.vote)

theorem peel (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ + 1 ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : s.Paid u) :
    ∃ z : J → Rule J m w, Gain z (gates s.marks) (gates (R.below s.marks)) ∧
      Preserves c v P R u s z := by
  let build := fun {A B} (b : Net G J A B) (hn : b.events.Nodup) =>
    trace (Classical.arbitrary Q) hl hp hw b hn
  rcases s with ⟨_ | y, e⟩
  · let t := build u hs.once (fun _ => Rule.zero)
    have h : ∀ i, e i ∉ u.events.toFinset := to_fresh (e := e) hs.fresh
    refine ⟨_, report_gain h₂ h t.calm R, ?_⟩
    intro a O D g hu
    refine observe_step hc hr hl hk t
      (fun _ hj => report_on h₂ h (List.mem_toFinset.mpr hj) a) ?_ hu
    intro U Y hh x z hx hz
    exact panel (e := e) hh hd (report_allowance h₂ a) hx hz
  have hn : (u.events ++ y.events).Nodup := hs.once
  let t := build u (List.nodup_append.mp hn).1 (fun _ => Rule.zero)
  let r := build y (List.nodup_append.mp hn).2.1 t.out
  let b := stitch u.events t.marks r.marks
  have h : ∀ i, e i ∉ (u.events ++ y.events).toFinset := to_fresh (e := e) hs.fresh
  have hcost (a) : 2 * paid (flags b a) (u.events ++ y.events).toFinset + heat r.out a ≤
      strikes a (u.events ++ y.events).toFinset := by
    unfold b
    rw [paid_stitch hn, strikes_append hn]
    have := t.calm a
    have := r.charge a
    omega
  refine ⟨_, report_gain h₂ h hcost R, ?_⟩
  intro a O D g hu
  let z := flags (report e (u.events ++ y.events).toFinset b r.out h₂) a
  have hz : ∀ j ∈ u.events ++ y.events, z j = (stitch u.events t.marks r.marks j).run a :=
    fun _ hj => report_on h₂ h (List.mem_toFinset.mpr hj) a
  refine observe_step hc hr hl hk t (stitch_left hz) ?_ hu
  intro U Y hh x o hx ho
  change Populated (serial (serial ((R.panel e).net.path a) ((P.grow y).path a)) Y) x at hx
  let ht := ((r.fits a z (stitch_right hn hz)).val.compose hh).restrict (grouping_serial _)
  exact panel (e := e) ht hd (report_allowance h₂ a)
    (hx.mono (serial_reassociate _ _ _)) ho

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
