/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Release

/-!
# Three attempts with a real all-reject fallback

The selector keeps the first accepted packet or uses the preassigned
fallback vector. A retry where all three fail is fully charged. The
guarantee of a good state never relies on the fallback being clean.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet)
open Bell (Single Allowed EndDraw)
open Initialization (Block Square)
variable {R : Type} {m : ℕ} {D : R → EndDraw m}

open SurfaceDelivery
open Relay (Sound FactorsOut)
open Bell (Frame Live)

/-- Sample all fifteen children, hold each through its reserved
delay, and use the resulting physical packets in the six-patch circuit. -/
noncomputable def attempt (s : Panel m) (C : QRM15Point → Draw (Packet m)) :
    Draw (Option (Packet m)) :=
  (Draw.all (Storage.prepare s C)).bind (candidate s)

section Attempt

variable {s : Panel m} {d : Relay.Panel m} {C : QRM15Point → Draw (Packet m)}

theorem attempt_sound (ok : ∀ j, Valid D (s j) (d j))
    {E : QRM15Point → Prop} (few : ¬ Three E)
    (child : ∀ i, ¬ E i → (C i).Ensures (Packet.Good D)) :
    (attempt s C).Ensures (Sound D) := by
  classical
  have ready (i : QRM15Point) := Storage.prepare_ready (C := C) ok i (child i)
  refine (Draw.ensures_all (P := fun i => Packet.Ready D (¬ E i)) ready).bind ?_
  intro p hp
  choose q hq good using hp
  exact candidate_sound ok hq (card_bad_le E few) fun u hu =>
    good u (fun he => hu (mem_filter.mpr ⟨mem_univ u, he⟩))

theorem attempt_present (ok : ∀ j, Valid D (s j) (d j))
    (child : ∀ i, (C i).Ensures (Packet.Good D)) :
    (attempt s C).Ensures (fun x => x ≠ none) := by
  have ready (i : QRM15Point) := Storage.prepare_ready (C := C) (P := True) ok i (fun _ => child i)
  refine (Draw.ensures_all (P := fun _ => Packet.Ready D True) ready).bind ?_
  intro p hp
  choose q hq good using hp
  exact candidate_present ok hq fun i => good i trivial

end Attempt

/-- All three candidates run. The selector does not discard a
rejection and resample. Three rejections deliver a prepared zero. -/
def first (fallback : Packet m) (s : Retry → Option (Packet m)) : Packet m :=
  (s 0).getD ((s 1).getD ((s 2).getD fallback))

theorem first_mem (fallback : Packet m) {s : Retry → Option (Packet m)} (h : ∃ i, s i ≠ none) :
    ∃ i, s i = some (first fallback s) := by
  cases h0 : s 0 with
  | some p => exact ⟨0, by simp [first, h0]⟩
  | none =>
    cases h1 : s 1 with
    | some p => exact ⟨1, by simp [first, h0, h1]⟩
    | none =>
      cases h2 : s 2 with
      | some p => exact ⟨2, by simp [first, h0, h1, h2]⟩
      | none =>
        obtain ⟨i, hi⟩ := h
        fin_cases i <;> contradiction

def fallback (s : Retry → Panel m) :=
  packet ((s 0 Setup.anchor).extra (.inr (.inr true)))

theorem all_rejected (s : Retry → Panel m) :
    first (fallback s) (fun _ => none) = fallback s := rfl

noncomputable def retry (s : Retry → Panel m) (C : Retry → QRM15Point → Draw (Packet m)) :
    Draw (Packet m) := (Draw.all fun c => attempt (s c) (C c)).map (first (fallback s))

theorem retry_good {d : Retry → Relay.Panel m} {s : Retry → Panel m}
    {C : Retry → QRM15Point → Draw (Packet m)}
    {B : Retry → Prop} {E : Retry → QRM15Point → Prop} (ok : ¬ Unsafe B E)
    (internal : ∀ c, ¬ B c → ∀ j, Valid D (s c j) (d c j))
    (child : ∀ c i, ¬ E c i → (C c i).Ensures (Packet.Good D)) :
    (retry s C).Ensures (Packet.Good D) := by
  have h := not_or.mp ok
  have valid (c : Retry) := internal c fun hb => h.1 ⟨c, Or.inl hb⟩
  have safe (c : Retry) : (attempt (s c) (C c)).Ensures (Sound D) :=
    attempt_sound (valid c) (fun ht => h.1 ⟨c, Or.inr ht⟩) (child c)
  obtain ⟨c, hc⟩ := not_forall.mp h.2
  have present := attempt_present (C := C c) (valid c)
    (fun i => child c i (fun he => hc (Or.inr ⟨i, he⟩)))
  have each (j : Retry) :
      (attempt (s j) (C j)).Ensures (fun x => Sound D x ∧ (j = c → x ≠ none)) := by
    intro t ht
    refine ⟨safe j t ht, ?_⟩
    rintro rfl
    exact present _ ht
  refine (Draw.ensures_all (P := fun j x => Sound D x ∧ (j = c → x ≠ none)) each).map ?_
  intro a ha
  obtain ⟨i, hi⟩ := first_mem (fallback s) (s := a) ⟨c, (ha c).2 rfl⟩
  exact (ha i).1 _ hi

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
