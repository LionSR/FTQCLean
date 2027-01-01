/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Target
import FTQCLean.FT.Surface.Live.Relay.Hold

/-!
# Acceptance, rejection and retry with live patches

The four measured checks alone determine the candidate flag. All
private tapes, including rejection tapes, are weighted by their true
Born mass. There is no storage veto, terminal stabilizer test or
conditioning on successful production.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open SurfaceDelivery

variable {m : ℕ} {R : Type} {D : R → EndDraw m}

/-- A branch delivers only when all four check bits vanish. -/
noncomputable def candidate (s : Panel m) (p : Supplies m) : Draw (Option (Packet m)) :=
  (raw s p).draw (encode m prep) (initial_mass m) fun r =>
    if (raw s p).value r then some (Packet.pack ((raw s p).run (encode m prep) r)) else none

theorem candidate_weight (s : Panel m) (p : Supplies m) (r : (candidate s p).Tape) :
    (candidate s p).weight r = mass ((raw s p).run (encode m prep) r) := rfl

theorem candidate_flag (s : Panel m) (p : Supplies m) (r : (candidate s p).Tape) :
    (candidate s p).value r = none ↔ (round s p).value r.1 ≠ 0 := by
  change (if decide ((round s p).value r.1 = 0) then some _ else none) = none ↔ _
  split <;> simp_all

def Sound (D : R → EndDraw m) (s : Option (Packet m)) : Prop :=
  ∀ p, s = some p → Packet.Good D p

section Candidate

variable {s : Panel m} {p : Supplies m} {q : Children m}

theorem candidate_sound (ok : ∀ j, (s j).Valid D) (hp : ∀ u, (p u).Carries D (q u))
    {E : Finset QRM15Point} (h : #E ≤ 2) (clean : ∀ u ∉ E, (q u).Perfect) :
    (candidate s p).Ensures (Sound D) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  obtain ⟨y, f, a, c, bit, hf, ha, he⟩ := raw_branch ok hp r live
  intro v hv
  split at hv
  · next hx =>
    have hz : y = 0 := of_decide_eq_true (bit.symm.trans hx)
    subst y
    obtain ⟨b, hb⟩ := accepted_result h f fun u hu => hf u (clean u hu)
    rw [← Option.some.inj hv]
    exact Packet.good live ha (c := c * (b / invRoot))
      (by rw [he, decoded_phase _ _ hb, Matrix.mulVec_smul, smul_smul])
  · contradiction

theorem candidate_present (ok : ∀ j, (s j).Valid D) (hp : ∀ u, (p u).Carries D (q u))
    (clean : ∀ u, (q u).Perfect) : (candidate s p).Ensures (fun x => x ≠ none) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  obtain ⟨y, f, a, c, bit, hf, _, he⟩ := raw_branch ok hp r live
  have one : f = 1 := funext fun u => hf u (clean u)
  have hz : y = 0 := by
    by_contra no
    apply live
    rw [he, one]
    simp [decodedKet, rejected_result no]
  simp [bit, hz]

end Candidate

/-- Sample all fifteen children, hold each through its reserved
delay, and use the resulting physical packets in the six-patch circuit. -/
noncomputable def attempt (s : Panel m) (C : QRM15Point → Draw (Packet m)) :
    Draw (Option (Packet m)) :=
  (Draw.all (Storage.prepare s C)).bind (candidate s)

section Attempt

variable {s : Panel m} {C : QRM15Point → Draw (Packet m)}

theorem attempt_sound (ok : ∀ j, (s j).Valid D)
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

theorem attempt_present (ok : ∀ j, (s j).Valid D)
    (child : ∀ i, (C i).Ensures (Packet.Good D)) :
    (attempt s C).Ensures (fun x => x ≠ none) := by
  have ready (i : QRM15Point) := Storage.prepare_ready (C := C) (P := True) ok i (fun _ => child i)
  refine (Draw.ensures_all (P := fun _ => Packet.Ready D True) ready).bind ?_
  intro p hp
  choose q hq good using hp
  exact candidate_present ok hq fun i => good i trivial

end Attempt

/-- All three candidates run. The selector does not discard a
rejection and resample. Three rejections deliver the fixed fallback. -/
noncomputable def first (s : Retry → Option (Packet m)) : Packet m :=
  (s 0).getD ((s 1).getD ((s 2).getD (Packet.zero m)))

theorem first_mem {s : Retry → Option (Packet m)} (h : ∃ i, s i ≠ none) :
    ∃ i, s i = some (first s) := by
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

noncomputable def retry (s : Retry → Panel m) (C : Retry → QRM15Point → Draw (Packet m)) :
    Draw (Packet m) := (Draw.all fun c => attempt (s c) (C c)).map first

theorem retry_good {s : Retry → Panel m} {C : Retry → QRM15Point → Draw (Packet m)}
    {B : Retry → Prop} {E : Retry → QRM15Point → Prop} (ok : ¬ Unsafe B E)
    (internal : ∀ c, ¬ B c → ∀ j, (s c j).Valid D)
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
  obtain ⟨i, hi⟩ := first_mem (s := a) ⟨c, (ha c).2 rfl⟩
  exact (ha i).1 _ hi

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
