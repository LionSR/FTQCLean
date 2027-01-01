/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Wait

/-!
# Three candidates and a first-success selector

Generate all forty-five child states and all three candidate records
at a fixed fault draw. Apply noisy memory while the children wait.
A storage erasure rejects its candidate. Selection uses a zero patch
on three erasures. A sufficient event for failure depends on external
faults only, even when a particular candidate rejects at random.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


open SurfaceDelivery

variable {m : ℕ}

abbrev Retry := Fin 3

noncomputable def first (s : Retry → Option (Patch m)) : Patch m :=
  (s 0).getD ((s 1).getD ((s 2).getD (resetZero m)))

theorem first_mem {s : Retry → Option (Patch m)} (h : ∃ i, s i ≠ none) :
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

def Three (E : QRM15Point → Prop) : Prop :=
  ∃ S ∈ (univ : Finset QRM15Point).powersetCard 3, ∀ i ∈ S, E i

/-- Either a candidate can corrupt an accepted state, or every
candidate has some cause for rejection. -/
def Unsafe (B : Retry → Prop) (E : Retry → QRM15Point → Prop) : Prop :=
  (∃ c, B c ∨ Three (E c)) ∨ (∀ c, B c ∨ ∃ i, E c i)

noncomputable def attempt (D : Addr → Device m) (C : QRM15Point → Draw (Patch m)) :
    Draw (Option (Patch m)) := (Draw.all (Hold.prepare D C)).bind (Hold.check D)

noncomputable def retry (D : Retry → Addr → Device m) (C : Retry → QRM15Point → Draw (Patch m)) :
    Draw (Patch m) := (Draw.all fun c => attempt (D c) (C c)).map first

theorem attempt_safe {D : Addr → Device m} (ok : ∀ j, ¬ (D j).Bad)
    {C : QRM15Point → Draw (Patch m)} {E : QRM15Point → Prop} (few : ¬ Three E)
    (child : ∀ i, ¬ E i → (C i).Ensures Patch.Perfect) :
    (attempt D C).Ensures Safe := by
  classical
  have sound (i : QRM15Point) : (C i).Ensures (fun p => ¬ E i → p.Perfect) :=
    fun t ht hi => child i hi t ht
  have ready (i : QRM15Point) := Hold.prepare_good (C := C) ok i (sound i)
  refine (Draw.ensures_all (P := fun i s =>
    s ≠ none ∧ (¬ E i → (s.getD (resetZero m)).Perfect)) ready).bind ?_
  intro p hp
  rw [Hold.check_all D (fun i => (hp i).1)]
  exact candidate_safe ok (card_bad_le E few) fun u hu =>
    (hp u).2 (fun he => hu (mem_filter.mpr ⟨mem_univ u, he⟩))

theorem attempt_present {D : Addr → Device m} (ok : ∀ j, ¬ (D j).Bad)
    {C : QRM15Point → Draw (Patch m)} (child : ∀ i, (C i).Ensures Patch.Perfect) :
    (attempt D C).Ensures (fun s => s ≠ none) := by
  have ready (i : QRM15Point) := Hold.prepare_good (C := C) (P := True) ok i
    ((child i).mono fun _ e _ => e)
  refine (Draw.ensures_all (P := fun _ s =>
    s ≠ none ∧ (True → (s.getD (resetZero m)).Perfect)) ready).bind ?_
  intro p hp
  rw [Hold.check_all D (fun i => (hp i).1)]
  exact candidate_accepts ok fun i => (hp i).2 trivial

theorem retry_perfect {D : Retry → Addr → Device m} {C : Retry → QRM15Point → Draw (Patch m)}
    {E : Retry → QRM15Point → Prop}
    (ok : ¬ Unsafe (fun c => ∃ j, (D c j).Bad) E)
    (child : ∀ c i, ¬ E c i → (C c i).Ensures Patch.Perfect) :
    (retry D C).Ensures Patch.Perfect := by
  have h := not_or.mp ok
  have internal (c : Retry) (j : Addr) : ¬ (D c j).Bad :=
    fun hb => h.1 ⟨c, Or.inl ⟨j, hb⟩⟩
  have safe (c : Retry) : (attempt (D c) (C c)).Ensures Safe :=
    attempt_safe (internal c) (fun ht => h.1 ⟨c, Or.inr ht⟩) (child c)
  obtain ⟨c, hc⟩ := not_forall.mp h.2
  have present := attempt_present (D := D c) (C := C c) (internal c)
    (fun i => child c i (fun he => hc (Or.inr ⟨i, he⟩)))
  have each (j : Retry) :
      (attempt (D j) (C j)).Ensures (fun s => Safe s ∧ (j = c → s ≠ none)) := by
    intro t ht
    refine ⟨safe j t ht, ?_⟩
    rintro rfl
    exact present _ ht
  refine (Draw.ensures_all (P := fun j s => Safe s ∧ (j = c → s ≠ none)) each).map ?_
  intro s hs
  obtain ⟨i, hi⟩ := first_mem (s := s) ⟨c, (hs c).2 rfl⟩
  exact (hs i).1 _ hi

end LatticeSurgery.Seam.Parallel.Register.Factory
