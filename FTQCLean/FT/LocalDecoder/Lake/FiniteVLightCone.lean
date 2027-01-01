/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteVZone

/-!
# The light cone of Lake's decoder at finite speed

One step at speed `v` reads errors and messages only within distance `v + 2`. So two states that
agree (errors and both message fields) on `[l, h)` agree after `t` steps on
`[l + t (v + 2), h - t (v + 2))` (`LakeFin.Agree.iterate`).

This holds from arbitrary initial states, so it applies at the start of any phase.
-/

open Finset

namespace LakeFin

open LakeInf

/-- Two states agree on `[l, h)`: errors and both message fields. -/
structure Agree (s s' : St) (l h : ℤ) : Prop where
  E : ∀ e, l ≤ e → e < h → (e ∈ s.E ↔ e ∈ s'.E)
  mp : ∀ r, l ≤ r → r < h → s.mp r = s'.mp r
  mm : ∀ r, l ≤ r → r < h → s.mm r = s'.mm r

theorem Agree.anyons_iff {s s' : St} {l h : ℤ} (hA : Agree s s' l h) {x : ℤ} (h1 : l + 1 ≤ x)
    (h2 : x < h) : (x ∈ anyons s.E ↔ x ∈ anyons s'.E) := by
  have a1 := hA.E x (by omega) h2
  have a2 := hA.E (x - 1) (by omega) (by omega)
  simp only [mem_anyons, ne_eq, decide_eq_decide, a1, a2]

theorem iterate_substepP_agree {A B : Finset ℤ} {m m' : ℤ → ℕ} {L H : ℤ}
    (hAB : ∀ x, L ≤ x → x < H → (x ∈ A ↔ x ∈ B)) (hm : ∀ r, L ≤ r → r < H → m r = m' r)
    (j : ℕ) : ∀ r, L + j ≤ r → r < H →
      (substepP A)^[j] m r = (substepP B)^[j] m' r := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    intro r h1 h2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', substepP_apply,
      substepP_apply, ih (r - 1) (by push_cast at h1; omega) (by omega)]
    simp only [hAB (r - 1) (by push_cast at h1; omega) (by omega)]

theorem iterate_substepM_agree {A B : Finset ℤ} {m m' : ℤ → ℕ} {L H : ℤ}
    (hAB : ∀ x, L ≤ x → x < H → (x ∈ A ↔ x ∈ B)) (hm : ∀ r, L ≤ r → r < H → m r = m' r)
    (j : ℕ) : ∀ r, L ≤ r → r < H - j →
      (substepM A)^[j] m r = (substepM B)^[j] m' r := by
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    intro r h1 h2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', substepM_apply,
      substepM_apply, ih (r + 1) (by omega) (by push_cast at h2; omega)]
    simp only [hAB (r + 1) (by omega) (by push_cast at h2; omega)]

/-- **One step of the light cone.** -/
theorem Agree.next {v : ℕ} {s s' : St} {l h : ℤ} (hA : Agree s s' l h) :
    Agree (LakeFin.stepF v s) (LakeFin.stepF v s') (l + v + 2) (h - v - 2) := by
  have hAn : ∀ x, l + 1 ≤ x → x < h → (x ∈ anyons s.E ↔ x ∈ anyons s'.E) :=
    fun x h1 h2 => hA.anyons_iff h1 h2
  have hP := iterate_substepP_agree (A := anyons s.E) (B := anyons s'.E) (m := s.mp)
    (m' := s'.mp) (L := l + 1) (H := h) hAn (fun r h1 h2 => hA.mp r (by omega) h2) v
  have hM := iterate_substepM_agree (A := anyons s.E) (B := anyons s'.E) (m := s.mm)
    (m' := s'.mm) (L := l + 1) (H := h) hAn (fun r h1 h2 => hA.mm r (by omega) h2) v
  refine ⟨fun e h1 h2 => ?_, fun r h1 h2 => hP r (by omega) (by omega),
    fun r h1 h2 => hM r (by omega) (by omega)⟩
  simp only [LakeFin.stepF, mem_union, mem_sdiff]
  have hf : e ∈ flipsF (anyons s.E) ((substepP (anyons s.E))^[v] s.mp)
        ((substepM (anyons s.E))^[v] s.mm) ↔
      e ∈ flipsF (anyons s'.E) ((substepP (anyons s'.E))^[v] s'.mp)
        ((substepM (anyons s'.E))^[v] s'.mm) := by
    rw [mem_flipsF, mem_flipsF, hAn e (by omega) (by omega),
      hAn (e + 1) (by omega) (by omega)]
    simp only [MoveRF, MoveLF, hP e (by omega) (by omega), hM e (by omega) (by omega),
      hP (e + 1) (by omega) (by omega), hM (e + 1) (by omega) (by omega)]
  rw [hf, hA.E e (by omega) (by omega)]

/-- **The light cone.** Two states agreeing on `[l, h)` agree after `t` steps at speed `v` on
`[l + t (v + 2), h - t (v + 2))`. -/
theorem Agree.iterate {v : ℕ} {s s' : St} {l h : ℤ} (hA : Agree s s' l h) (t : ℕ) :
    Agree ((LakeFin.stepF v)^[t] s) ((LakeFin.stepF v)^[t] s')
      (l + t * (v + 2)) (h - t * (v + 2)) := by
  induction t with
  | zero => simpa using hA
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hn := ih.next (v := v)
    have e1 : ((t + 1 : ℕ) : ℤ) * ((v : ℤ) + 2) = (t : ℤ) * ((v : ℤ) + 2) + v + 2 := by
      push_cast; ring
    rw [e1]
    refine ⟨fun e h1 h2 => hn.E e (by linarith) (by linarith),
      fun r h1 h2 => hn.mp r (by linarith) (by linarith),
      fun r h1 h2 => hn.mm r (by linarith) (by linarith)⟩

end LakeFin
