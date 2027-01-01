/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfShift

/-!
# One window: the shifted coarsened pattern among background noise

The coarsened pattern lies in `[-n^l, 2 n^l)`. Translations preserve `HasPartner` and
`FarApart`, so `slow_with_background` holds for the pattern shifted by any `o`.
-/

open Finset

namespace LakeInf

variable {n : ℕ}

theorem coarse_subset (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K ≤ l) {e : ℤ}
    (he : e ∈ coarse n K l) : -(n : ℤ) ^ l ≤ e ∧ e < 2 * (n : ℤ) ^ l := by
  have hl : 1 ≤ l := hK.trans hKl
  have h := iter_A hn K hK hKl
  have he' : e ∈ step^[A n K] (pat n l) := by rw [h]; exact he
  clear he
  obtain ⟨g, hg, hge⟩ := near_of_mem_iterate _ he'
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hg' := pat_subset (show 2 ≤ n by omega) _ g hg
  have hA := two_mul_AC_le (show 4 ≤ n by omega) K hK
  have hAl := A_mono (n := n) hKl
  have hAl' := two_mul_AC_le (show 4 ≤ n by omega) (l' + 1) hl
  have : (A n K : ℤ) ≤ (n : ℤ) ^ (l' + 1) := by
    have : A n K ≤ n ^ (l' + 1) := by omega
    exact_mod_cast this
  rw [abs_le] at hge
  constructor <;> linarith [hge.1, hge.2, hg'.1, hg'.2]

theorem hasPartner_shift {c ρ : ℤ} {E : Finset ℤ} :
    HasPartner (shift c E) ρ ↔ HasPartner E ρ := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx, hxy⟩ := h (x + c) (mem_anyons_shift.2 (by simpa using hx))
    exact ⟨y - c, mem_anyons_shift.1 hy, by omega, by
      rw [show x - (y - c) = x + c - y by ring]; exact hxy⟩
  · intro h x hx
    obtain ⟨y, hy, hyx, hxy⟩ := h (x - c) (mem_anyons_shift.1 hx)
    exact ⟨y + c, mem_anyons_shift.2 (by simpa using hy), by omega, by
      rw [show x - (y + c) = x - c - y by ring]; exact hxy⟩

theorem farApart_shift {c d : ℤ} {X Y : Finset ℤ} :
    FarApart (shift c X) (shift c Y) d ↔ FarApart X Y d := by
  constructor
  · intro h e he f hf
    have := h (e + c) (mem_shift.2 (by simpa using he)) (f + c) (mem_shift.2 (by simpa using hf))
    rwa [show e + c - (f + c) = e - f by ring] at this
  · intro h e he f hf
    have := h (e - c) (mem_shift.1 he) (f - c) (mem_shift.1 hf)
    rwa [show e - c - (f - c) = e - f by ring] at this

theorem shift_shift (c c' : ℤ) (E : Finset ℤ) : shift c (shift c' E) = shift (c + c') E := by
  ext e; simp only [mem_shift]; rw [show e - c - c' = e - (c + c') by ring]

theorem shift_zero (E : Finset ℤ) : shift 0 E = E := by
  ext e; simp [mem_shift]

/-- **`slow_with_background` for the pattern shifted by `o`.** -/
theorem slow_with_background_shift (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l) (o : ℤ)
    {G O : Finset ℤ} {T : ℕ} {s D R B : ℤ} (hTK : T ≤ tau n K)
    (hPG : FarApart (shift o (coarse n K l)) G D) (hPO : FarApart (shift o (coarse n K l)) O R)
    (hGO : FarApart G O B) (hsl : ∀ t < T, HasPartner (step^[t] G) s)
    (hdec : anyons (step^[T] G) = ∅) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D) (hD2 : s + 2 * T + 3 ≤ D) (hB : s + 2 * T + 3 ≤ B)
    (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) :
    anyons (step^[t] (shift o (coarse n K l) ∪ G ∪ O)) ≠ ∅ := by
  have hG : G = shift o (shift (-o) G) := by rw [shift_shift, add_neg_cancel, shift_zero]
  have hO : O = shift o (shift (-o) O) := by rw [shift_shift, add_neg_cancel, shift_zero]
  rw [hG, hO, ← shift_union, ← shift_union, iterate_shift]
  intro h
  rw [anyons_shift_eq_empty] at h
  refine slow_with_background hn hK hKl hTK ?_ ?_ ?_ (fun t ht => ?_) ?_ hs0 hD1 hD2 hB hR ht h
  · rw [← farApart_shift (c := o), ← hG]; exact hPG
  · rw [← farApart_shift (c := o), ← hO]; exact hPO
  · rw [← farApart_shift (c := o), ← hG, ← hO]; exact hGO
  · rw [← hasPartner_shift (c := o), ← iterate_shift, ← hG]; exact hsl t ht
  · rw [← anyons_shift_eq_empty (c := o), ← iterate_shift, ← hG]; exact hdec

end LakeInf
