/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfProb

/-!
# On the line, the decoder with instantaneous messages always finishes

For `LakeInf.step` (Lake, arXiv:2506.03266v4, Def. 3.1 at `v = ∞`, on `ℤ`) every finite error set
is decoded. The leftmost anyon has no anyon on its left, so it moves right and the leftmost error
edge is flipped away. So if the errors lie in `[a, b]`, after one step they lie in `[a + 1, b]`
(`LakeInf.step_subset_Icc`), and after `b - a + 1` steps there are none.

This is what makes `LakeInf.mean_time_ge` and `LakeInf.exists_log_rpow_le_mean_time` non-vacuous:
the first decoding time exists for every error set (`LakeInf.exists_iterate_eq_empty`). On a ring
of even length this fails (see `LakeRing.exists_log_rpow_le_mean_time_cap`).
-/

open Finset

namespace LakeInf

theorem ge_of_mem_anyons {E : Finset ℤ} {a : ℤ} (hE : ∀ e ∈ E, a ≤ e) {x : ℤ}
    (hx : x ∈ anyons E) : a ≤ x := by
  rw [mem_anyons] at hx
  by_contra h
  push Not at h
  have h1 : x - 1 ∉ E := fun hm => by have := hE _ hm; omega
  have h2 : x ∉ E := fun hm => by have := hE _ hm; omega
  simp [h1, h2] at hx

theorem le_of_mem_anyons {E : Finset ℤ} {b : ℤ} (hE : ∀ e ∈ E, e ≤ b) {x : ℤ}
    (hx : x ∈ anyons E) : x ≤ b + 1 := by
  rw [mem_anyons] at hx
  by_contra h
  push Not at h
  have h1 : x - 1 ∉ E := fun hm => by have := hE _ hm; omega
  have h2 : x ∉ E := fun hm => by have := hE _ hm; omega
  simp [h1, h2] at hx

/-- **One step moves the left end of the errors right.** -/
theorem step_subset_Icc {E : Finset ℤ} {a b : ℤ} (hE : E ⊆ Icc a b) :
    step E ⊆ Icc (a + 1) b := by
  have hlo : ∀ e ∈ E, a ≤ e := fun e he => (mem_Icc.1 (hE he)).1
  have hhi : ∀ e ∈ E, e ≤ b := fun e he => (mem_Icc.1 (hE he)).2
  intro e he
  rw [mem_step] at he
  rw [mem_Icc]
  by_cases heE : e ∈ E
  · have hnf : e ∉ flips E := he.1 heE
    refine ⟨?_, hhi e heE⟩
    by_contra hlt
    have hea : e = a := by have := hlo e heE; omega
    subst hea
    apply hnf
    rw [mem_flips]
    left
    have ha : e ∈ anyons E := by
      rw [mem_anyons]
      have : e - 1 ∉ E := fun hm => by have := hlo _ hm; omega
      simp [this, heE]
    refine ⟨ha, ?_⟩
    -- the rightmost error gives an anyon on the right
    obtain ⟨M, hM, hmax⟩ := E.exists_max_image id ⟨e, heE⟩
    have hMa : M + 1 ∈ anyons E := by
      rw [mem_anyons]
      have : M + 1 ∉ E := fun hm => by have := hmax _ hm; simp at this
      simp [this, hM]
    refine ⟨M + 1, hMa, by have := hmax e heE; simp at this; omega, fun z hz hze => ?_⟩
    have := ge_of_mem_anyons hlo hz
    omega
  · have hf : e ∈ flips E := by
      by_contra h; exact heE (he.2 h)
    rw [mem_flips] at hf
    rcases hf with ⟨ha, ⟨y, hy, hey, -⟩⟩ | ⟨ha, ⟨z, hz, hze, -⟩⟩
    · have h1 := ge_of_mem_anyons hlo ha
      have h2 := le_of_mem_anyons hhi hy
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hea : e = a := by omega
      subst hea
      rw [mem_anyons] at ha
      have : e - 1 ∉ E := fun hm => by have := hlo _ hm; omega
      simp [this, heE] at ha
    · have h1 := ge_of_mem_anyons hlo hz
      have h2 := le_of_mem_anyons hhi ha
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hza : z = e := by omega
      subst hza
      rw [mem_anyons] at hz
      have : z - 1 ∉ E := fun hm => by have := hlo _ hm; omega
      simp [this, heE] at hz

theorem iterate_subset_Icc {E : Finset ℤ} {a b : ℤ} (hE : E ⊆ Icc a b) :
    ∀ k : ℕ, step^[k] E ⊆ Icc (a + k) b
  | 0 => by simpa using hE
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have := step_subset_Icc (iterate_subset_Icc hE k)
    push_cast
    rwa [add_assoc] at this

/-- **Every finite error set is decoded on the line**, within `b - a + 1` steps if the errors lie
in `[a, b]`. -/
theorem iterate_eq_empty {E : Finset ℤ} {a b : ℤ} (hE : E ⊆ Icc a b) {k : ℕ}
    (hk : b - a + 1 ≤ k) : step^[k] E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have := mem_Icc.1 (iterate_subset_Icc hE k he)
  omega

theorem exists_iterate_eq_empty (E : Finset ℤ) : ∃ t, anyons (step^[t] E) = ∅ := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ e ∈ E, a ≤ e := ⟨-(∑ e ∈ E, |e|), fun e he => by
    have h1 : |e| ≤ ∑ e ∈ E, |e| := single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he
    have := neg_abs_le e; linarith⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ e ∈ E, e ≤ b := ⟨∑ e ∈ E, |e|, fun e he => by
    have h1 : |e| ≤ ∑ e ∈ E, |e| := single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he
    have := le_abs_self e; linarith⟩
  refine ⟨(b - a + 1).toNat, ?_⟩
  rw [iterate_eq_empty (a := a) (b := b) (fun e he => mem_Icc.2 ⟨ha e he, hb e he⟩)
    (by omega)]
  simp [anyons]

/-- **Valid stopping times exist**: the first decoding time of each error set of `Fin N`. So the
hypothesis on `τ` in `LakeInf.mean_time_ge` and `LakeInf.exists_log_rpow_le_mean_time` can be
met. -/
theorem exists_decoding_time (N : ℕ) :
    ∃ τ : Finset (Fin N) → ℕ, ∀ Φ, anyons (step^[τ Φ] (emb Φ)) = ∅ :=
  ⟨fun Φ => Classical.choose (exists_iterate_eq_empty (emb Φ)),
    fun Φ => Classical.choose_spec (exists_iterate_eq_empty (emb Φ))⟩

end LakeInf
