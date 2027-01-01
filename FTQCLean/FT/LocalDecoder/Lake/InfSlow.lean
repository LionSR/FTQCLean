/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfCoarse

/-!
# The coarsened pattern stays slow among background noise

The deterministic half of the robustness argument at infinite message speed. The error set is
`coarse n K l ∪ G ∪ O`: the coarsened Gerrymandered pattern, a background `G`, and the rest `O`.
If
* the background stays clear of the pattern (distance `D ≥ n^K + 2T + 3`) and of the rest
  (distance `B`),
* every background anyon has a background partner within `s` up to time `T`, and the background
  alone is decoded at time `T ≤ τ_K`,
* the rest is at distance `R ≥ 4 n^l + 2T + 3` from the pattern,

then the decoder does not finish before time `(n^l - 2 n^K - 8) / 4`.

The probabilistic half, that i.i.d. background noise has these properties with high probability,
is not proved here.
-/

open Finset

namespace LakeInf

variable {n : ℕ}

theorem tau_le_sub {K l : ℕ} (hKl : K < l) : tau n K ≤ A n l - A n K := by
  have h := A_mono (n := n) (show K + 1 ≤ l by omega)
  rw [A_succ] at h
  omega

/-- **The coarsened pattern is slow among separated background noise.** -/
theorem slow_with_background (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {G O : Finset ℤ} {T : ℕ} {s D R B : ℤ} (hTK : T ≤ tau n K)
    (hPG : FarApart (coarse n K l) G D) (hPO : FarApart (coarse n K l) O R)
    (hGO : FarApart G O B) (hsl : ∀ t < T, HasPartner (step^[t] G) s)
    (hdec : anyons (step^[T] G) = ∅) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D) (hD2 : s + 2 * T + 3 ≤ D) (hB : s + 2 * T + 3 ≤ B)
    (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) :
    anyons (step^[t] (coarse n K l ∪ G ∪ O)) ≠ ∅ := by
  set P := coarse n K l
  set ts := A n l - A n K with hts
  have hTts : T ≤ ts := hTK.trans (tau_le_sub hKl)
  have hlK : (n : ℤ) ^ K ≤ (n : ℤ) ^ l :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hKl.le
  have hACl := two_mul_AC_le (show 4 ≤ n by omega) l (by omega)
  have hACK := two_mul_AC_le (show 4 ≤ n by omega) K hK
  have hACl' : 2 * ((A n l : ℤ) + C n l + 1) ≤ (n : ℤ) ^ l := by exact_mod_cast hACl
  have hACK' : 2 * ((A n K : ℤ) + C n K + 1) ≤ (n : ℤ) ^ K := by exact_mod_cast hACK
  have hAK := A_mono (n := n) hKl.le
  -- phase 1: up to time `T`
  have hρ1 : ∀ t < T, HasPartner (step^[t] P) ((n : ℤ) ^ K) := by
    intro t ht
    have := hasPartner_phase hn hK le_rfl hKl (s := t) (by omega)
    rwa [Nat.sub_self, add_zero] at this
  have hn0 : (0 : ℤ) ≤ (n : ℤ) ^ l := by positivity
  obtain ⟨O1, hE1, hO1⟩ := three_parts hPG hPO hGO hρ1 hsl ⟨hD1, hD2⟩ (by linarith) hB
    (by positivity) hs0 T le_rfl
  rw [eq_empty_of_anyons_eq_empty hdec, union_empty] at hE1
  -- phase 2: from `T` to the last merge
  set P' := step^[T] P
  have hP'near : ∀ e ∈ P', ∃ g ∈ P, |e - g| ≤ T := fun e he => near_of_mem_iterate T he
  have hP'O1 : FarApart P' O1 (R - T - T) := far_of_near hPO hP'near hO1
  have hρ2 : ∀ t < ts - T, HasPartner (step^[t] P') ((n : ℤ) ^ l) := by
    intro t ht
    rw [show step^[t] P' = step^[t + T] P by rw [Function.iterate_add_apply]]
    exact hasPartner_coarse hn hK l (by omega) le_rfl _ (by omega)
  have hs2 : ∀ t < ts - T, HasPartner (step^[t] (∅ : Finset ℤ)) 0 := by
    intro t _ x hx
    rw [iterate_step_empty] at hx
    simp [anyons] at hx
  have hT2 : (2 * (ts - T : ℕ) : ℤ) ≤ (n : ℤ) ^ l := by
    have : 2 * (ts - T) ≤ n ^ l := by omega
    exact_mod_cast this
  obtain ⟨O2, hE2, hO2⟩ := three_parts (P := P') (G := ∅) (O := O1) (T := ts - T)
    (ρ := (n : ℤ) ^ l) (s := 0) (D := (n : ℤ) ^ l + 2 * (ts - T : ℕ) + 3)
    (B := 2 * (ts - T : ℕ) + 3) (fun _ _ f hf => absurd hf (by simp)) hP'O1
    (fun e he => absurd he (by simp)) hρ2 hs2
    ⟨le_rfl, by linarith [show (0 : ℤ) ≤ (n : ℤ) ^ l by positivity]⟩ (by linarith)
    (by simp) (by positivity) le_rfl (ts - T) le_rfl
  rw [iterate_step_empty, union_empty, ← hE1, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hTts] at hE2
  rw [show step^[ts - T] P' = step^[ts] P by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hTts], iter_coarse_last hn hK hKl.le]
    at hE2
  simp only [union_empty] at hE2
  -- the state at time `ts`
  set E := P ∪ G ∪ O
  set run := runsSet 1 (fun _ => (A n l : ℤ)) (fun _ => (n : ℤ) ^ l - C n l)
  have hrunR : Runs 1 (fun _ => (A n l : ℤ)) (fun _ => (n : ℤ) ^ l - C n l) :=
    ⟨fun _ _ => by linarith, fun m hm => by omega⟩
  have hO2near : ∀ e ∈ O2, ∃ g ∈ O, |e - g| ≤ ts := by
    intro e he
    obtain ⟨g1, hg1, h1⟩ := hO2 e he
    obtain ⟨g, hg, h2⟩ := hO1 g1 hg1
    refine ⟨g, hg, ?_⟩
    rw [abs_le] at h1 h2 ⊢
    have : ((ts - T : ℕ) : ℤ) + T = ts := by push_cast [hTts]; ring
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hrunnear : ∀ e ∈ run, ∃ g ∈ P, |e - g| ≤ ts := by
    intro e he
    have : e ∈ step^[ts] P := by rw [hts, iter_coarse_last hn hK hKl.le]; exact he
    exact near_of_mem_iterate ts this
  have hfarRO : ∀ e ∈ run, ∀ f ∈ O2, R - ts - ts ≤ |e - f| := far_of_near hPO hrunnear hO2near
  have hts2 : (2 * ts : ℤ) ≤ (n : ℤ) ^ l := by
    have : 2 * ts ≤ n ^ l := by omega
    exact_mod_cast this
  have hsep : Sep run O2 := fun e he f hf => by
    have := hfarRO e he f hf
    rcases abs_cases (e - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  -- not decoded before `ts`
  have hA_mem : (A n l : ℤ) ∈ step^[ts] E := by
    rw [hE2]
    exact mem_union_left _ (mem_runsSet.2 ⟨0, one_pos, le_rfl,
      show (A n l : ℤ) < (n : ℤ) ^ l - C n l by linarith⟩)
  by_cases htts : t ≤ ts
  · intro h
    have := iterate_eq_empty_of_le h htts
    rw [this] at hA_mem
    exact absurd hA_mem (by simp)
  -- after `ts`: the middle of the run is far from every anyon
  obtain ⟨u, rfl⟩ : ∃ u, t = u + ts := ⟨t - ts, by omega⟩
  rw [Function.iterate_add_apply]
  have hu : 2 * (u : ℤ) + 2 < (n : ℤ) ^ l - A n l - C n l := by
    have h1 : (4 * (u + ts) + 2 * n ^ K + 8 : ℕ) ≤ n ^ l := ht
    have h2 : (ts : ℤ) = A n l - A n K := by rw [hts, Nat.cast_sub hAK]
    linarith
  apply anyons_iterate_ne_empty_of_far (e := (A n l : ℤ) + u + 1) (t := u) _ _ le_rfl
  · rw [hE2]
    exact mem_union_left _ (mem_runsSet.2 ⟨0, one_pos,
      show (A n l : ℤ) ≤ A n l + u + 1 by linarith,
      show (A n l : ℤ) + u + 1 < (n : ℤ) ^ l - C n l by linarith⟩)
  · intro x hx
    rw [hE2] at hx
    rcases (mem_anyons_union hsep).1 hx with hx | hx
    · obtain ⟨m, hm, h | h⟩ := hrunR.anyons_eq.1 hx
      · left; rw [h]; linarith
      · right; rw [h]; linarith
    · have hm : (A n l : ℤ) + u + 1 ∈ run := mem_runsSet.2 ⟨0, one_pos,
      show (A n l : ℤ) ≤ A n l + u + 1 by linarith,
      show (A n l : ℤ) + u + 1 < (n : ℤ) ^ l - C n l by linarith⟩
      have hfx : ∀ f ∈ O2, |x - f| ≤ 1 → R - ts - ts - 1 ≤ |((A n l : ℤ) + u + 1) - x| := by
        intro f hf hxf
        have := hfarRO _ hm _ hf
        rw [abs_le] at hxf
        rcases abs_cases ((A n l : ℤ) + u + 1 - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases ((A n l : ℤ) + u + 1 - x) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
      have hd : R - ts - ts - 1 ≤ |((A n l : ℤ) + u + 1) - x| := by
        rcases near_of_mem_anyons hx with hf | hf
        · exact hfx _ hf (by rw [abs_le]; constructor <;> linarith)
        · exact hfx _ hf (by simp)
      rcases abs_cases ((A n l : ℤ) + u + 1 - x) with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; linarith
      · right; linarith

end LakeInf
