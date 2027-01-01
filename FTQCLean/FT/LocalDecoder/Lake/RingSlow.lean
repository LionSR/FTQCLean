/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.RingDecouple
import FTQCLean.FT.LocalDecoder.Lake.InfWindow

/-!
# The pattern is slow on the ring, with background

The ring analogue of `LakeInf.slow_with_background_shift`. A shifted coarsened pattern, a background
that clears within time `T`, and an arbitrary rest of the ring, suitably separated: the decoder on
`ℤ_L` has not removed all anyons after `t` steps whenever `4 t + 2 n^K + 8 ≤ n^l`.
-/

open Finset LakeInf

namespace LakeRing

variable {n : ℕ} {L : ℤ}

/-- **The coarsened pattern on the line, during its slow period**: it keeps anyons, and every anyon
has another within `n^l`. -/
theorem coarse_facts (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l) {t : ℕ}
    (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) :
    HasPartner (LakeInf.step^[t] (coarse n K l)) ((n : ℤ) ^ l) ∧
      LakeInf.anyons (LakeInf.step^[t] (coarse n K l)) ≠ ∅ := by
  constructor
  · have hAK := A_mono (n := n) hKl.le
    by_cases hts : t < A n l - A n K
    · exact hasPartner_coarse hn hK l hKl.le le_rfl t hts
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + (A n l - A n K) := ⟨t - (A n l - A n K), by omega⟩
      have hACl := two_mul_AC_le (show 4 ≤ n by omega) l (by omega)
      have hACl' : 2 * ((A n l : ℤ) + C n l + 1) ≤ (n : ℤ) ^ l := by exact_mod_cast hACl
      have hu : 4 * (u : ℤ) ≤ (n : ℤ) ^ l := by
        have : 4 * u ≤ n ^ l := by omega
        exact_mod_cast this
      rw [Function.iterate_add_apply, iter_coarse_last hn hK hKl.le,
        iter_single u (by linarith)]
      refine Runs.hasPartner ⟨fun _ _ => by linarith, fun m hm => by omega⟩ fun _ _ => ?_
      have : (0 : ℤ) ≤ A n l := by positivity
      have : (0 : ℤ) ≤ C n l := by positivity
      linarith
  · have h := slow_with_background hn hK hKl (G := ∅) (O := ∅) (T := 0) (s := 0)
      (D := (n : ℤ) ^ l + 3) (R := 4 * (n : ℤ) ^ l + 3) (B := 3) (Nat.zero_le _)
      (fun _ _ _ hf => absurd hf (by simp)) (fun _ _ _ hf => absurd hf (by simp))
      (fun _ _ _ hf => absurd hf (by simp)) (fun _ h => absurd h (by omega))
      (by simp [LakeInf.anyons]) le_rfl
      (by have : (n : ℤ) ^ K ≤ (n : ℤ) ^ l :=
            pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hKl.le
          push_cast; linarith)
      (by push_cast; have : (0 : ℤ) ≤ (n : ℤ) ^ l := by positivity
          linarith) (by simp) (by simp) ht
    simpa using h

/-- A line anyon of a part `X` of a ring configuration is a ring anyon, if the rest avoids the two
edges next to it. -/
theorem mem_anyons_of_line {X Y : Finset ℤ} {x : ℤ} (hx : x ∈ LakeInf.anyons X) (h1 : 1 ≤ x)
    (h2 : x < L) (hy1 : x - 1 ∉ Y) (hy2 : x ∉ Y) : x ∈ anyons L (X ∪ Y) := by
  rw [mem_anyons, emod_of_mem (by omega) (by omega)]
  rw [LakeInf.mem_anyons] at hx
  refine ⟨⟨by omega, h2⟩, ?_⟩
  simpa [mem_union, hy1, hy2] using hx

theorem perNear_trans {O O1 : Finset ℤ} {a b : ℤ} (h1 : ∀ z ∈ O1, PerNear L O a z) {y : ℤ}
    (hy : PerNear L O1 b y) : PerNear L O (a + b) y := by
  obtain ⟨g, hg, hyg⟩ := hy
  obtain ⟨g', hg', hgg'⟩ := perNear_emod (h1 _ hg)
  refine ⟨g', hg', ?_⟩
  rw [abs_le] at hyg hgg' ⊢
  constructor <;> linarith [hyg.1, hyg.2, hgg'.1, hgg'.2]


/-- **The pattern is slow on the ring, with background.** -/
theorem slow (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l) (hL : 0 < L) (o : ℤ)
    {G O : Finset ℤ} (hO : InRange L O) {T : ℕ} {s D R B : ℤ} (hTK : T ≤ tau n K)
    (hPG : FarApart (shift o (coarse n K l)) G D) (hPO : PerFar L (shift o (coarse n K l)) O R)
    (hGO : PerFar L G O B) (hsl : ∀ t < T, HasPartner (LakeInf.step^[t] G) s)
    (hdec : LakeInf.anyons (LakeInf.step^[T] G) = ∅) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D) (hD2 : s + 2 * T + 3 ≤ D) (hB : s + 2 * T + 3 ≤ B)
    (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R) {a b : ℤ}
    (hab : ∀ x ∈ shift o (coarse n K l) ∪ G, a ≤ x ∧ x < b) (ha : (T : ℤ) + 1 ≤ a)
    (hb : b + T + 1 ≤ L) (hC : (n : ℤ) ^ K + 2 * T + 3 ≤ L - (b - a))
    (hsW : s + 2 * T + 3 ≤ L - (b - a)) {a₂ b₂ : ℤ}
    (hab₂ : ∀ x ∈ shift o (coarse n K l), a₂ ≤ x ∧ x < b₂) (ha₂ : (n : ℤ) ^ l + 1 ≤ a₂)
    (hb₂ : b₂ + (n : ℤ) ^ l + 1 ≤ L) (hW : 3 * (n : ℤ) ^ l + 3 ≤ L - (b₂ - a₂))
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) :
    anyons L ((step L)^[t] (shift o (coarse n K l) ∪ G ∪ O)) ≠ ∅ := by
  set P := shift o (coarse n K l) with hPdef
  have hlK : (n : ℤ) ^ K ≤ (n : ℤ) ^ l :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hKl.le
  have hnK0 : (0 : ℤ) ≤ (n : ℤ) ^ K := by positivity
  have hTn : 4 * (T : ℤ) ≤ (n : ℤ) ^ K := by
    have h1 := two_mul_AC_le (show 4 ≤ n by omega) K hK
    have h2 : 4 * T ≤ n ^ K := by unfold tau at hTK; omega
    exact_mod_cast h2
  have htn : 4 * (t : ℤ) + 2 * (n : ℤ) ^ K + 8 ≤ (n : ℤ) ^ l := by exact_mod_cast ht
  have hiter : ∀ u, LakeInf.step^[u] P = shift o (LakeInf.step^[u] (coarse n K l)) :=
    fun u => iterate_shift o _ u
  have hρ1 : ∀ u < T, HasPartner (LakeInf.step^[u] P) ((n : ℤ) ^ K) := by
    intro u hu
    rw [hiter, hasPartner_shift]
    have := hasPartner_phase hn hK le_rfl hKl (s := u) (by omega)
    rwa [Nat.sub_self, add_zero] at this
  have hnearP : ∀ u : ℕ, ∀ e ∈ LakeInf.step^[u] P, a₂ - u ≤ e ∧ e < b₂ + u := by
    intro u e he
    obtain ⟨g, hg, hge⟩ := near_of_mem_iterate u he
    have := hab₂ g hg
    rw [abs_le] at hge; constructor <;> linarith [hge.1, hge.2]
  have hfarPO : ∀ u : ℕ, ∀ e ∈ LakeInf.step^[u] P, ∀ y, PerNear L O u y → R - 2 * u ≤ |e - y| := by
    intro u e he y ⟨g, hg, hyg⟩
    obtain ⟨p, hp, hep⟩ := near_of_mem_iterate u he
    have := hPO p hp g hg
    rw [abs_le] at hep hyg
    rcases abs_cases (p - g) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (e - y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  -- the conclusion from a decomposition at time `t`
  have finish : ∀ Y : Finset ℤ, (∀ e ∈ LakeInf.step^[t] P, ∀ y ∈ Y, 3 ≤ |e - y|) →
      anyons L (LakeInf.step^[t] P ∪ Y) ≠ ∅ := by
    intro Y hY h0
    have hne : LakeInf.anyons (LakeInf.step^[t] P) ≠ ∅ := by
      rw [hiter]; intro h; exact (coarse_facts hn hK hKl ht).2 (anyons_shift_eq_empty.1 h)
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
    have hb' := hnearP t
    have key : ∀ g ∈ LakeInf.step^[t] P, |x - g| ≤ 1 → x - 1 ∉ Y ∧ x ∉ Y ∧ 1 ≤ x ∧ x < L := by
      intro g hg hxg
      have := hb' g hg
      rw [abs_le] at hxg
      refine ⟨fun hy => ?_, fun hy => ?_, by linarith [hxg.1], by linarith [hxg.2]⟩
      · have := hY g hg _ hy
        rcases abs_cases (g - (x - 1)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hxg.1, hxg.2]
      · have := hY g hg _ hy
        rcases abs_cases (g - x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hxg.1, hxg.2]
    obtain ⟨h1, h2, h3, h4⟩ : x - 1 ∉ Y ∧ x ∉ Y ∧ 1 ≤ x ∧ x < L := by
      rcases near_of_mem_anyons hx with hg | hg
      · exact key _ hg (by rw [abs_le]; constructor <;> linarith)
      · exact key _ hg (by simp)
    have := mem_anyons_of_line hx h3 h4 h1 h2
    rw [h0] at this
    simp at this
  -- phase 1
  have ph1 := three_parts hL hO hab hPG hPO hGO hρ1 hsl ⟨hD1, hD2⟩ (by linarith) hB
    ⟨hC, hsW⟩ ha hb hnK0 hs0
  by_cases htT : t ≤ T
  · obtain ⟨O', hE, -, hOn⟩ := ph1 t htT
    rw [hE, union_assoc]
    apply finish
    intro e he y hy
    rcases mem_union.1 hy with hy | hy
    · have := far_of_near hPG (fun e he => near_of_mem_iterate t he)
        (fun e he => near_of_mem_iterate t he) e he y hy
      linarith
    · have := hfarPO t e he y (hOn y hy)
      linarith
  -- phase 2
  obtain ⟨O1, hE1, hO1in, hO1n⟩ := ph1 T le_rfl
  have hGT : LakeInf.step^[T] G = ∅ := eq_empty_of_anyons_eq_empty hdec
  rw [hGT, union_empty] at hE1
  set P' := LakeInf.step^[T] P
  obtain ⟨T2, rfl⟩ : ∃ T2, t = T2 + T := ⟨t - T, by omega⟩
  have hP'O1 : PerFar L P' O1 (R - 2 * T) := by
    intro e he f hf
    have := hfarPO T e he f (perNear_emod (hO1n _ hf))
    linarith
  have hρ2 : ∀ u < T2, HasPartner (LakeInf.step^[u] P') ((n : ℤ) ^ l) := by
    intro u hu
    rw [← Function.iterate_add_apply, hiter, hasPartner_shift]
    exact (coarse_facts hn hK hKl (t := u + T) (by omega)).1
  have hs2 : ∀ u < T2, HasPartner (LakeInf.step^[u] (∅ : Finset ℤ)) 0 := by
    intro u _ x hx
    rw [iterate_step_empty] at hx
    simp [LakeInf.anyons] at hx
  have hT2 : (T2 : ℤ) + T = ((T2 + T : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨O2, hE2, -, hO2n⟩ := three_parts hL hO1in (P := P') (G := ∅) (a := a₂ - T)
    (b := b₂ + T)
    (T := T2) (ρ := (n : ℤ) ^ l) (s := 0) (D := (n : ℤ) ^ l + 2 * T2 + 3) (R := R - 2 * T)
    (B := 2 * T2 + 3)
    (fun x hx => by
      rw [union_empty] at hx
      have := hnearP T x hx; constructor <;> linarith)
    (fun _ _ _ hf => absurd hf (by simp)) hP'O1 (fun _ hf => absurd hf (by simp)) hρ2 hs2
    ⟨le_rfl, by linarith⟩ (by push_cast at htn ⊢; linarith) (by linarith)
    ⟨by push_cast at htn ⊢; linarith, by push_cast at htn ⊢; linarith⟩
    (by push_cast at htn ⊢; linarith) (by push_cast at htn ⊢; linarith) (by positivity) le_rfl
    T2 le_rfl
  rw [union_empty, iterate_step_empty, union_empty,
    show LakeInf.step^[T2] P' = LakeInf.step^[T2 + T] P from
      (Function.iterate_add_apply _ _ _ _).symm] at hE2
  rw [Function.iterate_add_apply, hE1, hE2]
  apply finish
  intro e he y hy
  have hy' := perNear_trans hO1n (hO2n y hy)
  have := hfarPO (T2 + T) e he y (by rw [← hT2, add_comm]; exact hy')
  push_cast at this htn
  linarith

end LakeRing
