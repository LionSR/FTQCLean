/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.RingSlow
import FTQCLean.FT.LocalDecoder.Lake.InfProb

/-!
# The window event on the ring

The ring analogue of `LakeInf.not_decoded_of_window`: on the ring `ℤ_N`, with at least two
windows' worth of edges, a window holding the coarsened pattern, empty zones and a background
decoded alone by time `T` keeps the decoder busy for `t` steps.
-/

open Finset LakeInf

namespace LakeRing

variable {n : ℕ}

/-- Line separation turns into periodic separation when `X` is at least `r` from both ends of the
ring and `Y` lies in `[0, L)`. -/
theorem perFar_of_far {L : ℤ} (hL : 0 < L) {X Y : Finset ℤ} {r : ℤ} (hY : InRange L Y)
    (hX : ∀ e ∈ X, r ≤ e + 1 ∧ e + r ≤ L) (h : ∀ e ∈ X, ∀ f ∈ Y, r ≤ |e - f|) : PerFar L X Y r := by
  intro e he f hf
  by_cases hff : f = f % L
  · exact h e he f (hff ▸ hf)
  · have h1 := le_abs_sub_emod hL hff
    have h2 := hY _ hf
    have h3 := hX e he
    rcases abs_cases (f - f % L) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      rcases abs_cases (e - f) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith

/-- **The window event implies that the decoder on the ring is not finished.** -/
theorem not_decoded_of_window (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D T i : ℕ} {s : ℤ} (hN : (i + 1) * width n l R B ≤ N) (hN2 : 2 * width n l R B ≤ N)
    {Φ : Finset (Fin N)}
    (hS : toLoc N (patt n K l R B i) ⊆ Φ) (hZ : Disjoint (toLoc N (zone n K l R B D i)) Φ)
    (hsl : ∀ t < T, HasPartner (LakeInf.step^[t] (bg n K l R B i Φ)) s)
    (hdec : LakeInf.anyons (LakeInf.step^[T] (bg n K l R B i Φ)) = ∅) (hTK : T ≤ tau n K)
    (hs0 : 0 ≤ s) (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D + 1) (hD2 : s + 2 * T + 3 ≤ D + 1)
    (hB : s + 2 * T + 3 ≤ B + 1) (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) :
    anyons N ((step N)^[t] (emb Φ)) ≠ ∅ := by
  have hwl := wl_nonneg (n := n) (l := l) (R := R) (B := B) (i := i)
  have hwr := wr_le (n := n) hN
  have hpb := fun {e : ℤ} (he : e ∈ patt n K l R B i) => patt_bounds hn hK hKl.le he
  have hNpos : (0 : ℤ) < N := by
    have : 0 < width n l R B := by unfold width; positivity
    have : (0 : ℤ) < width n l R B := by exact_mod_cast this
    have : (2 * width n l R B : ℤ) ≤ N := by exact_mod_cast hN2
    linarith
  have hWdef : (width n l R B : ℤ) = 2 * (R + B) + 3 * (n : ℤ) ^ l := by
    unfold width; push_cast; ring
  have hwrl : wr n l R B i = wl n l R B i + width n l R B := by
    unfold wr wl; push_cast; ring
  have hN2' : 2 * (width n l R B : ℤ) ≤ N := by exact_mod_cast hN2
  have hlK : (n : ℤ) ^ K ≤ (n : ℤ) ^ l :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) hKl.le
  have hnK0 : (0 : ℤ) ≤ (n : ℤ) ^ K := by positivity
  have hzone : ∀ e ∈ emb Φ, e ∉ zone n K l R B D i := by
    intro e he hz
    obtain ⟨x, hx, rfl⟩ := mem_emb.1 he
    exact disjoint_left.1 hZ (mem_toLoc.2 hz) hx
  have hemb : InRange N (emb Φ) := by
    intro e he
    obtain ⟨x, -, rfl⟩ := mem_emb.1 he
    exact ⟨by positivity, by exact_mod_cast x.isLt⟩
  have hsplit : emb Φ = patt n K l R B i ∪ bg n K l R B i Φ ∪ outside n l R B i Φ := by
    ext e
    simp only [mem_union, bg, outside, mem_filter]
    constructor
    · intro he
      by_cases hw : wl n l R B i ≤ e ∧ e < wr n l R B i
      · by_cases hp : e ∈ patt n K l R B i
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr ⟨he, hw.1, hw.2, hp⟩)
      · exact Or.inr ⟨he, hw⟩
    · rintro ((hp | ⟨he, -⟩) | ⟨he, -⟩)
      · obtain ⟨h1, h2⟩ := hpb hp
        obtain ⟨x, hx⟩ := exists_fin (N := N) (e := e) (by omega) (by omega)
        exact mem_emb.2 ⟨x, hS (mem_toLoc.2 (hx ▸ hp)), hx⟩
      · exact he
      · exact he
  -- the background avoids the buffers
  have hbgb : ∀ e ∈ bg n K l R B i Φ, wl n l R B i + B ≤ e ∧ e + B < wr n l R B i := by
    intro e he
    simp only [bg, mem_filter] at he
    have hnz := hzone e he.1
    simp only [zone, mem_filter, mem_Ico, not_and, not_or] at hnz
    have hnz' := hnz ⟨he.2.1, he.2.2.1⟩ he.2.2.2
    constructor <;> omega
  have hPG : FarApart (patt n K l R B i) (bg n K l R B i Φ) (D + 1) := by
    intro e he f hf
    simp only [bg, mem_filter] at hf
    by_contra hc
    push Not at hc
    apply hzone f hf.1
    simp only [zone, mem_filter, mem_Ico]
    refine ⟨⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2, Or.inl ⟨e, he, ?_⟩⟩
    rw [abs_sub_comm]; omega
  have houtR : InRange N (outside n l R B i Φ) := fun e he =>
    hemb e (mem_filter.1 he).1
  have hGO : PerFar N (bg n K l R B i Φ) (outside n l R B i Φ) (B + 1) := by
    refine perFar_of_far hNpos houtR (fun e he => ?_) (fun e he f hf => ?_)
    · have := hbgb e he; constructor <;> omega
    · simp only [outside, mem_filter] at hf
      have := hbgb e he
      rcases abs_cases (e - f) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  have hPO : PerFar N (patt n K l R B i) (outside n l R B i Φ) (R + B) := by
    refine perFar_of_far hNpos houtR (fun e he => ?_) (fun e he f hf => ?_)
    · have := hpb he; constructor <;> omega
    · simp only [outside, mem_filter] at hf
      obtain ⟨h1, h2⟩ := hpb he
      rcases abs_cases (e - f) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
  have hpatt : patt n K l R B i = shift (off n l R B i) (coarse n K l) := rfl
  have hoff : off n l R B i = wl n l R B i + R + B + (n : ℤ) ^ l := by
    unfold off wl; push_cast; ring
  have hcs : ∀ e ∈ coarse n K l, -(n : ℤ) ^ l ≤ e ∧ e < 2 * (n : ℤ) ^ l :=
    fun e he => coarse_subset hn hK hKl.le he
  rw [hsplit, hpatt]
  rw [hpatt] at hPG hPO
  have hTB : (T : ℤ) + 1 ≤ B := by linarith
  refine slow hn hK hKl hNpos (off n l R B i) houtR hTK hPG hPO hGO hsl hdec hs0 hD1 hD2 hB hR
    (a := wl n l R B i + B) (b := wr n l R B i - B) (fun x hx => ?_) (by linarith)
    (by linarith) (by
      have := two_mul_AC_le (show 4 ≤ n by omega) K hK
      have h2 : 4 * T ≤ n ^ K := by unfold tau at hTK; omega
      have h2' : 4 * (T : ℤ) ≤ (n : ℤ) ^ K := by exact_mod_cast h2
      nlinarith)
    (by nlinarith) (a₂ := wl n l R B i + R + B) (b₂ := wl n l R B i + R + B + 3 * (n : ℤ) ^ l)
    (fun x hx => ?_) (by nlinarith) (by nlinarith) (by nlinarith) ht
  · rcases mem_union.1 hx with hx | hx
    · rw [← hpatt] at hx
      have := hpb hx; constructor <;> omega
    · have := hbgb x hx; constructor <;> omega
  · rw [mem_shift] at hx
    have := hcs _ hx
    rw [hoff] at this
    constructor <;> linarith [this.1, this.2]

end LakeRing
