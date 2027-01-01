/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfProb
import FTQCLean.FT.LocalDecoder.Lake.BackgroundIndep

/-!
# The background bound of a window

The hypothesis `hBG` of `prob_not_decoded` from `background_decoded`: under the forced rates of a
window the background is the independent noise on the window minus the pattern, with rate `0` on
the zone and `p` elsewhere, so `background_decoded` applies after marginalization
(`sum_faultWeight_restrict`).
-/

open Finset

namespace LakeInf

variable {n : ℕ}

/-- The locations of window `i` outside its pattern. -/
def Uw (N n K l R B i : ℕ) : Finset (Fin N) :=
  (univ.filter fun x : Fin N => wl n l R B i ≤ ((x : ℕ) : ℤ) ∧ ((x : ℕ) : ℤ) < wr n l R B i) \
    Sw N n K l R B i

theorem bg_eq_emb {N K l R B i : ℕ} (Φ : Finset (Fin N)) :
    bg n K l R B i Φ = emb (Φ ∩ Uw N n K l R B i) := by
  ext e
  simp only [bg, mem_filter, mem_emb, mem_inter, Uw, mem_sdiff, mem_univ, true_and, Sw,
    mem_toLoc]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2, h3⟩
    exact ⟨x, ⟨hx, ⟨h1, h2⟩, h3⟩, rfl⟩
  · rintro ⟨x, ⟨hx, ⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h1, h2, h3⟩

/-- The embedding of the window locations into `ℤ`. -/
def embU {N : ℕ} (U : Finset (Fin N)) : U ↪ ℤ :=
  ⟨fun x => ((x.val : ℕ) : ℤ), fun _ _ h => Subtype.ext (Fin.ext (Int.ofNat_inj.1 h))⟩

theorem emb_map_subtype {N : ℕ} (U : Finset (Fin N)) (Ψ : Finset U) :
    emb (Ψ.map (Function.Embedding.subtype _)) = Ψ.map (embU U) := by
  ext e
  rw [mem_emb]
  simp only [mem_map, Function.Embedding.coe_subtype, embU]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.val, ⟨y, hy, rfl⟩, rfl⟩

theorem card_Uw_le {N K l R B i : ℕ} : (Uw N n K l R B i).card ≤ width n l R B := by
  classical
  calc (Uw N n K l R B i).card
      ≤ (univ.filter fun x : Fin N => wl n l R B i ≤ ((x : ℕ) : ℤ) ∧
          ((x : ℕ) : ℤ) < wr n l R B i).card := card_le_card sdiff_subset
    _ ≤ (Ico (wl n l R B i) (wr n l R B i)).card := by
        refine card_le_card_of_injOn (fun x => ((x : ℕ) : ℤ)) (fun x hx => ?_) ?_
        · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx
          simp only [coe_Ico, Set.mem_Ico]; exact hx
        · intro a _ b _ h; exact Fin.ext (Int.ofNat_inj.1 h)
    _ = width n l R B := by
        rw [Int.card_Ico]
        unfold wr wl
        push_cast
        rw [show ((i + 1 : ℤ) * width n l R B - i * width n l R B) = width n l R B by ring]
        simp

/-- **The background bound of a window**, from `background_decoded`: with `T = 2 Q^K'` and
partner distance `2T + 1`, the background event fails with probability at most
`W (13 Q p)^(2^(K'+1))`, `W` the width of the window, under the forced rates. -/
theorem hBG_of_background {N K l R B D i Q K' : ℕ} (hQ : 16 ≤ Q) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) [DecidablePred (BGw (N := N) n K l R B (2 * Q ^ K') i
      ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ))] :
    1 - (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) ≤
      ∑ Φ with BGw n K l R B (2 * Q ^ K') i ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) Φ,
        faultWeight (force (fun _ : Fin N => p) (Sw N n K l R B i) (Zw N n K l R B D i)) Φ := by
  classical
  set U := Uw N n K l R B i
  set r := force (fun _ : Fin N => p) (Sw N n K l R B i) (Zw N n K l R B D i)
  have hr0 : ∀ x, 0 ≤ r x := fun x => by simp only [r, force]; split_ifs <;> linarith
  have hr1 : ∀ x, r x ≤ 1 := fun x => by simp only [r, force]; split_ifs <;> linarith
  set Good : Finset ℤ → Prop := fun G =>
    (∀ t ≤ 2 * Q ^ K', HasPartner (step^[t] G) ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ)) ∧
      anyons (step^[2 * Q ^ K'] G) = ∅
  -- the complement
  have htot := sum_faultWeight r
  have hsplit := sum_filter_add_sum_filter_not univ
    (BGw (N := N) n K l R B (2 * Q ^ K') i ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ)) (faultWeight r)
  -- the bad event is contained in the failure of `Good` on the window
  have hbad : ∑ Φ with ¬ BGw n K l R B (2 * Q ^ K') i ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) Φ,
      faultWeight r Φ ≤
      ∑ Φ with ¬ Good (emb (Φ ∩ U)), faultWeight r Φ := by
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
      (fun Φ _ _ => faultWeight_nonneg hr0 hr1 Φ)
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    intro hG
    apply hΦ
    rw [BGw, bg_eq_emb]
    exact ⟨fun t ht => hG.1 t ht.le, hG.2⟩
  have hmarg := sum_faultWeight_restrict r U (fun A => ¬ Good (emb A))
  have hrest : ∑ Ψ : Finset U with ¬ Good (emb (Ψ.map (Function.Embedding.subtype _))),
      faultWeight (fun x : U => r x) Ψ ≤ Fintype.card U * (13 * Q * p) ^ (2 ^ (K' + 1)) := by
    simp_rw [emb_map_subtype]
    refine background_decoded (embU U) hQ (fun x => hr0 x) (fun x => ?_) hp0 hp1 K'
    have hx : (x : Fin N) ∉ Sw N n K l R B i := (mem_sdiff.1 x.property).2
    simp only [r, force, hx, ↓reduceIte]
    split_ifs <;> linarith
  have hcard : (Fintype.card U : ℝ) ≤ width n l R B := by
    rw [Fintype.card_coe]
    exact_mod_cast card_Uw_le
  have hpow : 0 ≤ (13 * Q * p : ℝ) ^ (2 ^ (K' + 1)) := pow_nonneg (by positivity) _
  have hfin : ∑ Φ with ¬ BGw n K l R B (2 * Q ^ K') i ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) Φ,
      faultWeight r Φ ≤
      (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) := by
    calc _ ≤ _ := hbad
      _ = _ := hmarg
      _ ≤ _ := hrest
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hpow
  linarith

end LakeInf

namespace LakeInf

variable {n : ℕ}

open Classical in
/-- **Lake's decoder with instantaneous messages is slow on independent noise** (unconditional,
explicit parameters). Edges `Fin N`, independent errors of rate `p`; `Q ≥ 16`, `T = 2 Q^K'`,
`s = 2T + 1`; the window geometry as in `prob_not_decoded`. Let `W` be the width of a window.
If `W (13 Q p)^(2^(K'+1)) ≤ 1/4` and the expected number `m f` of windows holding the coarsened
pattern with empty zones lies in `[1/2, 1]`, then with probability at least `1/4` the decoder has
not removed all anyons at any time `t` with `4t + 2 n^K + 8 ≤ n^l`. -/
theorem prob_slow (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D m Q K' : ℕ} (hQ : 16 ≤ Q) (hmN : m * width n l R B ≤ N)
    (hTK : 2 * Q ^ K' ≤ tau n K)
    (hD1 : (n : ℤ) ^ K + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hD2 : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hB : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ B + 1)
    (hR : 4 * (n : ℤ) ^ l + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) ≤ 1 / 4)
    (hmf : 1 / 2 ≤ m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ∧
      m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ≤ 1) :
    1 / 4 ≤ ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ := by
  refine prob_not_decoded_ge hn hK hKl hmN hTK (by positivity) hD1 hD2 hB hR ht hp0 hp1
    (ε := (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1))) (fun i _ => ?_) hε hmf
  exact hBG_of_background (n := n) (N := N) (K := K) (l := l) (R := R) (B := B) (D := D)
    (i := i) (K' := K') hQ hp0 hp1

end LakeInf

namespace LakeInf

variable {n : ℕ}

/-- **Mean decoding time, explicit parameters**, in the form of
`LocalDecoderTorus.exists_log_le_mean_time`: for every stopping time `τ` at which the decoder has
removed all anyons, the mean of `τ` under independent noise is at least `t / 4`. -/
theorem mean_time_ge (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D m Q K' : ℕ} (hQ : 16 ≤ Q) (hmN : m * width n l R B ≤ N)
    (hTK : 2 * Q ^ K' ≤ tau n K)
    (hD1 : (n : ℤ) ^ K + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hD2 : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hB : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ B + 1)
    (hR : 4 * (n : ℤ) ^ l + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) ≤ 1 / 4)
    (hmf : 1 / 2 ≤ m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ∧
      m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ≤ 1)
    (τ : Finset (Fin N) → ℕ) (hτ : ∀ Φ, anyons (step^[τ Φ] (emb Φ)) = ∅) :
    (t : ℝ) / 4 ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
  classical
  have hw : ∀ Φ, 0 ≤ faultWeight (fun _ : Fin N => p) Φ :=
    faultWeight_nonneg (fun _ => hp0) (fun _ => hp1)
  have hP := prob_slow hn hK hKl hQ hmN hTK hD1 hD2 hB hR ht hp0 hp1 hε hmf
  calc (t : ℝ) / 4 ≤ t * ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅,
        faultWeight (fun _ : Fin N => p) Φ := by
        have : (0 : ℝ) ≤ t := by positivity
        nlinarith
    _ = ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ * t := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ Φ with anyons (step^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
        refine sum_le_sum fun Φ hΦ => mul_le_mul_of_nonneg_left ?_ (hw Φ)
        simp only [mem_filter, mem_univ, true_and] at hΦ
        by_contra hlt
        push Not at hlt
        have hle : τ Φ ≤ t := by exact_mod_cast hlt.le
        exact hΦ (by rw [iterate_eq_empty_of_le (hτ Φ) hle]; simp [anyons])
    _ ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ =>
          mul_nonneg (hw Φ) (Nat.cast_nonneg _)

end LakeInf

namespace LakeInf

variable {n : ℕ}

theorem card_runsSet_le {N : ℕ} {lo hi : ℕ → ℤ} {b : ℕ} (hb : ∀ m < N, hi m - lo m ≤ b) :
    (runsSet N lo hi).card ≤ N * b := by
  unfold runsSet
  calc _ ≤ ∑ m ∈ range N, (Ico (lo m) (hi m)).card := card_biUnion_le
    _ ≤ ∑ _m ∈ range N, b := sum_le_sum fun m hm => by
        rw [Int.card_Ico]; have := hb m (mem_range.1 hm); omega
    _ = N * b := by rw [sum_const, card_range, smul_eq_mul]

/-- The weight of the coarsened pattern is at most `(n-1)^(l-K) n^K`. -/
theorem card_coarse_le (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) :
    (coarse n K l).card ≤ (n - 1) ^ (l - K) * n ^ K := by
  have htau : 0 < tau n K := by
    have := one_le_AC (n := n) K hK; unfold tau; omega
  refine card_runsSet_le fun m _ => ?_
  have := len_le_phase hn hK htau m
  push_cast; exact this

/-- The zone of a window has at most `|coarse| (2D + 1) + 2B` edges. -/
theorem card_zone_le {K l R B D : ℕ} :
    (zone n K l R B D 0).card ≤ (coarse n K l).card * (2 * D + 1) + 2 * B := by
  classical
  have hsub : zone n K l R B D 0 ⊆ ((patt n K l R B 0).biUnion fun g => Icc (g - D) (g + D)) ∪
      (Ico (wl n l R B 0) (wl n l R B 0 + B) ∪ Ico (wr n l R B 0 - B) (wr n l R B 0)) := by
    intro e he
    simp only [zone, mem_filter, mem_Ico] at he
    obtain ⟨⟨h1, h2⟩, -, h4⟩ := he
    simp only [mem_union, mem_biUnion, mem_Icc, mem_Ico]
    rcases h4 with ⟨g, hg, hge⟩ | h4 | h4
    · left; rw [abs_le] at hge; exact ⟨g, hg, by omega, by omega⟩
    · right; left; omega
    · right; right; omega
  calc (zone n K l R B D 0).card
      ≤ _ := card_le_card hsub
    _ ≤ ((patt n K l R B 0).biUnion fun g => Icc (g - D) (g + D)).card +
        ((Ico (wl n l R B 0) (wl n l R B 0 + B)).card +
          (Ico (wr n l R B 0 - B) (wr n l R B 0)).card) :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ (patt n K l R B 0).card * (2 * D + 1) + (B + B) := by
        refine Nat.add_le_add ?_ (by simp [Int.card_Ico])
        refine card_biUnion_le.trans ?_
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun g _ => ?_
        rw [Int.card_Icc]; omega
    _ = (coarse n K l).card * (2 * D + 1) + 2 * B := by rw [patt, card_shift]; ring

end LakeInf
