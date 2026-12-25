/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.InfProb
import FTQCLean.FT.Lake.BackgroundIndep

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

/-- **The background bound of a window**, from `background_decoded`: with `T = 2 Q^K'` and
partner distance `2T + 1`, the background event fails with probability at most
`|window| (13 Q p)^(2^(K'+1))` under the forced rates. -/
theorem hBG_of_background {N K l R B D i Q K' : ℕ} (hQ : 16 ≤ Q) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) [DecidablePred (BGw (N := N) n K l R B (2 * Q ^ K') i
      ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ))] :
    1 - (Fintype.card (Fin N) : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) ≤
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
  have hcard : (Fintype.card U : ℝ) ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ _
  have hpow : 0 ≤ (13 * Q * p : ℝ) ^ (2 ^ (K' + 1)) := pow_nonneg (by positivity) _
  have hfin : ∑ Φ with ¬ BGw n K l R B (2 * Q ^ K') i ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) Φ,
      faultWeight r Φ ≤
      (Fintype.card (Fin N) : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) := by
    calc _ ≤ _ := hbad
      _ = _ := hmarg
      _ ≤ _ := hrest
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hpow
  linarith

end LakeInf
