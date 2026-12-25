/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteVZone

/-!
# Decoupling at finite speed

Lake's decoder at speed `v` (`FTQCLean.FT.Lake.FiniteV`), run from trivial messages, on an error
set `P ∪ G` made of two pieces. The joint run is the union of the two isolated runs as long as
three things hold.

* **Apart:** the isolated runs never share or touch an edge.
* **Domination:** at every anyon of either isolated run, the other run's anyon history stays off
  the backward light rays within the anyon's own message range.
* **Some message:** that anyon receives some message.

Messages from the other piece, stale ones included, then arrive only with values larger than the
anyon's own, and never change a move.

## Main results

* `LakeFin.anyons_union_of_apart`, `LakeFin.near_of_mem_flipsF`: anyons and flips of apart sets.
* `LakeFin.msgP_compare'`, `LakeFin.msgM_compare'`: message comparison when the reference message
  is at most `K`.
* `LakeFin.decouple`, **decoupling at speed `v`**: under the hypotheses above, for `t ≤ T + 1`, the
  run of `P ∪ G` is the union of the isolated runs.

## Scope

All three hypotheses are about the two isolated runs separately. For a background of small islands
and a coarse pattern they reduce to distance and timing bounds. The "some message" hypothesis is
the open erosion step for the background (Lake, Sec. 4, eq. (40)). For the pattern it is part of
its finite-`v` recursion.
-/

open Finset

namespace LakeFin

open LakeInf

/-- Edges of `X` and `Y` are never equal or adjacent. -/
def Apart (X Y : Finset ℤ) : Prop := ∀ e ∈ X, ∀ e' ∈ Y, e + 1 < e' ∨ e' + 1 < e

theorem anyons_union_of_apart {X Y : Finset ℤ} (h : Apart X Y) :
    anyons (X ∪ Y) = anyons X ∪ anyons Y := by
  ext x
  simp only [mem_union, mem_anyons, ne_eq, decide_eq_decide]
  by_cases hX : x - 1 ∈ X ∨ x ∈ X
  · have hY1 : x - 1 ∉ Y := fun hy => by
      rcases hX with hx | hx <;> rcases h _ hx _ hy with h' | h' <;> omega
    have hY2 : x ∉ Y := fun hy => by
      rcases hX with hx | hx <;> rcases h _ hx _ hy with h' | h' <;> omega
    simp only [hY1, hY2, or_false]
    tauto
  · push Not at hX
    simp only [hX.1, hX.2, false_or]
    tauto

/-- If an anyon history agrees with another along the first `K` sites of the backward ray, and the
second has message at most `K`, then the first equals it when nonzero, and otherwise is `0` or
exceeds `K`. -/
theorem msgP_compare' {A B : ℕ → Finset ℤ} {τ K : ℕ} {r : ℤ}
    (hag : ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ K → (r - k ∈ A (τ - k) ↔ r - k ∈ B (τ - k)))
    (hBK : msgP B τ r ≤ K) :
    msgP A τ r = msgP B τ r ∨ (msgP B τ r = 0 ∧ (msgP A τ r = 0 ∨ K < msgP A τ r)) := by
  rcases msgP_spec B τ r with ⟨hB0, hBno⟩ | ⟨b1, b2, b3, b4⟩
  · right
    refine ⟨hB0, ?_⟩
    rcases msgP_spec A τ r with ⟨hA0, -⟩ | ⟨a1, a2, a3, -⟩
    · exact Or.inl hA0
    · right
      by_contra hle
      push Not at hle
      exact hBno _ a1 a2 ((hag _ a1 a2 hle).1 a3)
  · left
    exact msgP_of_hit b1 b2 ((hag _ b1 b2 hBK).2 b3)
      (fun k' h1 h2 hk => b4 k' h1 h2 ((hag _ h1 (by omega) (by omega)).1 hk))

theorem msgM_compare' {A B : ℕ → Finset ℤ} {τ K : ℕ} {r : ℤ}
    (hag : ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ K → (r + k ∈ A (τ - k) ↔ r + k ∈ B (τ - k)))
    (hBK : msgM B τ r ≤ K) :
    msgM A τ r = msgM B τ r ∨ (msgM B τ r = 0 ∧ (msgM A τ r = 0 ∨ K < msgM A τ r)) := by
  rcases msgM_spec B τ r with ⟨hB0, hBno⟩ | ⟨b1, b2, b3, b4⟩
  · right
    refine ⟨hB0, ?_⟩
    rcases msgM_spec A τ r with ⟨hA0, -⟩ | ⟨a1, a2, a3, -⟩
    · exact Or.inl hA0
    · right
      by_contra hle
      push Not at hle
      exact hBno _ a1 a2 ((hag _ a1 a2 hle).1 a3)
  · left
    exact msgM_of_hit b1 b2 ((hag _ b1 b2 hBK).2 b3)
      (fun k' h1 h2 hk => b4 k' h1 h2 ((hag _ h1 (by omega) (by omega)).1 hk))

theorem near_of_mem_flipsF {X : Finset ℤ} {mp mm : ℤ → ℕ} {e : ℤ}
    (he : e ∈ flipsF (anyons X) mp mm) : ∃ x ∈ X, e - 1 ≤ x ∧ x ≤ e + 1 := by
  rcases mem_flipsF_iff.1 he with ⟨hx, -⟩ | ⟨hx, -⟩
  · rw [mem_anyons] at hx
    by_cases h : e ∈ X
    · exact ⟨e, h, by omega, by omega⟩
    · have : e - 1 ∈ X := by by_contra h'; exact hx (by simp [h, h'])
      exact ⟨_, this, by omega, by omega⟩
  · rw [mem_anyons] at hx
    by_cases h : e + 1 ∈ X
    · exact ⟨_, h, by omega, by omega⟩
    · have : e ∈ X := by by_contra h'; exact hx (by simp [h, h'])
      exact ⟨e, this, by omega, by omega⟩

theorem sdiff_logic {a fj xp xg fp fg : Prop} (hEJ : a ↔ xp ∨ xg) (hf : fj ↔ fp ∨ fg)
    (fP : fp → ¬xg) (fG : fg → ¬xp) (fPG : xp → ¬xg) :
    ((a ∧ ¬fj) ∨ (fj ∧ ¬a)) ↔ (((xp ∧ ¬fp) ∨ (fp ∧ ¬xp)) ∨ ((xg ∧ ¬fg) ∨ (fg ∧ ¬xg))) := by
  tauto

/-- The condition at an anyon `x` of one piece, at the step whose substeps end at `τ`, with
messages `s.mp x`, `s.mm x` from its own isolated run: it receives some message, and the other
piece's history has no anyon on its backward rays within its own message range. -/
def DomOK (s : St) (H : ℕ → Finset ℤ) (τ : ℕ) (x : ℤ) : Prop :=
  (s.mp x ≠ 0 ∨ s.mm x ≠ 0) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ max (s.mp x) (s.mm x) →
    x - k ∉ H (τ - k) ∧ x + k ∉ H (τ - k)

/-- **Decoupling at speed `v`.** Two error sets `P` and `G`, run from trivial messages. Suppose
their isolated runs stay apart (no common or adjacent edges), and at every anyon of either run the
other run's history stays off the backward rays within the anyon's own message range, while the
anyon receives some message. Then the run of `P ∪ G` is the union of the two isolated runs. -/
theorem decouple {v : ℕ} {P G : Finset ℤ} {T : ℕ}
    (hsep : ∀ t ≤ T + 1, Apart (run v P t).E (run v G t).E)
    (hP : ∀ t ≤ T, ∀ x ∈ anyons (run v P t).E, DomOK (run v P (t + 1)) (hist v G) ((t + 1) * v) x)
    (hG : ∀ t ≤ T, ∀ x ∈ anyons (run v G t).E, DomOK (run v G (t + 1)) (hist v P) ((t + 1) * v) x) :
    ∀ t ≤ T + 1, (run v (P ∪ G) t).E = (run v P t).E ∪ (run v G t).E := by
  have main : ∀ t ≤ T + 1, ∀ s ≤ t, (run v (P ∪ G) s).E = (run v P s).E ∪ (run v G s).E := by
    intro t ht
    induction t with
    | zero =>
      intro s hs
      have : s = 0 := by omega
      subst this
      rfl
    | succ t ih =>
      have ih' := ih (by omega)
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
      · exact ih' s (by omega)
      have hst : s = t + 1 := by omega
      subst hst
      have hτ : ∀ σ, σ < (t + 1) * v → σ / v ≤ t := fun σ hσ => by
        have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hσ)
        omega
      -- the joint history is the union of the two histories
      have hhist : ∀ σ, σ < (t + 1) * v →
          hist v (P ∪ G) σ = hist v P σ ∪ hist v G σ := by
        intro σ hσ
        unfold hist
        rw [ih' _ (hτ σ hσ), anyons_union_of_apart (hsep _ (by have := hτ σ hσ; omega))]
      -- domination at the anyons of each piece
      have dom : ∀ (Q R : Finset ℤ), (∀ σ, σ < (t + 1) * v →
          hist v (P ∪ G) σ = hist v Q σ ∪ hist v R σ) →
          ∀ x, DomOK (run v Q (t + 1)) (hist v R) ((t + 1) * v) x →
          (MoveRF (run v (P ∪ G) (t + 1)).mp (run v (P ∪ G) (t + 1)).mm x ↔
            MoveRF (run v Q (t + 1)).mp (run v Q (t + 1)).mm x) ∧
          (MoveLF (run v (P ∪ G) (t + 1)).mp (run v (P ∪ G) (t + 1)).mm x ↔
            MoveLF (run v Q (t + 1)).mp (run v Q (t + 1)).mm x) := by
        intro Q R hQR x ⟨hne, hoff⟩
        obtain ⟨hJp, hJm⟩ := run_msg v (P ∪ G) (t + 1)
        obtain ⟨hQp, hQm⟩ := run_msg v Q (t + 1)
        set K := max ((run v Q (t + 1)).mp x) ((run v Q (t + 1)).mm x)
        have cp := msgP_compare' (A := hist v (P ∪ G)) (B := hist v Q) (τ := (t + 1) * v) (K := K)
          (r := x) (fun k h1 h2 h3 => by
            rw [hQR _ (by omega), mem_union]
            have := (hoff k h1 h2 h3).1
            tauto)
          (by rw [← hQp]; exact le_max_left _ _)
        have cm := msgM_compare' (A := hist v (P ∪ G)) (B := hist v Q) (τ := (t + 1) * v) (K := K)
          (r := x) (fun k h1 h2 h3 => by
            rw [hQR _ (by omega), mem_union]
            have := (hoff k h1 h2 h3).2
            tauto)
          (by rw [← hQm]; exact le_max_right _ _)
        rw [← hJp, ← hQp] at cp
        rw [← hJm, ← hQm] at cm
        exact move_eq_of_dom cp cm (le_max_left _ _) (le_max_right _ _) hne
      have domP := dom P G hhist
      have domG := dom G P (fun σ hσ => by rw [hhist σ hσ, union_comm])
      -- flips of the joint run
      have hAj : anyons (run v (P ∪ G) t).E = anyons (run v P t).E ∪ anyons (run v G t).E := by
        rw [ih' t le_rfl, anyons_union_of_apart (hsep t (by omega))]
      have eJ : ∀ (Q : Finset ℤ),
          (substepP (anyons (run v Q t).E))^[v] (run v Q t).mp = (run v Q (t + 1)).mp ∧
          (substepM (anyons (run v Q t).E))^[v] (run v Q t).mm = (run v Q (t + 1)).mm :=
        fun Q => ⟨by rw [run_succ_eq]; rfl, by rw [run_succ_eq]; rfl⟩
      have hflips : ∀ e, e ∈ flipsF (anyons (run v (P ∪ G) t).E) (run v (P ∪ G) (t + 1)).mp
            (run v (P ∪ G) (t + 1)).mm ↔
          e ∈ flipsF (anyons (run v P t).E) (run v P (t + 1)).mp (run v P (t + 1)).mm ∨
          e ∈ flipsF (anyons (run v G t).E) (run v G (t + 1)).mp (run v G (t + 1)).mm := by
        intro e
        rw [mem_flipsF_iff, mem_flipsF_iff, mem_flipsF_iff, hAj, mem_union, mem_union]
        constructor
        · rintro (⟨hx | hx, hm⟩ | ⟨hx | hx, hm⟩)
          · exact Or.inl (Or.inl ⟨hx, ((domP e (hP t (by omega) e hx)).1).1 hm⟩)
          · exact Or.inr (Or.inl ⟨hx, ((domG e (hG t (by omega) e hx)).1).1 hm⟩)
          · exact Or.inl (Or.inr ⟨hx, ((domP _ (hP t (by omega) _ hx)).2).1 hm⟩)
          · exact Or.inr (Or.inr ⟨hx, ((domG _ (hG t (by omega) _ hx)).2).1 hm⟩)
        · rintro ((⟨hx, hm⟩ | ⟨hx, hm⟩) | (⟨hx, hm⟩ | ⟨hx, hm⟩))
          · exact Or.inl ⟨Or.inl hx, ((domP e (hP t (by omega) e hx)).1).2 hm⟩
          · exact Or.inr ⟨Or.inl hx, ((domP _ (hP t (by omega) _ hx)).2).2 hm⟩
          · exact Or.inl ⟨Or.inr hx, ((domG e (hG t (by omega) e hx)).1).2 hm⟩
          · exact Or.inr ⟨Or.inr hx, ((domG _ (hG t (by omega) _ hx)).2).2 hm⟩
      have hap := hsep t (by omega)
      ext e
      have hP1 : run v P (t + 1) = stepF v (run v P t) := run_succ_eq v P t
      have hG1 : run v G (t + 1) = stepF v (run v G t) := run_succ_eq v G t
      have hJ1 : run v (P ∪ G) (t + 1) = stepF v (run v (P ∪ G) t) := run_succ_eq v (P ∪ G) t
      have mJ : (run v (P ∪ G) (t + 1)).E = (( (run v (P ∪ G) t).E \
            flipsF (anyons (run v (P ∪ G) t).E) (run v (P ∪ G) (t + 1)).mp
              (run v (P ∪ G) (t + 1)).mm) ∪
          (flipsF (anyons (run v (P ∪ G) t).E) (run v (P ∪ G) (t + 1)).mp
              (run v (P ∪ G) (t + 1)).mm \ (run v (P ∪ G) t).E)) := by
        rw [(eJ (P ∪ G)).1.symm, (eJ (P ∪ G)).2.symm, hJ1]; rfl
      have mP : (run v P (t + 1)).E = (((run v P t).E \
            flipsF (anyons (run v P t).E) (run v P (t + 1)).mp (run v P (t + 1)).mm) ∪
          (flipsF (anyons (run v P t).E) (run v P (t + 1)).mp (run v P (t + 1)).mm \
            (run v P t).E)) := by
        rw [(eJ P).1.symm, (eJ P).2.symm, hP1]; rfl
      have mG : (run v G (t + 1)).E = (((run v G t).E \
            flipsF (anyons (run v G t).E) (run v G (t + 1)).mp (run v G (t + 1)).mm) ∪
          (flipsF (anyons (run v G t).E) (run v G (t + 1)).mp (run v G (t + 1)).mm \
            (run v G t).E)) := by
        rw [(eJ G).1.symm, (eJ G).2.symm, hG1]; rfl
      rw [mJ, mP, mG]
      have hEJ : e ∈ (run v (P ∪ G) t).E ↔ e ∈ (run v P t).E ∨ e ∈ (run v G t).E := by
        rw [ih' t le_rfl, mem_union]
      -- flips of each piece are next to that piece, hence away from the other
      have fP : e ∈ flipsF (anyons (run v P t).E) (run v P (t + 1)).mp (run v P (t + 1)).mm →
          e ∉ (run v G t).E := fun he heG => by
        obtain ⟨x, hx, h1, h2⟩ := near_of_mem_flipsF he
        rcases hap x hx e heG with h | h <;> omega
      have fG : e ∈ flipsF (anyons (run v G t).E) (run v G (t + 1)).mp (run v G (t + 1)).mm →
          e ∉ (run v P t).E := fun he heP => by
        obtain ⟨x, hx, h1, h2⟩ := near_of_mem_flipsF he
        rcases hap e heP x hx with h | h <;> omega
      have fPG : e ∈ (run v P t).E → e ∉ (run v G t).E := fun he heG => by
        rcases hap e he e heG with h | h <;> omega
      have hf := hflips e
      simp only [mem_union, mem_sdiff]
      exact sdiff_logic hEJ hf fP fG fPG
  intro t ht
  exact main t ht t le_rfl

end LakeFin
