/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteVDecouple

/-!
# Decoupling at finite speed, with the smaller message range

A variant of `FTQCLean.FT.Lake.FiniteVDecouple`. There the other piece must stay off an anyon's
backward rays up to the larger of its own messages; here up to the smaller nonzero one,
`LakeFin.minNZ`. A message from the other piece within the larger range can only replace the
larger own message by a value still above the smaller one, or `0`, so the move is unchanged; a tie
stays a tie, since both tied messages are within range.

## Main results

* `LakeFin.msgP_compareMin`, `LakeFin.msgM_compareMin`: comparison of messages along a ray that
  agrees up to `K`, with no bound on the reference message.
* `LakeFin.move_eq_of_domMin`: the move is unchanged.
* `LakeFin.DomOKMin`, `LakeFin.DomOK.toMin`, `LakeFin.decoupleMin`.
-/

open Finset

namespace LakeFin

open LakeInf

/-- The smaller of two naturals that are nonzero, `0` if both are `0`. -/
def minNZ (a b : ℕ) : ℕ := if a = 0 then b else if b = 0 then a else min a b

/-- Messages along a ray agreeing up to `K`: equal, or both `0` or beyond `K`. -/
theorem msgP_compareMin {A B : ℕ → Finset ℤ} {τ K : ℕ} {r : ℤ}
    (hag : ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ K → (r - k ∈ A (τ - k) ↔ r - k ∈ B (τ - k))) :
    msgP A τ r = msgP B τ r ∨ ((msgP B τ r = 0 ∨ K < msgP B τ r) ∧
      (msgP A τ r = 0 ∨ K < msgP A τ r)) := by
  rcases le_or_gt (msgP B τ r) K with hBK | hBK
  · rcases msgP_compare' hag hBK with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h1, h2⟩
  · right
    refine ⟨Or.inr hBK, ?_⟩
    rcases msgP_spec A τ r with ⟨hA0, -⟩ | ⟨a1, a2, a3, -⟩
    · exact Or.inl hA0
    · right
      by_contra hle
      push Not at hle
      rcases msgP_spec B τ r with ⟨-, hBno⟩ | ⟨-, -, -, b4⟩
      · exact hBno _ a1 a2 ((hag _ a1 a2 hle).1 a3)
      · exact b4 _ a1 (by omega) ((hag _ a1 a2 hle).1 a3)

theorem msgM_compareMin {A B : ℕ → Finset ℤ} {τ K : ℕ} {r : ℤ}
    (hag : ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ K → (r + k ∈ A (τ - k) ↔ r + k ∈ B (τ - k))) :
    msgM A τ r = msgM B τ r ∨ ((msgM B τ r = 0 ∨ K < msgM B τ r) ∧
      (msgM A τ r = 0 ∨ K < msgM A τ r)) := by
  rcases le_or_gt (msgM B τ r) K with hBK | hBK
  · rcases msgM_compare' hag hBK with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h1, h2⟩
  · right
    refine ⟨Or.inr hBK, ?_⟩
    rcases msgM_spec A τ r with ⟨hA0, -⟩ | ⟨a1, a2, a3, -⟩
    · exact Or.inl hA0
    · right
      by_contra hle
      push Not at hle
      rcases msgM_spec B τ r with ⟨-, hBno⟩ | ⟨-, -, -, b4⟩
      · exact hBno _ a1 a2 ((hag _ a1 a2 hle).1 a3)
      · exact b4 _ a1 (by omega) ((hag _ a1 a2 hle).1 a3)

/-- **Domination by the smaller message.** With `K` the smaller nonzero own message, if on each
side the full message equals the own one, or both are `0` or beyond `K`, the move is unchanged. -/
theorem move_eq_of_domMin {fp fm ap am : ℕ}
    (hp : fp = ap ∨ ((ap = 0 ∨ minNZ ap am < ap) ∧ (fp = 0 ∨ minNZ ap am < fp)))
    (hm : fm = am ∨ ((am = 0 ∨ minNZ ap am < am) ∧ (fm = 0 ∨ minNZ ap am < fm)))
    (hne : ap ≠ 0 ∨ am ≠ 0) :
    (MoveRF (fun _ => fp) (fun _ => fm) 0 ↔ MoveRF (fun _ => ap) (fun _ => am) 0) ∧
      (MoveLF (fun _ => fp) (fun _ => fm) 0 ↔ MoveLF (fun _ => ap) (fun _ => am) 0) := by
  simp only [MoveRF, MoveLF]
  unfold minNZ at hp hm
  split_ifs at hp hm <;> omega

/-- `LakeFin.DomOK` with the range cut to the smaller nonzero own message. -/
def DomOKMin (s : St) (H : ℕ → Finset ℤ) (τ : ℕ) (x : ℤ) : Prop :=
  (s.mp x ≠ 0 ∨ s.mm x ≠ 0) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ minNZ (s.mp x) (s.mm x) →
    x - k ∉ H (τ - k) ∧ x + k ∉ H (τ - k)

theorem minNZ_le_max (a b : ℕ) : minNZ a b ≤ max a b := by
  unfold minNZ; split_ifs <;> omega

theorem DomOK.toMin {s : St} {H : ℕ → Finset ℤ} {τ : ℕ} {x : ℤ} (h : DomOK s H τ x) :
    DomOKMin s H τ x :=
  ⟨h.1, fun k h1 h2 h3 => h.2 k h1 h2 (h3.trans (minNZ_le_max _ _))⟩

/-- **Decoupling at speed `v`, with the smaller message range.** As `LakeFin.decouple`, with
`LakeFin.DomOKMin` in place of `LakeFin.DomOK`: the other run's history needs to stay off the
backward rays only within the smaller nonzero own message. Since `DomOK` implies `DomOKMin`
(`LakeFin.DomOK.toMin`), either piece may use the stronger condition. -/
theorem decoupleMin {v : ℕ} {P G : Finset ℤ} {T : ℕ}
    (hsep : ∀ t ≤ T + 1, Apart (run v P t).E (run v G t).E)
    (hP : ∀ t ≤ T, ∀ x ∈ anyons (run v P t).E,
      DomOKMin (run v P (t + 1)) (hist v G) ((t + 1) * v) x)
    (hG : ∀ t ≤ T, ∀ x ∈ anyons (run v G t).E,
      DomOKMin (run v G (t + 1)) (hist v P) ((t + 1) * v) x) :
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
          ∀ x, DomOKMin (run v Q (t + 1)) (hist v R) ((t + 1) * v) x →
          (MoveRF (run v (P ∪ G) (t + 1)).mp (run v (P ∪ G) (t + 1)).mm x ↔
            MoveRF (run v Q (t + 1)).mp (run v Q (t + 1)).mm x) ∧
          (MoveLF (run v (P ∪ G) (t + 1)).mp (run v (P ∪ G) (t + 1)).mm x ↔
            MoveLF (run v Q (t + 1)).mp (run v Q (t + 1)).mm x) := by
        intro Q R hQR x ⟨hne, hoff⟩
        obtain ⟨hJp, hJm⟩ := run_msg v (P ∪ G) (t + 1)
        obtain ⟨hQp, hQm⟩ := run_msg v Q (t + 1)
        set K := minNZ ((run v Q (t + 1)).mp x) ((run v Q (t + 1)).mm x)
        have cp := msgP_compareMin (A := hist v (P ∪ G)) (B := hist v Q) (τ := (t + 1) * v)
          (K := K) (r := x) (fun k h1 h2 h3 => by
            rw [hQR _ (by omega), mem_union]
            have := (hoff k h1 h2 h3).1
            tauto)
        have cm := msgM_compareMin (A := hist v (P ∪ G)) (B := hist v Q) (τ := (t + 1) * v)
          (K := K) (r := x) (fun k h1 h2 h3 => by
            rw [hQR _ (by omega), mem_union]
            have := (hoff k h1 h2 h3).2
            tauto)
        rw [← hJp, ← hQp] at cp
        rw [← hJm, ← hQm] at cm
        exact move_eq_of_domMin cp cm hne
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
