/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.RingInf
import FTQCLean.FT.LocalDecoder.Lake.InfThreeParts

/-!
# Separated parts evolve independently on the ring

The ring analogue of `LakeInf.three_parts`. A pattern `P` and a background `G` inside a window
`[a, b)` of the ring `ℤ_L`, and the rest `O`, evolve for `T` steps as follows: `P` and `G` exactly
as alone on the line, and the rest within distance `t` of the periodic copies of `O`. The proof
applies `LakeInf.step_union` to the five-fold lift (`LakeRing.step_eq_lift`).
-/

open Finset LakeInf

namespace LakeRing

variable {L : ℤ}

/-- Distance at least `d` from every element of `X` to every periodic copy of `O`. -/
def PerFar (L : ℤ) (X O : Finset ℤ) (d : ℤ) : Prop :=
  ∀ e ∈ X, ∀ f : ℤ, f % L ∈ O → d ≤ |e - f|

/-- Within distance `t` of a periodic copy of `O`. -/
def PerNear (L : ℤ) (O : Finset ℤ) (t : ℤ) (f : ℤ) : Prop := ∃ g : ℤ, g % L ∈ O ∧ |f - g| ≤ t

theorem perNear_emod {O : Finset ℤ} {t f : ℤ} (h : PerNear L O t (f % L)) : PerNear L O t f := by
  obtain ⟨g, hg, hfg⟩ := h
  refine ⟨g + L * (f / L), ?_, ?_⟩
  · rw [Int.add_mul_emod_self_left]; exact hg
  · have := Int.emod_add_ediv_mul f L
    have e : f - (g + L * (f / L)) = f % L - g := by linarith
    rw [e]; exact hfg

theorem le_abs_sub_emod (hL : 0 < L) {f : ℤ} (hf : f ≠ f % L) : L ≤ |f - f % L| := by
  have h := Int.emod_add_ediv_mul f L
  have e : f - f % L = L * (f / L) := by linarith
  rw [e, abs_mul, abs_of_pos hL]
  have hq : f / L ≠ 0 := fun hq => hf (by rw [hq, mul_zero] at e; linarith)
  have : 1 ≤ |f / L| := Int.one_le_abs hq
  nlinarith

theorem emod_mem_of_mem_lift (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) {f : ℤ}
    (hf : f ∈ lift L E) : f % L ∈ E := ((mem_lift hL hE).1 hf).2.2

theorem mem_lift_of_mem (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) {e : ℤ} (he : e ∈ E) :
    e ∈ lift L E := by
  obtain ⟨h0, h1⟩ := hE e he
  rw [mem_lift hL hE, emod_of_mem h0 h1]
  exact ⟨by omega, by omega, he⟩

/-- **The ring step decouples** like the line step: near a separated part `X` of the configuration
it acts as on `X` alone. -/
theorem step_union (hL : 0 < L) {E X : Finset ℤ} (hE : InRange L E) (hX : X ⊆ E)
    (hs : Sep X (lift L E \ X)) (hn : NearFirst X (lift L E \ X)) {e : ℤ} :
    (Near X e → 0 ≤ e → e < L → (e ∈ step L E ↔ e ∈ LakeInf.step X)) ∧
      (e ∈ step L E → Near X e ∨ Near (lift L E \ X) e) := by
  have hlift : lift L E = X ∪ (lift L E \ X) := by
    rw [union_sdiff_of_subset]
    intro x hx; exact mem_lift_of_mem hL hE (hX hx)
  have h := LakeInf.step_union hs hn (e := e)
  rw [← hlift] at h
  refine ⟨fun hn h0 h1 => ?_, fun he => ?_⟩
  · rw [step_eq_lift hL hE, mem_filter]
    simp only [h0, h1, and_self, and_true]
    exact h.1 hn
  · rw [step_eq_lift hL hE, mem_filter] at he
    exact h.2 he.1

/-- Every element of `lift (X ∪ Z ∪ O') \ X` is far from `X`, given bounds against `Z`, against
the periodic neighbourhood of `Ob`, and against the copies of `X ∪ Z`. -/
theorem far_lift_diff (hL : 0 < L) {X Z O' Ob : Finset ℤ} {c t : ℤ}
    (hin : InRange L (X ∪ Z ∪ O'))
    (hXZ : ∀ e ∈ X, ∀ f ∈ Z, c ≤ |e - f|)
    (hXO : ∀ e ∈ X, ∀ f, PerNear L Ob t f → c ≤ |e - f|)
    (hcopy : ∀ e ∈ X, ∀ f, f % L ∈ X ∪ Z → f ≠ f % L → c ≤ |e - f|)
    (hO' : ∀ e ∈ O', PerNear L Ob t e) :
    ∀ e ∈ X, ∀ f ∈ lift L (X ∪ Z ∪ O') \ X, c ≤ |e - f| := by
  intro e he f hf
  rw [mem_sdiff] at hf
  have hm := emod_mem_of_mem_lift hL hin hf.1
  by_cases hfe : f = f % L
  · rcases mem_union.1 hm with hm | hm
    · rcases mem_union.1 hm with hm | hm
      · exact absurd (hfe ▸ hm) hf.2
      · exact hXZ e he f (hfe ▸ hm)
    · exact hXO e he f (hfe ▸ hO' _ hm)
  · rcases mem_union.1 hm with hm | hm
    · exact hcopy e he f hm hfe
    · exact hXO e he f (perNear_emod (hO' _ hm))


/-- **Three separated parts evolve independently on the ring** for `T` steps: the pattern `P`
and the background `G`, inside the window `[a, b)`, exactly as alone on the line; the rest within
distance `t` of the periodic copies of `O`. -/
theorem three_parts (hL : 0 < L) {P G O : Finset ℤ} (hO : InRange L O) {a b : ℤ}
    (hab : ∀ x ∈ P ∪ G, a ≤ x ∧ x < b) {T : ℕ} {ρ s D R B : ℤ}
    (hPG : FarApart P G D) (hPO : PerFar L P O R) (hGO : PerFar L G O B)
    (hρ : ∀ t < T, HasPartner (LakeInf.step^[t] P) ρ)
    (hs : ∀ t < T, HasPartner (LakeInf.step^[t] G) s)
    (hD : ρ + 2 * T + 3 ≤ D ∧ s + 2 * T + 3 ≤ D) (hR : ρ + 2 * T + 3 ≤ R)
    (hB : s + 2 * T + 3 ≤ B) (hC : ρ + 2 * T + 3 ≤ L - (b - a) ∧ s + 2 * T + 3 ≤ L - (b - a))
    (ha : (T : ℤ) + 1 ≤ a) (hb : b + T + 1 ≤ L) (hρ0 : 0 ≤ ρ) (hs0 : 0 ≤ s) :
    ∀ t ≤ T, ∃ O' : Finset ℤ, (step L)^[t] (P ∪ G ∪ O) =
      LakeInf.step^[t] P ∪ LakeInf.step^[t] G ∪ O' ∧ InRange L O' ∧
        ∀ e ∈ O', PerNear L O t e := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨O, by simp, hO, fun e he => ⟨e, ?_, by simp⟩⟩
    rw [emod_of_mem (hO e he).1 (hO e he).2]; exact he
  | succ t ih =>
    intro ht
    obtain ⟨O', hE, hOin, hOn⟩ := ih (by omega)
    set Pt := LakeInf.step^[t] P
    set Gt := LakeInf.step^[t] G
    have hPt : ∀ e ∈ Pt, ∃ g ∈ P, |e - g| ≤ t := fun e he => near_of_mem_iterate t he
    have hGt : ∀ e ∈ Gt, ∃ g ∈ G, |e - g| ≤ t := fun e he => near_of_mem_iterate t he
    have htT : (t : ℤ) + 1 ≤ T := by exact_mod_cast ht
    have hbd : ∀ e ∈ Pt ∪ Gt, a - t ≤ e ∧ e < b + t := by
      intro e he
      rcases mem_union.1 he with he | he
      · obtain ⟨g, hg, hge⟩ := hPt e he
        have := hab g (mem_union_left _ hg)
        rw [abs_le] at hge; constructor <;> linarith [hge.1, hge.2]
      · obtain ⟨g, hg, hge⟩ := hGt e he
        have := hab g (mem_union_right _ hg)
        rw [abs_le] at hge; constructor <;> linarith [hge.1, hge.2]
    have hin : InRange L (Pt ∪ Gt ∪ O') := by
      intro e he
      rcases mem_union.1 he with he | he
      · have := hbd e he; constructor <;> linarith
      · exact hOin e he
    have hcopy : ∀ c : ℤ, c ≤ L - (b - a) - 2 * t → ∀ e ∈ Pt ∪ Gt, ∀ f, f % L ∈ Pt ∪ Gt →
        f ≠ f % L → c ≤ |e - f| := by
      intro c hc e he f hf hff
      have h1 := le_abs_sub_emod hL hff
      have h2 := hbd e he
      have h3 := hbd _ hf
      rcases abs_cases (f - f % L) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rcases abs_cases (e - f) with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith
    have hperP : ∀ e ∈ Pt, ∀ f, PerNear L O t f → R - 2 * t ≤ |e - f| := by
      intro e he f ⟨g, hg, hfg⟩
      obtain ⟨p, hp, hep⟩ := hPt e he
      have := hPO p hp g hg
      rw [abs_le] at hep hfg
      rcases abs_cases (p - g) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (e - f) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
    have hperG : ∀ e ∈ Gt, ∀ f, PerNear L O t f → B - 2 * t ≤ |e - f| := by
      intro e he f ⟨g, hg, hfg⟩
      obtain ⟨p, hp, hep⟩ := hGt e he
      have := hGO p hp g hg
      rw [abs_le] at hep hfg
      rcases abs_cases (p - g) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (e - f) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
    have fPG := far_of_near hPG hPt hGt
    have fGP := far_of_near (farApart_symm hPG) hGt hPt
    have hfarP : ∀ e ∈ Pt, ∀ f ∈ lift L (Pt ∪ Gt ∪ O') \ Pt, ρ + 3 ≤ |e - f| :=
      far_lift_diff hL hin (fun e he f hf => by have := fPG e he f hf; linarith [hD.1])
        (fun e he f hf => by have := hperP e he f hf; linarith)
        (fun e he f hf hff => hcopy _ (by linarith [hC.1]) e (mem_union_left _ he) f hf hff) hOn
    have hGPO : Gt ∪ Pt ∪ O' = Pt ∪ Gt ∪ O' := by rw [union_comm Gt Pt]
    have hfarG : ∀ e ∈ Gt, ∀ f ∈ lift L (Pt ∪ Gt ∪ O') \ Gt, s + 3 ≤ |e - f| := by
      rw [← hGPO]
      refine far_lift_diff hL (hGPO ▸ hin)
        (fun e he f hf => by have := fGP e he f hf; linarith [hD.2])
        (fun e he f hf => by have := hperG e he f hf; linarith)
        (fun e he f hf hff => hcopy _ (by linarith [hC.2]) e (mem_union_right _ he) f
          (by rw [union_comm]; exact hf) hff) hOn
    have sep_of : ∀ {X Y : Finset ℤ} {c : ℤ}, 0 ≤ c → (∀ e ∈ X, ∀ f ∈ Y, c + 3 ≤ |e - f|) →
        LakeInf.Sep X Y := by
      intro X Y c hc h e he f hf
      have := h e he f hf
      rcases abs_cases (e - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have sP := sep_of hρ0 hfarP
    have sG := sep_of hs0 hfarG
    have nP : NearFirst Pt (lift L (Pt ∪ Gt ∪ O') \ Pt) := nearFirst_of (hρ t (by omega)) hfarP
    have nG : NearFirst Gt (lift L (Pt ∪ Gt ∪ O') \ Gt) := nearFirst_of (hs t (by omega)) hfarG
    have sPG : LakeInf.Sep Pt Gt := sep_of hρ0 (fun e he f hf => by
      have := fPG e he f hf; linarith [hD.1])
    have hPsub : Pt ⊆ Pt ∪ Gt ∪ O' := fun x hx => mem_union_left _ (mem_union_left _ hx)
    have hGsub : Gt ⊆ Pt ∪ Gt ∪ O' := fun x hx => mem_union_left _ (mem_union_right _ hx)
    have hnearIn : ∀ {X : Finset ℤ}, X ⊆ Pt ∪ Gt → ∀ e, Near X e → 0 ≤ e ∧ e < L := by
      intro X hX e ⟨g, hg, hge⟩
      have := hbd g (hX hg)
      rw [abs_le] at hge; constructor <;> linarith [hge.1, hge.2]
    classical
    refine ⟨(step L (Pt ∪ Gt ∪ O')).filter (fun e => ¬ Near Pt e ∧ ¬ Near Gt e), ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hE, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      ext e
      have hA := step_union hL hin hPsub sP nP (e := e)
      have hB' := step_union hL hin hGsub sG nG (e := e)
      simp only [mem_union, mem_filter]
      by_cases hnP : Near Pt e
      · have hnG : ¬ Near Gt e := fun h => not_near_near sPG hnP h
        obtain ⟨h0, h1⟩ := hnearIn subset_union_left e hnP
        have h1' := hA.1 hnP h0 h1
        have h2 : e ∉ LakeInf.step Gt := fun h => hnG (near_of_mem_step h)
        constructor
        · intro h; exact Or.inl (Or.inl (h1'.1 h))
        · rintro ((h | h) | ⟨h, -⟩)
          · exact h1'.2 h
          · exact absurd h h2
          · exact h
      · by_cases hnG : Near Gt e
        · obtain ⟨h0, h1⟩ := hnearIn subset_union_right e hnG
          have h1' := hB'.1 hnG h0 h1
          have h2 : e ∉ LakeInf.step Pt := fun h => hnP (near_of_mem_step h)
          constructor
          · intro h; exact Or.inl (Or.inr (h1'.1 h))
          · rintro ((h | h) | ⟨h, -⟩)
            · exact absurd h h2
            · exact h1'.2 h
            · exact h
        · have h1 : e ∉ LakeInf.step Pt := fun h => hnP (near_of_mem_step h)
          have h2 : e ∉ LakeInf.step Gt := fun h => hnG (near_of_mem_step h)
          constructor
          · intro h; exact Or.inr ⟨h, hnP, hnG⟩
          · rintro ((h | h) | ⟨h, -⟩)
            · exact absurd h h1
            · exact absurd h h2
            · exact h
    · intro e he
      exact step_inRange hin e (mem_filter.1 he).1
    · intro e he
      rw [mem_filter] at he
      obtain ⟨he, hnP, hnG⟩ := he
      have heR := step_inRange hin e he
      rcases (step_union hL hin hPsub sP nP (e := e)).2 he with h | ⟨f, hf, hfe⟩
      · exact absurd h hnP
      · rw [mem_sdiff] at hf
        have hm := emod_mem_of_mem_lift hL hin hf.1
        have hfar_copy : f % L ∈ Pt ∪ Gt → f ≠ f % L → False := by
          intro hm' hff
          have h1 := le_abs_sub_emod hL hff
          have h2 := hbd _ hm'
          rw [abs_le] at hfe
          rcases abs_cases (f - f % L) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith [hfe.1, hfe.2]
        rcases mem_union.1 hm with hm' | hm'
        · by_cases hff : f = f % L
          · rcases mem_union.1 hm' with h | h
            · exact absurd (hff ▸ h) hf.2
            · exact absurd ⟨f, hff ▸ h, hfe⟩ hnG
          · exact (hfar_copy hm' hff).elim
        · obtain ⟨g, hg, hfg⟩ := perNear_emod (hOn _ hm')
          refine ⟨g, hg, ?_⟩
          rw [abs_le] at hfe hfg ⊢
          push_cast
          constructor <;> linarith [hfe.1, hfe.2, hfg.1, hfg.2]

end LakeRing
