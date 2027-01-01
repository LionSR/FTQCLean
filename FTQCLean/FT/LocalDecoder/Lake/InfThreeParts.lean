/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfDecouple

/-!
# Three separated parts evolve independently

The error set is `P ∪ G ∪ O`: a pattern `P`, a background `G` and the rest `O`. If the parts are far
apart, and every anyon of `P` and of `G` has a partner of its own part nearer than the distances
between the parts, then for `t ≤ T` steps the pattern and the background evolve exactly as if alone,
and the rest stays within distance `t` of `O`.
-/

open Finset

namespace LakeInf

/-- All edges of `A` are at distance at least `d` from all edges of `B`. -/
def FarApart (A B : Finset ℤ) (d : ℤ) : Prop := ∀ e ∈ A, ∀ f ∈ B, d ≤ |e - f|

/-- Every anyon of `E` has another anyon of `E` within distance `ρ`. -/
def HasPartner (E : Finset ℤ) (ρ : ℤ) : Prop :=
  ∀ x ∈ anyons E, ∃ y ∈ anyons E, y ≠ x ∧ |x - y| ≤ ρ

theorem not_near_near {X Y : Finset ℤ} (hs : Sep X Y) {e : ℤ} (hX : Near X e) (hY : Near Y e) :
    False := by
  obtain ⟨g, hg, hge⟩ := hX
  obtain ⟨f, hf, hfe⟩ := hY
  rcases hs g hg f hf with h | h <;> rw [abs_le] at hge hfe <;> omega

theorem sep_of_near {A B X Y : Finset ℤ} {a b : ℕ} {d : ℤ} (hd : FarApart A B d)
    (hX : ∀ e ∈ X, ∃ g ∈ A, |e - g| ≤ a) (hY : ∀ e ∈ Y, ∃ g ∈ B, |e - g| ≤ b)
    (h3 : (a : ℤ) + b + 3 ≤ d) : Sep X Y := by
  intro e he f hf
  obtain ⟨g, hg, hge⟩ := hX e he
  obtain ⟨g', hg', hgf⟩ := hY f hf
  have := hd g hg g' hg'
  rw [abs_le] at hge hgf
  rcases abs_cases (g - g') with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem nearFirst_of {X Y : Finset ℤ} {ρ : ℤ} (hp : HasPartner X ρ)
    (hfar : ∀ e ∈ X, ∀ f ∈ Y, ρ + 3 ≤ |e - f|) : NearFirst X Y := by
  intro x hx
  obtain ⟨y, hy, hyx, hxy⟩ := hp x hx
  refine ⟨y, hy, hyx, fun z hz => ?_⟩
  have h1 := near_of_mem_anyons hx
  have h2 := near_of_mem_anyons hz
  have key : ∀ e ∈ X, ∀ f ∈ Y, |x - e| ≤ 1 → |z - f| ≤ 1 → |x - y| < |x - z| := by
    intro e he f hf hxe hzf
    have := hfar e he f hf
    rw [abs_le] at hxe hzf
    rcases abs_cases (e - f) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (x - z) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact key _ h1 _ h2 (by simp) (by simp)
  · exact key _ h1 _ h2 (by simp) (by simp)
  · exact key _ h1 _ h2 (by simp) (by simp)
  · exact key _ h1 _ h2 (by simp) (by simp)

theorem sep_union {X Y Z : Finset ℤ} (h1 : Sep X Y) (h2 : Sep X Z) : Sep X (Y ∪ Z) := by
  intro e he f hf
  rcases mem_union.1 hf with hf | hf
  · exact h1 e he f hf
  · exact h2 e he f hf

theorem far_union {X Y Z : Finset ℤ} {d : ℤ} (h1 : ∀ e ∈ X, ∀ f ∈ Y, d ≤ |e - f|)
    (h2 : ∀ e ∈ X, ∀ f ∈ Z, d ≤ |e - f|) : ∀ e ∈ X, ∀ f ∈ Y ∪ Z, d ≤ |e - f| := by
  intro e he f hf
  rcases mem_union.1 hf with hf | hf
  · exact h1 e he f hf
  · exact h2 e he f hf

theorem far_of_near {A B X Y : Finset ℤ} {a b : ℕ} {d : ℤ} (hd : FarApart A B d)
    (hX : ∀ e ∈ X, ∃ g ∈ A, |e - g| ≤ a) (hY : ∀ e ∈ Y, ∃ g ∈ B, |e - g| ≤ b) :
    ∀ e ∈ X, ∀ f ∈ Y, d - a - b ≤ |e - f| := by
  intro e he f hf
  obtain ⟨g, hg, hge⟩ := hX e he
  obtain ⟨g', hg', hgf⟩ := hY f hf
  have := hd g hg g' hg'
  rw [abs_le] at hge hgf
  rcases abs_cases (g - g') with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (e - f) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

theorem farApart_symm {A B : Finset ℤ} {d : ℤ} (h : FarApart A B d) : FarApart B A d := by
  intro e he f hf; rw [abs_sub_comm]; exact h f hf e he

/-- **Three separated parts evolve independently** for `T` steps: the pattern `P` and the
background `G` exactly as alone, the rest within distance `t` of `O`. -/
theorem three_parts {P G O : Finset ℤ} {T : ℕ} {ρ s D R B : ℤ}
    (hPG : FarApart P G D) (hPO : FarApart P O R) (hGO : FarApart G O B)
    (hρ : ∀ t < T, HasPartner (step^[t] P) ρ) (hs : ∀ t < T, HasPartner (step^[t] G) s)
    (hD : ρ + 2 * T + 3 ≤ D ∧ s + 2 * T + 3 ≤ D) (hR : ρ + 2 * T + 3 ≤ R)
    (hB : s + 2 * T + 3 ≤ B) (hρ0 : 0 ≤ ρ) (hs0 : 0 ≤ s) :
    ∀ t ≤ T, ∃ O' : Finset ℤ, step^[t] (P ∪ G ∪ O) = step^[t] P ∪ step^[t] G ∪ O' ∧
      ∀ e ∈ O', ∃ g ∈ O, |e - g| ≤ t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨O, by simp, fun e he => ⟨e, he, by simp⟩⟩
  | succ t ih =>
    intro ht
    obtain ⟨O', hE, hO'⟩ := ih (by omega)
    set Pt := step^[t] P
    set Gt := step^[t] G
    have hPt : ∀ e ∈ Pt, ∃ g ∈ P, |e - g| ≤ t := fun e he => near_of_mem_iterate t he
    have hGt : ∀ e ∈ Gt, ∃ g ∈ G, |e - g| ≤ t := fun e he => near_of_mem_iterate t he
    have htT : (t : ℤ) + 1 ≤ T := by exact_mod_cast ht
    have fPG := far_of_near hPG hPt hGt
    have fPO := far_of_near hPO hPt hO'
    have fGO := far_of_near hGO hGt hO'
    have fGP := far_of_near (farApart_symm hPG) hGt hPt
    have fOG := far_of_near (farApart_symm hGO) hO' hGt
    have fOP := far_of_near (farApart_symm hPO) hO' hPt
    have sPGO : Sep Pt (Gt ∪ O') := sep_union
      (fun e he f hf => by
        have := fPG e he f hf
        rcases abs_cases (e - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
      (fun e he f hf => by
        have := fPO e he f hf
        rcases abs_cases (e - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    have sGPO : Sep Gt (Pt ∪ O') := sep_union
      (fun e he f hf => by
        have := fGP e he f hf
        rcases abs_cases (e - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
      (fun e he f hf => by
        have := fGO e he f hf
        rcases abs_cases (e - f) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    have nPGO : NearFirst Pt (Gt ∪ O') := nearFirst_of (hρ t (by omega))
      (far_union (fun e he f hf => by
        have := fPG e he f hf; linarith [hD.1])
        (fun e he f hf => by
        have := fPO e he f hf; linarith))
    have nGPO : NearFirst Gt (Pt ∪ O') := nearFirst_of (hs t (by omega))
      (far_union (fun e he f hf => by
        have := fGP e he f hf; linarith [hD.2])
        (fun e he f hf => by
        have := fGO e he f hf; linarith))
    have hE1 : Pt ∪ Gt ∪ O' = Pt ∪ (Gt ∪ O') := union_assoc _ _ _
    have hE2 : Pt ∪ Gt ∪ O' = Gt ∪ (Pt ∪ O') := by
      rw [union_comm Pt Gt, union_assoc]
    have sPG : Sep Pt Gt := fun e he f hf => sPGO e he f (mem_union_left _ hf)
    classical
    refine ⟨(step (Pt ∪ Gt ∪ O')).filter (fun e => ¬ Near Pt e ∧ ¬ Near Gt e), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hE, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      ext e
      have hA := step_union sPGO nPGO (e := e)
      have hB' := step_union sGPO nGPO (e := e)
      rw [← hE1] at hA
      rw [← hE2] at hB'
      simp only [mem_union, mem_filter]
      by_cases hnP : Near Pt e
      · have hnG : ¬ Near Gt e := fun h => not_near_near sPG hnP h
        have h1 := hA.1 hnP
        have h2 : e ∉ step Gt := fun h => hnG (near_of_mem_step h)
        constructor
        · intro h; exact Or.inl (Or.inl (h1.1 h))
        · rintro ((h | h) | ⟨h, -⟩)
          · exact h1.2 h
          · exact absurd h h2
          · exact h
      · by_cases hnG : Near Gt e
        · have h1 := hB'.1 hnG
          have h2 : e ∉ step Pt := fun h => hnP (near_of_mem_step h)
          constructor
          · intro h; exact Or.inl (Or.inr (h1.1 h))
          · rintro ((h | h) | ⟨h, -⟩)
            · exact absurd h h2
            · exact h1.2 h
            · exact h
        · have h1 : e ∉ step Pt := fun h => hnP (near_of_mem_step h)
          have h2 : e ∉ step Gt := fun h => hnG (near_of_mem_step h)
          constructor
          · intro h; exact Or.inr ⟨h, hnP, hnG⟩
          · rintro ((h | h) | ⟨h, -⟩)
            · exact absurd h h1
            · exact absurd h h2
            · exact h
    · intro e he
      rw [mem_filter] at he
      obtain ⟨he, hnP, hnG⟩ := he
      rw [hE1] at he
      rcases (step_union sPGO nPGO (e := e)).2 he with h | ⟨g, hg, hge⟩
      · exact absurd h hnP
      · rcases mem_union.1 hg with hg | hg
        · exact absurd ⟨g, hg, hge⟩ hnG
        · obtain ⟨g0, hg0, hgg0⟩ := hO' g hg
          refine ⟨g0, hg0, ?_⟩
          rw [abs_le] at hge hgg0 ⊢
          push_cast
          constructor <;> linarith [hge.1, hge.2, hgg0.1, hgg0.2]

end LakeInf
