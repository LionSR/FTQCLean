/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.StableMatching

/-!
# Man-optimality of deferred acceptance and the lone wolf theorem

Continuing `StableMatching` (Gale–Shapley), let `da pm pw` be the matching produced by
men-proposing deferred acceptance.

* `StableMatching.opt_step`: **no man is ever rejected by a stable partner**: if `w` rejects
  `m` during deferred acceptance then no stable matching pairs `m` with `w` (the man `w` keeps
  would form a blocking pair with `w`).
* `StableMatching.da_man_optimal` (Gale–Shapley): every man weakly prefers his deferred
  acceptance partner to his partner in **any** stable matching, and is matched whenever he is
  matched in some stable matching.
* `StableMatching.da_woman_pessimal` (McVitie–Wilson): every woman weakly prefers her partner in
  any stable matching to her deferred acceptance partner, and a woman matched by deferred
  acceptance is matched in every stable matching.
* `StableMatching.lone_wolf` (McVitie–Wilson, the *lone wolf* or *rural hospitals* theorem):
  **all stable matchings match the same men and the same women.**

## References

* D. G. McVitie and L. B. Wilson, *The stable marriage problem*, Comm. ACM 14 (1971).
* A. E. Roth, *The evolution of the labor market for medical interns and residents*,
  J. Polit. Econ. 92 (1984).
-/

open Finset Function

namespace StableMatching

variable {M W : Type*} {pm : M → W → ℕ} {pw : W → M → ℕ}

variable (pm pw) in
/-- A stable matching. -/
def IsStable (μ : M → W → Prop) : Prop := IsMatching μ ∧ ∀ m w, ¬ Blocks pm pw μ m w

variable (pm pw) in
/-- No rejection in `R` separates a stable couple. -/
def Opt (R : Finset (M × W)) : Prop :=
  ∀ m w, (m, w) ∈ R → ∀ μ, IsStable pm pw μ → ¬ μ m w

/-- Rejections never separate stable couples. -/
theorem opt_step [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m)) {R : Finset (M × W)}
    (hR : Opt pm pw R) : Opt pm pw (step pm pw R) := by
  intro m w hmw μ hμ hμmw
  rcases mem_step.1 hmw with h | ⟨-, m', hm', hlt⟩
  · exact hR m w h μ hμ hμmw
  -- `(m', w)` blocks `μ`
  have hnot : ¬ μ m' w := fun h => by
    rw [hμ.1.2 m m' w hμmw h] at hlt; exact lt_irrefl _ hlt
  refine hμ.2 m' w ⟨hnot, fun w' hw' => ?_, fun m'' hm'' => ?_⟩
  · have hne : w ≠ w' := fun e => hnot (e ▸ hw')
    exact lt_of_le_of_ne (hm'.2 w' fun h => hR m' w' h μ hμ hw') fun e => hne (hpm m' e)
  · rwa [hμ.1.2 m'' m w hm'' hμmw]

theorem opt_empty : Opt pm pw (∅ : Finset (M × W)) := by simp [Opt]

variable (pm pw) in
/-- The rejection set at the end of deferred acceptance. -/
noncomputable def daR [Fintype M] [Fintype W] : Finset (M × W) :=
  (step pm pw)^[Classical.choose (exists_fixed (pm := pm) (pw := pw))] ∅

variable (pm pw) in
/-- The men-proposing deferred acceptance matching. -/
def da [Fintype M] [Fintype W] : M → W → Prop := IsProp pm (daR pm pw)

theorem daR_fixed [Fintype M] [Fintype W] : step pm pw (daR pm pw) = daR pm pw :=
  Classical.choose_spec (exists_fixed (pm := pm) (pw := pw))

theorem inv_iter [Fintype M] [Fintype W] (j : ℕ) :
    Inv pm pw ((step pm pw)^[j] (∅ : Finset (M × W))) := by
  induction j with
  | zero => exact inv_empty
  | succ j ih => rw [iterate_succ_apply']; exact inv_step ih

theorem opt_iter [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m)) (j : ℕ) :
    Opt pm pw ((step pm pw)^[j] (∅ : Finset (M × W))) := by
  induction j with
  | zero => exact opt_empty
  | succ j ih => rw [iterate_succ_apply']; exact opt_step hpm ih

theorem da_stable [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m))
    (hpw : ∀ w, Injective (pw w)) : IsStable pm pw (da pm pw) :=
  stable_of_fixed hpm hpw daR_fixed (inv_iter _)

/-- **Man-optimality.** A man matched in some stable matching is matched by deferred
acceptance, to a woman he likes at least as much. -/
theorem da_man_optimal [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m))
    {μ : M → W → Prop} (hμ : IsStable pm pw μ) {m : M} {w : W} (hmw : μ m w) :
    ∃ w₀, da pm pw m w₀ ∧ pm m w₀ ≤ pm m w := by
  have hR : (m, w) ∉ daR pm pw := fun h => opt_iter hpm _ m w h μ hμ hmw
  classical
  obtain ⟨w₀, hw₀, hmin⟩ := exists_min_image (univ.filter fun w' => (m, w') ∉ daR pm pw)
    (pm m) ⟨w, mem_filter.2 ⟨mem_univ _, hR⟩⟩
  have hprop : da pm pw m w₀ :=
    ⟨(mem_filter.1 hw₀).2, fun w' hw' => hmin w' (mem_filter.2 ⟨mem_univ _, hw'⟩)⟩
  exact ⟨w₀, hprop, hprop.2 w hR⟩

/-- **Woman-pessimality.** A woman matched by deferred acceptance is matched in every stable
matching, to a man she likes at least as much. -/
theorem da_woman_pessimal [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m))
    {μ : M → W → Prop} (hμ : IsStable pm pw μ) {m : M} {w : W} (hmw : da pm pw m w) :
    ∃ m', μ m' w ∧ pw w m' ≤ pw w m := by
  by_contra hno
  push Not at hno
  -- then `(m, w)` blocks `μ`
  refine hμ.2 m w ⟨fun h => lt_irrefl _ (hno m h), fun w' hw' => ?_, fun m' hm' => hno m' hm'⟩
  obtain ⟨w₀, hw₀, hle⟩ := da_man_optimal hpm hμ hw'
  have hw₀w : w₀ = w := eq_of_isProp' hpm hw₀ hmw
  subst hw₀w
  have hne : w₀ ≠ w' := fun e => lt_irrefl _ (hno m (e ▸ hw'))
  exact lt_of_le_of_ne hle fun e => hne (hpm m e)

open Classical in
/-- A relation in which every `b` has at most one partner has at most as many `a`s with a
partner as `b`s with a partner. -/
theorem card_dom_le {α β : Type*} [Fintype α] [Fintype β] (ρ : α → β → Prop)
    (huniq : ∀ a₁ a₂ b, ρ a₁ b → ρ a₂ b → a₁ = a₂) :
    #(univ.filter fun a => ∃ b, ρ a b) ≤ #(univ.filter fun b => ∃ a, ρ a b) := by
  set P := univ.filter fun x : α × β => ρ x.1 x.2
  calc #(univ.filter fun a => ∃ b, ρ a b) ≤ #P := by
        refine card_le_card_of_surjOn Prod.fst fun a ha => ?_
        obtain ⟨b, hb⟩ := (mem_filter.1 ha).2
        exact ⟨(a, b), by simpa [P] using hb, rfl⟩
    _ ≤ #(univ.filter fun b => ∃ a, ρ a b) := by
        refine card_le_card_of_injOn Prod.snd (fun x hx => ?_) fun x hx y hy hxy => ?_
        · have := (mem_filter.1 hx).2
          simpa using ⟨x.1, this⟩
        · have h1 := (mem_filter.1 hx).2
          have h2 := (mem_filter.1 hy).2
          have : x.2 = y.2 := hxy
          exact Prod.ext (huniq _ _ _ h1 (this ▸ h2)) this

/-- **The lone wolf theorem.** Every stable matching matches exactly the men and the women that
deferred acceptance matches. -/
theorem matched_eq_da [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m))
    (hpw : ∀ w, Injective (pw w)) {μ : M → W → Prop} (hμ : IsStable pm pw μ) :
    (∀ m, (∃ w, μ m w) ↔ ∃ w, da pm pw m w) ∧ ∀ w, (∃ m, μ m w) ↔ ∃ m, da pm pw m w := by
  classical
  have h0 := da_stable hpm hpw (pm := pm) (pw := pw)
  set Mμ := univ.filter fun m => ∃ w, μ m w
  set M0 := univ.filter fun m => ∃ w, da pm pw m w
  set Wμ := univ.filter fun w => ∃ m, μ m w
  set W0 := univ.filter fun w => ∃ m, da pm pw m w
  have hM : Mμ ⊆ M0 := by
    intro m hm
    obtain ⟨w, hw⟩ := (mem_filter.1 hm).2
    obtain ⟨w₀, hw₀, -⟩ := da_man_optimal hpm hμ hw
    exact mem_filter.2 ⟨mem_univ _, w₀, hw₀⟩
  have hW : W0 ⊆ Wμ := by
    intro w hw
    obtain ⟨m, hm⟩ := (mem_filter.1 hw).2
    obtain ⟨m', hm', -⟩ := da_woman_pessimal hpm hμ hm
    exact mem_filter.2 ⟨mem_univ _, m', hm'⟩
  have c1 : #M0 ≤ #W0 := card_dom_le _ h0.1.2
  have c2 : #Wμ ≤ #Mμ := by
    have := card_dom_le (fun w m => μ m w) fun w₁ w₂ m h₁ h₂ => hμ.1.1 m w₁ w₂ h₁ h₂
    convert this using 1
  have c3 := card_le_card hM
  have c4 := card_le_card hW
  have eM : Mμ = M0 := eq_of_subset_of_card_le hM (by omega)
  have eW : W0 = Wμ := eq_of_subset_of_card_le hW (by omega)
  refine ⟨fun m => ?_, fun w => ?_⟩
  · have := congrArg (m ∈ ·) eM
    simpa [Mμ, M0] using this
  · have := congrArg (w ∈ ·) eW
    simpa [Wμ, W0] using this.symm

/-- **The lone wolf (rural hospitals) theorem.** Any two stable matchings match the same men
and the same women. -/
theorem lone_wolf [Finite M] [Finite W] (hpm : ∀ m, Injective (pm m))
    (hpw : ∀ w, Injective (pw w)) {μ ν : M → W → Prop} (hμ : IsStable pm pw μ)
    (hν : IsStable pm pw ν) :
    (∀ m, (∃ w, μ m w) ↔ ∃ w, ν m w) ∧ ∀ w, (∃ m, μ m w) ↔ ∃ m, ν m w := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite W
  exact ⟨fun m => ((matched_eq_da hpm hpw hμ).1 m).trans ((matched_eq_da hpm hpw hν).1 m).symm,
    fun w => ((matched_eq_da hpm hpw hμ).2 w).trans ((matched_eq_da hpm hpw hν).2 w).symm⟩

end StableMatching
