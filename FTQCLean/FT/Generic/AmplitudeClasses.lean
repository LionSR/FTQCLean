/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Confined
import FTQCLean.FT.RoutedCP.SharpRates

/-!
# Total amplitudes when a fault makes a class of locations fail

Gottesman, Sections 13.5 and 15.8.3, Lemmas 15.6 and 15.7. The locations are divided into classes,
and a fault at a location counts as a fault at every location of its class. This happens when the
qubits of several locations share a register, on which a fault acts as a whole. The faults in one
class are then not independent, but the total amplitude of the fault paths that are bad after the
enlargement is at most that of the bad fault paths at larger rates: if a class has at most `m`
locations and `(1 + ω) ^ m ≤ 1 + ω' ^ m` with `ω' ≤ 1`, the rate `ω` is replaced by `ω'`.

## Main statements

* `AmplitudeRep.isLocallyBounded_classes`: the sums over the fault paths that meet the same classes.
* `AmplitudeRep.isLocallyBounded_shared`: the same for two kinds of locations, those of one kind
  being divided into classes of at most `m` locations.
* `AmpLE.shared`: **the total amplitude of the bad fault paths** in this case.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5 and 15.8.3, Lemmas 15.6 and 15.7.
-/

open Finset

namespace AmplitudeRep

open CoherentTower NonMarkovianModel

variable {Loc K : Type*} [Fintype Loc] [DecidableEq Loc] [DecidableEq K]

/-- **The rates after every fault is spread over its class** (Lemma 15.7): the sums over the fault
paths that meet the same classes are locally bounded with the rates `ρ'`, if for every nonempty set
`T` of locations of one class the product of the rates `ρ'` over `T` is at least
`∏ (1 + ρ) - 1` over the class. -/
theorem isLocallyBounded_classes {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Loc → K) {ρ ρ' : Loc → ℝ} (hρ : ∀ y, 0 ≤ ρ y)
    (h : ∀ (i : Loc) (T : Finset Loc), i ∈ T → (∀ j ∈ T, c j = c i) →
      ∏ y with c y = c i, (1 + ρ y) - 1 ≤ ∏ j ∈ T, ρ' j)
    {W : Finset Loc → V} (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (fun Ω => ∑ Φ with (univ.filter fun j => ∃ i ∈ Φ, c i = c j) = Ω, W Φ) ρ' := by
  classical
  refine isLocallyBounded_fibre (fun Φ => univ.filter fun j => ∃ i ∈ Φ, c i = c j) (fun T => ?_) hW
  have h1 := hasRepW_subset_attr (fun y => some (c y)) (bad := fun Φ => Φ.image c)
    (fun Φ v => by simp) hρ (T.image c)
  refine (h1.mono subset_rfl ?_).congr fun Φ => if_congr ?_ rfl rfl
  · rw [← prod_fiberwise_of_maps_to (g := c) (t := T.image c) fun j hj => mem_image_of_mem c hj]
    refine prod_le_prod₀ (fun v _ => sub_nonneg.2 (one_le_prod₀ fun y _ =>
      le_add_of_nonneg_right (hρ y))) fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    simp only [Option.some.injEq]
    exact h i _ (mem_filter.2 ⟨hi, rfl⟩) fun j hj => (mem_filter.1 hj).2
  · simp only [subset_iff, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun h j hj => h ⟨j, hj, rfl⟩, fun h v ⟨j, hj, hv⟩ => hv ▸ h hj⟩

/-- **The rates when the locations of a kind share registers** (Gottesman, Section 13.5 with
Lemma 15.7): let every register `reg j` belong to at most `m` locations of the kind `fr`, and let
`(1 + ω) ^ m ≤ 1 + ω' ^ m` with `0 ≤ ω' ≤ 1`. If the weight of the fault paths is locally bounded
with the rates `ω` for the kind `fr` and `q` for the others, it is locally bounded with the rates
`ω'` and `q` after every fault of the kind is spread over the locations of the kind in its
register. -/
theorem isLocallyBounded_shared {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (fr : Loc → Bool) (reg : Loc → K) {m : ℕ}
    (hm : ∀ i, fr i = true → #{j | fr j = true ∧ reg j = reg i} ≤ m) {q ω ω' : ℝ} (hq : 0 ≤ q)
    (hω : 0 ≤ ω) (h0 : 0 ≤ ω') (h1 : ω' ≤ 1) (h : (1 + ω) ^ m ≤ 1 + ω' ^ m) {W : Finset Loc → V}
    (hW : IsLocallyBounded W fun j => if fr j = true then ω else q) :
    IsLocallyBounded (fun Ω => ∑ Φ with (univ.filter fun j => j ∈ Φ ∨ fr j = true ∧ ∃ i ∈ Φ,
      fr i = true ∧ reg i = reg j) = Ω, W Φ) (fun j => if fr j = true then ω' else q) := by
  classical
  let c : Loc → Loc ⊕ K := fun j => if fr j = true then .inr (reg j) else .inl j
  have hc : ∀ i j, c i = c j ↔ i = j ∨ fr j = true ∧ fr i = true ∧ reg i = reg j := by
    intro i j
    by_cases hi : fr i = true <;> by_cases hj : fr j = true
    · simp only [c, hi, hj, ↓reduceIte, Sum.inr.injEq, true_and, iff_or_self]
      rintro rfl
      rfl
    · simp only [c, hi, hj, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, false_and, or_false,
        false_iff]
      rintro rfl
      exact hj hi
    · simp only [c, hi, hj, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, false_and, and_false,
        or_false, false_iff]
      rintro rfl
      exact hi hj
    · simp only [c, hi, hj, ↓reduceIte, Sum.inl.injEq, Bool.false_eq_true, false_and, or_false]
  have h2 := isLocallyBounded_classes c (ρ := fun j => if fr j = true then ω else q)
    (ρ' := fun j => if fr j = true then ω' else q)
    (fun y => by split_ifs <;> assumption) (fun i T hi hT => ?_) hW
  · refine (congrArg (IsLocallyBounded · _) (funext fun Ω => sum_congr (filter_congr fun Φ _ =>
      iff_of_eq (congrArg (· = Ω) (filter_congr fun j _ => ?_))) fun _ _ => rfl)).mp h2
    simp only [hc]
    constructor
    · rintro ⟨i, hi, rfl | ⟨hj, hi', hr⟩⟩
      · exact .inl hi
      · exact .inr ⟨hj, i, hi, hi', hr⟩
    · rintro (hj | ⟨hj, i, hi, hi', hr⟩)
      · exact ⟨j, hj, .inl rfl⟩
      · exact ⟨i, hi, .inr ⟨hj, hi', hr⟩⟩
  by_cases hi' : fr i = true
  · have hT' : ∀ j ∈ T, fr j = true ∧ reg j = reg i := fun j hj => by
      rcases (hc j i).1 (hT j hj) with rfl | ⟨-, h3, h4⟩
      · exact ⟨hi', rfl⟩
      · exact ⟨h3, h4⟩
    have hF : (univ.filter fun y => c y = c i) =
        univ.filter fun j => fr j = true ∧ reg j = reg i := filter_congr fun y _ => by
      rw [hc]
      exact ⟨fun h => h.elim (fun h => ⟨h ▸ hi', congrArg reg h⟩) fun h => h.2,
        fun h => .inr ⟨hi', h⟩⟩
    have hTm : #T ≤ m := (card_le_card fun j hj => mem_filter.2 ⟨mem_univ j, hT' j hj⟩).trans
      (hm i hi')
    rw [prod_congr rfl fun j hj => ite_eq_left (hT' j hj).1, hF,
      prod_congr rfl fun j hj => congrArg (1 + ·) (ite_eq_left (mem_filter.1 hj).2.1),
      prod_const, prod_const]
    calc (1 + ω) ^ #{j | fr j = true ∧ reg j = reg i} - 1 ≤ (1 + ω) ^ m - 1 :=
          sub_le_sub_right (pow_le_pow_right₀ (by linarith) (hm i hi')) 1
      _ ≤ ω' ^ m := by linarith
      _ ≤ ω' ^ #T := pow_le_pow_of_le_one h0 h1 hTm
  · have h3 : ∀ j, c j = c i → j = i := fun j hj =>
      ((hc j i).1 hj).resolve_right fun h => hi' h.1
    have hT' : T = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => h3 j (hT j hj)⟩
    have hF : (univ.filter fun y => c y = c i) = {i} :=
      eq_singleton_iff_unique_mem.2 ⟨by simp, fun j hj => h3 j (mem_filter.1 hj).2⟩
    rw [hT', hF, prod_singleton, prod_singleton]
    simp [hi']

end AmplitudeRep

namespace HilbertMB

universe w

open AmplitudeRep

variable {Loc R : Type} [Fintype Loc] [DecidableEq Loc] [DecidableEq R]

/-- **The total amplitude of the bad fault paths when the locations of a kind share registers**
(Gottesman, Sections 13.5 and 15.8.3): let every register `reg j` belong to at most `m` locations of
the kind `fr`, and let `(1 + ω) ^ m ≤ 1 + ω' ^ m` with `0 ≤ ω' ≤ 1`. If the fault paths outside `𝒢`
have the total amplitude `e` at the rates `ω'` for the kind `fr` and `q` for the others, the fault
paths that lie outside `𝒢` after every fault of the kind is spread over the locations of the kind in
its register have the total amplitude `e` at the rates `ω` and `q`. -/
theorem AmpLE.shared (fr : Loc → Bool) (reg : Loc → R) {m : ℕ}
    (hm : ∀ i, fr i = true → #{j | fr j = true ∧ reg j = reg i} ≤ m) {q ω ω' : ℝ} (hq : 0 ≤ q)
    (hω : 0 ≤ ω) (h0 : 0 ≤ ω') (h1 : ω' ≤ 1) (h : (1 + ω) ^ m ≤ 1 + ω' ^ m)
    {𝒢 : Set (Finset Loc)} {e : ℝ}
    (hA : AmpLE.{w} 𝒢 (fun j => if fr j = true then ω' else q) e) :
    AmpLE.{w} {Φ : Finset Loc | (univ.filter fun j => j ∈ Φ ∨ fr j = true ∧ ∃ i ∈ Φ, fr i = true ∧
      reg i = reg j) ∈ 𝒢} (fun j => if fr j = true then ω else q) e :=
  hA.comap _ fun _ _ _ _ hW => isLocallyBounded_shared fr reg hm hq hω h0 h1 h hW

end HilbertMB
