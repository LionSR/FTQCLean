/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Confined
import FTQCLean.FT.NearestNeighbor.Routed.SharpRates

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
* `AmpLE.extend`: the total amplitude of the bad fault paths of a circuit with more locations.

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

/-- **The total amplitude of the bad fault paths with more locations** (Gottesman, Section 15.8.3):
let `f` embed the locations of a circuit in those of a larger one, and let `X` be some of the other
locations. The fault paths with a fault in `X` or whose part in the given circuit lies outside `𝒢`
have the total amplitude `∏ (1 + ρ' x) (1 + e) - 1`, if those of the given circuit outside `𝒢`
have the total amplitude `e` at the same rates. -/
theorem AmpLE.extend {Loc' : Type} [Fintype Loc'] [DecidableEq Loc'] (f : Loc ↪ Loc')
    {X : Finset Loc'} (hX : ∀ x ∈ X, ∀ l, f l ≠ x) {ρ : Loc → ℝ} {ρ' : Loc' → ℝ}
    (h0 : ∀ l, 0 ≤ ρ' l) (hρ : ∀ l, ρ' (f l) = ρ l) {𝒢 : Set (Finset Loc)} {e : ℝ}
    (hA : AmpLE.{w} 𝒢 ρ e) :
    AmpLE.{w} {Φ : Finset Loc' | Disjoint Φ X ∧ (univ.filter fun l => f l ∈ Φ) ∈ 𝒢} ρ'
      ((∏ x ∈ X, (1 + ρ' x)) * (1 + e) - 1) := by
  classical
  intro V _ _ W hW
  set C := ∏ x ∈ X, (1 + ρ' x) with hC
  have hC1 : 0 < C := prod_pos fun x _ => by linarith [h0 x]
  let bad : Finset Loc' → Finset Loc := fun Φ => univ.filter fun l => f l ∈ Φ
  let χ : Finset Loc' → ℝ := fun Φ => ∏ x ∈ X, (1 - if x ∈ Φ then 1 else 0)
  have hχ : ∀ Φ, χ Φ = if Disjoint Φ X then 1 else 0 := fun Φ => by
    split_ifs with h
    · exact prod_eq_one fun x hx => by
        rw [ite_eq_right fun h' => disjoint_left.1 h h' hx, sub_zero]
    · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h
      exact prod_eq_zero hx' (by rw [ite_eq_left hx, sub_self])
  have hd : (X : Set Loc').PairwiseDisjoint fun x => ({x} : Finset Loc') :=
    fun x _ y _ h => disjoint_singleton.2 h
  -- the fault paths with a fault in `X`
  have h1 : ‖∑ Φ, (1 - χ Φ) • W Φ‖ ≤ C - 1 := norm_sum_smul_le_of_hasRepW hW
    (hasRepW_one_sub_prod X (fun x _ => hasRepW_mem ρ' x) hd h0)
  -- the others
  let W' : Finset Loc → V := fun Ω => C⁻¹ • ∑ Φ with bad Φ = Ω, χ Φ • W Φ
  have hW' : IsLocallyBounded W' ρ := fun T => by
    have h2 : HasRepW ρ' (T.biUnion fun l => {f l})
        (fun Φ => ∏ l ∈ T, if f l ∈ Φ then (1 : ℝ) else 0) (∏ l ∈ T, ρ l) :=
      HasRepW.prod T (fun l _ => hρ l ▸ hasRepW_mem ρ' (f l))
        (fun l _ l' _ h => disjoint_singleton.2 fun h' => h (f.injective h')) h0
    have h3 : HasRepW ρ' (X.biUnion fun x => {x}) χ C := HasRepW.prod X
      (fun x _ => (hasRepW_one.sub (hasRepW_mem ρ' x) h0).mono (empty_union _).subset le_rfl) hd h0
    have h4 := norm_sum_smul_le_of_hasRepW hW (h2.mul h3 (disjoint_left.2 fun y hy hy' => by
      obtain ⟨l, -, hl⟩ := mem_biUnion.1 hy
      obtain ⟨x, hx, hx'⟩ := mem_biUnion.1 hy'
      exact hX x hx l ((mem_singleton.1 hl).symm.trans (mem_singleton.1 hx'))) h0)
    have h5 : ∑ Ω with T ⊆ Ω, W' Ω =
        C⁻¹ • ∑ Φ, ((∏ l ∈ T, if f l ∈ Φ then (1 : ℝ) else 0) * χ Φ) • W Φ := by
      rw [← smul_sum, ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := bad)
        fun _ _ => mem_univ _, sum_filter]
      refine congrArg _ (sum_congr rfl fun Ω _ => ?_)
      have h6 : ∀ Φ, bad Φ = Ω → (∏ l ∈ T, if f l ∈ Φ then (1 : ℝ) else 0) =
          if T ⊆ Ω then 1 else 0 := by
        rintro Φ rfl
        split_ifs with h
        · exact prod_eq_one fun l hl => ite_eq_left (mem_filter.1 (h hl)).2
        · obtain ⟨l, hl, hl'⟩ := not_subset.1 h
          exact prod_eq_zero hl (ite_eq_right fun h' => hl' (mem_filter.2 ⟨mem_univ l, h'⟩))
      split_ifs with h
      · refine sum_congr rfl fun Φ hΦ => ?_
        rw [h6 Φ (mem_filter.1 hΦ).2, ite_eq_left h, one_mul]
      · refine (sum_eq_zero fun Φ hΦ => ?_).symm
        rw [h6 Φ (mem_filter.1 hΦ).2, ite_eq_right h, zero_mul, zero_smul]
    rw [h5, norm_smul, norm_inv, Real.norm_of_nonneg hC1.le, inv_mul_le_iff₀ hC1, mul_comm]
    exact h4
  have h2 : ‖∑ Φ with bad Φ ∉ 𝒢, χ Φ • W Φ‖ ≤ C * e := by
    have h3 := hA V W' hW'
    rw [← smul_sum, norm_smul, norm_inv, Real.norm_of_nonneg hC1.le, inv_mul_le_iff₀ hC1] at h3
    refine le_of_eq_of_le (congrArg norm ?_) h3
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => bad Φ ∉ 𝒢)
      (t := univ.filter fun Ω => Ω ∉ 𝒢) (g := bad) fun Φ hΦ => by simpa using hΦ]
    refine sum_congr rfl fun Ω hΩ => sum_congr ?_ fun _ _ => rfl
    rw [filter_filter]
    exact filter_congr fun Φ _ =>
      ⟨fun h => h.2, fun h => ⟨fun h' => (mem_filter.1 hΩ).2 (h ▸ h'), h⟩⟩
  have h3 : C - 1 + C * e = C * (1 + e) - 1 := by ring
  rw [← h3]
  refine le_of_eq_of_le (congrArg norm ?_) ((norm_add_le _ _).trans (add_le_add h1 h2))
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun Φ _ => ?_
  rw [hχ]
  by_cases h : Disjoint Φ X <;> by_cases h' : bad Φ ∈ 𝒢 <;> simp [h, h', bad] at h' ⊢

end HilbertMB
