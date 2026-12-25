/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDistanceDual

/-!
# Local testability of the classical Tanner code on the square complex

The classical code `T(G₀^□, C_A ⊗ C_B)` (Dinur, Evra, Livne, Lubotzky, Mozes) consists of the words
on the squares of the left-right Cayley complex whose local view at every vertex of types `00` and
`11` lies in `C_A ⊗ C_B`. The tester picks a random such vertex and checks the local view.

Following Leverrier–Zémor (§4.4), the mismatch vector of the local corrections is a low-weight
word of `C_X ⊆ C_Z^⊥`. The reduction step of the distance proof
(`QuantumTanner.exists_reduce_genView`) then splits it into local generators. Each local
generator is used to correct one local view, and the corrected views glue to a global
codeword. Each reduction step removes at least one unit of weight. So the number of corrected
vertices is at most the weight of the mismatch vector, which is at most `Δ²` times the number
of rejecting vertices.

## Main results

* `QuantumTanner.ltcCode`: the classical Tanner code on the generator vertices.
* `QuantumTanner.exists_decomp`: low-weight words of `C_Z^⊥` are sums of local generators,
  with at most as many generators as their weight.
* `QuantumTanner.exists_ltcCode_close`: **local testability**, close-word form: if the rejecting
  set `T` is small (`|A||B||T| ≤ W`), then `d(x, ltcCode) ≤ |A||B|(1 + |A||B|)|T|`.
* `QuantumTanner.ltc_soundness`: the soundness inequality
  `W · d(x, ltcCode) ≤ (W |A||B| (1 + |A||B|) + |G| |A|² |B|²) · |T|`, valid for every word.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §4.4.
* I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant rate,
  distance, and locality*, STOC 2022.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### Placing arrays at generator vertices -/

/-- Placing an array at a generator vertex: type `00` for `false`, type `11` for `true`. -/
def placeG (t : Bool × G) : (A × B → F2) →ₗ[F2] (Sq A B → F2) :=
  bif t.1 then place (L11 A B) t.2 else place (L00 A B) t.2

theorem hammingNorm_sub_placeG (t : Bool × G) (x : Sq A B → F2) (c : A × B → F2) :
    hammingNorm (x - placeG t c) + hammingNorm (genView x t) =
      hammingNorm x + hammingNorm (genView x t - c) := by
  rcases t with ⟨_ | _, h⟩
  · exact hammingNorm_sub_place isChart_00 h x c
  · exact hammingNorm_sub_place isChart_11 h x c

theorem hammingNorm_placeG (t : Bool × G) (c : A × B → F2) :
    hammingNorm (placeG t c) = hammingNorm c := by
  have h := hammingNorm_sub_placeG t 0 c
  have h0 : genView (0 : Sq A B → F2) t = 0 := by
    rcases t with ⟨_ | _, h⟩ <;> rfl
  rw [h0, zero_sub, zero_sub, hammingNorm_neg, hammingNorm_neg] at h
  simpa using h

theorem hammingNorm_placeG_le (t : Bool × G) (c : A × B → F2) :
    hammingNorm (placeG t c) ≤ A.card * B.card := by
  rw [hammingNorm_placeG]
  calc hammingNorm c ≤ Fintype.card (A × B) := by
        unfold hammingNorm; exact Finset.card_le_univ _
    _ = A.card * B.card := by simp

omit [Group G] in
/-- Summing the placements of all local views of one type recovers the word. -/
theorem sum_place_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (x : Sq A B → F2) : ∑ h, place L h (view s h x) = x := by
  funext q
  rw [Finset.sum_apply]
  simp only [place_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, view]
  rw [hs.eq q]

omit [Group G] in
/-- The local view of a sum of placements at the same type is the array placed there. -/
theorem view_sum_place {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (u : G → A × B → F2) (h : G) : view s h (∑ h', place L h' (u h')) = u h := by
  funext p
  simp only [view, Finset.sum_apply, place_apply, hs.label h p, hs.coords h p]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_placeG (u : Bool × G → A × B → F2) :
    ∑ t, placeG t (u t) =
      ∑ h, place (L00 A B) h (u (false, h)) + ∑ h, place (L11 A B) h (u (true, h)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [placeG, Bool.cond_true, Bool.cond_false]
  abel

omit [Group G] [Fintype G] [DecidableEq G] in
theorem two_mul_eq_zero (x : Sq A B → F2) : x + x = 0 := by
  funext q
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x q = a
  fin_cases a <;> rfl

theorem sum_placeG_genView (x : Sq A B → F2) : ∑ t, placeG t (genView x t) = 0 := by
  rw [sum_placeG]
  simp only [genView, Bool.cond_true, Bool.cond_false]
  rw [sum_place_view isChart_00, sum_place_view isChart_11, two_mul_eq_zero]

/-! ### The classical Tanner code -/

omit [Fintype G] [DecidableEq G] in
theorem genView_add (x y : Sq A B → F2) (t : Bool × G) :
    genView (x + y) t = genView x t + genView y t := by
  rcases t with ⟨_ | _, h⟩ <;> rfl

omit [Fintype G] [DecidableEq G] in
theorem genView_smul (a : F2) (x : Sq A B → F2) (t : Bool × G) :
    genView (a • x) t = a • genView x t := by
  rcases t with ⟨_ | _, h⟩ <;> rfl

omit [Fintype G] [DecidableEq G] in
theorem genView_neg (x : Sq A B → F2) (t : Bool × G) :
    genView (-x) t = -genView x t := by
  rcases t with ⟨_ | _, h⟩ <;> rfl

omit [Fintype G] [DecidableEq G] in
theorem genView_sub (x y : Sq A B → F2) (t : Bool × G) :
    genView (x - y) t = genView x t - genView y t := by
  rcases t with ⟨_ | _, h⟩ <;> rfl

variable (CA : LinearCode F2 A) (CB : LinearCode F2 B)

/-- **The classical Tanner code** `T(G₀^□, C_A ⊗ C_B)`: words whose local view at every vertex of
types `00` and `11` lies in `C_A ⊗ C_B`. -/
def ltcCode : Submodule F2 (Sq A B → F2) where
  carrier := {x | ∀ t, genView x t ∈ productCode CA CB}
  add_mem' {x y} hx hy t := by
    rw [genView_add]; exact Submodule.add_mem _ (hx t) (hy t)
  zero_mem' t := by
    have : genView (0 : Sq A B → F2) t = 0 := by rcases t with ⟨_ | _, h⟩ <;> rfl
    rw [this]; exact Submodule.zero_mem _
  smul_mem' a {x} hx t := by
    rw [genView_smul]; exact Submodule.smul_mem _ a (hx t)

variable {CA CB}

omit [Fintype G] [DecidableEq G] in
theorem mem_ltcCode {x : Sq A B → F2} :
    x ∈ ltcCode CA CB ↔ ∀ t, genView x t ∈ productCode CA CB := Iff.rfl

theorem placeG_mem_C_X {c : A × B → F2} (hc : c ∈ productCode CA CB) (t : Bool × G) :
    placeG t c ∈ (code CA CB).C_X := by
  rcases t with ⟨_ | _, h⟩
  · exact place_mem_C_X_00 hc h
  · exact place_mem_C_X_11 hc h

theorem sum_placeG_mem_C_X {u : Bool × G → A × B → F2} (hu : ∀ t, u t ∈ productCode CA CB) :
    ∑ t, placeG t (u t) ∈ (code CA CB).C_X :=
  Submodule.sum_mem _ fun t _ => placeG_mem_C_X (hu t) t

/-! ### Decomposition into local generators -/

/-- **Low-weight words of `C_Z^⊥` are sums of local generators** (iterating the reduction step
of the distance proof): a word of weight at most `W` is a sum of placed codewords of
`C_A ⊗ C_B`, using at most as many generator vertices as its weight. -/
theorem exists_decomp {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (A.card + B.card) * κ ≤ w')
    (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
    (hw0 : 0 < w)
    (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
    (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
    (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
    (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ))
    {z : Sq A B → F2} (hz : z ∈ (code CA CB).C_Z.dual) (hzW : hammingNorm z ≤ W) :
    ∃ y : Bool × G → A × B → F2, (∀ t, y t ∈ productCode CA CB) ∧
      z = ∑ t, placeG t (y t) ∧ #{t | y t ≠ 0} ≤ hammingNorm z := by
  induction hn : hammingNorm z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  by_cases hz0 : z = 0
  · refine ⟨0, fun _ => Submodule.zero_mem _, ?_, by simp⟩
    rw [hz0]; simp
  obtain ⟨t, c, hc, hlt⟩ := exists_reduce_genView hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd
    hpunct hd' hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 hz hz0 hzW
  have hw := hammingNorm_sub_placeG t z c
  have hz' : z - placeG t c ∈ (code CA CB).C_Z.dual :=
    Submodule.sub_mem _ hz ((code CA CB).orth (placeG_mem_C_X hc t))
  obtain ⟨y', hy', hsum, hcard⟩ := ih _ (by omega) hz' (by omega) rfl
  refine ⟨y' + (Pi.single t c : Bool × G → A × B → F2), fun s => ?_, ?_, ?_⟩
  · rcases eq_or_ne s t with rfl | hst
    · simpa using Submodule.add_mem _ (hy' s) hc
    · simpa [Pi.single_eq_of_ne hst] using hy' s
  · have e : ∑ s, placeG s ((y' + (Pi.single t c : Bool × G → A × B → F2)) s) =
        ∑ s, placeG s (y' s) + placeG t c := by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single t (fun s _ hst => by simp [Pi.single_eq_of_ne hst]) (by simp)]
      simp
    rw [e, ← hsum]; abel
  · calc #{s | (y' + (Pi.single t c : Bool × G → A × B → F2)) s ≠ 0} ≤
        #(insert t (Finset.univ.filter fun s => y' s ≠ 0)) := by
          refine Finset.card_le_card fun s hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rcases eq_or_ne s t with rfl | hst
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            simpa [Pi.single_eq_of_ne hst] using hs
      _ ≤ #{s | y' s ≠ 0} + 1 := Finset.card_insert_le _ _
      _ ≤ n := by omega

/-! ### Local testability -/

omit [Group G] [Fintype G] [DecidableEq G] in
theorem hammingNorm_sum_le {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ)
    (f : κ → ι → F2) : hammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Gluing**: arrays of `C_A ⊗ C_B` at the generator vertices whose placements sum to zero
are the local views of a word of the classical Tanner code, namely the sum of the type-`00`
placements. -/
theorem glue_mem_ltcCode {u : Bool × G → A × B → F2} (hu : ∀ t, u t ∈ productCode CA CB)
    (h0 : ∑ t, placeG t (u t) = 0) :
    ∑ h, place (L00 A B) h (u (false, h)) ∈ ltcCode CA CB := by
  rw [sum_placeG] at h0
  have h11 : ∑ h, place (L11 A B) h (u (true, h)) = -∑ h, place (L00 A B) h (u (false, h)) :=
    eq_neg_of_add_eq_zero_right h0
  rw [mem_ltcCode]
  rintro ⟨_ | _, h⟩
  · have e0 : genView (∑ h, place (L00 A B) h (u (false, h))) (false, h) =
        view sq00 h (∑ h, place (L00 A B) h (u (false, h))) := rfl
    rw [e0, view_sum_place isChart_00]; exact hu _
  · have e1 : genView (∑ h, place (L00 A B) h (u (false, h))) (true, h) =
        view sq11 h (∑ h, place (L00 A B) h (u (false, h))) := rfl
    rw [e1]
    have e : view sq11 h (∑ h, place (L00 A B) h (u (false, h))) =
        -view sq11 h (∑ h, place (L11 A B) h (u (true, h))) := by
      rw [h11]; funext p; simp [view]
    rw [e, view_sum_place isChart_11]
    exact Submodule.neg_mem _ (hu _)

/-- **Local testability of the classical Tanner code** (Leverrier–Zémor §4.4, Claims 22–23).
Let `T` contain every generator vertex at which the local view of `x` is not in `C_A ⊗ C_B`.
If `|A||B||T| ≤ W`, then `x` is within distance `|A||B|(1 + |A||B|)|T|` of the code. -/
theorem exists_ltcCode_close {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (A.card + B.card) * κ ≤ w')
    (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
    (hw0 : 0 < w)
    (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
    (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
    (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
    (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ))
    (x : Sq A B → F2) (T : Finset (Bool × G)) (hT : ∀ t ∉ T, genView x t ∈ productCode CA CB)
    (hTW : A.card * B.card * T.card ≤ W) :
    ∃ g ∈ ltcCode CA CB,
      hammingNorm (x - g) ≤ A.card * B.card * (1 + A.card * B.card) * T.card := by
  classical
  -- local corrections and the mismatch vector
  set c : Bool × G → A × B → F2 := fun t =>
    if genView x t ∈ productCode CA CB then genView x t else 0 with hc_def
  have hc : ∀ t, c t ∈ productCode CA CB := fun t => by
    simp only [hc_def]; split_ifs with h
    · exact h
    · exact Submodule.zero_mem _
  have hcT : ∀ t ∉ T, c t = genView x t := fun t ht => by
    simp only [hc_def, hT t ht, ↓reduceIte]
  set z := ∑ t, placeG t (genView x t - c t) with hz_def
  have hz_eq : z = -∑ t, placeG t (c t) := by
    simp only [hz_def, map_sub, Finset.sum_sub_distrib, sum_placeG_genView, zero_sub]
  have hzX : z ∈ (code CA CB).C_X := by
    rw [hz_eq]; exact Submodule.neg_mem _ (sum_placeG_mem_C_X hc)
  have hzW : hammingNorm z ≤ A.card * B.card * T.card := by
    have hz' : z = ∑ t ∈ T, placeG t (genView x t - c t) := by
      rw [hz_def]
      refine (Finset.sum_subset (Finset.subset_univ T) fun t _ ht => ?_).symm
      rw [hcT t ht, sub_self, map_zero]
    rw [hz']
    calc hammingNorm (∑ t ∈ T, placeG t (genView x t - c t))
        ≤ ∑ t ∈ T, hammingNorm (placeG t (genView x t - c t)) := hammingNorm_sum_le _ _
      _ ≤ ∑ _t ∈ T, A.card * B.card := Finset.sum_le_sum fun t _ => hammingNorm_placeG_le _ _
      _ = A.card * B.card * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- decompose the mismatch into local generators
  obtain ⟨y, hy, hzy, hycard⟩ := exists_decomp hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct hd'
    hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 ((code CA CB).orth hzX) (hzW.trans hTW)
  -- corrected local views glue to a codeword
  set c' : Bool × G → A × B → F2 := fun t => c t + y t with hc'_def
  have hc' : ∀ t, c' t ∈ productCode CA CB := fun t => Submodule.add_mem _ (hc t) (hy t)
  have hsum : ∑ t, placeG t (c' t) = 0 := by
    simp only [hc'_def, map_add, Finset.sum_add_distrib, ← hzy, hz_eq, add_neg_cancel]
  refine ⟨_, glue_mem_ltcCode hc' hsum, ?_⟩
  set g := ∑ h, place (L00 A B) h (c' (false, h))
  -- the distance is read off at the vertices of type `00`
  have hview : ∀ h, view sq00 h (x - g) = genView x (false, h) - c' (false, h) := fun h => by
    have : view sq00 h (x - g) = view sq00 h x - view sq00 h g := by funext p; rfl
    rw [this, view_sum_place isChart_00]; rfl
  set P : Finset G := Finset.univ.filter fun h => (false, h) ∈ T ∨ y (false, h) ≠ 0
  have hzero : ∀ h ∉ P, view sq00 h (x - g) = 0 := fun h hh => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_or, ne_eq, not_not] at hh
    rw [hview]
    simp only [hc'_def, hcT _ hh.1, hh.2, add_zero, sub_self]
  have hP : P.card ≤ T.card + #{t | y t ≠ 0} := by
    calc P.card = (P.map ⟨fun h => (false, h), fun a b hab => by simpa using hab⟩).card :=
          (Finset.card_map _).symm
      _ ≤ (T ∪ Finset.univ.filter fun t => y t ≠ 0).card := Finset.card_le_card (by
          intro t ht
          simp only [Finset.mem_map, P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨h, hh, rfl⟩ := ht
          exact Finset.mem_union.2
            (hh.imp id fun h' => Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
      _ ≤ _ := Finset.card_union_le _ _
  rw [← sum_univ_hammingNorm_view isChart_00]
  calc ∑ h, hammingNorm (view sq00 h (x - g))
      = ∑ h ∈ P, hammingNorm (view sq00 h (x - g)) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun h _ hh => ?_).symm
        rw [hzero h hh]; simp
    _ ≤ ∑ _h ∈ P, A.card * B.card :=
        Finset.sum_le_sum fun h _ => by
          calc hammingNorm (view sq00 h (x - g)) ≤ Fintype.card (A × B) := by
                unfold hammingNorm; exact Finset.card_le_univ _
            _ = A.card * B.card := by simp
    _ = A.card * B.card * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ A.card * B.card * (T.card + A.card * B.card * T.card) :=
        Nat.mul_le_mul_left _ (hP.trans (Nat.add_le_add_left (hycard.trans hzW) _))
    _ = A.card * B.card * (1 + A.card * B.card) * T.card := by ring

/-- **Soundness of the local tester** (Leverrier–Zémor §4.4, eqs. (12)–(13)): for every word
`x` and every set `T` containing the rejecting generator vertices,
`W · d(x, C) ≤ (W |A||B| (1 + |A||B|) + |G| |A|² |B|²) · |T|`. Since the tester samples one of the
`2|G|` generator vertices, the rejection probability is at least a constant times `d(x, C) / n`
for `W = Θ(|G|)`. -/
theorem ltc_soundness {Δ d w κ d₁ d' w' m₀ W : ℕ} {lam : ℝ}
    (hΔA : A.card ≤ Δ) (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (A.card + B.card) * κ ≤ w')
    (hdec : 3 * ((A.card + B.card) * κ) + 2 * (d₁ * (A.card + B.card)) < m₀ * (d - κ))
    (hw0 : 0 < w)
    (hC1 : 4 * Δ * W ≤ (d - κ) * d * Fintype.card G)
    (hC2 : 4 * Δ ^ 2 * W ≤ w * d * Fintype.card G)
    (hC3 : 16 * lam ^ 4 ≤ (w : ℝ) ^ 2)
    (hC4 : 64 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ))
    (x : Sq A B → F2) (T : Finset (Bool × G)) (hT : ∀ t ∉ T, genView x t ∈ productCode CA CB) :
    ∃ g ∈ ltcCode CA CB, W * hammingNorm (x - g) ≤
      (W * (A.card * B.card * (1 + A.card * B.card)) +
        Fintype.card G * (A.card * B.card) * (A.card * B.card)) * T.card := by
  by_cases hTW : A.card * B.card * T.card ≤ W
  · obtain ⟨g, hg, hd⟩ := exists_ltcCode_close hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct
      hd' hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5 x T hT hTW
    refine ⟨g, hg, ?_⟩
    calc W * hammingNorm (x - g) ≤ W * (A.card * B.card * (1 + A.card * B.card) * T.card) :=
          Nat.mul_le_mul_left _ hd
      _ ≤ _ := by nlinarith [Nat.zero_le (Fintype.card G * (A.card * B.card) *
          (A.card * B.card) * T.card)]
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    push Not at hTW
    have hx : hammingNorm x ≤ Fintype.card G * (A.card * B.card) := by
      calc hammingNorm x ≤ Fintype.card (Sq A B) := by
            unfold hammingNorm; exact Finset.card_le_univ _
        _ = Fintype.card G * (A.card * B.card) := by simp
    rw [sub_zero]
    calc W * hammingNorm x ≤ (A.card * B.card * T.card) * (Fintype.card G * (A.card * B.card)) :=
          Nat.mul_le_mul hTW.le hx
      _ ≤ _ := by nlinarith [Nat.zero_le (W * (A.card * B.card * (1 + A.card * B.card)) *
          T.card)]

end QuantumTanner
