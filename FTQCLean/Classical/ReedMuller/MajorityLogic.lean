/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.Basic

/-!
# Majority-logic decoding of Reed–Muller codes

Reed's decoder recovers a codeword `f ∈ R(r, m)` from `f + e` whenever `2 wt(e) 2^r < 2^m`, that
is, up to half the minimum distance `2^{m-r}` (`ReedMuller.decode_eq`).

**Derivatives.** For a set `S` of variables, the discrete derivative
`Δ_S g (x) = ∑_{y ⊆ S} g (x + y)` sums `g` over the subcube through `x` in the directions `S`
(`ReedMuller.deriv`). On a monomial with `|T| ≤ |S|` it is the constant `[T = S]`
(`ReedMuller.deriv_monomial`): if `T = S` exactly one point of the cube makes all factors `1`;
otherwise some direction `a ∈ S ∖ T` is invisible to the monomial and the points pair up. So
for `f ∈ R(r, m)` and `|S| = r`, `Δ_S f` is the constant coefficient `c_S` of `x_S` in `f`
(`ReedMuller.deriv_const`), and `f - ∑_{|S| = r} c_S x_S ∈ R(r - 1, m)`
(`ReedMuller.sub_top_mem`).

**Votes.** The cubes through the `2^{m - r}` points `w` with `w_S = 1` are disjoint, so the
votes `Δ_S (f + e) (w)` are wrong at most `wt(e)` times (`ReedMuller.card_wrong_le`) and the
majority recovers `c_S` (`ReedMuller.maj_eq`). The decoder peels off the top degree and recurses
on `R(r - 1, m)`, where the same error is within the larger decoding radius.

## References

* I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*, IRE Trans.
  Inf. Theory 4, 38 (1954).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 13 §6.
-/

open Finset Function Module

namespace ReedMuller

variable {m : ℕ}

/-- The vectors supported in `S`. -/
def cube (S : Finset (Fin m)) : Finset (Fin m → ZMod 2) := {y | ∀ i ∉ S, y i = 0}

/-- The discrete derivative `Δ_S g (x) = ∑_{y ⊆ S} g (x + y)`, linear in `g`. -/
def deriv (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun g := ∑ y ∈ cube S, g (x + y)
  map_add' g g' := by simp [Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.mul_sum]

theorem deriv_apply (S : Finset (Fin m)) (x : Fin m → ZMod 2) (g : (Fin m → ZMod 2) → ZMod 2) :
    deriv S x g = ∑ y ∈ cube S, g (x + y) := rfl

theorem add_add_self (u v : Fin m → ZMod 2) : u + v + v = u := by
  ext i
  simp only [Pi.add_apply]
  generalize u i = a; generalize v i = b; revert a b; decide

/-- A derivative along `S` of a monomial in at most `|S|` variables is `[T = S]`. -/
theorem deriv_monomial {S T : Finset (Fin m)} (hTS : #T ≤ #S) (x : Fin m → ZMod 2) :
    deriv S x (reedMullerMonomial T) = if T = S then 1 else 0 := by
  rw [deriv_apply]
  split_ifs with hT
  · subst hT
    set y₀ : Fin m → ZMod 2 := fun i => if i ∈ T then 1 + x i else 0
    have hy₀ : y₀ ∈ cube T := by simp +contextual [cube, y₀]
    have h : ∀ y ∈ cube T, reedMullerMonomial T (x + y) = if y₀ = y then 1 else 0 := by
      intro y hy
      simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [reedMullerMonomial_apply]
      split_ifs with h
      · subst h
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Pi.add_apply, y₀, hi, ite_true]
        generalize x i = u; revert u; decide
      · obtain ⟨i, hi⟩ : ∃ i, y₀ i ≠ y i := by
          by_contra hc
          push Not at hc
          exact h (funext hc)
        by_cases hiT : i ∈ T
        · refine Finset.prod_eq_zero hiT ?_
          simp only [y₀, hiT, ite_true] at hi
          simp only [Pi.add_apply]
          revert hi; generalize x i = u; generalize y i = v; revert u v; decide
        · exact absurd (by simp [y₀, hiT, hy i hiT]) hi
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
    simp [hy₀]
  · obtain ⟨a, haS, haT⟩ : ∃ a ∈ S, a ∉ T := by
      by_contra hc
      push Not at hc
      exact hT (Finset.eq_of_subset_of_card_le hc hTS).symm
    set e : Fin m → ZMod 2 := Pi.single a 1
    have hinv : ∀ y, reedMullerMonomial T (x + (y + e)) = reedMullerMonomial T (x + y) := by
      intro y
      simp only [reedMullerMonomial_apply, Pi.add_apply]
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ≠ a := fun h => haT (h ▸ hi)
      simp [e, this]
    rw [← Finset.sum_filter_add_sum_filter_not (cube S) (fun y => y a = 0)]
    have hpair : ∑ y ∈ (cube S).filter (fun y => ¬ y a = 0), reedMullerMonomial T (x + y) =
        ∑ y ∈ (cube S).filter (fun y => y a = 0), reedMullerMonomial T (x + y) := by
      refine Finset.sum_nbij' (· + e) (· + e) ?_ ?_ (fun y _ => add_add_self y e)
        (fun y _ => add_add_self y e) (fun y _ => ?_)
      · intro y hy
        simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨fun i hi => ?_, ?_⟩
        · have : i ≠ a := fun h => hi (h ▸ haS)
          simp [e, this, hy.1 i hi]
        · have h1 : y a = 1 := by
            have := hy.2; revert this; generalize y a = u; revert u; decide
          simp only [e, Pi.add_apply, Pi.single_eq_same, h1]; decide
      · intro y hy
        simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨fun i hi => ?_, ?_⟩
        · have : i ≠ a := fun h => hi (h ▸ haS)
          simp [e, this, hy.1 i hi]
        · simp [e, hy.2]
      · exact (hinv y).symm
    rw [hpair, ← two_mul]
    exact mul_eq_zero_of_left rfl _

/-- On `R(r, m)` the derivative along `r` variables is constant. -/
theorem deriv_const {r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller r m)
    {S : Finset (Fin m)} (hS : #S = r) (x : Fin m → ZMod 2) :
    deriv S x f = deriv S 0 f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, rfl⟩ := hg
    rw [deriv_monomial (by simp only [Set.mem_ofPred_eq] at hT; omega),
      deriv_monomial (by simp only [Set.mem_ofPred_eq] at hT; omega)]
  | zero => simp
  | add g g' _ _ hg hg' => rw [map_add, map_add, hg, hg']
  | smul a g _ hg => rw [map_smul, map_smul, hg]

/-- The top-degree part `∑_{|S| = r} c_S x_S`. -/
def top (r : ℕ) (c : Finset (Fin m) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  ∑ S ∈ (univ.filter fun S : Finset (Fin m) => #S = r), c S • reedMullerMonomial S

/-- The code of degree one less, with `R(-1, m) = 0`. -/
def lower : ℕ → (m : ℕ) → LinearCode (ZMod 2) (Fin m → ZMod 2)
  | 0, _ => ⊥
  | r + 1, m => reedMuller r m

/-- Removing the top-degree part read off by the derivatives lowers the degree. -/
theorem sub_top_mem {r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller r m) :
    f - top r (fun S => deriv S 0 f) ∈ lower r m := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, rfl⟩ := hg
    simp only [Set.mem_ofPred_eq] at hT
    have htop : top r (fun S => deriv S 0 (reedMullerMonomial T)) =
        if #T = r then reedMullerMonomial T else 0 := by
      rw [top]
      rw [Finset.sum_congr rfl fun S hS => by
        rw [deriv_monomial (by simp only [Finset.mem_filter] at hS; omega)]]
      simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq]
      simp
    rw [htop]
    split_ifs with h
    · rw [sub_self]; exact Submodule.zero_mem _
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [lower, sub_zero]
      exact reedMullerMonomial_mem_reedMuller (by omega)
  | zero => simp [top]
  | add g g' _ _ hg hg' =>
    have : g + g' - top r (fun S => deriv S 0 (g + g')) =
        (g - top r (fun S => deriv S 0 g)) + (g' - top r (fun S => deriv S 0 g')) := by
      simp only [top, map_add, add_smul, Finset.sum_add_distrib]
      abel
    rw [this]
    exact Submodule.add_mem _ hg hg'
  | smul a g _ hg =>
    have : a • g - top r (fun S => deriv S 0 (a • g)) = a • (g - top r (fun S => deriv S 0 g)) := by
      simp only [top, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum, smul_sub]
    rw [this]
    exact Submodule.smul_mem _ a hg

/-- Representatives of the cosets of the cube: the points equal to `1` on `S`. -/
def reps (S : Finset (Fin m)) : Finset (Fin m → ZMod 2) := {w | ∀ i ∈ S, w i = 1}

theorem card_reps (S : Finset (Fin m)) : #(reps S) * 2 ^ #S = 2 ^ m := by
  have : reps S = ({x | reedMullerMonomial S x ≠ 0} : Finset (Fin m → ZMod 2)) := by
    ext x
    simp [reps, Finset.prod_ne_zero_iff, ZMod.two_ne_zero_iff_eq_one]
  rw [this]
  exact hammingNorm_reedMullerMonomial S

/-- The votes spoiled by an error `e` number at most `wt(e)`: the cubes are disjoint. -/
theorem card_wrong_le (S : Finset (Fin m)) (e : (Fin m → ZMod 2) → ZMod 2) :
    #{w ∈ reps S | deriv S w e ≠ 0} ≤ hammingNorm e := by
  have hsub : ({w ∈ reps S | deriv S w e ≠ 0} : Finset _) ⊆
      (univ.filter fun p => e p ≠ 0).image (fun p i => if i ∈ S then 1 else p i) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hwR, hne⟩ := hw
    have hwS : ∀ i ∈ S, w i = 1 := by simpa [reps] using hwR
    rw [deriv_apply] at hne
    obtain ⟨y, hy, hey⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Finset.mem_image.2 ⟨w + y, by simpa using hey, ?_⟩
    ext i
    by_cases hi : i ∈ S
    · simp [hi, hwS i hi]
    · simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [hi, hy i hi]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The majority vote for the coefficient of `x_S`. -/
def maj (S : Finset (Fin m)) (z : (Fin m → ZMod 2) → ZMod 2) : ZMod 2 :=
  if #(reps S) < 2 * #{w ∈ reps S | deriv S w z = 1} then 1 else 0

/-- The majority vote is right when fewer than half the votes are spoiled. -/
theorem maj_eq (S : Finset (Fin m)) {f e : (Fin m → ZMod 2) → ZMod 2} {c : ZMod 2}
    (hf : ∀ x, deriv S x f = c) (he : 2 * hammingNorm e < #(reps S)) : maj S (f + e) = c := by
  have hW := card_wrong_le S e
  have hval : ∀ w, deriv S w (f + e) = c + deriv S w e := fun w => by rw [map_add, hf]
  have hsplit := Finset.card_filter_add_card_filter_not (s := reps S)
    (fun w => deriv S w (f + e) = 1)
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
  · have : #{w ∈ reps S | deriv S w (f + e) = 1} ≤ #{w ∈ reps S | deriv S w e ≠ 0} := by
      refine Finset.card_le_card fun w hw => ?_
      simp only [Finset.mem_filter, hval, zero_add] at hw ⊢
      exact ⟨hw.1, by rw [hw.2]; decide⟩
    unfold maj
    split_ifs with h
    · omega
    · rfl
  · have : #{w ∈ reps S | ¬ deriv S w (f + e) = 1} ≤ #{w ∈ reps S | deriv S w e ≠ 0} := by
      refine Finset.card_le_card fun w hw => ?_
      simp only [Finset.mem_filter, hval] at hw ⊢
      refine ⟨hw.1, fun h => hw.2 ?_⟩
      rw [h]; decide
    unfold maj
    split_ifs with h
    · rfl
    · omega

/-- **Reed's majority-logic decoder** for `R(r, m)`. -/
def decode : ℕ → ((Fin m → ZMod 2) → ZMod 2) → ((Fin m → ZMod 2) → ZMod 2)
  | 0, z => top 0 fun S => maj S z
  | r + 1, z => top (r + 1) (fun S => maj S z) + decode r (z - top (r + 1) fun S => maj S z)

/-- The majority votes read off the top-degree coefficients. -/
theorem top_maj {r : ℕ} {f e : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ reedMuller r m)
    (he : 2 * hammingNorm e * 2 ^ r < 2 ^ m) :
    top r (fun S => maj S (f + e)) = top r (fun S => deriv S 0 f) := by
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hcard := card_reps S
  rw [hS] at hcard
  change maj S (f + e) • _ = deriv S 0 f • _
  rw [maj_eq S (deriv_const hf hS) (Nat.lt_of_mul_lt_mul_right (by rw [hcard]; exact he))]

/-- **Correctness of majority-logic decoding.** If `f ∈ R(r, m)` and `2 wt(e) 2^r < 2^m`, the
decoder returns `f`; for `r ≤ m` this is every error of weight below half the distance
`2^{m - r}`. -/
theorem decode_eq : ∀ (r : ℕ) {f e : (Fin m → ZMod 2) → ZMod 2}, f ∈ reedMuller r m →
    2 * hammingNorm e * 2 ^ r < 2 ^ m → decode r (f + e) = f
  | 0, f, e, hf, he => by
    have h := sub_top_mem hf
    simp only [lower, Submodule.mem_bot, sub_eq_zero] at h
    rw [decode, top_maj hf he, ← h]
  | r + 1, f, e, hf, he => by
    rw [decode, top_maj hf he]
    have hmem := sub_top_mem hf
    simp only [lower] at hmem
    have he' : 2 * hammingNorm e * 2 ^ r < 2 ^ m :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) he
    have : f + e - top (r + 1) (fun S => deriv S 0 f) =
        (f - top (r + 1) (fun S => deriv S 0 f)) + e := by abel
    rw [this, decode_eq r hmem he']
    abel

end ReedMuller
