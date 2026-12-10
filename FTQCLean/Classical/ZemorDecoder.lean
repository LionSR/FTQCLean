/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Hamming
import FTQCLean.Classical.Linear

/-!
# Zémor's decoder for Tanner codes on bipartite expanders

A bipartite (multi)graph is given by its edge set `E` and the endpoint maps `f : E → X`,
`g : E → Y`. It is *`(d_X, d_Y)`-biregular* when every `x` meets `d_X` edges and every `y` meets
`d_Y` edges, and a *`λ`-spectral expander* when its biadjacency form
`B(u, v) = ∑ₑ u (f e) v (g e)` satisfies `B(u, v)² ≤ λ² ‖u‖² ‖v‖²` on vectors orthogonal to the
all-ones vectors. Both conditions are symmetric under swapping the two sides, so every statement
below is proved once for a pair `(f, g)` and used for both `(f, g)` and `(g, f)`.

A Tanner code on such a graph puts a symbol on every edge and asks the symbols at each vertex to
form a codeword of a local code. **Zémor's decoder** alternates two half-steps: every vertex of
`X` replaces its local view by the output of a local bounded-distance decoder, then every vertex
of `Y` does. If the local codes have distance `δ > 4 λ`, the decoder corrects every error of
weight below `(δ / 2) (δ / 2 - 2 λ) |X| |Y| / |E|`, a constant fraction of the block length, in
`O(log |X|)` rounds.

## Main results

* `Bipartite.mixing`: the bipartite expander mixing lemma
  `(e(S, T) - |E| |S| |T| / (|X| |Y|))² ≤ λ² |S| |T|`.
* `Bipartite.four_mul_card_le`: if every vertex of `T` has at least `δ / 2` edges into `S` and
  `|E| |S| / (|X| |Y|) < δ / 2 - 2 λ`, then `4 |T| ≤ |S|`.
* `Bipartite.halfStep_*`: after one half-step on side `f`, the only vertices of that side still
  seeing errors saw at least `δ / 2` errors before.
* `Bipartite.zemor_correct`: after `m` rounds with `4 |X| < 16 ^ m`, the decoder returns the
  transmitted codeword.

## References

* G. Zémor, *On expander codes*, IEEE Trans. Inf. Theory 47 (2001) 835–837.
* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42 (1996).
-/

open Finset

namespace Bipartite

variable {E X Y : Type*} [Fintype E] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-! ### Spectral expansion and mixing -/

/-- The biadjacency form `B(u, v) = ∑ₑ u (f e) v (g e)`. -/
def bil (f : E → X) (g : E → Y) (u : X → ℝ) (v : Y → ℝ) : ℝ := ∑ e, u (f e) * v (g e)

/-- The bipartite graph `(f, g)` is a `λ`-spectral expander. -/
def IsSpectral (f : E → X) (g : E → Y) (lam : ℝ) : Prop :=
  ∀ u : X → ℝ, ∀ v : Y → ℝ, ∑ x, u x = 0 → ∑ y, v y = 0 →
    bil f g u v ^ 2 ≤ lam ^ 2 * (∑ x, u x ^ 2) * ∑ y, v y ^ 2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem bil_comm (f : E → X) (g : E → Y) (u : X → ℝ) (v : Y → ℝ) :
    bil g f v u = bil f g u v := by
  unfold bil
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem IsSpectral.symm {f : E → X} {g : E → Y} {lam : ℝ} (h : IsSpectral f g lam) :
    IsSpectral g f lam := by
  intro v u hv hu
  rw [bil_comm]
  calc bil f g u v ^ 2 ≤ lam ^ 2 * (∑ x, u x ^ 2) * ∑ y, v y ^ 2 := h u v hu hv
    _ = lam ^ 2 * (∑ y, v y ^ 2) * ∑ x, u x ^ 2 := by ring

/-- Every vertex of `X` meets `dX` edges. -/
def IsRegular (f : E → X) (dX : ℕ) : Prop := ∀ x, #{e | f e = x} = dX

theorem sum_comp_of_isRegular {f : E → X} {dX : ℕ} (hf : IsRegular f dX) (u : X → ℝ) :
    ∑ e, u (f e) = dX * ∑ x, u x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2], Finset.sum_const,
    nsmul_eq_mul, hf x]

theorem card_eq_of_isRegular {f : E → X} {dX : ℕ} (hf : IsRegular f dX) :
    (Fintype.card E : ℝ) = dX * Fintype.card X := by
  have := sum_comp_of_isRegular hf (fun _ => 1)
  simpa using this

/-- The indicator vector of a vertex set. -/
def ind {V : Type*} [DecidableEq V] (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

theorem sum_ind {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ v, ind S v = S.card := by
  simp [ind, Finset.sum_ite_mem]

theorem sum_ind_sq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ v, ind S v ^ 2 = S.card := by
  rw [← sum_ind]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold ind
  split_ifs <;> norm_num

omit [Fintype X] [Fintype Y] in
/-- `B(1_S, 1_T)` counts the edges from `S` to `T`. -/
theorem bil_ind (f : E → X) (g : E → Y) (S : Finset X)
    (T : Finset Y) : bil f g (ind S) (ind T) = #{e | f e ∈ S ∧ g e ∈ T} := by
  unfold bil ind
  simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : f e ∈ S <;> by_cases h2 : g e ∈ T <;> simp [h1, h2]

/-- The squared norm of a centred indicator is at most the size of the set. -/
theorem sum_ind_sub_sq_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (S : Finset V) : ∑ v, (ind S v - S.card / Fintype.card V) ^ 2 ≤ S.card := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ)
  have hn0 : 0 < n := by simp only [n]; exact_mod_cast (Fintype.card_pos (α := V))
  set c : ℝ := S.card / n
  have hexp : ∑ v, (ind S v - c) ^ 2 = ∑ v, ind S v ^ 2 - 2 * c * ∑ v, ind S v + n * c ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
    rw [← Finset.mul_sum]
    ring
  rw [hexp, sum_ind_sq, sum_ind]
  have : (S.card : ℝ) / n * (S.card / n) * n = S.card / n * S.card := by field_simp
  have h0 : 0 ≤ (S.card : ℝ) / n * S.card := by positivity
  simp only [c]
  nlinarith

/-- **The bipartite expander mixing lemma**: for a biregular `λ`-spectral expander,
`(e(S, T) - |E| |S| |T| / (|X| |Y|))² ≤ λ² |S| |T|`. -/
theorem mixing [Nonempty X] [Nonempty Y] {f : E → X}
    {g : E → Y} {dX dY : ℕ} (hf : IsRegular f dX) (hg : IsRegular g dY) {lam : ℝ}
    (hG : IsSpectral f g lam) (S : Finset X) (T : Finset Y) :
    ((#{e | f e ∈ S ∧ g e ∈ T} : ℝ) -
        Fintype.card E * S.card * T.card / (Fintype.card X * Fintype.card Y)) ^ 2 ≤
      lam ^ 2 * S.card * T.card := by
  set nX : ℝ := ((Fintype.card X : ℕ) : ℝ)
  set nY : ℝ := ((Fintype.card Y : ℕ) : ℝ)
  have hnX : 0 < nX := by simp only [nX]; exact_mod_cast (Fintype.card_pos (α := X))
  have hnY : 0 < nY := by simp only [nY]; exact_mod_cast (Fintype.card_pos (α := Y))
  set a : ℝ := S.card / nX
  set b : ℝ := T.card / nY
  set u : X → ℝ := fun x => ind S x - a
  set v : Y → ℝ := fun y => ind T y - b
  have hsu : ∑ x, u x = 0 := by
    simp only [u, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, a]
    field_simp
    ring
  have hsv : ∑ y, v y = 0 := by
    simp only [v, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, b]
    field_simp
    ring
  have hE1 := card_eq_of_isRegular hf
  have hE2 := card_eq_of_isRegular hg
  -- expand `B(u + a, v + b)`
  have hB : (#{e | f e ∈ S ∧ g e ∈ T} : ℝ) =
      bil f g u v + Fintype.card E * S.card * T.card / (nX * nY) := by
    rw [← bil_ind]
    have e1 : bil f g (ind S) (ind T) = bil f g u v + a * ∑ e, v (g e) + b * ∑ e, u (f e) +
        a * b * Fintype.card E := by
      unfold bil
      have : ∀ e, ind S (f e) * ind T (g e) =
          u (f e) * v (g e) + a * v (g e) + b * u (f e) + a * b := by
        intro e; simp only [u, v]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    rw [e1, sum_comp_of_isRegular hg, sum_comp_of_isRegular hf, hsu, hsv]
    simp only [a, b]
    field_simp
    ring
  rw [hB]
  have hu := sum_ind_sub_sq_le S
  have hv := sum_ind_sub_sq_le T
  calc (bil f g u v + Fintype.card E * S.card * T.card / (nX * nY) -
        Fintype.card E * S.card * T.card / (nX * nY)) ^ 2
      = bil f g u v ^ 2 := by ring
    _ ≤ lam ^ 2 * (∑ x, u x ^ 2) * ∑ y, v y ^ 2 := hG u v hsu hsv
    _ ≤ lam ^ 2 * S.card * T.card := by
        have h3 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h4 : 0 ≤ ∑ y, v y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h5 : 0 ≤ lam ^ 2 := sq_nonneg _
        have h6 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        calc lam ^ 2 * (∑ x, u x ^ 2) * ∑ y, v y ^ 2
            ≤ lam ^ 2 * S.card * ∑ y, v y ^ 2 := by gcongr
          _ ≤ lam ^ 2 * S.card * T.card := by gcongr

/-- **Decay**: if every vertex of `T ⊆ Y` has at least `δ / 2` edges into `S ⊆ X` and
`|E| |S| / (|X| |Y|) < δ / 2 - 2 λ`, then `4 |T| ≤ |S|`. -/
theorem four_mul_card_le [Nonempty X] [Nonempty Y]
    {f : E → X} {g : E → Y} {dX dY : ℕ} (hf : IsRegular f dX) (hg : IsRegular g dY) {lam : ℝ}
    (hlam : 0 ≤ lam) (hG : IsSpectral f g lam) {δ : ℕ} {S : Finset X} {T : Finset Y}
    (hT : (δ : ℝ) * T.card ≤ 2 * #{e | f e ∈ S ∧ g e ∈ T})
    (hS : Fintype.card E * S.card / (Fintype.card X * Fintype.card Y) < δ / 2 - 2 * lam) :
    4 * T.card ≤ S.card := by
  have hmix := mixing hf hg hG S T
  set s : ℝ := (S.card : ℝ)
  set t : ℝ := (T.card : ℝ)
  set D : ℝ := Fintype.card E / (Fintype.card X * Fintype.card Y)
  have hD : (Fintype.card E : ℝ) * s * t / (Fintype.card X * Fintype.card Y) = D * s * t := by
    simp only [D]; ring
  have hS' : D * s < δ / 2 - 2 * lam := by
    calc D * s = Fintype.card E * s / (Fintype.card X * Fintype.card Y) := by simp only [D]; ring
      _ < _ := hS
  rw [hD] at hmix
  set m : ℝ := (#{e | f e ∈ S ∧ g e ∈ T} : ℝ)
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  -- `(δ / 2 - D s) t ≤ m - D s t`, and `(m - D s t)² ≤ λ² s t`
  set c : ℝ := δ / 2 - D * s
  have hc : 2 * lam < c := by simp only [c]; linarith
  have hct : c * t ≤ m - D * s * t := by simp only [c]; nlinarith
  have hct0 : 0 ≤ c * t := mul_nonneg (by linarith) ht0
  have hsq : (c * t) ^ 2 ≤ lam ^ 2 * s * t := by
    calc (c * t) ^ 2 ≤ (m - D * s * t) ^ 2 := pow_le_pow_left₀ hct0 hct 2
      _ ≤ _ := hmix
  -- divide by `t`
  rcases ht0.eq_or_lt with ht | ht
  · have : T.card = 0 := by
      have : (T.card : ℝ) = 0 := ht.symm
      exact_mod_cast this
    simp [this]
  · have h1 : c ^ 2 * t ≤ lam ^ 2 * s := by
      have : (c ^ 2 * t) * t ≤ (lam ^ 2 * s) * t := by nlinarith
      exact le_of_mul_le_mul_right this ht
    have h2 : 4 * lam ^ 2 ≤ c ^ 2 := by nlinarith
    rcases (sq_nonneg lam).eq_or_lt with hl | hl
    · -- `λ = 0`: then `c > 0` forces `t = 0`
      have hl' : lam = 0 := by nlinarith
      have hc0 : 0 < c := by linarith
      rw [hl'] at h1
      have : c ^ 2 * t ≤ 0 := by simpa using h1
      have : 0 < c ^ 2 * t := by positivity
      exfalso
      linarith
    · have : 4 * t ≤ s := by
        have h3 : (4 * lam ^ 2) * t ≤ c ^ 2 * t := mul_le_mul_of_nonneg_right h2 ht.le
        have h4 : lam ^ 2 * (4 * t) ≤ lam ^ 2 * s := by linarith
        exact le_of_mul_le_mul_left h4 hl
      simp only [s, t] at this
      exact_mod_cast this

/-! ### Local views and the half-step -/

variable {K : Type*} [Field K]

/-- The local view of a word at the vertex `x` of the side `f`. -/
def view (f : E → X) (w : E → K) (x : X) : {e // f e = x} → K := fun e => w e.1

/-- One half-step of Zémor's decoder: every vertex of the side `f` replaces its local view by the
output of its local decoder. -/
def halfStep (f : E → X) (dec : ∀ x, ({e // f e = x} → K) → ({e // f e = x} → K))
    (w : E → K) : E → K :=
  fun e => dec (f e) (view f w (f e)) ⟨e, rfl⟩

variable [DecidableEq K]

/-- A local decoder corrects every error of weight below `δ / 2`. -/
abbrev Corrects (f : E → X) (C : ∀ x, LinearCode K {e // f e = x})
    (dec : ∀ x, ({e // f e = x} → K) → ({e // f e = x} → K)) (δ : ℕ) : Prop :=
  ∀ x, ∀ c ∈ C x, ∀ err, 2 * hammingNorm err < δ → dec x (c + err) = c

omit [Fintype X] in
/-- At a vertex seeing fewer than `δ / 2` errors, the half-step restores the codeword. -/
theorem halfStep_eq_of_lt {f : E → X} {C : ∀ x, LinearCode K {e // f e = x}}
    {dec : ∀ x, ({e // f e = x} → K) → ({e // f e = x} → K)} {δ : ℕ}
    (hdec : Corrects f C dec δ) {c : E → K} (hc : ∀ x, view f c x ∈ C x) {w : E → K}
    {e : E} (h : 2 * hammingNorm (view f (w - c) (f e)) < δ) : halfStep f dec w e = c e := by
  unfold halfStep
  have hw : view f w (f e) = view f c (f e) + view f (w - c) (f e) := by
    funext e'; simp [view]
  rw [hw, hdec _ _ (hc _) _ h]
  rfl

omit [Fintype X] in
/-- After a half-step, every edge still in error ends at a vertex of the side `f` that saw at
least `δ / 2` errors. -/
theorem le_of_halfStep_ne {f : E → X} {C : ∀ x, LinearCode K {e // f e = x}}
    {dec : ∀ x, ({e // f e = x} → K) → ({e // f e = x} → K)} {δ : ℕ}
    (hdec : Corrects f C dec δ) {c : E → K} (hc : ∀ x, view f c x ∈ C x) {w : E → K}
    {e : E} (h : halfStep f dec w e ≠ c e) : δ ≤ 2 * hammingNorm (view f (w - c) (f e)) := by
  by_contra h'
  exact h (halfStep_eq_of_lt hdec hc (by omega))

/-- The vertices of the side `f` whose local view of `w` is nonzero. -/
def supp (f : E → X) (w : E → K) : Finset X := {x | view f w x ≠ 0}

theorem mem_supp_of_ne {f : E → X} {w : E → K} {e : E} (h : w e ≠ 0) :
    f e ∈ supp f w := by
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h0
  exact h (congrFun h0 ⟨e, rfl⟩)

theorem eq_zero_of_supp_eq_empty {f : E → X} {w : E → K}
    (h : supp f w = ∅) : w = 0 := by
  funext e
  by_contra he
  have := mem_supp_of_ne (f := f) he
  rw [h] at this
  exact Finset.notMem_empty _ this

/-- The local weights on one side add up to the weight. -/
theorem sum_hammingNorm_view (f : E → X) (w : E → K) :
    ∑ x, hammingNorm (view f w x) = hammingNorm w := by
  classical
  unfold hammingNorm view
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he, e.2⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨⟨e, he.2⟩, by simpa using he.1, rfl⟩

/-- After a half-step on side `f`, at most `2 |w - c| / δ` vertices of that side see errors. -/
theorem card_supp_halfStep_mul_le {f : E → X} {C : ∀ x, LinearCode K {e // f e = x}}
    {dec : ∀ x, ({e // f e = x} → K) → ({e // f e = x} → K)} {δ : ℕ}
    (hdec : Corrects f C dec δ) {c : E → K} (hc : ∀ x, view f c x ∈ C x) (w : E → K) :
    (supp f (halfStep f dec w - c)).card * δ ≤ 2 * hammingNorm (w - c) := by
  have hsub : supp f (halfStep f dec w - c) ⊆
      ({x | δ ≤ 2 * hammingNorm (view f (w - c) x)} : Finset X) := by
    intro x hx
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨⟨e, rfl⟩, he⟩ := Function.ne_iff.1 hx
    exact le_of_halfStep_ne hdec hc (sub_ne_zero.1 he)
  calc (supp f (halfStep f dec w - c)).card * δ
      ≤ ({x | δ ≤ 2 * hammingNorm (view f (w - c) x)} : Finset X).card * δ :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = ∑ x ∈ ({x | δ ≤ 2 * hammingNorm (view f (w - c) x)} : Finset X), δ := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ ({x | δ ≤ 2 * hammingNorm (view f (w - c) x)} : Finset X),
          2 * hammingNorm (view f (w - c) x) := Finset.sum_le_sum fun x hx => by
        simpa using hx
    _ ≤ ∑ x, 2 * hammingNorm (view f (w - c) x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = 2 * hammingNorm (w - c) := by rw [← Finset.mul_sum, sum_hammingNorm_view]

/-- If the errors of `w` all end in `S` on the side `g`, every vertex of the side `f` still seeing
errors after a half-step on `f` has at least `δ / 2` edges into `S`:
`δ |T| ≤ 2 e(T, S)`. -/
theorem card_supp_halfStep_le_edges {f : E → X} {g : E → Y} {C : ∀ x, LinearCode K {e // f e = x}}
    {dec : ∀ x, ({e // f e = x} → K) → ({e // f e = x} → K)} {δ : ℕ}
    (hdec : Corrects f C dec δ) {c : E → K} (hc : ∀ x, view f c x ∈ C x) (w : E → K) :
    δ * (supp f (halfStep f dec w - c)).card ≤
      2 * #{e | f e ∈ supp f (halfStep f dec w - c) ∧ g e ∈ supp g (w - c)} := by
  set T := supp f (halfStep f dec w - c)
  have hx : ∀ x ∈ T, δ ≤ 2 * #{e | f e = x ∧ g e ∈ supp g (w - c)} := by
    intro x hx
    simp only [T, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨e, rfl⟩, he⟩ := Function.ne_iff.1 hx
    have h1 : δ ≤ 2 * hammingNorm (view f (w - c) (f e)) :=
      le_of_halfStep_ne hdec hc (sub_ne_zero.1 he)
    have h2 : hammingNorm (view f (w - c) (f e)) ≤
        #{e' | f e' = f e ∧ g e' ∈ supp g (w - c)} := by
      unfold hammingNorm
      refine Finset.card_le_card_of_injOn (fun e' => e'.1) ?_ ?_
      · intro e' he'
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at he'
        simp only [Finset.coe_filter, Finset.mem_univ, true_and]
        exact ⟨e'.2, mem_supp_of_ne he'⟩
      · intro e₁ _ e₂ _ h
        exact Subtype.ext h
    omega
  calc δ * T.card = ∑ _x ∈ T, δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ T, 2 * #{e | f e = x ∧ g e ∈ supp g (w - c)} := Finset.sum_le_sum hx
    _ = 2 * #{e | f e ∈ T ∧ g e ∈ supp g (w - c)} := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T)]
        · refine Finset.sum_congr rfl fun x hx => ?_
          congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hx, h2⟩, h1⟩
          · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
        · intro e he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and] at he
          exact he.1

end Bipartite
