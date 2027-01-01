/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.CubicMemory
import FTQCLean.FT.Decoding.RG.CubicCharge
import FTQCLean.FT.Decoding.RG.LogBarrier

/-!
# The logarithmic energy barrier of Haah's cubic code

Bravyi and Haah (arXiv:1105.4159, Theorem 1) prove that every sequence of single-qubit errors
that implements a nontrivial logical operator of a code with topological order and no logical
string segments passes through a state with at least `c log L` defects; Haah's cubic code
(arXiv:1101.1962, code 1) satisfies these hypotheses. Here the hypotheses are proved for the cubic
code and the barrier follows from `LogBarrier.Code.barrier`.

* `cubicCode`: the `X` errors of the cubic code on the torus `(ℤ / L)³` with the cyclic sup
  distance.
* `cubicTQO`: topological order at the scale `Λ` (from `tqo_one` and `tqo_two`) and the no-strings
  rule with `α = 7` (`noStrings`), for `2 ≤ Λ` and `3 Λ + 3 ≤ L`.
* `cubic_barrier_X`, `cubic_barrier_Z`, `cubic_barrier`: if `27 · 20 ^ P + 4 ≤ L / 3 - 1`, every
  walk of single-qubit errors (`X`, `Z`, or general Pauli errors) from the identity to a
  nontrivial logical operator passes through a state with at least `P + 2` violated generators.

## The no-strings rule

The source cites Haah (arXiv:1101.1962) for the no-strings rule of the cubic code, with
`α = 15`. The proof here is algebraic (`FTQCLean.FT.Decoding.RG.CubicCharge`): the substitution
`x ↦ ω² + ω t`, `y ↦ ω + ω² t`, `z ↦ t` into `F₄[t]` kills both generators, and the order of
vanishing at `t = 0` of the charge of a cluster at height `e` is `e` plus at most its degree.
Clusters of diameter `ρ` whose charges cancel are therefore within `7 ρ` of each other unless
their charge is `0`, and a cluster of charge `0` is created by an operator of diameter at most
`6 ρ`.
-/

open Finset CubicCore

namespace RGDecoder

namespace Cubic

variable {L : ℕ} [NeZero L]

/-! ### The distance -/

omit [NeZero L] in
theorem cubeDist_self (x : V L) : cubeDist x x = 0 := by
  simp [cubeDist, cyc_zero]

omit [NeZero L] in
theorem cubeDist_comm (x y : V L) : cubeDist x y = cubeDist y x := by
  simp only [cubeDist]
  congr 1
  funext i
  rw [← cyc_neg, neg_sub]

omit [NeZero L] in
theorem cubeDist_tri (x y z : V L) : cubeDist x z ≤ cubeDist x y + cubeDist y z := by
  rw [cubeDist_le]
  intro i
  have e : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [e]
  refine (cyc_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (cubeDist_le.1 le_rfl) i
  · exact (cubeDist_le.1 le_rfl) i

theorem cyc_one_le : cyc (1 : ZMod L) ≤ 1 := by
  have := cyc_intCast_le (L := L) 1
  simpa using this

theorem cyc_sub_natCast_le (m n : ℕ) :
    cyc ((m : ZMod L) - (n : ZMod L)) ≤ max (m - n) (n - m) := by
  have := cyc_intCast_le (L := L) ((m : ℤ) - n)
  push_cast at this
  refine this.trans ?_
  omega

omit [NeZero L] in
theorem cyc_sub_natCast {m n B : ℕ} (hm : m ≤ B) (hn : n ≤ B) (hB : 2 * B ≤ L) :
    cyc ((m : ZMod L) - (n : ZMod L)) = max (m - n) (n - m) := by
  rcases le_total n m with h | h
  · rw [← Nat.cast_sub h, cyc_natCast (by omega)]
    omega
  · rw [← neg_sub, cyc_neg, ← Nat.cast_sub h, cyc_natCast (by omega)]
    omega

omit [NeZero L] in
/-- **A set of small diameter lies in a cube.** -/
theorem exists_corner {M : Finset (V L)} {δ : ℕ} (hδ : 3 * δ < L)
    (h : ∀ x ∈ M, ∀ y ∈ M, cubeDist x y ≤ δ) :
    ∃ a : V L, ∀ x ∈ M, ∀ j, ∃ k ≤ δ, x j = a j + (k : ℕ) := by
  have : ∀ j : Fin 3, ∃ a : ZMod L, ∀ m ∈ M.image (· j), ∃ n ≤ δ, m = a + (n : ℕ) := fun j =>
    exists_arc hδ fun m hm m' hm' => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hm
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hm'
      exact cubeDist_le.1 (h x hx y hy) j
  choose a ha using this
  exact ⟨a, fun x hx j => ha j _ (mem_image.2 ⟨x, hx, rfl⟩)⟩

/-! ### The code -/

variable (L) in
/-- **The `X` errors of the cubic code** as a code on the torus with the cyclic sup distance;
the check `c` is the generator `G^Z` at the cube with the upper corner `c`. -/
noncomputable def cubicCode (hL : 4 ≤ L) : LogBarrier.Code (V L) (Q L) (V L) where
  d := cubeDist
  d_self := cubeDist_self
  d_symm := cubeDist_comm
  d_tri := cubeDist_tri
  H := H
  S := S
  loc := Prod.snd
  pos := id
  H_S _ hs := H_S hL hs
  isLocal y c h := by
    by_contra hne
    obtain ⟨i, hi, hij⟩ := H_ne hne
    refine hi (h i (cubeDist_le.2 fun j => ?_))
    simp only [id]
    rcases hij j with e | e
    · rw [e, sub_self, cyc_zero]; omega
    · rw [e, sub_sub_cancel_left, cyc_neg]; exact cyc_one_le

theorem cubicCode_d (hL : 4 ≤ L) : (cubicCode L hL).d = cubeDist := rfl

/-- The sites of the support of an error of small diameter lie in a cube. -/
theorem exists_corner_of_diam (hL : 4 ≤ L) {y : Q L → F2} {δ : ℕ} (hδ : 3 * δ < L)
    (h : (cubicCode L hL).DiamLE y δ) :
    ∃ a : V L, ∀ i : Q L, y i ≠ 0 → ∀ j, ∃ k ≤ δ, i.2 j = a j + (k : ℕ) := by
  classical
  obtain ⟨a, ha⟩ := exists_corner (M := (univ.filter (y · ≠ 0)).image Prod.snd) hδ (by
    intro x hx x' hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨i', hi', rfl⟩ := mem_image.1 hx'
    exact h i i' (mem_filter.1 hi).2 (mem_filter.1 hi').2)
  exact ⟨a, fun i hi => ha i.2 (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩)⟩

/-- **Condition (1)**, at the scale `Λ`. -/
theorem tqoOne (hL4 : 4 ≤ L) {Λ : ℕ} (hL : 3 * Λ + 3 ≤ L) {y : Q L → F2} (hy : H y = 0)
    (hd : (cubicCode L hL4).DiamLE y Λ) : y ∈ S := by
  obtain ⟨a, ha⟩ := exists_corner_of_diam hL4 (by omega) hd
  exact tqo_one (by omega) ha hy

/-- **Condition (2)**, at the scale `Λ`: a neutral cluster of diameter `δ` is created by an
operator within distance `δ + 1` of each of its defects. -/
theorem tqoTwo (hL4 : 4 ≤ L) {Λ : ℕ} (hΛ : 2 ≤ Λ) (hL : 3 * Λ + 3 ≤ L) (K : Finset (V L))
    (δ : ℕ) (hδ : δ ≤ Λ) (hK : (cubicCode L hL4).CDiam K δ)
    (hn : (cubicCode L hL4).Neutral Λ K) :
    ∃ O, H O = F2.indicator K ∧
      ∀ i : Q L, O i ≠ 0 → ∀ c ∈ K, cubeDist i.2 c ≤ δ + 1 := by
  obtain ⟨O, hO, hOd⟩ := hn
  replace hO : H O = F2.indicator K := hO
  rcases K.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨0, by rw [map_zero]; funext c; simp [F2.indicator], fun i hi => absurd rfl hi⟩
  have hO0 : H O ≠ 0 := by
    intro h
    have := congrFun hO c₀
    rw [h] at this
    simp [F2.indicator, hc₀] at this
  obtain ⟨a, ha⟩ := exists_corner_of_diam hL4 (by omega) hOd
  obtain ⟨g, hg, hsupp⟩ := tqo_two (Lt := Λ) hΛ (by omega) ha hO0
  have hset : {c | H O c ≠ 0} = (K : Set (V L)) := by
    ext c
    simp [hO, F2.indicator]
  obtain ⟨b, hb⟩ := exists_corner (M := K) (δ := δ) (by omega) hK
  refine ⟨O + g, by rw [map_add, H_S (by omega) hg, add_zero, hO], fun i hi c hc => ?_⟩
  have hx := hsupp i hi
  rw [hset] at hx
  have hbox := hx (b - 1) (fun _ => δ) (fun _ => hδ) (by
    rintro _ ⟨c', hc', rfl⟩ j
    obtain ⟨k, hk, e⟩ := hb c' hc' j
    refine ⟨k, hk, ?_⟩
    change c' j - 1 = b j - 1 + k
    rw [e]
    ring)
  rw [cubeDist_le]
  intro j
  obtain ⟨m, hm, em⟩ := hbox j
  replace hm : m ≤ δ + 1 := hm
  obtain ⟨k, hk, ek⟩ := hb c hc j
  have e : i.2 j - c j = (((m : ℤ) - 1 - k : ℤ) : ZMod L) := by
    rw [em, ek]
    simp only [Pi.sub_apply, Pi.one_apply]
    push_cast
    ring
  rw [e]
  refine (cyc_intCast_le _).trans ?_
  omega

/-! ### The no-strings rule -/

theorem sub_coord (a c c' : V L) (j : Fin 3) :
    c j - c' j = ((rel a c j : ℕ) : ZMod L) - ((rel a c' j : ℕ) : ZMod L) := by
  conv_lhs => rw [← add_toV_rel a c, ← add_toV_rel a c']
  simp only [Pi.add_apply, toV]
  ring

/-- The syndrome of an error in a cube is the polynomial `f u + g w`. -/
theorem H_eq_coeff {a : V L} {Λ : ℕ} (hL : Λ + 2 ≤ L) {W : Q L → F2}
    (ha : ∀ i : Q L, W i ≠ 0 → ∀ j, ∃ k ≤ Λ, i.2 j = a j + (k : ℕ)) (c : V L) :
    H W c = (f3 * (pre a W).1 + g3 * (pre a W).2).coeff (rel a c) := by
  have hu : ∀ m, (pre a W).1.coeff m ≠ 0 → ∀ j, m j + 2 ≤ L := fun m hm j => by
    have := preC_box (ℓ := fun _ => Λ) (fun _ => by omega) (fun v hv => ha (0, v) hv) hm j
    omega
  have hw : ∀ m, (pre a W).2.coeff m ≠ 0 → ∀ j, m j + 2 ≤ L := fun m hm j => by
    have := preC_box (ℓ := fun _ => Λ) (fun _ => by omega) (fun v hv => ha (1, v) hv) hm j
    omega
  have := H_Y (a := a) hu hw (n := rel a c) (rel_lt a c)
  rw [add_toV_rel, Prod.mk.eta, Y_pre] at this
  exact this

theorem coeff_mul_ne {p q : B} {n : Fin 3 →₀ ℕ} (h : (p * q).coeff n ≠ 0) :
    ∃ m m', p.coeff m ≠ 0 ∧ q.coeff m' ≠ 0 ∧ n = m + m' := by
  classical
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x.1, x.2, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne,
    (Finset.mem_antidiagonal.1 hx).symm⟩

/-- The syndrome of an error in a cube of side `Λ` is in a cube of side `Λ + 1`. -/
theorem coeff_syn_le {Λ : ℕ} {u w : B} (hu : ∀ m, u.coeff m ≠ 0 → ∀ j, m j ≤ Λ)
    (hw : ∀ m, w.coeff m ≠ 0 → ∀ j, m j ≤ Λ) {n : Fin 3 →₀ ℕ}
    (hn : (f3 * u + g3 * w).coeff n ≠ 0) (j : Fin 3) : n j ≤ Λ + 1 := by
  rw [AddMonoidAlgebra.coeff_add] at hn
  change (f3 * u).coeff n + (g3 * w).coeff n ≠ 0 at hn
  by_cases h1 : (f3 * u).coeff n = 0
  · rw [h1, zero_add] at hn
    obtain ⟨m, m', hm, hm', rfl⟩ := coeff_mul_ne hn
    have := g3_small hm j
    have := hw m' hm' j
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  · obtain ⟨m, m', hm, hm', rfl⟩ := coeff_mul_ne h1
    have := f3_small hm j
    have := hu m' hm' j
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega

theorem coeff_sum_monomial (S : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → ZMod 2)
    (n : Fin 3 →₀ ℕ) :
    (∑ m ∈ S, MvPolynomial.monomial m (f m) : B).coeff n = if n ∈ S then f n else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

set_option linter.longDeclaration false in
/-- **The no-strings rule for the cubic code** with `α = 7`: if the syndrome of an operator of
diameter at most `Λ` lies in two sets of diameter `ρ` at distance more than `7 ρ`, the part in the
first set is created by an operator of diameter at most `Λ`. -/
theorem noStrings (hL4 : 4 ≤ L) {Λ : ℕ} (hL : 3 * Λ + 3 ≤ L) (W : Q L → F2)
    (K₁ K₂ : Finset (V L)) (ρ : ℕ) (hW : (cubicCode L hL4).DiamLE W Λ)
    (hsupp : ∀ c, H W c ≠ 0 → c ∈ K₁ ∨ c ∈ K₂)
    (hK₁ : (cubicCode L hL4).CDiam K₁ ρ) (hK₂ : (cubicCode L hL4).CDiam K₂ ρ)
    (hsep : ∀ c₁ ∈ K₁, ∀ c₂ ∈ K₂, 7 * ρ < cubeDist c₁ c₂) :
    ∃ O, H O = (fun c => if c ∈ K₁ then H W c else 0) ∧ (cubicCode L hL4).DiamLE O Λ := by
  classical
  by_cases hA : ∀ c ∈ K₂, H W c = 0
  · refine ⟨W, funext fun c => ?_, hW⟩
    split_ifs with hc
    · rfl
    · by_contra hne
      rcases hsupp c hne with h | h
      · exact hc h
      · exact hne (hA c h)
  by_cases hB : ∀ c ∈ K₁, H W c = 0
  · refine ⟨0, funext fun c => ?_, fun i j hi => absurd rfl hi⟩
    split_ifs with hc
    · rw [map_zero, Pi.zero_apply, hB c hc]
    · rfl
  push Not at hA hB
  obtain ⟨c₂, hc₂, hWc₂⟩ := hA
  obtain ⟨c₁, hc₁, hWc₁⟩ := hB
  obtain ⟨a, ha⟩ := exists_corner_of_diam hL4 (by omega) hW
  have hu : ∀ m, (pre a W).1.coeff m ≠ 0 → ∀ j, m j ≤ Λ := fun m hm j =>
    preC_box (ℓ := fun _ => Λ) (fun _ => by omega) (fun v hv => ha (0, v) hv) hm j
  have hw : ∀ m, (pre a W).2.coeff m ≠ 0 → ∀ j, m j ≤ Λ := fun m hm j =>
    preC_box (ℓ := fun _ => Λ) (fun _ => by omega) (fun v hv => ha (1, v) hv) hm j
  set σ : B := f3 * (pre a W).1 + g3 * (pre a W).2 with hσdef
  have hHσ : ∀ c, H W c = σ.coeff (rel a c) := H_eq_coeff (Λ := Λ) (by omega) ha
  have hσ : ∀ n, σ.coeff n ≠ 0 → ∀ j, n j ≤ Λ + 1 := fun n hn j => coeff_syn_le hu hw hn j
  have hrel : ∀ n, σ.coeff n ≠ 0 → rel a (a + toV n) = n := fun n hn =>
    rel_add_toV fun j => by have := hσ n hn j; omega
  set n₁ := rel a c₁
  set n₂ := rel a c₂
  have hn₁ : σ.coeff n₁ ≠ 0 := by rw [← hHσ]; exact hWc₁
  have hn₂ : σ.coeff n₂ ≠ 0 := by rw [← hHσ]; exact hWc₂
  -- the separating direction
  obtain ⟨j, hj⟩ : ∃ j, 7 * ρ < cyc (c₁ j - c₂ j) := by
    by_contra h
    push Not at h
    exact absurd (cubeDist_le.2 h) (not_le.2 (hsep c₁ hc₁ c₂ hc₂))
  rw [sub_coord a] at hj
  change 7 * ρ < cyc (((n₁ j : ℕ) : ZMod L) - ((n₂ j : ℕ) : ZMod L)) at hj
  have hj' := hj.trans_le (cyc_sub_natCast_le _ _)
  have h7 : 7 * ρ < Λ + 1 + 1 := by
    have := hσ n₁ hn₁ j
    have := hσ n₂ hn₂ j
    omega
  -- the defects of a cluster are close to each other
  have hclose : ∀ {K : Finset (V L)} {c₀ : V L}, (cubicCode L hL4).CDiam K ρ → c₀ ∈ K →
      H W c₀ ≠ 0 → ∀ n, σ.coeff n ≠ 0 → a + toV n ∈ K → ∀ i,
        rel a c₀ i ≤ n i + ρ ∧ n i ≤ rel a c₀ i + ρ := by
    intro K c₀ hK hc₀ hWc₀ n hn hnK i
    have hc₀σ : σ.coeff (rel a c₀) ≠ 0 := by rw [← hHσ]; exact hWc₀
    have := cubeDist_le.1 (show cubeDist (a + toV n) c₀ ≤ ρ from hK _ hnK c₀ hc₀) i
    rw [sub_coord a, hrel n hn,
      cyc_sub_natCast (B := Λ + 1) (hσ n hn i) (hσ _ hc₀σ i) (by omega)] at this
    omega
  -- the two parts of the syndrome
  let S₁ := σ.support.filter fun n => a + toV n ∈ K₁
  let S₂ := σ.support.filter fun n => a + toV n ∉ K₁
  let e₁ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => n₁ i - ρ
  let e₂ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => n₂ i - ρ
  have he₁ : ∀ i, e₁ i = n₁ i - ρ := fun i => rfl
  have he₂ : ∀ i, e₂ i = n₂ i - ρ := fun i => rfl
  have hS₁ : ∀ n ∈ S₁, ∀ i, n₁ i ≤ n i + ρ ∧ n i ≤ n₁ i + ρ := fun n hn i => by
    obtain ⟨hn, hK⟩ := mem_filter.1 hn
    exact hclose hK₁ hc₁ hWc₁ n (MvPolynomial.mem_support_iff.1 hn) hK i
  have hS₂ : ∀ n ∈ S₂, ∀ i, n₂ i ≤ n i + ρ ∧ n i ≤ n₂ i + ρ := fun n hn i => by
    obtain ⟨hn, hK⟩ := mem_filter.1 hn
    have hn' := MvPolynomial.mem_support_iff.1 hn
    have hK₂n : a + toV n ∈ K₂ := by
      rcases hsupp _ (by rw [hHσ, hrel n hn']; exact hn') with h | h
      · exact absurd h hK
      · exact h
    exact hclose hK₂ hc₂ hWc₂ n hn' hK₂n i
  let s₁ : B := ∑ n ∈ S₁, MvPolynomial.monomial (n - e₁) (σ.coeff n)
  let s₂ : B := ∑ n ∈ S₂, MvPolynomial.monomial (n - e₂) (σ.coeff n)
  have hmul : ∀ (e : Fin 3 →₀ ℕ) (S : Finset (Fin 3 →₀ ℕ)), (∀ n ∈ S, e ≤ n) →
      MvPolynomial.monomial e 1 * ∑ n ∈ S, MvPolynomial.monomial (n - e) (σ.coeff n) =
        ∑ n ∈ S, MvPolynomial.monomial n (σ.coeff n) := by
    intro e S hS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hS n hn)]
  have hs₁ : MvPolynomial.monomial e₁ 1 * s₁ = ∑ n ∈ S₁, MvPolynomial.monomial n (σ.coeff n) :=
    hmul e₁ S₁ fun n hn i => by rw [he₁]; have := hS₁ n hn i; omega
  have hs₂ : MvPolynomial.monomial e₂ 1 * s₂ = ∑ n ∈ S₂, MvPolynomial.monomial n (σ.coeff n) :=
    hmul e₂ S₂ fun n hn i => by rw [he₂]; have := hS₂ n hn i; omega
  have hdeg : ∀ (e n₀ : Fin 3 →₀ ℕ) (S : Finset (Fin 3 →₀ ℕ)), (∀ i, e i = n₀ i - ρ) →
      (∀ n ∈ S, ∀ i, n₀ i ≤ n i + ρ ∧ n i ≤ n₀ i + ρ) →
      (∑ n ∈ S, MvPolynomial.monomial (n - e) (σ.coeff n)).totalDegree ≤ 6 * ρ := by
    intro e n₀ S he hS
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, he, id_eq]
    have := hS n hn 0
    have := hS n hn 1
    have := hS n hn 2
    omega
  have hd₁ : s₁.totalDegree ≤ 6 * ρ := hdeg e₁ n₁ S₁ he₁ hS₁
  have hd₂ : s₂.totalDegree ≤ 6 * ρ := hdeg e₂ n₂ S₂ he₂ hS₂
  -- the charges cancel
  have hσsplit : σ = MvPolynomial.monomial e₁ 1 * s₁ + MvPolynomial.monomial e₂ 1 * s₂ := by
    rw [hs₁, hs₂]
    conv_lhs => rw [MvPolynomial.as_sum σ]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have heq : phiDir j (MvPolynomial.monomial e₁ 1 * s₁) =
      phiDir j (MvPolynomial.monomial e₂ 1 * s₂) := by
    have h0 := phiDir_syn j (pre a W).1 (pre a W).2
    rw [← hσdef, hσsplit, map_add] at h0
    have := eq_neg_of_add_eq_zero_left h0
    rwa [CharTwo.neg_eq] at this
  have hphi : phiDir j s₁ = 0 := by
    by_contra hne
    have h12 := le_of_phiDir_eq j hd₂ heq hne
    have hne₂ : phiDir j s₂ ≠ 0 := by
      intro h0
      have := heq
      rw [map_mul, map_mul, h0, mul_zero] at this
      exact mul_ne_zero (phiDir_monomial_ne j e₁) hne this
    have h21 := le_of_phiDir_eq j hd₁ heq.symm hne₂
    rw [he₁, he₂] at h12 h21
    omega
  -- the cluster in `K₁` is created locally
  obtain ⟨U, V, hUV, hU, hV⟩ := exists_of_phi_eq_zero (s := MvPolynomial.rename (Equiv.swap 2 j) s₁)
    (by rw [← phiDir_apply]; exact hphi)
  have hs₁' : s₁ = f3 * MvPolynomial.rename (Equiv.swap 2 j) U +
      g3 * MvPolynomial.rename (Equiv.swap 2 j) V := by
    have := congrArg (MvPolynomial.rename (Equiv.swap 2 j)) hUV
    rwa [rename_swap_swap, map_add, map_mul, map_mul, rename_f3, rename_g3] at this
  set U₁ := MvPolynomial.monomial e₁ 1 * MvPolynomial.rename (Equiv.swap 2 j) U
  set V₁ := MvPolynomial.monomial e₁ 1 * MvPolynomial.rename (Equiv.swap 2 j) V
  have hdr : ∀ P : B, P.totalDegree ≤ (MvPolynomial.rename (Equiv.swap 2 j) s₁).totalDegree →
      ∀ m, (MvPolynomial.monomial e₁ 1 * MvPolynomial.rename (Equiv.swap 2 j) P).coeff m ≠ 0 →
        ∀ i, e₁ i ≤ m i ∧ m i ≤ e₁ i + 6 * ρ := by
    intro P hP m hm i
    rw [MvPolynomial.coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · rw [one_mul] at hm
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hm)
      have h2 := (MvPolynomial.totalDegree_rename_le (Equiv.swap 2 j) P).trans (hP.trans
        ((MvPolynomial.totalDegree_rename_le _ _).trans hd₁))
      have h3 : (m - e₁) i ≤ (m - e₁).sum fun _ e => e := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact Finset.single_le_sum (f := fun i => (m - e₁) i) (fun _ _ => Nat.zero_le _)
          (mem_univ i)
      have h4 := hle i
      simp only [Finsupp.coe_tsub, Pi.sub_apply] at h3
      omega
    · exact absurd rfl hm
  have hU₁ := hdr U hU
  have hV₁ := hdr V hV
  have hbd : ∀ (m : Fin 3 →₀ ℕ) (i : Fin 3), e₁ i ≤ m i ∧ m i ≤ e₁ i + 6 * ρ → m i + 2 ≤ L :=
    fun m i h => by
    have := hσ n₁ hn₁ i
    rw [he₁] at h
    omega
  refine ⟨Y a (U₁, V₁), funext fun c => ?_, fun i i' hi hi' => ?_⟩
  · have := H_Y (a := a) (u := U₁) (w := V₁) (fun m hm i => hbd m i (hU₁ m hm i))
      (fun m hm i => hbd m i (hV₁ m hm i)) (n := rel a c) (rel_lt a c)
    rw [add_toV_rel] at this
    rw [this, show f3 * U₁ + g3 * V₁ = MvPolynomial.monomial e₁ 1 * s₁ by
      rw [hs₁']; ring, hs₁, coeff_sum_monomial, hHσ]
    simp only [S₁, mem_filter, MvPolynomial.mem_support_iff, add_toV_rel]
    by_cases hc : c ∈ K₁
    · by_cases h0 : σ.coeff (rel a c) = 0
      · simp [hc, h0]
      · simp [hc, h0]
    · simp [hc]
  · have hm : ∀ i : Q L, Y a (U₁, V₁) i ≠ 0 →
        ∀ t, e₁ t ≤ rel a i.2 t ∧ rel a i.2 t ≤ e₁ t + 6 * ρ := by
      intro i hi t
      rw [Y_apply] at hi
      split_ifs at hi
      · exact hU₁ _ hi t
      · exact hV₁ _ hi t
    change cubeDist i.2 i'.2 ≤ Λ
    rw [cubeDist_le]
    intro t
    rw [sub_coord a]
    refine (cyc_sub_natCast_le _ _).trans ?_
    have := hm i hi t
    have := hm i' hi' t
    omega

/-! ### The energy barrier -/

/-- **Topological order and the no-strings rule** for the `X` errors of the cubic code, at the
scale `Λ` and with the constant `α = 7`. -/
theorem cubicTQO (hL4 : 4 ≤ L) {Λ : ℕ} (hΛ : 2 ≤ Λ) (hL : 3 * Λ + 3 ≤ L) :
    (cubicCode L hL4).TQO Λ 7 where
  one _ hy hd := tqoOne hL4 hL hy hd
  two K δ hδ hK hn := tqoTwo hL4 hΛ hL K δ hδ hK hn
  noStrings W K₁ K₂ ρ hW hs hK₁ hK₂ hsep := noStrings hL4 hL W K₁ K₂ ρ hW hs hK₁ hK₂ hsep

/-- **The energy barrier of the cubic code for `X` errors** (Bravyi–Haah, arXiv:1105.4159,
Theorem 1): if `27 · 20 ^ P + 4 ≤ L / 3 - 1`, every walk of single-qubit `X` errors from `0` to an
error without syndrome that is not a stabilizer passes through an error with at least `P + 2`
violated generators. -/
theorem cubic_barrier_X {y : ℕ → Q L → F2} {T : ℕ} (h0 : y 0 = 0)
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j) (hlog : H (y T) = 0)
    (hnt : y T ∉ S) {P : ℕ} (hP : 27 * 20 ^ P + 4 ≤ L / 3 - 1) :
    ∃ t ≤ T, P + 2 ≤ (univ.filter fun c => H (y t) c ≠ 0).card := by
  have h20 : 1 ≤ 20 ^ P := Nat.one_le_pow _ _ (by norm_num)
  have hL4 : 4 ≤ L := by omega
  obtain ⟨t, ht, hcard⟩ := (cubicCode L hL4).barrier (cubicTQO hL4 (Λ := L / 3 - 1) (by omega)
    (by omega)) (b := 20) (by norm_num) h0 hstep hlog hnt (P := P) (by omega)
  exact ⟨t, ht, hcard⟩

omit [NeZero L] in
theorem mir_single {z z' : Q L → F2} {i : Q L} (h : ∀ j, j ≠ i → z' j = z j) :
    ∀ j, j ≠ (i.1.rev, -i.2) → mir z' j = mir z j := by
  intro j hj
  rw [mir_apply, mir_apply]
  refine h _ fun e => hj ?_
  obtain ⟨j1, j2⟩ := j
  simp only [Prod.ext_iff] at e ⊢
  exact ⟨by rw [← e.1, Fin.rev_rev], by rw [← e.2, neg_neg]⟩

theorem card_HZ (z : Q L → F2) :
    (univ.filter fun n => HZ z n ≠ 0).card = (univ.filter fun c => H (mir z) c ≠ 0).card := by
  refine Finset.card_bij (fun n _ => -n) (fun n hn => ?_) (fun _ _ _ _ h => neg_inj.1 h)
    (fun c hc => ⟨-c, ?_, neg_neg c⟩)
  · simp only [mem_filter, mem_univ, true_and] at hn ⊢
    rwa [HZ_eq] at hn
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢
    rwa [HZ_eq, neg_neg]

/-- **The energy barrier of the cubic code for `Z` errors**, by the reflection `mir`. -/
theorem cubic_barrier_Z {z : ℕ → Q L → F2} {T : ℕ} (h0 : z 0 = 0)
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → z (t + 1) j = z t j) (hlog : HZ (z T) = 0)
    (hnt : z T ∉ SZ) {P : ℕ} (hP : 27 * 20 ^ P + 4 ≤ L / 3 - 1) :
    ∃ t ≤ T, P + 2 ≤ (univ.filter fun n => HZ (z t) n ≠ 0).card := by
  obtain ⟨t, ht, hcard⟩ := cubic_barrier_X (y := fun t => mir (z t)) (T := T)
    (by simp [h0]) (fun t htT => by
      obtain ⟨i, hi⟩ := hstep t htT
      exact ⟨_, mir_single hi⟩)
    (funext fun c => by rw [← neg_neg c, ← HZ_eq, hlog]; rfl)
    (fun h => hnt (mem_SZ.2 h)) hP
  exact ⟨t, ht, by rw [card_HZ]; exact hcard⟩

/-- The number of generators of the cubic code violated by the Pauli error with `X` part `x` and
`Z` part `z`: the `G^Z` anticommuting with `x` plus the `G^X` anticommuting with `z`. -/
noncomputable def energy (x z : Q L → F2) : ℕ :=
  (univ.filter fun c => H x c ≠ 0).card + (univ.filter fun n => HZ z n ≠ 0).card

/-- **The logarithmic energy barrier of Haah's cubic code** (Bravyi–Haah, arXiv:1105.4159,
Theorem 1, for the code of Haah, arXiv:1101.1962): if `27 · 20 ^ P + 4 ≤ L / 3 - 1`, every walk
of single-qubit Pauli errors `(x t, z t)` (`X` part and `Z` part) from the identity to a logical
operator that is not a stabilizer passes through an error violating at least `P + 2` generators. -/
theorem cubic_barrier {x z : ℕ → Q L → F2} {T : ℕ} (hx0 : x 0 = 0) (hz0 : z 0 = 0)
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → x (t + 1) j = x t j ∧ z (t + 1) j = z t j)
    (hlogx : H (x T) = 0) (hlogz : HZ (z T) = 0) (hnt : x T ∉ S ∨ z T ∉ SZ) {P : ℕ}
    (hP : 27 * 20 ^ P + 4 ≤ L / 3 - 1) : ∃ t ≤ T, P + 2 ≤ energy (x t) (z t) := by
  rcases hnt with h | h
  · obtain ⟨t, ht, hc⟩ := cubic_barrier_X hx0
      (fun t htT => (hstep t htT).imp fun i hi j hj => (hi j hj).1) hlogx h hP
    exact ⟨t, ht, hc.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨t, ht, hc⟩ := cubic_barrier_Z hz0
      (fun t htT => (hstep t htT).imp fun i hi j hj => (hi j hj).2) hlogz h hP
    exact ⟨t, ht, hc.trans (Nat.le_add_left _ _)⟩

/-- **The logarithmic energy barrier of the cubic code**, in the form `c log L`: for `L ≥ 100`,
every walk of single-qubit Pauli errors from the identity to a logical operator that is not a
stabilizer passes through an error violating more than `log₂₀ L - 1` generators. -/
theorem cubic_barrier_log (hL : 100 ≤ L) {x z : ℕ → Q L → F2} {T : ℕ} (hx0 : x 0 = 0)
    (hz0 : z 0 = 0)
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → x (t + 1) j = x t j ∧ z (t + 1) j = z t j)
    (hlogx : H (x T) = 0) (hlogz : HZ (z T) = 0) (hnt : x T ∉ S ∨ z T ∉ SZ) :
    ∃ t ≤ T, Real.logb 20 L - 1 < energy (x t) (z t) := by
  set P := Nat.log 20 (L / 100) with hPdef
  have h1 : 20 ^ P ≤ L / 100 := Nat.pow_log_le_self 20 (by omega)
  have h2 : L / 100 < 20 ^ (P + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨t, ht, hc⟩ := cubic_barrier hx0 hz0 hstep hlogx hlogz hnt (P := P) (by omega)
  refine ⟨t, ht, ?_⟩
  have h3 : L < 20 ^ (P + 3) := by
    rw [pow_add]
    omega
  have h4 : Real.logb 20 L < P + 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast (show 0 < L by omega))]
    rw [show ((P : ℝ) + 3) = ((P + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast h3
  have h5 : ((P + 2 : ℕ) : ℝ) ≤ energy (x t) (z t) := by exact_mod_cast hc
  push_cast at h5
  linarith

end Cubic

end RGDecoder
