/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.HammingCode
import FTQCSkel.Classical.ReedMuller.Basic

/-!
# Reed-Muller codes: distance and duality

The distance `2 ^ (m - r)` of the Reed-Muller code `R(r, m)`, by induction through the
decomposition `(u | u + v)` of `R(r + 1, m + 1)`; the duality between `R(r, m)` and
`R(m - r - 1, m)`; and the identification of the first-order code without constants, read on
the nonzero points, with the dual of the binary Hamming code.

Source: Gottesman, Section 4.2.3 (Theorem 4.8, Claim 4.9) and Section 4.3 (Theorems 4.10 and
4.11, Corollary 4.12).

## Main statements

* `mem_reedMuller_succ_iff`, `two_mul_le_minDist_reedMuller_succ`: the decomposition
  `(u | u + v)` and Claim 4.9.
* `minDist_reedMuller`, `reedMuller_hasParams`: Theorem 4.8.
* `dual_reedMuller`, `isSelfDual_reedMuller`, `isWeaklySelfDual_reedMuller`: Theorem 4.11 and
  Corollary 4.12.
* `restrict_span_coord_eq_dual_binaryHammingCode`: Theorem 4.10.
-/

open Finset Function Module

/-! ### The decomposition of a word along the first variable -/

/-- The monomial in the variables `S`, read on the points `Fin.cons b y`, splits into the
first variable (if it lies in `S`) times the monomial in the remaining variables of `S`. -/
theorem reedMullerMonomial_cons {m : ℕ} (S : Finset (Fin (m + 1))) (b : ZMod 2)
    (y : Fin m → ZMod 2) :
    reedMullerMonomial S (Fin.cons b y) =
      (if (0 : Fin (m + 1)) ∈ S then b else 1) *
        reedMullerMonomial ({i | i.succ ∈ S} : Finset (Fin m)) y := by
  have h (S' : Finset (Fin (m + 1))) (x : Fin (m + 1) → ZMod 2) :
      ∏ i ∈ S', x i = ∏ i, if i ∈ S' then x i else 1 := by
    rw [prod_ite_mem, univ_inter]
  rw [reedMullerMonomial_apply, reedMullerMonomial_apply, h, Fin.prod_univ_succ, ← prod_filter]
  simp

/-- Precomposition with `Fin.tail` sends `R(r, m)` into `R(r, m + 1)`. -/
theorem comp_tail_mem_reedMuller {r m : ℕ} {u : (Fin m → ZMod 2) → ZMod 2}
    (hu : u ∈ reedMuller r m) : (fun x : Fin (m + 1) → ZMod 2 => u (Fin.tail x)) ∈
      reedMuller r (m + 1) := by
  let L : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
    LinearMap.funLeft _ _ Fin.tail
  change u ∈ (reedMuller r (m + 1)).comap L
  refine Submodule.span_le.2 ?_ hu
  rintro _ ⟨S, hS, rfl⟩
  have h : L (reedMullerMonomial S) = reedMullerMonomial (S.map (Fin.succEmb m)) := by
    ext x
    simp [L, LinearMap.funLeft, Fin.tail]
  simp only [SetLike.mem_coe, Submodule.mem_comap, h]
  exact reedMullerMonomial_mem_reedMuller (by simpa using hS)

/-- Multiplying by the first variable after precomposition with `Fin.tail` sends `R(r, m)` into
`R(r + 1, m + 1)`. -/
theorem mul_comp_tail_mem_reedMuller {r m : ℕ} {v : (Fin m → ZMod 2) → ZMod 2}
    (hv : v ∈ reedMuller r m) : (fun x : Fin (m + 1) → ZMod 2 => x 0 * v (Fin.tail x)) ∈
      reedMuller (r + 1) (m + 1) := by
  let L : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
    (LinearMap.mulLeft (ZMod 2) fun x : Fin (m + 1) → ZMod 2 => x 0) ∘ₗ
      LinearMap.funLeft _ _ Fin.tail
  change v ∈ (reedMuller (r + 1) (m + 1)).comap L
  refine Submodule.span_le.2 ?_ hv
  rintro _ ⟨S, hS, rfl⟩
  have h : L (reedMullerMonomial S) =
      reedMullerMonomial (Finset.cons 0 (S.map (Fin.succEmb m)) (by simp)) := by
    ext x
    simp [L, LinearMap.funLeft, Fin.tail]
  simp only [SetLike.mem_coe, Submodule.mem_comap, h]
  exact reedMullerMonomial_mem_reedMuller (by simpa using hS)

/-- The decomposition `(u | u + v)`: a word of `R(r + 1, m + 1)` restricted to the points with
first coordinate `b` is `u + b v` with `u` in `R(r + 1, m)` and `v` in `R(r, m)`, and every such
pair occurs (Gottesman, proof of Claim 4.9, p. 68). -/
theorem mem_reedMuller_succ_iff {r m : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2} :
    f ∈ reedMuller (r + 1) (m + 1) ↔
      ∃ u ∈ reedMuller (r + 1) m, ∃ v ∈ reedMuller r m,
        ∀ (b : ZMod 2) (y : Fin m → ZMod 2), f (Fin.cons b y) = u y + b * v y := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨S, hS, rfl⟩ := hf
      set T : Finset (Fin m) := {i | i.succ ∈ S}
      have hT : T.map (Fin.succEmb m) ⊆ S := by
        intro i hi
        simp only [mem_map, Fin.coe_succEmb] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        simpa [T] using hj
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · have hcard : #T + 1 ≤ #S := by
          have := card_le_card (insert_subset h0 hT)
          rwa [card_insert_of_notMem (by simp), card_map] at this
        refine ⟨0, Submodule.zero_mem _, reedMullerMonomial T,
          reedMullerMonomial_mem_reedMuller (by simp only [Set.mem_ofPred_eq] at hS; omega),
          fun b y => ?_⟩
        rw [reedMullerMonomial_cons, ite_eq_left h0]
        simp [T]
      · have hcard : #T ≤ #S := by simpa using card_le_card hT
        refine ⟨reedMullerMonomial T, reedMullerMonomial_mem_reedMuller (hcard.trans hS),
          0, Submodule.zero_mem _, fun b y => ?_⟩
        rw [reedMullerMonomial_cons, ite_eq_right h0]
        simp [T]
    | zero => exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, fun b y => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨u, hu, v, hv, h⟩ := hf
      obtain ⟨u', hu', v', hv', h'⟩ := hg
      exact ⟨u + u', Submodule.add_mem _ hu hu', v + v', Submodule.add_mem _ hv hv',
        fun b y => by simp only [Pi.add_apply, h, h']; ring⟩
    | smul a f _ hf =>
      obtain ⟨u, hu, v, hv, h⟩ := hf
      exact ⟨a • u, Submodule.smul_mem _ a hu, a • v, Submodule.smul_mem _ a hv,
        fun b y => by simp only [Pi.smul_apply, smul_eq_mul, h]; ring⟩
  · rintro ⟨u, hu, v, hv, h⟩
    have hf : f = (fun x => u (Fin.tail x)) + fun x => x 0 * v (Fin.tail x) := by
      ext x
      rw [← Fin.cons_self_tail x, h]
      simp
    rw [hf]
    exact Submodule.add_mem _ (comp_tail_mem_reedMuller hu) (mul_comp_tail_mem_reedMuller hv)

/-- The weight of a binary word indexed by `Fin (m + 1) → ZMod 2` is the sum of the weights of
its two halves, on the points with first coordinate `0` and with first coordinate `1`. -/
theorem hammingNorm_eq_add_cons {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    hammingNorm f = hammingNorm (fun y => f (Fin.cons 0 y)) +
      hammingNorm (fun y => f (Fin.cons 1 y)) := by
  classical
  have h (g : (Fin m → ZMod 2) → ZMod 2) :
      hammingNorm g = ∑ y, if g y ≠ 0 then 1 else 0 := by
    rw [hammingNorm, card_filter]
  rw [hammingNorm, card_filter, h, h,
    ← (Fin.consEquiv fun _ : Fin (m + 1) => ZMod 2).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The weight of a binary word `v` is at most the weight of `u` plus the weight of `u + v`. -/
theorem hammingNorm_le_hammingNorm_add_hammingNorm_add {ι : Type*} [Fintype ι]
    (u v : ι → ZMod 2) :
    hammingNorm v ≤ hammingNorm u + hammingNorm (u + v) := by
  have h := hammingDist_triangle u 0 (u + v)
  rwa [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm_sub,
    sub_add_cancel_left, hammingNorm_neg] at h

/-- The induction step for the distance of Reed-Muller codes: if `R(r, m)` has distance at
least `2 * d` and `R(r + 1, m)` has distance at least `d`, then `R(r + 1, m + 1)` has distance
at least `2 * d` (Gottesman, Claim 4.9, p. 68, with `d = 2 ^ (m - r - 1)`).

**Book erratum:** the claim is stated with equalities, but its proof uses and gives lower
bounds only (it says that words have a given weight where it means at least that weight). The
equalities are part of Theorem 4.8. -/
theorem two_mul_le_minDist_reedMuller_succ {r m d : ℕ}
    (h1 : ((2 * d : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedMuller r m : Set ((Fin m → ZMod 2) → ZMod 2)))
    (h2 : (d : ℕ∞) ≤
      ClassicalCode.minDist (reedMuller (r + 1) m : Set ((Fin m → ZMod 2) → ZMod 2))) :
    ((2 * d : ℕ) : ℕ∞) ≤ ClassicalCode.minDist
      (reedMuller (r + 1) (m + 1) : Set ((Fin (m + 1) → ZMod 2) → ZMod 2)) := by
  rw [LinearCode.natCast_le_minDist_iff] at h1 h2 ⊢
  intro f hf hf0
  obtain ⟨u, hu, v, hv, h⟩ := mem_reedMuller_succ_iff.1 hf
  have hw : hammingNorm f = hammingNorm u + hammingNorm (u + v) := by
    rw [hammingNorm_eq_add_cons]
    congr 1 <;> congr 1 <;> ext y <;> simp [h]
  rw [hw]
  by_cases hv0 : v = 0
  · subst hv0
    have hu0 : u ≠ 0 := by
      rintro rfl
      refine hf0 (funext fun x => ?_)
      rw [← Fin.cons_self_tail x, h]
      simp
    have := h2 u hu hu0
    rw [add_zero]
    omega
  · exact (h1 v hv hv0).trans (hammingNorm_le_hammingNorm_add_hammingNorm_add u v)

/-- The zeroth-order Reed-Muller code is the repetition code: its only nonzero word is the
all-ones word. -/
theorem eq_one_of_mem_reedMuller_zero {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf : f ∈ reedMuller 0 m) (hf0 : f ≠ 0) : f = 1 := by
  have hle : reedMuller 0 m ≤ Submodule.span (ZMod 2) {1} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hS, rfl⟩
    rw [Set.mem_ofPred_eq, Nat.le_zero, card_eq_zero] at hS
    subst hS
    simp
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hf)
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp at hf0
  · simp

/-- Lower bound for the distance of Reed-Muller codes: `R(r, m)` has distance at least
`2 ^ (m - r)`, for every `r` (for `r ≥ m` the bound is `1`). -/
theorem pow_le_minDist_reedMuller (m r : ℕ) :
    ((2 ^ (m - r) : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedMuller r m : Set ((Fin m → ZMod 2) → ZMod 2)) := by
  induction m generalizing r with
  | zero => simpa using ClassicalCode.one_le_minDist _
  | succ m ih =>
    rcases r with _ | r
    · rw [LinearCode.natCast_le_minDist_iff]
      intro f hf hf0
      rw [eq_one_of_mem_reedMuller_zero hf hf0]
      have := hammingNorm_reedMullerMonomial (∅ : Finset (Fin (m + 1)))
      simp_all
    · by_cases hrm : m ≤ r
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        simpa using ClassicalCode.one_le_minDist _
      · have h1 := ih r
        have h2 := ih (r + 1)
        have he : 2 ^ (m - r) = 2 * 2 ^ (m - (r + 1)) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [he] at h1
        rw [Nat.add_sub_add_right]
        have := two_mul_le_minDist_reedMuller_succ h1 h2
        rwa [← he] at this

/-- The distance of `R(r, m)` is `2 ^ (m - r)` for `r ≤ m`
(Gottesman, Theorem 4.8, p. 67). With `m = r + s` the distance is `2 ^ s`.

**Book erratum:** the text after Definition 4.10 gives the weight of a product of `s` vectors
as `2 ^ (n - s)`; the exponent is `m - s`. -/
theorem minDist_reedMuller (r s : ℕ) :
    ClassicalCode.minDist (reedMuller r (r + s) : Set ((Fin (r + s) → ZMod 2) → ZMod 2)) =
      ((2 ^ s : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (by simpa using pow_le_minDist_reedMuller (r + s) r)
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (r + s))))
    (n := r) (by simp)
  have hw := hammingNorm_reedMullerMonomial S
  rw [hS, pow_add, mul_comm (2 ^ r), Nat.mul_left_inj (by positivity)] at hw
  have h0 : reedMullerMonomial S ≠ 0 := by
    intro h
    rw [h, hammingNorm_zero] at hw
    exact (pow_pos two_pos s).ne' hw.symm
  rw [← hw]
  exact LinearCode.minDist_le_hammingNorm _ (reedMullerMonomial_mem_reedMuller hS.le) h0

/-- For `r ≤ m`, the Reed-Muller code `R(r, m)` has length `2 ^ m`, dimension
`∑ i ≤ r, (m choose i)` and distance `2 ^ (m - r)` (Gottesman, Theorem 4.8, p. 67). -/
theorem reedMuller_hasParams (r s : ℕ) :
    (reedMuller r (r + s)).HasParams (2 ^ (r + s)) (∑ i ∈ range (r + 1), (r + s).choose i)
      (2 ^ s) where
  card_index := by simp
  finrank_eq := finrank_reedMuller r (r + s)
  minDist_eq := minDist_reedMuller r s

/-! ### Duality -/

/-- The sum of the entries of a binary word is its weight modulo `2`. -/
theorem sum_zmod_two_eq_hammingNorm {α : Type*} [Fintype α] (g : α → ZMod 2) :
    ∑ x, g x = (hammingNorm g : ZMod 2) := by
  classical
  rw [hammingNorm, ← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact (ZMod.two_ne_zero_iff_eq_one _).1 h
  · exact not_not.1 h

/-- A monomial is the indicator of the points where all its variables are `1`. -/
theorem reedMullerMonomial_eq_ite {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    reedMullerMonomial S x = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  have h (a : ZMod 2) : a = if a = 1 then 1 else 0 := by revert a; decide
  rw [reedMullerMonomial_apply, prod_congr rfl fun i _ => h (x i), prod_boole]
  congr

/-- The product of two monomials is the monomial in the union of their variables. -/
theorem reedMullerMonomial_mul {m : ℕ} (S T : Finset (Fin m)) :
    reedMullerMonomial S * reedMullerMonomial T = reedMullerMonomial (S ∪ T) := by
  classical
  ext x
  simp only [Pi.mul_apply, reedMullerMonomial_eq_ite, ite_zero_mul_ite_zero, mul_one,
    forall_mem_union]

/-- Two monomials in fewer than `m` variables together are orthogonal. -/
theorem dotProduct_reedMullerMonomial {m : ℕ} {S T : Finset (Fin m)} (h : #(S ∪ T) < m) :
    reedMullerMonomial S ⬝ᵥ reedMullerMonomial T = 0 := by
  classical
  have hw := hammingNorm_reedMullerMonomial (S ∪ T)
  have hd : 2 ∣ hammingNorm (reedMullerMonomial (S ∪ T)) := by
    have : 2 ^ #(S ∪ T) * 2 ∣ 2 ^ #(S ∪ T) * hammingNorm (reedMullerMonomial (S ∪ T)) := by
      rw [mul_comm (2 ^ #(S ∪ T)) (hammingNorm _), hw, ← pow_succ]
      exact pow_dvd_pow 2 h
    exact (Nat.mul_dvd_mul_iff_left (by positivity)).1 this
  have he (x : Fin m → ZMod 2) :
      reedMullerMonomial S x * reedMullerMonomial T x = reedMullerMonomial (S ∪ T) x :=
    congrFun (reedMullerMonomial_mul S T) x
  rw [dotProduct]
  simp only [he]
  rw [sum_zmod_two_eq_hammingNorm, (ZMod.natCast_eq_zero_iff _ _).2 hd]

/-- For `m = r + s + 1`, the binomial coefficients `(m choose i)` with `i ≤ s` and those with
`i ≤ r` add up to `2 ^ m`. -/
theorem sum_choose_add_sum_choose (r s : ℕ) :
    ∑ i ∈ range (s + 1), (r + s + 1).choose i + ∑ i ∈ range (r + 1), (r + s + 1).choose i =
      2 ^ (r + s + 1) := by
  have h : ∑ i ∈ range (r + 1), (r + s + 1).choose i =
      ∑ i ∈ range (r + 1), (r + s + 1).choose (s + 1 + i) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [h, ← sum_range_add, show s + 1 + (r + 1) = r + s + 1 + 1 by omega, Nat.sum_range_choose]

/-- The dual of `R(r, m)` is `R(m - r - 1, m)` for `r < m`
(Gottesman, Theorem 4.11, p. 69). With `m = r + s + 1` the dual of `R(r, m)` is `R(s, m)`. -/
theorem dual_reedMuller (r s : ℕ) :
    (reedMuller r (r + s + 1)).dual = reedMuller s (r + s + 1) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    rw [SetLike.mem_coe, LinearCode.mem_dual]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, hS, rfl⟩ := hx
      refine dotProduct_reedMullerMonomial ((card_union_le S T).trans_lt ?_)
      simp only [Set.mem_ofPred_eq] at hS hT
      omega
    | zero => exact zero_dotProduct _
    | add x x' _ _ hx hx' => rw [add_dotProduct, hx, hx', add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  · have h := LinearCode.finrank_dual_add_finrank (reedMuller r (r + s + 1))
    have h' := sum_choose_add_sum_choose r s
    rw [finrank_reedMuller] at h ⊢
    simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, prod_const, card_univ] at h
    omega

/-- `R(r, 2 r + 1)` is self-dual (Gottesman, Corollary 4.12, p. 69). -/
theorem isSelfDual_reedMuller (r : ℕ) : (reedMuller r (2 * r + 1)).IsSelfDual := by
  have h : 2 * r + 1 = r + r + 1 := by omega
  rw [h]
  exact dual_reedMuller r r

/-- `R(r, m)` is weakly self-dual for `m ≥ 2 r + 1`
(Gottesman, Corollary 4.12, p. 69). -/
theorem isWeaklySelfDual_reedMuller {r m : ℕ} (h : 2 * r + 1 ≤ m) :
    (reedMuller r m).IsWeaklySelfDual := by
  obtain ⟨s, rfl⟩ : ∃ s, m = r + s + 1 := ⟨m - r - 1, by omega⟩
  rw [LinearCode.IsWeaklySelfDual, dual_reedMuller]
  exact reedMuller_mono (by omega) _

/-! ### The punctured first-order code -/

/-- The words of `R(1, m)` without constant term, restricted to the nonzero points, form the
dual of the binary Hamming code with `m` checks (Gottesman, Theorem 4.10, p. 69). Its
parameters `[2 ^ m - 1, m, 2 ^ (m - 1)]` are `hasParams_dual_binaryHammingCode`.

**Book erratum:** the proof says that the columns of the matrix are the binary expansions of
the vectors `v_i`; they are the binary expansions of the coordinate labels `j`. With the
coordinates indexed by points, the column at the point `x` is `x` itself. -/
theorem restrict_span_coord_eq_dual_binaryHammingCode (m : ℕ) :
    LinearCode.restrict (Subtype.val : {v : Fin m → ZMod 2 // v ≠ 0} → Fin m → ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun (i : Fin m) (x : Fin m → ZMod 2) => x i)) =
      (binaryHammingCode (Fin m)).dual := by
  rw [binaryHammingCode, LinearCode.dual_ofCheck, LinearCode.restrict, Submodule.map_span,
    LinearCode.ofGenerator, ← Set.range_comp]
  rfl
