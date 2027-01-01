/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.Theorem

/-!
# The counting lower bound for gate synthesis

Gottesman's Theorem 15.2 says that with the gate set Clifford + `R_{π/8}` every `U ∈ SU(2)` is
approximated to accuracy `δ` by a circuit of size `O(log 1/δ)`, and the text after it says that
"this is the optimal asymptotic scaling possible, which can be shown by a counting argument: you
need at least this many gates so that every point in `SU(D)` is in a ball of radius `δ` from the
exactly achievable gates". Before Theorem 15.2 it also says that for `D = 2 ^ n` the number of
gates must grow exponentially in `n`. This file proves the counting argument, for an arbitrary
finite gate set in `SU(D)`.

1. **Counting words.** Over an alphabet of `g` letters there are at most `(g + 1) ^ L` words of
   length at most `L` (`card_wordsUpTo_le`): `∑_{k ≤ L} g ^ k ≤ ∑_{k ≤ L} C(L, k) g ^ k`.

2. **A separated set.** The diagonal matrices `diag (e^{i θ_j})` with `∑ θ_j = 0` lie in
   `SU(D)`. Letting the `D - 1` free phases range over the grid `(π / K) {0, …, K - 1}` gives
   `K ^ (D - 1)` points of `SU(D)` (`torusPoint`) at pairwise operator-norm distance at least
   `2 / K` (`two_div_le_norm_torusPoint_sub`): two distinct points differ in some diagonal entry,
   and `|e^{i α} - e^{i β}| = 2 |sin ((α - β) / 2)| ≥ (2 / π) |α - β|` for `|α - β| ≤ π`.

3. **Packing.** If the words of length `≤ L` over `S` form an `ε`-net (`IsNet`) and `K ε < 1`,
   distinct grid points need distinct words, so `K ^ (D - 1) ≤ (g + 1) ^ L`
   (`IsNet.pow_le_card_add_one_pow`). With `K = ⌊1 / (2 ε)⌋` this is
   `(D - 1) log (1 / (4 ε)) ≤ L log (g + 1)` (`IsNet.log_le`), so `L ≥ log (1/ε) / (2 log (g+1))`
   for `ε ≤ 1/16` and `D ≥ 2` (`IsNet.log_inv_le`): the `O(log 1/δ)` of Theorem 15.2 cannot be
   improved, for any finite gate set. For `D = 2 ^ n` the bound is `(2 ^ n - 1) log (1/(4ε))`,
   exponential in `n` (`IsNet.qubits_log_le`). For `SU(2)` a grid of `K ^ 3` unit quaternions
   `(√(1 - |v|²), v)`, `v ∈ (1 / 2K) {0, …, K - 1}³`, is `1 / (2K)`-separated (`gridSU`,
   `inv_two_mul_le_norm_gridSU_sub`, using that `SU(2) ≅ S³` is an isometry for the operator
   norm), which gives the exponent `3 = dim SU(2)`: `3 log (1 / (16 ε)) ≤ L log (g + 1)`
   (`IsNet.su2_log_le`).

4. **Clifford + T.** For the gate set `{H, H†, T, T†}` of
   `FTQCLean.FT.Synthesis.SolovayKitaev.Theorem` the shortest word approximating every `U ∈ SU(2)`
   within `ε` has length between `log (1/(4ε)) / log 5` and `K log^κ (1/ε)`
   (`cliffordT_length_sandwich`), the second bound being the Solovay–Kitaev theorem
   (`solovayKitaev_cliffordT`); with the quaternion grid, `3 log (1 / (16 ε)) ≤ L log 5`
   (`cliffordT_three_log_le`).

The upper bound `O(log 1/δ)` of Theorem 15.2 is formalized only under the norm-equation
hypothesis (`FTQCLean.FT.Synthesis.Statement`). For
general `D` the torus gives the exponent `D - 1` rather than the optimal `D² - 1` of a volume
argument (for `D = 2` the quaternion grid gives the optimal `3`); this suffices for both claims
of the book.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.1.2, Theorems 15.1 and 15.2 and the paragraphs around them; A. W. Harrow, B. Recht,
I. L. Chuang, *Efficient discrete approximations of quantum gates*, J. Math. Phys. 43 (2002),
4445–4451, for the counting argument.

## Main definitions

* `SolovayKitaev.wordsUpTo S L`: the words of length at most `L` over a finite alphabet `S`.
* `SolovayKitaev.phaseDiag θ`, `SolovayKitaev.torusPoint i₀ K k`: diagonal phase matrices and
  the grid of `K ^ (D - 1)` points of the maximal torus of `SU(D)`.
* `SolovayKitaev.gridQuat`, `SolovayKitaev.gridSU`: a grid of `K ^ 3` points of `SU(2)`.

## Main statements

* `SolovayKitaev.card_wordsUpTo_le`: at most `(g + 1) ^ L` words.
* `SolovayKitaev.two_div_le_norm_torusPoint_sub`: the grid is `2 / K`-separated.
* `SolovayKitaev.card_le_card_of_separated`: the packing lemma.
* `SolovayKitaev.IsNet.pow_le_card_add_one_pow`, `SolovayKitaev.IsNet.log_le`,
  `SolovayKitaev.IsNet.log_inv_le`: the counting lower bound `L = Ω(log 1/ε)`.
* `SolovayKitaev.IsNet.qubits_log_le`: exponential growth in the number of qubits.
* `SolovayKitaev.inv_two_mul_le_norm_gridSU_sub`, `SolovayKitaev.IsNet.su2_pow_three_le`,
  `SolovayKitaev.IsNet.su2_log_le`, `SolovayKitaev.cliffordT_three_log_le`: the exponent
  `3 = dim SU(2)`.
* `SolovayKitaev.cliffordT_length_sandwich`: Clifford + T word lengths are between
  `log (1/(4ε)) / log 5` and `K log^κ (1/ε)`.
-/

open Matrix Finset
open scoped Quaternion
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

open Universality (quatMat)

/-! ### Counting words -/

section Counting

variable {G : Type*} [DecidableEq G]

/-- The words of length at most `L` over the finite alphabet `S`, as a finset of lists. -/
def wordsUpTo (S : Finset G) (L : ℕ) : Finset (List G) :=
  (range (L + 1)).biUnion fun k => (Fintype.piFinset fun _ : Fin k => S).image List.ofFn

theorem mem_wordsUpTo {S : Finset G} {L : ℕ} {l : List G} (hl : ∀ g ∈ l, g ∈ S)
    (hL : l.length ≤ L) : l ∈ wordsUpTo S L := by
  simp only [wordsUpTo, mem_biUnion, mem_range, mem_image, Fintype.mem_piFinset]
  exact ⟨l.length, Nat.lt_succ_of_le hL, l.get, fun i => hl _ (List.get_mem l i),
    List.ofFn_get l⟩

/-- **Counting words**: over an alphabet of `g` letters there are at most `(g + 1) ^ L` words of
length at most `L`. -/
theorem card_wordsUpTo_le (S : Finset G) (L : ℕ) : (wordsUpTo S L).card ≤ (S.card + 1) ^ L := by
  calc (wordsUpTo S L).card
      ≤ ∑ k ∈ range (L + 1), ((Fintype.piFinset fun _ : Fin k => S).image List.ofFn).card :=
        card_biUnion_le
    _ ≤ ∑ k ∈ range (L + 1), S.card ^ k := by
        refine sum_le_sum fun k _ => card_image_le.trans ?_
        simp [Fintype.card_piFinset]
    _ ≤ ∑ k ∈ range (L + 1), S.card ^ k * 1 ^ (L - k) * L.choose k := by
        refine sum_le_sum fun k hk => ?_
        rw [one_pow, mul_one]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simp at hk; omega))
    _ = (S.card + 1) ^ L := (add_pow _ _ _).symm

end Counting

/-! ### The packing lemma -/

/-- **Packing.** If every point of a finite set `P` is within `ε` of a point of `W` and distinct
points of `P` are more than `2 ε` apart, then `P` has at most as many points as `W`. -/
theorem card_le_card_of_separated {X : Type*} [PseudoMetricSpace X] {P W : Finset X} {ε : ℝ}
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * ε < dist x y) (hW : ∀ x ∈ P, ∃ w ∈ W, dist w x ≤ ε) :
    P.card ≤ W.card := by
  classical
  choose! f hfW hf using hW
  refine card_le_card_of_injOn f (fun x hx => hfW x hx) ?_
  intro x hx y hy hxy
  by_contra hne
  have h1 := hsep x hx y hy hne
  have h2 : dist x y ≤ 2 * ε := by
    calc dist x y ≤ dist (f x) x + dist (f y) y := by
          rw [show f x = f y from hxy]
          exact dist_triangle_left x y (f y)
      _ ≤ 2 * ε := by linarith [hf x hx, hf y hy]
  linarith

/-! ### A separated grid in the maximal torus of `SU(D)` -/

section Torus

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- The diagonal unitary with phases `e^{i θ_j}`. -/
noncomputable def phaseDiag (θ : n → ℝ) : Matrix n n ℂ :=
  diagonal fun j => Complex.exp (θ j * Complex.I)

theorem phaseDiag_mem (θ : n → ℝ) (hθ : ∑ j, θ j = 0) :
    phaseDiag θ ∈ specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · rw [phaseDiag, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext j
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  · rw [phaseDiag, det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul]
    simp [← Complex.ofReal_sum, hθ]

/-- `|e^{i α} - e^{i β}| ≥ (2 / π) |α - β|` when `|α - β| ≤ π`. -/
theorem two_div_pi_mul_le_norm_exp_sub {α β : ℝ} (h : |α - β| ≤ Real.pi) :
    2 / Real.pi * |α - β| ≤ ‖Complex.exp (α * Complex.I) - Complex.exp (β * Complex.I)‖ := by
  have hsplit : Complex.exp (α * Complex.I) - Complex.exp (β * Complex.I) =
      (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) * Complex.exp (β * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have hx0 : 0 ≤ |α - β| / 2 := by positivity
  have hx1 : |α - β| / 2 ≤ Real.pi / 2 := by linarith
  have hs := Real.mul_le_sin hx0 hx1
  have habs : |Real.sin ((α - β) / 2)| = Real.sin (|α - β| / 2) := by
    rcases le_total 0 (α - β) with hab | hab
    · rw [abs_of_nonneg hab, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg hab])
    · rw [abs_of_nonpos hab, show (α - β) / 2 = -(-(α - β) / 2) by ring, Real.sin_neg,
        abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos hab])
  rw [habs]
  have hpi := Real.pi_pos
  calc 2 / Real.pi * |α - β| = 2 * (2 / Real.pi * (|α - β| / 2)) := by ring
    _ ≤ 2 * Real.sin (|α - β| / 2) := by linarith

/-- The operator norm of a difference of diagonal phase matrices is at least the difference of
any one pair of diagonal entries. -/
theorem norm_exp_sub_le_norm_phaseDiag_sub (θ θ' : n → ℝ) (j : n) :
    ‖Complex.exp (θ j * Complex.I) - Complex.exp (θ' j * Complex.I)‖ ≤
      ‖phaseDiag θ - phaseDiag θ'‖ := by
  rw [phaseDiag, phaseDiag, diagonal_sub, l2_opNorm_diagonal]
  exact norm_le_pi_norm (fun j => Complex.exp (θ j * Complex.I) -
    Complex.exp (θ' j * Complex.I)) j

/-- The phases of a grid point: `(π / K) k_j` on the coordinates `j ≠ i₀`, and minus their sum
on `i₀`. -/
noncomputable def torusPhases (i₀ : n) (K : ℕ) (k : {j // j ≠ i₀} → Fin K) (j : n) : ℝ :=
  if h : j = i₀ then -∑ j' : {j // j ≠ i₀}, Real.pi / K * (k j' : ℕ) else
    Real.pi / K * (k ⟨j, h⟩ : ℕ)

theorem sum_torusPhases (i₀ : n) (K : ℕ) (k : {j // j ≠ i₀} → Fin K) :
    ∑ j, torusPhases i₀ K k j = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  have h0 : torusPhases i₀ K k i₀ = -∑ j' : {j // j ≠ i₀}, Real.pi / K * (k j' : ℕ) := by
    simp [torusPhases]
  have h1 : ∀ j : {j // j ≠ i₀}, torusPhases i₀ K k j = Real.pi / K * (k j : ℕ) := fun j => by
    simp [torusPhases, j.property]
  rw [h0, Finset.sum_congr rfl fun j _ => h1 j]
  ring

/-- The grid point of `SU(D)` with free phases `(π / K) k`. -/
noncomputable def torusPoint (i₀ : n) (K : ℕ) (k : {j // j ≠ i₀} → Fin K) : SU[n] :=
  ⟨phaseDiag (torusPhases i₀ K k), phaseDiag_mem _ (sum_torusPhases i₀ K k)⟩

/-- **The grid is separated**: distinct grid points are at operator-norm distance at least
`2 / K`. -/
theorem two_div_le_norm_torusPoint_sub (i₀ : n) (K : ℕ) {k k' : {j // j ≠ i₀} → Fin K}
    (hkk : k ≠ k') :
    2 / (K : ℝ) ≤ ‖((torusPoint i₀ K k : SU[n]) : Matrix n n ℂ) - torusPoint i₀ K k'‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hkk
  have hK : 0 < K := Fin.pos (k j)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hθ : ∀ k : {j // j ≠ i₀} → Fin K,
      torusPhases i₀ K k j = Real.pi / K * (k j : ℕ) := fun k => by
    simp [torusPhases, j.property]
  have hdiff : torusPhases i₀ K k j - torusPhases i₀ K k' j =
      Real.pi / K * (((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)) := by
    rw [hθ, hθ]; ring
  -- the integer difference is between `1` and `K - 1` in absolute value
  have hint1 : 1 ≤ |((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)| := by
    have hne : ((k j : ℕ) : ℤ) ≠ ((k' j : ℕ) : ℤ) := by
      exact_mod_cast fun h => hj (Fin.ext h)
    have h1 : (1 : ℤ) ≤ |((k j : ℕ) : ℤ) - ((k' j : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast h1
  have hint2 : |((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)| ≤ K := by
    have ha : ((k j : ℕ) : ℝ) < K := by exact_mod_cast (k j).isLt
    have hb : ((k' j : ℕ) : ℝ) < K := by exact_mod_cast (k' j).isLt
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (k j : ℕ) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (k' j : ℕ) : (0 : ℝ) ≤ _)]
  have habs : |torusPhases i₀ K k j - torusPhases i₀ K k' j| =
      Real.pi / K * |((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)| := by
    rw [hdiff, abs_mul, abs_of_pos (div_pos hpi hKr)]
  have hle : |torusPhases i₀ K k j - torusPhases i₀ K k' j| ≤ Real.pi := by
    rw [habs]
    calc Real.pi / K * |((k j : ℕ) : ℝ) - ((k' j : ℕ) : ℝ)| ≤ Real.pi / K * K :=
          mul_le_mul_of_nonneg_left hint2 (div_pos hpi hKr).le
      _ = Real.pi := div_mul_cancel₀ _ hKr.ne'
  calc 2 / (K : ℝ) = 2 / Real.pi * (Real.pi / K * 1) := by field_simp
    _ ≤ 2 / Real.pi * |torusPhases i₀ K k j - torusPhases i₀ K k' j| := by
        rw [habs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hint1 (div_pos hpi hKr).le) (by positivity)
    _ ≤ _ := two_div_pi_mul_le_norm_exp_sub hle
    _ ≤ _ := norm_exp_sub_le_norm_phaseDiag_sub _ _ (j : n)

theorem torusPoint_injective (i₀ : n) (K : ℕ) : Function.Injective (torusPoint i₀ K) := by
  intro k k' h
  by_contra hne
  have h1 := two_div_le_norm_torusPoint_sub i₀ K hne
  rw [h, sub_self, norm_zero] at h1
  obtain ⟨j, -⟩ := Function.ne_iff.mp hne
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos (k j)
  have : (0 : ℝ) < 2 / K := by positivity
  linarith

end Torus

/-! ### The counting lower bound -/

section LowerBound

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- **The counting bound** (Gottesman, remarks after Theorems 15.1 and 15.2). Let `S ⊆ SU(D)`
be contained in a finite set `F` of `g` gates. If the words of length at most `L` over `S` form
an `ε`-net of `SU(D)` and `K ε < 1`, then `K ^ (D - 1) ≤ (g + 1) ^ L`. -/
theorem IsNet.pow_le_card_add_one_pow {S : Set SU[n]} {F : Finset SU[n]} (hSF : S ⊆ F)
    {L : ℕ} {ε : ℝ} (hnet : IsNet S L ε) {K : ℕ} (hK : (K : ℝ) * ε < 1) :
    K ^ (Fintype.card n - 1) ≤ (F.card + 1) ^ L := by
  classical
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · simp [Fintype.card_eq_zero, Nat.one_le_iff_ne_zero]
  let P : Finset SU[n] := univ.image (torusPoint i₀ K)
  let W : Finset SU[n] := (wordsUpTo F L).image List.prod
  have hP : P.card = K ^ (Fintype.card n - 1) := by
    rw [card_image_of_injective _ (torusPoint_injective i₀ K), card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hW : W.card ≤ (F.card + 1) ^ L := card_image_le.trans (card_wordsUpTo_le F L)
  rw [← hP]
  refine le_trans (card_le_card_of_separated (ε := ε) ?_ ?_) hW
  · simp only [P, mem_image, mem_univ, true_and]
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    obtain ⟨j, -⟩ := Function.ne_iff.mp hkk
    have hKpos : (0 : ℝ) < K := by exact_mod_cast Fin.pos (k j)
    rw [dist_specialUnitary]
    refine lt_of_lt_of_le ?_ (two_div_le_norm_torusPoint_sub i₀ K hkk)
    rw [lt_div_iff₀ hKpos]
    linarith
  · simp only [P, mem_image, mem_univ, true_and]
    rintro _ ⟨k, rfl⟩
    obtain ⟨l, hl, hlen, hdist⟩ := hnet (torusPoint i₀ K k)
    refine ⟨l.prod, mem_image_of_mem _ (mem_wordsUpTo (fun g hg => hSF (hl g hg)) hlen), ?_⟩
    rwa [dist_specialUnitary]

/-- For `x ≥ 1`, `⌊x⌋ ≥ x / 2`. -/
theorem half_le_natFloor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  rcases lt_or_ge x 2 with h2 | h2
  · have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
    linarith
  · have := Nat.lt_floor_add_one x
    linarith

/-- **The counting lower bound, logarithmic form**: if the words of length at most `L` over a gate
set of (at most) `g` gates form an `ε`-net of `SU(D)` (`D ≥ 1`) with `0 < ε ≤ 1/2`, then
`(D - 1) log (1 / (4 ε)) ≤ L log (g + 1)`. -/
theorem IsNet.log_le [Nonempty n] {S : Set SU[n]} {F : Finset SU[n]} (hSF : S ⊆ F) {L : ℕ} {ε : ℝ}
    (hnet : IsNet S L ε) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ((Fintype.card n : ℝ) - 1) * Real.log (1 / (4 * ε)) ≤ L * Real.log (F.card + 1) := by
  have hn : 0 < Fintype.card n := Fintype.card_pos
  set K := ⌊1 / (2 * ε)⌋₊ with hKdef
  have hx1 : 1 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hKlow : 1 / (4 * ε) ≤ K := by
    have := half_le_natFloor hx1
    calc 1 / (4 * ε) = 1 / (2 * ε) / 2 := by field_simp; ring
      _ ≤ K := this
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKlow
  have hKε : (K : ℝ) * ε < 1 := by
    have : (K : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
    calc (K : ℝ) * ε ≤ 1 / (2 * ε) * ε := mul_le_mul_of_nonneg_right this hε.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hpow := hnet.pow_le_card_add_one_pow hSF hKε
  have hpowR : ((K : ℝ)) ^ (Fintype.card n - 1) ≤ ((F.card : ℝ) + 1) ^ L := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hKpos _) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hcast : ((Fintype.card n - 1 : ℕ) : ℝ) = (Fintype.card n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hlog
  have hD : (0 : ℝ) ≤ (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    linarith
  calc ((Fintype.card n : ℝ) - 1) * Real.log (1 / (4 * ε))
      ≤ ((Fintype.card n : ℝ) - 1) * Real.log K :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hKlow) hD
    _ ≤ L * Real.log (F.card + 1) := hlog

/-- **Optimality of `O(log 1/δ)`** (Gottesman, after Theorem 15.2): for `D ≥ 2`, a gate set of
`g` gates whose words of length at most `L` form an `ε`-net of `SU(D)` with `0 < ε ≤ 1/16` needs
`L ≥ log (1/ε) / (2 log (g + 1))`. -/
theorem IsNet.log_inv_le [Nonempty n] {S : Set SU[n]} {F : Finset SU[n]} (hSF : S ⊆ F)
    (hD : 2 ≤ Fintype.card n)
    {L : ℕ} {ε : ℝ} (hnet : IsNet S L ε) (hε : 0 < ε) (hε16 : ε ≤ 1 / 16) :
    Real.log (1 / ε) ≤ 2 * L * Real.log (F.card + 1) := by
  have h := hnet.log_le hSF hε (by linarith)
  have hD' : (1 : ℝ) ≤ (Fintype.card n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hD
    linarith
  have h16 : Real.log 16 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hε]; linarith)
  have hsplit : Real.log (1 / (4 * ε)) = Real.log (1 / ε) - Real.log 4 := by
    rw [one_div, one_div, mul_inv, Real.log_mul (by norm_num) (by positivity), Real.log_inv,
      Real.log_inv]
    ring
  have h4 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hpos : 0 ≤ Real.log (1 / (4 * ε)) := by
    rw [hsplit]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have h2 : Real.log (1 / (4 * ε)) ≤ L * Real.log (F.card + 1) :=
    le_trans (le_mul_of_one_le_left hpos hD') h
  rw [hsplit] at h2
  linarith

/-- **Many qubits** (Gottesman, after Theorem 15.1): on `m` qubits (`D = 2 ^ m`) an `ε`-net of
words of length `L` over `g` gates needs `(2 ^ m - 1) log (1 / (4 ε)) ≤ L log (g + 1)`: for fixed
`ε < 1/4` the length grows exponentially in `m`. -/
theorem IsNet.qubits_log_le {m : ℕ} {S : Set SU[Fin m → Fin 2]} {F : Finset SU[Fin m → Fin 2]}
    (hSF : S ⊆ F) {L : ℕ} {ε : ℝ} (hnet : IsNet S L ε) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ((2 : ℝ) ^ m - 1) * Real.log (1 / (4 * ε)) ≤ L * Real.log (F.card + 1) := by
  have h := hnet.log_le hSF hε hε2
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h

end LowerBound

/-! ### `SU(2)`: the dimension `3` from a grid of unit quaternions -/

section SU2Grid

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- The imaginary coordinates `k_i / (2 K)` of a grid point. -/
noncomputable def quatCoord (K : ℕ) (k : Fin 3 → Fin K) (i : Fin 3) : ℝ := (k i : ℕ) / (2 * K)

/-- The unit quaternion `(√(1 - |v|²), v)` with imaginary part `v = k / (2 K)`. -/
noncomputable def gridQuat (K : ℕ) (k : Fin 3 → Fin K) : ℍ :=
  ⟨Real.sqrt (1 - ∑ i, quatCoord K k i ^ 2), quatCoord K k 0, quatCoord K k 1, quatCoord K k 2⟩

theorem quatCoord_nonneg (K : ℕ) (k : Fin 3 → Fin K) (i : Fin 3) : 0 ≤ quatCoord K k i := by
  unfold quatCoord; positivity

theorem quatCoord_le (K : ℕ) (k : Fin 3 → Fin K) (i : Fin 3) : quatCoord K k i ≤ 1 / 2 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos (k i)
  have hk : ((k i : ℕ) : ℝ) ≤ K := by exact_mod_cast (k i).isLt.le
  unfold quatCoord
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem sum_quatCoord_sq_le (K : ℕ) (k : Fin 3 → Fin K) : ∑ i, quatCoord K k i ^ 2 ≤ 1 := by
  have h : ∀ i, quatCoord K k i ^ 2 ≤ 1 / 4 := fun i => by
    have h0 := quatCoord_nonneg K k i
    have h1 := quatCoord_le K k i
    nlinarith
  calc ∑ i, quatCoord K k i ^ 2 ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ ≤ 1 := by norm_num

theorem gridQuat_mem_unitary (K : ℕ) (k : Fin 3 → Fin K) : gridQuat K k ∈ unitary ℍ := by
  have hs := sum_quatCoord_sq_le K k
  have hn : Quaternion.normSq (gridQuat K k) = 1 := by
    rw [Quaternion.normSq_def']
    change Real.sqrt (1 - ∑ i, quatCoord K k i ^ 2) ^ 2 + quatCoord K k 0 ^ 2 +
      quatCoord K k 1 ^ 2 + quatCoord K k 2 ^ 2 = 1
    rw [Real.sq_sqrt (by linarith), Fin.sum_univ_three]
    ring
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hn]
  exact ⟨rfl, rfl⟩

/-- The grid point of `SU(2)`. -/
noncomputable def gridSU (K : ℕ) (k : Fin 3 → Fin K) : SU[F2] :=
  quatToSU (gridQuat_mem_unitary K k)

/-- **The quaternion grid is separated**: distinct grid points are at operator-norm distance at
least `1 / (2 K)`. -/
theorem inv_two_mul_le_norm_gridSU_sub (K : ℕ) {k k' : Fin 3 → Fin K} (hkk : k ≠ k') :
    1 / (2 * (K : ℝ)) ≤ ‖((gridSU K k : SU[F2]) : Matrix F2 F2 ℂ) - gridSU K k'‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkk
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos (k i)
  change 1 / (2 * (K : ℝ)) ≤ ‖quatMat (gridQuat K k) - quatMat (gridQuat K k')‖
  rw [← quatMat_sub, norm_quatMat]
  -- one imaginary coordinate differs by at least `1 / (2 K)`
  have hcoord : 1 / (2 * (K : ℝ)) ≤ |quatCoord K k i - quatCoord K k' i| := by
    have hne : ((k i : ℕ) : ℤ) ≠ ((k' i : ℕ) : ℤ) := by exact_mod_cast fun h => hi (Fin.ext h)
    have h1 : (1 : ℤ) ≤ |((k i : ℕ) : ℤ) - ((k' i : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have h1' : (1 : ℝ) ≤ |((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)| := by exact_mod_cast h1
    have hrw : quatCoord K k i - quatCoord K k' i =
        (((k i : ℕ) : ℝ) - ((k' i : ℕ) : ℝ)) / (2 * K) := by
      unfold quatCoord; ring
    rw [hrw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
    exact div_le_div_of_nonneg_right h1' (by positivity)
  have hnormSq := Quaternion.normSq_eq_norm_mul_self (gridQuat K k - gridQuat K k')
  rw [Quaternion.normSq_def'] at hnormSq
  have hI : (gridQuat K k - gridQuat K k').imI = quatCoord K k 0 - quatCoord K k' 0 := by
    simp [gridQuat]
  have hJ : (gridQuat K k - gridQuat K k').imJ = quatCoord K k 1 - quatCoord K k' 1 := by
    simp [gridQuat]
  have hK' : (gridQuat K k - gridQuat K k').imK = quatCoord K k 2 - quatCoord K k' 2 := by
    simp [gridQuat]
  rw [hI, hJ, hK'] at hnormSq
  have hcomp : |quatCoord K k i - quatCoord K k' i| ≤ ‖gridQuat K k - gridQuat K k'‖ := by
    rw [← Real.sqrt_sq (abs_nonneg _),
      ← Real.sqrt_sq (norm_nonneg (gridQuat K k - gridQuat K k')), sq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq ‖_‖, ← hnormSq]
    have hre := sq_nonneg (gridQuat K k - gridQuat K k').re
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (quatCoord K k 0 - quatCoord K k' 0),
      sq_nonneg (quatCoord K k 1 - quatCoord K k' 1),
      sq_nonneg (quatCoord K k 2 - quatCoord K k' 2)]
  exact hcoord.trans hcomp

/-- **The counting bound with the dimension of `SU(2)`**: if the words of length at most `L` over
a set of `g` gates form an `ε`-net of `SU(2)` and `4 K ε < 1`, then `K ^ 3 ≤ (g + 1) ^ L`. -/
theorem IsNet.su2_pow_three_le {S : Set SU[F2]} {F : Finset SU[F2]} (hSF : S ⊆ F) {L : ℕ}
    {ε : ℝ} (hnet : IsNet S L ε) {K : ℕ} (hK : 4 * (K : ℝ) * ε < 1) :
    K ^ 3 ≤ (F.card + 1) ^ L := by
  classical
  have hinj : Function.Injective (gridSU K) := by
    intro k k' h
    by_contra hne
    have h1 := inv_two_mul_le_norm_gridSU_sub K hne
    rw [h, sub_self, norm_zero] at h1
    obtain ⟨i, -⟩ := Function.ne_iff.mp hne
    have hK0 : (0 : ℝ) < K := by exact_mod_cast Fin.pos (k i)
    have : (0 : ℝ) < 1 / (2 * K) := by positivity
    linarith
  let P : Finset SU[F2] := Finset.univ.image (gridSU K)
  let W : Finset SU[F2] := (wordsUpTo F L).image List.prod
  have hP : P.card = K ^ 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hW : W.card ≤ (F.card + 1) ^ L :=
    Finset.card_image_le.trans (card_wordsUpTo_le F L)
  rw [← hP]
  refine le_trans (card_le_card_of_separated (ε := ε) ?_ ?_) hW
  · simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    obtain ⟨i, -⟩ := Function.ne_iff.mp hkk
    have hKpos : (0 : ℝ) < K := by exact_mod_cast Fin.pos (k i)
    rw [dist_specialUnitary]
    refine lt_of_lt_of_le ?_ (inv_two_mul_le_norm_gridSU_sub K hkk)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨k, rfl⟩
    obtain ⟨l, hl, hlen, hdist⟩ := hnet (gridSU K k)
    refine ⟨l.prod, Finset.mem_image_of_mem _
      (mem_wordsUpTo (fun g hg => hSF (hl g hg)) hlen), ?_⟩
    rwa [dist_specialUnitary]

/-- **Optimal exponent for `SU(2)`** (Gottesman, after Theorem 15.2: "you need at least this
many gates so that every point in `SU(D)` is in a ball of radius `δ`"): an `ε`-net of words of
length at most `L` over `g` gates, `0 < ε ≤ 1/8`, needs `3 log (1 / (16 ε)) ≤ L log (g + 1)`,
i.e. `L ≥ 3 log_{g+1} (1/ε) - O(1)`; `3 = dim SU(2)`. -/
theorem IsNet.su2_log_le {S : Set SU[F2]} {F : Finset SU[F2]} (hSF : S ⊆ F) {L : ℕ} {ε : ℝ}
    (hnet : IsNet S L ε) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    3 * Real.log (1 / (16 * ε)) ≤ L * Real.log (F.card + 1) := by
  set K := ⌊1 / (8 * ε)⌋₊ with hKdef
  have hx1 : 1 ≤ 1 / (8 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hKlow : 1 / (16 * ε) ≤ K := by
    have := half_le_natFloor hx1
    calc 1 / (16 * ε) = 1 / (8 * ε) / 2 := by field_simp; ring
      _ ≤ K := this
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKlow
  have hKε : 4 * (K : ℝ) * ε < 1 := by
    have : (K : ℝ) ≤ 1 / (8 * ε) := Nat.floor_le (by positivity)
    calc 4 * (K : ℝ) * ε ≤ 4 * (1 / (8 * ε)) * ε := by gcongr
      _ = 1 / 2 := by field_simp; ring
      _ < 1 := by norm_num
  have hpow := hnet.su2_pow_three_le hSF hKε
  have hpowR : ((K : ℝ)) ^ 3 ≤ ((F.card : ℝ) + 1) ^ L := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hKpos _) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  calc 3 * Real.log (1 / (16 * ε)) ≤ 3 * Real.log K := by
        gcongr
    _ ≤ L * Real.log (F.card + 1) := hlog

end SU2Grid

/-! ### Clifford + T: the lower and upper bounds together -/

section CliffordT

open Universality

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- The Clifford + T gate set has at most four elements. -/
theorem cliffordTGateSet_subset :
    cliffordTGateSet ⊆ (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]) :
      Set SU[F2]) := by
  intro g hg
  simpa [cliffordTGateSet] using hg

theorem card_cliffordTGates_le :
    ({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

/-- **Clifford + T word lengths** (Gottesman, Theorems 15.1 and 15.2): there is a constant `K`
such that for every `0 < ε ≤ 1/2` some length `L ≤ K log^κ (1/ε)` gives an `ε`-net of `SU(2)` of
Clifford + T words (Solovay–Kitaev), and every length `L` that gives an `ε`-net satisfies
`log (1/(4 ε)) ≤ L log 5` (counting). -/
theorem cliffordT_length_sandwich :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∃ L : ℕ, IsNet cliffordTGateSet L ε ∧ (L : ℝ) ≤ K * Real.log (1 / ε) ^ skExponent) ∧
      ∀ L : ℕ, IsNet cliffordTGateSet L ε → Real.log (1 / (4 * ε)) ≤ L * Real.log 5 := by
  obtain ⟨K, hK⟩ := solovayKitaev_cliffordT
  refine ⟨K, fun ε hε hε2 => ⟨?_, fun L hnet => ?_⟩⟩
  · refine ⟨⌊K * Real.log (1 / ε) ^ skExponent⌋₊, fun U => ?_, ?_⟩
    · obtain ⟨l, hl, hdist, hlen⟩ := hK U ε hε hε2
      exact ⟨l, hl, Nat.le_floor hlen, hdist.le⟩
    · have hnonneg : 0 ≤ K * Real.log (1 / ε) ^ skExponent := by
        obtain ⟨l, -, -, hlen⟩ := hK 1 ε hε hε2
        exact le_trans (Nat.cast_nonneg _) hlen
      exact Nat.floor_le hnonneg
  · have h := hnet.log_le cliffordTGateSet_subset hε hε2
    rw [show Fintype.card F2 = 2 from rfl] at h
    have hc : (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card : ℝ) + 1 ≤ 5 := by
      have := card_cliffordTGates_le
      have : (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card : ℝ) ≤ 4 := by
        exact_mod_cast this
      linarith
    have hlog : Real.log (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card + 1) ≤
        Real.log 5 := Real.log_le_log (by positivity) hc
    norm_num at h
    calc Real.log (1 / (4 * ε)) = Real.log (ε⁻¹ * (1 / 4)) := by rw [one_div, mul_inv]; ring_nf
      _ ≤ _ := h
      _ ≤ L * Real.log 5 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

/-- **Clifford + T with the dimension of `SU(2)`**: an `ε`-net of Clifford + T words of length
at most `L`, `0 < ε ≤ 1/8`, needs `3 log (1 / (16 ε)) ≤ L log 5`. Theorem 15.2 (word length
`O(log 1/ε)`) is thus optimal up to the constant. -/
theorem cliffordT_three_log_le {L : ℕ} {ε : ℝ} (hnet : IsNet cliffordTGateSet L ε) (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) : 3 * Real.log (1 / (16 * ε)) ≤ L * Real.log 5 := by
  have h := hnet.su2_log_le cliffordTGateSet_subset hε hε8
  have hc : (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card : ℝ) + 1 ≤ 5 := by
    have : (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card : ℝ) ≤ 4 := by
      exact_mod_cast card_cliffordTGates_le
    linarith
  have hlog : Real.log (({su2HSU, su2HSU⁻¹, su2TSU, su2TSU⁻¹} : Finset SU[F2]).card + 1) ≤
      Real.log 5 := Real.log_le_log (by positivity) hc
  exact h.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

end CliffordT

end SolovayKitaev
