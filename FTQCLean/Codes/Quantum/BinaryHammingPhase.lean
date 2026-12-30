/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.BinaryHamming

/-!
# Transversal phase gates on the binary quantum Hamming codes

Let `C_r ⊇ C_r^⊥` be the binary Hamming code of length `N_r = 2^r - 1` and its dual, the simplex
code, `r ≥ 3`, so that `Q_r = CSS(C_r^⊥, C_r^⊥)` encodes `K_r = 2^r - 1 - 2 r` qubits. Take
logical operators `X̄_a = X^{L_a}`, `Z̄_a = Z^{L_a}` given by words `L_a ∈ C_r` with
`L_a ⬝ L_b = δ_{ab}` (`BinaryHamming.logicalBits`; Yamasaki–Koashi, arXiv:2207.08826v3, eq.
`kth_logical`).

The weight modulo `4` is a quadratic refinement of the dot product,
`wt (x + y) ≡ wt x + wt y + 2 x ⬝ y (mod 4)` (`I_pow_hammingNorm_add`), and it is constant on the
cosets of `C_r^⊥`, whose words have weight divisible by `4`. Hence the transversal phase gate
`S^{⊗ N_r}`, which multiplies `|x⟩` by `i ^ wt x`, acts as `S ^ (wt L_a)` on the logical qubit
`a` (`I_pow_hammingNorm_add_sum`): `S` where `wt L_a ≡ 1` and `S†` where `wt L_a ≡ 3 (mod 4)`.

It acts as the same gate on every logical qubit only if the weights `wt L_a` agree modulo `4`,
and this is possible only for `r ≡ 0, 3 (mod 4)`. The proof compares two evaluations of the Gauss
sum `∑_{x ∈ C_r} i ^ wt x`. Orthogonality of characters and the weights `2^{r-1}` of the
simplex code give `(1 + i) ^ N_r` (`sum_I_pow_hammingNorm`). Writing `C_r` as the words
`s + ∑_a t_a L_a`, `s ∈ C_r^⊥`, gives `2^r ∏_a (1 + i ^ wt L_a)`. With `n₃` the number of
weights `≡ 3 (mod 4)` this forces `n₃ ≡ -r (mod 4)`
(`card_filter_hammingNorm_mod_four_eq_three_add`), so a common residue is `1` with
`r ≡ 0 (mod 4)` (as for `Q_4`) or `3` with `r ≡ 3 (mod 4)` (as for the Steane code `Q_3`).
The obstruction is to the same power of `S` on every physical qubit: for every `r ≥ 3` the
product of `S` off and `S†` on the word `∑_{wt L_a ≡ 3} L_a ∈ C_r` acts as `S` on every logical
qubit (`exists_I_pow_hammingNorm_mul_neg_one_pow_eq`).

Yamasaki–Koashi do not use a transversal phase gate on the levels `l ≥ 1`: their level-`l`
gadgets apply transversally only `H`, CNOT, `CZ` and Pauli gates (arXiv:2207.08826v3,
`main_file.tex` lines 378–383 and 1491–1500), and the rounds of `S` gates in a Clifford unitary
are performed by two-register Clifford abbreviations (gate teleportation, lines 1789–1792). The
obstruction concerns gadget sets with a lane-uniform transversal phase gate, as in the register
tower of this library, not their construction.

## Main statements

* `BinaryHamming.I_pow_hammingNorm_add`: the quadratic refinement.
* `BinaryHamming.sum_I_pow_hammingNorm`: `∑_{x ∈ C_r} i ^ wt x = (1 + i) ^ N_r`.
* `BinaryHamming.I_pow_hammingNorm_add_sum`: the transversal phase gate acts lane by lane.
* `BinaryHamming.prod_one_add_I_pow_hammingNorm`: `∏_a (1 + i ^ wt L_a) = i ^ r (1 + i) ^ K_r`.
* `BinaryHamming.exists_I_pow_hammingNorm_mul_neg_one_pow_eq`: a product of `S` and `S†` acts as
  `S` on every logical qubit.
* `BinaryHamming.card_filter_hammingNorm_mod_four_eq_three_add`: `n₃ + r ≡ 0 (mod 4)`.
* `BinaryHamming.hammingNorm_mod_four_of_forall_eq`,
  `BinaryHamming.not_forall_hammingNorm_mod_four_eq`,
  `BinaryHamming.not_forall_I_pow_mul_hammingNorm_eq`: no common residue, and no lane-uniform
  odd power of the transversal phase gate, for `r ≡ 1, 2 (mod 4)`.
* `BinaryHamming.exists_orthonormal_hammingNorm_mod_four_eq_one`,
  `BinaryHamming.exists_orthonormal_hammingNorm_mod_four_eq_three`,
  `BinaryHamming.exists_orthonormal_forall_hammingNorm_mod_four_eq_iff`,
  `BinaryHamming.exists_orthonormal_transversalPhase_iff`: conversely, for every `r ≥ 3` with
  `r ≡ 0 (mod 4)` (resp. `r ≡ 3 (mod 4)`), there exists an orthonormal logical basis of `C_r`
  whose words all have weight `≡ 1 (mod 4)` (resp. `≡ 3 (mod 4)`), so `r ≡ 0, 3 (mod 4)` is
  both necessary and sufficient for a lane-uniform transversal phase gate `S^{m ⊗ N_r}` (`m` odd).
-/

open Finset Matrix Module Complex ConcatRate

namespace BinaryHamming

/-! ### Weights modulo four -/

section Weight

variable {ι : Type*} [Fintype ι]

private theorem F2.cases (a : F2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Over `F₂`, the weight of a word is the sum of the values of its entries. -/
theorem hammingNorm_eq_sum_val (x : ι → F2) : hammingNorm x = ∑ j, (x j).val := by
  classical
  rw [hammingNorm, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases F2.cases (x j) with h | h <;> simp [h, ZMod.val_one]

/-- `i ^ wt x` is the product over the coordinates of `i ^ x_j`. -/
theorem I_pow_hammingNorm (x : ι → F2) : I ^ hammingNorm x = ∏ j, I ^ (x j).val := by
  rw [hammingNorm_eq_sum_val, prod_pow_eq_pow_sum]

omit [Fintype ι] in
/-- The sign `(-1) ^ (∑ f j)` of a sum over `F₂` is the product of the signs. -/
theorem neg_one_pow_val_sum (s : Finset ι) (f : ι → F2) :
    (-1 : ℂ) ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, (-1 : ℂ) ^ (f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, F2.neg_one_pow_val_add, ih]

theorem neg_one_pow_dotProduct (x y : ι → F2) :
    (-1 : ℂ) ^ (x ⬝ᵥ y).val = ∏ j, (-1 : ℂ) ^ (x j * y j).val :=
  neg_one_pow_val_sum _ _

/-- **The weight modulo `4` refines the dot product**: `wt (x + y) ≡ wt x + wt y + 2 x ⬝ y`
modulo `4`, in the form `i ^ wt (x + y) = i ^ wt x · i ^ wt y · (-1) ^ (x ⬝ y)`. -/
theorem I_pow_hammingNorm_add (x y : ι → F2) :
    I ^ hammingNorm (x + y) =
      I ^ hammingNorm x * I ^ hammingNorm y * (-1) ^ (x ⬝ᵥ y).val := by
  rw [I_pow_hammingNorm, I_pow_hammingNorm, I_pow_hammingNorm, neg_one_pow_dotProduct,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply]
  rcases F2.cases (x j) with h | h <;> rcases F2.cases (y j) with h' | h' <;>
    simp [h, h', show (1 + 1 : F2) = 0 from rfl, ZMod.val_one]

/-- Orthogonality of the characters of `F₂^ι`: `∑_c (-1) ^ (c ⬝ s)` is `2 ^ |ι|` for `s = 0`
and `0` otherwise. -/
theorem sum_neg_one_pow_dotProduct [DecidableEq ι] (s : ι → F2) :
    ∑ c : ι → F2, (-1 : ℂ) ^ (c ⬝ᵥ s).val = if s = 0 then 2 ^ Fintype.card ι else 0 := by
  simp_rw [neg_one_pow_dotProduct]
  rw [← Fintype.prod_sum (fun i (b : F2) => (-1 : ℂ) ^ (b * s i).val)]
  have h (y : F2) : ∑ b : F2, (-1 : ℂ) ^ (b * y).val = if y = 0 then 2 else 0 := by
    rw [show (univ : Finset F2) = {0, 1} from rfl, sum_pair (by decide)]
    rcases F2.cases y with rfl | rfl <;> norm_num [ZMod.val_one]
  simp_rw [h]
  split_ifs with hs
  · simp [hs, prod_const, card_univ]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    exact prod_eq_zero (mem_univ i) (by simpa using hi)

/-- `∏_j (1 + i (-1) ^ u_j) = (1 + i) ^ (|ι| - wt u) (1 - i) ^ wt u`. -/
theorem prod_one_add_I_mul_neg_one_pow (u : ι → F2) :
    ∏ j, (1 + I * (-1 : ℂ) ^ (u j).val) =
      (1 + I) ^ (Fintype.card ι - hammingNorm u) * (1 - I) ^ hammingNorm u := by
  classical
  have h : ∀ j, 1 + I * (-1 : ℂ) ^ (u j).val = if u j = 0 then 1 + I else 1 - I := by
    intro j
    rcases F2.cases (u j) with h | h <;> simp [h, ZMod.val_one, sub_eq_add_neg]
  simp_rw [h]
  rw [prod_ite, prod_const, prod_const, hammingNorm]
  congr 2
  have := card_filter_add_card_filter_not (s := univ) (fun j => u j = 0)
  rw [card_univ] at this
  simp only [ne_eq] at this ⊢
  omega

/-- `i ^ k = i ^ l` if and only if `k ≡ l (mod 4)`. -/
theorem I_pow_eq_I_pow_iff {k l : ℕ} : I ^ k = I ^ l ↔ k % 4 = l % 4 := by
  have h4 : ∀ m : ℕ, I ^ m = I ^ (m % 4) := fun m => by
    conv_lhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]
  rw [h4 k, h4 l]
  have hk := Nat.mod_lt k (by norm_num : 0 < 4)
  have hl := Nat.mod_lt l (by norm_num : 0 < 4)
  generalize k % 4 = a at *
  generalize l % 4 = b at *
  interval_cases a <;> interval_cases b <;> norm_num [Complex.ext_iff, pow_succ]

/-- For a family of words `L_a` with `L_a ⬝ L_b = 0` for `a ≠ b`, the phase `i ^ wt` of
`∑_a t_a L_a` is the product of the phases `i ^ (t_a wt L_a)`. -/
theorem I_pow_hammingNorm_sum {κ : Type*} [Fintype κ] (L : κ → ι → F2)
    (horth : ∀ a b, a ≠ b → L a ⬝ᵥ L b = 0) (t : κ → F2) :
    I ^ hammingNorm (∑ a, t a • L a) = ∏ a, I ^ ((t a).val * hammingNorm (L a)) := by
  classical
  have key : ∀ s : Finset κ,
      I ^ hammingNorm (∑ a ∈ s, t a • L a) = ∏ a ∈ s, I ^ ((t a).val * hammingNorm (L a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, I_pow_hammingNorm_add, ih, dotProduct_sum]
      have h0 : ∑ b ∈ s, t a • L a ⬝ᵥ t b • L b = 0 := sum_eq_zero fun b hb => by
        rw [smul_dotProduct, dotProduct_smul, horth a b (fun h => ha (h ▸ hb))]
        simp
      rw [h0]
      rcases F2.cases (t a) with h | h <;> simp [h, ZMod.val_one]
  exact key univ

end Weight

/-! ### The Gauss sum of the Hamming code -/

variable {r : ℕ}

private theorem sum_I_pow_mul_neg_one_pow (u : F2) :
    ∑ b : F2, I ^ b.val * (-1 : ℂ) ^ (u * b).val = 1 + I * (-1) ^ u.val := by
  rw [show (univ : Finset F2) = {0, 1} from rfl, sum_pair (by decide)]
  simp [ZMod.val_one]

/-- **Gauss sum of the Hamming code.** For `r ≥ 3`, the sum of `i ^ wt x` over the binary
Hamming code `C_r` of length `N_r = 2^r - 1` is `(1 + i) ^ N_r`.

By orthogonality of characters the sum is `2^{-r} ∑_c ∏_j (1 + i (-1)^{(c H)_j})`; the word
`c H` of the simplex code is `0` for `c = 0` and has weight `2^{r-1}` otherwise. -/
theorem sum_I_pow_hammingNorm (hr : 3 ≤ r) [DecidablePred (· ∈ (simplex r).dual)] :
    ∑ x ∈ univ.filter (· ∈ (simplex r).dual), I ^ hammingNorm x = (1 + I) ^ hammingN r := by
  set H := binaryHammingMatrix (Fin r) with hH
  have hmem : ∀ x : Qubit r → F2, x ∈ (simplex r).dual ↔ H *ᵥ x = 0 := fun x => by
    rw [dual_simplex, binaryHammingCode, LinearCode.mem_ofCheck]
  -- The indicator of the code as a character sum.
  have hind : ∀ x : Qubit r → F2, (if x ∈ (simplex r).dual then (2 : ℂ) ^ r else 0) =
      ∑ c : Fin r → F2, (-1 : ℂ) ^ ((c ᵥ* H) ⬝ᵥ x).val := fun x => by
    simp_rw [← dotProduct_mulVec]
    rw [sum_neg_one_pow_dotProduct, Fintype.card_fin]
    simp only [hmem]
  -- The inner sums factor over the coordinates.
  have hinner : ∀ c : Fin r → F2, ∑ x : Qubit r → F2,
      I ^ hammingNorm x * (-1 : ℂ) ^ ((c ᵥ* H) ⬝ᵥ x).val =
        (1 + I) ^ (hammingN r - hammingNorm (c ᵥ* H)) * (1 - I) ^ hammingNorm (c ᵥ* H) := by
    intro c
    simp_rw [I_pow_hammingNorm, neg_one_pow_dotProduct, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j (b : F2) => I ^ b.val * (-1 : ℂ) ^ ((c ᵥ* H) j * b).val)]
    simp_rw [sum_I_pow_mul_neg_one_pow]
    rw [prod_one_add_I_mul_neg_one_pow, card_qubit]
  -- The weights of the simplex code.
  have hwt : ∀ c : Fin r → F2, c ≠ 0 → hammingNorm (c ᵥ* H) * 2 = 2 ^ r := fun c hc => by
    have h := (isHammingMatrix_binaryHammingMatrix (Fin r)).hammingNorm_vecMul hc
    simpa only [ZMod.card, Fintype.card_fin] using h
  -- Assemble.
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  set M := 2 ^ m with hM
  have h2r : (2 : ℕ) ^ (m + 3) = 8 * M := by rw [pow_add]; norm_num [hM, mul_comm]
  have hN : hammingN (m + 3) = 8 * M - 1 := by rw [hammingN, h2r]
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hsum : (2 : ℂ) ^ (m + 3) * ∑ x ∈ univ.filter (· ∈ (simplex (m + 3)).dual),
      I ^ hammingNorm x = ∑ c : Fin (m + 3) → F2,
        (1 + I) ^ (hammingN (m + 3) - hammingNorm (c ᵥ* H)) * (1 - I) ^ hammingNorm (c ᵥ* H) := by
    calc _ = ∑ x : Qubit (m + 3) → F2,
          I ^ hammingNorm x * (if x ∈ (simplex (m + 3)).dual then (2 : ℂ) ^ (m + 3) else 0) := by
          rw [sum_filter, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ = ∑ c : Fin (m + 3) → F2, ∑ x : Qubit (m + 3) → F2,
          I ^ hammingNorm x * (-1 : ℂ) ^ ((c ᵥ* H) ⬝ᵥ x).val := by
          simp_rw [hind, mul_sum]
          exact sum_comm
      _ = _ := sum_congr rfl fun c _ => hinner c
  rw [Fintype.sum_eq_add_sum_compl 0] at hsum
  have hconst : ∀ c ∈ ({0}ᶜ : Finset (Fin (m + 3) → F2)),
      (1 + I) ^ (hammingN (m + 3) - hammingNorm (c ᵥ* H)) * (1 - I) ^ hammingNorm (c ᵥ* H) =
        (1 + I) ^ hammingN (m + 3) := fun c hc => by
    have hc0 : c ≠ 0 := by simpa using hc
    have hw : hammingNorm (c ᵥ* H) = 4 * M := by have := hwt c hc0; omega
    have h4 : (1 - I) ^ 4 = (1 + I) ^ 4 := by ring_nf; simp [I_sq, I_pow_four]; ring
    rw [hw, pow_mul, h4, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [sum_congr rfl hconst, sum_const, card_compl, card_singleton, Fintype.card_pi,
    prod_const, card_univ, ZMod.card, Fintype.card_fin, zero_vecMul, hammingNorm_zero,
    pow_zero, mul_one, Nat.sub_zero, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow] at hsum
  have h2 : (2 : ℂ) ^ (m + 3) ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ h2
  rw [hsum]
  push_cast
  ring

/-! ### Orthonormal logical bases and the transversal phase gate -/

/-- A word `x` over `F₂` with `x ⬝ x = 1` has odd weight. -/
theorem hammingNorm_mod_two_of_dotProduct_self {ι : Type*} [Fintype ι] {x : ι → F2}
    (h : x ⬝ᵥ x = 1) : hammingNorm x % 2 = 1 := by
  have hx : x ⬝ᵥ x = x ⬝ᵥ 1 := by
    refine sum_congr rfl fun j _ => ?_
    rcases F2.cases (x j) with h' | h' <;> simp [h']
  rw [hx, dotProduct_one_eq] at h
  exact Nat.odd_iff.1 ((ZMod.natCast_eq_one_iff_odd).1 h)

variable (hr : 3 ≤ r) {κ : Type*} [Fintype κ] [DecidableEq κ] {L : κ → Qubit r → F2}
  (hL : ∀ a, L a ∈ (simplex r).dual) (horth : ∀ a b, L a ⬝ᵥ L b = if a = b then 1 else 0)
include hr hL horth

/-- **The transversal phase gate acts lane by lane.** Let `L_a` be words of the Hamming code
`C_r` with `L_a ⬝ L_b = δ_{ab}`. For `s` in the simplex code `C_r^⊥` and `t : κ → F₂`,
`i ^ wt (s + ∑_a t_a L_a) = ∏_a i ^ (t_a wt L_a)`. Hence `S^{⊗ N_r}` multiplies the logical
basis state `|t̄⟩`, the uniform superposition of the words `s + ∑_a t_a L_a`, by
`∏_a i ^ (t_a wt L_a)`: it acts as `S ^ (wt L_a)` on the logical qubit `a`. -/
theorem I_pow_hammingNorm_add_sum {s : Qubit r → F2} (hs : s ∈ simplex r) (t : κ → F2) :
    I ^ hammingNorm (s + ∑ a, t a • L a) = ∏ a, I ^ ((t a).val * hammingNorm (L a)) := by
  have hsum : ∑ a, t a • L a ∈ (simplex r).dual :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hL a)
  obtain ⟨k, hk⟩ := four_dvd_hammingNorm_of_mem_simplex hr hs
  rw [I_pow_hammingNorm_add, I_pow_hammingNorm_sum L (fun a b h => by simp [horth, h]),
    LinearCode.mem_dual.1 hsum s hs, hk, pow_mul, I_pow_four]
  simp

/-- **A transversal logical phase gate for every `r`.** Let `M = ∑_{a : wt L_a ≡ 3} L_a ∈ C_r`.
The product `⊗_j S^{1 + 2 M_j}` of single-qubit gates (`S` off `M`, `S†` on `M`) multiplies `|x⟩`
by `i ^ wt x (-1) ^ (x ⬝ M)`, and on the words `x = s + ∑_a t_a L_a`, `s ∈ C_r^⊥`, this phase is
`∏_a i ^ t_a`: the gate acts as `S` on every logical qubit. So the obstruction of
`not_forall_I_pow_mul_hammingNorm_eq` concerns the same power of `S` on every physical qubit, not
transversal logical phase gates. -/
theorem exists_I_pow_hammingNorm_mul_neg_one_pow_eq :
    ∃ M ∈ (simplex r).dual, ∀ s ∈ simplex r, ∀ t : κ → F2,
      I ^ hammingNorm (s + ∑ a, t a • L a) * (-1) ^ ((s + ∑ a, t a • L a) ⬝ᵥ M).val =
        ∏ a, I ^ (t a).val := by
  set δ : κ → F2 := fun a => if hammingNorm (L a) % 4 = 3 then 1 else 0 with hδ
  refine ⟨∑ a, δ a • L a, Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hL a),
    fun s hs t => ?_⟩
  have hdotL : ∀ b, (s + ∑ a, t a • L a) ⬝ᵥ L b = t b := by
    intro b
    rw [add_dotProduct, LinearCode.mem_dual.1 (hL b) s hs, zero_add, sum_dotProduct]
    simp [smul_dotProduct, horth]
  have hdot : (s + ∑ a, t a • L a) ⬝ᵥ ∑ a, δ a • L a = ∑ a, t a * δ a := by
    rw [dotProduct_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [dotProduct_smul, hdotL, smul_eq_mul, mul_comm]
  rw [hdot, neg_one_pow_val_sum, I_pow_hammingNorm_add_sum hr hL horth hs, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  have hodd := hammingNorm_mod_two_of_dotProduct_self (x := L a) (by simp [horth])
  have hmod : ∀ n : ℕ, I ^ (n * hammingNorm (L a)) = I ^ (n * (hammingNorm (L a) % 4)) :=
    fun n => I_pow_eq_I_pow_iff.2 (by
      rw [Nat.mul_mod, Nat.mul_mod n (hammingNorm (L a) % 4), Nat.mod_mod])
  rw [hmod]
  rcases F2.cases (t a) with h | h <;>
  rcases (by omega : hammingNorm (L a) % 4 = 1 ∨ hammingNorm (L a) % 4 = 3) with h' | h' <;>
    simp [hδ, h, h', ZMod.val_one, pow_succ]

omit hr hL horth in
private theorem card_filter_mem (W : Submodule F2 (Qubit r → F2)) [DecidablePred (· ∈ W)] :
    (univ.filter (· ∈ W)).card = 2 ^ finrank F2 W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F2),
    Nat.card_zmod]

omit hL horth in
private theorem hammingK_add : hammingK r + 2 * r = hammingN r := by
  have := hammingK_pos hr
  unfold hammingK hammingN at *
  omega

/-- **Gauss sum of an orthonormal logical basis.** If `L_a ∈ C_r`, `a ∈ κ`, are
`K_r = 2^r - 1 - 2 r` words with `L_a ⬝ L_b = δ_{ab}`, then
`∏_a (1 + i ^ wt L_a) = i ^ r (1 + i) ^ K_r`.

The words `s + ∑_a t_a L_a`, `s ∈ C_r^⊥`, `t ∈ F₂^κ`, are distinct, and there are
`2^r 2^{K_r} = |C_r|` of them, so they exhaust `C_r`. Summing `i ^ wt` over them with
`I_pow_hammingNorm_add_sum` gives `2^r ∏_a (1 + i ^ wt L_a)`, which equals the Gauss sum
`(1 + i) ^ N_r = 2^r i^r (1 + i) ^ K_r` of `sum_I_pow_hammingNorm`. -/
theorem prod_one_add_I_pow_hammingNorm (hκ : Fintype.card κ = hammingK r) :
    ∏ a, (1 + I ^ hammingNorm (L a)) = I ^ r * (1 + I) ^ hammingK r := by
  classical
  set Φ : (Qubit r → F2) × (κ → F2) → (Qubit r → F2) := fun p => p.1 + ∑ a, p.2 a • L a
    with hΦ
  set S := univ.filter (· ∈ simplex r) with hS
  set Cf := univ.filter (· ∈ (simplex r).dual) with hCf
  have hdot : ∀ s ∈ simplex r, ∀ (t : κ → F2) b, Φ (s, t) ⬝ᵥ L b = t b := by
    intro s hs t b
    rw [hΦ, add_dotProduct, LinearCode.mem_dual.1 (hL b) s hs, zero_add, sum_dotProduct]
    simp [smul_dotProduct, horth]
  have hinj : Set.InjOn Φ ↑(S ×ˢ (univ : Finset (κ → F2))) := by
    rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' heq
    simp only [hS, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq, coe_univ, Set.mem_univ, and_true] at hst hst'
    have ht : t = t' := funext fun b => by rw [← hdot s hst t b, ← hdot s' hst' t' b, heq]
    subst ht
    exact Prod.ext (add_right_cancel (b := ∑ a, t a • L a) heq) rfl
  have hsub : (S ×ˢ (univ : Finset (κ → F2))).image Φ ⊆ Cf := by
    intro x hx
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.1 hx
    simp only [hS, mem_product, mem_filter, mem_univ, true_and, and_true] at hst
    simp only [hCf, mem_filter, mem_univ, true_and]
    exact Submodule.add_mem _ (isWeaklySelfDual_simplex hr hst)
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hL a))
  have hK := hammingK_add hr
  have hfin := LinearCode.finrank_dual_add_finrank (simplex r)
  rw [finrank_simplex, card_qubit] at hfin
  have hcard : Cf.card ≤ ((S ×ˢ (univ : Finset (κ → F2))).image Φ).card := by
    rw [card_image_of_injOn hinj, card_product, hS, hCf, card_filter_mem, card_filter_mem,
      card_univ, Fintype.card_pi, prod_const, card_univ, ZMod.card, finrank_simplex, hκ,
      ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have himage := eq_of_subset_of_card_le hsub hcard
  have hgauss := sum_I_pow_hammingNorm hr
  rw [hCf] at himage
  rw [← himage, sum_image hinj, sum_product] at hgauss
  have hinner : ∀ s ∈ S, ∑ t : κ → F2, I ^ hammingNorm (Φ (s, t)) =
      ∏ a, (1 + I ^ hammingNorm (L a)) := by
    intro s hs
    simp only [hS, mem_filter, mem_univ, true_and] at hs
    simp_rw [hΦ, I_pow_hammingNorm_add_sum hr hL horth hs]
    rw [← Fintype.prod_sum (fun a (b : F2) => I ^ (b.val * hammingNorm (L a)))]
    refine prod_congr rfl fun a _ => ?_
    rw [show (univ : Finset F2) = {0, 1} from rfl, sum_pair (by decide)]
    simp [ZMod.val_one]
  rw [sum_congr rfl hinner, sum_const, hS, card_filter_mem, finrank_simplex, nsmul_eq_mul,
    ← hK, pow_add, pow_mul] at hgauss
  have h2 : (1 + I) ^ 2 = 2 * I := by ring_nf; simp [I_sq]
  rw [h2, mul_pow, Nat.cast_pow, Nat.cast_ofNat] at hgauss
  have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ h2r
  rw [hgauss]
  ring

/-- **The residues of an orthonormal logical basis.** If `L_a ∈ C_r`, `a ∈ κ`, are `K_r` words
with `L_a ⬝ L_b = δ_{ab}`, every weight `wt L_a` is odd, and the number `n₃` of words of weight
`≡ 3 (mod 4)` satisfies `n₃ ≡ -r (mod 4)`. Equivalently (`I_pow_hammingNorm_add_sum`), the
transversal phase gate `S^{⊗ N_r}` acts as `S†` on `n₃ ≡ -r (mod 4)` logical qubits and as `S`
on the others, for every such basis. -/
theorem card_filter_hammingNorm_mod_four_eq_three_add (hκ : Fintype.card κ = hammingK r) :
    ((univ.filter fun a => hammingNorm (L a) % 4 = 3).card + r) % 4 = 0 := by
  have hodd : ∀ a, hammingNorm (L a) % 2 = 1 := fun a =>
    hammingNorm_mod_two_of_dotProduct_self (by simp [horth])
  have h1 : ∀ a, 1 + I ^ hammingNorm (L a) =
      (-I) ^ (if hammingNorm (L a) % 4 = 3 then 1 else 0) * (1 + I) := by
    intro a
    have hmod : I ^ hammingNorm (L a) = I ^ (hammingNorm (L a) % 4) :=
      I_pow_eq_I_pow_iff.2 (Nat.mod_mod _ _).symm
    have := hodd a
    rcases (by omega : hammingNorm (L a) % 4 = 1 ∨ hammingNorm (L a) % 4 = 3) with h | h
    · rw [hmod, h]
      simp
    · rw [hmod, h]
      norm_num [pow_succ]
      ring_nf
      simp [I_sq]
      ring
  have h := prod_one_add_I_pow_hammingNorm hr hL horth hκ
  simp_rw [h1] at h
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_boole, prod_const, card_univ, hκ] at h
  have hne : (1 + I) ^ hammingK r ≠ 0 := pow_ne_zero _ (by simp [Complex.ext_iff])
  have h' := mul_right_cancel₀ hne h
  rw [show -I = I ^ 3 by simp [pow_succ], ← pow_mul, I_pow_eq_I_pow_iff] at h'
  simp only [Nat.cast_id] at h'
  omega

/-- **No common residue for `r ≡ 1, 2 (mod 4)`.** If the `K_r` words `L_a ∈ C_r` with
`L_a ⬝ L_b = δ_{ab}` all have the same weight `c` modulo `4`, then `c = 1` and `r ≡ 0 (mod 4)`,
or `c = 3` and `r ≡ 3 (mod 4)`. -/
theorem hammingNorm_mod_four_of_forall_eq (hκ : Fintype.card κ = hammingK r) {c : ℕ}
    (hc : ∀ a, hammingNorm (L a) % 4 = c) : (c = 1 ∧ r % 4 = 0) ∨ (c = 3 ∧ r % 4 = 3) := by
  have h := card_filter_hammingNorm_mod_four_eq_three_add hr hL horth hκ
  obtain ⟨a₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (hκ ▸ hammingK_pos hr)
  have ha₀ := hammingNorm_mod_two_of_dotProduct_self (x := L a₀) (by simp [horth])
  have hK := hammingK_add hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h8 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; norm_num [mul_comm]
  rw [hammingN, h8] at hK
  have hc4 := hc a₀
  rcases (by omega : c = 1 ∨ c = 3) with rfl | rfl
  · rw [filter_false_of_mem fun a _ => by rw [hc a]; omega, card_empty] at h
    omega
  · rw [filter_true_of_mem fun a _ => hc a, card_univ, hκ] at h
    omega

/-- For `r ≡ 1, 2 (mod 4)` no `K_r` words `L_a ∈ C_r` with `L_a ⬝ L_b = δ_{ab}` have a common
weight modulo `4`. -/
theorem not_forall_hammingNorm_mod_four_eq (hr' : r % 4 = 1 ∨ r % 4 = 2)
    (hκ : Fintype.card κ = hammingK r) (c : ℕ) : ¬ ∀ a, hammingNorm (L a) % 4 = c := fun hc => by
  have := hammingNorm_mod_four_of_forall_eq hr hL horth hκ hc
  omega

/-- **No uniform transversal phase gate for `r ≡ 1, 2 (mod 4)`.** For an odd power `m`, the
transversal gate `S^{m ⊗ N_r}` acts on the logical qubit `a` of the basis `L` as
`S ^ (m wt L_a)` (`I_pow_hammingNorm_add_sum`). For `r ≡ 1, 2 (mod 4)` these phases are not all
equal: there is no `e` with `i ^ (m wt L_a) = i ^ e` for every `a`. -/
theorem not_forall_I_pow_mul_hammingNorm_eq (hr' : r % 4 = 1 ∨ r % 4 = 2)
    (hκ : Fintype.card κ = hammingK r) {m : ℕ} (hm : Odd m) (e : ℕ) :
    ¬ ∀ a, I ^ (m * hammingNorm (L a)) = I ^ e := by
  intro h
  refine not_forall_hammingNorm_mod_four_eq hr hL horth hr' hκ ((m * e) % 4) fun a => ?_
  have ha := I_pow_eq_I_pow_iff.1 (h a)
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by have := Nat.odd_iff.1 hm; omega
  rw [Nat.mul_mod] at ha ⊢
  have hw := Nat.mod_lt (hammingNorm (L a)) (by norm_num : 0 < 4)
  have he := Nat.mod_lt e (by norm_num : 0 < 4)
  generalize hammingNorm (L a) % 4 = w at *
  generalize e % 4 = f at *
  rcases hm4 with h4 | h4 <;> rw [h4] at ha ⊢ <;> interval_cases w <;> interval_cases f <;> omega

/-! ### Existence of a common-residue orthonormal basis for `r ≡ 0, 3 (mod 4)` -/

section CommonResidue

omit hr hL horth

/-- On a `4`-element subset `q` of an orthonormal family `L`, replacing each `L_a` (`a ∈ q`)
by the sum of the other three vectors of `q` preserves membership in any subspace, preserves
orthonormality, and flips weights `(3, 3, 3, 3) ↔ (1, 1, 1, 1) (mod 4)`. -/
private def flipQuad {κ' ι : Type*} [DecidableEq κ'] (L' : κ' → ι → F2) (q : Finset κ') (a : κ') :
    ι → F2 :=
  if a ∈ q then ∑ b ∈ q.erase a, L' b else L' a

private theorem flipQuad_mem {κ' ι : Type*} [DecidableEq κ'] {W : Submodule F2 (ι → F2)}
    {L' : κ' → ι → F2} (hL' : ∀ a, L' a ∈ W) (q : Finset κ') (a : κ') :
    flipQuad L' q a ∈ W := by
  unfold flipQuad
  split_ifs
  · exact Submodule.sum_mem _ fun b _ => hL' b
  · exact hL' a

private theorem flipQuad_orthonormal {κ' ι : Type*} [Fintype ι] [DecidableEq κ']
    {L' : κ' → ι → F2} (horth' : ∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0)
    {q : Finset κ'} (hq : q.card = 4) (a b : κ') :
    flipQuad L' q a ⬝ᵥ flipQuad L' q b = if a = b then 1 else 0 := by
  unfold flipQuad
  by_cases ha : a ∈ q <;> by_cases hb : b ∈ q
  · simp only [ha, hb, ↓reduceIte, sum_dotProduct]
    have hinner : ∀ x ∈ q.erase a,
        L' x ⬝ᵥ ∑ y ∈ q.erase b, L' y = if x ∈ q.erase b then (1 : F2) else 0 := fun x _ => by
      rw [dotProduct_sum]
      simp_rw [horth']
      simp
    rw [sum_congr rfl hinner, sum_boole, filter_mem_eq_inter]
    by_cases hab : a = b
    · subst hab
      rw [inter_self, card_erase_of_mem ha, hq, ite_eq_left_iff.2 (fun h => (h rfl).elim)]
      decide
    · have hinter : q.erase a ∩ q.erase b = (q.erase a).erase b := by
        ext x
        simp only [mem_inter, mem_erase]
        tauto
      rw [hinter, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha, hq,
        ite_eq_right_iff.2 (fun h => (hab h).elim)]
      decide
  · have hab : a ≠ b := fun h => hb (h ▸ ha)
    simp only [ha, hb, ↓reduceIte, hab, sum_dotProduct]
    refine sum_eq_zero fun x hx => ?_
    have hxb : x ≠ b := fun h => hb (h ▸ mem_of_mem_erase hx)
    simp [horth', hxb]
  · have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
    simp only [ha, hb, ↓reduceIte, hab, dotProduct_sum]
    refine sum_eq_zero fun y hy => ?_
    have hay : a ≠ y := fun h => ha (h ▸ mem_of_mem_erase hy)
    simp [horth', hay]
  · simp only [ha, hb, ↓reduceIte]
    exact horth' a b

private theorem I_pow_hammingNorm_finset_sum {κ' ι : Type*} [Fintype ι]
    (L' : κ' → ι → F2) (horth' : ∀ a b, a ≠ b → L' a ⬝ᵥ L' b = 0) (s : Finset κ') :
    I ^ hammingNorm (∑ a ∈ s, L' a) = ∏ a ∈ s, I ^ hammingNorm (L' a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, I_pow_hammingNorm_add, ih, dotProduct_sum]
    have h0 : ∑ b ∈ s, L' a ⬝ᵥ L' b = 0 := sum_eq_zero fun b hb =>
      horth' a b fun h => ha (h ▸ hb)
    rw [h0]
    simp

private theorem flipQuad_hammingNorm_mod_four_of_mem {κ' ι : Type*} [Fintype ι] [DecidableEq κ']
    {L' : κ' → ι → F2} (horth' : ∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0)
    {q : Finset κ'} (hq : q.card = 4) {c : ℕ} (hc : ∀ b ∈ q, hammingNorm (L' b) % 4 = c)
    {a : κ'} (ha : a ∈ q) :
    hammingNorm (flipQuad L' q a) % 4 = (3 * c) % 4 := by
  have hc4 : c % 4 = c := by rw [← hc a ha, Nat.mod_mod]
  have hI : I ^ hammingNorm (flipQuad L' q a) = I ^ (3 * c) := by
    simp only [flipQuad, ha, ↓reduceIte]
    rw [I_pow_hammingNorm_finset_sum L' (fun x y h => by simp [horth', h])]
    have hterm : ∀ b ∈ q.erase a, I ^ hammingNorm (L' b) = I ^ c := fun b hb =>
      I_pow_eq_I_pow_iff.2 (by rw [hc b (mem_of_mem_erase hb), hc4])
    rw [prod_congr rfl hterm, prod_const, card_erase_of_mem ha, hq, ← pow_mul, mul_comm]
  exact I_pow_eq_I_pow_iff.1 hI

private theorem exists_orthonormal_eliminate_residue {κ' ι : Type*} [Fintype κ'] [DecidableEq κ']
    [Fintype ι] {W : Submodule F2 (ι → F2)} {c : ℕ} (hc : c = 1 ∨ c = 3) :
    ∀ (m : ℕ) (L₀ : κ' → ι → F2),
      (∀ a, L₀ a ∈ W) →
      (∀ a b, L₀ a ⬝ᵥ L₀ b = if a = b then 1 else 0) →
      (univ.filter fun a => hammingNorm (L₀ a) % 4 = c).card = 4 * m →
      ∃ L' : κ' → ι → F2,
        (∀ a, L' a ∈ W) ∧
        (∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0) ∧
        ∀ a, hammingNorm (L' a) % 4 = (3 * c) % 4
  | 0, L₀, hL₀, horth₀, hcard => by
    refine ⟨L₀, hL₀, horth₀, fun a => ?_⟩
    have hne : hammingNorm (L₀ a) % 4 ≠ c := fun h => by
      have hmem : a ∈ univ.filter (fun b => hammingNorm (L₀ b) % 4 = c) := by simp [h]
      have hpos := Finset.card_pos.2 ⟨a, hmem⟩
      omega
    have hodd := hammingNorm_mod_two_of_dotProduct_self (x := L₀ a) (by simp [horth₀])
    omega
  | m + 1, L₀, hL₀, horth₀, hcard => by
    set S := univ.filter fun a => hammingNorm (L₀ a) % 4 = c
    obtain ⟨q, hqS, hq4⟩ := Finset.exists_subset_card_eq (s := S) (n := 4) (by omega)
    have hq_res : ∀ b ∈ q, hammingNorm (L₀ b) % 4 = c := fun b hb =>
      (mem_filter.1 (hqS hb)).2
    have hS1 : (univ.filter fun a => hammingNorm (flipQuad L₀ q a) % 4 = c) = S \ q := by
      ext a
      simp only [S, mem_filter, mem_univ, true_and, mem_sdiff]
      by_cases ha : a ∈ q
      · rw [flipQuad_hammingNorm_mod_four_of_mem horth₀ hq4 hq_res ha]
        simp only [ha, not_true_eq_false, and_false, iff_false]
        omega
      · simp [flipQuad, ha]
    have hcard1 : (univ.filter fun a => hammingNorm (flipQuad L₀ q a) % 4 = c).card = 4 * m := by
      rw [hS1, card_sdiff, inter_eq_left.2 hqS, hcard, hq4]
      omega
    exact exists_orthonormal_eliminate_residue hc m (flipQuad L₀ q)
      (flipQuad_mem hL₀ q) (flipQuad_orthonormal horth₀ hq4) hcard1

/-- **Existence of an all-weight-`1 (mod 4)` orthonormal logical basis for `r ≡ 0 (mod 4)`.**
Starting from any orthonormal logical basis of `C_r / C_r^⊥`, the Gauss-sum invariant
`card_filter_hammingNorm_mod_four_eq_three_add` forces the number `n₃` of basis words of weight
`≡ 3 (mod 4)` to be a multiple of `4`; flipping disjoint `4`-tuples via
`(e₁, e₂, e₃, e₄) ↦ (e₂+e₃+e₄, e₁+e₃+e₄, e₁+e₂+e₄, e₁+e₂+e₃)` preserves orthonormality and
membership in `C_r` while turning every `3 (mod 4)` weight into `1 (mod 4)`.

Hence for every `r ≥ 3` with `r ≡ 0 (mod 4)`, `S^{⊗ N_r}` acts as logical `S` on every logical
qubit of `Q_r` in this basis (extending the `r = 4` search instance to all `r ≡ 0 (mod 4)`). -/
theorem exists_orthonormal_hammingNorm_mod_four_eq_one (hr : 3 ≤ r) (hr4 : r % 4 = 0) :
    ∃ L' : Fin (hammingK r) → Qubit r → F2,
      (∀ a, L' a ∈ (simplex r).dual) ∧
      (∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0) ∧
      ∀ a, hammingNorm (L' a) % 4 = 1 := by
  obtain ⟨L₀, hL₀, horth₀⟩ := exists_orthonormal hr
  have hmod := card_filter_hammingNorm_mod_four_eq_three_add hr hL₀ horth₀ (Fintype.card_fin _)
  have hdvd : 4 ∣ (univ.filter fun a => hammingNorm (L₀ a) % 4 = 3).card := by omega
  obtain ⟨m, hm⟩ := hdvd
  exact exists_orthonormal_eliminate_residue (Or.inr rfl) m L₀ hL₀ horth₀ hm

/-- **Existence of an all-weight-`3 (mod 4)` orthonormal logical basis for `r ≡ 3 (mod 4)`.**
For `r ≥ 3` with `r ≡ 3 (mod 4)`, `K_r = 2^r - 1 - 2r ≡ 1 (mod 4)` and `n₃ ≡ -r ≡ 1 (mod 4)`,
so the number `n₁ = K_r - n₃` of words of weight `≡ 1 (mod 4)` in any orthonormal basis is a
multiple of `4`. Flipping disjoint `4`-tuples turns every `1 (mod 4)` weight into `3 (mod 4)`.

Hence for every `r ≥ 3` with `r ≡ 3 (mod 4)`, `S^{⊗ N_r}` acts as logical `S†` (and
`(S†)^{⊗ N_r}` as logical `S`) on every logical qubit of `Q_r` in this basis. -/
theorem exists_orthonormal_hammingNorm_mod_four_eq_three (hr : 3 ≤ r) (hr4 : r % 4 = 3) :
    ∃ L' : Fin (hammingK r) → Qubit r → F2,
      (∀ a, L' a ∈ (simplex r).dual) ∧
      (∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0) ∧
      ∀ a, hammingNorm (L' a) % 4 = 3 := by
  obtain ⟨L₀, hL₀, horth₀⟩ := exists_orthonormal hr
  have hmod3 := card_filter_hammingNorm_mod_four_eq_three_add hr hL₀ horth₀ (Fintype.card_fin _)
  have hpart : (univ.filter fun a => hammingNorm (L₀ a) % 4 = 1).card +
      (univ.filter fun a => hammingNorm (L₀ a) % 4 = 3).card = hammingK r := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (hammingK r))))
      (fun a => hammingNorm (L₀ a) % 4 = 1)
    rw [card_univ, Fintype.card_fin] at h
    have hcompl : (univ.filter fun a => ¬ hammingNorm (L₀ a) % 4 = 1) =
        univ.filter fun a => hammingNorm (L₀ a) % 4 = 3 := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      have hodd := hammingNorm_mod_two_of_dotProduct_self (x := L₀ a) (by simp [horth₀])
      omega
    rwa [hcompl] at h
  have hK := hammingK_add hr
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; norm_num [mul_comm]
  rw [hammingN, h8] at hK
  have hdvd : 4 ∣ (univ.filter fun a => hammingNorm (L₀ a) % 4 = 1).card := by omega
  obtain ⟨m, hm⟩ := hdvd
  exact exists_orthonormal_eliminate_residue (Or.inl rfl) m L₀ hL₀ horth₀ hm

/-- **Exact characterization of common-residue orthonormal logical bases of `Q_r`.**
For `r ≥ 3`, the binary quantum Hamming code `Q_r` admits an orthonormal logical basis in `C_r`
whose words all share a common weight modulo `4` if and only if `r ≡ 0 (mod 4)` or
`r ≡ 3 (mod 4)`. -/
theorem exists_orthonormal_forall_hammingNorm_mod_four_eq_iff (hr : 3 ≤ r) :
    (∃ (L' : Fin (hammingK r) → Qubit r → F2) (c : ℕ),
        (∀ a, L' a ∈ (simplex r).dual) ∧
        (∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0) ∧
        ∀ a, hammingNorm (L' a) % 4 = c) ↔
      r % 4 = 0 ∨ r % 4 = 3 := by
  constructor
  · rintro ⟨L', c, hL', horth', hc⟩
    rcases hammingNorm_mod_four_of_forall_eq hr hL' horth' (Fintype.card_fin _) hc with
      ⟨_, h0⟩ | ⟨_, h3⟩
    · exact Or.inl h0
    · exact Or.inr h3
  · rintro (h0 | h3)
    · obtain ⟨L', hL', horth', hc⟩ := exists_orthonormal_hammingNorm_mod_four_eq_one hr h0
      exact ⟨L', 1, hL', horth', hc⟩
    · obtain ⟨L', hL', horth', hc⟩ := exists_orthonormal_hammingNorm_mod_four_eq_three hr h3
      exact ⟨L', 3, hL', horth', hc⟩

/-- **Exact characterization of lane-uniform transversal phase gates on `Q_r`.**
For `r ≥ 3`, there exist an orthonormal logical basis `L` of `Q_r` and an odd power `m` such that
the uniform physical gate `S^{m ⊗ N_r}` acts as the same phase gate `S^e` on every logical qubit
(`i^{m wt(s + ∑ t_a L_a)} = ∏_a i^{e t_a}`) if and only if `r ≡ 0 (mod 4)` or `r ≡ 3 (mod 4)`. -/
theorem exists_orthonormal_transversalPhase_iff (hr : 3 ≤ r) :
    (∃ (L' : Fin (hammingK r) → Qubit r → F2) (m e : ℕ),
        Odd m ∧
        (∀ a, L' a ∈ (simplex r).dual) ∧
        (∀ a b, L' a ⬝ᵥ L' b = if a = b then 1 else 0) ∧
        ∀ s ∈ simplex r, ∀ t : Fin (hammingK r) → F2,
          I ^ (m * hammingNorm (s + ∑ a, t a • L' a)) = ∏ a, I ^ (e * (t a).val)) ↔
      r % 4 = 0 ∨ r % 4 = 3 := by
  constructor
  · rintro ⟨L', m, e, hm, hL', horth', hphase⟩
    by_contra hnot
    have hr' : r % 4 = 1 ∨ r % 4 = 2 := by omega
    refine not_forall_I_pow_mul_hammingNorm_eq hr hL' horth' hr' (Fintype.card_fin _) hm e
      fun a => ?_
    let t : Fin (hammingK r) → F2 := fun b => if b = a then 1 else 0
    have hspec := hphase 0 (Submodule.zero_mem _) t
    have hsum : (0 : Qubit r → F2) + ∑ b, t b • L' b = L' a := by
      rw [zero_add, Fintype.sum_eq_single a]
      · simp [t]
      · intro b hb; simp [t, hb]
    have hprod : ∏ b : Fin (hammingK r), I ^ (e * (t b).val) = I ^ e := by
      rw [Fintype.prod_eq_single a]
      · simp [t, ZMod.val_one]
      · intro b hb; simp [t, hb]
    rwa [hsum, hprod] at hspec
  · rintro (h0 | h3)
    · obtain ⟨L', hL', horth', hc⟩ := exists_orthonormal_hammingNorm_mod_four_eq_one hr h0
      refine ⟨L', 1, 1, odd_one, hL', horth', fun s hs t => ?_⟩
      rw [one_mul, I_pow_hammingNorm_add_sum hr hL' horth' hs]
      refine prod_congr rfl fun a _ => I_pow_eq_I_pow_iff.2 ?_
      rw [one_mul, Nat.mul_mod, hc a, mul_one, Nat.mod_mod]
    · obtain ⟨L', hL', horth', hc⟩ := exists_orthonormal_hammingNorm_mod_four_eq_three hr h3
      refine ⟨L', 3, 1, ⟨1, rfl⟩, hL', horth', fun s hs t => ?_⟩
      rw [mul_comm, pow_mul, I_pow_hammingNorm_add_sum hr hL' horth' hs, ← prod_pow]
      refine prod_congr rfl fun a _ => ?_
      rw [← pow_mul, one_mul]
      refine I_pow_eq_I_pow_iff.2 ?_
      rw [mul_assoc, Nat.mul_mod, Nat.mul_mod (hammingNorm (L' a)) 3, hc a]
      norm_num

end CommonResidue

end BinaryHamming
