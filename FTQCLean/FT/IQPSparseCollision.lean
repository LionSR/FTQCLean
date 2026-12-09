/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.IQPXEB

/-!
# The exact second moment of sparse random IQP circuits

Hangleiter et al., arXiv:2404.19005, App. *Statistical model for second moment quantities of IQP
circuits*, Theorem `lem:ac` (*Anticoncentration of sparse random IQP*): random degree-2 IQP
circuits on `n` qubits built from `ℓ` layers, each a random two-qubit IQP circuit
`Z_i^a Z_j^b CZ_{ij}^c` on a uniformly random pair `i < j` with uniformly random exponents. The
proof of `lem:ac` starts from the exact formula

`χ̄ + 1 = 2^{-n} ∑_{S ∈ {I, 1, 2, 3}^n} (1 - pqw(S) / binom(n, 2))^ℓ`,

where `pqw(S)` counts the pairs `i < j` with `S_i ≠ S_j` both non-identity, and `χ̄ + 1` is
`2^n` times the average collision probability `E ∑_x p(x)²`.

## Main statements

* `IQP.Sparse.avgCollisionSparse_eq_good`: the average collision probability is
  `2^{-3n} ∑_{Z} [∑_i Z_i = 0] (good(Z) / |pairs|)^ℓ` over quadruples `Z` of bit strings, where
  `good(Z)` counts the pairs whose bit columns are orthogonal.
* `IQP.Sparse.avgCollisionSparse_eq`: **the formula of the source**,
  `E ∑_x p(x)² = 2^{-2n} ∑_S (1 - pqw(S) / binom(n, 2))^ℓ` for `n ≥ 2`.
* `IQP.Sparse.three_sub_le_two_pow_mul_avgCollisionSparse`: the strings `S` with `pqw(S) = 0`
  alone give `2^n E ∑_x p(x)² ≥ 3 - 2^{1-n}`, the uniform value.

**Scope restriction (asymptotics of `lem:ac`):** the two asymptotic conclusions of `lem:ac`
(`χ̄ ∈ 2 - 2^{-n+1} + p(n) 2^{-2ℓ/n}` for `ℓ ≥ (11/4) n log n`, and `χ̄ ∈ Ω(2^n)` for
`ℓ ∈ O(n)`) are not formalized; only the exact second moment from which the source derives them,
and the lower bound by the ideal score. Documented in `docs/paper-gaps/bluvstein_iqp_scope.tex`.
An explicit non-asymptotic upper bound, anticoncentration at depth `binom(n, 2) (n log 2 +
log (1/ε))`, and a lower bound showing that the printed rate `2^{-2ℓ/n}` is too fast are in
`FT/IQPSparseAnticoncentration.lean`.
-/

open Finset

namespace IQP

namespace Sparse

variable {n : ℕ}

/-- The pairs `i < j` of qubits, `binom(n, 2)` of them (`IQP.Sparse.card_pair`). -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- A layer of the sparse ensemble: a pair `i < j` and the exponents `(a, b, c)` of
`Z_i^a Z_j^b CZ_{ij}^c` (arXiv:2404.19005, Theorem `lem:ac`: "a random two-qubit IQP circuit
`D_{(i,j)}` on a random qubit pair"). -/
abbrev Layer (n : ℕ) := Pair n × (Fin 3 → F2)

/-- The number of pairs is `binom(n, 2)`. -/
theorem card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The phase polynomial `a z_i + b z_j + c z_i z_j` of one layer. -/
def layerPhase (L : Layer n) (z : Fin n → F2) : F2 :=
  L.2 ⬝ᵥ ![z L.1.1.1, z L.1.1.2, z L.1.1.1 * z L.1.1.2]

/-- The phase polynomial of `ℓ` layers. -/
def sparsePhase {ℓ : ℕ} (Ls : Fin ℓ → Layer n) (z : Fin n → F2) : F2 :=
  ∑ t, layerPhase (Ls t) z

/-- The average collision probability `E ∑_x p(x)²` of the sparse ensemble of `ℓ` independent
uniformly random layers (arXiv:2404.19005, Theorem `lem:ac`). -/
noncomputable def avgCollisionSparse (n ℓ : ℕ) : ℝ :=
  (Fintype.card (Fin ℓ → Layer n) : ℝ)⁻¹ *
    ∑ Ls : Fin ℓ → Layer n, ∑ x : Fin n → F2, probOf (sparsePhase Ls) x ^ 2

/-- The bit columns of the pair `p` in the quadruple `Z` are orthogonal. -/
def ColOrth (Z : Fin 4 → Fin n → F2) (p : Pair n) : Prop :=
  ∑ i, Z i p.1.1 * Z i p.1.2 = 0

instance (Z : Fin 4 → Fin n → F2) : DecidablePred (ColOrth Z) := fun p => by
  unfold ColOrth; infer_instance

/-- The number of pairs whose bit columns in `Z` are orthogonal. -/
def good (Z : Fin 4 → Fin n → F2) : ℕ := #{p | ColOrth Z p}

/-! ### The collision probability of one phase polynomial -/

/-- `∑_x p_f(x)² = 2^{-4n} ∑_Z (-1)^{∑_i f(Z_i)} [∑_i Z_i = 0] 2^n` for every phase polynomial
`f` (arXiv:2404.19005, eq. `collision second moment`). -/
theorem sum_probOf_sq (f : (Fin n → F2) → F2) :
    ∑ x : Fin n → F2, probOf f x ^ 2 = ((2 : ℝ) ^ n)⁻¹ ^ 4 *
      ∑ Z : Fin 4 → Fin n → F2,
        sgn (∑ i, f (Z i)) * (if ∑ i, Z i = 0 then (2 : ℝ) ^ n else 0) := by
  have hx4 : ∀ x : Fin n → F2, probOf f x ^ 2 = ((2 : ℝ) ^ n)⁻¹ ^ 4 *
      ∑ Z : Fin 4 → Fin n → F2, sgn (∑ i, f (Z i)) * sgn (x ⬝ᵥ ∑ i, Z i) := by
    intro x
    rw [probOf, ampOf, ← pow_mul, mul_pow, sum_pow', Fintype.piFinset_univ]
    congr 1
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← sgn_sum, Finset.sum_add_distrib, ← dotProduct_sum, AddChar.map_add_eq_mul]
  simp_rw [hx4, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [← Finset.mul_sum, sum_sgn_dotProduct, Fintype.card_fin]

/-! ### Averaging over the layers -/

/-- The layers are independent: the average of the sign over `ℓ` layers is the `ℓ`-th power of
the average over one layer. -/
theorem sum_sgn_sparsePhase {ℓ : ℕ} (Z : Fin 4 → Fin n → F2) :
    ∑ Ls : Fin ℓ → Layer n, sgn (∑ i, sparsePhase Ls (Z i)) =
      (∑ L : Layer n, sgn (∑ i, layerPhase L (Z i))) ^ ℓ := by
  have h : ∀ Ls : Fin ℓ → Layer n, sgn (∑ i, sparsePhase Ls (Z i)) =
      ∏ t, sgn (∑ i, layerPhase (Ls t) (Z i)) := by
    intro Ls
    rw [← sgn_sum]
    simp only [sparsePhase]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (L : Layer n) => sgn (∑ i, layerPhase L (Z i))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem vec3_eq_zero (u v w : F2) : ![u, v, w] = 0 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i; fin_cases i <;> rfl

/-- One layer averages to `8 good(Z)` on quadruples with `∑_i Z_i = 0`: the `Z` exponents
average out, and the `CZ` exponent leaves the pairs with orthogonal columns (arXiv:2404.19005,
proof of `lem:ac`: "The probability that a state is annihilated in a single circuit layer"). -/
theorem sum_sgn_layerPhase {Z : Fin 4 → Fin n → F2} (hZ : ∑ i, Z i = 0) :
    ∑ L : Layer n, sgn (∑ i, layerPhase L (Z i)) = 8 * good Z := by
  have hcol : ∀ k, ∑ i, Z i k = 0 := fun k => by
    simpa [Finset.sum_apply] using congrFun hZ k
  have hvec : ∀ p : Pair n, ∑ i, ![Z i p.1.1, Z i p.1.2, Z i p.1.1 * Z i p.1.2] =
      ![∑ i, Z i p.1.1, ∑ i, Z i p.1.2, ∑ i, Z i p.1.1 * Z i p.1.2] := by
    intro p
    ext j; fin_cases j <;> simp [Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  simp only [layerPhase, ← dotProduct_sum, hvec, hcol, sum_sgn_dotProduct, vec3_eq_zero,
    true_and, Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, good,
    mul_comm]
  norm_num
  rfl

/-- **The exact second moment of the sparse ensemble** (arXiv:2404.19005, proof of Theorem
`lem:ac`): `E ∑_x p(x)² = 2^{-3n} ∑_Z [∑_i Z_i = 0] (good(Z) / binom(n, 2))^ℓ`. -/
theorem avgCollisionSparse_eq_good (n ℓ : ℕ) :
    avgCollisionSparse n ℓ = ((2 : ℝ) ^ n)⁻¹ ^ 3 *
      ∑ Z : Fin 4 → Fin n → F2,
        if ∑ i, Z i = 0 then ((good Z : ℝ) / Fintype.card (Pair n)) ^ ℓ else 0 := by
  rw [avgCollisionSparse]
  simp_rw [sum_probOf_sq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sgn_sparsePhase]
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hZ : ∑ i, Z i = 0
  · simp only [hZ, ↓reduceIte, sum_sgn_layerPhase hZ]
    rw [div_pow]
    push_cast
    rw [mul_pow, mul_pow]
    have h8 : (8 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp
  · simp [hZ]

/-! ### The source's formula -/

/-- The class of an even bit column: `0` for constant columns, and `1, 2, 3` for the planes
`z₁ = z₂, z₃ = z₄`; `z₁ = z₄, z₂ = z₃`; `z₁ = z₃, z₂ = z₄` (the strings
`I, 𝕊, ℙ, …` of arXiv:2404.19005, App. *Statistical model*). -/
def cls (u : Fin 4 → F2) : Fin 4 :=
  if PD u then 0 else if P1 u then 1 else if P2 u then 2 else 3

/-- The `PQ`-weight of a string `S`: the number of pairs `i < j` with `S_i ≠ S_j` both
non-identity (arXiv:2404.19005, proof of `lem:ac`, `pqw`). -/
def pqw (S : Fin n → Fin 4) : ℕ := #{p : Pair n | S p.1.1 ≠ 0 ∧ S p.1.2 ≠ 0 ∧ S p.1.1 ≠ S p.1.2}

private theorem orth_iff_cls : ∀ u v : Fin 4 → F2, Ev u → Ev v →
    (Orth u v ↔ ¬ (cls u ≠ 0 ∧ cls v ≠ 0 ∧ cls u ≠ cls v)) := by decide

private theorem card_cls : ∀ s : Fin 4, #{u : Fin 4 → F2 | Ev u ∧ cls u = s} = 2 := by decide

/-- On quadruples with even columns, `good(Z) = binom(n, 2) - pqw(cls ∘ Z)`. -/
theorem good_add_pqw {Z : Fin 4 → Fin n → F2} (hZ : ∀ k, Ev fun i => Z i k) :
    good Z + pqw (fun k => cls fun i => Z i k) = Fintype.card (Pair n) := by
  rw [good, pqw, ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
    (s := univ) (fun p : Pair n => ColOrth Z p)]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  have := orth_iff_cls _ _ (hZ p.1.1) (hZ p.1.2)
  simp only [Orth] at this
  simp only [ColOrth, this, not_not]

/-- Summing over quadruples with even columns is `2^n` times summing over class strings. -/
theorem sum_even_eq (G : (Fin n → Fin 4) → ℝ) :
    ∑ Z : Fin 4 → Fin n → F2, (if ∀ k, Ev (fun i => Z i k) then G (fun k => cls fun i => Z i k)
      else 0) = 2 ^ n * ∑ S : Fin n → Fin 4, G S := by
  rw [← Fintype.sum_equiv (Equiv.piComm fun (_ : Fin n) (_ : Fin 4) => F2)
    (fun W : Fin n → Fin 4 → F2 => if ∀ k, Ev (W k) then G (fun k => cls (W k)) else 0) _
    fun _ => rfl]
  rw [← Finset.sum_fiberwise (s := univ) (g := fun W : Fin n → Fin 4 → F2 => fun k => cls (W k)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hset : ({W ∈ (univ : Finset (Fin n → Fin 4 → F2)) | (fun k => cls (W k)) = S ∧
      ∀ k, Ev (W k)}) = Fintype.piFinset fun k => {u | Ev u ∧ cls u = S k} := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨rfl, h⟩ k
      exact ⟨h k, rfl⟩
    · intro h
      exact ⟨funext fun k => (h k).2, fun k => (h k).1⟩
  have hcard : #{W ∈ (univ : Finset (Fin n → Fin 4 → F2)) | (fun k => cls (W k)) = S ∧
      ∀ k, Ev (W k)} = 2 ^ n := by
    rw [hset, Fintype.card_piFinset]
    simp [card_cls]
  rw [← Finset.sum_filter, Finset.filter_filter]
  rw [Finset.sum_congr rfl fun W hW => by
    rw [(Finset.mem_filter.1 hW).2.1]]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring

/-- `∑_i Z_i = 0` iff every bit column of `Z` is even. -/
theorem sum_eq_zero_iff_ev (Z : Fin 4 → Fin n → F2) :
    ∑ i, Z i = 0 ↔ ∀ k, Ev fun i => Z i k := by
  unfold Ev
  constructor
  · intro h k
    simpa [Finset.sum_apply] using congrFun h k
  · intro h
    funext k
    simpa [Finset.sum_apply] using h k

/-- **The exact second moment of sparse random IQP circuits** (arXiv:2404.19005, Theorem
`lem:ac`, first display of the proof): for `n ≥ 2`,
`2^n E ∑_x p(x)² = 2^{-n} ∑_{S ∈ {0,1,2,3}^n} (1 - pqw(S) / binom(n, 2))^ℓ`. -/
theorem avgCollisionSparse_eq (ℓ : ℕ) (hn : 2 ≤ n) :
    2 ^ n * avgCollisionSparse n ℓ =
      ((2 : ℝ) ^ n)⁻¹ * ∑ S : Fin n → Fin 4, (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ := by
  have hP : (0 : ℝ) < n.choose 2 := by
    exact_mod_cast Nat.choose_pos hn
  rw [avgCollisionSparse_eq_good]
  have h : ∀ Z : Fin 4 → Fin n → F2,
      (if ∑ i, Z i = 0 then ((good Z : ℝ) / Fintype.card (Pair n)) ^ ℓ else 0) =
      if ∀ k, Ev (fun i => Z i k) then
        (fun S : Fin n → Fin 4 => (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ)
          (fun k => cls fun i => Z i k) else 0 := by
    intro Z
    by_cases hZ : ∀ k, Ev (fun i => Z i k)
    · have hs : ∑ i, Z i = 0 := (sum_eq_zero_iff_ev Z).2 hZ
      simp only [hs, ↓reduceIte, hZ, implies_true]
      congr 1
      have hg := good_add_pqw hZ
      rw [card_pair] at hg
      have hg' : (good Z : ℝ) = n.choose 2 - pqw (fun k => cls fun i => Z i k) := by
        rw [← hg]; push_cast; ring
      rw [card_pair, hg']
      field_simp
    · have hs : ¬ ∑ i, Z i = 0 := fun h => hZ ((sum_eq_zero_iff_ev Z).1 h)
      simp [hs, hZ]
  simp_rw [h]
  rw [sum_even_eq (fun S : Fin n → Fin 4 => (1 - (pqw S : ℝ) / n.choose 2) ^ ℓ)]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- The quadruples surviving the uniform degree-2 average give the uniform value:
`2^n E ∑_x p(x)² ≥ 3 - 2^{1-n}` (arXiv:2404.19005, proof of `lem:ac`: the strings with
`pqw(S) = 0` "contribute exactly the ideal score"). -/
theorem three_sub_le_two_pow_mul_avgCollisionSparse (ℓ : ℕ) (hn : 2 ≤ n) :
    3 - 2 / 2 ^ n ≤ 2 ^ n * avgCollisionSparse n ℓ := by
  have hP : (0 : ℝ) < Fintype.card (Pair n) := by
    rw [card_pair]; exact_mod_cast Nat.choose_pos hn
  have hle : ∀ Z : Fin 4 → Fin n → F2, (good Z : ℝ) ≤ Fintype.card (Pair n) := fun Z => by
    rw [good, ← Finset.card_univ]
    exact_mod_cast Finset.card_filter_le _ _
  have hterm : ∀ Z : Fin 4 → Fin n → F2,
      (if GoodQuad Z then (1 : ℝ) else 0) ≤
        if ∑ i, Z i = 0 then ((good Z : ℝ) / Fintype.card (Pair n)) ^ ℓ else 0 := by
    intro Z
    by_cases hG : GoodQuad Z
    · have hgood : good Z = Fintype.card (Pair n) := by
        rw [good, ← Finset.card_univ]
        congr 1
        refine Finset.filter_true_of_mem fun p _ => ?_
        have := congrFun hG.2 (p.1.1, p.1.2)
        simpa [ColOrth, Finset.sum_apply, quad] using this
      simp [hG, hG.1, hgood, hP.ne']
    · simp only [hG, ↓reduceIte]
      split_ifs
      · exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) hP.le) _
      · rfl
  have hsum := Finset.sum_le_sum fun Z (_ : Z ∈ (univ : Finset (Fin 4 → Fin n → F2))) =>
    hterm Z
  rw [Finset.sum_boole] at hsum
  have hcard : ((univ.filter (GoodQuad (n := n))).card : ℝ) = 3 * 4 ^ n - 2 * 2 ^ n := by
    have : ((univ.filter (GoodQuad (n := n))).card : ℝ) + 2 * 2 ^ n = 3 * 4 ^ n := by
      exact_mod_cast card_goodQuad_add n
    linarith
  rw [hcard] at hsum
  rw [avgCollisionSparse_eq_good]
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [h4] at hsum
  have key : 3 - 2 / 2 ^ n =
      2 ^ n * (((2 : ℝ) ^ n)⁻¹ ^ 3 * (3 * (2 ^ n * 2 ^ n) - 2 * 2 ^ n)) := by
    field_simp
  rw [key]
  gcongr

end Sparse

end IQP
