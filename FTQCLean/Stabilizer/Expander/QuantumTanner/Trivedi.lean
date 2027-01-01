/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.ProductCode
import FTQCLean.ForMathlib.Combinatorics.Graphs.LeftRightCayley

/-!
# Quantum Tanner codes on the left–right Cayley complex (Trivedi, NAT7038)

The quantum Tanner code of a finite group `G` with subsets `A`, `B` and binary codes `C_A` on
`A` and `C_B` on `B` has one qubit on each face `F_g^{a,b}` of the left–right Cayley complex,
so `n = |G| |A| |B|` qubits. At a vertex `v` the faces `Q(v)` are identified with `A × B`
(`LeftRightCayley.localFaceEquiv`). Each vertex `(g, 00)` and `(g, 11)` carries the `X`-checks
`X^h` for `h ∈ C_A ⊗ C_B`, and each vertex `(g, 01)` and `(g, 10)` carries the `Z`-checks `Z^h`
for `h ∈ C_A^⊥ ⊗ C_B^⊥`, with `A × B` placed on `Q(v)`.

An `X`-vertex and a `Z`-vertex differ in exactly one label, so the faces they share are, in
local coordinates, contained in one row `{a} × B` or one column `A × {b}`; there the rows
(columns) of `h` lie in `C_B` (`C_A`) and those of `h'` in `C_B^⊥` (`C_A^⊥`), so the checks
commute. Counting checks gives the rate bound `k / n ≥ (2 r_A - 1)(1 - 2 r_B)`.

The notes leave the distance (their Section 2.2) and decoding (Section 3) "to be written"; they
contain no distance statement, so none is formalized here.

The same codes on the quadripartite complex, with their distance and decoding, are
`QuantumTanner.code` (`FTQCLean.Stabilizer.Expander.QuantumTanner`); this file follows the notes.

Source: R. Trivedi, NAT7038 (Winter 2026), notes *Quantum Tanner codes*, Section 1 (the
construction and Theorem 1.1) and Section 2.1 (equations (2.1)–(2.2)).

## Main definitions

* `QuantumTannerTrivedi.place v`: the word on the faces carried by a word on `A × B` at the
  vertex `v`.
* `QuantumTannerTrivedi.checkX`, `QuantumTannerTrivedi.checkZ`: the spans of the `X`- and
  `Z`-checks.
* `QuantumTannerTrivedi.code`: the quantum Tanner code, a `CSSCode` on `G × A × B`.

## Main statements

* `QuantumTannerTrivedi.place_dotProduct`: the placement at `v` is adjoint to reading the local
  view.
* `QuantumTannerTrivedi.dotProduct_place_eq_zero`,
  `QuantumTannerTrivedi.commute_ofX_place_ofZ_place`: an
  `X`-check and a `Z`-check commute.
* `QuantumTannerTrivedi.checkX_le_dual_checkZ`: Theorem 1.1, the CSS orthogonality condition.
* `QuantumTannerTrivedi.card_le_numLogical_add`: equation (2.1) in the form
  `n ≤ k + 2 |G| (k_A k_B + (|A| - k_A)(|B| - k_B))`.
* `QuantumTannerTrivedi.rate_bound`: equation (2.2), `k / n ≥ (2 r_A - 1)(1 - 2 r_B)`.
-/

open Finset Module LeftRightCayley

namespace QuantumTannerTrivedi

variable {G : Type*} [Group G] [DecidableEq G] {A B : Finset G}

/-! ### Placing a local word at a vertex -/

/-- The word on the faces carried by the word `x` on `A × B` at the vertex `v`: the face `f` at
`v` of local coordinate `(a, b)` receives `x (a, b)`, and the faces not containing `v` receive
`0` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1, "the set `A × B` is mapped to
qubits in `Q(v)`"). -/
def place (v : G × Bool × Bool) : (A × B → F2) →ₗ[F2] (G × A × B → F2) where
  toFun x f := if corner f v.2.1 v.2.2 = v.1 then x (f.2.1, f.2.2) else 0
  map_add' x y := funext fun f ↦ by
    by_cases h : corner f v.2.1 v.2.2 = v.1 <;> simp [h]
  map_smul' c x := funext fun f ↦ by
    by_cases h : corner f v.2.1 v.2.2 = v.1 <;> simp [h]

theorem place_apply (v : G × Bool × Bool) (x : A × B → F2) (f : G × A × B) :
    place v x f = if corner f v.2.1 v.2.2 = v.1 then x (f.2.1, f.2.2) else 0 :=
  rfl

variable [Fintype G]

/-- Placing at `v` is adjoint to reading the letters of the faces at `v` in local
coordinates. -/
theorem place_dotProduct (v : G × Bool × Bool) (x : A × B → F2) (y : G × A × B → F2) :
    place v x ⬝ᵥ y = x ⬝ᵥ fun p ↦ y (localFace v p) := by
  simp only [dotProduct, place_apply, ite_mul, zero_mul, corner_eq_iff]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨a, b⟩ := p
  simp only [localFace, Prod.mk.injEq, and_true]
  rw [Finset.sum_ite_eq' univ, ite_eq_left_iff.2 fun h ↦ absurd (mem_univ _) h]

omit [Fintype G] in
/-- Reading at the vertex `(h', i, j')` a word placed at `(h, i, j)`, two vertices with the same
first label: the local coordinate `(a, b)` receives `x (a, b)` or `0` according to a condition
on `a` alone. -/
theorem place_localFace_of_fst_eq (x : A × B → F2) (h h' : G) (i j j' : Bool) (a : A) (b : B) :
    place (h, i, j) x (localFace (h', i, j') (a, b)) =
      if (if j then (a : G) else 1) * ((if j' then (a : G)⁻¹ else 1) * h') = h then x (a, b)
      else 0 := by
  simp only [place_apply, corner, localFace]
  cases i <;> simp [mul_assoc]

omit [Fintype G] in
/-- Reading at the vertex `(h', i', j)` a word placed at `(h, i, j)`, two vertices with the
same second label: the local coordinate `(a, b)` receives `x (a, b)` or `0` according to a
condition on `b` alone. -/
theorem place_localFace_of_snd_eq (x : A × B → F2) (h h' : G) (i i' j : Bool) (a : A) (b : B) :
    place (h, i, j) x (localFace (h', i', j) (a, b)) =
      if (h' * (if i' then (b : G)⁻¹ else 1)) * (if i then (b : G) else 1) = h then x (a, b)
      else 0 := by
  simp only [place_apply, corner, localFace]
  cases j <;> simp [mul_assoc]

/-- Every row `b ↦ x (a, b)` of a word of the product code `C₁ ⊗ C₂` lies in `C₂`. -/
theorem row_mem_of_mem_productCodeSpan {ι κ : Type*} {C₁ : LinearCode F2 ι} {C₂ : LinearCode F2 κ}
    {x : ι × κ → F2} (hx : x ∈ LinearCode.productCodeSpan C₁ C₂) (i : ι) :
    (fun j ↦ x (i, j)) ∈ C₂ := by
  rw [LinearCode.productCodeSpan_eq_range] at hx
  obtain ⟨t, rfl⟩ := hx
  exact tensorEmb_mapIncl_row_mem C₁ C₂ t i

/-- Every column `a ↦ x (a, b)` of a word of the product code `C₁ ⊗ C₂` lies in `C₁`. -/
theorem col_mem_of_mem_productCodeSpan {ι κ : Type*} {C₁ : LinearCode F2 ι} {C₂ : LinearCode F2 κ}
    {x : ι × κ → F2} (hx : x ∈ LinearCode.productCodeSpan C₁ C₂) (j : κ) :
    (fun i ↦ x (i, j)) ∈ C₁ := by
  rw [LinearCode.productCodeSpan_eq_range] at hx
  obtain ⟨t, rfl⟩ := hx
  exact tensorEmb_mapIncl_col_mem C₁ C₂ t j

/-- The heart of Theorem 1.1: if `x` lies in `C_A ⊗ C_B` and `z` in `C_A^⊥ ⊗ C_B^⊥`, then `x`
placed at a vertex `v` and `z` placed at a vertex `w` with labels differing in exactly one
place are orthogonal (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, proof of
Theorem 1.1). -/
theorem dotProduct_place_eq_zero (CA : LinearCode F2 A) (CB : LinearCode F2 B)
    {x z : A × B → F2} (hx : x ∈ LinearCode.productCodeSpan CA CB)
    (hz : z ∈ LinearCode.productCodeSpan CA.dual CB.dual) {v w : G × Bool × Bool}
    (hvw : (v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2) ∨ (v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2)) :
    place v x ⬝ᵥ place w z = 0 := by
  obtain ⟨h, i, j⟩ := v
  obtain ⟨h', i', j'⟩ := w
  rw [dotProduct_comm, place_dotProduct, dotProduct, Fintype.sum_prod_type]
  rcases hvw with ⟨hi, -⟩ | ⟨-, hj⟩
  · -- the shared faces lie in one row `{a} × B`
    obtain rfl : i' = i := hi.symm
    simp only [place_localFace_of_fst_eq, mul_ite, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_eq_right_iff]
    have hrow := LinearCode.mem_dual.1 (row_mem_of_mem_productCodeSpan hz a) _
      (row_mem_of_mem_productCodeSpan hx a)
    rw [dotProduct_comm] at hrow
    exact fun _ ↦ hrow
  · -- the shared faces lie in one column `A × {b}`
    obtain rfl : j' = j := hj.symm
    simp only [place_localFace_of_snd_eq, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_eq_right_iff]
    have hcol := LinearCode.mem_dual.1 (col_mem_of_mem_productCodeSpan hz b) _
      (col_mem_of_mem_productCodeSpan hx b)
    rw [dotProduct_comm] at hcol
    exact fun _ ↦ hcol

/-- Theorem 1.1 for single checks: the `X`-check `X^h` at `v` and the `Z`-check `Z^{h'}` at `w`
commute, for `h ∈ C_A ⊗ C_B`, `h' ∈ C_A^⊥ ⊗ C_B^⊥` and labels of `v`, `w` differing in exactly
one place (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Theorem 1.1). -/
theorem commute_ofX_place_ofZ_place (CA : LinearCode F2 A) (CB : LinearCode F2 B)
    {x z : A × B → F2} (hx : x ∈ LinearCode.productCodeSpan CA CB)
    (hz : z ∈ LinearCode.productCodeSpan CA.dual CB.dual) {v w : G × Bool × Bool}
    (hvw : (v.2.1 = w.2.1 ∧ v.2.2 ≠ w.2.2) ∨ (v.2.1 ≠ w.2.1 ∧ v.2.2 = w.2.2)) :
    Commute (Pauli.ofX (place v x) : Pauli (G × A × B)) (Pauli.ofZ (place w z)) :=
  (CSSCode.commute_ofX_ofZ_iff _ _).2 (dotProduct_place_eq_zero CA CB hx hz hvw)

/-! ### The code -/

/-- The `X`-check vertex `(g, 00)` or `(g, 11)` of index `(g, i)` (Trivedi, NAT7038 (2026),
*Quantum Tanner codes*, Section 1). -/
def xVertex (p : G × Bool) : G × Bool × Bool := (p.1, p.2, p.2)

/-- The `Z`-check vertex `(g, 10)` or `(g, 01)` of index `(g, i)` (Trivedi, NAT7038 (2026),
*Quantum Tanner codes*, Section 1). -/
def zVertex (p : G × Bool) : G × Bool × Bool := (p.1, p.2, !p.2)

variable (CA : LinearCode F2 A) (CB : LinearCode F2 B)

/-- The span of the `X`-checks `X^h`, `h ∈ C_A ⊗ C_B` placed at a vertex `(g, 00)` or `(g, 11)`
(Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1). -/
def checkX : LinearCode F2 (G × A × B) :=
  ⨆ p : G × Bool, (LinearCode.productCodeSpan CA CB).map (place (xVertex p))

/-- The span of the `Z`-checks `Z^h`, `h ∈ C_A^⊥ ⊗ C_B^⊥` placed at a vertex `(g, 01)` or
`(g, 10)` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1). -/
def checkZ : LinearCode F2 (G × A × B) :=
  ⨆ p : G × Bool, (LinearCode.productCodeSpan CA.dual CB.dual).map (place (zVertex p))

/-- **Theorem 1.1** (Trivedi, NAT7038 (2026), *Quantum Tanner codes*): every `X`-check commutes
with every `Z`-check, so the construction is a valid CSS code. -/
theorem checkX_le_dual_checkZ : checkX CA CB ≤ (checkZ (G := G) CA CB).dual := by
  refine iSup_le fun p ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_
  refine LinearCode.mem_dual.2 fun y hy ↦ ?_
  induction hy using Submodule.iSup_induction' with
  | mem q y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    rw [dotProduct_comm]
    refine dotProduct_place_eq_zero CA CB hx hz ?_
    obtain ⟨g, i⟩ := p
    obtain ⟨g', i'⟩ := q
    simp only [xVertex, zVertex]
    cases i <;> cases i' <;> simp
  | zero => exact zero_dotProduct _
  | add y y' _ _ h h' => rw [add_dotProduct, h, h', add_zero]

/-- The quantum Tanner code with qubits on the faces of the left–right Cayley complex of `G`,
`A`, `B`, `X`-checks from `C_A ⊗ C_B` and `Z`-checks from `C_A^⊥ ⊗ C_B^⊥` (Trivedi, NAT7038
(2026), *Quantum Tanner codes*, Section 1 and Theorem 1.1).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_tanner> -/
def code : CSSCode (G × A × B) where
  C_X := checkX CA CB
  C_Z := checkZ CA CB
  orth := checkX_le_dual_checkZ CA CB

omit [Group G] [DecidableEq G] in
/-- The quantum Tanner code has `n = |G| |A| |B|` qubits, `|G| Δ²` when `|A| = |B| = Δ`
(Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1). -/
theorem card_qubits : Fintype.card (G × A × B) = Fintype.card G * (#A * #B) := by
  simp

/-! ### Rate -/

omit [Group G] [DecidableEq G] in
/-- The span of finitely many subspaces has dimension at most the sum of their dimensions. -/
theorem finrank_iSup_le_sum {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module F2 M]
    [Module.Finite F2 M] (p : ι → Submodule F2 M) :
    finrank F2 ↥(⨆ i, p i) ≤ ∑ i, finrank F2 (p i) := by
  classical
  have key : ∀ s : Finset ι, finrank F2 ↥(⨆ i ∈ s, p i) ≤ ∑ i ∈ s, finrank F2 (p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega)
  have h := key univ
  rwa [iSup_congr fun i ↦ iSup_pos (mem_univ i)] at h

/-- The `X`-checks span a space of dimension at most `2 |G| k_A k_B` (Trivedi, NAT7038 (2026),
*Quantum Tanner codes*, Section 2.1). -/
theorem finrank_checkX_le :
    finrank F2 (checkX CA CB) ≤ 2 * Fintype.card G * (finrank F2 CA * finrank F2 CB) := by
  refine (finrank_iSup_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun p _ ↦ Submodule.finrank_map_le _ _).trans ?_
  simp [LinearCode.finrank_productCodeSpan, Fintype.card_prod, Fintype.card_bool]
  ring_nf
  rfl

/-- The `Z`-checks span a space of dimension at most `2 |G| (|A| - k_A)(|B| - k_B)` (Trivedi,
NAT7038 (2026), *Quantum Tanner codes*, Section 2.1). -/
theorem finrank_checkZ_le :
    finrank F2 (checkZ CA CB) ≤
      2 * Fintype.card G * ((#A - finrank F2 CA) * (#B - finrank F2 CB)) := by
  refine (finrank_iSup_le_sum _).trans ?_
  refine (Finset.sum_le_sum fun p _ ↦ Submodule.finrank_map_le _ _).trans ?_
  have hA := LinearCode.finrank_dual_add_finrank CA
  have hB := LinearCode.finrank_dual_add_finrank CB
  simp only [Fintype.card_coe] at hA hB
  have hA' : finrank F2 CA.dual = #A - finrank F2 CA := by omega
  have hB' : finrank F2 CB.dual = #B - finrank F2 CB := by omega
  simp [LinearCode.finrank_productCodeSpan, hA', hB', Fintype.card_prod, Fintype.card_bool]
  ring_nf
  rfl

/-- **Equation (2.1)** (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 2.1): there are
at most `2 |G| (k_A k_B + (|A| - k_A)(|B| - k_B))` independent checks, so the number `k` of
logical qubits satisfies `n ≤ k + 2 |G| (k_A k_B + (|A| - k_A)(|B| - k_B))`. -/
theorem card_le_numLogical_add :
    Fintype.card G * (#A * #B) ≤ (code CA CB).toStabCode.numLogical +
      2 * Fintype.card G *
        (finrank F2 CA * finrank F2 CB + (#A - finrank F2 CA) * (#B - finrank F2 CB)) := by
  have h := (code CA CB).numLogical_toStabCode_add
  rw [card_qubits] at h
  have hX := finrank_checkX_le CA CB
  have hZ := finrank_checkZ_le CA CB
  change _ + finrank F2 (checkX CA CB) + finrank F2 (checkZ CA CB) = _ at h
  rw [Nat.mul_add]
  omega

/-- **Equation (2.2)** (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 2.1): for
`|A| = |B| = Δ` and local rates `r_A = k_A / Δ`, `r_B = k_B / Δ`, the quantum Tanner code on
`n = |G| Δ²` qubits has rate `k / n ≥ (2 r_A - 1)(1 - 2 r_B)`. -/
theorem rate_bound {Δ : ℕ} (hA : #A = Δ) (hB : #B = Δ) :
    (2 * (finrank F2 CA / Δ : ℝ) - 1) * (1 - 2 * (finrank F2 CB / Δ : ℝ)) ≤
      ((code CA CB).toStabCode.numLogical : ℝ) / Fintype.card (G × A × B) := by
  have h := card_le_numLogical_add CA CB
  have hkA : finrank F2 CA ≤ Δ := by
    simpa [hA] using Submodule.finrank_le CA
  have hkB : finrank F2 CB ≤ Δ := by
    simpa [hB] using Submodule.finrank_le CB
  rw [card_qubits, hA, hB]
  rw [hA, hB] at h
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp only [CharP.cast_eq_zero, div_zero, mul_zero, zero_sub, sub_zero, mul_one]
    norm_num
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card G * (Δ * Δ) := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, le_div_iff₀ (by exact_mod_cast hn)]
  have h' : ((Fintype.card G * (Δ * Δ) : ℕ) : ℝ) ≤ ((code CA CB).toStabCode.numLogical +
      2 * Fintype.card G * (finrank F2 CA * finrank F2 CB +
        (Δ - finrank F2 CA) * (Δ - finrank F2 CB)) : ℕ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hkA, Nat.cast_sub hkB] at h'
  have hΔ' : (Δ : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [h']

end QuantumTannerTrivedi
