/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Tseitin
import FTQCLean.Stabilizer.Syndrome

/-!
# Syndrome decoding is as hard as satisfiability

The syndrome decoding problem asks, for a list of stabilizer generators, a syndrome and a weight
`w`, whether some error of weight at most `w` has that syndrome. This file reduces the
satisfiability of formulas in conjunctive normal form to it, first for binary matrices (the decoding
problem of a classical linear code) and then for stabilizer codes all of whose generators are
products of `Z` operators. That the problem is NP-complete is proved from this reduction in
`FTQCLean.Stabilizer.SyndromeDecodingNPComplete`.

For a family of clauses the instance has

* a qubit for every literal `(x, b)` of a variable `x`, and a qubit for every pair `(C, A)` of a
  clause `C` and a nonempty set `A` of its literals (*the literals of `C` that are true are those
  of `A`*);
* a check for every variable `x`, with syndrome `1`, on the qubits `(x, true)` and `(x, false)`;
  a check for every clause `C`, with syndrome `1`, on the qubits `(C, A)`; and a check for every
  literal `ℓ` of a clause `C`, with syndrome `0`, on the qubit `ℓ` and the qubits `(C, A)` with
  `ℓ ∈ A`;
* as the weight bound the number of the variables and the clauses.

An error with this syndrome meets each of the disjoint supports of the first two kinds of checks, so
if its weight is at most the bound it chooses exactly one set `A` for each clause, and the third
kind of checks says that `A` is the set of true literals of `C`. If the `m` clauses have at most
three literals each and `n` variables, there are at most `2 n + 7 m` qubits and `n + 4 m` checks.
With the Tseitin transformation every propositional formula `φ` becomes an instance whose size is
linear in the size of `φ` and which has a solution exactly when `φ` is satisfiable.

The problem considered asks for an error of small weight. Decoding up to multiplication by the
stabilizer is a different problem for degenerate codes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.6 (the syndrome decoding problem is NP-hard, also for classical codes); E. R. Berlekamp,
R. J. McEliece, H. C. A. van Tilborg, *On the inherent intractability of certain coding problems*,
IEEE Trans. Inf. Theory 24 (1978).

## Main definitions

* `SyndromeDecoding.HasLightError`: the classical decoding problem.
* `SyndromeDecoding.Qubit`, `SyndromeDecoding.Check`, `SyndromeDecoding.checkMatrix`,
  `SyndromeDecoding.target`: the instance of a family of clauses.
* `SyndromeDecoding.generators`: the stabilizer generators of a binary matrix.
* `SyndromeDecoding.literals`: the clauses of a finite set of clauses, as a family.

## Main statements

* `SyndromeDecoding.hasLightError_iff`: the classical instance is solvable exactly when the clauses
  are satisfiable.
* `SyndromeDecoding.exists_pauli_iff`: classical syndrome decoding is a special case of syndrome
  decoding of stabilizer codes.
* `SyndromeDecoding.exists_stabCode`: the generators of a binary matrix generate a stabilizer.
* `SyndromeDecoding.exists_pauli_iff_satisfiable`, `SyndromeDecoding.card_qubit_cnf_le`,
  `SyndromeDecoding.card_check_cnf_le`: propositional formulas.
-/

open Finset Resolution

namespace SyndromeDecoding

/-- The decoding problem for a binary matrix `H`: some error of weight at most `w` has the
syndrome `s`. -/
def HasLightError {ρ ν : Type*} [Fintype ν] (H : Matrix ρ ν F2) (s : ρ → F2)
    (w : ℕ) : Prop :=
  ∃ e : ν → F2, H.mulVec e = s ∧ hammingNorm e ≤ w

/-- The decoding problem does not depend on the order of the checks and of the positions, or on
repeated checks. -/
theorem hasLightError_submatrix {ρ ρ' ν ν' : Type*} [Fintype ν] [Fintype ν']
    (H : Matrix ρ ν F2) (s : ρ → F2) (w : ℕ) {f : ρ' → ρ}
    (hf : Function.Surjective f) (e : ν' ≃ ν) :
    HasLightError (H.submatrix f e) (s ∘ f) w ↔ HasLightError H s w := by
  have h (x : ν → F2) : (H.submatrix f e).mulVec (x ∘ e) = H.mulVec x ∘ f := by
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  have hw (x : ν → F2) : hammingNorm (x ∘ e) = hammingNorm x :=
    card_equiv e fun i ↦ by simp
  constructor
  · rintro ⟨x, hx, hn⟩
    obtain ⟨y, rfl⟩ : ∃ y : ν → F2, y ∘ e = x := ⟨x ∘ e.symm, by ext; simp⟩
    rw [h] at hx
    exact ⟨y, hf.injective_comp_right hx, (hw y).ge.trans hn⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨x ∘ e, by rw [h, hx], (hw x).le.trans hn⟩

/-! ### The instance of a family of clauses -/

section

variable {V ι : Type*} {σ : ι → Type*}

variable (V σ) in
/-- The qubits of the instance of a family of clauses over the variables `V`, where the clause `i`
has a literal for each element of `σ i`: one for each literal of a variable, and one for each
nonempty set of places of each clause. -/
abbrev Qubit : Type _ := (V × Bool) ⊕ (Σ i, {A : Finset (σ i) // A.Nonempty})

variable (V σ) in
/-- The checks of the instance of a family of clauses: one for each variable, one for each clause,
and one for each place of each clause. -/
abbrev Check : Type _ := V ⊕ ι ⊕ (Σ i, σ i)

/-- The syndrome of the instance of a family of clauses. -/
def target : Check V σ → F2
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

variable [DecidableEq V] [DecidableEq ι] [∀ i, DecidableEq (σ i)]

/-- The parity checks of the instance of the clauses with the literals `lit i k`, `k ∈ σ i`. -/
def checkMatrix (lit : ∀ i, σ i → V × Bool) : Matrix (Check V σ) (Qubit V σ) F2
  | .inl v, .inl ℓ => if ℓ.1 = v then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl i), .inr p => if p.1 = i then 1 else 0
  | .inr (.inr q), .inl ℓ => if ℓ = lit q.1 q.2 then 1 else 0
  | .inr (.inr q), .inr p => if q ∈ p.2.val.map (.sigmaMk p.1) then 1 else 0

variable [Fintype V] [Fintype ι] [∀ i, Fintype (σ i)] {lit : ∀ i, σ i → V × Bool}

private theorem mulVec_var (e : Qubit V σ → F2) (v : V) :
    (checkMatrix lit).mulVec e (.inl v) = e (.inl (v, true)) + e (.inl (v, false)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [checkMatrix, zero_mul, sum_const_zero, add_zero, Fintype.sum_bool]
  rw [sum_eq_single v (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (mem_univ v) h)]
  simp

private theorem mulVec_clause (e : Qubit V σ → F2) (i : ι) :
    (checkMatrix lit).mulVec e (.inr (.inl i)) = ∑ A, e (.inr ⟨i, A⟩) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [checkMatrix, zero_mul, sum_const_zero, zero_add]
  rw [sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (mem_univ i) h)]
  simp

private theorem mulVec_literal (e : Qubit V σ → F2) (i : ι) (k : σ i) :
    (checkMatrix lit).mulVec e (.inr (.inr ⟨i, k⟩)) =
      e (.inl (lit i k)) + ∑ A, if k ∈ A.val then e (.inr ⟨i, A⟩) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · simp [checkMatrix]
  · rw [sum_eq_single i (fun j _ hj ↦ by simp [checkMatrix, hj])
      (fun h ↦ absurd (mem_univ i) h)]
    simp [checkMatrix]

omit [DecidableEq V] [DecidableEq ι] [∀ i, DecidableEq (σ i)] in
private theorem hammingNorm_eq (e : Qubit V σ → F2) :
    hammingNorm e = ∑ v, #{b | e (.inl (v, b)) ≠ 0} + ∑ i, #{A | e (.inr ⟨i, A⟩) ≠ 0} := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma]

private theorem F2_eq_one {x : F2} (h : x ≠ 0) : x = 1 := (F2.eq_zero_or_eq_one x).resolve_left h

/-- **Satisfiability reduces to classical syndrome decoding.** The instance of a family of clauses
has an error with the prescribed syndrome, and with weight at most the number of the variables and
the clauses, exactly when some assignment satisfies all clauses. -/
theorem hasLightError_iff :
    HasLightError (checkMatrix lit) target (Fintype.card V + Fintype.card ι) ↔
      ∃ a : V → Bool, ∀ i, ∃ k, a (lit i k).1 = (lit i k).2 := by
  constructor
  · rintro ⟨e, he, hw⟩
    have hvar : ∀ v, e (.inl (v, true)) + e (.inl (v, false)) = 1 := fun v ↦ by
      rw [← mulVec_var (lit := lit), he, target]
    have hcl : ∀ i, ∑ A, e (.inr ⟨i, A⟩) = 1 := fun i ↦ by
      rw [← mulVec_clause (lit := lit), he, target]
    have hvar1 : ∀ v, 1 ≤ #{b | e (.inl (v, b)) ≠ 0} := by
      intro v
      rw [Nat.one_le_iff_ne_zero, card_ne_zero]
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      have h1 := hvar v
      rw [not_not.1 (h (mem_univ true)), not_not.1 (h (mem_univ false))] at h1
      exact absurd h1 (by decide)
    have hcl1 : ∀ i, 1 ≤ #{A | e (.inr ⟨i, A⟩) ≠ 0} := by
      intro i
      rw [Nat.one_le_iff_ne_zero, card_ne_zero]
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      have h1 := hcl i
      rw [sum_eq_zero fun A hA ↦ not_not.1 (h hA)] at h1
      exact absurd h1 (by decide)
    -- each clause has exactly one chosen set
    have hcl2 : ∀ i, #{A | e (.inr ⟨i, A⟩) ≠ 0} = 1 := by
      rw [hammingNorm_eq] at hw
      have hv : Fintype.card V ≤ ∑ v, #{b | e (.inl (v, b)) ≠ 0} := by
        calc Fintype.card V = ∑ _v : V, 1 := by simp
          _ ≤ _ := sum_le_sum fun v _ ↦ hvar1 v
      have hc : ∑ i, #{A | e (.inr ⟨i, A⟩) ≠ 0} = ∑ _i : ι, 1 := by
        refine le_antisymm ?_ (sum_le_sum fun i _ ↦ hcl1 i)
        rw [sum_const, card_univ, smul_eq_mul, mul_one]
        omega
      intro i
      exact ((sum_eq_sum_iff_of_le fun i _ ↦ hcl1 i).1 hc.symm i (mem_univ i)).symm
    refine ⟨fun v ↦ decide (e (.inl (v, true)) = 1), fun i ↦ ?_⟩
    obtain ⟨A, hA⟩ := card_eq_one.1 (hcl2 i)
    have hA' : ∀ B, e (.inr ⟨i, B⟩) ≠ 0 ↔ B = A := fun B ↦ by
      have : B ∈ ({B | e (.inr ⟨i, B⟩) ≠ 0} : Finset _) ↔ B ∈ ({A} : Finset _) := by rw [hA]
      simpa using this
    obtain ⟨k, hk⟩ := A.property
    have hrow : (checkMatrix lit).mulVec e (.inr (.inr ⟨i, k⟩)) = 0 := by rw [he, target]
    rw [mulVec_literal, sum_eq_single A (fun B _ hB ↦ by
      rw [not_not.1 fun h ↦ hB ((hA' B).1 h), ite_self]) (fun h ↦ absurd (mem_univ A) h),
      ite_eq_left hk, F2_eq_one ((hA' A).2 rfl)] at hrow
    have hx : e (.inl (lit i k)) = 1 := by
      rcases F2.eq_zero_or_eq_one (e (.inl (lit i k))) with h | h
      · rw [h] at hrow
        exact absurd hrow (by decide)
      · exact h
    refine ⟨k, ?_⟩
    have hsum := hvar (lit i k).1
    clear hrow he
    generalize lit i k = ℓ at hx hsum ⊢
    obtain ⟨x, b⟩ := ℓ
    cases b with
    | true => simp [hx]
    | false =>
      rw [hx] at hsum
      have h0 : e (.inl (x, true)) = 0 := by simpa using hsum
      simp [h0]
  · rintro ⟨a, ha⟩
    -- the set of true literals of each clause
    let T (i : ι) : {A : Finset (σ i) // A.Nonempty} :=
      ⟨univ.filter fun k ↦ a (lit i k).1 = (lit i k).2,
        (ha i).imp fun k hk ↦ mem_filter.2 ⟨mem_univ k, hk⟩⟩
    let e : Qubit V σ → F2 := Sum.elim (fun ℓ ↦ if a ℓ.1 = ℓ.2 then 1 else 0)
      fun p ↦ if p.2 = T p.1 then 1 else 0
    refine ⟨e, ?_, ?_⟩
    · funext r
      rcases r with v | i | ⟨i, k⟩
      · rw [mulVec_var, target]
        cases h : a v <;> simp [e, h]
      · rw [mulVec_clause, target]
        change ∑ A, (if A = T i then (1 : F2) else 0) = 1
        rw [sum_ite_eq', ite_eq_left (mem_univ _)]
      · rw [mulVec_literal, target, sum_eq_single (T i) (fun B _ hB ↦ by simp [e, hB])
          (fun h ↦ absurd (mem_univ _) h)]
        by_cases h : a (lit i k).1 = (lit i k).2
        · simp [e, T, h, F2.add_self]
        · simp [e, T, h]
    · rw [hammingNorm_eq]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ v, #{b | e (.inl (v, b)) ≠ 0} ≤ ∑ _v : V, 1 := by
              refine sum_le_sum fun v _ ↦ card_le_one.2 fun b hb c hc ↦ ?_
              have h1 : a v = b := by
                by_contra h
                exact (mem_filter.1 hb).2 (by simp [e, h])
              have h2 : a v = c := by
                by_contra h
                exact (mem_filter.1 hc).2 (by simp [e, h])
              exact h1.symm.trans h2
          _ = Fintype.card V := by simp
      · calc ∑ i, #{A | e (.inr ⟨i, A⟩) ≠ 0} ≤ ∑ _i : ι, 1 := by
              refine sum_le_sum fun i _ ↦ card_le_one.2 fun B hB D hD ↦ ?_
              have h1 : B = T i := by
                by_contra h
                exact (mem_filter.1 hB).2 (by simp [e, h])
              have h2 : D = T i := by
                by_contra h
                exact (mem_filter.1 hD).2 (by simp [e, h])
              exact h1.trans h2.symm
          _ = Fintype.card ι := by simp

end

/-! ### Stabilizer codes -/

section

variable {ρ ν : Type*} [Fintype ν]

/-- The stabilizer generators of a binary matrix: for every row the product of `Z` over its
support. -/
def generators (H : Matrix ρ ν F2) (c : ρ) : Pauli ν := GenPauli.ofZ (H c)

/-- Products of `Z` operators generate a stabilizer. -/
theorem exists_stabCode (H : Matrix ρ ν F2) :
    ∃ S : StabCode ν, S.IsGeneratedBy (generators H) := by
  have h : (-1 : Pauli ν) ∉ Subgroup.closure (Set.range (generators H)) := by
    intro h
    have hle : Subgroup.closure (Set.range (generators H)) ≤
        { carrier := Set.range (GenPauli.ofZ : (ν → F2) → Pauli ν)
          one_mem' := ⟨0, GenPauli.ofZ_zero⟩
          mul_mem' := by
            rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩
            exact ⟨b + b', GenPauli.ofZ_add b b'⟩
          inv_mem' := by
            rintro _ ⟨b, rfl⟩
            exact ⟨-b, (GenPauli.ofZ_inv b).symm⟩ } := by
      rw [Subgroup.closure_le]
      rintro _ ⟨c, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hle h
    have hphase := congrArg GenPauli.phase hb
    rw [GenPauli.ofZ_phase, GenPauli.neg_one_eq_scalar] at hphase
    exact absurd hphase (show (0 : ZMod 4) ≠ 2 by decide)
  exact ⟨StabCode.ofChecks _ h, StabCode.ofChecks_isGeneratedBy _ h⟩

/-- The syndrome of a Pauli operator for the generators of a binary matrix is the classical
syndrome of its `X` part. -/
theorem syndrome_generators (H : Matrix ρ ν F2) (P : Pauli ν) :
    Pauli.syndrome (generators H) P = H.mulVec P.x := by
  funext c
  rw [Pauli.syndrome_apply, generators, GenPauli.toSymp_ofZ, GenPauli.toSymp, Symp.form_mk,
    zero_dotProduct, sub_zero]
  rfl

/-- **Classical syndrome decoding is a special case of syndrome decoding of stabilizer codes**: the
generators of a binary matrix `H` have a Pauli error of weight at most `w` with a given syndrome
exactly when `H` has a classical error of weight at most `w` with this syndrome. -/
theorem exists_pauli_iff {H : Matrix ρ ν F2} {s : ρ → F2} {w : ℕ} :
    (∃ P : Pauli ν, Pauli.syndrome (generators H) P = s ∧ P.weight ≤ w) ↔
      HasLightError H s w := by
  constructor
  · rintro ⟨P, hP, hw⟩
    refine ⟨P.x, by rw [← syndrome_generators, hP], le_trans (card_le_card ?_) hw⟩
    intro i hi
    exact GenPauli.mem_support.2 (Or.inl (mem_filter.1 hi).2)
  · rintro ⟨e, he, hw⟩
    exact ⟨GenPauli.ofX e, by rw [syndrome_generators, GenPauli.ofX_x, he],
      (GenPauli.weight_ofX e).trans_le hw⟩

end

/-! ### Formulas in conjunctive normal form -/

variable {V : Type*} [DecidableEq V]

/-- The literals of the clauses of a CNF, over the variables that occur in it. -/
def literals (F : Finset (Finset (V × Bool))) (C : F) (ℓ : C.val) : vars F × Bool :=
  (⟨ℓ.val.1, mem_biUnion.2 ⟨C, C.property, mem_image_of_mem _ ℓ.property⟩⟩, ℓ.val.2)

/-- The instance of the CNF `F` has an error of weight at most `|vars F| + |F|` with the prescribed
syndrome exactly when `F` is satisfiable. -/
theorem hasLightError_cnf_iff {F : Finset (Finset (V × Bool))} :
    HasLightError (checkMatrix (literals F)) target (#(vars F) + #F) ↔ ∃ a, SatF a F := by
  have h := hasLightError_iff (lit := literals F)
  rw [Fintype.card_coe, Fintype.card_coe] at h
  rw [h]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun x ↦ if h : x ∈ vars F then a ⟨x, h⟩ else false, fun C hC ↦ ?_⟩
    obtain ⟨ℓ, hℓ⟩ := ha ⟨C, hC⟩
    refine ⟨ℓ.val, ℓ.property, ?_⟩
    exact (dite_eq_left (literals F ⟨C, hC⟩ ℓ).1.property).trans hℓ
  · rintro ⟨a, ha⟩
    refine ⟨fun v ↦ a v.val, fun C ↦ ?_⟩
    obtain ⟨ℓ, hℓ, h⟩ := ha C.val C.property
    exact ⟨⟨ℓ, hℓ⟩, h⟩

/-! ### The size of the instance -/

variable {F : Finset (Finset (V × Bool))}

/-- A CNF with clauses of at most three literals gives an instance on at most
`2 |vars F| + 7 |F|` qubits. -/
theorem card_qubit_le (h3 : ∀ C ∈ F, #C ≤ 3) :
    Fintype.card (Qubit (vars F) fun C : F ↦ C.val) ≤ 2 * #(vars F) + 7 * #F := by
  have h : ∑ C : F, Fintype.card {A : Finset C.val // A.Nonempty} ≤ 7 * #F := by
    calc ∑ C : F, Fintype.card {A : Finset C.val // A.Nonempty} ≤ ∑ _C : F, 7 := by
          refine sum_le_sum fun C _ ↦ ?_
          have h1 := Fintype.card_subtype_lt (p := Finset.Nonempty) (x := (∅ : Finset C.val))
            not_nonempty_empty
          rw [Fintype.card_finset, Fintype.card_coe] at h1
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (h3 C.val C.property)
          omega
      _ = 7 * #F := by simp [mul_comm]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_sigma]
  omega

/-- A CNF with clauses of at most three literals gives an instance with at most
`|vars F| + 4 |F|` checks. -/
theorem card_check_le (h3 : ∀ C ∈ F, #C ≤ 3) :
    Fintype.card (Check (vars F) fun C : F ↦ C.val) ≤ #(vars F) + 4 * #F := by
  have h : ∑ C : F, #C.val ≤ 3 * #F := by
    calc ∑ C : F, #C.val ≤ ∑ _C : F, 3 := sum_le_sum fun C _ ↦ h3 C.val C.property
      _ = 3 * #F := by simp [mul_comm]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma]
  omega

/-- A CNF with clauses of at most three literals has at most `3 |F|` variables. -/
theorem card_vars_le (h3 : ∀ C ∈ F, #C ≤ 3) : #(vars F) ≤ 3 * #F := by
  calc #(vars F) ≤ ∑ C ∈ F, #(C.image Prod.fst) := card_biUnion_le
    _ ≤ ∑ _C ∈ F, 3 := sum_le_sum fun C hC ↦ card_image_le.trans (h3 C hC)
    _ = 3 * #F := by simp [mul_comm]

/-! ### Propositional formulas -/

/-- **Satisfiability of propositional formulas reduces to syndrome decoding.** The stabilizer code
of the Tseitin CNF of the formula `φ` has a Pauli error with the prescribed syndrome and weight at
most the number of the variables and the clauses exactly when `φ` is satisfiable (Gottesman,
Section 2.6). -/
theorem exists_pauli_iff_satisfiable (φ : Tseitin.Form V) :
    (∃ P : Pauli (Qubit (vars (Tseitin.cnf φ)) fun C : Tseitin.cnf φ ↦ C.val),
        Pauli.syndrome (generators (checkMatrix (literals (Tseitin.cnf φ)))) P = target ∧
          P.weight ≤ #(vars (Tseitin.cnf φ)) + #(Tseitin.cnf φ)) ↔
      ∃ a : V → Bool, Tseitin.eval a φ = true :=
  (exists_pauli_iff.trans hasLightError_cnf_iff).trans (Tseitin.equisat φ)

private theorem card_clause_cnf_le (φ : Tseitin.Form V) : ∀ C ∈ Tseitin.cnf φ, #C ≤ 3 := by
  intro C hC
  rcases mem_insert.1 hC with rfl | hC
  · simp
  · exact Tseitin.card_clause_le φ C hC

private theorem card_cnf_le (φ : Tseitin.Form V) :
    #(Tseitin.cnf φ) ≤ 3 * Tseitin.size φ + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (Tseitin.card_defs_le φ))

/-- The instance of a formula with `g` gates has at most `13 (3 g + 1)` qubits. -/
theorem card_qubit_cnf_le (φ : Tseitin.Form V) :
    Fintype.card (Qubit (vars (Tseitin.cnf φ)) fun C : Tseitin.cnf φ ↦ C.val) ≤
      13 * (3 * Tseitin.size φ + 1) := by
  have h1 := card_qubit_le (card_clause_cnf_le φ)
  have h2 := card_vars_le (card_clause_cnf_le φ)
  have h3 := card_cnf_le φ
  omega

/-- The instance of a formula with `g` gates has at most `7 (3 g + 1)` checks. -/
theorem card_check_cnf_le (φ : Tseitin.Form V) :
    Fintype.card (Check (vars (Tseitin.cnf φ)) fun C : Tseitin.cnf φ ↦ C.val) ≤
      7 * (3 * Tseitin.size φ + 1) := by
  have h1 := card_check_le (card_clause_cnf_le φ)
  have h2 := card_vars_le (card_clause_cnf_le φ)
  have h3 := card_cnf_le φ
  omega

end SyndromeDecoding
