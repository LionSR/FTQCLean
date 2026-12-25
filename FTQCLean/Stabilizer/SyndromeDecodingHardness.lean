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
satisfiability of propositional formulas to it, first for binary matrices (the decoding problem of
a classical linear code) and then for stabilizer codes all of whose generators are products of `Z`
operators.

For a CNF `F` with clauses of at most three literals the instance has

* a qubit for every literal `(x, b)`, `x` a variable of `F`, and a qubit for every pair `(C, A)` of
  a clause `C` and a nonempty set `A` of its literals (*the literals of `C` that are true are those
  of `A`*): at most `2 |vars F| + 7 |F|` qubits;
* a check for every variable `x`, with syndrome `1`, on the qubits `(x, true)` and `(x, false)`;
  a check for every clause `C`, with syndrome `1`, on the qubits `(C, A)`; and a check for every
  literal `ℓ` of a clause `C`, with syndrome `0`, on the qubit `ℓ` and the qubits `(C, A)` with
  `ℓ ∈ A`: at most `|vars F| + 4 |F|` checks;
* the weight bound `|vars F| + |F|`.

An error with this syndrome meets each of the `|vars F| + |F|` disjoint supports of the first two
kinds of checks, so if its weight is at most the bound it chooses exactly one set `A` for each
clause, and the third kind of checks says that `A` is the set of true literals of `C`. With the
Tseitin transformation every propositional formula `φ` becomes an instance whose size is linear in
the size of `φ` and which has a solution exactly when `φ` is satisfiable.

**Scope.** What is proved is the reduction with its size bounds. The library has no class `NP`; the
statement that syndrome decoding is NP-hard follows from the reduction and the theorem of Cook and
Levin that satisfiability is NP-complete, which is not formalized here. The problem considered asks
for an error of small weight. Decoding up to multiplication by the stabilizer is a different problem
for degenerate codes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.6 (the syndrome decoding problem is NP-hard, also for classical codes); E. R. Berlekamp,
R. J. McEliece, H. C. A. van Tilborg, *On the inherent intractability of certain coding problems*,
IEEE Trans. Inf. Theory 24 (1978).

## Main definitions

* `SyndromeDecoding.HasLightError`: the classical decoding problem.
* `SyndromeDecoding.Qubit`, `SyndromeDecoding.Check`, `SyndromeDecoding.checkMatrix`,
  `SyndromeDecoding.target`, `SyndromeDecoding.bound`: the instance of a CNF.
* `SyndromeDecoding.generators`: the stabilizer generators of the instance.

## Main statements

* `SyndromeDecoding.hasLightError_iff`: the classical instance is solvable exactly when the CNF is
  satisfiable.
* `SyndromeDecoding.exists_pauli_iff`: the same for the stabilizer code.
* `SyndromeDecoding.exists_stabCode`: the generators of the instance generate a stabilizer.
* `SyndromeDecoding.exists_pauli_iff_satisfiable`, `SyndromeDecoding.card_qubit_cnf_le`,
  `SyndromeDecoding.card_check_cnf_le`: propositional formulas.
-/

open Finset Resolution

namespace SyndromeDecoding

/-- The decoding problem for a binary matrix `H`: some error of weight at most `w` has the
syndrome `s`. -/
def HasLightError {ρ ν : Type*} [Fintype ν] [DecidableEq ν] (H : Matrix ρ ν F2) (s : ρ → F2)
    (w : ℕ) : Prop :=
  ∃ e : ν → F2, H.mulVec e = s ∧ hammingNorm e ≤ w

variable {V : Type*} [DecidableEq V] (F : Finset (Finset (V × Bool)))

/-- The qubits of the instance of a CNF: one for each literal of a variable, and one for each
nonempty set of literals of each clause. -/
abbrev Qubit : Type _ := (vars F × Bool) ⊕ (Σ C : F, (C.val.powerset.erase ∅ : Finset _))

/-- The checks of the instance of a CNF: one for each variable, one for each clause, and one for
each literal of each clause. -/
abbrev Check : Type _ := vars F ⊕ F ⊕ (Σ C : F, C.val)

/-- The parity checks of the instance of a CNF. -/
def checkMatrix : Matrix (Check F) (Qubit F) F2
  | .inl v, .inl ℓ => if ℓ.1 = v then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl C), .inr p => if p.1 = C then 1 else 0
  | .inr (.inr q), .inl ℓ => if (ℓ.1.val, ℓ.2) = q.2.val then 1 else 0
  | .inr (.inr q), .inr p => if p.1 = q.1 ∧ q.2.val ∈ p.2.val then 1 else 0

/-- The syndrome of the instance of a CNF. -/
def target : Check F → F2
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

/-- The weight bound of the instance of a CNF. -/
def bound : ℕ := #(vars F) + #F

variable {F}

private theorem mem_vars {C : Finset (V × Bool)} (hC : C ∈ F) {ℓ : V × Bool} (hℓ : ℓ ∈ C) :
    ℓ.1 ∈ vars F :=
  mem_biUnion.2 ⟨C, hC, mem_image_of_mem _ hℓ⟩

private theorem mulVec_var (e : Qubit F → F2) (v : vars F) :
    (checkMatrix F).mulVec e (.inl v) = e (.inl (v, true)) + e (.inl (v, false)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [checkMatrix, zero_mul, sum_const_zero, add_zero, Fintype.sum_bool]
  rw [sum_eq_single v (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (mem_univ v) h)]
  simp

private theorem mulVec_clause (e : Qubit F → F2) (C : F) :
    (checkMatrix F).mulVec e (.inr (.inl C)) = ∑ A, e (.inr ⟨C, A⟩) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [checkMatrix, zero_mul, sum_const_zero, zero_add]
  rw [sum_eq_single C (fun D _ hD ↦ by simp [hD]) (fun h ↦ absurd (mem_univ C) h)]
  simp

private theorem mulVec_literal (e : Qubit F → F2) (C : F) (ℓ : C.val) :
    (checkMatrix F).mulVec e (.inr (.inr ⟨C, ℓ⟩)) =
      e (.inl (⟨ℓ.val.1, mem_vars C.property ℓ.property⟩, ℓ.val.2)) +
        ∑ A, if ℓ.val ∈ A.val then e (.inr ⟨C, A⟩) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · rw [sum_eq_single (⟨ℓ.val.1, mem_vars C.property ℓ.property⟩, ℓ.val.2)]
    · simp [checkMatrix]
    · rintro ⟨u, b⟩ - hne
      have : (u.val, b) ≠ ℓ.val := by
        intro h
        have h1 : u.val = ℓ.val.1 := congrArg Prod.fst h
        have h2 : b = ℓ.val.2 := congrArg Prod.snd h
        exact hne (Prod.ext (Subtype.ext h1) h2)
      simp [checkMatrix, this]
    · exact fun h ↦ absurd (mem_univ _) h
  · rw [sum_eq_single C (fun D _ hD ↦ by simp [checkMatrix, hD])
      (fun h ↦ absurd (mem_univ C) h)]
    simp [checkMatrix]

private theorem hammingNorm_eq (e : Qubit F → F2) :
    hammingNorm e = ∑ v : vars F, #{b | e (.inl (v, b)) ≠ 0} +
      ∑ C : F, #{A | e (.inr ⟨C, A⟩) ≠ 0} := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma]

private theorem F2_eq_one {x : F2} (h : x ≠ 0) : x = 1 := (F2.eq_zero_or_eq_one x).resolve_left h

/-- **Satisfiability reduces to classical syndrome decoding.** The instance of the CNF `F` has an
error of weight at most `|vars F| + |F|` with the prescribed syndrome exactly when `F` is
satisfiable. -/
theorem hasLightError_iff :
    HasLightError (checkMatrix F) (target F) (bound F) ↔ ∃ a : V → Bool, SatF a F := by
  classical
  constructor
  · rintro ⟨e, he, hw⟩
    have hvar : ∀ v : vars F, e (.inl (v, true)) + e (.inl (v, false)) = 1 := fun v ↦ by
      rw [← mulVec_var, he, target]
    have hcl : ∀ C : F, ∑ A, e (.inr ⟨C, A⟩) = 1 := fun C ↦ by rw [← mulVec_clause, he, target]
    have hvar1 : ∀ v : vars F, 1 ≤ #{b | e (.inl (v, b)) ≠ 0} := by
      intro v
      rw [Nat.one_le_iff_ne_zero, card_ne_zero]
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      have h1 := hvar v
      rw [not_not.1 (h (mem_univ true)), not_not.1 (h (mem_univ false))] at h1
      exact absurd h1 (by decide)
    have hcl1 : ∀ C : F, 1 ≤ #{A | e (.inr ⟨C, A⟩) ≠ 0} := by
      intro C
      rw [Nat.one_le_iff_ne_zero, card_ne_zero]
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      have h1 := hcl C
      rw [sum_eq_zero fun A hA ↦ not_not.1 (h hA)] at h1
      exact absurd h1 (by decide)
    -- each clause has exactly one chosen set
    have hcl2 : ∀ C : F, #{A | e (.inr ⟨C, A⟩) ≠ 0} = 1 := by
      rw [hammingNorm_eq, bound] at hw
      have hv : #(vars F) ≤ ∑ v : vars F, #{b | e (.inl (v, b)) ≠ 0} := by
        calc #(vars F) = ∑ _v : vars F, 1 := by simp
          _ ≤ _ := sum_le_sum fun v _ ↦ hvar1 v
      have hc : ∑ C : F, #{A | e (.inr ⟨C, A⟩) ≠ 0} = ∑ _C : F, 1 := by
        refine le_antisymm ?_ (sum_le_sum fun C _ ↦ hcl1 C)
        rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
        omega
      intro C
      exact ((sum_eq_sum_iff_of_le fun C _ ↦ hcl1 C).1 hc.symm C (mem_univ C)).symm
    refine ⟨fun x ↦ if h : x ∈ vars F then decide (e (.inl (⟨x, h⟩, true)) = 1) else false,
      fun C hC ↦ ?_⟩
    obtain ⟨A, hA⟩ := card_eq_one.1 (hcl2 ⟨C, hC⟩)
    have hA' : ∀ B, e (.inr ⟨⟨C, hC⟩, B⟩) ≠ 0 ↔ B = A := fun B ↦ by
      have : B ∈ ({B | e (.inr ⟨⟨C, hC⟩, B⟩) ≠ 0} : Finset _) ↔ B ∈ ({A} : Finset _) := by rw [hA]
      simpa using this
    obtain ⟨hne, hsub⟩ := mem_erase.1 A.property
    obtain ⟨ℓ, hℓ⟩ := ne_empty_iff_nonempty.1 hne
    have hℓC : ℓ ∈ C := mem_powerset.1 hsub hℓ
    have hrow : (checkMatrix F).mulVec e (.inr (.inr ⟨⟨C, hC⟩, ⟨ℓ, hℓC⟩⟩)) = 0 := by
      rw [he, target]
    rw [mulVec_literal, sum_eq_single A] at hrow
    · rw [ite_eq_left hℓ, F2_eq_one ((hA' A).2 rfl)] at hrow
      have hx : e (.inl (⟨ℓ.1, mem_vars hC hℓC⟩, ℓ.2)) = 1 := by
        rcases F2.eq_zero_or_eq_one (e (.inl (⟨ℓ.1, mem_vars hC hℓC⟩, ℓ.2))) with h | h
        · rw [h] at hrow
          exact absurd hrow (by decide)
        · exact h
      refine ⟨ℓ, hℓC, ?_⟩
      have hsum := hvar ⟨ℓ.1, mem_vars hC hℓC⟩
      obtain ⟨x, b⟩ := ℓ
      cases b with
      | true => simp [mem_vars hC hℓC, hx]
      | false =>
        rw [hx] at hsum
        have h0 : e (.inl (⟨x, mem_vars hC hℓC⟩, true)) = 0 := by
          simpa using hsum
        simp [mem_vars hC hℓC, h0]
    · intro B _ hB
      have : e (.inr ⟨⟨C, hC⟩, B⟩) = 0 := by
        by_contra h
        exact hB ((hA' B).1 h)
      simp [this]
    · exact fun h ↦ absurd (mem_univ A) h
  · rintro ⟨a, ha⟩
    -- the set of true literals of each clause
    have hT : ∀ C : F, C.val.filter (fun ℓ ↦ a ℓ.1 = ℓ.2) ∈ C.val.powerset.erase ∅ := by
      intro C
      obtain ⟨ℓ, hℓ, hval⟩ := ha C.val C.property
      exact mem_erase.2 ⟨ne_empty_iff_nonempty.2 ⟨ℓ, mem_filter.2 ⟨hℓ, hval⟩⟩,
        mem_powerset.2 (filter_subset _ _)⟩
    let e : Qubit F → F2 := Sum.elim (fun ℓ ↦ if a ℓ.1.val = ℓ.2 then 1 else 0)
      fun p ↦ if p.2 = ⟨_, hT p.1⟩ then 1 else 0
    refine ⟨e, ?_, ?_⟩
    · funext r
      rcases r with v | C | ⟨C, ℓ⟩
      · rw [mulVec_var, target]
        cases h : a v.val <;> simp [e, h]
      · rw [mulVec_clause, target]
        change ∑ A, (if A = (⟨_, hT C⟩ : (C.val.powerset.erase ∅ : Finset _)) then (1 : F2)
          else 0) = 1
        rw [sum_ite_eq', ite_eq_left (mem_univ _)]
      · rw [mulVec_literal, target, sum_eq_single ⟨_, hT C⟩]
        · by_cases h : a ℓ.val.1 = ℓ.val.2
          · simp [e, h, F2.add_self]
          · simp [e, h]
        · intro B _ hB
          simp [e, hB]
        · exact fun h ↦ absurd (mem_univ _) h
    · rw [hammingNorm_eq, bound]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ v : vars F, #{b | e (.inl (v, b)) ≠ 0} ≤ ∑ _v : vars F, 1 := by
              refine sum_le_sum fun v _ ↦ card_le_one.2 fun b hb c hc ↦ ?_
              have h1 : a v.val = b := by
                by_contra h
                exact (mem_filter.1 hb).2 (by simp [e, h])
              have h2 : a v.val = c := by
                by_contra h
                exact (mem_filter.1 hc).2 (by simp [e, h])
              exact h1.symm.trans h2
          _ = #(vars F) := by simp
      · calc ∑ C : F, #{A | e (.inr ⟨C, A⟩) ≠ 0} ≤ ∑ _C : F, 1 := by
              refine sum_le_sum fun C _ ↦ card_le_one.2 fun B hB D hD ↦ ?_
              have h1 : B = ⟨_, hT C⟩ := by
                by_contra h
                exact (mem_filter.1 hB).2 (by simp [e, h])
              have h2 : D = ⟨_, hT C⟩ := by
                by_contra h
                exact (mem_filter.1 hD).2 (by simp [e, h])
              exact h1.trans h2.symm
          _ = #F := by simp

/-! ### Stabilizer codes -/

variable (F)

/-- The stabilizer generators of the instance of a CNF: for every check the product of `Z` over its
qubits. -/
def generators (c : Check F) : Pauli (Qubit F) := GenPauli.ofZ (checkMatrix F c)

/-- The generators of the instance of a CNF generate a stabilizer. -/
theorem exists_stabCode : ∃ S : StabCode (Qubit F), S.IsGeneratedBy (generators F) := by
  have h : (-1 : Pauli (Qubit F)) ∉ Subgroup.closure (Set.range (generators F)) := by
    intro h
    have hle : Subgroup.closure (Set.range (generators F)) ≤
        { carrier := Set.range (GenPauli.ofZ : (Qubit F → F2) → Pauli (Qubit F))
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

variable {F}

/-- The syndrome of a Pauli operator for the generators of the instance is the classical syndrome
of its `X` part. -/
theorem syndrome_generators (P : Pauli (Qubit F)) :
    Pauli.syndrome (generators F) P = (checkMatrix F).mulVec P.x := by
  funext c
  rw [Pauli.syndrome_apply, generators, GenPauli.toSymp_ofZ, GenPauli.toSymp, Symp.form_mk,
    zero_dotProduct, sub_zero]
  rfl

/-- **Satisfiability reduces to syndrome decoding of stabilizer codes.** The stabilizer generators
of the instance of the CNF `F` have a Pauli error of weight at most `|vars F| + |F|` with the
prescribed syndrome exactly when `F` is satisfiable. -/
theorem exists_pauli_iff :
    (∃ P : Pauli (Qubit F), Pauli.syndrome (generators F) P = target F ∧ P.weight ≤ bound F) ↔
      ∃ a : V → Bool, SatF a F := by
  rw [← hasLightError_iff]
  constructor
  · rintro ⟨P, hP, hw⟩
    refine ⟨P.x, by rw [← syndrome_generators, hP], le_trans (card_le_card ?_) hw⟩
    intro i hi
    exact GenPauli.mem_support.2 (Or.inl (mem_filter.1 hi).2)
  · rintro ⟨e, he, hw⟩
    refine ⟨GenPauli.ofX e, by rw [syndrome_generators, GenPauli.ofX_x, he],
      le_trans (card_le_card ?_) hw⟩
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases GenPauli.mem_support.1 hi with h | h
    · exact h
    · exact absurd rfl h

/-! ### The size of the instance -/

/-- A CNF with clauses of at most three literals gives an instance on at most
`2 |vars F| + 7 |F|` qubits. -/
theorem card_qubit_le (h3 : ∀ C ∈ F, #C ≤ 3) :
    Fintype.card (Qubit F) ≤ 2 * #(vars F) + 7 * #F := by
  have h : ∑ C : F, #(C.val.powerset.erase ∅) ≤ 7 * #F := by
    calc ∑ C : F, #(C.val.powerset.erase ∅) ≤ ∑ _C : F, 7 := by
          refine sum_le_sum fun C _ ↦ ?_
          rw [card_erase_of_mem (empty_mem_powerset _), card_powerset]
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (h3 C.val C.property)
          omega
      _ = 7 * #F := by simp [mul_comm]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_sigma]
  omega

/-- A CNF with clauses of at most three literals gives an instance with at most
`|vars F| + 4 |F|` checks. -/
theorem card_check_le (h3 : ∀ C ∈ F, #C ≤ 3) :
    Fintype.card (Check F) ≤ #(vars F) + 4 * #F := by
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
most the bound exactly when `φ` is satisfiable (Gottesman, Section 2.6). -/
theorem exists_pauli_iff_satisfiable (φ : Tseitin.Form V) :
    (∃ P : Pauli (Qubit (Tseitin.cnf φ)),
        Pauli.syndrome (generators (Tseitin.cnf φ)) P = target (Tseitin.cnf φ) ∧
          P.weight ≤ bound (Tseitin.cnf φ)) ↔
      ∃ a : V → Bool, Tseitin.eval a φ = true :=
  exists_pauli_iff.trans (Tseitin.equisat φ)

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
    Fintype.card (Qubit (Tseitin.cnf φ)) ≤ 13 * (3 * Tseitin.size φ + 1) := by
  have h1 := card_qubit_le (card_clause_cnf_le φ)
  have h2 := card_vars_le (card_clause_cnf_le φ)
  have h3 := card_cnf_le φ
  omega

/-- The instance of a formula with `g` gates has at most `7 (3 g + 1)` checks. -/
theorem card_check_cnf_le (φ : Tseitin.Form V) :
    Fintype.card (Check (Tseitin.cnf φ)) ≤ 7 * (3 * Tseitin.size φ + 1) := by
  have h1 := card_check_le (card_clause_cnf_le φ)
  have h2 := card_vars_le (card_clause_cnf_le φ)
  have h3 := card_cnf_le φ
  omega

end SyndromeDecoding
