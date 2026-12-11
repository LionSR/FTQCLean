/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Patel-Markov-Hayes: CNOT circuits with `O(n^2 / log n)` gates

A circuit of controlled-NOT gates on `n` qubits acts on the computational basis by an invertible
`n × n` matrix over `F2`, and the controlled-NOT with control `c` and target `t` acts by the
transvection `1 + E_{tc}`: it adds the row `c` to the row `t`. Gaussian elimination writes
every invertible matrix as a product of at most `n^2` such transvections. This file proves the
bound of Patel, Markov and Hayes: `O(n^2 / log n)` transvections suffice.

The algorithm processes the columns in sections of `m ≈ (log₂ n) / 2` columns. Before the
columns of a section are eliminated, every row below the section whose sub-row on the section
repeats the sub-row of an earlier row is cleared by adding that earlier row (at most `n`
additions). Afterwards at most `2^m` rows have a nonzero sub-row on the section, so the
elimination of each of the `m` columns of the section costs at most `1 + m + 2^m` additions
instead of up to `n`. Over the `⌈n / m⌉` sections this reduces the matrix to upper
unitriangular form with `(n / m + 1) (n + m (1 + m + 2^m))` additions. The transposed upper
unitriangular matrix is lower unitriangular, and the same procedure, applied to it, never leaves
lower unitriangular form (every row addition it performs adds a row to a later row), so it ends at
the identity. Transposing back gives the full bound
`2 (n / m + 1) (n + m (1 + m + 2^m))`, which is at most `60 n^2 / log₂ n` for the choice
`m = max 1 (⌊log₂ n⌋ / 2)`.

The book mentions the bound at the end of Section 6.3 ("an arbitrary element of the Clifford
group [can] be written as a product of `O(n^2 / log n)` generators"); the decomposition of
Clifford operations into a constant number of layers, which transfers the bound to the Clifford
group, is in `FTQCLean.Clifford.LayeredSynthesis`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), end of
Section 6.3 (p. 104); K. N. Patel, I. L. Markov, J. P. Hayes, *Optimal synthesis of linear
reversible circuits*, Quantum Inf. Comput. 8 (2008), Algorithm 1.

## Main definitions

* `BinaryMatrix.IsCNOTProduct N A`: `A` is a product of at most `N` transvections
  `1 + E_{ij}` (`i ≠ j`) over `F2`, the matrix of a circuit of at most `N` CNOT gates.
* `BinaryMatrix.rowAdd T s A`: the simultaneous addition of the row `s r` to the row `r`, for
  every `r ∈ T`.
* `BinaryMatrix.sectionSize n`, `BinaryMatrix.cnotBound n`: the section size and the gate bound
  of the Patel-Markov-Hayes algorithm.

## Main statements

* `BinaryMatrix.IsCNOTProduct.inv`, `BinaryMatrix.IsCNOTProduct.transpose`: CNOT circuits can be
  reversed and their controls and targets exchanged at no cost.
* `BinaryMatrix.exists_rowAdd`: simultaneous row additions whose sources are not targets cost
  one transvection each.
* `BinaryMatrix.isCNOTProduct_of_det_ne_zero`: for every section size `m ≥ 1`, an invertible
  `n × n` matrix over `F2` is a product of `2 (n / m + 1) (n + m (1 + m + 2^m))` transvections.
* `BinaryMatrix.isCNOTProduct_cnotBound`, `BinaryMatrix.cnotBound_mul_log_le`: every invertible
  `n × n` matrix over `F2` is a product of at most `cnotBound n` transvections, and
  `cnotBound n · log₂ n ≤ 60 n^2`.
-/

open Matrix Finset

namespace BinaryMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Products of transvections -/

/-- `A` is a product of at most `N` transvections `1 + E_{ij}` with `i ≠ j` over `F2`. Left
multiplication by `1 + E_{ij}` adds the row `j` to the row `i`; it is the action of the
controlled-NOT with control `j` and target `i` on the computational basis, so `A` is the matrix
of a circuit of at most `N` CNOT gates. -/
def IsCNOTProduct (N : ℕ) (A : Matrix ι ι F2) : Prop :=
  ∃ l : List (ι × ι), l.length ≤ N ∧ (∀ p ∈ l, p.1 ≠ p.2) ∧
    (l.map fun p => transvection p.1 p.2 (1 : F2)).prod = A

/-- Over `F2` a transvection is an involution. -/
theorem transvection_mul_self {i j : ι} (h : i ≠ j) :
    transvection i j (1 : F2) * transvection i j 1 = 1 := by
  rw [transvection_mul_transvection_same _ _ h, CharTwo.add_self_eq_zero, transvection_zero]

omit [Fintype ι] in
/-- The transpose of a transvection is the transvection with the indices exchanged. -/
theorem transpose_transvection (i j : ι) (c : F2) :
    (transvection i j c)ᵀ = transvection j i c := by
  simp [transvection, transpose_single]

namespace IsCNOTProduct

theorem one : IsCNOTProduct 0 (1 : Matrix ι ι F2) := ⟨[], le_rfl, by simp, by simp⟩

theorem mono {N N' : ℕ} {A : Matrix ι ι F2} (h : IsCNOTProduct N A) (hN : N ≤ N') :
    IsCNOTProduct N' A := by
  obtain ⟨l, hl, hne, rfl⟩ := h
  exact ⟨l, hl.trans hN, hne, rfl⟩

theorem mul {N N' : ℕ} {A B : Matrix ι ι F2} (hA : IsCNOTProduct N A)
    (hB : IsCNOTProduct N' B) : IsCNOTProduct (N + N') (A * B) := by
  obtain ⟨l, hl, hne, rfl⟩ := hA
  obtain ⟨l', hl', hne', rfl⟩ := hB
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun p hp => ?_, by simp⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hne p hp
  · exact hne' p hp

theorem transvection {i j : ι} (h : i ≠ j) :
    IsCNOTProduct 1 (Matrix.transvection i j (1 : F2)) :=
  ⟨[(i, j)], le_rfl, by simpa using h, by simp⟩

/-- A product of transvections has determinant one. -/
theorem det_eq_one {N : ℕ} {A : Matrix ι ι F2} (h : IsCNOTProduct N A) : A.det = 1 := by
  obtain ⟨l, -, hne, rfl⟩ := h
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, det_mul,
      det_transvection_of_ne _ _ (hne p List.mem_cons_self),
      ih fun q hq => hne q (List.mem_cons_of_mem _ hq), one_mul]

/-- The inverse of a CNOT circuit is the reversed circuit. -/
theorem inv {N : ℕ} {A : Matrix ι ι F2} (h : IsCNOTProduct N A) : IsCNOTProduct N A⁻¹ := by
  obtain ⟨l, hl, hne, rfl⟩ := h
  refine mono ?_ hl
  clear hl
  induction l with
  | nil => simpa using one
  | cons p l ih =>
    have hp := hne p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, Matrix.mul_inv_rev,
      inv_eq_left_inv (transvection_mul_self hp), List.length_cons]
    exact (ih fun q hq => hne q (List.mem_cons_of_mem _ hq)).mul (transvection hp)

/-- The transpose of a CNOT circuit is the reversed circuit with controls and targets
exchanged. -/
theorem transpose {N : ℕ} {A : Matrix ι ι F2} (h : IsCNOTProduct N A) : IsCNOTProduct N Aᵀ := by
  obtain ⟨l, hl, hne, rfl⟩ := h
  refine mono ?_ hl
  clear hl
  induction l with
  | nil => simpa using one
  | cons p l ih =>
    have hp := hne p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, transpose_mul, transpose_transvection, List.length_cons]
    exact (ih fun q hq => hne q (List.mem_cons_of_mem _ hq)).mul (transvection hp.symm)

end IsCNOTProduct

/-! ### Simultaneous row additions -/

/-- Add, for every `r ∈ T`, the row `s r` to the row `r`. -/
def rowAdd (T : Finset ι) (s : ι → ι) (A : Matrix ι ι F2) : Matrix ι ι F2 :=
  Matrix.of fun r c => A r c + if r ∈ T then A (s r) c else 0

omit [Fintype ι] in
theorem rowAdd_apply (T : Finset ι) (s : ι → ι) (A : Matrix ι ι F2) (r c : ι) :
    rowAdd T s A r c = A r c + if r ∈ T then A (s r) c else 0 := rfl

/-- **Simultaneous row additions.** If no source row `s r` is itself a target, adding the rows
`s r` to the rows `r ∈ T` is left multiplication by a product of `|T|` transvections. -/
theorem exists_rowAdd (s : ι → ι) (T : Finset ι) (hT : ∀ r ∈ T, s r ≠ r ∧ s r ∉ T) :
    ∃ L : Matrix ι ι F2, IsCNOTProduct T.card L ∧ ∀ A, L * A = rowAdd T s A := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, IsCNOTProduct.one, fun A => by ext r c; simp [rowAdd]⟩
  | @insert t T ht ih =>
    obtain ⟨L, hL, hLA⟩ := ih fun r hr => ⟨(hT r (mem_insert_of_mem hr)).1,
      fun h => (hT r (mem_insert_of_mem hr)).2 (mem_insert_of_mem h)⟩
    have hst := hT t (mem_insert_self t T)
    have hsT : s t ∉ T := fun h => hst.2 (mem_insert_of_mem h)
    refine ⟨transvection t (s t) 1 * L, ?_, fun A => ?_⟩
    · rw [card_insert_of_notMem ht, add_comm]
      exact (IsCNOTProduct.transvection hst.1.symm).mul hL
    · rw [Matrix.mul_assoc, hLA]
      ext r c
      by_cases hr : r = t
      · subst hr
        simp [rowAdd, ht, hsT]
      · rw [transvection_mul_apply_of_ne _ _ _ _ hr]
        simp [rowAdd, hr]

/-! ### Triangular forms -/

section PMH

variable {n : ℕ}

/-- The columns `c < k` of `A` are in upper unitriangular form: `A c c = 1`, and `A r c = 0`
below the diagonal. -/
def IsUpperUnitriOn (k : ℕ) (A : Matrix (Fin n) (Fin n) F2) : Prop :=
  ∀ c : Fin n, c.val < k → A c c = 1 ∧ ∀ r, c < r → A r c = 0

/-- `A` is lower unitriangular. -/
def IsLowerUnitri (A : Matrix (Fin n) (Fin n) F2) : Prop :=
  ∀ r c : Fin n, r ≤ c → A r c = if r = c then 1 else 0

/-- Adding earlier rows to later rows preserves lower unitriangular form. -/
theorem IsLowerUnitri.rowAdd {A : Matrix (Fin n) (Fin n) F2} (hA : IsLowerUnitri A)
    {T : Finset (Fin n)} {s : Fin n → Fin n} (hs : ∀ r ∈ T, s r < r) :
    IsLowerUnitri (rowAdd T s A) := by
  intro r c hrc
  rw [rowAdd_apply, hA r c hrc]
  by_cases hr : r ∈ T
  · have hsc : s r < c := (hs r hr).trans_le hrc
    simp [hr, hA (s r) c hsc.le, hsc.ne]
  · simp [hr]

/-- A matrix that is both upper and lower unitriangular is the identity. -/
theorem eq_one_of_isUpperUnitriOn {A : Matrix (Fin n) (Fin n) F2} (hU : IsUpperUnitriOn n A)
    (hL : IsLowerUnitri A) : A = 1 := by
  ext r c
  rcases lt_or_ge c r with h | h
  · rw [(hU c c.isLt).2 r h, one_apply_ne (Fin.ne_of_gt h)]
  · rw [hL r c h, Matrix.one_apply]

/-- The transpose of an upper unitriangular matrix is lower unitriangular. -/
theorem IsUpperUnitriOn.isLowerUnitri_transpose {A : Matrix (Fin n) (Fin n) F2}
    (hU : IsUpperUnitriOn n A) : IsLowerUnitri Aᵀ := by
  intro r c hrc
  rw [transpose_apply]
  rcases hrc.lt_or_eq with h | rfl
  · simp [(hU r r.isLt).2 c h, h.ne]
  · simp [(hU r r.isLt).1]

/-- An invertible matrix whose first `c` columns are upper unitriangular has a nonzero entry on
or below the diagonal in column `c`. Otherwise the columns `0, …, c` would all lie in the span of
the first `c` coordinate vectors; explicitly, back substitution produces a nonzero vector in the
kernel. -/
theorem exists_pivot {A : Matrix (Fin n) (Fin n) F2} (hA : A.det ≠ 0) {c : Fin n}
    (hU : IsUpperUnitriOn c.val A) : ∃ r, c ≤ r ∧ A r c = 1 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ r, c ≤ r → A r c = 0 := fun r hr =>
    (F2.eq_zero_or_eq_one _).resolve_right (hcon r hr)
  have key : ∀ d ≤ c.val, ∃ v : Fin n → F2, v c = 1 ∧
      ∀ i : Fin n, c.val - d ≤ i.val → (A *ᵥ v) i = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨Pi.single c 1, by simp, fun i hi => ?_⟩
      rw [mulVec_single_one]
      exact hzero i (Fin.le_def.2 (by omega))
    | succ d ih =>
      intro hd
      obtain ⟨v, hvc, hv⟩ := ih (by omega)
      obtain ⟨j, hjv⟩ : ∃ j : Fin n, j.val = c.val - (d + 1) := ⟨⟨_, by omega⟩, rfl⟩
      have hjc : j ≠ c := fun h => by rw [h] at hjv; omega
      refine ⟨v + Pi.single j ((A *ᵥ v) j), by simp [hvc, hjc.symm], fun i hi => ?_⟩
      have hAi : (A *ᵥ (v + Pi.single j ((A *ᵥ v) j))) i = (A *ᵥ v) i + A i j * (A *ᵥ v) j := by
        rw [mulVec_add, Pi.add_apply, mulVec_single]
        simp
      rw [hAi]
      by_cases hij : i = j
      · subst hij
        rw [(hU i (by omega)).1, one_mul, CharTwo.add_self_eq_zero]
      · have hji : j < i := by
          rw [Fin.lt_def]
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        rw [hv i (by rw [Fin.lt_def] at hji; omega), (hU j (by omega)).2 i hji, zero_mul,
          add_zero]
  obtain ⟨v, hvc, hv⟩ := key c.val le_rfl
  apply hA
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨v, fun h => by simp [h] at hvc, funext fun i => hv i (by omega)⟩

/-! ### One section of the Patel-Markov-Hayes algorithm -/

/-- The rows `r ≥ k + b` outside `S` vanish on the section of columns `k ≤ c < k + b`. -/
def ZeroOff (k b : ℕ) (S : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) F2) : Prop :=
  ∀ r : Fin n, k + b ≤ r.val → r ∉ S → ∀ c : Fin n, k ≤ c.val → c.val < k + b → A r c = 0

/-- **Elimination of one column.** In the column `c` of the section `[k, k + b)`, at most
`1 + b + |S|` row additions put a one on the diagonal and clear the entries below it, when only
the rows of the section and the rows of `S` can have nonzero entries there. -/
theorem column_step {A : Matrix (Fin n) (Fin n) F2} (hA : A.det ≠ 0) {k b : ℕ}
    {S : Finset (Fin n)} {c : Fin n} (hkc : k ≤ c.val) (hcb : c.val < k + b)
    (hU : IsUpperUnitriOn c.val A) (hZ : ZeroOff k b S A) :
    ∃ L, IsCNOTProduct (1 + (b + S.card)) L ∧ IsUpperUnitriOn (c.val + 1) (L * A) ∧
      ZeroOff k b S (L * A) ∧ (IsLowerUnitri A → IsLowerUnitri (L * A)) := by
  obtain ⟨L₁, hL₁, h₁c, h₁U, h₁Z, h₁L⟩ : ∃ L₁, IsCNOTProduct 1 L₁ ∧ (L₁ * A) c c = 1 ∧
      IsUpperUnitriOn c.val (L₁ * A) ∧ ZeroOff k b S (L₁ * A) ∧
      (IsLowerUnitri A → IsLowerUnitri (L₁ * A)) := by
    by_cases hcc : A c c = 1
    · exact ⟨1, IsCNOTProduct.one.mono (by norm_num), by simpa using hcc, by simpa using hU,
        by simpa using hZ, by simp⟩
    · obtain ⟨r, hcr, hr⟩ := exists_pivot hA hU
      have hcr' : c < r := lt_of_le_of_ne hcr (by rintro rfl; exact hcc hr)
      obtain ⟨L, hL, hLA⟩ := exists_rowAdd (fun _ => r) {c} (by simp [hcr'.ne'])
      have hcc0 : A c c = 0 := (F2.eq_zero_or_eq_one _).resolve_right hcc
      refine ⟨L, by simpa using hL, ?_, ?_, ?_, fun hLow => absurd (by simpa using hLow c c le_rfl)
        hcc⟩
      · simp [hLA, rowAdd_apply, hcc0, hr]
      · intro c' hc'
        have hc'c : c' < c := Fin.lt_def.2 hc'
        refine ⟨?_, fun r' hr' => ?_⟩
        · simp [hLA, rowAdd_apply, hc'c.ne, (hU c' hc').1]
        · by_cases h : r' = c
          · subst h
            simp [hLA, rowAdd_apply, (hU c' hc').2 _ hr', (hU c' hc').2 r (hc'c.trans hcr')]
          · simp [hLA, rowAdd_apply, h, (hU c' hc').2 _ hr']
      · intro r' hr' hr'S c' hc'1 hc'2
        have h : r' ≠ c := fun h => by rw [h] at hr'; omega
        simp [hLA, rowAdd_apply, h, hZ r' hr' hr'S c' hc'1 hc'2]
  generalize hA₁ : L₁ * A = A₁ at h₁c h₁U h₁Z h₁L
  set T := univ.filter fun r => c < r ∧ A₁ r c = 1 with hT
  have hcT : c ∉ T := by simp [hT]
  obtain ⟨L₂, hL₂, hL₂A⟩ := exists_rowAdd (fun _ => c) T fun r hr => ⟨by
    rintro rfl; exact hcT hr, hcT⟩
  have hTcard : T.card ≤ b + S.card := by
    have hsub : T ⊆ (univ.filter fun r : Fin n => c < r ∧ r.val < k + b) ∪ S := by
      intro r hr
      simp only [hT, mem_filter, mem_univ, true_and] at hr
      by_cases hrb : r.val < k + b
      · exact mem_union_left _ (by simp [hr.1, hrb])
      · by_contra hrS
        have := h₁Z r (by omega) (fun h => hrS (mem_union_right _ h)) c hkc hcb
        rw [hr.2] at this
        exact one_ne_zero this
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    calc (univ.filter fun r : Fin n => c < r ∧ r.val < k + b).card
        ≤ (Ico (c.val + 1) (k + b)).card := by
          refine card_le_card_of_injOn (fun r => r.val) (fun r hr => ?_) Fin.val_injective.injOn
          simp only [coe_filter, mem_univ, true_and] at hr
          simp only [coe_Ico, Set.mem_Ico]
          exact ⟨Fin.lt_def.1 hr.1, hr.2⟩
      _ ≤ b := by simp; omega
  refine ⟨L₂ * L₁, (hL₂.mul hL₁).mono (by omega), ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hA₁, hL₂A]
    intro c' hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | hc'
    · have hc'c : c' < c := Fin.lt_def.2 hc'
      have hc'T : c' ∉ T := by simp [hT, not_lt.2 hc'c.le]
      refine ⟨by simp [rowAdd_apply, hc'T, (h₁U c' hc').1], fun r hr => ?_⟩
      by_cases hrT : r ∈ T
      · simp [rowAdd_apply, hrT, (h₁U c' hc').2 r hr, (h₁U c' hc').2 c hc'c]
      · simp [rowAdd_apply, hrT, (h₁U c' hc').2 r hr]
    · have hc'c : c' = c := Fin.ext hc'
      subst hc'c
      refine ⟨by simp [rowAdd_apply, hcT, h₁c], fun r hr => ?_⟩
      by_cases hrT : r ∈ T
      · have h1 : A₁ r c' = 1 := (mem_filter.1 hrT).2.2
        simp [rowAdd_apply, hrT, h1, h₁c, CharTwo.add_self_eq_zero]
      · have h0 : A₁ r c' = 0 := (F2.eq_zero_or_eq_one _).resolve_right fun h =>
          hrT (by simp [hT, hr, h])
        simp [rowAdd_apply, hrT, h0]
  · rw [Matrix.mul_assoc, hA₁, hL₂A]
    intro r hr hrS c' hc'1 hc'2
    have hrT : r ∉ T := by
      simp [hT, h₁Z r hr hrS c hkc hcb]
    simp [rowAdd_apply, hrT, h₁Z r hr hrS c' hc'1 hc'2]
  · intro hLow
    rw [Matrix.mul_assoc, hA₁, hL₂A]
    exact (h₁L hLow).rowAdd fun r hr => (mem_filter.1 hr).2.1

/-- **Removal of duplicate sub-rows.** For the section of columns `[k, k + b)`, at most `n` row
additions leave at most `2^b` rows `r ≥ k` with a nonzero sub-row on the section: whenever the
sub-row of a row `r ≥ k` repeats the sub-row of an earlier row `r' ≥ k`, the row `r'` is added
to `r`. The rows `r ≥ k` vanish on the columns `< k`, so these additions do not disturb the
columns already eliminated. -/
theorem dedupe {A : Matrix (Fin n) (Fin n) F2} (k b : ℕ) (hkb : k + b ≤ n)
    (hU : IsUpperUnitriOn k A) :
    ∃ L S, IsCNOTProduct n L ∧ S.card ≤ 2 ^ b ∧ IsUpperUnitriOn k (L * A) ∧
      ZeroOff k b S (L * A) ∧ (IsLowerUnitri A → IsLowerUnitri (L * A)) := by
  let pat : Matrix (Fin n) (Fin n) F2 → Fin n → Fin n → F2 := fun M r c =>
    if k ≤ c.val ∧ c.val < k + b then M r c else 0
  let cls : Fin n → Finset (Fin n) := fun r =>
    univ.filter fun r' => (k ≤ r'.val ∧ pat A r' = pat A r) ∨ r' = r
  have hcls : ∀ r, (cls r).Nonempty := fun r => ⟨r, by simp [cls]⟩
  let rep : Fin n → Fin n := fun r => (cls r).min' (hcls r)
  have rep_le : ∀ r, rep r ≤ r := fun r => min'_le _ _ (by simp [cls])
  have rep_mem : ∀ r, k ≤ r.val → k ≤ (rep r).val ∧ pat A (rep r) = pat A r := by
    intro r hr
    have h := min'_mem (cls r) (hcls r)
    simp only [cls, mem_filter, mem_univ, true_and] at h
    rcases h with h | h
    · exact h
    · have h' : rep r = r := h
      rw [h']
      exact ⟨hr, rfl⟩
  have hsub : ∀ r r', k ≤ r.val → pat A r = pat A r' → cls r ⊆ cls r' := by
    intro r r' hr h x hx
    simp only [cls, mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩ | rfl
    · exact Or.inl ⟨hx1, hx2.trans h⟩
    · exact Or.inl ⟨hr, h⟩
  have rep_eq : ∀ r r', k ≤ r.val → k ≤ r'.val → pat A r = pat A r' → rep r = rep r' :=
    fun r r' hr hr' h => le_antisymm
      (le_min' _ _ _ fun y hy => min'_le _ _ (hsub r' r hr' h.symm hy))
      (le_min' _ _ _ fun y hy => min'_le _ _ (hsub r r' hr h hy))
  set T := univ.filter fun r => k ≤ r.val ∧ pat A r ≠ 0 ∧ rep r ≠ r with hT
  have hTrep : ∀ r ∈ T, rep r ≠ r ∧ rep r ∉ T := by
    intro r hr
    simp only [hT, mem_filter, mem_univ, true_and] at hr
    refine ⟨hr.2.2, fun h => ?_⟩
    simp only [hT, mem_filter, mem_univ, true_and] at h
    exact h.2.2 (rep_eq _ _ (rep_mem r hr.1).1 hr.1 (rep_mem r hr.1).2)
  obtain ⟨L, hL, hLA⟩ := exists_rowAdd rep T hTrep
  set A₁ := rowAdd T rep A with hA₁
  have hpat : ∀ r, pat A₁ r = if r ∈ T then 0 else pat A r := by
    intro r
    by_cases hr : r ∈ T
    · rw [ite_eq_left hr]
      funext c
      have hc := congrFun (rep_mem r (mem_filter.1 hr).2.1).2 c
      simp only [pat] at hc
      simp only [pat, hA₁, rowAdd_apply, ite_eq_left hr, Pi.zero_apply]
      split_ifs with h
      · rw [ite_eq_left h, ite_eq_left h] at hc
        rw [hc, CharTwo.add_self_eq_zero]
      · rfl
    · rw [ite_eq_right hr]
      funext c
      simp [pat, hA₁, rowAdd_apply, hr]
  set S := univ.filter fun r => k ≤ r.val ∧ pat A₁ r ≠ 0 with hS
  have hSrep : ∀ r ∈ S, rep r = r ∧ pat A₁ r = pat A r := by
    intro r hr
    simp only [hS, mem_filter, mem_univ, true_and] at hr
    have hrT : r ∉ T := fun h => hr.2 (by rw [hpat, ite_eq_left h])
    have hpr : pat A₁ r = pat A r := by rw [hpat, ite_eq_right hrT]
    refine ⟨by_contra fun h => hrT ?_, hpr⟩
    simp only [hT, mem_filter, mem_univ, true_and]
    exact ⟨hr.1, hpr ▸ hr.2, h⟩
  have hScard : S.card ≤ 2 ^ b := by
    let g : Fin n → Fin b → F2 := fun r i => A₁ r ⟨k + i.val, by omega⟩
    have hinj : (S : Set (Fin n)).InjOn g := by
      intro r hr r' hr' hg
      have hpe : pat A₁ r = pat A₁ r' := by
        funext c
        simp only [pat]
        split_ifs with hc
        · have := congrFun hg ⟨c.val - k, by omega⟩
          simp only [g] at this
          convert this using 2 <;> exact Fin.ext (by simp; omega)
        · rfl
      have h1 := hSrep r hr
      have h2 := hSrep r' hr'
      have hrk : k ≤ r.val := (mem_filter.1 (mem_coe.1 hr)).2.1
      have hrk' : k ≤ r'.val := (mem_filter.1 (mem_coe.1 hr')).2.1
      rw [← h1.1, ← h2.1]
      exact rep_eq r r' hrk hrk' (by rw [← h1.2, ← h2.2, hpe])
    exact (card_le_card_of_injOn g (fun _ _ => mem_coe.2 (mem_univ _)) hinj).trans (by simp)
  have hcol : ∀ c : Fin n, c.val < k → ∀ r, A₁ r c = A r c := by
    intro c hc r
    by_cases hr : r ∈ T
    · have hk := (rep_mem r (mem_filter.1 hr).2.1).1
      simp [hA₁, rowAdd_apply, hr, (hU c hc).2 (rep r) (Fin.lt_def.2 (by omega))]
    · simp [hA₁, rowAdd_apply, hr]
  refine ⟨L, S, hL.mono (by simpa using card_le_univ T), hScard, ?_, ?_, ?_⟩
  · rw [hLA, ← hA₁]
    intro c hc
    refine ⟨by rw [hcol c hc]; exact (hU c hc).1, fun r hr => ?_⟩
    rw [hcol c hc]
    exact (hU c hc).2 r hr
  · rw [hLA, ← hA₁]
    intro r hr hrS c hc1 hc2
    have h0 : pat A₁ r = 0 := by
      by_contra h
      exact hrS (by simp [hS, h]; omega)
    have := congrFun h0 c
    simp only [pat, ite_eq_left (And.intro hc1 hc2)] at this
    exact this
  · intro hLow
    rw [hLA]
    exact hLow.rowAdd fun r hr => lt_of_le_of_ne (rep_le r) (hTrep r hr).1

/-- **One section.** For a section of `b` columns starting at `k`, at most
`n + b (1 + b + 2^b)` row additions extend the upper unitriangular form from the first `k`
columns to the first `k + b` columns. -/
theorem section_step {A : Matrix (Fin n) (Fin n) F2} (hA : A.det ≠ 0) {k b : ℕ}
    (hkb : k + b ≤ n) (hU : IsUpperUnitriOn k A) :
    ∃ L, IsCNOTProduct (n + b * (1 + (b + 2 ^ b))) L ∧ IsUpperUnitriOn (k + b) (L * A) ∧
      (IsLowerUnitri A → IsLowerUnitri (L * A)) := by
  obtain ⟨L₀, S, hL₀, hS, hU₀, hZ₀, hLow₀⟩ := dedupe k b hkb hU
  have key : ∀ i ≤ b, ∃ L, IsCNOTProduct (i * (1 + (b + 2 ^ b))) L ∧
      IsUpperUnitriOn (k + i) (L * (L₀ * A)) ∧ ZeroOff k b S (L * (L₀ * A)) ∧
      (IsLowerUnitri (L₀ * A) → IsLowerUnitri (L * (L₀ * A))) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨1, IsCNOTProduct.one.mono (by simp), by simpa using hU₀, by simpa using hZ₀,
        by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨L, hL, hUi, hZi, hLowi⟩ := ih (by omega)
      have hdet : (L * (L₀ * A)).det ≠ 0 := by
        rw [det_mul, det_mul, hL.det_eq_one, hL₀.det_eq_one, one_mul, one_mul]
        exact hA
      obtain ⟨L', hL', hU', hZ', hLow'⟩ := column_step hdet (c := ⟨k + i, by omega⟩)
        (by simp) (by simp; omega) hUi hZi
      refine ⟨L' * L, (hL'.mul hL).mono ?_, ?_, ?_, ?_⟩
      · have : 1 + (b + S.card) ≤ 1 + (b + 2 ^ b) := by omega
        rw [add_mul, one_mul, add_comm]
        exact Nat.add_le_add_left this _
      · rw [Matrix.mul_assoc]
        simpa [← add_assoc] using hU'
      · rw [Matrix.mul_assoc]
        exact hZ'
      · intro h
        rw [Matrix.mul_assoc]
        exact hLow' (hLowi h)
  obtain ⟨L, hL, hUb, -, hLowb⟩ := key b le_rfl
  refine ⟨L * L₀, (hL.mul hL₀).mono (by rw [add_comm]), ?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact hUb
  · intro h
    rw [Matrix.mul_assoc]
    exact hLowb (hLow₀ h)

/-! ### The full algorithm -/

/-- **Reduction to upper unitriangular form.** With sections of `m ≥ 1` columns, at most
`(n / m + 1) (n + m (1 + m + 2^m))` row additions bring an invertible matrix to upper
unitriangular form; if the matrix is lower unitriangular, it stays so. -/
theorem exists_isUpperUnitriOn {A : Matrix (Fin n) (Fin n) F2} (hA : A.det ≠ 0) {m : ℕ}
    (hm : 0 < m) :
    ∃ L, IsCNOTProduct ((n / m + 1) * (n + m * (1 + (m + 2 ^ m)))) L ∧
      IsUpperUnitriOn n (L * A) ∧ (IsLowerUnitri A → IsLowerUnitri (L * A)) := by
  have key : ∀ j, ∃ L, IsCNOTProduct (j * (n + m * (1 + (m + 2 ^ m)))) L ∧
      IsUpperUnitriOn (min (j * m) n) (L * A) ∧ (IsLowerUnitri A → IsLowerUnitri (L * A)) := by
    intro j
    induction j with
    | zero =>
      exact ⟨1, IsCNOTProduct.one.mono (by simp),
        fun c hc => absurd hc (by simp), by simp⟩
    | succ j ih =>
      obtain ⟨L, hL, hU, hLow⟩ := ih
      have hdet : (L * A).det ≠ 0 := by rw [det_mul, hL.det_eq_one, one_mul]; exact hA
      set k := min (j * m) n with hk
      set b := min ((j + 1) * m) n - k with hb
      have hbm : b ≤ m := by rw [hb, hk, add_mul, one_mul]; omega
      have hkb : k + b = min ((j + 1) * m) n := by
        rw [hb, hk, add_mul, one_mul]; omega
      obtain ⟨L', hL', hU', hLow'⟩ := section_step hdet (k := k) (b := b) (by omega) hU
      refine ⟨L' * L, (hL'.mul hL).mono ?_, ?_, ?_⟩
      · have h2 : 2 ^ b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hbm
        have h3 : b * (1 + (b + 2 ^ b)) ≤ m * (1 + (m + 2 ^ m)) :=
          Nat.mul_le_mul hbm (by omega)
        rw [add_mul, one_mul, add_comm (j * _)]
        exact Nat.add_le_add_right (Nat.add_le_add_left h3 n) _
      · rw [Matrix.mul_assoc, ← hkb]
        exact hU'
      · intro h
        rw [Matrix.mul_assoc]
        exact hLow' (hLow h)
  obtain ⟨L, hL, hU, hLow⟩ := key (n / m + 1)
  have hn : min ((n / m + 1) * m) n = n := by
    have := Nat.lt_div_mul_add (a := n) hm
    rw [add_mul, one_mul]
    omega
  rw [hn] at hU
  exact ⟨L, hL, hU, hLow⟩

/-- **Patel-Markov-Hayes, with an arbitrary section size.** For every `m ≥ 1`, an invertible
`n × n` matrix over `F2` is a product of at most `2 (n / m + 1) (n + m (1 + m + 2^m))`
transvections: the matrix of a CNOT circuit with at most that many gates. The first half of the
gates brings the matrix to upper unitriangular form `U`; the second half is the reduction of the
lower unitriangular matrix `Uᵀ` to the identity, transposed. -/
theorem isCNOTProduct_of_det_ne_zero {A : Matrix (Fin n) (Fin n) F2} (hA : A.det ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    IsCNOTProduct (2 * ((n / m + 1) * (n + m * (1 + (m + 2 ^ m))))) A := by
  obtain ⟨L, hL, hU, -⟩ := exists_isUpperUnitriOn hA hm
  have hdetU : (L * A)ᵀ.det ≠ 0 := by
    rw [det_transpose, det_mul, hL.det_eq_one, one_mul]
    exact hA
  obtain ⟨L', hL', hU', hLow'⟩ := exists_isUpperUnitriOn hdetU hm
  have h1 : L' * (L * A)ᵀ = 1 :=
    eq_one_of_isUpperUnitriOn hU' (hLow' hU.isLowerUnitri_transpose)
  have hUeq : L * A = L'⁻¹ᵀ := by
    rw [← (inv_eq_right_inv h1).symm, transpose_transpose]
  have hA' : A = L⁻¹ * (L * A) := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul L (by rw [hL.det_eq_one]; exact isUnit_one),
      Matrix.one_mul]
  rw [hA', hUeq, two_mul]
  exact hL.inv.mul hL'.inv.transpose

/-- The section size `max 1 (⌊log₂ n⌋ / 2)` of the Patel-Markov-Hayes algorithm on `n` rows. -/
def sectionSize (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

/-- The number of CNOT gates used by the Patel-Markov-Hayes algorithm on `n` qubits with
sections of `sectionSize n` columns. -/
def cnotBound (n : ℕ) : ℕ :=
  2 * ((n / sectionSize n + 1) * (n + sectionSize n * (1 + (sectionSize n + 2 ^ sectionSize n))))

/-- **Patel-Markov-Hayes.** Every invertible `n × n` matrix over `F2` is the matrix of a circuit
of at most `cnotBound n = O(n^2 / log n)` CNOT gates (see `cnotBound_mul_log_le`). -/
theorem isCNOTProduct_cnotBound {A : Matrix (Fin n) (Fin n) F2} (hA : A.det ≠ 0) :
    IsCNOTProduct (cnotBound n) A :=
  isCNOTProduct_of_det_ne_zero hA (lt_max_of_lt_left one_pos)

end PMH

/-- **The gate count `O(n^2 / log n)`.** `cnotBound n · log₂ n ≤ 60 n^2`. -/
theorem cnotBound_mul_log_le (n : ℕ) : cnotBound n * Nat.log 2 n ≤ 60 * n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set L := Nat.log 2 n with hL
  have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn.ne'
  by_cases hL4 : L < 4
  · have hm : sectionSize n = 1 := by
      simp only [sectionSize, ← hL]; omega
    have hdiv : n / 1 = n := Nat.div_one n
    simp only [cnotBound, hm, hdiv, pow_one]
    have h1 : (n + 1) * (n + (1 * (1 + (1 + 2)))) ≤ 10 * n ^ 2 := by nlinarith
    calc 2 * ((n + 1) * (n + 1 * (1 + (1 + 2)))) * L ≤ 2 * (10 * n ^ 2) * 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) (by omega)
      _ ≤ 60 * n ^ 2 := by omega
  · push Not at hL4
    set m := sectionSize n with hm
    have hmL : m = L / 2 := by simp only [hm, sectionSize, ← hL]; omega
    have hm1 : 2 ≤ m := by omega
    have hLm : L ≤ 3 * m := by omega
    have h4 : 2 ^ m * 2 ^ m ≤ n := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow
    have hm2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have hmn : m ≤ n := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      nlinarith
    have hblock : n + m * (1 + (m + 2 ^ m)) ≤ 3 * n := by
      have : m * (1 + (m + 2 ^ m)) ≤ 2 ^ m * (2 * 2 ^ m) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hq : (n / m + 1) * m ≤ 2 * n := by
      have := Nat.div_mul_le_self n m
      nlinarith
    calc cnotBound n * L ≤ cnotBound n * (3 * m) := Nat.mul_le_mul_left _ hLm
      _ = 6 * (((n / m + 1) * m) * (n + m * (1 + (m + 2 ^ m)))) := by
          simp only [cnotBound, ← hm]; ring
      _ ≤ 6 * ((2 * n) * (3 * n)) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul hq hblock)
      _ ≤ 60 * n ^ 2 := by nlinarith

end BinaryMatrix
