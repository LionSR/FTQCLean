/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ArrowTheorem

/-!
# Sen's impossibility of a Paretian liberal

In the setting of `ArrowTheorem` (strict preferences `Pref A`, social welfare functions `F`), a
voter `i` is **decisive** over a pair `{a, b}` if society always follows `i`'s ranking of `a`
versus `b`. **Minimal liberalism** asks for two distinct voters each decisive over some pair.

`SenParadox.sen`: **no social welfare function is both Pareto efficient and minimally
liberal** — whatever the pairs (equal, overlapping in one alternative, or disjoint), some
profile forces a cycle in the social preference. Unlike Arrow's theorem no IIA assumption is
needed.

`SenParadox.ofList` builds the preference ranking a given list of alternatives first, in list
order, and is used to write down the paradoxical profiles.

## References

* A. K. Sen, *The impossibility of a Paretian liberal*, J. Polit. Econ. 78 (1970).
-/

open Finset ArrowTheorem

namespace SenParadox

variable {A N : Type*} [Fintype A] [DecidableEq A]

/-- A preference ranking the elements of `L` first, in the order of `L`. -/
noncomputable def ofList (L : List A) : Pref A :=
  ⟨fun x => if x ∈ L then 2 * T (base : Pref A) + ((L.length - L.idxOf x : ℕ) : ℚ)
    else (base : Pref A).val x, by
    have hT : ∀ y, (base : Pref A).val y < T (base : Pref A) := lt_T base
    intro x y hxy
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp only [hx, hy, ite_true, ite_false] at hxy
    · have hx' := List.idxOf_lt_length_iff.mpr hx
      have hy' := List.idxOf_lt_length_iff.mpr hy
      have : ((L.length - L.idxOf x : ℕ) : ℚ) = ((L.length - L.idxOf y : ℕ) : ℚ) := by linarith
      have : L.length - L.idxOf x = L.length - L.idxOf y := by exact_mod_cast this
      exact (List.idxOf_inj hx).mp (by omega)
    · have := hT y
      have := neg_T_lt (base : Pref A) y
      have : (0 : ℚ) ≤ ((L.length - L.idxOf x : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    · have := hT x
      have := neg_T_lt (base : Pref A) x
      have : (0 : ℚ) ≤ ((L.length - L.idxOf y : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    · exact base.property hxy⟩

/-- The order of `ofList L` on members of `L` is the list order. -/
lemma prefers_ofList {L : List A} {x y : A} (hx : x ∈ L) (hy : y ∈ L)
    (h : L.idxOf x < L.idxOf y) : Prefers (ofList L) x y := by
  have hy' := List.idxOf_lt_length_iff.mpr hy
  change (if y ∈ L then _ else _) < (if x ∈ L then _ else _)
  simp only [hx, hy, ite_true]
  have : L.length - L.idxOf y < L.length - L.idxOf x := by omega
  have : ((L.length - L.idxOf y : ℕ) : ℚ) < ((L.length - L.idxOf x : ℕ) : ℚ) := by
    exact_mod_cast this
  linarith

/-- Voter `i` is decisive over the pair `{a, b}`: society always follows `i` on it. -/
def Decisive (F : (N → Pref A) → Pref A) (i : N) (a b : A) : Prop :=
  ∀ π, (Prefers (π i) a b → Prefers (F π) a b) ∧ (Prefers (π i) b a → Prefers (F π) b a)

omit [Fintype A] [DecidableEq A] in
lemma Decisive.symm {F : (N → Pref A) → Pref A} {i : N} {a b : A} (h : Decisive F i a b) :
    Decisive F i b a := fun π => (h π).symm

/-- Minimal liberalism: two distinct voters, each decisive over some pair. -/
def MinimalLiberal (F : (N → Pref A) → Pref A) : Prop :=
  ∃ i j : N, i ≠ j ∧ ∃ a b c d : A, a ≠ b ∧ c ≠ d ∧ Decisive F i a b ∧ Decisive F j c d

variable {F : (N → Pref A) → Pref A}

/-- The profile in which voter `i` reports `P` and everybody else reports `Q`. -/
noncomputable def prof (i : N) (P Q : Pref A) : N → Pref A := by
  classical exact fun k => if k = i then P else Q

omit [DecidableEq A] [Fintype A] in
lemma prof_self (i : N) (P Q : Pref A) : prof i P Q i = P := by
  classical simp [prof]

omit [DecidableEq A] [Fintype A] in
lemma prof_ne {i k : N} (h : k ≠ i) (P Q : Pref A) : prof i P Q k = Q := by
  classical simp [prof, h]

omit [DecidableEq A] [Fintype A] in
lemma prof_cases (i k : N) (P Q : Pref A) : prof i P Q k = P ∨ prof i P Q k = Q := by
  classical
  by_cases h : k = i
  · exact Or.inl (h ▸ prof_self i P Q)
  · exact Or.inr (prof_ne h P Q)

omit [Fintype A] [DecidableEq A] in
lemma same_pair {i j : N} (hij : i ≠ j) {a b : A} (hi : Decisive F i a b)
    (hj : Decisive F j a b) (P Q : Pref A) (hP : Prefers P a b) (hQ : Prefers Q b a) :
    False := by
  have h1 := (hi (prof i P Q)).1 (by rw [prof_self]; exact hP)
  have h2 := (hj (prof i P Q)).2 (by rw [prof_ne hij.symm]; exact hQ)
  exact prefers_asymm h1 h2

omit [Fintype A] [DecidableEq A] in
/-- Two decisive voters on pairs `{a, b}` and `{b, c}` sharing one alternative. -/
lemma shared [Finite A] {i j : N} (hP : Pareto F) (hij : i ≠ j) {a b c : A} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hi : Decisive F i a b) (hj : Decisive F j b c) : False := by
  classical
  have := Fintype.ofFinite A
  set π := prof i (ofList [c, a, b]) (ofList [b, c, a]) with hπ
  have h1 : Prefers (F π) a b := (hi π).1 (by
    rw [hπ, prof_self]
    exact prefers_ofList (by simp) (by simp) (by simp [hab, hac.symm, hbc.symm]))
  have h2 : Prefers (F π) b c := (hj π).1 (by
    rw [hπ, prof_ne hij.symm]
    exact prefers_ofList (by simp) (by simp) (by simp [hbc]))
  have h3 : Prefers (F π) c a := hP π c a fun k => by
    rcases prof_cases i k (ofList [c, a, b]) (ofList [b, c, a]) with h | h <;> rw [hπ, h]
    · exact prefers_ofList (by simp) (by simp) (by simp [hac.symm])
    · exact prefers_ofList (by simp) (by simp)
        (by simp [hbc, hab.symm, hac.symm])
  exact prefers_asymm (prefers_trans h1 h2) h3

omit [Fintype A] [DecidableEq A] in
/-- Two decisive voters on disjoint pairs `{a, b}` and `{c, d}`. -/
lemma disjoint [Finite A] {i j : N} (hP : Pareto F) (hij : i ≠ j) {a b c d : A} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hi : Decisive F i a b) (hj : Decisive F j c d) : False := by
  classical
  have := Fintype.ofFinite A
  set π := prof i (ofList [d, a, b, c]) (ofList [b, c, d, a]) with hπ
  have h1 : Prefers (F π) a b := (hi π).1 (by
    rw [hπ, prof_self]
    exact prefers_ofList (by simp) (by simp)
      (by simp [hab, had.symm, hbd.symm]))
  have h2 : Prefers (F π) c d := (hj π).1 (by
    rw [hπ, prof_ne hij.symm]
    exact prefers_ofList (by simp) (by simp)
      (by simp [hbc, hbd, hcd]))
  have h3 : Prefers (F π) b c := hP π b c fun k => by
    rcases prof_cases i k (ofList [d, a, b, c]) (ofList [b, c, d, a]) with h | h <;> rw [hπ, h]
    · exact prefers_ofList (by simp) (by simp)
        (by simp [hbd.symm, hab, hcd.symm, hac, hbc])
    · exact prefers_ofList (by simp) (by simp) (by simp [hbc])
  have h4 : Prefers (F π) d a := hP π d a fun k => by
    rcases prof_cases i k (ofList [d, a, b, c]) (ofList [b, c, d, a]) with h | h <;> rw [hπ, h]
    · exact prefers_ofList (by simp) (by simp) (by simp [had.symm])
    · exact prefers_ofList (by simp) (by simp)
        (by simp [hbd, hcd, hab.symm, hac.symm, had.symm])
  exact prefers_asymm (prefers_trans (prefers_trans h1 h3) h2) h4

omit [Fintype A] [DecidableEq A] in
/-- **Sen's theorem (impossibility of a Paretian liberal).** No social welfare function on
strict preferences is both Pareto efficient and minimally liberal. -/
theorem sen [Finite A] (hP : Pareto F) (hL : MinimalLiberal F) : False := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨i, j, hij, a, b, c, d, hab, hcd, hi, hj⟩ := hL
  have pair : ∀ x y : A, x ≠ y → Decisive F i x y → Decisive F j x y → False :=
    fun x y hxy h1 h2 => same_pair hij h1 h2 (ofList [x, y]) (ofList [y, x])
      (prefers_ofList (by simp) (by simp) (by simp [hxy]))
      (prefers_ofList (by simp) (by simp) (by simp [Ne.symm hxy]))
  by_cases hca : c = a
  · subst hca
    by_cases hdb : d = b
    · subst hdb; exact pair _ _ hab hi hj
    · exact shared hP hij (Ne.symm hab) hcd (Ne.symm hdb) hi.symm hj
  by_cases hcb : c = b
  · subst hcb
    by_cases hda : d = a
    · subst hda; exact pair _ _ hab hi hj.symm
    · exact shared hP hij hab hcd (Ne.symm hda) hi hj
  by_cases hda : d = a
  · subst hda
    exact shared hP hij (Ne.symm hab) (Ne.symm hcd) (fun h => hcb h.symm) hi.symm hj.symm
  by_cases hdb : d = b
  · subst hdb
    exact shared hP hij hab (Ne.symm hcb) (Ne.symm hca) hi hj.symm
  exact disjoint hP hij hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb) (Ne.symm hdb) hcd hi hj

end SenParadox
