/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fin.VecNotation
import FTQCLean.ForMathlib.Computability.NormalMachine
import FTQCLean.ForMathlib.Computability.Satisfiability

/-!
# The formula of the runs of a stack machine

For a stack machine in normal form, a word `u`, a length `L` and a time `T`, this file gives a
formula with at most three literals in a clause that is satisfiable exactly when, for some word `w`
of length at most `L`, the machine started with `u ++ w` on its input stack accepts after `T` steps.

The variables say "at time `t` the machine is in state `q`" and "at time `t` the entry number `j`
from the top of the stack `k` is `o`", where `o` is a symbol or "no entry". Counting from the top,
one step changes the entries of a stack by a shift, and the whole formula follows from implications
`x ∧ y → z` between such statements. A satisfying assignment can make further variables true, but it
makes true all variables that describe a run: this holds for the entries `j` with `j + t ≤ T`, by
induction on the time `t`.

## Main definitions

* `Tableau.formula`: the list of clauses.

## Main statements

* `Tableau.sat3_formula`: the formula is satisfiable exactly when some word makes the machine
  accept.

## References

* S. A. Cook, *The complexity of theorem-proving procedures*, STOC 1971.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 2.3.
-/

open Function

namespace FTQCLean.Complexity.Tableau

open NormalMachine

/-! ### Clauses -/

/-- The clause of one literal. -/
def unit (l : Literal) : Fin 3 → Literal := fun _ => l

/-- The clause of the implication `x ∧ y → z`. -/
def implies (x y z : ℕ) : Fin 3 → Literal := ![(x, false), (y, false), (z, true)]

/-- The clause `x ∨ y ∨ z`. -/
def oneOf (x y z : ℕ) : Fin 3 → Literal := ![(x, true), (y, true), (z, true)]

/-- An assignment satisfies a clause. -/
def Holds (v : ℕ → Bool) (C : Fin 3 → Literal) : Prop := ∃ i, v (C i).1 = (C i).2

theorem holds_unit {v : ℕ → Bool} {l : Literal} : Holds v (unit l) ↔ v l.1 = l.2 := by
  simp [Holds, unit]

theorem holds_implies {v : ℕ → Bool} {x y z : ℕ} :
    Holds v (implies x y z) ↔ (v x = true → v y = true → v z = true) := by
  simp only [Holds, implies, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false]
  cases v x <;> cases v y <;> simp

theorem holds_oneOf {v : ℕ → Bool} {x y z : ℕ} :
    Holds v (oneOf x y z) ↔ (v x = true ∨ v y = true ∨ v z = true) := by
  simp [Holds, oneOf, Fin.exists_fin_succ]

section

variable {Q K G : Type} [Fintype Q] [Fintype K] [Fintype G]

/-! ### Variables -/

/-- The number of the statement `c` about time `t` and entry `j`; `c` is a state, or a stack with a
symbol or "no entry". -/
noncomputable def name (t j : ℕ) (c : Q ⊕ K × Option G) : ℕ :=
  Nat.pair (Nat.pair t j) (Fintype.equivFin (Q ⊕ K × Option G) c)

variable (K G) in
/-- The variable "at time `t` the machine is in state `q`". -/
noncomputable def inState (t : ℕ) (q : Q) : ℕ := name (K := K) (G := G) t 0 (.inl q)

variable (Q) in
/-- The variable "at time `t` the entry `j` of the stack `k` is `o`". -/
noncomputable def entry (t : ℕ) (k : K) (j : ℕ) (o : Option G) : ℕ :=
  name (Q := Q) t j (.inr (k, o))

open scoped Classical in
/-- The assignment with given values of the variables. -/
noncomputable def assignment (P : ℕ → ℕ → Q ⊕ K × Option G → Prop) (n : ℕ) : Bool :=
  if h : n.unpair.2 < Fintype.card (Q ⊕ K × Option G) then
    decide (P n.unpair.1.unpair.1 n.unpair.1.unpair.2 ((Fintype.equivFin _).symm ⟨_, h⟩))
  else false

theorem assignment_name (P : ℕ → ℕ → Q ⊕ K × Option G → Prop) (t j : ℕ) (c : Q ⊕ K × Option G) :
    assignment P (name t j c) = true ↔ P t j c := by
  have h : (name t j c).unpair = (Nat.pair t j, (Fintype.equivFin (Q ⊕ K × Option G) c : ℕ)) :=
    Nat.unpair_pair _ _
  have h' : (name t j c).unpair.2 < Fintype.card (Q ⊕ K × Option G) := by
    rw [h]
    exact (Fintype.equivFin _ c).isLt
  classical
  unfold assignment
  rw [dite_eq_left h', decide_eq_true_eq]
  simp only [h, Nat.unpair_pair, Fin.eta, Equiv.symm_apply_apply]

/-! ### The formula -/

variable [DecidableEq K] (M : Machine Q K G)

/-- The clauses for the change of the stack `k` in the state `q` at time `t`, for the entry `j`. -/
noncomputable def moves (q : Q) (k : K) (o : Option G) (t j : ℕ) : List (Fin 3 → Literal) :=
  if k = M.lane q then
    match M.act q with
    | .push g => [implies (inState K G t q) (inState K G t q) (entry Q (t + 1) k 0 (some g)),
        implies (inState K G t q) (entry Q t k j o) (entry Q (t + 1) k (j + 1) o)]
    | .pop => [implies (inState K G t q) (entry Q t k (j + 1) o) (entry Q (t + 1) k j o)]
    | .keep => [implies (inState K G t q) (entry Q t k j o) (entry Q (t + 1) k j o)]
  else [implies (inState K G t q) (entry Q t k j o) (entry Q (t + 1) k j o)]

/-- The clauses for one step at time `t`, for the entries number `j`. -/
noncomputable def rules (t j : ℕ) : List (Fin 3 → Literal) :=
  (Finset.univ : Finset (Q × K × Option G)).toList.flatMap fun p =>
    implies (inState K G t p.1) (entry Q t (M.lane p.1) 0 p.2.2)
      (inState K G (t + 1) (M.next p.1 p.2.2)) :: moves M p.1 p.2.1 p.2.2 t j

/-- The clauses for the stacks at time `0` other than the input stack `i`. -/
noncomputable def others (Q : Type) [Fintype Q] (G : Type) [Fintype G] (i : K) (j : ℕ) :
    List (Fin 3 → Literal) :=
  (Finset.univ : Finset K).toList.flatMap fun k =>
    if k = i then [] else [unit (entry Q (G := G) 0 k j none, true)]

/-- The clauses for the unknown part of the input: an entry is a bit or missing, and after a missing
entry there is no entry. -/
noncomputable def unknown (Q : Type) [Fintype Q] (i : K) (s : Bool → G) (j : ℕ) :
    List (Fin 3 → Literal) :=
  [oneOf (entry Q (G := G) 0 i j none) (entry Q 0 i j (some (s false)))
      (entry Q 0 i j (some (s true))),
    implies (entry Q (G := G) 0 i j none) (entry Q (G := G) 0 i j none)
      (entry Q (G := G) 0 i (j + 1) none)]

/-- The clauses that exclude a wrong top entry of the output stack `o` at time `T`. -/
noncomputable def output (Q : Type) [Fintype Q] (o : K) (r : G → Bool) (T : ℕ) :
    List (Fin 3 → Literal) :=
  (Finset.univ : Finset (Option G)).toList.flatMap fun g =>
    if g.elim false r then [] else [unit (entry Q T o 0 g, false)]

/-- **The formula of the runs of a machine** of `T` steps that start in the state `q` with the word
`u` and at most `L` further bits on the stack `i`, written with the symbols `s`, and end with a
symbol accepted by `r` on the top of the stack `o`. -/
noncomputable def formula (q : Q) (i o : K) (s : Bool → G) (r : G → Bool) (u : List Bool)
    (L T : ℕ) : List (Fin 3 → Literal) :=
  unit (inState K G 0 q, true) ::
    ((List.range (T + 1)).flatMap (others Q G i) ++
      ((List.range u.length).map (fun j => unit (entry Q 0 i j (some (s (value u j))), true)) ++
        ((List.range L).flatMap (fun j => unknown Q i s (u.length + j)) ++
          ((List.range (T + 1)).map
              (fun j => unit (entry Q (G := G) 0 i (u.length + L + j) none, true)) ++
            ((List.range T).flatMap (fun t => (List.range (T + 1)).flatMap (rules M t)) ++
              output Q o r T)))))

/-- The run of the machine on the input word `x`. -/
def run (q : Q) (i : K) (s : Bool → G) (x : List Bool) (t : ℕ) : Q × (K → List G) :=
  M.step^[t] (q, update (fun _ => []) i (x.map s))

/-! ### Correctness -/

variable {M}

/-- The assignment `v` makes true the variables that describe the state and the entries number
`j < N` of the configuration `c` at time `t`. -/
def Describes (v : ℕ → Bool) (t : ℕ) (c : Q × (K → List G)) (N : ℕ) : Prop :=
  v (inState K G t c.1) = true ∧ ∀ k, ∀ j < N, v (entry Q t k j (c.2 k)[j]?) = true

/-- The clauses for one step carry a description over to the next time, with one entry less. -/
theorem Describes.step {v : ℕ → Bool} {t N : ℕ} {c : Q × (K → List G)}
    (h : Describes v t c (N + 1)) (hv : ∀ j ≤ N, ∀ C ∈ rules M t j, Holds v C) :
    Describes v (t + 1) (M.step c) N := by
  have hv' : ∀ j ≤ N, ∀ k o, Holds v (implies (inState K G t c.1) (entry Q t (M.lane c.1) 0 o)
      (inState K G (t + 1) (M.next c.1 o))) ∧ ∀ C ∈ moves M c.1 k o t j, Holds v C := by
    intro j hj k o
    have := hv j hj
    simp only [rules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_cons, forall_exists_index] at this
    exact ⟨this _ (c.1, k, o) (.inl rfl), fun C hC => this C (c.1, k, o) (.inr hC)⟩
  constructor
  · have h1 := holds_implies.1 (hv' 0 (Nat.zero_le _) (M.lane c.1) (c.2 (M.lane c.1))[0]?).1 h.1
      (h.2 _ 0 (Nat.succ_pos _))
    rwa [← List.head?_eq_getElem?] at h1
  · intro k j hj
    by_cases hk : k = M.lane c.1
    · have h2 := fun j' hj' o => (hv' j' hj' k o).2
      simp only [moves, ite_eq_left hk] at h2
      simp only [Machine.step, hk, update_self]
      rw [← hk]
      cases hA : M.act c.1 with
      | push g =>
        simp only [hA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          holds_implies] at h2
        cases j with
        | zero => exact (h2 0 (Nat.zero_le _) none).1 h.1 h.1
        | succ j => exact (h2 j (by omega) _).2 h.1 (h.2 k j (by omega))
      | pop =>
        simp only [hA, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          holds_implies] at h2
        rw [Action.apply, List.getElem?_tail]
        exact h2 j hj.le _ h.1 (h.2 k (j + 1) (by omega))
      | keep =>
        simp only [hA, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          holds_implies] at h2
        exact h2 j hj.le _ h.1 (h.2 k j (by omega))
    · have h2 := (hv' j hj.le k (c.2 k)[j]?).2
      simp only [moves, ite_eq_right hk, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        holds_implies] at h2
      simp only [Machine.step, update_of_ne hk]
      exact h2 h.1 (h.2 k j (by omega))

/-- An assignment whose values at two times are those of a configuration and the next one satisfies
the clauses for one step. -/
theorem holds_rules {v : ℕ → Bool} {t : ℕ} {c : Q × (K → List G)}
    (h1 : ∀ q, v (inState K G t q) = true ↔ c.1 = q)
    (h2 : ∀ k j o, v (entry Q t k j o) = true ↔ (c.2 k)[j]? = o)
    (h3 : ∀ q, v (inState K G (t + 1) q) = true ↔ (M.step c).1 = q)
    (h4 : ∀ k j o, v (entry Q (t + 1) k j o) = true ↔ ((M.step c).2 k)[j]? = o)
    (j : ℕ) : ∀ C ∈ rules M t j, Holds v C := by
  intro C hC
  simp only [rules, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_cons] at hC
  obtain ⟨⟨q, k, o⟩, rfl | hC⟩ := hC
  · rw [holds_implies, h1, h2, h3]
    dsimp only
    rintro rfl rfl
    rw [← List.head?_eq_getElem?]
    rfl
  · unfold moves at hC
    dsimp only at hC
    split_ifs at hC with hk
    · subst hk
      split at hC
      · rename_i g hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl
        · rw [holds_implies, h1, h4]
          rintro rfl -
          simp [Machine.step, hA, Action.apply]
        · rw [holds_implies, h1, h2, h4]
          rintro rfl rfl
          simp [Machine.step, hA, Action.apply]
      · rename_i hA
        rw [List.mem_singleton] at hC
        rw [hC, holds_implies, h1, h2, h4]
        rintro rfl rfl
        simp [Machine.step, hA, Action.apply]
      · rename_i hA
        rw [List.mem_singleton] at hC
        rw [hC, holds_implies, h1, h2, h4]
        rintro rfl rfl
        simp [Machine.step, hA, Action.apply]
    · rw [List.mem_singleton] at hC
      rw [hC, holds_implies, h1, h2, h4]
      rintro rfl rfl
      simp [Machine.step, update_of_ne hk]

/-- The clauses of the formula, group by group. -/
theorem forall_mem_formula {q : Q} {i o : K} {s : Bool → G} {r : G → Bool} {u : List Bool}
    {L T : ℕ} {p : (Fin 3 → Literal) → Prop} :
    (∀ C ∈ formula M q i o s r u L T, p C) ↔
      p (unit (inState K G 0 q, true)) ∧
      (∀ j ≤ T, ∀ k ≠ i, p (unit (entry Q (G := G) 0 k j none, true))) ∧
      (∀ j < u.length, p (unit (entry Q 0 i j (some (s (value u j))), true))) ∧
      (∀ j < L, ∀ C ∈ unknown Q i s (u.length + j), p C) ∧
      (∀ j ≤ T, p (unit (entry Q (G := G) 0 i (u.length + L + j) none, true))) ∧
      (∀ t < T, ∀ j ≤ T, ∀ C ∈ rules M t j, p C) ∧
      ∀ g : Option G, g.elim false r = false → p (unit (entry Q T o 0 g, false)) := by
  have h1 (k : K) (j : ℕ) : (∀ C ∈ (if k = i then [] else [unit (entry Q (G := G) 0 k j none,
      true)]), p C) ↔ (k ≠ i → p (unit (entry Q (G := G) 0 k j none, true))) := by
    split_ifs with h <;> simp [h]
  have h2 (g : Option G) : (∀ C ∈ (if g.elim false r then [] else [unit (entry Q T o 0 g, false)]),
      p C) ↔ (g.elim false r = false → p (unit (entry Q T o 0 g, false))) := by
    split_ifs with h <;> simp [h]
  simp only [formula, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, Nat.lt_succ_iff, others, output, Finset.mem_toList,
    Finset.mem_univ, true_implies, h1, h2]

omit [DecidableEq K] in
/-- A satisfying assignment gives a word for the unknown part of the input. -/
theorem exists_word {v : ℕ → Bool} {i : K} {s : Bool → G} {u : List Bool} {L T : ℕ}
    (h1 : ∀ j < u.length, v (entry Q 0 i j (some (s (value u j)))) = true)
    (h2 : ∀ j < L, ∀ C ∈ unknown Q i s (u.length + j), Holds v C)
    (h3 : ∀ j ≤ T, v (entry Q (G := G) 0 i (u.length + L + j) none) = true) :
    ∃ w : List Bool, w.length ≤ L ∧
      ∀ j ≤ T, v (entry Q 0 i j ((u ++ w).map s)[j]?) = true := by
  classical
  simp only [unknown, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    holds_implies, holds_oneOf] at h2
  let P (j : ℕ) : Prop := v (entry Q (G := G) 0 i (u.length + j) none) = true
  have hL : P L := h3 0 (Nat.zero_le _)
  have hP : ∃ j, P j := ⟨L, hL⟩
  let n := Nat.find hP
  have hn : n ≤ L := Nat.find_min' hP hL
  -- from the first missing entry on, all entries are missing
  have h4 (d : ℕ) (hd : n + d ≤ L) : P (n + d) := by
    induction d with
    | zero => exact Nat.find_spec hP
    | succ d ih => exact (h2 (n + d) (by omega)).2 (ih (by omega)) (ih (by omega))
  have h5 (j : ℕ) (hj : n ≤ j) (hj' : u.length + j ≤ T) : P j := by
    rcases le_total j L with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact h4 d h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      have := h3 d (by omega)
      rwa [Nat.add_assoc] at this
  let bit (j : ℕ) : Bool := v (entry Q 0 i (u.length + j) (some (s true)))
  refine ⟨(List.range n).map bit, by simpa using hn, fun j hj => ?_⟩
  rcases lt_or_ge j u.length with h | h
  · have := h1 j h
    rw [value, List.getElem?_eq_getElem h, Option.getD_some] at this
    rw [List.getElem?_map, List.getElem?_append_left h, List.getElem?_eq_getElem h]
    exact this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.getElem?_map, List.getElem?_append_right h, Nat.add_sub_cancel_left]
    rcases lt_or_ge d n with hd | hd
    · rw [List.getElem?_map, List.getElem?_range hd]
      have h6 := (h2 d (by omega)).1.resolve_left (Nat.find_min hP hd)
      change v (entry Q 0 i (u.length + d) (some (s (bit d)))) = true
      cases hb : bit d with
      | true => exact hb
      | false => exact h6.resolve_right (by simpa [bit] using hb)
    · rw [List.getElem?_eq_none (by simpa using hd)]
      exact h5 d hd hj

/-- **The formula is satisfiable exactly when some word of length at most `L` makes the machine
accept**: after `T` steps on the input `u ++ w`, the top of the output stack is a symbol accepted by
`r`. -/
theorem sat3_formula {q : Q} {i o : K} {s : Bool → G} {r : G → Bool} {u : List Bool} {L T : ℕ} :
    Sat3 (formula M q i o s r u L T) ↔ ∃ w : List Bool, w.length ≤ L ∧
      ((run M q i s (u ++ w) T).2 o).head?.elim false r = true := by
  rw [sat3_iff]
  change (∃ v, ∀ C ∈ formula M q i o s r u L T, Holds v C) ↔ _
  constructor
  · rintro ⟨v, hv⟩
    simp only [forall_mem_formula, holds_unit] at hv
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hv
    obtain ⟨w, hw, h7⟩ := exists_word h2 h3 h4
    refine ⟨w, hw, ?_⟩
    have h8 : ∀ t ≤ T, Describes v t (run M q i s (u ++ w) t) (T + 1 - t) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨h0, fun k j hj => ?_⟩
        by_cases hk : k = i
        · subst hk
          simp only [run, iterate_zero, id_eq, update_self]
          exact h7 j (by omega)
        · simp only [run, iterate_zero, id_eq, update_of_ne hk]
          exact h1 j (by omega) k hk
      | succ t ih =>
        rw [run, iterate_succ_apply']
        have h9 := ih (by omega)
        rw [show T + 1 - t = T + 1 - (t + 1) + 1 by omega] at h9
        exact h9.step fun j hj => h5 t ht j (by omega)
    by_contra h9
    have h10 := (h8 T le_rfl).2 o 0 (by omega)
    rw [← List.head?_eq_getElem?, h6 _ (Bool.eq_false_iff.2 h9)] at h10
    exact Bool.false_ne_true h10
  · rintro ⟨w, hw, h⟩
    let P (t j : ℕ) : Q ⊕ K × Option G → Prop
      | .inl q' => (run M q i s (u ++ w) t).1 = q'
      | .inr (k, g) => ((run M q i s (u ++ w) t).2 k)[j]? = g
    have h1 (t : ℕ) (q' : Q) : assignment P (inState K G t q') = true ↔
        (run M q i s (u ++ w) t).1 = q' := assignment_name P t 0 _
    have h2 (t : ℕ) (k : K) (j : ℕ) (g : Option G) : assignment P (entry Q t k j g) = true ↔
        ((run M q i s (u ++ w) t).2 k)[j]? = g := assignment_name P t j _
    have hi : (run M q i s (u ++ w) 0).2 i = (u ++ w).map s := by simp [run]
    refine ⟨assignment P, ?_⟩
    simp only [forall_mem_formula, holds_unit, unknown, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, holds_implies, holds_oneOf, h1, h2, hi]
    refine ⟨rfl, fun j _ k hk => ?_, fun j hj => ?_, fun j hj => ⟨?_, fun h _ => ?_⟩,
      fun j _ => ?_, fun t _ j _ => ?_, fun g hg => ?_⟩
    · simp [run, update_of_ne hk]
    · rw [List.getElem?_map, List.getElem?_append_left hj, value, List.getElem?_eq_getElem hj]
      rfl
    · rw [List.getElem?_map]
      rcases (u ++ w)[u.length + j]? with _ | _ | _ <;> simp
    · rw [List.getElem?_eq_none_iff] at h ⊢
      omega
    · rw [List.getElem?_eq_none_iff, List.length_map, List.length_append]
      omega
    · have h3 : run M q i s (u ++ w) (t + 1) = M.step (run M q i s (u ++ w) t) :=
        iterate_succ_apply' _ _ _
      exact holds_rules (h1 t) (h2 t) (h3 ▸ h1 (t + 1)) (h3 ▸ h2 (t + 1)) j
    · rw [Bool.eq_false_iff, Ne, h2, ← List.head?_eq_getElem?]
      rintro rfl
      exact Bool.false_ne_true (hg.symm.trans h)

end

end FTQCLean.Complexity.Tableau
