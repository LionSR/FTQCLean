/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Computability.Tableau

/-!
# The Cook–Levin theorem

Satisfiability of formulas in conjunctive normal form is NP-complete, also with at most three
literals in a clause. A problem in NP is decided by a check of certificates; the reduction maps an
instance to the formula of the runs of the stack machine of this check, with the certificate as the
unknown part of the input. The formula is computed in polynomial time, since it is a list of a fixed
number of clauses for each time and each entry of the stacks.

## Main statements

* `Complexity.isNPComplete_sat3`: satisfiability with at most three literals in a clause is
  NP-complete.
* `Complexity.isNPComplete_sat`: **satisfiability is NP-complete** (Cook 1971, Levin 1973).

## References

* S. A. Cook, *The complexity of theorem-proving procedures*, STOC 1971.
* L. A. Levin, *Universal sequential search problems*, Problems of Information Transmission 9
  (1973).
-/

open Turing

namespace FTQCLean.Complexity

open BitTime NormalMachine

namespace Tableau

variable {α : Type} {a : α → Bits}

theorem fast_clause {f g h : α → Literal} (hf : Fast a literalCode f) (hg : Fast a literalCode g)
    (hh : Fast a literalCode h) : Fast a (array 3 literalCode) fun x => ![f x, g x, h x] :=
  Fast.array fun i => match i with
    | 0 => hf
    | 1 => hg
    | 2 => hh

theorem fast_literal {f : α → ℕ} (hf : Fast a unary f) (b : Bool) :
    Fast a literalCode fun x => (f x, b) :=
  hf.pair (Fast.const b)

theorem fast_implies {f g h : α → ℕ} (hf : Fast a unary f) (hg : Fast a unary g)
    (hh : Fast a unary h) : Fast a (array 3 literalCode) fun x => implies (f x) (g x) (h x) :=
  fast_clause (fast_literal hf _) (fast_literal hg _) (fast_literal hh _)

theorem fast_oneOf {f g h : α → ℕ} (hf : Fast a unary f) (hg : Fast a unary g)
    (hh : Fast a unary h) : Fast a (array 3 literalCode) fun x => oneOf (f x) (g x) (h x) :=
  fast_clause (fast_literal hf _) (fast_literal hg _) (fast_literal hh _)

theorem fast_unit {f : α → ℕ} (hf : Fast a unary f) (b : Bool) :
    Fast a (array 3 literalCode) fun x => unit (f x, b) :=
  Fast.array fun _ => fast_literal hf b

section

variable {Q K G : Type} [Fintype Q] [Fintype K] [Fintype G]

theorem fast_name {t j : α → ℕ} (ht : Fast a unary t) (hj : Fast a unary j)
    (c : Q ⊕ K × Option G) : Fast a unary fun x => name (t x) (j x) c :=
  Fast₂.natPair.comp (Fast₂.natPair.comp ht hj) (Fast.const _)

theorem fast_inState {t : α → ℕ} (ht : Fast a unary t) (q : Q) :
    Fast a unary fun x => inState K G (t x) q :=
  fast_name ht (Fast.const 0) _

theorem fast_entry {t j : α → ℕ} (ht : Fast a unary t) (hj : Fast a unary j) (k : K)
    (o : Option G) : Fast a unary fun x => entry Q (t x) k (j x) o :=
  fast_name ht hj _

variable [DecidableEq K] (M : Machine Q K G)

theorem fast_moves {t j : α → ℕ} (ht : Fast a unary t) (hj : Fast a unary j) (q : Q) (k : K)
    (o : Option G) : Fast a cnf3Code fun x => moves M q k o (t x) (j x) := by
  have ht' : Fast a unary fun x => t x + 1 := Fast.succ.comp ht
  have hj' : Fast a unary fun x => j x + 1 := Fast.succ.comp hj
  have hq : Fast a unary fun x => inState K G (t x) q := fast_inState ht q
  unfold moves
  split_ifs
  · cases M.act q with
    | push g =>
      exact Fast₂.cons.comp (fast_implies hq hq (fast_entry ht' (Fast.const 0) _ _))
        (Fast.singleton (fast_implies hq (fast_entry ht hj _ _) (fast_entry ht' hj' _ _)))
    | pop =>
      exact Fast.singleton (fast_implies hq (fast_entry ht hj' _ _) (fast_entry ht' hj _ _))
    | keep =>
      exact Fast.singleton (fast_implies hq (fast_entry ht hj _ _) (fast_entry ht' hj _ _))
  · exact Fast.singleton (fast_implies hq (fast_entry ht hj _ _) (fast_entry ht' hj _ _))

theorem fast_rules {t j : α → ℕ} (ht : Fast a unary t) (hj : Fast a unary j) :
    Fast a cnf3Code fun x => rules M (t x) (j x) :=
  Fast.fixed_flatMap _ fun _ => Fast₂.cons.comp
    (fast_implies (fast_inState ht _) (fast_entry ht (Fast.const 0) _ _)
      (fast_inState (Fast.succ.comp ht) _)) (fast_moves M ht hj _ _ _)

/-- **The formula is computed in polynomial time** from the known part of the input, the length of
the unknown part and the number of steps, the last two in unary. -/
theorem fast_formula (q : Q) (i o : K) (s : Bool → G) (r : G → Bool) {u : α → List Bool}
    {L T : α → ℕ} (hu : Fast a (lists flag) u) (hL : Fast a unary L) (hT : Fast a unary T) :
    Fast a cnf3Code fun x => formula M q i o s r (u x) (L x) (T x) := by
  have hlen : Fast a unary fun x => (u x).length := (Fast.list_length flag).comp hu
  have hr : Fast a (lists unary) fun x => List.range (T x + 1) := Fast.range (Fast.succ.comp hT)
  have h1 : Fast₂ a unary cnf3Code fun _ j => others Q G i j :=
    Fast₂.mk (Fast.fixed_flatMap _ fun k => by
      split_ifs
      · exact Fast.nil
      · exact Fast.singleton (fast_unit (fast_entry (Fast.const 0) Fast.snd k none) true))
  have h2 : Fast₂ a unary (array 3 literalCode) fun x j =>
      unit (entry Q 0 i j (some (s (value (u x) j))), true) := by
    have hv : Fast (both a unary) flag fun p => value (u p.1) p.2 :=
      Fast₂.getD.comp ((Fast₂.get flag).comp (hu.comp Fast.fst) Fast.snd) (Fast.const false)
    refine Fast₂.mk ((hv.cond
      (fast_unit (fast_entry (Q := Q) (Fast.const 0) Fast.snd i (some (s true))) true)
      (fast_unit (fast_entry (Q := Q) (Fast.const 0) Fast.snd i (some (s false))) true)).of_eq
        fun p => ?_)
    cases value (u p.1) p.2 <;> rfl
  have h3 : Fast₂ a unary cnf3Code fun x j => unknown Q i s ((u x).length + j) := by
    have hj : Fast (both a unary) unary fun p : α × ℕ => (u p.1).length + p.2 :=
      Fast₂.add.comp (hlen.comp Fast.fst) Fast.snd
    exact Fast₂.mk (Fast₂.cons.comp (fast_oneOf (fast_entry (Fast.const 0) hj _ _)
      (fast_entry (Fast.const 0) hj _ _) (fast_entry (Fast.const 0) hj _ _))
      (Fast.singleton (fast_implies (fast_entry (Fast.const 0) hj _ _)
        (fast_entry (Fast.const 0) hj _ _) (fast_entry (Fast.const 0) (Fast.succ.comp hj) _ _))))
  have h4 : Fast₂ a unary (array 3 literalCode) fun x j =>
      unit (entry Q (G := G) 0 i ((u x).length + L x + j) none, true) :=
    Fast₂.mk (fast_unit (fast_entry (Fast.const 0) (Fast₂.add.comp
      (Fast₂.add.comp (hlen.comp Fast.fst) (hL.comp Fast.fst)) Fast.snd) _ _) _)
  have h5 : Fast₂ a unary cnf3Code fun x t => (List.range (T x + 1)).flatMap (rules M t) :=
    Fast₂.mk (Fast.flatMap (hr.comp Fast.fst)
      (Fast₂.mk (fast_rules M (Fast.snd.comp Fast.fst) Fast.snd)))
  have h6 : Fast a cnf3Code fun x => output Q o r (T x) :=
    Fast.fixed_flatMap _ fun g => by
      split_ifs
      · exact Fast.nil
      · exact Fast.singleton (fast_unit (fast_entry hT (Fast.const 0) o g) false)
  exact Fast₂.cons.comp (Fast.const _) (Fast₂.append.comp (Fast.flatMap hr h1)
    (Fast₂.append.comp (Fast.map (Fast.range hlen) h2)
      (Fast₂.append.comp (Fast.flatMap (Fast.range hL) h3)
        (Fast₂.append.comp (Fast.map hr h4)
          (Fast₂.append.comp (Fast.flatMap (Fast.range hT) h5) h6)))))

end

end Tableau

/-- **Every problem in NP reduces to satisfiability with at most three literals in a clause.** -/
theorem isNPHard_sat3 : IsNPHard cnf3Code Sat3 := by
  rintro α a A ⟨p, R, ⟨hR⟩, hA⟩
  obtain ⟨Q, K, G, _, _, _, _, M, q, i, o, s, r, C, hM⟩ := exists_machine hR
  let L (x : α) := p.eval (a x).length
  let T (x : α) := C * hR.time.eval (2 * (a x).length + 1 + L x)
  have hl : Fast a unary (length a) := Fast.input_length a
  have hL : Fast a unary L := (Fast.polynomial p).comp hl
  have hT : Fast a unary T := Fast₂.mul.comp (Fast.const C) ((Fast.polynomial hR.time).comp
    (Fast₂.add.comp (Fast.succ.comp (Fast₂.mul.comp (Fast.const 2) hl)) hL))
  have hu : Fast a (lists flag) fun x => pair (a x) [] :=
    (Fast.readBits.comp ((Fast.identity a).pair (Fast.const (b := raw) []))).change_input
      (g := id) fun _ => rfl
  refine ⟨fun x => Tableau.formula M q i o s r (pair (a x) []) (L x) (T x),
    (Tableau.fast_formula M q i o s r hu hL hT).machine, fun x => ?_⟩
  rw [hA x, Tableau.sat3_formula]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have h := hM (x, w) (T x) (Nat.mul_le_mul_left _ (monotone_eval _ (by
    rw [both, pair_length]
    exact Nat.add_le_add_left hw _)))
  have hx : pair (a x) [] ++ w = both a raw (x, w) := by simp [pair, both, raw]
  rw [Tableau.run, hx]
  generalize (M.step^[T x] _).2 o = l at h ⊢
  obtain ⟨g, rfl, hg⟩ := List.map_eq_singleton_iff.1 h
  rw [← hg]
  rfl

/-- **Satisfiability with at most three literals in a clause is NP-complete.** -/
theorem isNPComplete_sat3 : IsNPComplete cnf3Code Sat3 :=
  ⟨inNP_sat.of_reduces sat3_reduces_sat, isNPHard_sat3⟩

/-- **The Cook–Levin theorem**: satisfiability of formulas in conjunctive normal form is
NP-complete. -/
theorem isNPComplete_sat : IsNPComplete cnfCode Sat :=
  ⟨inNP_sat, isNPHard_sat3.of_reduces sat3_reduces_sat⟩

end FTQCLean.Complexity
