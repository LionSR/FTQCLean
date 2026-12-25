/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Correction

/-!
# Repeated comparison of a sign

Let the columns `U 0, U 1, …` of `U` be states of a block such that the letters `o (x i)` of the
words `x` of `U q` have the sum `q`, and let the permutation `e q` in every column carry `U q` to
`U 0`. The program `calibrate` sends every combination of the `U q` to `U 0`. One fault leaves an
error in one column.

The program computes the sum three times. Each time the letters are added to a fresh word of sum
zero, so that the word reveals nothing else, and every column adds the letters of its own copy of
the word to a flag of its own. A fault can spoil all the flags of one round, but not those of the
other two. Between the rounds the block is corrected: otherwise one shift would change the later
sums. At the end every column applies `e` to the majority of its three flags.

The proof follows the states `U q ⊗ |φ⟩`, where `φ` is a word of flags. If `s` is the set of the
columns with a fault or an input error, then after a round the state has errors on `s`, and off `s`
all flags are right except those of at most `|s|` rounds (`counted`). After a correction the errors
of the block and the wrong rounds are together at most `|s|` in number (`settled`).
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] {L : Layout (fieldPorts p) X} [Occupied L]

/-- The words of sum zero. -/
def zeroSum (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] : LinearCode (ZMod p) I :=
  LinearMap.ker (∑ i, LinearMap.proj i : (I → ZMod p) →ₗ[ZMod p] ZMod p)

/-- The three flags of a column. -/
abbrev Flags (p : ℕ) := Fin 3 → ZMod p

/-- The letter which occurs at least twice. -/
def majority (g : Flags p) : ZMod p := if g 0 = g 1 then g 0 else g 2

/-- Add the letter `o x` of the block to the letter of the record. -/
def addLetter (o : X → ZMod p) : Equiv.Perm ((X × Flags p) × ZMod p) :=
  preserve fun z => Equiv.addRight (o z.1)

/-- Add the sum of the record to the flag `l`. -/
def addSum (l : Fin 3) : Decision I (X × Flags p) (ZMod p) := fun _ r =>
  (Equiv.refl X).prodCongr (Equiv.addRight (Pi.single l (∑ j, r j)))

/-- Apply `e` to the majority of the flags. -/
def applyMajority (e : ZMod p → Equiv.Perm X) : Equiv.Perm (X × Flags p) where
  toFun z := (e (majority z.2) z.1, z.2)
  invFun z := ((e (majority z.2)).symm z.1, z.2)
  left_inv _ := Prod.ext (Equiv.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Equiv.apply_symm_apply _ _) rfl

/-- Compute the sum of the letters `o` and add it to the flag `l`. -/
def flagSum (L : Layout (fieldPorts p) X) [Occupied L] (o : X → ZMod p) (l : Fin 3) :
    Program (polynomialAlphabet p) ((L.pair (registers p (Fin 3))).many I)
      ((L.pair (registers p (Fin 3))).many I) :=
  interact _ (cell p) (addSum l) (verified (zeroSum p I)) (addLetter o)

/-- Run `R` on the blocks while the flags wait. -/
def besideFlags (R : Program (polynomialAlphabet p) (L.many I) (L.many I)) :
    Program (polynomialAlphabet p) ((L.pair (registers p (Fin 3))).many I)
      ((L.pair (registers p (Fin 3))).many I) :=
  inParallel (R.seq (delay L I 0)) (delay _ I R.time) (by
    rw [delay_time, Program.seq_time, delay_time])

/-- Apply `e` to the majority of the flags and discard the flags. -/
def applyFlags (L : Layout (fieldPorts p) X) [Occupied L] (e : ZMod p → Equiv.Perm X) :
    Program (polynomialAlphabet p) ((L.pair (registers p (Fin 3))).many I) (L.many I) :=
  (applyAll _ I (applyMajority e)).seq (eraseRight L _ I)

/-- Compute the sum of the letters `o` three times and apply `e` to its value. -/
def calibrate (o : X → ZMod p) (e : ZMod p → Equiv.Perm X)
    (R : Program (polynomialAlphabet p) (L.many I) (L.many I)) :
    Program (polynomialAlphabet p) (L.many I) (L.many I) :=
  ((((((attachFresh L (blanks (registers p (Fin 3)) I)).seq (flagSum L o 0)).seq
    (besideFlags R)).seq (flagSum L o 1)).seq (besideFlags R)).seq (flagSum L o 2)).seq
      (applyFlags L e)

/-! ### Columns of a family of states -/

section

variable {J K Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {G : Alphabet (fieldPorts p)} {M : Layout (fieldPorts p) Y} {N : Layout (fieldPorts p) Z}

omit [Nonempty I] in
theorem window_column {s : Finset I} {U : Matrix (I → X) J ℂ} (u : K → J)
    {T : Matrix (I → X) K ℂ} (h : T ∈ Window s (U.submatrix id u)) :
    ∃ T' ∈ Window s U, T'.submatrix id u = T := by
  induction h using Submodule.span_induction with
  | mem T h =>
    obtain ⟨E, hE, rfl⟩ := h
    exact ⟨_, Submodule.subset_span ⟨E, hE, rfl⟩, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨A, ha, rfl⟩ := ha
    obtain ⟨B, hb, rfl⟩ := hb
    exact ⟨A + B, Submodule.add_mem _ ha hb, rfl⟩
  | smul c _ _ ha =>
    obtain ⟨A, ha, rfl⟩ := ha
    exact ⟨c • A, Submodule.smul_mem _ c ha, rfl⟩

omit [Nonempty I] in
/-- The columns with a fault do not depend on the state of the family. -/
theorem Moves.columns {P : Program G (M.many I) (N.many I)} {k n : ℕ} {U : Matrix (I → Y) J ℂ}
    {V : Matrix (I → Z) J ℂ} (h : Moves P k U V) (hn : n ≤ k) {A} (ha : P.act n A) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ (u : K → J) (t : Finset I) (T : Matrix (I → Y) K ℂ),
      t.card + n ≤ k → T ∈ Window t (U.submatrix id u) →
        A * T ∈ Window (s ∪ t) (V.submatrix id u) := by
  obtain ⟨s, hs, hm⟩ := h hn ha
  refine ⟨s, hs, fun u t T ht hT => ?_⟩
  obtain ⟨T, hT', rfl⟩ := window_column u hT
  exact pull_window (hm T ht hT') u

/-- Subspaces of states which depend on the sum and on the columns with errors. -/
abbrev Stage (p : ℕ) (I X : Type) := ZMod p → Finset I → Submodule ℂ (Matrix (I → X) Unit ℂ)

/-- With at most one fault or input error in total, `P` sends the states `S` to the states `S'`. -/
def Leads (P : Program G (M.many I) (N.many I)) (S : Stage p I Y) (S' : Stage p I Z) : Prop :=
  ∀ ⦃n A⦄, n ≤ 1 → P.act n A → ∃ s : Finset I, s.card ≤ n ∧ ∀ (q : ZMod p) (t : Finset I) T,
    t.card + n ≤ 1 → T ∈ S q t → A * T ∈ S' q (s ∪ t)

omit [Nonempty I] [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem Leads.seq {L : Layout (fieldPorts p) X} {P : Program G (M.many I) (N.many I)}
    {R : Program G (N.many I) (L.many I)} {S : Stage p I Y} {S' : Stage p I Z} {S'' : Stage p I X}
    (h : Leads P S S') (g : Leads R S' S'') : Leads (P.seq R) S S'' := by
  classical
  intro n A hn ha
  obtain ⟨a, b, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hs'⟩ := h (by omega) hb
  obtain ⟨t, ht, ht'⟩ := g (by omega) hc
  refine ⟨t ∪ s, (card_union_le _ _).trans (by omega), fun q d T hd hT => ?_⟩
  rw [Matrix.mul_assoc, Finset.union_assoc]
  exact ht' q _ _ (by have := card_union_le s d; omega) (hs' q d T (by omega) hT)

omit [Nonempty I] [DecidableEq I] [Fintype I] [Fintype X] [DecidableEq X] [DecidableEq Y]
  [Fintype Y] in
theorem mul_mem_span [Fintype (I → Y)] {A : Matrix (I → X) (I → Y) ℂ}
    {S : Set (Matrix (I → Y) J ℂ)} {K : Submodule ℂ (Matrix (I → X) J ℂ)}
    (h : ∀ T ∈ S, A * T ∈ K) {T} (hT : T ∈ Submodule.span ℂ S) : A * T ∈ K := by
  induction hT using Submodule.span_induction with
  | mem T hT => exact h T hT
  | zero => simp
  | add _ _ _ _ ha hb => exact Matrix.mul_add A _ _ ▸ K.add_mem ha hb
  | smul c _ _ ha => exact Matrix.mul_smul A c _ ▸ K.smul_mem c ha

omit [Nonempty I] in
/-- Decisions on records which need not agree: every column acts on its own version of the record,
and the versions differ only on the columns with errors. -/
theorem LocalDecisions.each {s t : Finset I} {f : Decision I X Y}
    {A : Matrix (I → X) (I → X × Y) ℂ} (h : LocalDecisions s f A)
    {U T : Matrix (I → X × Y) J ℂ} (hT : T ∈ Window t U) (K : Submodule ℂ (Matrix (I → X) J ℂ))
    (hh : ∀ (r : I → Y) (w : I → I → Y), (∀ i, Agrees (s ∪ t) r (w i)) →
      Window (s ∪ t) (Matrix.piKronecker (fun i => forwardMatrix (f i (w i))) * rows U r) ≤ K) :
    A * T ∈ K := by
  refine mul_mem_span ?_ hT
  rintro _ ⟨D, hd, rfl⟩
  rw [resolve]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [resolve_left, Matrix.mul_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rcases restrict_record hd v r with he | ⟨ha, he⟩
  · rw [he, Matrix.zero_mul, Matrix.mul_zero]
    exact K.zero_mem
  have hv := h v
  generalize cols A v = V at hv
  induction hv using Submodule.span_induction with
  | mem _ hB =>
    obtain ⟨B, hB, rfl⟩ := hB
    have hw (i : I) : ∃ w, Agrees (s ∪ t) r w ∧ (i ∉ s → B i = forwardMatrix (f i w)) := by
      by_cases hi : i ∈ s
      · exact ⟨r, fun _ _ => rfl, fun h => (h hi).elim⟩
      obtain ⟨w, hw, hb⟩ := hB i hi
      exact ⟨w, fun j hj => (ha j fun h => hj (mem_union_right _ h)).symm.trans
        (hw j fun h => hj (mem_union_left _ h)), fun _ => hb⟩
    choose w hw hb using hw
    refine hh r w hw ?_
    rw [← Matrix.mul_assoc, Matrix.piKronecker_mul]
    refine window_perm (fun i => f i (w i)) (fun i hi => ?_) _
    have he := he i fun h => hi (mem_union_right _ h)
    dsimp only at he
    rw [he, Matrix.mul_one, hb i fun h => hi (mem_union_left _ h)]
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [Matrix.add_mul]
    exact K.add_mem ha hb
  | smul c _ _ ha =>
    rw [Matrix.smul_mul]
    exact K.smul_mem c ha

end

/-! ### States of a block and its flags -/

/-- The state `U q` beside the word `φ` of flags. -/
def flagged (U : Matrix (I → X) (ZMod p) ℂ) (q : ZMod p) (φ : I → Flags p) :
    Matrix (I → X × Flags p) Unit ℂ :=
  besideFresh (U.submatrix id fun _ => q) (freshState φ)

/-- Off the columns `s`, the flags of the first `k` rounds are `q` and the later ones are `0`,
except for the rounds `E`. -/
def RightFlags (k : ℕ) (q : ZMod p) (φ : I → Flags p) (s : Finset I) (E : Finset (Fin 3)) : Prop :=
  ∀ i ∉ s, ∀ l ∉ E, φ i l = if l.val < k then q else 0

/-- The states after `k` rounds: errors on `s`, and at most `|s|` rounds with wrong flags. -/
def counted (U : Matrix (I → X) (ZMod p) ℂ) (k : ℕ) : Stage p I (X × Flags p) := fun q s =>
  Submodule.span ℂ {T | ∃ φ E, E.card ≤ s.card ∧ RightFlags k q φ s E ∧
    T ∈ Window s (flagged U q φ)}

/-- The states after a correction: wrong rounds and errors are together at most `|s|`. -/
def settled (U : Matrix (I → X) (ZMod p) ℂ) (k : ℕ) : Stage p I (X × Flags p) := fun q s =>
  Submodule.span ℂ {T | ∃ φ E r, r ⊆ s ∧ E.card + r.card ≤ s.card ∧ RightFlags k q φ s E ∧
    T ∈ Window r (flagged U q φ)}

variable {o : X → ZMod p} {e : ZMod p → Equiv.Perm X} {U : Matrix (I → X) (ZMod p) ℂ}

theorem attach_leads : Leads (attachFresh L (blanks (registers p (Fin 3)) I))
    (fun q s => Window s (U.submatrix id fun _ => q)) (settled U 0) := by
  intro n A hn ha
  obtain ⟨s, hs, hm⟩ := ((blanks_source (I := I) (registers p (Fin 3)) 1).live L U).columns hn ha
  refine ⟨s, hs, fun q t T ht hT => Submodule.subset_span ⟨fun _ => 0, ∅, s ∪ t, Subset.rfl,
    by simp, fun _ _ _ _ => rfl, hm (fun _ => q) t T ht hT⟩⟩

omit [Nonempty I] in
/-- The record of a round, given the value `r`: it is independent of the block, and it has the
sum `q`. -/
theorem record_rows (ho : ∀ x q, U x q ≠ 0 → ∑ i, o (x i) = q) (q : ZMod p) (φ : I → Flags p)
    (r : I → ZMod p) : ∃ c : ℂ, (∑ i, r i ≠ q → c = 0) ∧
      rows (couple (addLetter o) (besideFresh (flagged U q φ) (uniformColumn (zeroSum p I)))) r =
        c • flagged U q φ := by
  classical
  refine ⟨if ∑ i, r i = q then syndromeAmplitude (zeroSum p I).toAddSubgroup else 0,
    fun h => ite_eq_right h, ?_⟩
  ext x j
  rw [rows, Matrix.submatrix_apply, couple, perm_pull, Matrix.smul_apply, smul_eq_mul, mul_comm]
  change flagged U q φ x () * syndromeTarget (zeroSum p I).toAddSubgroup
    (fun i => r i + -o (x i).1) = flagged U q φ x () * _
  by_cases hx : U (fun i => (x i).1) q = 0
  · rw [show flagged U q φ x () = 0 from mul_eq_zero_of_left hx _, zero_mul, zero_mul]
  congr 1
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [Submodule.mem_toAddSubgroup, zeroSum, LinearMap.mem_ker]
  simp only [LinearMap.sum_apply, LinearMap.proj_apply, sum_add_distrib, sum_neg_distrib, ho _ q hx]
  rw [← sub_eq_add_neg, sub_eq_zero]

omit [Nonempty I] in
theorem flags_add (q : ZMod p) (φ a : I → Flags p) :
    Matrix.piKronecker (fun i => forwardMatrix ((Equiv.refl X).prodCongr (Equiv.addRight (a i)))) *
      flagged U q φ = flagged U q (φ + a) := by
  ext x j
  rw [perm_pull]
  change U _ q * (if (fun i => (x i).2 + -a i) = φ then 1 else 0) =
    U _ q * (if (fun i => (x i).2) = φ + a then 1 else 0)
  congr 1
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [funext_iff, funext_iff]
  exact forall_congr' fun i => add_neg_eq_iff_eq_add

/-- A round. Without faults and errors the flags `l` become `q`. Otherwise they are arbitrary. -/
theorem flagSum_leads (ho : ∀ x q, U x q ≠ 0 → ∑ i, o (x i) = q) (l : Fin 3) :
    Leads (flagSum (I := I) L o l) (settled U l) (counted U (l + 1)) := by
  intro n A hn ha
  obtain ⟨a, b, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act ha
  let W : Matrix (I → X × Flags p) (ZMod p × (I → Flags p)) ℂ :=
    Matrix.of fun x j => flagged U j.1 j.2 x ()
  obtain ⟨s, hs, hm⟩ := (Moves.seq ((verified_source (zeroSum p I)).live
    (L.pair (registers p (Fin 3))) W) (apply_moves _ (addLetter o) _)).columns (by omega) hb
  obtain ⟨d, hd, hD⟩ := feed_spread _ _ _ hc
  refine ⟨d ∪ s, (card_union_le _ _).trans (by omega), fun q t T ht hT => ?_⟩
  refine mul_mem_span ?_ hT
  rintro T ⟨φ, E, r, hr, hE, hφ, hT⟩
  rw [Matrix.mul_assoc]
  refine hD.each (hm (fun _ => (q, φ)) r T (by omega) hT) _ fun v w hw => ?_
  obtain ⟨c, hc, he⟩ := record_rows ho q φ v
  change Window _ (_ * rows (couple (addLetter o) (besideFresh (flagged U q φ) _)) v) ≤ _
  rw [he, Matrix.mul_smul]
  have hsub : d ∪ (s ∪ r) ⊆ d ∪ s ∪ t := by
    rw [union_assoc]
    exact union_subset_union Subset.rfl (union_subset_union Subset.rfl hr)
  by_cases hq : ∑ i, v i = q
  swap
  · rw [hc hq, zero_smul]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, _, rfl⟩
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  rw [show Matrix.piKronecker (fun i => forwardMatrix (addSum l i (w i))) * flagged U q φ = _ from
    flags_add (U := U) q φ fun i => Pi.single l (∑ j, w i j)]
  refine (window_join (t := d ∪ s ∪ t) (Submodule.smul_mem _ c (window_unit _ _))).trans
    fun T hT => Submodule.subset_span ⟨_, if d ∪ (s ∪ r) = ∅ then E else insert l E, ?_, ?_,
      (union_eq_right.mpr hsub) ▸ hT⟩
  · have h₁ := card_insert_le l E
    have h₂ := card_union_le d (s ∪ r)
    have h₃ := card_union_le s r
    have h₄ : t.card ≤ (d ∪ s ∪ t).card := card_le_card subset_union_right
    have h₅ := card_le_card hsub
    split_ifs with h
    · omega
    have := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    omega
  intro i hi m hm
  have hφ := hφ i fun h => hi (mem_union_right _ h)
  change φ i m + Pi.single (M := fun _ => ZMod p) l (∑ j, w i j) m = _
  by_cases hml : m = l
  · subst hml
    split_ifs at hm with h
    · have hv : v = w i := funext fun j => hw i j (h ▸ notMem_empty j)
      rw [Pi.single_eq_same, hφ m hm, ← hv, hq, ite_eq_right (lt_irrefl _), zero_add,
        ite_eq_left (Nat.lt_succ_self _)]
    exact (hm (mem_insert_self _ _)).elim
  have hm : m ∉ E := by
    split_ifs at hm
    · exact hm
    exact fun h => hm (mem_insert_of_mem h)
  rw [Pi.single_eq_of_ne hml, add_zero, hφ m hm]
  have := Fin.val_ne_of_ne hml
  exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

section

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [Nonempty I] in
theorem fresh_support {t : Finset I} {φ ψ : I → Y} {V : Matrix (I → Y) Unit ℂ}
    (h : V ∈ Window t (freshState φ)) (hv : V ψ () ≠ 0) : ∀ i ∉ t, ψ i = φ i := by
  intro i hi
  by_contra hn
  refine hv ?_
  clear hv
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨E, hE, rfl⟩ := h
    rw [fresh_column, Matrix.piKronecker_apply]
    exact prod_eq_zero (mem_univ i) (by rw [hE i hi, Matrix.one_apply_ne hn])
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Matrix.add_apply, ha, hb, zero_add]
  | smul c _ _ ha => rw [Matrix.smul_apply, ha, smul_zero]

omit [Nonempty I] in
theorem fresh_induction {s : Finset I} {A : Matrix (I → X) Unit ℂ} {B : Matrix (I → Y) Unit ℂ}
    {T : Matrix (I → X × Y) Unit ℂ} (h : T ∈ Window s (besideFresh A B))
    (K : Submodule ℂ (Matrix (I → X × Y) Unit ℂ))
    (hK : ∀ V ∈ Window s A, ∀ W ∈ Window s B, besideFresh V W ∈ K) : T ∈ K := by
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨c, E, F, he, hm⟩ := split_columns D s hD
  rw [hm, Matrix.sum_mul]
  refine K.sum_mem fun z _ => ?_
  have h := hK _ (Submodule.subset_span ⟨E z, fun i hi => (he z i hi).1, rfl⟩)
    _ (Submodule.subset_span ⟨F z, fun i hi => (he z i hi).2, rfl⟩)
  have hz : besideFresh (Matrix.piKronecker (E z) * A) (Matrix.piKronecker (F z) * B) =
      Matrix.piKronecker (fun i => E z i ⊗ₖ F z i) * besideFresh A B :=
    zip_apply (E z) (F z) A (B.submatrix id fun _ => ())
  rw [Matrix.smul_mul, ← hz]
  exact K.smul_mem _ h

omit [Nonempty I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] in
theorem fresh_sum [Fintype (I → Y)] (A : Matrix (I → X) Unit ℂ) (B : Matrix (I → Y) Unit ℂ) :
    besideFresh A B = ∑ ψ, B ψ () • besideFresh A (freshState ψ) := by
  have h (B : Matrix (I → Y) Unit ℂ) (x j) :
      besideFresh A B x j = A (fun i => (x i).1) j * B (fun i => (x i).2) () := rfl
  ext x j
  simp only [Matrix.sum_apply, Matrix.smul_apply, h, freshState, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact mul_comm _ _

end

/-- A correction. Without faults it removes the errors of the block, and only the flags of the
columns with errors change. -/
theorem besideFlags_leads {R : Program (polynomialAlphabet p) (L.many I) (L.many I)}
    (hR : Moves R 1 U U) (hc : Corrects R 1 U U) (k : ℕ) :
    Leads (besideFlags R) (counted U k) (settled U k) := by
  intro n A hn ha
  obtain ⟨F, hf, rfl⟩ := Program.route_act ha
  obtain ⟨a, b, C, D, rfl, hC, hD, rfl⟩ := Program.par_act hf
  obtain ⟨s, hs, hm⟩ := (hR.seq (delay_moves (L := L) 0 U)).columns (K := Unit) (by omega) hC
  obtain ⟨r, hr, hr'⟩ := delay_spread (J := Unit) _ hD
  refine ⟨s ∪ r, (card_union_le _ _).trans (by omega), fun q t T ht hT => mul_mem_span ?_ hT⟩
  rintro T ⟨φ, E, hE, hφ, hT⟩
  have key (V : Matrix (I → X) Unit ℂ) (W : Matrix (I → Flags p) Unit ℂ) :
      (C ⊗ₖ D).submatrix (Wiring.separate L (registers p (Fin 3)) I).basis
        (Wiring.separate L (registers p (Fin 3)) I).basis * besideFresh V W =
        besideFresh (C * V) (D * W) :=
    congrArg (fun M => M.submatrix id fun _ : Unit => ((), ())) (paired_mul C D V W)
  rcases Nat.eq_zero_or_pos (a + b) with h₀ | h₀
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    refine mul_mem_span (S := {T | ∃ V ∈ Window t (U.submatrix id fun _ => q),
      ∃ W ∈ Window t (freshState φ), T = besideFresh V W}) ?_ (fresh_induction hT _
        fun V hV W hW => Submodule.subset_span ⟨V, hV, W, hW, rfl⟩)
    rintro _ ⟨V, hV, W, hW, rfl⟩
    obtain ⟨V, hV', rfl⟩ := window_column _ hV
    obtain ⟨z, hz⟩ := hc.then (delay_moves (L := L) (k := 1) 0 U) hC t (by omega) V hV'
    have hz : C * V.submatrix id (fun _ => q) = z • U.submatrix id fun _ => q :=
      congrArg (fun M => M.submatrix id fun _ : Unit => q) hz
    have hW := hr' _ _ hW
    rw [empty_union] at hW
    rw [key, hz]
    generalize D * W = W at hW
    have hs (V : Matrix (I → X) Unit ℂ) : besideFresh (z • V) W = z • besideFresh V W := by
      ext x j
      exact mul_assoc _ _ _
    rw [hs, fresh_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ψ _ => ?_)
    by_cases hψ : W ψ () = 0
    · rw [hψ, zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ, E, ∅, empty_subset _, ?_, ?_,
      window_unit _ _⟩)
    · have := card_le_card (subset_union_right : t ⊆ s ∪ ∅ ∪ t)
      rw [card_empty]
      omega
    intro i hi l hl
    have hi : i ∉ t := fun h => hi (mem_union_right _ h)
    rw [fresh_support hW hψ i hi]
    exact hφ i hi l hl
  obtain rfl : t = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨c, rfl⟩ := empty_window hT
  rw [Matrix.mul_smul, flagged, key]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, E, s ∪ r, subset_union_left, ?_,
    fun i _ => hφ i (notMem_empty i), ?_⟩)
  · rw [union_empty]
    simpa using hE
  have h₁ := hm (fun _ => q) ∅ _ (by simpa using by omega) (window_unit _ _)
  have h₂ := hr' _ _ (window_unit (freshState φ) ∅)
  rw [union_empty] at h₁ h₂
  exact zip_window h₁ h₂

omit [Fact p.Prime] in
theorem majority_eq {g : Flags p} {q : ZMod p} {E : Finset (Fin 3)} (hE : E.card ≤ 1)
    (h : ∀ l ∉ E, g l = q) : majority g = q := by
  have hn {a b : Fin 3} (hab : a ≠ b) (ha : a ∈ E) : g b = q :=
    h b fun hb => hab (card_le_one.mp hE a ha b hb)
  unfold majority
  by_cases h₀ : 0 ∈ E
  · split_ifs with he
    · rw [he, hn (by decide) h₀]
    exact hn (by decide) h₀
  rw [h 0 h₀]
  split_ifs with he
  · rfl
  by_cases h₁ : 1 ∈ E
  · exact hn (by decide) h₁
  exact (he (h 1 h₁).symm).elim

/-- The end. Off the columns with errors the majority of the flags is `q`. -/
theorem applyFlags_leads (he : ∀ x q, U (fun i => (e q).symm (x i)) q = U x 0) :
    Leads (applyFlags (I := I) L e) (counted U 3) fun _ s =>
      Window s (U.submatrix id fun _ => 0) := by
  intro n A hn ha
  obtain ⟨a, b, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hm⟩ := window_batch (J := Unit) _ (fun _ => forward_gram (applyMajority e))
    (fun _ => reversible_line (L.pair (registers p (Fin 3))) (applyMajority e)) hb
  obtain ⟨r, hr, hr'⟩ := erase_cols _ _ hc
  refine ⟨r ∪ s, (card_union_le _ _).trans (by omega), fun q t T ht hT => mul_mem_span ?_ hT⟩
  rintro T ⟨φ, E, hE, hφ, hT⟩
  rw [Matrix.mul_assoc, resolve]
  have hB := hm _ _ hT
  have hw : Matrix.piKronecker (fun _ : I => forwardMatrix (applyMajority e)) * flagged U q φ ∈
      Window t (flagged U 0 φ) := by
    let f (a : I → ZMod p) (i : I) : Equiv.Perm (X × Flags p) :=
      (e (a i)).prodCongr (Equiv.refl _)
    have h₁ : Matrix.piKronecker (fun _ : I => forwardMatrix (applyMajority e)) * flagged U q φ =
        Matrix.piKronecker (fun i => forwardMatrix (f (fun i => majority (φ i)) i)) * flagged U q
            φ := by
      ext x j
      rw [perm_pull, perm_pull]
      change U _ q * (if (fun i => (x i).2) = φ then 1 else 0) =
        U _ q * (if (fun i => (x i).2) = φ then 1 else 0)
      split_ifs with h
      · subst h
        rfl
      rw [mul_zero, mul_zero]
    have h₂ : Matrix.piKronecker (fun i : I => forwardMatrix (f (fun _ => q) i)) * flagged U q φ =
        flagged U 0 φ := by
      ext x j
      rw [perm_pull]
      exact congrArg (· * freshState φ (fun i => (x i).2) ()) (he (fun i => (x i).1) q)
    rw [h₁, ← h₂]
    refine window_perm (f fun _ => q) (fun i hi => ?_) _
    simp only [f, majority_eq (hE.trans (by omega)) fun l hl =>
      (hφ i hi l hl).trans (ite_eq_left l.isLt)]
  have hB := window_join hw hB
  refine Submodule.sum_mem _ fun v _ => ?_
  rcases hr' v with hv | ⟨D, hD, hv⟩
  · rw [hv, Matrix.zero_mul]
    exact Submodule.zero_mem _
  rw [hv, union_assoc]
  refine window_site hD (window_mono ?_ _ (keep_rows hB v))
  exact union_subset (union_subset_union Subset.rfl Subset.rfl) subset_union_right

theorem calibrate_moves {R : Program (polynomialAlphabet p) (L.many I) (L.many I)}
    (ho : ∀ x q, U x q ≠ 0 → ∑ i, o (x i) = q)
    (he : ∀ x q, U (fun i => (e q).symm (x i)) q = U x 0)
    (hR : Moves R 1 U U) (hc : Corrects R 1 U U) {n : ℕ} (hn : n ≤ 1) {A}
    (ha : (calibrate o e R).act n A) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ (q : ZMod p) (t : Finset I) (T : Matrix (I → X) Unit ℂ),
      t.card + n ≤ 1 → T ∈ Window t (U.submatrix id fun _ => q) →
        A * T ∈ Window (s ∪ t) (U.submatrix id fun _ => 0) :=
  ((((((attach_leads.seq (flagSum_leads ho 0)).seq (besideFlags_leads hR hc 1)).seq
    (flagSum_leads ho 1)).seq (besideFlags_leads hR hc 2)).seq (flagSum_leads ho 2)).seq
      (applyFlags_leads he)) hn ha

/-- A source of a combination of the columns of `U`, followed by `calibrate`, is a source of the
column `0`. -/
theorem calibrate_source {R : Program (polynomialAlphabet p) (L.many I) (L.many I)}
    (ho : ∀ x q, U x q ≠ 0 → ∑ i, o (x i) = q)
    (he : ∀ x q, U (fun i => (e q).symm (x i)) q = U x 0)
    (hR : Moves R 1 U U) (hc : Corrects R 1 U U)
    {P : Program (polynomialAlphabet p) (vacuum p) (L.many I)} {c : Matrix (ZMod p) Unit ℂ}
    (hP : Source P (U * c) 1) :
    Source (P.seq (calibrate o e R)) (U.submatrix id fun _ => 0) 1 := by
  intro n A hn ha
  obtain ⟨a, b, B, C, rfl, hb, hc', rfl⟩ := Program.seq_act ha
  obtain ⟨t, ht, hB⟩ := hP (by omega) hb
  obtain ⟨s, hs, hm⟩ := calibrate_moves ho he hR hc (by omega) hc'
  refine ⟨s ∪ t, (card_union_le _ _).trans (by omega), mul_mem_span ?_ hB⟩
  rintro _ ⟨E, hE, rfl⟩
  have h : U * c = ∑ q, c q () • U.submatrix id fun _ => q := by
    ext x j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    exact sum_congr rfl fun q _ => mul_comm _ _
  rw [h, Matrix.mul_sum, Matrix.mul_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul]
  exact Submodule.smul_mem _ _ (hm q t _ (by omega) (Submodule.subset_span ⟨E, hE, rfl⟩))

end

end FTQCLean.AharonovBenOr.PolynomialMachine
