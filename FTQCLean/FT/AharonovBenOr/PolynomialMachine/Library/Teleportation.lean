/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Library
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Simulation

/-!
# Teleportation through an encoded register

`relay P e f` attaches the output of the source `P`, applies the permutation `e` in every column,
reads the letters of the input as a record, corrects the new register with the permutations `f`, and
discards the record. The new register carries the result.

`effective_encoded` is the condition for a record which is itself an encoded word: every column
decodes the record for itself, and the correction must give the same state for every logical value
of the record.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J K J' K' X Y X' : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype X'] [DecidableEq X']

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Operations on the logical values of two encoded registers. -/
theorem paired_pre [Fintype J] [Fintype K] (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) K ℂ)
    (A : Matrix J J' ℂ) (B : Matrix K K' ℂ) :
    paired (U * A) (V * B) = paired U V * (A ⊗ₖ B) := by
  ext x j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (U * A) (fun i => (x i).1) j.1 * (V * B) (fun i => (x i).2) j.2 = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _

omit [Fintype Y] [DecidableEq Y] in
/-- A register whose record is encoded by `B`. The correction `f` only depends on the logical value
of the record, also after `k` letters of the record are changed. -/
theorem effective_encoded [Fintype J'] [Fintype K] {A : Matrix (I → X) J' ℂ}
    {B : Matrix (I → Y) K ℂ} {W : Matrix (J' × K) J ℂ} {V : Matrix (I → X) J ℂ}
    {f : Decision I X Y} {g : K → Equiv.Perm X} {k : ℕ}
    (hB : ∀ r a, B r a ≠ 0 → ∀ s : Finset I, s.card ≤ k → ∀ w, Agrees s r w → ∀ i, f i w = g a)
    (hV : ∀ a, ∃ c : ℂ, Matrix.piKronecker (fun _ : I => forwardMatrix (g a)) *
      (A * W.submatrix (fun x => (x, a)) id) = c • V) :
    Effective f k (paired A B * W) V := by
  intro s hs r
  have hr : rows (paired A B * W) r = ∑ a, B r a • (A * W.submatrix (fun x => (x, a)) id) := by
    ext x j
    rw [rows, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type_right,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change A x b * B r a * W (b, a) j = B r a * (A x b * W (b, a) j)
    ring
  by_cases h : ∀ a, B r a = 0
  · refine Or.inl ?_
    rw [hr]
    exact Finset.sum_eq_zero fun a _ => by rw [h a, zero_smul]
  obtain ⟨a, ha⟩ := not_forall.mp h
  refine Or.inr ⟨fun i _ w hw => ?_, ?_⟩
  · rw [hB r a ha s hs w hw, hB r a ha ∅ (by simp) r fun _ _ => rfl]
  rw [hr, Matrix.mul_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Matrix.mul_smul]
  by_cases hb : B r b = 0
  · rw [hb, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨c, hc⟩ := hV b
  have hd : decided f r = Matrix.piKronecker fun _ : I => forwardMatrix (g b) :=
    congrArg Matrix.piKronecker (funext fun i =>
      congrArg forwardMatrix (hB r b hb ∅ (by simp) r (fun _ _ => rfl) i))
  rw [hd, hc]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (window_unit _ _))

/-- A source followed by a program. -/
theorem Source.then {G : Alphabet (fieldPorts p)} {L : Layout (fieldPorts p) X}
    {M : Layout (fieldPorts p) Y} {P : Program G (vacuum p) (L.many I)}
    {R : Program G (L.many I) (M.many I)} {U : Matrix (I → X) Unit ℂ} {V : Matrix (I → Y) Unit ℂ}
    {k : ℕ} (h : ∀ ⦃n A⦄, n ≤ k → P.act n A → ∃ s : Finset I, s.card ≤ n ∧ A ∈ Window s U)
    (g : Moves R k U V) ⦃n A⦄ (hn : n ≤ k) (ha : (P.seq R).act n A) :
    ∃ s : Finset I, s.card ≤ n ∧ A ∈ Window s V := by
  obtain ⟨a, b, B, C, rfl, hb, hc, rfl⟩ := Program.seq_act ha
  obtain ⟨s, hs, hm⟩ := h (by omega) hb
  obtain ⟨t, ht, hm'⟩ := g (by omega) hc
  exact ⟨t ∪ s, (card_union_le _ _).trans (by omega), hm' _ (by omega) hm⟩

variable [Nonempty I] {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {L' : Layout (fieldPorts p) X'} [Occupied L] [Occupied M] [Occupied L']

/-- Attach a fresh register, couple it to the input, and read the input as a record. -/
def relay (P : Program (polynomialAlphabet p) (vacuum p) (L.many I)) (e : Equiv.Perm (X × Y))
    (f : Decision I X Y) : Program (polynomialAlphabet p) (M.many I) (L.many I) :=
  (((attachFresh M P).route ((Wiring.refl M).many (I := I))
    ((Wiring.flip L M).many (I := I))).seq (applyAll (L.pair M) I e)).seq (feed L M f)

theorem relay_moves {P : Program (polynomialAlphabet p) (vacuum p) (L.many I)}
    {V : Matrix (I → X) Unit ℂ} {k : ℕ} (hp : Source P V k) (e : Equiv.Perm (X × Y))
    {f : Decision I X Y} {U : Matrix (I → Y) J ℂ} {T : Matrix (I → X) J ℂ}
    (h : Effective f k (couple e (Matrix.of fun x j =>
      V (fun i => (x i).1) () * U (fun i => (x i).2) j)) T) :
    Moves (relay (M := M) P e f) k U T := by
  have h₁ := Moves.route (hp.live M U) (Wiring.refl M) (Wiring.flip L M)
  have h₂ : (besideFresh U V).submatrix
      (fun (x : I → X × Y) i => (Wiring.flip L M).basis (x i)) id =
      Matrix.of fun x j => V (fun i => (x i).1) () * U (fun i => (x i).2) j := by
    ext x j
    exact mul_comm _ _
  rw [h₂] at h₁
  exact Moves.seq (Moves.seq h₁ (apply_moves (L.pair M) e _)) (feed_moves L M f h)

/-- A program on the first of two registers, while the second one waits. -/
def whileWaiting (P : Program (polynomialAlphabet p) (L.many I) (L'.many I))
    (M : Layout (fieldPorts p) Y) [Occupied M] :
    Program (polynomialAlphabet p) ((L.pair M).many I) ((L'.pair M).many I) :=
  inParallel (P.seq (delay L' I 0)) (delay M I P.time) (by
    rw [delay_time, Program.seq_time, delay_time])

omit [Occupied L] in
theorem Moves.whileWaiting {P : Program (polynomialAlphabet p) (L.many I) (L'.many I)} {k : ℕ}
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → X') J ℂ} (h : Moves P k U V)
    (M : Layout (fieldPorts p) Y) [Occupied M] (W : Matrix (I → Y) K ℂ) :
    Moves (PolynomialMachine.whileWaiting P M) k (paired U W) (paired V W) :=
  Moves.parallel (Moves.seq h (delay_moves 0 V)) (delay_moves P.time W) _

end

end FTQCLean.AharonovBenOr.PolynomialMachine
