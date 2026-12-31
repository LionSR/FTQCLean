/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.BathMemory

/-!
# Repeated discrimination with a fixed recovery

Suppose a basis test distinguishes two basis inputs after a channel.
Measuring the same test and preparing the corresponding input after
every use makes the testing advantage the product of the one-step
advantages. The computation allows a different channel at every use.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A classical symbol represented by a computational basis state. -/
def letter (x : A) : Matrix A A ℂ := Matrix.single x x 1

omit [Fintype A] in
theorem letter_pos (x : A) : (letter x).PosSemidef := by
  have he : letter x =
      Matrix.single x (0 : Fin 1) (1 : ℂ) * (Matrix.single x (0 : Fin 1) (1 : ℂ))ᴴ := by
    simp [letter, Matrix.single_mul_single_same]
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

omit [Fintype A] in
theorem letter_le [Finite A] (x : A) : letter x ≤ 1 := by
  let _ := Fintype.ofFinite A
  rw [← Matrix.sum_single_one]
  exact Finset.single_le_sum (f := letter)
    (fun i _ ↦ nonneg_iff_posSemidef.mpr (letter_pos i)) (Finset.mem_univ x)

theorem letter_trace (x : A) : (letter x).trace = 1 := trace_single_eq_same _ _

/-- Return the measured letter x if it is seen, and y otherwise. -/
def regenerate (x y : A) : KrausFamily A A :=
  ⟨A, fun i ↦ Matrix.single (if i = x then x else y) i 1⟩

theorem regenerate_tp (x y : A) : (regenerate x y).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  simpa [regenerate, KrausFamily.effect, Matrix.single_mul_single_same] using!
    (Matrix.sum_single_one (m := A) (α := ℂ))

private theorem regenerate_apply (x y : A) {X : Matrix A A ℂ} (ht : X.trace = 0) :
    (regenerate x y).map X = X x x • (letter x - letter y) := by
  have he (i : A) :
      (regenerate x y).op i * X * ((regenerate x y).op i)ᴴ =
        X i i • letter y + (if i = x then X x x • (letter x - letter y) else 0) := by
    by_cases h : i = x
    · subst i
      simp [regenerate, Matrix.single_mul_mul_single, smul_sub, letter]
    · simp [regenerate, Matrix.single_mul_mul_single, letter, h]
  change ∑ i : A, (regenerate x y).op i * X * ((regenerate x y).op i)ᴴ = _
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change X.trace • letter y + _ = _
  rw [ht, zero_smul, zero_add]


private theorem regenerate_run {x y : A} (hxy : x ≠ y)
    {N : ℕ → KrausFamily A A} (hn : ∀ t, (N t).IsTP) (T : ℕ) :
    let U := run (fun _ ↦ regenerate x y) N (letter x - letter y) T
    U.trace = 0 ∧ U x x =
      ∏ t ∈ Finset.range T, (N t).map (letter x - letter y) x x := by
  induction T with
  | zero =>
    change (letter x - letter y).trace = 0 ∧ (letter x - letter y) x x = _
    rw [trace_sub, letter_trace, letter_trace]
    simp [letter, Ne.symm hxy]
  | succ t ih =>
    obtain ⟨ht, he⟩ := ih
    rw [run]
    constructor
    · rw [KrausFamily.trace_map (hn t), KrausFamily.trace_map (regenerate_tp x y), ht]
    · rw [regenerate_apply x y ht, map_smul, Matrix.smul_apply, smul_eq_mul, he,
        Finset.prod_range_succ]

/-- Exact error of the recovery, for arbitrary choices of the noise
channels. The measuring effect is the first letter. -/
theorem regeneration {x y : A} (hxy : x ≠ y)
    {N : ℕ → KrausFamily A A} (hn : ∀ t, (N t).IsTP) (T : ℕ) :
    1 - 2 * bitError (letter x) (run (fun _ ↦ regenerate x y) N (letter x) T)
      (run (fun _ ↦ regenerate x y) N (letter y) T) =
      (∏ t ∈ Finset.range T, (N t).map (letter x - letter y) x x).re := by
  rw [← (regenerate_run hxy hn T).2, run_sub, Matrix.sub_apply, Complex.sub_re, bitError]
  unfold letter
  rw [trace_single_mul, trace_single_mul, one_smul, one_smul]
  ring


/-- The basis index obtained by repeating one bit. -/
def repeated (i : Q) : (n : ℕ) → Wires n
  | 0 => ()
  | n + 1 => (i, repeated i n)

theorem repeated_ne {n : ℕ} (hn : 0 < n) : repeated 0 n ≠ repeated 1 n := by
  cases n with
  | zero => contradiction
  | succ k =>
    intro he
    exact zero_ne_one (congrArg (Prod.fst (α := Q) (β := Wires k)) he)

open scoped Kronecker in
theorem repeated_test (K : KrausFamily Q Q) (i j : Q) (n : ℕ) :
    (noise K n).map (letter (repeated i n)) (repeated j n) (repeated j n) =
      (K.map (letter i) j j) ^ n := by
  induction n with
  | zero =>
    change (KrausFamily.single (1 : Matrix Unit Unit ℂ)).map (letter ()) () () = _
    simp [KrausFamily.map_single, letter]
  | succ n ih =>
    have he : letter (i, repeated i n) = letter i ⊗ₖ letter (repeated i n) := by
      rw [letter, letter, letter, single_kronecker_single, one_mul]
    change (K.prod (noise K n)).map (letter (i, repeated i n))
      (j, repeated j n) (j, repeated j n) = _
    rw [he, KrausFamily.map_prod, kronecker_apply, ih, pow_succ']

end

end Reliability.Bath
