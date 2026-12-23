/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Binary

/-!
# Binary shifts by unary counts and exact scaling
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem Fast₂.bit : Fast₂ flag binary binary Nat.bit := by
  have hz := ((Fast.fst (a := flag) (b := binary)).not).and
    (Fast.isZero.comp (Fast.binary_size.comp Fast.snd))
  have hc := Fast₂.cons.comp (Fast.fst (a := flag)) (Fast.bits.comp Fast.snd)
  apply Fast₂.mk
  apply (hz.cond (Fast.const []) hc).change_output
  rintro ⟨v, n⟩
  cases v
  · by_cases h : n = 0
    · subst n
      rfl
    · simp [h, binary, Nat.size_eq_zero]
  · simp [binary]

theorem Fast.double : Fast binary binary (fun n => 2 * n) :=
  Fast₂.bit.comp (Fast.const false) (Fast.identity binary)

theorem Fast₂.divPow : Fast₂ binary unary binary (fun n j => n / 2 ^ j) := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 / 2 ^ i
  have h := Fast.fst (a := binary) (b := unary)
  have hz : Fast (both binary unary) binary (fun p => S p 0) := by simpa [S] using h
  have he (p : ℕ × ℕ) (i : ℕ) (_ : i < p.2) : S p i / 2 = S p (i + 1) := by
    unfold S
    rw [Nat.div_div_eq_div_mul, pow_succ]
  apply Fast₂.mk
  apply Fast.iterate (s := S) Fast.snd hz Fast.div2 he h.size
  intro p i _
  rw [binary_length, binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.div_le_self _ _)))

theorem Fast₂.mulPow : Fast₂ binary unary binary (fun n j => n * 2 ^ j) := by
  let S (p : ℕ × ℕ) (i : ℕ) := p.1 * 2 ^ i
  have h := Fast.fst (a := binary) (b := unary)
  have hz : Fast (both binary unary) binary (fun p => S p 0) := by simpa [S] using h
  have he (p : ℕ × ℕ) (i : ℕ) (_ : i < p.2) : 2 * S p i = S p (i + 1) := by
    unfold S
    rw [pow_succ, mul_comm 2, mul_assoc]
  have hr := ((Bound.const _ 4).mul (h.binary_bound.add Fast.snd.unary_bound.succ)).succ
  apply Fast₂.mk
  apply Fast.iterate (s := S) Fast.snd hz Fast.double he hr
  intro p i hi
  rw [binary_length]
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul_left
  exact (size_mul p.1 (2 ^ i)).trans
    (Nat.add_le_add_left (by rw [Nat.size_pow]; omega) _)

theorem Fast.power : Fast unary binary (fun i => 2 ^ i) := by
  apply (Fast₂.mulPow.comp (Fast.const 1) (Fast.identity unary)).of_eq
  simp

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
