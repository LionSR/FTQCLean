/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
/-!
# Repeated measurements with faults (Section 12.2.3)

Gottesman, Section 12.2.3 (Shor error correction), repeats the measurement of a syndrome until
`t + 1` rounds in a row give the same value. This file proves that the value is then the value of
the state in one of these rounds, for an abstract kind of round: with at most `t` faults,
`(t + 1) ^ 2` rounds contain `t + 1` consecutive rounds with the same value, one of these rounds
has no fault, and the later rounds only add their own errors.

## Main definitions and statements

* `Rounds Rd h s M`: the operator `M` of a sequence of rounds with the outcomes `h` and `s`
  faults.
* `decide t h`: the value of the first `t + 1` consecutive equal outcomes in `h`.
* `Rounds.decide_eq`: the value decided is right.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.2.3.
-/

namespace HilbertMB

namespace StabKit

variable {O α J : Type} [DecidableEq O] [Fintype α] [DecidableEq α]

/-- **A sequence of rounds** with the outcomes `h`, `s` faults and the operator `M`, for rounds
described by `Rd`: faults, outcome, operator. -/
inductive Rounds (Rd : ℕ → O → Matrix α α ℂ → Prop) : List O → ℕ → Matrix α α ℂ → Prop
  /-- No round. -/
  | nil : Rounds Rd [] 0 1
  /-- One more round. -/
  | snoc {h : List O} {s s' : ℕ} {M M' : Matrix α α ℂ} {o : O} (hr : Rounds Rd h s M)
      (h' : Rd s' o M') : Rounds Rd (h ++ [o]) (s + s') (M' * M)

/-- The state of the decision: the value decided, the value of the last round, and the number of
consecutive rounds before now with this value. -/
structure Tally (O : Type) where
  /-- The value decided. -/
  lock : Option O
  /-- The value of the last round. -/
  cur : Option O
  /-- The number of the last rounds with the same value. -/
  k : ℕ

/-- One step of the decision. -/
def Tally.step (t : ℕ) (T : Tally O) (o : O) : Tally O :=
  if T.lock.isSome then T else
    let k' := if T.cur = some o then T.k + 1 else 1
    ⟨if k' = t + 1 then some o else none, some o, k'⟩

/-- The state of the decision after the outcomes `h`. -/
def tally (t : ℕ) (h : List O) : Tally O :=
  h.foldl (Tally.step t) ⟨none, none, 0⟩

/-- **The value of the first `t + 1` consecutive equal outcomes** (Gottesman,
Section 12.2.3). -/
def decide (t : ℕ) (h : List O) : Option O :=
  (tally t h).lock

/-- The tally after one more outcome. -/
theorem tally_snoc (t : ℕ) (h : List O) (o : O) :
    tally t (h ++ [o]) = (tally t h).step t o := by
  rw [tally, List.foldl_append]
  rfl

/-- The invariant of the rounds: `S` is the number of errors and faults so far, `n` the number of
rounds, `w` the state. -/
def Inv (t : ℕ) (U : ℕ → Set (Matrix α J ℂ)) (B : O → ℕ → Set (Matrix α J ℂ))
    (R : O → Set (Matrix α J ℂ)) (n S : ℕ) (T : Tally O) (w : Matrix α J ℂ) : Prop :=
  w = 0 ∨ w ∈ U S ∧ ((∃ a, T.lock = some a ∧ w ∈ B a S) ∨ T.lock = none ∧ T.k ≤ t ∧
    (S < T.k → ∃ a, T.cur = some a ∧ w ∈ B a S) ∧ ∃ k₀ ≤ T.k, n ≤ S * (t + 1) + k₀ ∧
      (0 < k₀ → ∃ a, T.cur = some a ∧ w ∈ R a))

/-- **The value decided by `(t + 1) ^ 2` rounds is right** (Gottesman, Section 12.2.3). The states
with at most `s` errors are `U s`; the states obtained from a state of value `o` by at most `s`
errors are `B o s`; the states of value `o` are `R o`. -/
theorem Rounds.decide_eq {Rd : ℕ → O → Matrix α α ℂ → Prop} {t : ℕ}
    {U : ℕ → Set (Matrix α J ℂ)} {B : O → ℕ → Set (Matrix α J ℂ)} {R : O → Set (Matrix α J ℂ)}
    (h0 : ∀ o M s v, s ≤ t → Rd 0 o M → v ∈ U s → M * v ∈ B o s ∧ M * v ∈ R o)
    (hU : ∀ s' o M s v, s + s' ≤ t → Rd s' o M → v ∈ U s → M * v ∈ U (s + s'))
    (hB : ∀ s' o M s v a, s + s' ≤ t → Rd s' o M → v ∈ B a s → M * v ∈ B a (s + s'))
    (hR : ∀ o M v a, Rd 0 o M → v ∈ R a → o ≠ a → M * v = 0)
    {h : List O} {s : ℕ} {M : Matrix α α ℂ} (hr : Rounds Rd h s M) {s₀ : ℕ} (hs : s₀ + s ≤ t)
    {v : Matrix α J ℂ} (hv : v ∈ U s₀) (hn : h.length = (t + 1) * (t + 1)) :
    M * v = 0 ∨ ∃ o, decide t h = some o ∧ M * v ∈ B o (s₀ + s) := by
  have key : ∀ {h : List O} {s : ℕ} {M : Matrix α α ℂ}, Rounds Rd h s M → s₀ + s ≤ t →
      Inv t U B R h.length (s₀ + s) (tally t h) (M * v) := by
    intro h s M hr
    induction hr with
    | nil =>
      intro _
      rw [Matrix.one_mul]
      exact .inr ⟨hv, .inr ⟨rfl, Nat.zero_le _, fun h => absurd h (Nat.not_lt_zero _), 0, le_rfl,
        Nat.zero_le _, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
    | @snoc h s s' M M' o _ h' ih =>
      intro hs
      have hs' : s₀ + s + s' ≤ t := by omega
      rw [← add_assoc, tally_snoc, Matrix.mul_assoc, List.length_append, List.length_singleton]
      set S := s₀ + s with hS
      set w := M * v with hw
      set T := tally t h
      rcases ih (by omega) with h1 | ⟨h1, h2⟩
      · exact .inl (by rw [h1, Matrix.mul_zero])
      have hU' := hU s' o M' S w hs' h' h1
      rcases h2 with ⟨a, ha, hwa⟩ | ⟨hl, hk, hc, k₀, hk₀, hlen, hR₀⟩
      · refine .inr ⟨hU', .inl ⟨a, ?_, hB s' o M' S w a hs' h' hwa⟩⟩
        rw [Tally.step, ite_eq_left (by rw [ha]; rfl), ha]
      have hstep : T.step t o = ⟨if (if T.cur = some o then T.k + 1 else 1) = t + 1 then some o
          else none, some o, if T.cur = some o then T.k + 1 else 1⟩ := by
        rw [Tally.step, ite_eq_right (by rw [hl]; exact Bool.false_ne_true)]
      rw [hstep]
      set k' := if T.cur = some o then T.k + 1 else 1 with hk'
      have hk1 : k' ≤ t + 1 := by
        rw [hk']
        split_ifs <;> omega
      have hk2 : 1 ≤ k' := by
        rw [hk']
        split_ifs <;> omega
      have hk3 : ¬ k' = t + 1 → k' ≤ t := fun h => Nat.le_of_lt_succ (lt_of_le_of_ne hk1 h)
      rcases Nat.eq_zero_or_pos s' with rfl | hpos
      · obtain ⟨hB', hR'⟩ := h0 o M' S w hs' h' h1
        by_cases hz : 0 < k₀ ∧ T.cur ≠ some o
        · obtain ⟨a, ha, hwa⟩ := hR₀ hz.1
          refine .inl (hR o M' w a h' hwa fun h => hz.2 (by rw [ha, h]))
        refine .inr ⟨hU', ?_⟩
        by_cases hkt : k' = t + 1
        · exact .inl ⟨o, ite_eq_left hkt, hB'⟩
        · refine .inr ⟨ite_eq_right hkt, hk3 hkt, fun _ => ⟨o, rfl, hB'⟩, k₀ + 1, ?_, ?_,
            fun _ => ⟨o, rfl, hR'⟩⟩
          · change k₀ + 1 ≤ k'
            by_cases hcur : T.cur = some o
            · rw [hk', ite_eq_left hcur]
              omega
            · have : k₀ = 0 := Nat.eq_zero_of_not_pos fun h => hz ⟨h, hcur⟩
              omega
          · rw [add_zero]
            omega
      · have hBo : S < k' - 1 + s' → k' ≠ 1 ∨ t = 0 → S + s' < k' → M' * w ∈ B o (S + s') := by
          intro _ h3 h4
          by_cases hcur : T.cur = some o
          · rw [hk', ite_eq_left hcur] at h4
            obtain ⟨a, ha, hwa⟩ := hc (by omega)
            rw [hcur] at ha
            exact Option.some.inj ha ▸ hB s' o M' S w a hs' h' hwa
          · rw [hk', ite_eq_right hcur] at h4
            omega
        refine .inr ⟨hU', ?_⟩
        by_cases hkt : k' = t + 1
        · exact .inl ⟨o, ite_eq_left hkt, hBo (by omega) (by omega) (by omega)⟩
        · refine .inr ⟨ite_eq_right hkt, hk3 hkt, fun h4 => ⟨o, rfl, ?_⟩, 0, Nat.zero_le _, ?_,
            fun h => absurd h (Nat.not_lt_zero _)⟩
          · change S + s' < k' at h4
            exact hBo (by omega) (by omega) h4
          · have : (S + 1) * (t + 1) ≤ (S + s') * (t + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul S 1] at this
            omega
  rcases key hr hs with h1 | ⟨-, ⟨a, ha, hwa⟩ | ⟨-, hk, -, k₀, hk₀, hlen, -⟩⟩
  · exact .inl h1
  · exact .inr ⟨a, ha, hwa⟩
  · exfalso
    rw [hn] at hlen
    have : (s₀ + s) * (t + 1) ≤ t * (t + 1) := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul t 1] at hlen
    omega

end StabKit

end HilbertMB
