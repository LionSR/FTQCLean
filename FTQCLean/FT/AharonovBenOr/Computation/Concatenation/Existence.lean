/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.OneLevel
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerCode

/-!
# Quantum computation codes exist

The polynomial code on thirteen sites over the field of 17 elements,
concatenated with itself, gives quantum computation codes in the sense
of Definition 20 of Aharonov and Ben-Or, which correct any given number
of spreads.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

open Target

variable {Q S : Ports} {G : Alphabet Q} {c : Code Q S} {m : ℕ}

/-- One level of data gives quantum computation codes that correct `N` spreads, for every `N`. The
spread clauses hold as printed. -/
theorem Level.exists_code [Nonempty Q] {W : SetUp Q} (L : Level G.clocked c m)
    (hW : W.Valid) (hG : Letters G W) {fresh : Script G.clocked start one} (hf : fresh.Timed)
    (hf' : Performs fresh (1 : Act Q start start) (loadWord (A := one) fun _ => W.blank))
    {d : Script G.clocked S S} (hd : d.Timed) (hd' : Performs d c.embed (Code.repeat Q S))
    {play : W.letters → Script G.clocked W.arity W.arity} (hp : ∀ g, (play g).Timed)
    (hp' : ∀ g, Performs (play g) (1 : Act Q W.arity W.arity) g.val.val) {N : ℕ} (hN : 0 < N) :
    ∃ (B : Ports) (ℓ : ℕ), 1 < ℓ ∧ ∃ c : Definition20 G W B (N * ℓ) ℓ, c.Stepwise := by
  have : Nonempty S := c.nonempty
  let r := Fintype.card W.arity * N + N * spreadSize S N N
  have hr : r < 2 ^ (r + 1) := (Nat.lt_succ_self r).trans Nat.lt_two_pow_self
  refine ⟨region S (N + 1) (block S r), spreadSize S N N, ?_, _,
    L.towerCode_stepwise hW hG hf hf' hd hd' hp
    hp' hN ((Nat.lt_succ_self N).trans Nat.lt_two_pow_self)
    ((Nat.le_add_right _ _).trans_lt hr) ((Nat.le_add_left _ _).trans_lt hr)⟩
  exact (Nat.one_lt_pow (Nat.succ_ne_zero N) c.longer).trans_le (Nat.le_mul_of_pos_left _ hN)

namespace PolynomialBase.Thirteen

attribute [local instance] TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime

/-- There is a finite universal set of gates on letters of dimension 17 with quantum
computation codes, in the sense of Definition 20, that correct `N` spreads, for every `N`. -/
theorem exists_code {N : ℕ} (hN : 0 < N) : ∃ (B : Ports) (ℓ : ℕ), 1 < ℓ ∧
    ∃ c : Definition20 (alphabet (primeSetUp 17)) (primeSetUp 17) B (N * ℓ) ℓ, c.Stepwise := by
  obtain ⟨m, t, w, c, v, d, P, hv, hc, hr, hd, hd', hP, hs⟩ := one_level
  let L : Level (hardware 17) c m :=
    { book := P, rule := hP, time := t, width := w, schedule := hs, recovery := v, timed := hv
      corrects := hc, range := hr }
  refine L.exists_code setUp_valid primeSetUp_letters (fresh_timed 17) (fun M => ?_) hd hd'
    (play := play) (fun g => play_timed g) (fun g M => ?_) hN
  · rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    exact fresh_ideal 17 M
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  exact play_ideal g M

end PolynomialBase.Thirteen

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
