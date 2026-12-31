/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.CyclePrice
import FTQCLean.FT.Reliability.Storage.FreshQubits

/-!
# Lower bounds on the supply of fresh qubits

A vertex is a possible input gauge dimension. Each ordered pair of
vertices has a price, the minimum number of fresh qubits for a single
transition. A potential on the vertices gives a lower bound p/q per
round. It applies to arbitrary coherent storage with free final decoding.
The possible saving from the initial and final conditions is at most
the number of qubits required to compress the final gauge into the
initial one.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {N : KrausFamily X X} {g b k p q : ℕ} {ks : List ℕ}

/-- The domain of the one-channel profile. -/
abbrev Gauge (A : Type) [Fintype A] [DecidableEq A] (N : KrausFamily X X) :=
  {g : ℕ // 0 < profile A N g}

/-- Cost of transferring a protected system between two feasible gauges. -/
noncomputable def edge (i j : Gauge A N) : ℕ := charge A N i.val j.val

/-- A lower bound p/q witnessed by a function on gauge dimensions. -/
def RateDual (p q : ℕ) (φ : Gauge A N → ℕ) : Prop :=
  CyclePrice.Dual edge p q φ

variable [Nonempty A] {hn : N.IsTP} {φ : Gauge A N → ℕ}

/-- At most one vertex for each positive gauge dimension fitting in X. -/
def gaugeIndex (i : Gauge A N) : Fin (Fintype.card X / Fintype.card A) := by
  have hf := (imageSize_of_pos i.property).fits
  have h := hf.le_capacity
  exact ⟨i.val - 1, by have := hf.1; omega⟩

theorem gaugeIndex_injective : Function.Injective (gaugeIndex (A := A) (N := N)) := by
  intro i j h
  have hi := (imageSize_of_pos i.property).1
  have hj := (imageSize_of_pos j.property).1
  have he : i.val - 1 = j.val - 1 := congrArg Fin.val h
  exact Subtype.ext (by omega)

theorem Stores.input_pos (s : Stores A g (List.map (fresh hn) ks) b) (h : ks ≠ []) :
    0 < profile A N g := by
  cases ks with
  | nil => contradiction
  | cons k ks =>
    obtain ⟨_, hs, _⟩ := stores_cons.mp s
    exact (fresh_step_iff.mp hs).2.1

theorem RateDual.step (h : RateDual p q φ) (i j : Gauge A N)
    (s : Step A i.val (fresh hn k) j.val) :
    φ i + p ≤ q * k + φ j :=
  (h i j).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left q (fresh_step_iff_charge.mp s).2.2) _)

/-- The last control can compress the gauge to any desired feasible
dimension by paying for the ratio of dimensions, rounded up in bits. -/
theorem finish_step {m : ℕ} (s : Step A g (fresh hn k) m) (hm : m ≤ b) (j : Gauge A N) :
    Step A g (fresh hn (k + Nat.clog 2 (b ⌈/⌉ j.val))) j.val := by
  obtain ⟨_, hp, hr⟩ := fresh_step_iff.mp s
  have hj := (imageSize_of_pos j.property).fits
  have hb := (ceilDiv_le_iff_le_mul hj.1).mp (Nat.le_pow_clog (by decide : 1 < 2)
    (b ⌈/⌉ j.val))
  refine fresh_step_iff.mpr ⟨hj, hp, hr.trans ?_⟩
  rw [pow_add, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hm.trans hb)

/-- Telescoping the potential. The terminal gauge b need not itself
support another round of noise. -/
theorem RateDual.stores (h : RateDual p q φ) (i j : Gauge A N)
    (s : Stores A i.val (ks.map (fresh hn)) b) (hk : ks ≠ []) :
    φ i + p * ks.length ≤ q * (ks.sum + Nat.clog 2 (b ⌈/⌉ j.val)) + φ j := by
  induction ks generalizing i with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨m, hs, ht⟩ := stores_cons.mp s
    by_cases hz : ks = []
    · subst ks
      simpa using h.step i j (finish_step hs (stores_nil.mp ht).2 j)
    let u : Gauge A N := ⟨m, ht.input_pos hz⟩
    have h₀ := h.step i u hs
    have h₁ := ih u ht hz
    rw [List.sum_cons, Nat.add_assoc k, List.length_cons, Nat.mul_add,
      Nat.mul_one, Nat.mul_add q k]
    omega

/-- General finite-horizon converse, including a free final decoder. -/
theorem RateDual.protects (h : RateDual p q φ) (s : Protects A g (ks.map (fresh hn))) :
    p * ks.length ≤ q * (ks.sum +
      Nat.clog 2 ((Fintype.card X / Fintype.card A) ⌈/⌉ g)) := by
  by_cases hk : ks = []
  · simp [hk]
  have hs := protects_iff.mp s
  let i : Gauge A N := ⟨g, hs.input_pos hk⟩
  have hu := h.stores i i hs hk
  rw [Nat.add_comm (φ i)] at hu
  exact Nat.le_of_add_le_add_right hu

/-- No end correction is necessary for a return to the same code. -/
theorem RateDual.returns (h : RateDual p q φ) (s : Returns A g (ks.map (fresh hn))) :
    p * ks.length ≤ q * ks.sum := by
  by_cases hk : ks = []
  · simp [hk]
  have hs := returns_iff.mp s
  let i : Gauge A N := ⟨g, hs.input_pos hk⟩
  have hu := h.stores i i hs hk
  have hz : Nat.clog 2 (g ⌈/⌉ i.val) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), ceilDiv_le_iff_le_mul s.1, pow_zero,
      Nat.mul_one]
  rw [Nat.add_comm (φ i), hz, Nat.add_zero] at hu
  exact Nat.le_of_add_le_add_right hu

end Reliability.ExactMemory
