/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import FTQCLean.Quantum.Channel.Recovery.AccessConverse
import FTQCLean.Quantum.Channel.Erasure.Capacity

/-!
# Exponential strong converse for the quantum erasure channel

For any rate strictly above `max(0,1−2p) log₂ d`, every code on `n` uses
of the `d`-dimensional erasure channel has entanglement fidelity at most
`C exp(-b n)` for constants independent of the code. Both the encoder
and the decoder are arbitrary quantum channels in the `CapacityCode` model.

This is a strengthening of the capacity converse, by a different argument.
Pair the two erasure indicators so they overlap as little as possible.
Their two receivers have simultaneous access with probability
`max(0,1−2p)`. Apply the product access theorem to the log dimension
of the shared subsystem.
-/

open Finset Real ProductCoupling

namespace Capacity

noncomputable section

namespace ErasurePair

variable {p : ℝ}

/-- Couple the two lost-site indicators by putting as much mass on
unequal pairs as the marginals permit. -/
def opposite (hp : 0 ≤ p) (hp' : p ≤ 1) : Joint (bernoulliWeight p) where
  mass x y := if x then
    (if y then max 0 (2 * p - 1) else min p (1 - p))
    else if y then min p (1 - p) else max 0 (1 - 2 * p)
  nonneg x y := by
    cases x <;> cases y <;> simp [hp,hp',sub_nonneg]
  left a := by
    cases a <;> simp [bernoulliWeight,min_def,max_def] <;>
      split_ifs <;> linarith
  right b := by
    cases b <;> simp [bernoulliWeight,min_def,max_def] <;>
      split_ifs <;> linarith
  total := by simp [bernoulliWeight]

/-- Logarithmic dimension of one common symbol. -/
def cost (d : ℕ) (a b : Bool) := if a = false ∧ b = false then log d else 0

theorem expected (hp : 0 ≤ p) (hp' : p ≤ 1) (d : ℕ) :
    ∑ a, ∑ b, (opposite hp hp').mass a b * cost d a b = max 0 (1 - 2 * p) * log d := by
  simp [opposite,cost]

variable {n : ℕ}

/-- Identify a string of flags with its erased coordinates. -/
abbrev lost (x : Fin n → Bool) := boolFunEquivFinset (Fin n) x

theorem mem_lost (x : Fin n → Bool) (i : Fin n) : i ∈ lost x ↔ x i = true := by
  simp [lost,boolFunEquivFinset]

theorem probability (p : ℝ) (x : Fin n → Bool) :
    erasureWeight p (lost x) = DiscreteEntropy.iid (bernoulliWeight p) x := by
  simp [erasureWeight,mem_lost,DiscreteEntropy.iid,bernoulliWeight]

theorem shared (α : Type) [Fintype α] [Nonempty α] (x y : Fin n → Bool) :
    (Fintype.card (Access.Part (fun _ => α)
      (fun i => i ∉ lost x ∧ i ∉ lost y)) : ℝ) =
      exp (∑ i, cost (Fintype.card α) (x i) (y i)) := by
  let P := fun i => x i = false ∧ y i = false
  have h : Fintype.card {i // i ∉ lost x ∧ i ∉ lost y} = (univ.filter P).card := by
    rw [Fintype.card_subtype]
    simp [mem_lost,P]
  change (Fintype.card ({i // i ∉ lost x ∧ i ∉ lost y} → α) : ℝ) = _
  rw [Fintype.card_fun,h,Nat.cast_pow]
  simp only [cost,← sum_filter,sum_const,nsmul_eq_mul,Real.exp_natCast_mul,exp_log
    (by positivity : 0 < (Fintype.card α : ℝ))]
  rfl

end ErasurePair

open ErasurePair

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {p R : ℝ}

/-- **Exponential strong converse, all quantum codes.** Rates are measured
in qubits per channel use. The constants work simultaneously for every
length, logical dimension and pair of trace-preserving Kraus families. -/
theorem erasureChannel_strong_converse (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : max 0 (1 - 2 * p) * logb 2 (Fintype.card α) < R) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n M : ℕ) (C : CapacityCode (erasureChannel α p) n M),
      n * R ≤ logb 2 M → C.fidelity ≤ D * exp (-(b * n)) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hcost : ∑ a, ∑ b, (opposite hp hp').mass a b * cost (Fintype.card α) a b <
      R * log 2 := by
    rw [expected]
    rw [logb,← mul_div_assoc,div_lt_iff₀ h₂] at hr
    exact hr
  obtain ⟨b,D,hb,hD,h⟩ := Access.exponential (opposite hp hp') hcost
  refine ⟨b,D,hb,hD,?_⟩
  intro n M C hm
  have : Nonempty (Fin M) := C.isTP_dec.nonempty_target
  have hm' : n * (R * log 2) ≤ log (Fintype.card (Fin M)) := by
    rw [Fintype.card_fin,← mul_assoc]
    rwa [logb,le_div_iff₀ h₂] at hm
  have hh := h n (Fin n) (Fin M) (fun _ => α) C.enc lost
    (fun x => Access.restrict C.dec (lost x)) C.isTP_enc
    (fun x => Access.restrict_isTP C.isTP_dec (lost x)) hm'
    (fun x y => (shared α x y).le)
  rw [Access.fidelity_eq hp hp', ← Equiv.sum_comp (boolFunEquivFinset (Fin n))]
  simpa only [lost,← probability] using hh

/-- The qubit version in terms of the number of encoded qubits. -/
theorem qubit_erasure_strong_converse (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : max 0 (1 - 2 * p) < R) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (n k : ℕ) (C : CapacityCode (erasureChannel F2 p) n (2 ^ k)),
      n * R ≤ k → C.fidelity ≤ D * exp (-(b * n)) := by
  have hl : Real.logb 2 2 = 1 := div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  obtain ⟨b,D,hb,hD,h⟩ := erasureChannel_strong_converse (α := F2) (R := R) hp hp' (by
    simpa [F2,ZMod.card,hl] using hr)
  refine ⟨b,D,hb,hD,fun n k C hk => h n _ C ?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,hl,mul_one]
  exact hk

end

end Capacity
