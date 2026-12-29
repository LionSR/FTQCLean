/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Preparation
import FTQCLean.FT.Readout.Pipeline

/-!
# Overlapping the last CNOT layer with the first data gates

After `h` doublings the first `2^h` wires of a group are active.
To reach a size `a` between `2^h` and `2^(h+1)`, the next layer
uses `a - 2^h` of those as sources and all new positions as targets.
The remaining `2^(h+1) - a` old controls are already available for
data gates. They share no wire with the CNOTs at this tick.
-/

open Finset Matrix
open scoped Kronecker

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {a : κ → ℕ} {d h : ℕ}

/-- Free control ports when the first interaction tick is the
last round of the doubling tree. -/
def ports (a : κ → ℕ) (h : ℕ) (j : κ) (t : Fin d) : Finset (Fin (a j)) :=
  if t.val = 0 then univ.filter fun u => a j ≤ u.val + 2 ^ h ∧ u.val < 2 ^ h
  else univ

omit [Fintype κ] in
theorem card_ports_at (j : κ) (ha : 2 ^ h ≤ a j ∧ a j ≤ 2 ^ (h + 1)) (t : Fin d) :
    #(ports a h j t) = if t.val = 0 then 2 ^ (h + 1) - a j else a j := by
  by_cases ht : t.val = 0
  · rw [ports, ite_eq_left ht, ite_eq_left ht]
    obtain ⟨hl, hu⟩ := ha
    rw [pow_succ] at hu ⊢
    let F := univ.filter fun u : Fin (a j) => a j ≤ u.val + 2 ^ h ∧ u.val < 2 ^ h
    let D := 2 ^ h * 2 - a j
    change #F = D
    conv_rhs => rw [← Fintype.card_fin D, ← card_univ]
    refine card_bij (fun u hu' => (⟨u.val + 2 ^ h - a j, ?_⟩ : Fin D))
      (fun _ _ => mem_univ _) ?_ ?_
    · have := (mem_filter.mp hu').2
      dsimp only [D]
      omega
    · intro x hx y hy he
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have he' := congrArg Fin.val he
      exact Fin.ext (by dsimp only at he'; omega)
    intro x _
    have hx := x.isLt
    dsimp only [D] at hx
    refine ⟨⟨x.val + a j - 2 ^ h, by omega⟩, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
    exact Fin.ext (by dsimp only; omega)
  simp [ports, ht]

omit [Fintype κ] in
theorem card_ports (ha : ∀ j, 2 ^ h ≤ a j ∧ a j ≤ 2 ^ (h + 1)) (j : κ) (t : Fin d) :
    #(ports a h j t) = if t.val = 0 then 2 ^ (h + 1) - a j else a j :=
  card_ports_at j (ha j) t

/-- No CNOT touches this wire, including as source. -/
def Layer.idle {X : Type*} (l : Layer X) (u : X) : Prop :=
  u ∉ l.targets ∧ ∀ v ∈ l.targets, l.source v ≠ u

theorem idle_of_port {j : κ} {t : Fin d} {u : Fin (a j)}
    (ht : t.val = 0) (hu : u ∈ ports a h j t) :
    (double a (2 ^ h)).idle ⟨j, u⟩ := by
  simp only [ports, ht, ↓reduceIte, mem_filter, mem_univ, true_and] at hu
  constructor
  · intro hm
    have hp : 2 ^ h ≤ u.val := (mem_filter.mp hm).2.1
    omega
  rintro ⟨k, v⟩ hv he
  have hj : k = j := congrArg Sigma.fst he
  subst k
  have h₁ : v.val - 2 ^ h = u.val := congrArg (fun x : Wires a => x.2.val) he
  have h₂ : 2 ^ h ≤ v.val := (mem_filter.mp hv).2.1
  omega

namespace Schedule

variable {M : κ → Pauli ι}

/-- First tick disjoint from both endpoints of every CNOT.
The remaining ticks are unrestricted. -/
def Shares (s : Schedule M a d) (h : ℕ) : Prop :=
  ∀ j i, i ∈ (M j).support → (s.link j i).1 ∈ ports a h j (s.tick (j, i))

theorem Shares.idle {s : Schedule M a d} (hs : s.Shares h)
    (e : κ × ι) (he : e.2 ∈ (M e.1).support) (ht : (s.tick e).val = 0) :
    (double a (2 ^ h)).idle (s.wire e) := idle_of_port ht (hs _ _ he)

theorem Shares.first {s : Schedule M a d} (hs : s.Shares h)
    (ha : ∀ j, 2 ^ h ≤ a j ∧ a j ≤ 2 ^ (h + 1)) (j : κ) :
    s.uses h j h ≤ 2 ^ (h + 1) - a j := by
  by_cases hd : 0 < d
  · let t : Fin d := ⟨0, hd⟩
    rw [← show #(ports a h j t) = _ from (card_ports ha j t).trans (ite_eq_left rfl)]
    apply s.uses_le_ports
    intro i hi
    obtain ⟨hi, hit⟩ := mem_filter.mp hi
    have he : s.tick (j, i) = t := Fin.ext (Nat.add_left_cancel (hit.trans (Nat.add_zero _).symm))
    rw [← he]
    exact hs _ _ hi
  have hem : s.slice h j h = ∅ := eq_empty_of_forall_notMem fun i _ =>
    hd (lt_of_le_of_lt (Nat.zero_le _) (s.tick (j, i)).isLt)
  simp [uses, hem]

/-- The shared-layer construction satisfies the growth constraints at
all times, with every available slot counted only once. -/
theorem Shares.pipelined {s : Schedule M a d} (hs : s.Shares h)
    (ha : ∀ j, 2 ^ h ≤ a j ∧ a j ≤ 2 ^ (h + 1)) : s.Pipelined h := by
  intro j
  let live := fun t => if t ≤ h then 2 ^ t else a j
  refine ⟨live, by simp [live], fun t => ?_, fun t => ?_⟩
  · rcases lt_trichotomy t h with ht | rfl | ht
    · rw [s.uses_before j ht]
      exact Nat.zero_le _
    · have hu := hs.first ha j
      have := (ha j).1
      rw [pow_succ] at hu
      simp only [live, le_refl, ↓reduceIte]
      omega
    simpa [live, ht.not_ge] using s.uses_le h j t
  rcases lt_trichotomy t h with ht | rfl | ht
  · rw [s.uses_before j ht]
    simp [live, ht.le, Nat.succ_le_of_lt ht, pow_succ']
  · have hu := hs.first ha j
    have hh := (ha j).2
    rw [pow_succ] at hu hh
    simp only [live, le_refl, ↓reduceIte, Nat.not_succ_le_self]
    omega
  have hh := s.uses_le h j t
  simp only [live, ht.not_ge, ↓reduceIte, show ¬t + 1 ≤ h by omega]
  omega

section Matrix

private theorem block_commute {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : Matrix Y Y ℂ) (D : Y → Matrix X X ℂ)
    (hp : ∀ v w, P v w ≠ 0 → D v = D w) :
    Commute ((1 : Matrix X X ℂ) ⊗ₖ P) (blockDiagonal D) := by
  change _ * _ = _ * _
  ext ⟨i, v⟩ ⟨j, w⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, blockDiagonal_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, Fintype.sum_ite_eq', Fintype.sum_ite_eq]
  by_cases he : P v w = 0
  · simp [he]
  rw [hp v w he, mul_comm]
  simp

/-- Commutation with a control permutation that keeps the controlling
bit unchanged on every basis input. -/
theorem gate_commute {r : ℕ} {M : Fin r → Pauli ι} {a : Fin r → ℕ}
    (s : Schedule M a d) (e : Fin r × ι) (l : Layer (Wires a))
    (ht : e.2 ∈ (M e.1).support → s.wire e ∉ l.targets) :
    Commute ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix [l]) (s.gate e) := by
  by_cases he : e.2 ∈ (M e.1).support
  · apply block_commute
    intro v w hp
    have hw : w = (Layer.run [l])⁻¹ v := by
      apply Eq.symm
      simpa [Layer.matrix, Equiv.Perm.permMatrix] using hp
    have hv : v (s.wire e) = w (s.wire e) := by
      subst w
      change v (s.wire e) = l.act v (s.wire e)
      simp [Layer.act, ht he]
    rw [hv]
  rw [s.gate_absent e he]
  exact Commute.one_right _

/-- In addition to the port-disjointness check, the circuit matrices
commute. Executing the shared tick in either serial order is valid. -/
theorem Shares.commutes {r : ℕ} {M : Fin r → Pauli ι} {a : Fin r → ℕ}
    {s : Schedule M a d} (hs : s.Shares h)
    (e : Fin r × ι) (ht : (s.tick e).val = 0) :
    Commute ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix [double a (2 ^ h)]) (s.gate e) :=
  s.gate_commute e _ (fun he => (hs.idle e he ht).1)

end Matrix

end Schedule
end PauliReadout
