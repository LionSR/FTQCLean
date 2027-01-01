/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.BranchOpLayers

/-!
# Interleaving two products over time steps

In Gottesman's basic model a circuit proceeds in time steps, the gates of one time step acting
in parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`,
l.95 and l.111). When two parts of one circuit are written as two products over the time steps,
`(∏_u A_u) (∏_u B_u)` with the first time step rightmost, they are one product
`∏_u (A_u B_u)` over the time steps as soon as every step `A_{u'}` of the first part commutes
with every later step `B_u`, `u' < u`, of the second
(`FTQCLean.Tower.prod_range_mul_prod_range_eq_prod_mul`). A last operator `W` applied after a
product whose factors are `1` after the time step `d` enters at the time step `d`
(`FTQCLean.Tower.finalAt`, `FTQCLean.Tower.mul_prod_range_eq_prod_finalAt`).

For operators on a register of sites, commutation follows from disjoint supports: the tensor
product over blocks of factors that are the identity outside a set `A` of blocks is supported on
the sites of the blocks of `A` (`CSSInput.isSupportedOn_sigmaTensor`).

## Main definitions

* `FTQCLean.Tower.finalAt`: a step operator followed, at the time step `d`, by a last operator.

## Main statements

* `FTQCLean.Tower.prod_range_mul_prod_range_eq_prod_mul`: interleaving two products over time
  steps.
* `FTQCLean.Tower.mul_prod_range_eq_prod_finalAt`: a last operator at the time step `d`.
* `FTQCLean.Tower.layerProd_eq_one`, `FTQCLean.Tower.commute_layerProd`: an empty time step, and
  commutation with a time step.
* `CSSInput.isSupportedOn_sigmaTensor`, `CSSInput.placeAlong_prod_range`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step) and l.111 (gates in parallel, no qubit in more than one gate at a time).
-/

open Finset

namespace FTQCLean.Tower

variable {M : Type*} [Monoid M]

/-- The product over the time steps `0, …, n`, the first rightmost, is the factor of the time
step `n` times the product over the earlier time steps. -/
theorem prod_range_succ_rev (A : ℕ → M) (n : ℕ) :
    ((List.range (n + 1)).map A).reverse.prod = A n * ((List.range n).map A).reverse.prod := by
  simp [List.range_succ]

/-- **Interleaving two products over time steps** (Gottesman `arXiv:1310.2984v3`, l.95 and
l.111): if every step `A u'` commutes with every later step `B u`, `u' < u < n`, then the product
of the `A u` over the time steps `0, …, n - 1`, the first rightmost, times the product of the
`B u` is the product of the `A u * B u`, the first rightmost. -/
theorem prod_range_mul_prod_range_eq_prod_mul (A B : ℕ → M) {n : ℕ}
    (hc : ∀ u' u, u' < u → u < n → Commute (A u') (B u)) :
    ((List.range n).map A).reverse.prod * ((List.range n).map B).reverse.prod =
      ((List.range n).map fun u => A u * B u).reverse.prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm : Commute ((List.range n).map A).reverse.prod (B n) := by
      refine Commute.list_prod_left _ _ fun a ha => ?_
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
      exact hc u' n (List.mem_range.1 hu') (Nat.lt_succ_self n)
    rw [prod_range_succ_rev, prod_range_succ_rev, prod_range_succ_rev,
      ← ih fun u' u h hu => hc u' u h (Nat.lt_succ_of_lt hu), mul_assoc, ← mul_assoc _ (B n),
      hcomm.eq]
    simp only [mul_assoc]

/-- The product over the time steps `0, …, m - 1` is the product over `0, …, n - 1` when the
factors at the time steps from `n` on are `1`. -/
theorem prod_range_eq_of_eq_one (A : ℕ → M) {n m : ℕ} (hnm : n ≤ m)
    (h1 : ∀ u, n ≤ u → A u = 1) :
    ((List.range m).map A).reverse.prod = ((List.range n).map A).reverse.prod := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [prod_range_succ_rev, h1 m hm, one_mul, ih]

/-- **A step operator with a last operator at the time step `d`**: at the time step `u`, the
operator `W` if `u = d` and `1` otherwise, after the step operator `L u`. -/
def finalAt (d : ℕ) (W : M) (L : ℕ → M) (u : ℕ) : M :=
  (if u = d then W else 1) * L u

/-- After the time step `d`, a step operator with a last operator at `d` is the step operator. -/
theorem finalAt_of_lt {d : ℕ} (W : M) (L : ℕ → M) {u : ℕ} (hu : d < u) :
    finalAt d W L u = L u := by
  rw [finalAt, ite_eq_right (Nat.ne_of_gt hu), one_mul]

/-- **A last operator enters at the time step `d`** (Gottesman `arXiv:1310.2984v3`, l.95): if the
step operators `L u` are `1` after the time step `d` and `d < n`, then `W` times the product of
the `L u` over the time steps `0, …, n - 1`, the first rightmost, is the product of the step
operators `finalAt d W L u`, in which `W` acts right after `L d`. -/
theorem mul_prod_range_eq_prod_finalAt {d : ℕ} (W : M) (L : ℕ → M) (h1 : ∀ u, d < u → L u = 1)
    {n : ℕ} (hd : d < n) :
    W * ((List.range n).map L).reverse.prod =
      ((List.range n).map (finalAt d W L)).reverse.prod := by
  have key : ∀ n, ((List.range n).map (finalAt d W L)).reverse.prod =
      (if d < n then W else 1) * ((List.range n).map L).reverse.prod := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ_rev, prod_range_succ_rev, ih, finalAt]
      rcases lt_trichotomy n d with h | rfl | h
      · rw [ite_eq_right h.ne, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [one_mul]
      · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl n), ite_eq_left (Nat.lt_succ_self n)]
        simp only [one_mul, mul_assoc]
      · rw [ite_eq_right h.ne', ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h), h1 n h]
        simp only [one_mul]
  rw [key, ite_eq_left hd]

variable {α : Type} {s : Finset α} {time : α → ℕ} {g : α → M}
  {hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → time a = time b → Commute (g a) (g b)}

/-- **An empty time step is the identity**: if no location of `s` is at the time step `u`, the
operator of the time step is `1`. -/
theorem layerProd_eq_one {u : ℕ} (h : ∀ a ∈ s, time a ≠ u) : layerProd s time g hc u = 1 :=
  layerProd_eq_prod (l := []) List.nodup_nil fun a =>
    iff_of_false List.not_mem_nil fun ha => h a ha.1 ha.2

/-- **Commuting with a time step**: an element that commutes with the factors of every location
of `s` at the time step `u` commutes with the operator of the time step. -/
theorem commute_layerProd {u : ℕ} {y : M} (h : ∀ a ∈ s, time a = u → Commute (g a) y) :
    Commute (layerProd s time g hc u) y :=
  (Finset.noncommProd_commute _ _ _ y fun a ha => by
    simp only [Finset.mem_filter] at ha
    exact (h a ha.1 ha.2).symm).symm

end FTQCLean.Tower

namespace CSSInput

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

omit [∀ i, DecidableEq (B i)] in
/-- **The support of a tensor product over blocks** (Gottesman `arXiv:1310.2984v3`, l.111): if
the factors of the blocks outside the set `A` are the identity, the tensor product is supported
on the qubits of the blocks of `A`. -/
theorem isSupportedOn_sigmaTensor (M : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) (A : Finset ι)
    (h1 : ∀ i ∉ A, M i = 1) :
    ManyBody.IsSupportedOn (X := fun _ : Σ i, B i => F2) (sigmaTensor M)
      (univ.filter fun p => p.1 ∈ A) := by
  have hoff : ∀ (u v : (Σ i, B i) → F2) (i : ι), i ∉ A →
      M i (fun q => u ⟨i, q⟩) (fun q => v ⟨i, q⟩) =
        if (fun q => u ⟨i, q⟩) = (fun q => v ⟨i, q⟩) then 1 else 0 := fun u v i hi => by
    rw [h1 i hi, Matrix.one_apply]
  refine ⟨fun u v ⟨p, hp, hne⟩ => ?_, fun u v u' v' h₁ h₂ h₃ h₄ => ?_⟩
  · have hpA : p.1 ∉ A := fun h => hp (by simp [h])
    simp only [sigmaTensor, Matrix.of_apply]
    refine Finset.prod_eq_zero (mem_univ p.1) ?_
    rw [hoff u v p.1 hpA, ite_eq_right fun he => hne (congrFun he p.2)]
  · simp only [sigmaTensor, Matrix.of_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A
    · have e₁ : (fun q => u ⟨i, q⟩) = fun q => u' ⟨i, q⟩ :=
        funext fun q => h₁ ⟨i, q⟩ (by simp [hi])
      have e₂ : (fun q => v ⟨i, q⟩) = fun q => v' ⟨i, q⟩ :=
        funext fun q => h₂ ⟨i, q⟩ (by simp [hi])
      rw [e₁, e₂]
    · rw [hoff u v i hi, hoff u' v' i hi,
        ite_eq_left (funext fun q => h₃ ⟨i, q⟩ (by simp [hi])),
        ite_eq_left (funext fun q => h₄ ⟨i, q⟩ (by simp [hi]))]

/-- **Placing a product over time steps**: along an injection `e` of sites, the placement of the
product of the `L u` over the time steps `0, …, n - 1`, the first rightmost, is the product of the
placements. -/
theorem placeAlong_prod_range {W R : Type} [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] (e : W ↪ R) (L : ℕ → Matrix (W → F2) (W → F2) ℂ) (n : ℕ) :
    ManyBody.placeAlong (X := fun _ => F2) e ((List.range n).map L).reverse.prod =
      ((List.range n).map fun u =>
        ManyBody.placeAlong (X := fun _ => F2) e (L u)).reverse.prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [FTQCLean.Tower.prod_range_succ_rev, FTQCLean.Tower.prod_range_succ_rev,
      ManyBody.placeAlong_mul, ih]

end CSSInput
