/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.PhaseTeleportChain
import FTQCLean.FT.HGPSingleShotTeleportStep

/-!
# The logical law of a chain of teleported Clifford gates

A chain of teleported gates (`SingleShotBlocks.TeleChain`) acts on `B` registers of `K` logical
qubits. Step `k` applies a gate `U k`, corrected by the frame map `Γ k`, through gate
teleportation (Gottesman arXiv:1310.2984, Section 6, l.441–445): the data block and the first
ancilla are consumed, the output appears on the second ancilla, and an optional link (a
transversal CNOT) follows. This file identifies the signed phase-point pushforward of such a chain
with the ideal output state, at the logical level and without codes or faults.

## Main statements

* `TeleChain.idealState`: the ideal state after `n` steps; a consumed block is left in the formal
  phase-point operator `A(0, 0)` (trace one, read as `0` in both bases), so no liveness hypothesis
  on the blocks is needed.
* `TeleChain.bellRun`, `TeleChain.sum_ppCoef_bellState`: for any gates and additive frame maps,
  the pushforward that also records the Bell outcome `h k` of every step is, given the outcomes,
  the ideal state of the gates `X^{Γ h} U X^h` (`PhaseTeleport.bellGate`).
* `TeleChain.idealState_congr_smul`: gates equal up to phases give the same ideal state.
* `TeleChain.sum_ppCoef_idealState`: the product of the phase-point coefficients of the initial
  state and of the teleportation states `teleState (U k)`, pushed forward along the linked logical
  run whose step `k` writes `Γ k u₁ + u₂ + Γ k (data)`, is the phase-point expansion of the ideal
  output state, for Pauli normalisers with additive frame maps; it is
  `TeleChain.sum_ppCoef_bellState` with the Bell outcomes forgotten.
* `TeleChain.re_sum_readOut_eq_mixedBorn`: reading every block in its own basis (`selPair`) gives
  the Born law of the ideal output in that mixed basis.
* `TeleChain.sum_ppCoef_permMat_chain`: for logical CNOT circuits (permutation matrices) the pair
  points drop out and the pushforward is along the unshifted logical run.
* `TeleChain.blkOf_permFrame_linkEquiv`: the transversal CNOT of a link acts on frames as
  `linkSymp`, supplying the link hypothesis of the main statements.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport

/-! ### Splitting off one coordinate of a product weight -/

section Split

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- A sum over the functions `u` is the sum over the functions with `u n = a₀` of the sums over
the values at `n`. -/
theorem sum_eq_sum_update (n : ι) (a₀ : X) (F : (ι → X) → ℂ) :
    ∑ u, F u = ∑ u, if u n = a₀ then ∑ a, F (Function.update u n a) else 0 := by
  have hswap : ∀ a, ∑ u : ι → X, (if u n = a₀ then F (Function.update u n a) else 0) =
      ∑ u : ι → X, if u n = a then F u else 0 := by
    intro a
    let e : (ι → X) ≃ (ι → X) :=
      { toFun := fun u => Function.update u n (Equiv.swap a₀ a (u n))
        invFun := fun u => Function.update u n (Equiv.swap a₀ a (u n))
        left_inv := fun u => by simp
        right_inv := fun u => by simp }
    refine Fintype.sum_equiv e _ _ fun u => ?_
    simp only [e, Equiv.coe_fn_mk, Function.update_self]
    by_cases hu : u n = a₀
    · rw [hu, Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_left rfl]
    · have hs : Equiv.swap a₀ a (u n) ≠ a := fun h =>
        hu ((Equiv.swap a₀ a).injective (h.trans (Equiv.swap_apply_left a₀ a).symm))
      rw [ite_eq_right hu, ite_eq_right hs]
  have hin : ∀ u : ι → X, (if u n = a₀ then ∑ a, F (Function.update u n a) else 0) =
      ∑ a, if u n = a₀ then F (Function.update u n a) else 0 := by
    intro u
    split_ifs <;> simp
  simp only [hin]
  rw [Finset.sum_comm]
  simp only [hswap]
  rw [Finset.sum_comm]
  simp

/-- **Freeing one coordinate of a product weight**: if the weight `w n` of coordinate `n` is the
indicator of `a₀`, then replacing it by `c` amounts to summing `c a` times the integrand with
coordinate `n` set to `a`. -/
theorem sum_prod_update_mul (n : ι) (w : ι → X → ℂ) (c : X → ℂ) (a₀ : X)
    (hw : ∀ a, w n a = if a = a₀ then 1 else 0) (H : (ι → X) → ℂ) :
    ∑ u, (∏ k, Function.update w n c k (u k)) * H u =
      ∑ u, (∏ k, w k (u k)) * ∑ a, c a * H (Function.update u n a) := by
  rw [sum_eq_sum_update n a₀]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ n), hw]
  by_cases hu : u n = a₀
  · rw [ite_eq_left hu, ite_eq_left hu, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ n), Function.update_self,
      Function.update_self]
    have hp : ∏ k ∈ univ \ {n}, Function.update w n c k (Function.update u n a k) =
        ∏ k ∈ univ \ {n}, w k (u k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkn : k ≠ n := by simpa using hk
      rw [Function.update_of_ne hkn, Function.update_of_ne hkn]
    rw [hp]
    ring
  · rw [ite_eq_right hu, ite_eq_right hu, zero_mul, zero_mul]

end Split

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

/-- A carried quantity up to step `n` depends only on the outputs of the steps before `n`. -/
theorem blockRun_congr_out {V : Type*} [Zero V] (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (init : Fin B → V) {out out' : Fin Nt → (Fin B → V) → V} :
    ∀ n, (∀ k : Fin Nt, (k : ℕ) < n → out k = out' k) →
      C.blockRun lk init out n = C.blockRun lk init out' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    by_cases hn : n < Nt
    · rw [C.blockRun_succ lk init out hn, C.blockRun_succ lk init out' hn, ih',
        h ⟨n, hn⟩ (Nat.lt_succ_self n)]
    · rw [C.blockRun_of_le lk init out hn, C.blockRun_of_le lk init out' hn, ih']

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **The link of step `k` on a state of the blocks**: conjugation by the permutation matrix of
the linear map `Lm e` of the link `e`, if step `k` has one (for a transversal CNOT,
`TeleChain.linkEquiv`). -/
noncomputable def linkState (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (k : Fin Nt) (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ :=
  (C.link k).elim σ fun e => LogicalTeleport.permMat (Lm e) * σ * (LogicalTeleport.permMat (Lm e))ᴴ

/-- **Step `k` of the chain on a state of the blocks** (Gottesman arXiv:1310.2984, Section 6,
l.441–445): the gate `U k` on the data block, the data block moved onto the second ancilla block
with the data block and the first ancilla block cleared (`PhaseTeleport.moveState`), then the link
of the step. -/
noncomputable def stepState (U : Fin Nt → Matrix (K → F2) (K → F2) ℂ)
    (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)) (k : Fin Nt)
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ :=
  C.linkState Lm k (moveState (C.gate k).data (C.gate k).anc₁ (C.gate k).anc₂
    (blockGate (C.gate k).data (U k) * σ * (blockGate (C.gate k).data (U k))ᴴ))

/-- **The ideal state of the blocks after `n` steps of the chain**, from the state `ρ₀`. -/
noncomputable def idealState (U : Fin Nt → Matrix (K → F2) (K → F2) ℂ)
    (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    ℕ → Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ
  | 0 => ρ₀
  | n + 1 => if h : n < Nt then C.stepState U Lm ⟨n, h⟩ (idealState U Lm ρ₀ n)
    else idealState U Lm ρ₀ n

omit [Fintype K] [DecidableEq K] in
/-- The data block of step `k`, carrying `w` before the step, writes `w` on the second ancilla
block. -/
theorem moved_update_data {V : Type*} [Zero V] (k : Fin Nt) (F : Fin B → V) (w : V) :
    (fun i => if i = (C.gate k).anc₂ then Function.update F (C.gate k).data w (C.gate k).data
      else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0
      else Function.update F (C.gate k).data w i) =
    fun i => if i = (C.gate k).anc₂ then w
      else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0 else F i := by
  funext i
  by_cases h₂ : i = (C.gate k).anc₂
  · rw [ite_eq_left h₂, ite_eq_left h₂, Function.update_self]
  · rw [ite_eq_right h₂, ite_eq_right h₂]
    by_cases h : i = (C.gate k).data ∨ i = (C.gate k).anc₁
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Function.update_of_ne fun h' => h (Or.inl h')]

/-- **Expansion of one step of the chain in the phase-point operators**, for any gates `U`: let
the link of the step act on the points of the blocks as `lk` (`hlk`). Then the coefficients of the
state after step `k`, weighted by `G` at the points of the blocks, are the coefficients of `σ`
conjugated by the gate `U k` on the data block, weighted by `G` at the point moved by the step:
the second ancilla block carries the point of the data block, the data block and the first
ancilla block carry `0`, and the link acts. -/
theorem sum_ppCoef_stepState_mul_eq (U : Fin Nt → Matrix (K → F2) (K → F2) ℂ) {k : Fin Nt}
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (C.stepState U Lm k σ) x z * G (blkOf (bpt x z)) =
      ∑ x, ∑ z, ppCoef (blockGate (C.gate k).data (U k) * σ * (blockGate (C.gate k).data (U k))ᴴ)
        x z * G (C.linkApply lk k fun i =>
          if i = (C.gate k).anc₂ then blkOf (bpt x z) (C.gate k).data
          else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0 else blkOf (bpt x z) i) := by
  rcases hl : C.link k with _ | e
  · simp only [stepState, linkState, hl, Option.elim_none, C.linkApply_of_none lk hl]
    exact sum_ppCoef_moveState_mul _ _ _ _ G
  · simp only [stepState, linkState, hl, Option.elim_some, C.linkApply_of_some lk hl]
    rw [sum_ppCoef_permMat_conj_mul (Lm e) _ fun p => G (blkOf p)]
    simp only [hlk e hl]
    exact sum_ppCoef_moveState_mul _ _ _ _ fun F => G (lk e F)

/-- **One step of the chain in the phase-point calculus** (Gottesman arXiv:1310.2984, Section 6,
l.441–445). Let `U k` normalize the Pauli operators with the frame map `Γ k`, and let the link of
the step act on the points of the blocks as `lk` (`hlk`). Then the coefficients of the state after
step `k`, weighted by `G` at the points of the blocks, are the products of the coefficients of
`σ` at its point `F` and of the vectorization state of `U k` at the pair point `a`, weighted by
`G` at the point of the blocks after the step of the logical run: the second ancilla block carries
`Γ u₁ + u₂ + Γ F_data`, the data block and the first ancilla block carry `0`, and the link acts. -/
theorem sum_ppCoef_stepState_mul {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Γ : Fin Nt → Symp K F2 → Symp K F2} {k : Fin Nt}
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U k * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ k p)) (Symp.z (Γ k p)) * U k))
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (C.stepState U Lm k σ) x z * G (blkOf (bpt x z)) =
      ∑ x, ∑ z, ppCoef σ x z * ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
        ppCoef (teleState (U k)) a.1 a.2 * G (C.linkApply lk k fun i =>
          if i = (C.gate k).anc₂ then pairPt (Γ k) a + Γ k (blkOf (bpt x z) (C.gate k).data)
          else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0 else blkOf (bpt x z) i) := by
  rw [C.sum_ppCoef_stepState_mul_eq U hlk]
  refine (sum_ppCoef_blockGate_conj_mul hU _ σ fun F => G (C.linkApply lk k fun i =>
    if i = (C.gate k).anc₂ then F (C.gate k).data
    else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0 else F i)).trans ?_
  simp only [C.moved_update_data]

/-- **One step of the chain with its Bell outcome**, for any gate `U` on the data block and any
additive frame map `Γ` (Gottesman arXiv:1310.2984, Section 6, l.441–445). Let `V m` be gates whose
gate at step `k` is `X^{Γ m} U X^m` (`PhaseTeleport.bellGate`), and let the link of the step act
on the points of the blocks as `lk` (`hlk`). Then the products of the coefficients of `σ` at its
point `F` and of the vectorization state of `U` at the pair point `a = (u₁, u₂)`, weighted by `G`
at the Bell outcome `u₁ + F_data` and at the point of the blocks after the step of the logical run,
are `4^{-n}` times the sum over the Bell outcomes `m` of the coefficients of the state after step
`k` with the gates `V m`, weighted by `G` at `m` and at the points of the blocks. -/
theorem sum_ppCoef_stepState_bell_mul (U : Matrix (K → F2) (K → F2) ℂ)
    (Γ : Symp K F2 → Symp K F2) (hΓ : ∀ p q, Γ (p + q) = Γ p + Γ q) {k : Fin Nt}
    (V : (K → Bool) × (K → Bool) → Fin Nt → Matrix (K → F2) (K → F2) ℂ)
    (hV : ∀ m, V m k = bellGate U Γ (bpt m.1 m.2))
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (G : Symp K F2 → (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef σ x z * ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
        ppCoef (teleState U) a.1 a.2 *
          G (bpt (a.1 ∘ Sum.inl) (a.2 ∘ Sum.inl) + blkOf (bpt x z) (C.gate k).data)
            (C.linkApply lk k fun i =>
              if i = (C.gate k).anc₂ then pairPt Γ a + Γ (blkOf (bpt x z) (C.gate k).data)
              else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0 else blkOf (bpt x z) i) =
      ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * ∑ m : (K → Bool) × (K → Bool), ∑ x, ∑ z,
        ppCoef (C.stepState (V m) Lm k σ) x z * G (bpt m.1 m.2) (blkOf (bpt x z)) := by
  simp only [C.sum_ppCoef_stepState_mul_eq _ hlk, hV]
  rw [← sum_ppCoef_blockGate_bell_mul U Γ hΓ (C.gate k).data σ fun p F =>
    G p (C.linkApply lk k fun i => if i = (C.gate k).anc₂ then F (C.gate k).data
      else if i = (C.gate k).data ∨ i = (C.gate k).anc₁ then 0 else F i)]
  simp only [C.moved_update_data]

/-- **Freezing a product weight at step `0`**: with every coordinate frozen at `0`, the weighted
sum is the value at `0`. -/
theorem sum_prod_ite_zero {X : Type} [Fintype X] [DecidableEq X] [Zero X]
    (c : Fin Nt → X → ℂ) (H : (Fin Nt → X) → ℂ) :
    ∑ u : Fin Nt → X, (∏ k : Fin Nt, if (k : ℕ) < 0 then c k (u k) else if u k = 0 then 1 else 0) *
      H u = H 0 := by
  simp only [Nat.not_lt_zero, ite_false]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro u _ hu
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    rw [Finset.prod_eq_zero (mem_univ k) (ite_eq_right hk), zero_mul]
  · simp

/-- **Freeing coordinate `n` of a frozen product weight**: the weight `c k` on the coordinates
`k < n + 1`, the others frozen at `0`, is the weight on the coordinates `k < n` followed by the
sum over coordinate `n` weighted by `c n`. -/
theorem sum_prod_ite_succ {X : Type} [Fintype X] [DecidableEq X] [Zero X]
    (c : Fin Nt → X → ℂ) {n : ℕ} (hn : n < Nt) (H : (Fin Nt → X) → ℂ) :
    ∑ u : Fin Nt → X,
        (∏ k : Fin Nt, if (k : ℕ) < n + 1 then c k (u k) else if u k = 0 then 1 else 0) * H u =
      ∑ u : Fin Nt → X,
        (∏ k : Fin Nt, if (k : ℕ) < n then c k (u k) else if u k = 0 then 1 else 0) *
        ∑ a, c ⟨n, hn⟩ a * H (Function.update u ⟨n, hn⟩ a) := by
  set n' : Fin Nt := ⟨n, hn⟩
  have hw : ∀ u : Fin Nt → X,
      (∏ k : Fin Nt, if (k : ℕ) < n + 1 then c k (u k) else if u k = 0 then 1 else 0) =
      ∏ k, Function.update (fun (k : Fin Nt) (a : X) =>
        if (k : ℕ) < n then c k a else if a = 0 then 1 else 0) n' (c n') k (u k) := by
    intro u
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k = n'
    · subst hk
      rw [Function.update_self, ite_eq_left (Nat.lt_succ_self n)]
    · have hkn : (k : ℕ) ≠ n := fun h => hk (Fin.ext h)
      rw [Function.update_of_ne hk]
      by_cases hlt : (k : ℕ) < n
      · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
      · rw [ite_eq_right (by omega), ite_eq_right hlt]
  simp only [hw]
  exact sum_prod_update_mul n' _ _ 0 (fun a => ite_eq_right (lt_irrefl n)) H

omit [Fintype K] [DecidableEq K] in
/-- Changing the pair point of step `n` does not change the logical run up to step `n`. -/
theorem blockRun_update_of_le (Γ : Fin Nt → Symp K F2 → Symp K F2)
    (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2) (x₀ : Fin B → Symp K F2)
    (u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool)) {n : ℕ} (hn : n < Nt)
    (a : (K ⊕ K → Bool) × (K ⊕ K → Bool)) {m : ℕ} (hm : m ≤ n) :
    C.blockRun lk x₀ (fun k F => pairPt (Γ k) (Function.update u ⟨n, hn⟩ a k) +
        Γ k (F (C.gate k).data)) m =
      C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) m :=
  C.blockRun_congr_out lk x₀ m fun k hk => by
    rw [Function.update_of_ne fun h => by
      rw [h] at hk
      exact Nat.lt_irrefl n (lt_of_lt_of_le hk hm)]

omit [Fintype K] [DecidableEq K] in
/-- **Step `n` of the logical run with the pair point `a`**: the second ancilla block carries
`Γ u₁ + u₂ + Γ F_data`, `F` the run before the step. -/
theorem blockRun_succ_update (Γ : Fin Nt → Symp K F2 → Symp K F2)
    (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2) (x₀ : Fin B → Symp K F2)
    (u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool)) {n : ℕ} (hn : n < Nt)
    (a : (K ⊕ K → Bool) × (K ⊕ K → Bool)) :
    C.blockRun lk x₀ (fun k F => pairPt (Γ k) (Function.update u ⟨n, hn⟩ a k) +
        Γ k (F (C.gate k).data)) (n + 1) =
      C.linkApply lk ⟨n, hn⟩ fun i =>
        if i = (C.gate ⟨n, hn⟩).anc₂ then pairPt (Γ ⟨n, hn⟩) a + Γ ⟨n, hn⟩
          (C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n
            (C.gate ⟨n, hn⟩).data)
        else if i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁ then 0
        else C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n i := by
  rw [C.blockRun_succ _ _ _ hn, Function.update_self, C.blockRun_update_of_le Γ lk x₀ u hn a le_rfl]

/-- **Freezing the pair points from step `n` on, at step `0`**: with every pair point frozen at
`0`, the weighted run at step `0` is the initial point. -/
theorem sum_prod_blockRun_zero (c : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool) → ℂ)
    (Γ : Fin Nt → Symp K F2 → Symp K F2)
    (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2) (x₀ : Fin B → Symp K F2)
    (G : (Fin B → Symp K F2) → ℂ) :
    ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < 0 then c k (u k) else if u k = 0 then 1 else 0) *
        G (C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) 0) =
      G x₀ :=
  sum_prod_ite_zero c _

/-- **Freeing the pair point of step `n`**: the weighted run at step `n + 1`, the pair points from
step `n + 1` on frozen at `0`, is the weighted run at step `n` followed by step `n` with its pair
point `a` weighted by `c n a`. -/
theorem sum_prod_blockRun_succ (c : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool) → ℂ)
    (Γ : Fin Nt → Symp K F2 → Symp K F2)
    (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2) (x₀ : Fin B → Symp K F2)
    {n : ℕ} (hn : n < Nt) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < n + 1 then c k (u k) else if u k = 0 then 1 else 0) *
        G (C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) (n + 1)) =
      ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < n then c k (u k) else if u k = 0 then 1 else 0) *
        ∑ a, c ⟨n, hn⟩ a * G (C.linkApply lk ⟨n, hn⟩ fun i =>
          if i = (C.gate ⟨n, hn⟩).anc₂ then pairPt (Γ ⟨n, hn⟩) a + Γ ⟨n, hn⟩
            (C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n
              (C.gate ⟨n, hn⟩).data)
          else if i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk x₀ (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n i) := by
  rw [sum_prod_ite_succ c hn]
  simp only [C.blockRun_succ_update Γ lk x₀ _ hn]

/-- The ideal state after `n` steps depends only on the gates of the steps before `n`. -/
theorem idealState_congr_lt {U U' : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    ∀ n, (∀ k : Fin Nt, (k : ℕ) < n → U k = U' k) →
      C.idealState U Lm ρ₀ n = C.idealState U' Lm ρ₀ n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    by_cases hn : n < Nt
    · rw [idealState, dite_eq_left hn, idealState, dite_eq_left hn, ih', stepState, stepState,
        h ⟨n, hn⟩ (Nat.lt_succ_self n)]
    · rw [idealState, dite_eq_right hn, idealState, dite_eq_right hn, ih']

/-- **Gates equal up to phases give the same ideal state**: if every gate `U' k` is `U k` times
a phase, the ideal states agree. -/
theorem idealState_congr_smul {U U' : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    (hU : ∀ k, ∃ c : ℂ, ‖c‖ = 1 ∧ U' k = c • U k)
    (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (n : ℕ) :
    C.idealState U' Lm ρ₀ n = C.idealState U Lm ρ₀ n := by
  have hstep : ∀ k σ, C.stepState U' Lm k σ = C.stepState U Lm k σ := by
    intro k σ
    obtain ⟨c, hc, h⟩ := hU k
    have hcc : star c * c = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
      simp
    have hb : ∀ d : Fin B, blockGate d (c • U k) = c • blockGate d (U k) := by
      intro d
      have ht : sumTensor (c • U k)
          (1 : Matrix ({i : Fin B // i ≠ d} × K → F2) ({i : Fin B // i ≠ d} × K → F2) ℂ) =
          c • sumTensor (U k) 1 := by
        ext u v
        simp [sumTensor, mul_assoc]
      rw [blockGate, blockGate, ht]
      rfl
    rw [stepState, stepState, h, hb, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul]
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < Nt
    · rw [idealState, dite_eq_left hn, idealState, dite_eq_left hn, ih, hstep]
    · rw [idealState, dite_eq_right hn, idealState, dite_eq_right hn, ih]

/-- **The Bell outcomes of the logical run**: the Bell outcome of step `k` is the first half `u₁`
of its pair point plus the point of its data block before the step (Gottesman
arXiv:1310.2984, Section 6, l.441: the outcome of the Bell measurement of the data block with the
first half of the pair). -/
def bellRun (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2)
    (Γ : Fin Nt → Symp K F2 → Symp K F2) (P0 : Fin B → Symp K F2)
    (u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool)) (k : Fin Nt) : Symp K F2 :=
  bpt ((u k).1 ∘ Sum.inl) ((u k).2 ∘ Sum.inl) +
    C.blockRun lk P0 (fun j F => pairPt (Γ j) (u j) + Γ j (F (C.gate j).data)) k (C.gate k).data

/-- **The chain up to step `n` with its Bell outcomes**, for any gates `U k` and any additive frame
maps `Γ k`: the pair points of the steps from `n` on are frozen at `0`, and the Bell outcomes of
these steps are read as `0`. This is the induction behind `TeleChain.sum_ppCoef_bellState`. -/
theorem sum_ppCoef_bellState_le {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Γ : Fin Nt → Symp K F2 → Symp K F2} (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q)
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (n : ℕ)
    (G : (Fin Nt → Symp K F2) → (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef ρ₀ x z * ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < n then ppCoef (teleState (U k)) (u k).1 (u k).2
          else if u k = 0 then 1 else 0) *
        G (fun k => if (k : ℕ) < n then C.bellRun lk Γ (blkOf (bpt x z)) u k else 0)
          (C.blockRun lk (blkOf (bpt x z))
            (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n) =
      ∑ h : Fin Nt → (K → Bool) × (K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < n then ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2
          else if h k = 0 then 1 else 0) *
        ∑ x, ∑ z, ppCoef (C.idealState (fun k => bellGate (U k) (Γ k) (bpt (h k).1 (h k).2))
          Lm ρ₀ n) x z *
          G (fun k => if (k : ℕ) < n then bpt (h k).1 (h k).2 else 0) (blkOf (bpt x z)) := by
  induction n generalizing G with
  | zero =>
    simp only [sum_prod_ite_zero fun (k : Fin Nt) (a : (K ⊕ K → Bool) × (K ⊕ K → Bool)) =>
        ppCoef (teleState (U k)) a.1 a.2,
      sum_prod_ite_zero (X := (K → Bool) × (K → Bool)) fun _ _ => ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2]
    simp only [Nat.not_lt_zero, ite_false]
    rfl
  | succ n ih =>
    by_cases hn : n < Nt
    · have hu : ∀ (P0 : Fin B → Symp K F2) (u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool)) a,
          (fun k : Fin Nt => if (k : ℕ) < n + 1 then
            C.bellRun lk Γ P0 (Function.update u ⟨n, hn⟩ a) k else 0) =
          Function.update (fun k : Fin Nt => if (k : ℕ) < n then C.bellRun lk Γ P0 u k else 0)
            ⟨n, hn⟩ (bpt (a.1 ∘ Sum.inl) (a.2 ∘ Sum.inl) + C.blockRun lk P0
              (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n
                (C.gate ⟨n, hn⟩).data) := by
        intro P0 u a
        funext k
        by_cases hk : k = ⟨n, hn⟩
        · subst hk
          rw [Function.update_self, ite_eq_left (Nat.lt_succ_self n), bellRun,
            Function.update_self, C.blockRun_update_of_le Γ lk P0 u hn a le_rfl]
        · rw [Function.update_of_ne hk]
          by_cases hlt : (k : ℕ) < n
          · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt, bellRun, bellRun,
              Function.update_of_ne hk, C.blockRun_update_of_le Γ lk P0 u hn a hlt.le]
          · have hkn : (k : ℕ) ≠ n := fun h => hk (Fin.ext h)
            rw [ite_eq_right (by omega), ite_eq_right hlt]
      have hh : ∀ (h : Fin Nt → (K → Bool) × (K → Bool)) m,
          (fun k : Fin Nt => if (k : ℕ) < n + 1 then
            bpt (Function.update h ⟨n, hn⟩ m k).1 (Function.update h ⟨n, hn⟩ m k).2 else 0) =
          Function.update (fun k : Fin Nt => if (k : ℕ) < n then bpt (h k).1 (h k).2 else 0)
            ⟨n, hn⟩ (bpt m.1 m.2) := by
        intro h m
        funext k
        by_cases hk : k = ⟨n, hn⟩
        · subst hk
          rw [Function.update_self, ite_eq_left (Nat.lt_succ_self n), Function.update_self]
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]
          by_cases hlt : (k : ℕ) < n
          · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
          · have hkn : (k : ℕ) ≠ n := fun h => hk (Fin.ext h)
            rw [ite_eq_right (by omega), ite_eq_right hlt]
      simp only [sum_prod_ite_succ (fun (k : Fin Nt) (a : (K ⊕ K → Bool) × (K ⊕ K → Bool)) =>
          ppCoef (teleState (U k)) a.1 a.2) hn,
        sum_prod_ite_succ (X := (K → Bool) × (K → Bool))
          (fun _ _ => ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2) hn, hu, hh,
        C.blockRun_succ_update Γ lk _ _ hn]
      refine (ih fun H F => ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
        ppCoef (teleState (U ⟨n, hn⟩)) a.1 a.2 *
          G (Function.update H ⟨n, hn⟩
              (bpt (a.1 ∘ Sum.inl) (a.2 ∘ Sum.inl) + F (C.gate ⟨n, hn⟩).data))
            (C.linkApply lk ⟨n, hn⟩ fun i =>
              if i = (C.gate ⟨n, hn⟩).anc₂ then
                pairPt (Γ ⟨n, hn⟩) a + Γ ⟨n, hn⟩ (F (C.gate ⟨n, hn⟩).data)
              else if i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁ then 0
              else F i)).trans ?_
      refine Finset.sum_congr rfl fun h _ => congrArg _ ?_
      refine (C.sum_ppCoef_stepState_bell_mul (U ⟨n, hn⟩) (Γ ⟨n, hn⟩) (hΓ ⟨n, hn⟩)
        (fun (m : (K → Bool) × (K → Bool)) k =>
          bellGate (U k) (Γ k) (bpt (Function.update h ⟨n, hn⟩ m k).1
            (Function.update h ⟨n, hn⟩ m k).2))
        (fun m => by simp only [Function.update_self]) (hlk ⟨n, hn⟩) _ fun p F =>
          G (Function.update (fun k : Fin Nt => if (k : ℕ) < n then bpt (h k).1 (h k).2 else 0)
            ⟨n, hn⟩ p) F).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
      rw [idealState, dite_eq_left hn, C.idealState_congr_lt
        (U := fun k => bellGate (U k) (Γ k) (bpt (Function.update h ⟨n, hn⟩ m k).1
          (Function.update h ⟨n, hn⟩ m k).2))
        (U' := fun k => bellGate (U k) (Γ k) (bpt (h k).1 (h k).2)) Lm ρ₀ n fun k hk => by
          rw [Function.update_of_ne fun h => by rw [h] at hk; exact lt_irrefl n hk]]
    · have hw : ∀ (k : Fin Nt), (k : ℕ) < n + 1 ↔ (k : ℕ) < n := fun k => by
        have := k.isLt
        omega
      simp only [hw, C.blockRun_of_le _ _ _ hn, idealState, dite_eq_right hn]
      exact ih G

/-- **The logical identification of a chain of teleported gates with its Bell outcomes**
(Gottesman arXiv:1310.2984, Section 6, l.441–445), for any gates `U k` and any additive frame
maps `Γ k`, and links acting on the points of the blocks as `lk e` (`hlk`). The signed pushforward
of the products of the coefficients of the initial state `ρ₀` at the point `F` and of the
vectorization states of the gates at the pair points `u k`, along the Bell outcomes
(`TeleChain.bellRun`) and the logical run in which step `k` writes `Γ k (u₁ k) + u₂ k + Γ k F_data`
on its second ancilla block, is `4^{-n Nt}` times the sum over the Bell outcomes `h` of the
phase-point expansion of the ideal state of the chain with the gates `X^{Γ h} U X^h`
(`PhaseTeleport.bellGate`), weighted at the Bell outcomes `h`: the state conditional on the Bell
outcomes is the ideal state of these gates. -/
theorem sum_ppCoef_bellState {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Γ : Fin Nt → Symp K F2 → Symp K F2} (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q)
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (G : (Fin Nt → Symp K F2) → (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef ρ₀ x z * ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (U k)) (u k).1 (u k).2) *
        G (C.bellRun lk Γ (blkOf (bpt x z)) u)
          (C.blockRun lk (blkOf (bpt x z))
            (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) Nt) =
      (((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2) ^ Nt * ∑ h : Fin Nt → (K → Bool) × (K → Bool), ∑ x, ∑ z,
        ppCoef (C.idealState (fun k => bellGate (U k) (Γ k) (bpt (h k).1 (h k).2)) Lm ρ₀ Nt)
          x z * G (fun k => bpt (h k).1 (h k).2) (blkOf (bpt x z)) := by
  have h := C.sum_ppCoef_bellState_le (U := U) hΓ hlk ρ₀ Nt G
  simp only [Fin.is_lt, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.mul_sum]

/-- **The chain up to step `n` in the phase-point calculus**: the pair points of the steps from
`n` on are frozen at `0`. For Pauli normalisers it is `TeleChain.sum_ppCoef_bellState_le` with the
Bell outcomes forgotten. -/
theorem sum_ppCoef_idealState_le {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Γ : Fin Nt → Symp K F2 → Symp K F2}
    (hU : ∀ k p, ∃ c : ℂ, ‖c‖ = 1 ∧ U k * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ k p)) (Symp.z (Γ k p)) * U k))
    (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q)
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (n : ℕ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef ρ₀ x z * ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < n then ppCoef (teleState (U k)) (u k).1 (u k).2
          else if u k = 0 then 1 else 0) *
        G (C.blockRun lk (blkOf (bpt x z))
          (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) n) =
      ∑ x, ∑ z, ppCoef (C.idealState U Lm ρ₀ n) x z * G (blkOf (bpt x z)) := by
  have hbell : ∀ h : Fin Nt → (K → Bool) × (K → Bool),
      C.idealState (fun k => bellGate (U k) (Γ k) (bpt (h k).1 (h k).2)) Lm ρ₀ n =
        C.idealState U Lm ρ₀ n := fun h =>
    C.idealState_congr_smul (U := U) (fun k => bellGate_eq_smul_of_normalizer (hU k) _) Lm ρ₀ n
  have hcount : ∑ h : Fin Nt → (K → Bool) × (K → Bool),
      (∏ k : Fin Nt, if (k : ℕ) < n then ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2
        else if h k = 0 then 1 else 0) = 1 := by
    rw [← Fintype.prod_sum fun (k : Fin Nt) (a : (K → Bool) × (K → Bool)) =>
      if (k : ℕ) < n then ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 else if a = 0 then 1 else 0]
    refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : (k : ℕ) < n
    · simp only [hk, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      field_simp
    · simp [hk]
  refine (C.sum_ppCoef_bellState_le hΓ hlk ρ₀ n fun _ F => G F).trans ?_
  simp only [hbell, ← Finset.sum_mul, hcount, one_mul]

/-- **The logical identification of a chain of teleported gates** (Gottesman arXiv:1310.2984,
Section 6, l.441–445). Let every gate `U k` normalize the Pauli operators with the additive frame
map `Γ k`, and let the link `e` of every step act on the state of the blocks by the permutation
matrix of `Lm e` and on the points of the blocks as `lk e` (`hlk`). Then the signed pushforward of
the products of the coefficients of the initial state `ρ₀` of the blocks at the point `F` and of
the vectorization states of the gates at the pair points `u k`, along the logical run in which
step `k` writes `Γ k (u₁ k) + u₂ k + Γ k F_data` on its second ancilla block (the read-out of the
teleportation with a Pauli correction, `TeleChain.pairLogicalRun` with the shifts
`PhaseTeleport.pairPt (Γ k) (u k)`), is the phase-point expansion of the ideal state of the blocks
after the chain (`TeleChain.idealState`): for every weight `G`, the two weighted sums agree. It is
`TeleChain.sum_ppCoef_bellState` with the Bell outcomes forgotten. -/
theorem sum_ppCoef_idealState {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Γ : Fin Nt → Symp K F2 → Symp K F2}
    (hU : ∀ k p, ∃ c : ℂ, ‖c‖ = 1 ∧ U k * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ k p)) (Symp.z (Γ k p)) * U k))
    (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q)
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef ρ₀ x z * ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (U k)) (u k).1 (u k).2) *
        G (C.blockRun lk (blkOf (bpt x z))
          (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) Nt) =
      ∑ x, ∑ z, ppCoef (C.idealState U Lm ρ₀ Nt) x z * G (blkOf (bpt x z)) := by
  rw [← C.sum_ppCoef_idealState_le hU hΓ hlk ρ₀ Nt G]
  simp only [Fin.is_lt, ite_true]

/-- **The output law of a chain of teleported gates is the Born law of its ideal state**
(Gottesman arXiv:1310.2984, Section 6, l.441–445). Under the hypotheses of
`TeleChain.sum_ppCoef_idealState`, reading every block at the end of the logical run in the `Z`
basis (`bas i = false`) or the `X` basis (`bas i = true`), the signed pushforward of the
coefficients of the initial state and of the vectorization states gives every outcome `y` the
Born probability of `y` in the ideal state after the chain (`PhaseTeleport.mixedBorn`). -/
theorem re_sum_readOut_eq_mixedBorn {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Γ : Fin Nt → Symp K F2 → Symp K F2}
    (hU : ∀ k p, ∃ c : ℂ, ‖c‖ = 1 ∧ U k * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ k p)) (Symp.z (Γ k p)) * U k))
    (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q)
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      blkOf (LogicalTeleport.permFrame (Lm e) p) = lk e (blkOf p))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (bas : Fin B → Bool)
    (y : Fin B → (K → F2) × (K → F2)) :
    (∑ x, ∑ z, ppCoef ρ₀ x z * ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (U k)) (u k).1 (u k).2) *
        if readOut bas (C.blockRun lk (blkOf (bpt x z))
          (fun k F => pairPt (Γ k) (u k) + Γ k (F (C.gate k).data)) Nt) = y then 1 else 0).re =
      mixedBorn (C.idealState U Lm ρ₀ Nt) bas y := by
  rw [C.sum_ppCoef_idealState hU hΓ hlk ρ₀ fun F => if readOut bas F = y then 1 else 0,
    ← ppPush_readOut]
  unfold ppPush
  simp only [mul_ite, mul_one, mul_zero]

/-! ### Transversal CNOT links -/

/-- **The transversal CNOT `e = (c, t)` on the bits of the blocks**: every qubit `(t, q)` of the
target block is added the bit of the qubit `(c, q)` of the control block; the identity when
`c = t`. -/
def linkBitLin (e : Fin B × Fin B) : (Fin B × K → F2) →ₗ[F2] (Fin B × K → F2) where
  toFun x p := if p.1 = e.2 ∧ e.1 ≠ e.2 then x p + x (e.1, p.2) else x p
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> abel
  map_smul' c x := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [Fintype K] [DecidableEq K] in
theorem linkBitLin_apply (e : Fin B × Fin B) (x : Fin B × K → F2) (p : Fin B × K) :
    linkBitLin e x p = if p.1 = e.2 ∧ e.1 ≠ e.2 then x p + x (e.1, p.2) else x p :=
  rfl

omit [Fintype K] [DecidableEq K] in
theorem linkBitLin_involutive (e : Fin B × Fin B) :
    Function.Involutive (linkBitLin (K := K) e) := by
  intro x
  funext p
  simp only [linkBitLin_apply]
  by_cases h : p.1 = e.2 ∧ e.1 ≠ e.2
  · have h' : ¬ ((e.1, p.2).1 = e.2 ∧ e.1 ≠ e.2) := fun h' => h.2 h'.1
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right h', add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **The transversal CNOT `e` on the bits of the blocks**, as an invertible linear map; its
permutation matrix is the transversal CNOT, the logical CNOT between two blocks of a CSS code
(Gottesman arXiv:1310.2984, Section 6, l.439). -/
def linkEquiv (e : Fin B × Fin B) : (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2) :=
  LinearEquiv.ofInvolutive (linkBitLin e) (linkBitLin_involutive e)

/-- **A transversal CNOT moves the points of the blocks as a link** (`TeleChain.linkSymp`): the
`X` part of the control is added to the target and the `Z` part of the target to the control. -/
theorem blkOf_permFrame_linkEquiv {e : Fin B × Fin B} (he : e.1 ≠ e.2)
    (p : Symp (Fin B × K) F2) :
    blkOf (LogicalTeleport.permFrame (linkEquiv e) p) = linkSymp e (blkOf p) := by
  funext i o
  rcases o with r | r
  · simp only [blkOf, LogicalTeleport.permFrame, linkSymp, linkAdd, linkPair, Symp.mk_inl,
      Symp.x_mk, linkEquiv, LinearEquiv.coe_ofInvolutive, linkBitLin_apply, Bool.false_eq_true,
      ite_false, Sum.elim_inl]
    by_cases hi : i = e.2
    · rw [ite_eq_left ⟨hi, he⟩, ite_eq_left hi]
      rfl
    · rw [ite_eq_right fun h => hi h.1, ite_eq_right hi]
  · simp only [blkOf, LogicalTeleport.permFrame, linkSymp, linkAdd, linkPair, Symp.mk_inr,
      Symp.z_mk, LogicalTeleport.dualV, ite_true, Sum.elim_inr, Prod.fst_swap, Prod.snd_swap]
    have hs : (linkEquiv e).symm (Pi.single (i, r) 1) =
        Pi.single (i, r) 1 + if i = e.1 then Pi.single (e.2, r) (1 : F2) else 0 := by
      funext q
      change linkBitLin e (Pi.single (i, r) 1) q = _
      rw [linkBitLin_apply]
      obtain ⟨j, s⟩ := q
      by_cases hj : j = e.2
      · subst hj
        rw [ite_eq_left ⟨rfl, he⟩]
        by_cases hie : i = e.1
        · subst hie
          simp [Pi.single_apply, he]
        · simp [Pi.single_apply, hie, Ne.symm hie]
      · rw [ite_eq_right fun h => hj h.1]
        by_cases hie : i = e.1
        · simp [hie, Pi.single_apply, hj]
        · simp [hie]
    rw [hs, dotProduct_add, dotProduct_single, mul_one]
    by_cases hie : i = e.1
    · rw [ite_eq_left hie, ite_eq_left hie, dotProduct_single, mul_one]
      subst hie
      rfl
    · rw [ite_eq_right hie, ite_eq_right hie, dotProduct_zero, add_zero]

/-! ### Sanity check: logical CNOT circuits -/

/-- Exactly one bit point has a given symplectic point. -/
theorem sum_sum_bpt_eq (p : Symp K F2) (f : ℂ) :
    ∑ x : K → Bool, ∑ z : K → Bool, (if bpt x z = p then f else 0) = f := by
  rw [← Fintype.sum_prod_type', Finset.sum_eq_single (ofF (Symp.x p), ofF (Symp.z p))]
  · rw [bpt_ofF, ite_eq_left rfl]
  · rintro ⟨a, b⟩ _ hab
    refine ite_eq_right fun h => hab ?_
    rw [← bpt_ofF p] at h
    obtain ⟨ha, hb⟩ := Symp.mk_inj.mp h
    exact Prod.ext (toF_injective ha) (toF_injective hb)
  · simp

/-- **For a logical CNOT circuit the pair point does not shift the run**: averaging a function of
`Γ u₁ + u₂ + w` against the coefficients of the vectorization state of the permutation matrix
`P_M`, `Γ` its frame map, gives the value at `w`, since the coefficients are uniform on the graph
`u₂ = Γ u₁` (`PhaseTeleport.ppCoef_teleState_permMat`). -/
theorem sum_ppCoef_teleState_permMat_mul (M : (K → F2) ≃ₗ[F2] (K → F2)) (H : Symp K F2 → ℂ)
    (w : Symp K F2) :
    ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool), ppCoef (teleState (LogicalTeleport.permMat M)) a.1 a.2 *
      H (pairPt (LogicalTeleport.permFrame M) a + w) = H w := by
  rw [Fintype.sum_prod_type, sum_sumArrow]
  simp only [sum_sumArrow, Sum.elim_comp_inl, Sum.elim_comp_inr, ppCoef_teleState_permMat,
    pairPt, ite_mul, zero_mul]
  have h : ∀ x₁ x₂ z₁ z₂ : K → Bool, (if bpt x₂ z₂ = LogicalTeleport.permFrame M (bpt x₁ z₁) then
      ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * H (LogicalTeleport.permFrame M (bpt x₁ z₁) + bpt x₂ z₂ + w)
      else 0) = if bpt x₂ z₂ = LogicalTeleport.permFrame M (bpt x₁ z₁) then
      ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * H w else 0 := by
    intro x₁ x₂ z₁ z₂
    split_ifs with hb
    · rw [hb, F2.vec_add_self, zero_add]
    · rfl
  simp only [h]
  calc _ = ∑ x₁ : K → Bool, ∑ z₁ : K → Bool, ∑ x₂ : K → Bool, ∑ z₂ : K → Bool,
        (if bpt x₂ z₂ = LogicalTeleport.permFrame M (bpt x₁ z₁) then
          ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * H w else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₁ : K → Bool, ∑ z₁ : K → Bool, ((2 : ℂ) ^ Fintype.card K)⁻¹ ^ 2 * H w := by
        simp only [sum_sum_bpt_eq]
    _ = H w := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
        field_simp

/-- **Sanity check: a chain of logical CNOT circuits is the pushforward along the logical run**.
If every gate is a permutation matrix `P_{M k}` of the logical bits, `|x⟩ ↦ |M k x⟩`, with its
frame map, then the signed pushforward of `TeleChain.sum_ppCoef_idealState` is the pushforward of
the coefficients of the initial state alone along the logical run with no shifts, in which step
`k` writes the frame of `M k` applied to its data block (the shape of
`TeleChain.logicalRun`, Gottesman arXiv:1310.2984, Section 6, l.441–443). -/
theorem sum_ppCoef_permMat_chain (M : Fin Nt → (K → F2) ≃ₗ[F2] (K → F2))
    (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2)
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef ρ₀ x z * ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (LogicalTeleport.permMat (M k))) (u k).1 (u k).2) *
        G (C.blockRun lk (blkOf (bpt x z)) (fun k F => pairPt (LogicalTeleport.permFrame (M k))
          (u k) + LogicalTeleport.permFrame (M k) (F (C.gate k).data)) Nt) =
      ∑ x, ∑ z, ppCoef ρ₀ x z * G (C.blockRun lk (blkOf (bpt x z))
        (fun k F => LogicalTeleport.permFrame (M k) (F (C.gate k).data)) Nt) := by
  have key : ∀ (x₀ : Fin B → Symp K F2) (n : ℕ) (G : (Fin B → Symp K F2) → ℂ),
      ∑ u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k : Fin Nt, if (k : ℕ) < n then
          ppCoef (teleState (LogicalTeleport.permMat (M k))) (u k).1 (u k).2
          else if u k = 0 then 1 else 0) *
        G (C.blockRun lk x₀ (fun k F => pairPt (LogicalTeleport.permFrame (M k)) (u k) +
          LogicalTeleport.permFrame (M k) (F (C.gate k).data)) n) =
      G (C.blockRun lk x₀ (fun k F => LogicalTeleport.permFrame (M k) (F (C.gate k).data)) n) := by
    intro x₀ n
    induction n with
    | zero =>
      intro G
      exact (C.sum_prod_blockRun_zero
        (fun k a => ppCoef (teleState (LogicalTeleport.permMat (M k))) a.1 a.2)
        (fun k => LogicalTeleport.permFrame (M k)) lk x₀ G).trans rfl
    | succ n ih =>
      intro G
      by_cases hn : n < Nt
      · rw [C.sum_prod_blockRun_succ (fun k a =>
          ppCoef (teleState (LogicalTeleport.permMat (M k))) a.1 a.2) _ lk x₀ hn G]
        refine (ih fun F => ∑ a : (K ⊕ K → Bool) × (K ⊕ K → Bool),
          ppCoef (teleState (LogicalTeleport.permMat (M ⟨n, hn⟩))) a.1 a.2 *
            G (C.linkApply lk ⟨n, hn⟩ fun i => if i = (C.gate ⟨n, hn⟩).anc₂ then
              pairPt (LogicalTeleport.permFrame (M ⟨n, hn⟩)) a +
                LogicalTeleport.permFrame (M ⟨n, hn⟩) (F (C.gate ⟨n, hn⟩).data)
            else if i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁ then 0
            else F i)).trans ?_
        rw [sum_ppCoef_teleState_permMat_mul (M ⟨n, hn⟩) (fun v => G (C.linkApply lk ⟨n, hn⟩
          fun i => if i = (C.gate ⟨n, hn⟩).anc₂ then v
            else if i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁ then 0
            else C.blockRun lk x₀ (fun k F =>
              LogicalTeleport.permFrame (M k) (F (C.gate k).data)) n i)),
          C.blockRun_succ _ _ _ hn]
      · have hw : ∀ (k : Fin Nt), (k : ℕ) < n + 1 ↔ (k : ℕ) < n := fun k => by
          have := k.isLt
          omega
        simp only [hw, C.blockRun_of_le _ _ _ hn]
        exact ih G
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg _ ?_
  rw [← key (blkOf (bpt x z)) Nt G]
  simp only [Fin.is_lt, ite_true]

end SingleShotBlocks.TeleChain
