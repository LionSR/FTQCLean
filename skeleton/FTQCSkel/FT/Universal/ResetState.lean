/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# The state after the resets of a program

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (the raw magic
states are prepared by physical locations; a faulty preparation leaves its qubit in any state,
possibly entangled with the environment) and Definition 10.2.

A program that begins with a reset of every qubit is run by a realization with block-local
faults. After the resets the memory is still `0` and the reduced state of the register is a
mixture of vectors which, at every qubit whose reset is not faulty, are `|0⟩` (after a
preparation) or `|A⟩` (after a preparation of the magic state) times a vector of the other
qubits, whatever the faults at the other resets do.

## Main statements

* `HilbertMB.MemTower.zeroAtE_mulVec`, `facTE_mulVec`: a block-local operator on other qubits
  keeps the factor at a qubit.
* `zeroAtE_prep`, `facTE_inj`: an ideal reset produces the factor.
* `exists_resetState`: the reduced state after the resets.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb]

/-- The qubit `q` of a vector of the register and the environment is in `|0⟩`, whatever the
configuration of the environment. -/
def ZeroAtE (Φ : (Q → F2) × (Q → Eb) → ℂ) (q : Q) : Prop :=
  ∀ e, DistillTower.ZeroAt (fun τ => Φ (τ, e)) q

/-- The qubit `q` of a vector of the register and the environment is in the magic state,
whatever the configuration of the environment. -/
def FacTE (Φ : (Q → F2) × (Q → Eb) → ℂ) (q : Q) : Prop :=
  ∀ e, DistillTower.FacT (fun τ => Φ (τ, e)) q

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] in
/-- The entries of a block-local operator vanish between configurations whose values at a qubit
outside the support differ. -/
theorem isBlockLocal_apply_eq_zero {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {q : Q} (hq : q ∉ S) {τ τ' : Q → F2}
    (hne : τ q ≠ τ' q) (e e' : Q → Eb) : K (τ, e) (τ', e') = 0 :=
  hK.1 (fun b => (τ b, e b)) (fun b => (τ' b, e' b)) ⟨q, hq, fun h => hne (congrArg Prod.fst h)⟩

omit [Fintype Q] [Fintype Eb] in
/-- The entries of a block-local operator do not depend on a common value at a qubit outside the
support. -/
theorem isBlockLocal_apply_update {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {q : Q} (hq : q ∉ S) (τ τ' : Q → F2) (e e' : Q → Eb)
    (a b : F2) :
    K (Function.update τ q a, e) (Function.update τ' q a, e') =
      K (Function.update τ q b, e) (Function.update τ' q b, e') := by
  have hS : ∀ v ∈ S, v ≠ q := fun v hv h => hq (h ▸ hv)
  refine Matrix.IsSupportedOn.apply_eq (X := fun _ : Q => F2 × Eb) hK
    (σ := fun v => (Function.update τ q a v, e v))
    (τ := fun v => (Function.update τ' q a v, e' v))
    (σ' := fun v => (Function.update τ q b v, e v))
    (τ' := fun v => (Function.update τ' q b v, e' v))
    (fun v hv => ?_) (fun v hv => ?_) (fun v _ => ?_)
  · simp [Function.update_of_ne (hS v hv)]
  · simp [Function.update_of_ne (hS v hv)]
  · by_cases hv : v = q
    · subst hv; simp
    · simp [Function.update_of_ne hv]

/-- A block-local operator on other qubits keeps the qubit `q` in `|0⟩`. -/
theorem zeroAtE_mulVec {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {q : Q} (hq : q ∉ S)
    {Φ : (Q → F2) × (Q → Eb) → ℂ} (h : ZeroAtE Φ q) : ZeroAtE (K *ᵥ Φ) q := by
  intro e τ hτ
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨τ', e'⟩ := p
  by_cases h' : τ' q = 0
  · rw [isBlockLocal_apply_eq_zero hK hq (by rwa [h']) e e', zero_mul]
  · rw [show Φ (τ', e') = 0 from h e' τ' h', mul_zero]

/-- A block-local operator on other qubits keeps the qubit `q` in the magic state. -/
theorem facTE_mulVec {K : Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ}
    {S : Finset Q} (hK : IsBlockLocal K S) {q : Q} (hq : q ∉ S)
    {Φ : (Q → F2) × (Q → Eb) → ℂ} (h : FacTE Φ q) : FacTE (K *ᵥ Φ) q := by
  intro e τ
  let f : (Q → F2) ≃ (Q → F2) := Function.Involutive.toPerm
    (fun τ' => Function.update τ' q (τ' q + 1)) fun τ' => by
      funext v
      by_cases hv : v = q
      · subst hv
        simp only [Function.update_self]
        rw [add_assoc, show (1 : F2) + 1 = 0 by decide, add_zero]
      · simp [Function.update_of_ne hv]
  simp only [mulVec, dotProduct, Finset.sum_mul]
  rw [← (f.prodCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨τ', e'⟩ := p
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  change K _ (Function.update τ' q (τ' q + 1), e') * Φ (Function.update τ' q (τ' q + 1), e') *
    _ = _
  rcases F2.eq_zero_or_eq_one (τ' q) with h0 | h0
  · have hτ' : τ' = Function.update τ' q 0 := by rw [← h0]; simp
    rw [h0, zero_add]
    conv_rhs => rw [hτ']
    rw [mul_assoc, h e' τ', ← mul_assoc, isBlockLocal_apply_update hK hq τ τ' e e' 1 0,
      mul_assoc]
  · have h1 : (1 : F2) + 1 = 0 := by decide
    rw [h0, h1, isBlockLocal_apply_eq_zero hK hq (by simp) e e',
      isBlockLocal_apply_eq_zero hK hq (τ' := τ') (by simp [h0]) e e']
    ring

/-- An ideal preparation of `|0⟩` leaves its qubit in `|0⟩`, on every vector. -/
theorem zeroAtE_prep (q : Q) (x : F2) (A : Matrix (Q → Eb) (Q → Eb) ℂ)
    (Φ : (Q → F2) × (Q → Eb) → ℂ) :
    ZeroAtE ((place1 q (ket0bra x) ⊗ₖ A) *ᵥ Φ) q := by
  intro e τ hτ
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨τ', e'⟩ := p
  simp [kroneckerMap_apply, CompiledEC.place1_apply, ket0bra, hτ]

/-- An ideal preparation of the magic state leaves its qubit in the magic state, on every
vector. -/
theorem facTE_inj (q : Q) (x : F2) (A : Matrix (Q → Eb) (Q → Eb) ℂ)
    (Φ : (Q → F2) × (Q → Eb) → ℂ) :
    FacTE ((place1 q (ketAbra x) ⊗ₖ A) *ᵥ Φ) q := by
  intro e τ
  have key : ∀ c, ((place1 q (ketAbra x) ⊗ₖ A) *ᵥ Φ) (Function.update τ q c, e) =
      magicAmp c * ∑ p : (Q → F2) × (Q → Eb),
        (if (∀ c', c' ≠ q → τ c' = p.1 c') ∧ p.1 q = x then A e p.2 * Φ p else 0) := by
    intro c
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kroneckerMap_apply, CompiledEC.place1_apply]
    have : (∀ c', c' ≠ q → Function.update τ q c c' = p.1 c') ↔ ∀ c', c' ≠ q → τ c' = p.1 c' :=
      forall_congr' fun c' => imp_congr_right fun hc => by rw [Function.update_of_ne hc]
    simp only [this, Function.update_self, ketAbra, of_apply]
    split_ifs <;> simp_all [mul_assoc]
  beta_reduce
  rw [key, key, mul_right_comm, mul_right_comm (magicAmp 0)]
  congr 1
  simp only [magicAmp, GateTeleportation.magicStateT_apply]
  simp only [one_ne_zero, ↓reduceIte]
  have h0 : (ZMod.val (0 : F2)) = 0 := rfl
  have h1 : (ZMod.val (1 : F2)) = 1 := rfl
  have he : Complex.exp (Real.pi / 4 * Complex.I) * Complex.exp (-1 * (Real.pi / 8 : ℝ) * Complex.I)
      = Complex.exp (1 * (Real.pi / 8 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h0, h1]
  norm_num at he ⊢
  linear_combination ((↑√2 : ℂ)⁻¹) ^ 2 * he


variable {Out : Type}

-- SKEL unit=g10.cp_reset_state size=L route=induction on the resets; pure decomposition of env
/-- **The reduced state after the resets** (Gottesman, Section 13.5): for a realization with
block-local faults of a program beginning with a reset of every qubit, after the resets the
memory is `0` and the reduced state of the register is a mixture of vectors `ψ k` of total
weight `1`; at every qubit whose reset is not faulty, every `ψ k` has the factor `|0⟩` (reset
by a preparation) or the magic state (reset by an injection). -/
theorem exists_resetState (q₀ : Q) (J : Finset Q) (body : List (QK Q))
    (hv : ∀ a ∈ resetKs J ++ body, a.Valid) (read : (Q → F2) → (Q → F2) → Out)
    [DecidableEq Eb] {F : Finset (Fin ((resetKs J ++ body).length + 2))}
    (r : (QSpec.ofList q₀ (resetKs J ++ body) hv read).circuit.ViewLocalRealization
      (QSpec.ofList q₀ (resetKs J ++ body) hv read).layout.blk Eb F) :
    ∃ (n : ℕ) (ψ : Fin n → (Q → F2) → ℂ),
      (fun m : Q → F2 => partialTraceRight
        (r.toViewRealization.toRealization.state (Fintype.card Q) m)) =
        (Pi.single (0 : Q → F2) (∑ k, vecMulVec (ψ k) (star (ψ k))) :
          (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      ∀ q, (∀ j ∈ F, (j : ℕ) ≠ resetLoc q) →
        (q ∉ J → ∀ k, DistillTower.ZeroAt (ψ k) q) ∧
        (q ∈ J → ∀ k, DistillTower.FacT (ψ k) q) := by
  sorry

end MemTower

end HilbertMB
