/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSChoiPair
import FTQCLean.FT.Tower.MagicJunctionLaw

/-!
# The state delivered by the junction

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate `U` through
the encoded ancilla `(1 ⊗ U)|Φ⟩`; for the `T` gate this ancilla is a magic state, and the source
prepares it in a concatenated code. This library builds it instead from a CSS Choi state and one
raw one-qubit magic state by a junction of four locations (`FTQCLean.Tower.magicOut`). This file
gives the state-level description of the junction.

The junction takes a state `σ` of the qubits `O ⊕ {a'}` and a state `τ` of a raw qubit `m`,
applies a controlled-NOT from `m` to `a'`, measures `X` on `m` (outcome `s`) and `Z` on `a'`
(outcome `t`), and keeps `O`. Its Kraus operator for the outcomes `(t, s)` is
`2^{-1/2} ∑_c (-1)^{s c} ⟨t + c|_{a'} ⟨c|_m`, so the unnormalized state left on `O` is
`junctionState σ τ t s`, with entries
`J(u, v) = 1/2 ∑_{c, c'} (-1)^{s (c + c')} σ(u ⊕ (t + c), v ⊕ (t + c')) τ(c, c')`.

On phase-point coefficients the junction moves points (`ppCoef_junctionState`): the coefficient
of `J` at `(x, z)` is the sum over the points `(a, b)` of `τ` of the coefficient of `τ` there
times that of `σ` at `(x ⊕ (a + t), z ⊕ (b + s))`. This is the left side of the junction
identity `FTQCLean.Tower.sum_ppCoef_choiCode`, so for a Choi state conjugated by a Pauli
operator `e` and the raw magic state `magicRho` the junction leaves `1/4` times the encoded `T`
pair corrected by the logical Pauli operator that `FTQCLean.Tower.magicFr` computes
(`ppCoef_junctionState_magicPair`).

On the circuit side, the junction composite `magicOut X'` follows `X'` by four locations: the
preparation of `m` in `|+⟩`, the controlled-NOT, and the two measurements. At the branch vector
`ψ` of `X'`, the record law of the composite is the sum over `τ(a') = t` of
`1/4 |ψ(τ) + (-1)^s ψ(τ[a' ↦ t + 1])|²` (`recLaw_glue_junction`), which is the trace of the
junction state of the reduced state of `ψ` with `m` in `|+⟩` (`trace_junctionState_outTrace`).
When `X'` prepares a Choi state, that trace is `1/4` of the record probability of `X'`
(`trace_junctionState_choiCode`), so each junction outcome has probability `1/4`
(`recLaw_magicOut_of_prepares`).

## Main definitions

* `FTQCLean.Tower.junctionState`: the unnormalized state left on `O` by the junction.

## Main statements

* `FTQCLean.Tower.ppCoef_junctionState`: the junction on phase-point coefficients.
* `FTQCLean.Tower.ppCoef_junctionState_magicPair`: the junction applied to a Pauli conjugate of
  the Choi state of the encoded Bell pairs and to the raw magic state.
* `FTQCLean.Tower.recLaw_glue_junction`: the record law of the junction composite in the branch
  vector of the first circuit.
* `FTQCLean.Tower.trace_junctionState_choiCode`: the junction leaves trace `1/4` on a Choi
  state.
* `FTQCLean.Tower.recLaw_magicOut_of_prepares`: the record law of the junction composite of a
  circuit that prepares a Choi state.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

/-! ### The state left by the junction -/

section State

variable {O : Type}

/-- **The state left by the junction** (this library's construction; Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic ancilla in a concatenated
code). A state `σ` of `O ⊕ {a'}` and a state `τ` of a raw qubit `m` are joined by a
controlled-NOT from `m` to `a'`; `X` is measured on `m` with outcome `s` and `Z` on `a'` with
outcome `t`. The unnormalized state left on `O` has the entry
`1/2 ∑_{c, c'} (-1)^{s (c + c')} σ(u ⊕ (t + c), v ⊕ (t + c')) τ(c, c')` at `(u, v)`; its trace is
the probability of the outcomes `(t, s)`. -/
noncomputable def junctionState (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (t s : F2) : Matrix (O → F2) (O → F2) ℂ :=
  Matrix.of fun u v => 2⁻¹ * ∑ c : Unit → F2, ∑ c' : Unit → F2,
    sg (s * (c () + c' ())) * σ (Sum.elim u (c + fun _ => t)) (Sum.elim v (c' + fun _ => t)) *
      τ c c'

theorem junctionState_apply (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (t s : F2) (u v : O → F2) :
    junctionState σ τ t s u v = 2⁻¹ * ∑ c : Unit → F2, ∑ c' : Unit → F2,
      sg (s * (c () + c' ())) * σ (Sum.elim u (c + fun _ => t)) (Sum.elim v (c' + fun _ => t)) *
        τ c c' :=
  rfl

variable [Fintype O] [DecidableEq O]

/-- **The junction on phase-point coefficients**: the coefficient of the state left by the
junction at `(x, z)` is the sum over the points `(a, b)` of the raw state `τ` of its coefficient
there times the coefficient of `σ` at `(x ⊕ (a + t), z ⊕ (b + s))`. The controlled-NOT moves the
`X` coordinate of the raw qubit onto `a'` and the `Z` coordinate of `a'` onto the raw qubit, and
the two measurements read them. -/
theorem ppCoef_junctionState (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (t s : F2) (x z : O → Bool) :
    ppCoef (junctionState σ τ t s) x z = ∑ a : Unit → Bool, ∑ b : Unit → Bool, ppCoef τ a b *
      ppCoef σ (Sum.elim x (a + ofF fun _ => t)) (Sum.elim z (b + ofF fun _ => s)) := by
  set T : Unit → F2 := fun _ => t
  set S : Unit → F2 := fun _ => s
  have hdot : ∀ β w : Unit → F2, β ⬝ᵥ w = β () * w () := fun β w => by
    simp [dotProduct]
  have hR : ∑ a : Unit → Bool, ∑ b : Unit → Bool, ppCoef τ a b *
      ppCoef σ (Sum.elim x (a + ofF T)) (Sum.elim z (b + ofF S)) =
      ∑ α : Unit → F2, ∑ β : Unit → F2, (2⁻¹ * ∑ c : Unit → F2, τ c α * sg (β ⬝ᵥ (c + α))) *
        (((2 : ℂ) ^ (Fintype.card O + 1))⁻¹ * ∑ u : O → F2, ∑ y : Unit → F2,
          σ (Sum.elim u y) (Sum.elim (toF x) (α + T)) *
            (sg (toF z ⬝ᵥ (u + toF x)) * sg ((β + S) ⬝ᵥ (y + (α + T))))) := by
    rw [← Fintype.sum_equiv (eqvF Unit) _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fintype.sum_equiv (eqvF Unit) _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [eqvF, Equiv.coe_fn_mk]
    unfold ppCoef
    rw [Fintype.card_sum, Fintype.card_unit, pow_one, sum_sumArrow]
    simp only [toF_elim, toF_add, toF_ofF, ← Sum.elim_add_add, sumElim_dotProduct_sumElim,
      sg_add]
  have hL : ppCoef (junctionState σ τ t s) x z = ∑ c : Unit → F2, ∑ α : Unit → F2, ∑ u : O → F2,
      ((2 : ℂ) ^ Fintype.card O)⁻¹ * 2⁻¹ * (sg (s * (c () + α ())) *
        σ (Sum.elim u (c + T)) (Sum.elim (toF x) (α + T)) * τ c α *
          sg (toF z ⬝ᵥ (u + toF x))) := by
    unfold ppCoef
    simp only [junctionState_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  have hβ : ∀ c y α : Unit → F2, ∑ β : Unit → F2, sg (β ⬝ᵥ (c + α)) *
      sg ((β + S) ⬝ᵥ (y + (α + T))) = if y = c + T then 2 * sg (s * (c () + α ())) else 0 := by
    intro c y α
    have e : ∀ β : Unit → F2, sg (β ⬝ᵥ (c + α)) * sg ((β + S) ⬝ᵥ (y + (α + T))) =
        sg (S ⬝ᵥ (y + (α + T))) * sg ((c + y + T) ⬝ᵥ β) := fun β => by
      rw [← sg_add, ← sg_add]
      congr 1
      simp only [hdot, Pi.add_apply]
      linear_combination (β () * α ()) * F2.add_self 1
    simp only [e, ← Finset.mul_sum, sum_sg_dot_F2, Fintype.card_unit, pow_one]
    have hiff : c + y + T = 0 ↔ y = c + T := by
      rw [show c + y + T = y + (c + T) by abel, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
    rw [if_congr hiff rfl rfl]
    split_ifs with hy
    · subst hy
      rw [mul_comm]
      congr 2
      simp only [hdot, Pi.add_apply]
      linear_combination (s * t) * F2.add_self 1
    · rw [mul_zero]
  rw [hL, hR]
  calc _ = ∑ α : Unit → F2, ∑ c : Unit → F2, ∑ u : O → F2, ∑ y : Unit → F2,
        2⁻¹ * ((2 : ℂ) ^ (Fintype.card O + 1))⁻¹ * (τ c α *
          σ (Sum.elim u y) (Sum.elim (toF x) (α + T)) * sg (toF z ⬝ᵥ (u + toF x))) *
          ∑ β : Unit → F2, sg (β ⬝ᵥ (c + α)) * sg ((β + S) ⬝ᵥ (y + (α + T))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun u _ => ?_
        simp only [hβ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ => ?_
        conv_lhs => simp only [Finset.mul_sum]
        conv_rhs => simp only [Finset.mul_sum, Finset.sum_mul]
        refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun c _ => ?_)
        ring

omit [Fintype O] [DecidableEq O] in
/-- Shifting a point of `O ⊕ {a'}` with an extra bit `a + t` by a vector `e` over `F2`: the
extra bit becomes `a + (t + e(a'))`. -/
theorem elim_add_ofF {R : Type} (x : R → Bool) (a : Unit → Bool) (t : F2) (e : R ⊕ Unit → F2) :
    Sum.elim x (a + ofF fun _ => t) + ofF e =
      Sum.elim (x + ofF fun r => e (Sum.inl r))
        (a + fun _ => decide (t + e (Sum.inr ()) = 1)) := by
  funext i
  rcases i with r | u
  · rfl
  · cases u
    simp only [Pi.add_apply, Sum.elim_inr, ofF]
    generalize a () = b
    rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (e (Sum.inr ())) with h | h <;> cases b <;> simp [h]

end State

/-! ### The junction on the Choi state of the encoded Bell pairs -/

section Magic

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)

/-- **The junction delivers the encoded `T` pair** (this library's construction, not
Gottesman's: the source, `arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic
ancilla `(1 ⊗ T_q)|Φ⟩` in a concatenated code). Let `σ` have the coefficients of `k` times the
Choi state of the logical `Z` of the second block on the encoded Bell pairs, shifted by the
Pauli operator `e` (a tower output corrected by its frame, with residual error). The junction
with the raw magic state `T|+⟩` leaves, at the outcomes `(t, s)`, `k/4` times the encoded `T`
pair `cssPairInRho C (teleState T_q)` corrected by the Pauli operator `e` on the pair plus the
logical operator `X̄^{t + e_x(a')} Z̄^{s + e_z(a')}`, with `X̄ = pairLogX C q` and
`Z̄ = pairLogZ C q`: the frame that `FTQCLean.Tower.magicFr` computes. -/
theorem ppCoef_junctionState_magicPair (q : cssLogPiv C)
    {σ : Matrix ((Q ⊕ Q) ⊕ Unit → F2) ((Q ⊕ Q) ⊕ Unit → F2) ℂ} {k : ℂ}
    {e : Symp ((Q ⊕ Q) ⊕ Unit) F2}
    (hσ : ∀ x z, ppCoef σ x z = k * ppCoef (cssRho (choiCode (bellXCode C) (pairLogZ C q)))
      (x + ofF (Symp.x e)) (z + ofF (Symp.z e)))
    (t s : F2) (x z : Q ⊕ Q → Bool) :
    ppCoef (junctionState σ magicRho t s) x z = k * 4⁻¹ *
      ppCoef (cssPairInRho C (teleState (Clifford.tGate q)))
        (x + ofF (Symp.x (Symp.comap Sum.inl e + junctionPauli (pairLogX C q) (pairLogZ C q)
          (t + e (.inl (.inr ()))) (s + e (.inr (.inr ()))))))
        (z + ofF (Symp.z (Symp.comap Sum.inl e + junctionPauli (pairLogX C q) (pairLogZ C q)
          (t + e (.inl (.inr ()))) (s + e (.inr (.inr ())))))) := by
  have hb : ∀ v : F2, bf (decide (v = 1)) = v := fun v => congrFun (toF_ofF fun _ : Unit => v) ()
  rw [ppCoef_junctionState]
  simp only [hσ, elim_add_ofF]
  calc _ = k * ∑ a : Unit → Bool, ∑ b : Unit → Bool, ppCoef magicRho a b *
        ppCoef (cssRho (choiCode (bellXCode C) (pairLogZ C q)))
          (Sum.elim (x + ofF fun r => Symp.x e (Sum.inl r))
            (a + fun _ => decide (t + Symp.x e (Sum.inr ()) = 1)))
          (Sum.elim (z + ofF fun r => Symp.z e (Sum.inl r))
            (b + fun _ => decide (s + Symp.z e (Sum.inr ()) = 1))) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
        rw [sum_ppCoef_magicPair, ← mul_assoc]
        congr 2 <;> refine toF_injective ?_ <;>
          rw [toF_add, toF_add, toF_ofF, toF_ofF, toF_add, toF_ofF, hb] <;> funext r <;>
          simp [junctionPauli, add_assoc]

end Magic

/-! ### The record law of the junction circuit -/

section Circuit

open Noiseless

variable {Out O : Type} (X' : OutCirc Out (O ⊕ Unit))

/-- **The junction locations placed on the composite qubits**: at the junction record `s₂`, the
branch operators of the four junction locations, moved to the qubits of `X'` and the two junction
qubits, are, in order of application, a Hadamard gate on `m` (the preparation of `|+⟩`), the
controlled-NOT from `m` to the output qubit `a'` of `X'`, the projection for the outcome `s₂ 2`
of `X` on `m`, and the projection for the outcome `s₂ 3` of `Z` on `a'`. -/
theorem placeAlong_junction_locOp (s₂ : Fin 4 → F2) :
    ManyBody.placeAlong (X := fun _ : X'.circ.Q ⊕ Fin 2 => F2)
        (Frag.glueMap (choiIn X') junctionIn) (junctionFrag.locOp s₂) =
      Pauli.measProj (Pauli.Z (Sum.inl (X'.out (Sum.inr ())) : X'.circ.Q ⊕ Fin 2)) (s₂ 3) *
        Pauli.measProj (Pauli.X (Sum.inr 0 : X'.circ.Q ⊕ Fin 2)) (s₂ 2) *
        (if s₂ 1 = 0 then Clifford.cnot (Sum.inr 0) (Sum.inl (X'.out (Sum.inr ()))) else 0) *
        (if s₂ 0 = 0 then Clifford.hadamard (Sum.inr 0 : X'.circ.Q ⊕ Fin 2) else 0) := by
  have hJ : junctionFrag.locOp s₂ =
      instrMat (junctionOp 3).instr (s₂ 3) * instrMat (junctionOp 2).instr (s₂ 2) *
        instrMat (junctionOp 1).instr (s₂ 1) * instrMat (junctionOp 0).instr (s₂ 0) := by
    simp [Frag.locOp, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, mul_assoc]
  have hm := glueMap_junction_zero (choiIn X')
  have ha := glueMap_junction_one (choiIn X')
  have hp : ∀ j : Fin 4, ManyBody.placeAlong (X := fun _ : X'.circ.Q ⊕ Fin 2 => F2)
      (Frag.glueMap (choiIn X') junctionIn) (instrMat (junctionOp j).instr (s₂ j)) =
      instrMat ((junctionOp j).map (Frag.glueMap (choiIn X') junctionIn)).instr (s₂ j) :=
    fun j => (Op.locMat_map _ (junctionOp j) (s₂ j)).symm
  rw [hJ, ManyBody.placeAlong_mul, ManyBody.placeAlong_mul, ManyBody.placeAlong_mul,
    hp, hp, hp, hp]
  have hc : choiIn X' () = X'.out (Sum.inr ()) := rfl
  rw [← hc, ← ha, ← hm]
  rfl

/-- **The Hadamard gate on a fresh junction qubit**: on a vector extended by `|00⟩` on the two
junction qubits, the Hadamard gate on `m` leaves `2^{-1/2} ψ(τ)` at every configuration `τ ⊕ μ`
with `μ(a) = 0`, whatever the bit of `m`. -/
theorem hadamard_mulVec_zeroExt (ψ : (X'.circ.Q → F2) → ℂ) (σ : X'.circ.Q ⊕ Fin 2 → F2) :
    (Clifford.hadamard (Sum.inr 0 : X'.circ.Q ⊕ Fin 2) *ᵥ (zeroExt (Z₂ := Fin 2) *ᵥ ψ)) σ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        if σ (Sum.inr 1) = 0 then ψ (fun q => σ (Sum.inl q)) else 0 := by
  rw [mulVec, dotProduct]
  simp only [Clifford.hadamard, Qubit.onSite_apply]
  rw [Finset.sum_eq_single (Function.update σ (Sum.inr 0) 0)]
  · rw [ite_eq_left fun i hi => (Function.update_of_ne hi _ _).symm, zeroExt_mulVec_apply]
    have hc : (∀ u, Function.update σ (Sum.inr 0) 0 (Sum.inr u) = 0) ↔ σ (Sum.inr 1) = 0 := by
      constructor
      · intro h
        simpa [Function.update_of_ne (show (Sum.inr 1 : X'.circ.Q ⊕ Fin 2) ≠ Sum.inr 0 by simp)]
          using h 1
      · intro h u
        fin_cases u
        · simp
        · simpa [Function.update_of_ne (show (Sum.inr 1 : X'.circ.Q ⊕ Fin 2) ≠ Sum.inr 0 by simp)]
            using h
    have hq : (fun q => Function.update σ (Sum.inr 0) 0 (Sum.inl q)) = fun q => σ (Sum.inl q) :=
      funext fun q => Function.update_of_ne Sum.inl_ne_inr _ _
    simp only [hc, hq, Function.update_self, Qubit.hadamard, Matrix.smul_apply, of_apply,
      ZMod.val_zero, mul_zero, pow_zero, smul_eq_mul, mul_one]
  · intro τ _ hτ
    split_ifs with h
    · have h0 : τ (Sum.inr 0) ≠ 0 := fun h0 => hτ (by
        funext i
        by_cases hi : i = Sum.inr 0
        · subst hi
          simp [h0]
        · rw [Function.update_of_ne hi]
          exact (h i hi).symm)
      rw [zeroExt_mulVec_apply, ite_eq_right fun h' => absurd (h' 0) h0, mul_zero]
    · rw [zero_mul]
  · simp

/-- **The junction branch vector**: at the outcomes `t` of `Z` on `a'` and `s` of `X` on `m`,
the junction applied to `ψ ⊗ |00⟩` has, at `τ ⊕ μ` with `τ(a') = t` and `μ(a) = 0`, the
amplitude `(2√2)^{-1} (ψ(τ[a' ↦ t + μ(m)]) + (-1)^s ψ(τ[a' ↦ t + μ(m) + 1]))`, and `0`
elsewhere. -/
theorem junction_mulVec_apply (ψ : (X'.circ.Q → F2) → ℂ) (t s : F2) (τ : X'.circ.Q → F2)
    (μ : Fin 2 → F2) :
    ((Pauli.measProj (Pauli.Z (Sum.inl (X'.out (Sum.inr ())) : X'.circ.Q ⊕ Fin 2)) t *
        Pauli.measProj (Pauli.X (Sum.inr 0 : X'.circ.Q ⊕ Fin 2)) s *
        Clifford.cnot (Sum.inr 0) (Sum.inl (X'.out (Sum.inr ()))) *
        Clifford.hadamard (Sum.inr 0 : X'.circ.Q ⊕ Fin 2)) *ᵥ (zeroExt (Z₂ := Fin 2) *ᵥ ψ))
        (Sum.elim τ μ) =
      if τ (X'.out (Sum.inr ())) = t ∧ μ 1 = 0 then
        (2 * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
          (ψ (Function.update τ (X'.out (Sum.inr ())) (t + μ 0)) +
            sg s * ψ (Function.update τ (X'.out (Sum.inr ())) (t + μ 0 + 1)))
      else 0 := by
  set a := X'.out (Sum.inr ())
  have hX : ∀ (v : (X'.circ.Q ⊕ Fin 2 → F2) → ℂ) σ,
      (Pauli.measProj (Pauli.X (Sum.inr 0 : X'.circ.Q ⊕ Fin 2)) s *ᵥ v) σ =
        2⁻¹ * (v σ + sg s * v (σ + Pi.single (Sum.inr 0) 1)) := by
    intro v σ
    rw [measProj_X, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
      DistillTower.pmat_mulVec_apply, zero_dotProduct, sg_zero, one_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    GateTeleportation.measProj_Z_eq_diagonal, mulVec_diagonal, hX,
    GateTeleportation.cnot_mulVec_apply Sum.inr_ne_inl,
    GateTeleportation.cnot_mulVec_apply Sum.inr_ne_inl, hadamard_mulVec_zeroExt,
    hadamard_mulVec_zeroExt]
  have e1 : ∀ (μ' : Fin 2 → F2) w, (fun q => Function.update (Sum.elim τ μ') (Sum.inl a) w
      (Sum.inl q)) = Function.update τ a w := fun μ' w => by
    funext q
    by_cases hq : q = a
    · subst hq
      simp
    · rw [Function.update_of_ne (fun h => hq (Sum.inl_injective h)), Function.update_of_ne hq]
      rfl
  have e2 : ∀ (μ' : Fin 2 → F2) w j,
      Function.update (Sum.elim τ μ') (Sum.inl a) w (Sum.inr j) = μ' j :=
    fun μ' w j => Function.update_of_ne Sum.inr_ne_inl _ _
  have e3 : Sum.elim τ μ + Pi.single (Sum.inr 0) 1 = Sum.elim τ (μ + Pi.single 0 1) := by
    funext i
    rcases i with q | j
    · simp
    · simp [Pi.single_apply]
  rw [e3]
  simp only [Sum.elim_inl, Sum.elim_inr, e1, e2, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero]
  by_cases ht : τ a = t
  · subst ht
    by_cases hμ : μ 1 = 0
    · simp only [hμ, and_self, ite_true, one_mul, add_assoc]
      ring
    · simp [hμ]
  · simp [ht]

/-- **The record law of the composite circuit, in the branch vector of `X'`**: the record `s` of
the circuit `X'` followed by the junction has probability `0` unless the two gate locations of
the junction record `0`, and otherwise the sum over the configurations `τ` of the qubits of `X'`
with `τ(a') = t` of `1/4 |ψ(τ) + (-1)^s ψ(τ[a' ↦ t + 1])|²`, where `ψ` is the branch vector of
`X'` at its part of the record, `t` the outcome of `Z` on `a'` and `s` that of `X` on `m`. -/
theorem recLaw_glue_junction
    (s : (X'.circ.frag.glue junctionFrag (choiIn X') junctionIn).Loc → F2) :
    (X'.circ.frag.glue junctionFrag (choiIn X') junctionIn).recLaw s =
      if s (Sum.inr 0) = 0 ∧ s (Sum.inr 1) = 0 then ∑ τ : X'.circ.Q → F2,
        if τ (X'.out (Sum.inr ())) = s (Sum.inr 3) then 4⁻¹ * Complex.normSq
          ((X'.circ.frag.locOp (fun l => s (Sum.inl l)) *ᵥ Pi.single 0 1) τ +
            sg (s (Sum.inr 2)) * (X'.circ.frag.locOp (fun l => s (Sum.inl l)) *ᵥ Pi.single 0 1)
              (Function.update τ (X'.out (Sum.inr ())) (s (Sum.inr 3) + 1))) else 0
      else 0 := by
  rw [Frag.recLaw_eq_nsq, Frag.locOp_glue, ← mulVec_mulVec, placeAlong_inl_mulVec_vac,
    placeAlong_junction_locOp]
  by_cases h0 : s (Sum.inr 0) = 0
  · by_cases h1 : s (Sum.inr 1) = 0
    · rw [ite_eq_left (And.intro h0 h1), ite_eq_left h1, ite_eq_left h0, nsq, sum_sumArrow]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [junction_mulVec_apply]
      set ψ := X'.circ.frag.locOp (fun l => s (Sum.inl l)) *ᵥ Pi.single 0 1
      set a := X'.out (Sum.inr ())
      rw [← (piFinTwoEquiv fun _ => F2).symm.sum_comp, Fintype.sum_prod_type]
      simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
      have hn : Complex.normSq (2 * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = 8⁻¹ := by
        rw [Complex.normSq_inv, Complex.normSq_mul, Complex.normSq_ofReal,
          Real.mul_self_sqrt zero_le_two]
        norm_num [Complex.normSq_apply]
      have hsg : Complex.normSq (sg (s (Sum.inr 2))) = 1 := by
        rcases F2.eq_zero_or_eq_one (s (Sum.inr 2)) with h | h <;> simp [h]
      have hswap : ∀ A B : ℂ, Complex.normSq (B + sg (s (Sum.inr 2)) * A) =
          Complex.normSq (A + sg (s (Sum.inr 2)) * B) := fun A B => by
        rw [← one_mul (Complex.normSq (B + _)), ← hsg, ← Complex.normSq_mul]
        congr 1
        rw [mul_add, ← mul_assoc, ← sg_add, F2.add_self, sg_zero, one_mul, add_comm]
      by_cases hτ : τ a = s (Sum.inr 3)
      · simp only [hτ, true_and, apply_ite Complex.normSq, map_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Complex.normSq_mul, hn, F2.sum_univ_two]
        rw [add_zero, add_assoc (s (Sum.inr 3)) 1 1, F2.add_self, add_zero, ← hτ,
          Function.update_eq_self, hswap]
        ring
      · simp [hτ]
    · simp [h1]
  · simp [h0]

end Circuit

/-! ### The trace of the junction state -/

section Trace

open Noiseless

variable {Q O : Type} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]

omit [Fintype Q] in
/-- Changing a joined configuration at an output qubit changes the configuration of the output
qubits there. -/
theorem update_outJoin (out : O ↪ Q) (A : O → F2) (c : OutRest out → F2) (o : O) (v : F2) :
    Function.update (outJoin out A c) (out o) v = outJoin out (Function.update A o v) c := by
  funext q
  by_cases h : ∃ o', out o' = q
  · obtain ⟨o', rfl⟩ := h
    by_cases ho : o' = o
    · subst ho
      simp
    · rw [Function.update_of_ne (out.injective.ne ho), outJoin_out, outJoin_out,
        Function.update_of_ne ho]
  · have hq : q ≠ out o := fun hq => h ⟨o, hq.symm⟩
    rw [Function.update_of_ne hq]
    simp only [outJoin, dite_eq_right h]

/-- **The trace of the junction state of a pure state, with `m` prepared in `|+⟩`**: for the
reduced state on `O ⊕ {a'}` of `|ψ⟩⟨ψ|` and the state `|+⟩⟨+|` of `m`, the trace of the junction
state at the outcomes `(t, s)` is the sum over the configurations `τ` with `τ(a') = t` of
`1/4 |ψ(τ) + (-1)^s ψ(τ[a' ↦ t + 1])|²`. -/
theorem trace_junctionState_outTrace (out : O ⊕ Unit ↪ Q) (ψ : (Q → F2) → ℂ) (t s : F2) :
    (junctionState (outTrace out (vecMulVec ψ (star ψ))) (cssRho ⊤) t s).trace =
      ((∑ τ : Q → F2, if τ (out (Sum.inr ())) = t then 4⁻¹ * Complex.normSq
        (ψ τ + sg s * ψ (Function.update τ (out (Sum.inr ())) (t + 1))) else 0 : ℝ) : ℂ) := by
  have hcard : (Nat.card {x : Unit → F2 // True} : ℂ) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_unit]
    norm_num
  have h11 : (1 : F2) + 1 = 0 := rfl
  have hU : ∀ f : (Unit → F2) → ℂ, ∑ c, f c = f 0 + f (fun _ => 1) := fun f => by
    rw [← (Equiv.funUnique Unit F2).symm.sum_comp, F2.sum_univ_two]
    rfl
  have hR : ∀ g : (Unit → F2) → ℝ, (∑ b : Unit → F2, if b () = t then g b else 0) =
      g (fun _ => t) := fun g => by
    rw [Finset.sum_eq_single (fun _ => t)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right fun h => absurd (funext fun u => h) hb
    · exact fun h => absurd (mem_univ _) h
  have h1t : (fun _ : Unit => (1 : F2)) + (fun _ => t) = fun _ => t + 1 := by
    funext
    simp [add_comm]
  rw [← (outJoinEquiv out).sum_comp, Fintype.sum_prod_type, sum_sumArrow]
  simp only [show ∀ x, outJoinEquiv out x = outJoin out x.1 x.2 from fun _ => rfl, outJoin_out,
    update_outJoin, Sum.elim_inr, Sum.update_elim_inr]
  have hup : Function.update (fun _ : Unit => t) () (t + 1) = fun _ => t + 1 := by
    funext
    simp
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm]
  simp only [hR, hup]
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [diag_apply, junctionState_apply, outTrace, vecMulVec_apply, cssRho_apply,
    Submodule.mem_top, and_self, ite_true, hcard, hU, zero_add, h1t, Pi.star_apply,
    Pi.zero_apply, add_zero, h11, mul_zero, mul_one, sg_zero, one_mul]
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_add, map_mul, Complex.star_def.symm, star_sg]
  linear_combination (-4⁻¹ * ψ (outJoin out (Sum.elim u fun _ => t + 1) r) *
    star (ψ (outJoin out (Sum.elim u fun _ => t + 1) r))) * sg_mul_self s

end Trace

section Choi

variable {O : Type} [Fintype O] [DecidableEq O]

/-- The state `|+⟩⟨+|` encoded along the cosets of a linear form has trace `1`. -/
theorem trace_cosetRho_cssRho_top (V : LinearCode F2 O) (w : O → F2) :
    (cosetRho V w (cssRho ⊤)).trace = 1 := by
  classical
  have hcard : (Nat.card (⊤ : LinearCode F2 Unit) : ℂ) = 2 := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card, Fintype.card_unit]
    norm_num
  have hV : (Nat.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hu : ∀ u : O → F2, cosetRho V w (cssRho ⊤) u u =
      (if u ∈ V then 1 else 0) * (Nat.card V : ℂ)⁻¹ := fun u => by
    rw [cosetRho_apply, cssRho_apply, ite_eq_left (And.intro Submodule.mem_top Submodule.mem_top),
      hcard]
    by_cases h : u ∈ V
    · rw [ite_eq_left ⟨h, h⟩, ite_eq_left h]
      ring
    · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h, zero_mul]
  rw [Matrix.trace]
  simp only [diag_apply, hu]
  rw [← Finset.sum_mul, ← natCard_code_eq_sum, mul_inv_cancel₀ hV]

/-- **The junction succeeds with probability `1/4` on a Choi state**: if the coefficients of `σ`
are `k` times those of the Choi state of `V` and `w`, shifted by a Pauli operator `e`, the junction
with `m` in `|+⟩` leaves a state of trace `k/4` at each of the four outcomes `(t, s)`. -/
theorem trace_junctionState_choiCode {V : LinearCode F2 O} {w ℓ : O → F2} (hℓ : ℓ ∈ V)
    (hwℓ : w ⬝ᵥ ℓ = 1) {σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ} {k : ℂ}
    {e : Symp (O ⊕ Unit) F2}
    (hσ : ∀ x z, ppCoef σ x z = k * ppCoef (cssRho (choiCode V w))
      (x + ofF (Symp.x e)) (z + ofF (Symp.z e)))
    (t s : F2) : (junctionState σ (cssRho ⊤) t s).trace = 4⁻¹ * k := by
  rw [trace_eq_sum_ppCoef]
  simp only [ppCoef_junctionState, hσ, elim_add_ofF]
  calc _ = k * ∑ x : O → Bool, ∑ z : O → Bool, ∑ a : Unit → Bool, ∑ b : Unit → Bool,
        ppCoef (cssRho ⊤) a b * ppCoef (cssRho (choiCode V w))
          (Sum.elim (x + ofF fun r => Symp.x e (Sum.inl r))
            (a + fun _ => decide (t + Symp.x e (Sum.inr ()) = 1)))
          (Sum.elim (z + ofF fun r => Symp.z e (Sum.inl r))
            (b + fun _ => decide (s + Symp.z e (Sum.inr ()) = 1))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = k * (4⁻¹ * (cosetRho V w (cssRho ⊤)).trace) := by
        simp only [sum_ppCoef_choiCode hℓ hwℓ, add_assoc]
        rw [trace_eq_sum_ppCoef, Finset.mul_sum]
        simp only [← Finset.mul_sum]
        rw [sum_sum_add_right (fun x z => ppCoef (cosetRho V w (cssRho ⊤)) x z)]
    _ = 4⁻¹ * k := by rw [trace_cosetRho_cssRho_top, mul_one, mul_comm]

end Choi

/-! ### The record law of the composite circuit -/

section Law

variable {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The coefficients of the uncorrected output of a circuit that prepares `ρ`** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502): at the record `s`, the reduced state on the
output qubits has the coefficients of the record probability times `ρ`, shifted by the frame
`fr s`. -/
theorem ppCoef_outTrace_recState {X : OutCirc Out O} {fr : (X.circ.Loc → F2) → Symp O F2}
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h : X.Prepares fr ρ) (s : X.circ.Loc → F2)
    (x z : O → Bool) :
    ppCoef (outTrace X.out (X.circ.frag.recState s)) x z =
      (X.circ.frag.recLaw s : ℂ) *
        ppCoef ρ (x + ofF (Symp.x (fr s))) (z + ofF (Symp.z (fr s))) := by
  set P : Pauli O := GenPauli.ofSymp (fr s)
  have hP : (P * P).toSymp = (1 : Pauli O).toSymp := by
    simp only [P, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_one]
    exact ZModModule.add_self _
  have e1 : outTrace X.out (X.circ.frag.recState s) = Pauli.toMatrix P *
      outTrace X.out (X.outState fr s) * (Pauli.toMatrix P)ᴴ := by
    rw [OutCirc.outState, Frag.corrState, outTrace_conj, GenPauli.toSymp_ofSymp,
      OutCirc.comap_extendOut, pauli_conj_conj, pauli_conj_eq_of_toSymp_eq hP, map_one,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [e1, h s, Matrix.mul_smul, Matrix.smul_mul, ppCoef_smul, ppCoef_pauli_conj]

variable (X' : OutCirc Out (O ⊕ Unit))

omit [DecidableEq O] in
/-- **The record law of the junction composite** (this library's construction; Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic ancilla in a concatenated
code): if `X'` prepares the Choi state of `V` and `w`, with `ℓ ∈ V` and `w · ℓ = 1`, then the
record `s₁` of `X'` followed by the junction record `s₂` has probability `1/4` times that of
`s₁` when the two gate locations of the junction record `0`, and `0` otherwise: each of the four
measurement outcomes of the junction is equally likely. -/
theorem recLaw_magicOut_of_prepares {V : LinearCode F2 O} {w ℓ : O → F2} (hℓ : ℓ ∈ V)
    (hwℓ : w ⬝ᵥ ℓ = 1) {fr : (X'.circ.Loc → F2) → Symp (O ⊕ Unit) F2}
    (h : X'.Prepares fr (cssRho (choiCode V w))) (s₁ : X'.circ.Loc → F2) (s₂ : Fin 4 → F2) :
    (magicOut X').circ.frag.recLaw (Sum.elim s₁ s₂) =
      (if s₂ 0 = 0 ∧ s₂ 1 = 0 then 4⁻¹ else 0) * X'.circ.frag.recLaw s₁ := by
  classical
  refine (recLaw_glue_junction X' (Sum.elim s₁ s₂)).trans ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  by_cases h02 : s₂ 0 = 0 ∧ s₂ 1 = 0
  · simp only [h02, and_self, ↓reduceIte]
    apply Complex.ofReal_injective
    refine (Eq.trans ?_ (trace_junctionState_outTrace X'.out
      (X'.circ.frag.locOp s₁ *ᵥ Pi.single 0 1) (s₂ 3) (s₂ 2)).symm).trans ?_
    · congr
    rw [← Frag.recState_eq_vecMulVec,
      trace_junctionState_choiCode hℓ hwℓ (ppCoef_outTrace_recState h s₁)]
    push_cast
    rfl
  · simp only [h02, ↓reduceIte, zero_mul]

end Law

end FTQCLean.Tower
