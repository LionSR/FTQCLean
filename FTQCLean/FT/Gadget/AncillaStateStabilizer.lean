/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Hilbert.CliffordTeleport
import FTQCLean.FT.Gadget.Hilbert.ShorEC

/-!
# The stabilizer of an ancilla state and the states close to it

The ancilla of the teleportation gadget of a logical Clifford gate `U` is the two-block state
`(I ⊗ Ū)|Φ̄⟩` (`PauliFrame.ECCircuit.cliffordAncState`). To prepare it by the Shor preparation
circuit of Theorem 13.1 one needs its stabilizer, and to feed the prepared state to the
teleportation one needs a description of the prepared state that does not mention a frame.

* `nearSpace ζ s`: the states within `s` Pauli errors of the state `ζ`, the span of the states
  `E ζ` with `E` a Pauli operator of weight at most `s`.
* `stateStab ζ`: the stabilizer of the state `ζ`, the Pauli operators fixing `ζ`.
* `isStateHat_stateStab_cliffordAncState`: the stabilizer of `(I ⊗ Ū)|Φ̄⟩` is the stabilizer of a
  state, for every operator `Ū` that acts on the Pauli frame of the code by a map `w`.
* `errorSpace_stateStab`: when `stateStab ζ` is the stabilizer of a state, its states with at most
  `s` errors are the states within `s` Pauli errors of `ζ`.
* `Gadget.IsPrep.mem_nearSpace`: the output of a fault-tolerant preparation with `s ≤ t` faults is
  within `s` Pauli errors of the encoded state.

The first block of `(I ⊗ Ū)|Φ̄⟩` lies in the complex conjugate of the code, whose stabilizer
consists of the transposes of the elements of the stabilizer of the code. The two-block code is
therefore not used here: Theorem 13.1 is applied to the stabilizer of the state itself.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.1.2 (Theorem 13.1), Section 13.1.3 (Theorem 13.2, Figure 13.4), Definition 10.7.
-/

open Matrix

namespace PauliFrame

namespace Ancilla

open PauliFrame.ECCircuit

section Near

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **The states within `s` Pauli errors of `ζ`**: the span of the states `E ζ` with `E` a Pauli
operator of weight at most `s` (the range of the `s`-filter of Definition 10.7 for the
one-dimensional code spanned by `ζ`). -/
def nearSpace (ζ : (Q → F2) → ℂ) (s : ℕ) : Submodule ℂ ((Q → F2) → ℂ) :=
  Submodule.span ℂ {φ | ∃ E : Pauli Q, E.weight ≤ s ∧ φ = Pauli.toMatrix E *ᵥ ζ}

theorem toMatrix_mulVec_mem_nearSpace {E : Pauli Q} {s : ℕ} (hE : E.weight ≤ s)
    (ζ : (Q → F2) → ℂ) : Pauli.toMatrix E *ᵥ ζ ∈ nearSpace ζ s :=
  Submodule.subset_span ⟨E, hE, rfl⟩

theorem self_mem_nearSpace (ζ : (Q → F2) → ℂ) (s : ℕ) : ζ ∈ nearSpace ζ s := by
  have h := toMatrix_mulVec_mem_nearSpace (E := (1 : Pauli Q)) (s := s) (by simp) ζ
  rwa [map_one, Matrix.one_mulVec] at h

theorem nearSpace_mono (ζ : (Q → F2) → ℂ) {s s' : ℕ} (h : s ≤ s') :
    nearSpace ζ s ≤ nearSpace ζ s' :=
  Submodule.span_mono fun _ ⟨E, hE, hφ⟩ => ⟨E, hE.trans h, hφ⟩

/-- The Pauli operators fixing the state `ζ`, as a subgroup of the Pauli group. -/
def fixer (ζ : (Q → F2) → ℂ) : Subgroup (Pauli Q) where
  carrier := {P | Pauli.toMatrix P *ᵥ ζ = ζ}
  mul_mem' {a b} ha hb := by
    have ha' : Pauli.toMatrix a *ᵥ ζ = ζ := ha
    have hb' : Pauli.toMatrix b *ᵥ ζ = ζ := hb
    change Pauli.toMatrix (a * b) *ᵥ ζ = ζ
    rw [map_mul, ← Matrix.mulVec_mulVec, hb', ha']
  one_mem' := by
    change Pauli.toMatrix 1 *ᵥ ζ = ζ
    rw [map_one, Matrix.one_mulVec]
  inv_mem' {a} ha := by
    have ha' : Pauli.toMatrix a *ᵥ ζ = ζ := ha
    have h : Pauli.toMatrix a⁻¹ *ᵥ (Pauli.toMatrix a *ᵥ ζ) = ζ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [ha'] at h

theorem mem_fixer {ζ : (Q → F2) → ℂ} {P : Pauli Q} :
    P ∈ fixer ζ ↔ Pauli.toMatrix P *ᵥ ζ = ζ :=
  Iff.rfl

theorem neg_one_notMem_fixer {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) : (-1 : Pauli Q) ∉ fixer ζ := by
  intro h
  rw [mem_fixer, Pauli.toMatrix_neg, map_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  exact hζ (funext fun x => CharZero.neg_eq_self_iff.1 (congrFun h x))

open Classical in
/-- **The stabilizer of the state `ζ`**: the Pauli operators fixing `ζ`. For `ζ = 0`, which every
operator fixes, it is the trivial stabilizer. -/
noncomputable def stateStab (ζ : (Q → F2) → ℂ) : StabCode Q :=
  if h : ζ = 0 then ⊥ else StabCode.ofSubgroup (fixer ζ) (neg_one_notMem_fixer h)

theorem mem_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) {P : Pauli Q} :
    P ∈ stateStab ζ ↔ Pauli.toMatrix P *ᵥ ζ = ζ := by
  unfold stateStab
  rw [dite_eq_right_of_eq_false (eq_false hζ)]
  rfl

/-- A nonzero state lies in the code space of its stabilizer. -/
theorem mem_codeSpace_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) :
    ζ ∈ (stateStab ζ).codeSpace :=
  StabCode.mem_codeSpace.2 fun _ hP => (mem_stateStab hζ).1 hP

/-- If the Pauli operator of `v` maps a nonzero state `ζ` to a multiple of itself, a phase
multiple of it fixes `ζ`, so `v` is a class of the stabilizer of `ζ`. -/
theorem mem_hat_stateStab_of_mulVec_eq_smul {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    {v : Symp Q F2} {c : ℂ} (h : Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ ζ = c • ζ) :
    v ∈ (stateStab ζ).hat := by
  set R : Pauli Q := GenPauli.ofSymp v
  have hsq : (c * c) • ζ = (1 : ℂ) • ζ ∨ (c * c) • ζ = (-1 : ℂ) • ζ := by
    have h2 : Pauli.toMatrix (R * R) *ᵥ ζ = (c * c) • ζ := by
      rw [map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]
    rcases Pauli.mul_self_eq_one_or R with hR | hR <;> rw [hR] at h2
    · left; rw [← h2, map_one, Matrix.one_mulVec, one_smul]
    · right; rw [← h2, Pauli.toMatrix_neg, map_one, Matrix.neg_mulVec, Matrix.one_mulVec,
        neg_one_smul]
  have hc : ∃ a : ZMod 4, Complex.I ^ a.val * c = 1 := by
    rcases hsq with h1 | h1 <;> have h1 := smul_left_injective ℂ hζ h1
    · rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp [show (2 : ZMod 4).val = 2 from rfl]⟩
    · have h3 : (c - Complex.I) * (c + Complex.I) = 0 := by
        linear_combination h1 - Complex.I_sq
      rcases mul_eq_zero.1 h3 with h3 | h3
      · refine ⟨3, ?_⟩
        rw [sub_eq_zero.1 h3, show (3 : ZMod 4).val = 3 from rfl, ← pow_succ, Complex.I_pow_four]
      · refine ⟨1, ?_⟩
        rw [eq_neg_of_add_eq_zero_left h3, show (1 : ZMod 4).val = 1 from rfl, pow_one, mul_neg,
          Complex.I_mul_I, neg_neg]
  obtain ⟨a, ha⟩ := hc
  refine ⟨GenPauli.scalar a * R, (mem_stateStab hζ).2 ?_, ?_⟩
  · rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, h,
      smul_smul, ha, one_smul]
  · rw [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add, GenPauli.toSymp_ofSymp]

/-- When the stabilizer of a nonzero state `ζ` is the stabilizer of a state (its classes form a
self-dual subspace), its code space is the line spanned by `ζ`. -/
theorem codeSpace_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) :
    (stateStab ζ).codeSpace = Submodule.span ℂ {ζ} := by
  have h1 := Symp.finrank_add_finrank_dual (stateStab ζ).hat
  rw [le_antisymm hT.dual_le hT.le_dual] at h1
  have h2 := (stateStab ζ).rank_add_numLogical
  rw [StabCode.rank] at h2
  have h3 : Module.finrank ℂ (stateStab ζ).codeSpace = 1 :=
    (StabCode.finrank_codeSpace_eq_one_iff _).2 (by omega)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_codeSpace_stateStab hζ)
  · rw [h3, finrank_span_singleton hζ]

/-- When the stabilizer of a nonzero state `ζ` is the stabilizer of a state, its states with at
most `s` errors (Definition 10.7) are the states within `s` Pauli errors of `ζ`. -/
theorem errorSpace_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) (s : ℕ) :
    (stateStab ζ).errorSpace s = nearSpace ζ s := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    rw [codeSpace_stateStab hζ hT, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (toMatrix_mulVec_mem_nearSpace hE ζ)
  · rintro _ ⟨E, hE, rfl⟩
    exact StabCode.toMatrix_mulVec_mem_errorSpace hE (mem_codeSpace_stateStab hζ)

end Near

section CliffordAncilla

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

omit [Fintype ι] [DecidableEq ι] in
/-- A vectorized operator determines the operator: `Γ_A(a, c) = A(c, a)` for the two-block
configuration carrying `a` on block `0` and `c` on block `1`. -/
theorem vecState_injective :
    Function.Injective (vecState : Matrix (ι → F2) (ι → F2) ℂ → (Fin 2 × ι → F2) → ℂ) := by
  intro A B h
  ext c a
  have := congrFun h (fun p => if p.1 = 0 then a p.2 else c p.2)
  simpa [vecState] using this

/-- The symplectic vector on two blocks whose part on block `0` is `v.1` and whose part on
block `1` is `v.2`. -/
def pairSymp : Symp ι F2 × Symp ι F2 →ₗ[F2] Symp (Fin 2 × ι) F2 where
  toFun v := Symp.mk (fun q => Symp.x (if q.1 = 0 then v.1 else v.2) q.2)
    (fun q => Symp.z (if q.1 = 0 then v.1 else v.2) q.2)
  map_add' v w := by
    rw [Symp.mk_add]
    congr 1 <;> funext q <;> by_cases h : q.1 = 0 <;> simp [h]
  map_smul' c v := by
    rw [RingHom.id_apply, Symp.smul_mk]
    congr 1 <;> funext q <;> by_cases h : q.1 = 0 <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
/-- A symplectic vector on two blocks determines its two parts. -/
theorem pairSymp_injective : Function.Injective (pairSymp (ι := ι)) := by
  intro v w h
  have hx := congrArg Symp.x h
  have hz := congrArg Symp.z h
  simp only [pairSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk] at hx hz
  refine Prod.ext (Symp.ext_xz ?_ ?_) (Symp.ext_xz ?_ ?_) <;> funext i
  · simpa using congrFun hx (0, i)
  · simpa using congrFun hz (0, i)
  · simpa using congrFun hx (1, i)
  · simpa using congrFun hz (1, i)

/-- Left multiplication by a Pauli matrix shifts the row index. -/
theorem toMatrix_mul_apply (P : Pauli ι) (B : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) :
    (Pauli.toMatrix P * B) t s =
      Pauli.phaseChar P.phase * sgn (P.z ⬝ᵥ (t + P.x)) * B (t + P.x) s := by
  rw [Matrix.mul_apply]
  exact toMatrix_mulVec_apply P (fun r => B r s) t

/-- Right multiplication by the transpose of a Pauli matrix shifts the column index. -/
theorem mul_transpose_toMatrix_apply (P : Pauli ι) (B : Matrix (ι → F2) (ι → F2) ℂ)
    (t s : ι → F2) :
    (B * (Pauli.toMatrix P)ᵀ) t s =
      Pauli.phaseChar P.phase * sgn (P.z ⬝ᵥ (s + P.x)) * B t (s + P.x) := by
  rw [Matrix.mul_apply, ← toMatrix_mulVec_apply P (fun r => B t r) s]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **A two-block Pauli operator on a vectorized operator**: the Pauli operator of `(v₀, v₁)`
maps `Γ_A` to `Γ_{P₁ A P₀ᵀ}`, where `P_j` is the Pauli matrix of `v_j`. -/
theorem toMatrix_pairSymp_mulVec_vecState (v : Symp ι F2 × Symp ι F2)
    (A : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp (pairSymp v)) *ᵥ vecState A =
      vecState (Pauli.toMatrix (GenPauli.ofSymp v.2) * A *
        (Pauli.toMatrix (GenPauli.ofSymp v.1))ᵀ) := by
  funext t
  rw [toMatrix_mulVec_apply]
  simp only [vecState, mul_transpose_toMatrix_apply, toMatrix_mul_apply]
  simp only [GenPauli.ofSymp_phase, GenPauli.ofSymp_x, GenPauli.ofSymp_z, AddChar.map_zero_eq_one,
    one_mul]
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [pairSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, Fin.isValue,
    Pi.add_apply, ↓reduceIte, one_ne_zero, sgn_add, dotProduct]
  rw [mul_assoc]
  rfl

/-- The transpose of the Pauli matrix of `v` (with trivial phase) is a sign times it: `Z` is
symmetric and `X` is symmetric, so `(X^x Z^z)ᵀ = Z^z X^x = ± X^x Z^z`. -/
theorem exists_transpose_toMatrix_ofSymp (v : Symp ι F2) :
    ∃ c : ℂ, (Pauli.toMatrix (GenPauli.ofSymp v))ᵀ = c • Pauli.toMatrix (GenPauli.ofSymp v) := by
  refine ⟨(-1) ^ (Symp.z v ⬝ᵥ Symp.x v).val, ?_⟩
  ext t s
  rw [Matrix.transpose_apply, Matrix.smul_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  simp only [GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase, ZMod.val_zero,
    pow_zero, one_mul, smul_eq_mul]
  by_cases hts : t = s + Symp.x v
  · have hst : s = t + Symp.x v := by rw [hts, add_assoc, ZModModule.add_self, add_zero]
    rw [ite_eq_left hst, ite_eq_left hts, hst, dotProduct_add, F2.neg_one_pow_val_add]
    rcases F2.eq_zero_or_eq_one (Symp.z v ⬝ᵥ Symp.x v) with h | h <;> rw [h] <;>
      simp [show (1 : ZMod 2).val = 1 from rfl]
  · have hst : s ≠ t + Symp.x v := fun h => hts (by rw [h, add_assoc, ZModModule.add_self,
      add_zero])
    rw [ite_eq_right hst, ite_eq_right hts, mul_zero]

/-- The projector onto the code space commutes with the Pauli operator of every element of the
normalizer. -/
theorem projector_mul_toMatrix_ofSymp (S : StabCode ι) {v : Symp ι F2}
    (hv : v ∈ Symp.dual S.hat) :
    S.projector * Pauli.toMatrix (GenPauli.ofSymp v) =
      Pauli.toMatrix (GenPauli.ofSymp v) * S.projector := by
  classical
  rw [StabCode.projector, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun g hg => ?_)
  have hc : Commute g (GenPauli.ofSymp v : Pauli ι) := by
    rw [Pauli.commute_iff, GenPauli.toSymp_ofSymp]
    exact hv _ (StabCode.toSymp_mem_hat (Finset.mem_filter.1 hg).2)
  rw [← map_mul, hc.eq, map_mul]

/-- **The Pauli symmetries of `Ū Π`.** If `Ū` implements the frame action `w` on the code
space, `p` lies in the normalizer and `w p + q` in the stabilizer space, then
`P_q (Ū Π) P_pᵀ` is a multiple of `Ū Π`. -/
theorem exists_mul_mul_transpose_eq_smul {S : StabCode ι} {Ubar : Matrix (ι → F2) (ι → F2) ℂ}
    {w : Symp ι F2 →+ Symp ι F2} (hU : ImplementsAction S Ubar w) {p q : Symp ι F2}
    (hp : p ∈ Symp.dual S.hat) (hq : w p + q ∈ S.hat) :
    ∃ c : ℂ, Pauli.toMatrix (GenPauli.ofSymp q) * (Ubar * S.projector) *
      (Pauli.toMatrix (GenPauli.ofSymp p))ᵀ = c • (Ubar * S.projector) := by
  obtain ⟨c₀, h₀⟩ := exists_transpose_toMatrix_ofSymp p
  obtain ⟨c₁, h₁⟩ := hU.conj p hp
  obtain ⟨c₂, h₂⟩ := toMatrix_ofSymp_mul q (w p)
  have hPx : ∀ x, S.projector *ᵥ x ∈ S.codeSpace := fun x => by
    rw [StabCode.projector_eq_projMatrix]
    exact Submodule.projMatrix_mulVec_mem _ x
  have k1 : Ubar * (Pauli.toMatrix (GenPauli.ofSymp p) * S.projector) =
      c₁ • (Pauli.toMatrix (GenPauli.ofSymp (w p)) * (Ubar * S.projector)) :=
    Matrix.mulVec_injective <| funext <| fun x => by
      simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      exact h₁ _ (hPx x)
  obtain ⟨a, ha⟩ := StabCode.toSymp_mem_hat_iff.1
    (show (GenPauli.ofSymp (q + w p) : Pauli ι).toSymp ∈ S.hat by
      rwa [GenPauli.toSymp_ofSymp, add_comm])
  have hI : (Complex.I ^ a.val) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have k3 : Pauli.toMatrix (GenPauli.ofSymp (q + w p)) * (Ubar * S.projector) =
      (Complex.I ^ a.val)⁻¹ • (Ubar * S.projector) :=
    Matrix.mulVec_injective <| funext <| fun x => by
      have hy := StabCode.mem_codeSpace.1 (hU.mapsTo _ (hPx x)) _ ha
      rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mulVec] at hy
      simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact (eq_inv_smul_iff₀ hI).2 hy
  refine ⟨c₀ * c₁ * c₂ * (Complex.I ^ a.val)⁻¹, ?_⟩
  rw [h₀, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
    projector_mul_toMatrix_ofSymp S hp, k1, Matrix.mul_smul, ← Matrix.mul_assoc, h₂,
    Matrix.smul_mul, k3]
  simp only [smul_smul]
  ring_nf

/-- The ancilla state `(I ⊗ Ū)|Φ̄⟩` of the encoded gate `Ū = enc U enc†` of a unitary logical gate
`U` is not zero. -/
theorem cliffordAncState_encodedGate_ne_zero {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {U : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (lam → F2) ℂ) :
    cliffordAncState S (encodedGate F z U) ≠ 0 := by
  intro h
  have h0 : encodedGate F z U * S.projector = 0 :=
    vecState_injective (h.trans (by funext u; simp [vecState]))
  have hP : S.projector * F.encoderMatrix z = F.encoderMatrix z :=
    Matrix.mulVec_injective <| funext <| fun v => by
      rw [← Matrix.mulVec_mulVec, StabCode.projector_eq_projMatrix]
      exact Submodule.projMatrix_mulVec_of_mem _ (F.encoderMatrix_mulVec_mem_codeSpace z v)
  have hU0 : U = 0 := by
    have h1 := congrArg (fun M => (F.encoderMatrix z)ᴴ * (M * F.encoderMatrix z)) h0
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc, hP] at h1
    rwa [encodedGate_mul_encoderMatrix, ← Matrix.mul_assoc,
      F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mul] at h1
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [hU0, mul_zero] at h2
  exact zero_ne_one h2

/-- **The stabilizer of the ancilla of a teleported gate** (Section 13.1.3, Figure 13.4). Let
`Ū` map the code space of `S` to itself and act on its Pauli frame by `w`
(`ImplementsAction S Ū w`), and let the two-block state `(I ⊗ Ū)|Φ̄⟩` be nonzero. Then the Pauli
operators fixing this state form the stabilizer of a state: their classes are a self-dual
subspace of the symplectic space of the two blocks. -/
theorem isStateHat_stateStab_cliffordAncState {S : StabCode ι}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {w : Symp ι F2 →+ Symp ι F2}
    (hU : ImplementsAction S Ubar w) (hΓ : cliffordAncState S Ubar ≠ 0) :
    IsStateHat (stateStab (cliffordAncState S Ubar)).hat := by
  set T := (stateStab (cliffordAncState S Ubar)).hat
  have key : ∀ p ∈ Symp.dual S.hat, ∀ h ∈ S.hat, pairSymp (p, h + w p) ∈ T := by
    intro p hp h hh
    have hq : w p + (h + w p) ∈ S.hat := by
      rwa [add_left_comm, ZModModule.add_self, add_zero]
    obtain ⟨c, hc⟩ := exists_mul_mul_transpose_eq_smul hU hp hq
    refine mem_hat_stateStab_of_mulVec_eq_smul hΓ (c := c) ?_
    rw [cliffordAncState, toMatrix_pairSymp_mulVec_vecState, hc]
    rfl
  let φ : Symp.dual S.hat × S.hat →ₗ[F2] Symp (Fin 2 × ι) F2 :=
    pairSymp ∘ₗ LinearMap.prod ((Symp.dual S.hat).subtype ∘ₗ LinearMap.fst _ _ _)
      (S.hat.subtype ∘ₗ LinearMap.snd _ _ _ +
        w.toZModLinearMap 2 ∘ₗ (Symp.dual S.hat).subtype ∘ₗ LinearMap.fst _ _ _)
  have hφ : Function.Injective φ := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (pairSymp_injective hxy)
    have h1' : (x.1 : Symp ι F2) = y.1 := h1
    have h2' : (x.2 : Symp ι F2) + w x.1 = y.2 + w y.1 := h2
    rw [h1', add_left_inj] at h2'
    exact Prod.ext (Subtype.ext h1') (Subtype.ext h2')
  have hle : LinearMap.range φ ≤ T := by
    rintro _ ⟨x, rfl⟩
    exact key _ x.1.property _ x.2.property
  have hdim : 2 * Fintype.card ι ≤ Module.finrank F2 T := by
    have h1 := LinearMap.finrank_range_of_inj hφ
    rw [Module.finrank_prod] at h1
    have h2 := Symp.finrank_add_finrank_dual S.hat
    have h3 := Submodule.finrank_mono hle
    omega
  have hTd : T ≤ Symp.dual T := StabCode.hat_le_dual _
  have hsum := Symp.finrank_add_finrank_dual T
  rw [Fintype.card_prod, Fintype.card_fin] at hsum
  have heq : T = Symp.dual T := Submodule.eq_of_le_of_finrank_le hTd (by omega)
  exact ⟨hTd, heq.symm.le⟩

/-- The stabilizer of the encoded Bell pair `|Φ̄⟩` of a stabilizer code is the stabilizer of a
state (Section 12.4.1). -/
theorem isStateHat_stateStab_bellState (S : StabCode ι) :
    IsStateHat (stateStab (bellState S)).hat := by
  rw [← cliffordAncState_one]
  refine isStateHat_stateStab_cliffordAncState (implementsAction_one S) fun h => ?_
  obtain ⟨χ, hχ, hχ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot S.codeSpace_ne_bot
  have h0 : S.projector = 0 := by
    refine vecState_injective ?_
    change bellState S = vecState 0
    rw [← cliffordAncState_one, h]
    funext u
    rfl
  apply hχ0
  rw [← Submodule.projMatrix_mulVec_of_mem _ hχ, ← StabCode.projector_eq_projMatrix, h0,
    Matrix.zero_mulVec]

end CliffordAncilla

end Ancilla

end PauliFrame

namespace Gadget

open PauliFrame.Ancilla

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **The output of a fault-tolerant preparation is close to the encoded state** (Definitions
10.12 and 10.7). For a frame of least weight, a state satisfying the preparation properties PPP
and PCP for the logical state `v` with `s ≤ t` faults is within `s` Pauli errors of the encoded
state `enc v`. -/
theorem IsPrep.mem_nearSpace [Finite κ] {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} (hMin : F.IsMinWeight) {t s : ℕ} {v : (lam → F2) → ℂ}
    {ψ : (ι → F2) → ℂ} (h : Gadget.IsPrep F z t v ψ s) (hs : s ≤ t) :
    ψ ∈ nearSpace (F.encoderMatrix z *ᵥ v) s := by
  classical
  cases nonempty_fintype κ
  rw [Gadget.eq_sum_dec_mulVec F z ψ]
  refine Submodule.sum_mem _ fun u _ => ?_
  by_cases hu : (F.dec u).weight ≤ s
  · obtain ⟨c, hc⟩ := h.pcp hs u
    rw [hc, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (toMatrix_mulVec_mem_nearSpace hu _)
  · rw [Gadget.decodeKraus_mulVec_eq_zero_of_mem F z hMin (h.ppp hs) hu, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
    exact Submodule.zero_mem _

end Gadget
