/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Ancilla.StateStabilizer
import FTQCLean.Stabilizer.EquivalenceCodeSpace

/-!
# Product bases in which a stabilizer state has amplitudes of constant modulus (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.3 (Lemma 13.5 for a code
without transversal Clifford gates) and §6.1 (stabilizer states). In the teleported measurement
of a logical Clifford involution, the ancilla pair that is not teleported through is read out
qubit by qubit. For the readout to carry no information on the cat value, the two possible
states of that pair must give every record with amplitudes of the same modulus. This file proves
that one-qubit gates achieve this: after Hadamard gates on a suitable set of qubits a stabilizer
state has no stabilizer element made of `Z` factors only, and then all its amplitudes in the
standard basis have the same modulus.

Unit `g13.tt_flat`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.Ancilla

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- **A set of qubits for the Hadamard gates.** For an isotropic space `T` of Pauli classes there
is a set `H` of qubits such that no nonzero element of `T` has only `X` factors on `H` and only
`Z` factors off `H`. -/
theorem exists_hadamardSet {T : Submodule F2 (Symp Q F2)} (hT : T ≤ Symp.dual T) :
    ∃ H : Finset Q, ∀ v ∈ T, (∀ q ∈ H, Symp.z v q = 0) → (∀ q ∉ H, Symp.x v q = 0) → v = 0 := by
  classical
  let p : Finset Q → Prop := fun P => ∀ v ∈ T, (∀ q ∈ P, Symp.x v q = 0) → Symp.x v = 0
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image (univ.filter p) Finset.card
    ⟨univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v _ h => funext fun q => h q (mem_univ q)⟩⟩
  have hPp : p P := (Finset.mem_filter.1 hP).2
  refine ⟨Pᶜ, fun v hv hz hx => ?_⟩
  have hx' : Symp.x v = 0 := hPp v hv fun q hq => hx q (by simpa using hq)
  refine Symp.ext_xz (by rw [hx', map_zero]) (funext fun q₀ => ?_)
  rw [map_zero, Pi.zero_apply]
  by_cases hq₀ : q₀ ∈ P
  swap
  · exact hz q₀ (by simpa using hq₀)
  have hnot : ¬ p (P.erase q₀) := fun h =>
    absurd (hmin _ (Finset.mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 (card_erase_lt_of_mem hq₀))
  simp only [p, not_forall] at hnot
  obtain ⟨w, hw, hw0, hwne⟩ := hnot
  have hwq : ∀ q ∈ P, q ≠ q₀ → Symp.x w q = 0 := fun q hq hne => hw0 q (mem_erase.2 ⟨hne, hq⟩)
  have hwq₀ : Symp.x w q₀ = 1 := by
    by_contra h
    exact hwne (hPp w hw fun q hq => if hne : q = q₀ then
      hne ▸ (F2.eq_zero_or_eq_one _).resolve_right h else hwq q hq hne)
  have hform : Symp.form w v = 0 := hT hv w hw
  rw [Symp.form_apply, hx', dotProduct_zero, zero_sub, neg_eq_zero, dotProduct,
    Finset.sum_eq_single q₀, hwq₀, one_mul] at hform
  · exact hform
  · intro q _ hne
    by_cases hq : q ∈ P
    · rw [hwq q hq hne, zero_mul]
    · rw [hz q (by simpa using hq), mul_zero]
  · exact fun h => absurd (mem_univ q₀) h

/-- The phase character takes values of modulus one. -/
theorem norm_phaseChar (k : ZMod 4) : ‖Pauli.phaseChar k‖ = 1 := by
  rw [Pauli.phaseChar_apply, norm_pow, Complex.norm_I, one_pow]

/-- **A stabilizer state without stabilizer elements of `Z` type has amplitudes of constant
modulus** in the standard basis. -/
theorem norm_apply_eq_of_forall_x_eq_zero {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat)
    (hZ : ∀ v ∈ (stateStab ζ).hat, Symp.x v = 0 → v = 0) (b b' : Q → F2) :
    ‖ζ b‖ = ‖ζ b'‖ := by
  set T := (stateStab ζ).hat
  let f : T →ₗ[F2] (Q → F2) := Symp.x ∘ₗ T.subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun v hv => Subtype.ext (hZ v v.property hv)
  have hdim : Module.finrank F2 T = Module.finrank F2 (Q → F2) := by
    have h1 := Symp.finrank_add_finrank_dual T
    rw [le_antisymm hT.dual_le hT.le_dual] at h1
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  obtain ⟨⟨v, hv⟩, hva⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj (b + b')
  obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
  have hPx : P.x = b + b' := hva
  have h := congrFun ((mem_stateStab hζ).1 hP) b
  rw [ECCircuit.toMatrix_mulVec_apply, hPx, ← add_assoc, F2.vec_add_self, zero_add] at h
  rw [← h, norm_mul, norm_mul, norm_phaseChar, ECCircuit.sgn, norm_phaseChar, one_mul, one_mul]

/-- A product of one-qubit unitaries is unitary. -/
theorem piKron_mem_unitaryGroup {V : Q → Matrix F2 F2 ℂ} (hV : ∀ q, V q ∈ unitaryGroup F2 ℂ) :
    piKron V ∈ unitaryGroup (Q → F2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, piKron_conjTranspose, piKron_mul]
  have h1 : (fun q => (V q)ᴴ * V q) = fun _ => (1 : Matrix F2 F2 ℂ) :=
    funext fun q => Unitary.star_mul_self_of_mem (hV q)
  rw [h1, piKron_one]

/-- A unitary matrix maps a nonzero vector to a nonzero vector. -/
theorem mulVec_ne_zero_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {v : n → ℂ} (hv : v ≠ 0) : U *ᵥ v ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.one_mulVec v, ← mem_unitaryGroup_iff'.1 hU, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_zero]

/-- A unitary matrix preserves the sum of the squared moduli of the entries of a vector. -/
theorem sum_norm_sq_mulVec_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (v : n → ℂ) :
    ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have key : ∀ w : n → ℂ, ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    rw [Complex.ofReal_sum, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  refine Complex.ofReal_injective ?_
  rw [key, key, star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 hU, Matrix.one_mulVec]

/-- The exchange of the `x` and `z` parts of a symplectic vector on the qubits of `H`: the action
of Hadamard gates on the qubits of `H` on Pauli classes. -/
def swapOn (H : Finset Q) : Symp Q F2 →ₗ[F2] Symp Q F2 where
  toFun v := Symp.mk (fun q => if q ∈ H then Symp.z v q else Symp.x v q)
    (fun q => if q ∈ H then Symp.x v q else Symp.z v q)
  map_add' v w := by
    rw [Symp.mk_add]
    congr 1 <;> funext q <;> by_cases hq : q ∈ H <;> simp [hq]
  map_smul' c v := by
    rw [RingHom.id_apply, Symp.smul_mk]
    congr 1 <;> funext q <;> by_cases hq : q ∈ H <;> simp [hq]

omit [Fintype Q] in
/-- The `x` part after the exchange on `H`. -/
theorem x_swapOn (H : Finset Q) (v : Symp Q F2) (q : Q) :
    Symp.x (swapOn H v) q = if q ∈ H then Symp.z v q else Symp.x v q :=
  rfl

omit [Fintype Q] in
/-- The exchange on `H` is an involution. -/
theorem swapOn_swapOn (H : Finset Q) (v : Symp Q F2) : swapOn H (swapOn H v) = v := by
  apply Symp.ext_xz <;> funext q <;> by_cases hq : q ∈ H <;>
    simp only [swapOn, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Symp.z_mk, hq, ↓reduceIte]

omit [Fintype Q] in
/-- The exchange on `H` is injective. -/
theorem swapOn_injective (H : Finset Q) : Function.Injective (swapOn H) :=
  Function.LeftInverse.injective (swapOn_swapOn H)

/-- The class of the Pauli operator `H P H†`, for the Hadamard gates on the qubits of `H`, is the
class of `P` with its `x` and `z` parts exchanged on `H`. -/
theorem toSymp_hadamardOn (H : Finset Q) (P : Pauli Q) :
    (PauliAut.hadamardOn H P).toSymp = swapOn H P.toSymp :=
  Symp.ext_xz (funext fun q => (PauliAut.hadamardOn_x_z H P q).1)
    (funext fun q => (PauliAut.hadamardOn_x_z H P q).2)

/-- **Every stabilizer state has amplitudes of constant modulus after one-qubit gates**: for a
nonzero state whose stabilizer space is its own dual there are one-qubit unitaries `W q` such
that all the amplitudes of `(⨂ W) ζ` in the standard basis have the same modulus. -/
theorem exists_flatBasis {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat) :
    ∃ W : Q → Matrix F2 F2 ℂ, (∀ q, W q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      ∀ b b' : Q → F2, ‖(Matrix.piKron W *ᵥ ζ) b‖ = ‖(Matrix.piKron W *ᵥ ζ) b'‖ := by
  obtain ⟨H, hH⟩ := exists_hadamardSet hT.le_dual
  obtain ⟨W, hW, hconj⟩ :=
    PauliAut.IsLocalClifford.exists_piKron (PauliAut.hadamardOn_mem_localClifford H)
  refine ⟨W, hW, ?_⟩
  have hζ' : piKron W *ᵥ ζ ≠ 0 := mulVec_ne_zero_of_mem_unitaryGroup (piKron_mem_unitaryGroup hW) hζ
  set T := (stateStab ζ).hat
  set T' := (stateStab (piKron W *ᵥ ζ)).hat
  have hle : T.map (swapOn H) ≤ T' := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨P, hP, rfl⟩ := StabCode.mem_hat.1 hv
    refine StabCode.mem_hat.2 ⟨_, (mem_stateStab hζ').2 ?_, toSymp_hadamardOn H P⟩
    rw [Matrix.mulVec_mulVec, ← hconj, ← Matrix.mulVec_mulVec, (mem_stateStab hζ).1 hP]
  have hdim : Module.finrank F2 (T.map (swapOn H)) = Fintype.card Q := by
    have h1 := Symp.finrank_add_finrank_dual T
    rw [le_antisymm hT.dual_le hT.le_dual] at h1
    rw [← (Submodule.equivMapOfInjective _ (swapOn_injective H) T).finrank_eq]
    omega
  have hdim' : Module.finrank F2 T' ≤ Fintype.card Q := (StabCode.isIsotropic_hat _).finrank_le
  have heq : T.map (swapOn H) = T' := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hT' : IsStateHat T' := by
    have hle' : T' ≤ Symp.dual T' := StabCode.hat_le_dual _
    have h1 := Symp.finrank_add_finrank_dual T'
    rw [← heq, hdim] at h1
    have h2 : T' = Symp.dual T' := Submodule.eq_of_le_of_finrank_le hle' (by rw [← heq]; omega)
    exact ⟨hle', h2.symm.le⟩
  refine norm_apply_eq_of_forall_x_eq_zero hζ' hT' fun v hv hx => ?_
  have hv' : v ∈ T.map (swapOn H) := by rw [heq]; exact hv
  obtain ⟨u, hu, rfl⟩ := hv'
  have hu0 : u = 0 := by
    refine hH u hu (fun q hq => ?_) (fun q hq => ?_)
    · have h := congrFun hx q
      rwa [x_swapOn, ite_eq_left hq] at h
    · have h := congrFun hx q
      rwa [x_swapOn, ite_eq_right hq] at h
  rw [hu0, map_zero]

/-- **A common readout for two stabilizer states of the same norm**: there are one-qubit
unitaries `W₀ q`, `W₁ q` and phases `θ b` such that every amplitude of `(⨂ W₁) ζ₁` is the phase
`θ b` times the amplitude of `(⨂ W₀) ζ₀`. -/
theorem exists_readoutBasis {ζ₀ ζ₁ : (Q → F2) → ℂ} (hζ₀ : ζ₀ ≠ 0) (hζ₁ : ζ₁ ≠ 0)
    (hT₀ : IsStateHat (stateStab ζ₀).hat) (hT₁ : IsStateHat (stateStab ζ₁).hat)
    (hnorm : ∑ b, ‖ζ₀ b‖ ^ 2 = ∑ b, ‖ζ₁ b‖ ^ 2) :
    ∃ (W₀ W₁ : Q → Matrix F2 F2 ℂ) (θ : (Q → F2) → ℂ),
      (∀ q, W₀ q ∈ Matrix.unitaryGroup F2 ℂ) ∧ (∀ q, W₁ q ∈ Matrix.unitaryGroup F2 ℂ) ∧
      (∀ b, ‖θ b‖ = 1) ∧
      ∀ b, (Matrix.piKron W₁ *ᵥ ζ₁) b = θ b * (Matrix.piKron W₀ *ᵥ ζ₀) b := by
  obtain ⟨W₀, hW₀, h₀⟩ := exists_flatBasis hζ₀ hT₀
  obtain ⟨W₁, hW₁, h₁⟩ := exists_flatBasis hζ₁ hT₁
  have hU₀ := piKron_mem_unitaryGroup hW₀
  have hU₁ := piKron_mem_unitaryGroup hW₁
  set ψ₀ := piKron W₀ *ᵥ ζ₀
  set ψ₁ := piKron W₁ *ᵥ ζ₁
  have hsum : ∑ b, ‖ψ₀ b‖ ^ 2 = ∑ b, ‖ψ₁ b‖ ^ 2 := by
    rw [sum_norm_sq_mulVec_of_mem_unitaryGroup hU₀, sum_norm_sq_mulVec_of_mem_unitaryGroup hU₁,
      hnorm]
  have hconst : ∀ ψ : (Q → F2) → ℂ, (∀ b b', ‖ψ b‖ = ‖ψ b'‖) → ∀ b,
      ∑ b', ‖ψ b'‖ ^ 2 = Fintype.card (Q → F2) * ‖ψ b‖ ^ 2 := fun ψ h b => by
    rw [Finset.sum_congr rfl fun b' _ => by rw [h b' b], Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hc : ∀ b, ‖ψ₁ b‖ = ‖ψ₀ b‖ := fun b => by
    rw [hconst ψ₀ h₀ b, hconst ψ₁ h₁ b] at hsum
    have hpos : (0 : ℝ) < Fintype.card (Q → F2) := Nat.cast_pos.2 Fintype.card_pos
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (mul_left_cancel₀ hpos.ne' hsum)).symm
  have hne : ∀ b, ψ₀ b ≠ 0 := fun b hb => by
    refine mulVec_ne_zero_of_mem_unitaryGroup hU₀ hζ₀ (funext fun b' => ?_)
    rw [Pi.zero_apply, ← norm_eq_zero, h₀ b' b, hb, norm_zero]
  refine ⟨W₀, W₁, fun b => ψ₁ b / ψ₀ b, hW₀, hW₁, fun b => ?_, fun b => ?_⟩
  · rw [norm_div, hc b, div_self (norm_ne_zero_iff.2 (hne b))]
  · rw [div_mul_cancel₀ _ (hne b)]

end Magic133Det
