/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSSlotPair

/-!
# The slot measurement in the basis adapted to a known `X` frame

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95), and a Pauli frame known from earlier measurements is tracked classically
rather than corrected (l.573). This file adapts the non-Clifford measurement of the slots of
`CSSSlotPair` to a known `X` frame `g` on the slots.

The measurement of `slotProj` on a slot is that of `D† X D`, `D = diag(1, φ)`. On a slot `i` that
carries the known operator `X^{g i}`, the measurement is instead that of `X^{g i} D† X D X^{g i}`.
Up to a phase, `X D X = φ diag(1, φ⁻¹)`, so the frame-adapted measurement replaces `D` by
`diag(1, φ)` on the slots with `g i = 0` and by `diag(1, φ⁻¹)` on those with `g i = 1`
(`slotProjFr`). For `A.a = 1` the measured observable is `T† X T` on the slots without frame and
`T X T†` on the slots with frame; for `A.a = 7` the two are exchanged.

Measuring a state in the frame-adapted basis is measuring, in the plain basis, the state with
the frame removed (`slotProjFr_eq_slotProj_pmat_conj`). Hence the `X` frame on the slots does not
count as an error. For the encoded `T` pair, the outcomes of a decoded class, read after the
known `Z` frame on the slots is added to the outcomes, leave `1/2` times the encoded `T` pair in
the frame and the error restricted to the qubits of the pair, with the logical `Z` of the class
(`sum_slotProjFr_frame_magicPair`).

## Main definitions

* `FTQCLean.Tower.SlotCode.slotAmpFr`: the amplitude of the frame-adapted measurement.
* `FTQCLean.Tower.SlotCode.slotProjFr`: the state left on `R` by the frame-adapted measurement.

## Main statements

* `FTQCLean.Tower.SlotCode.slotProjFr_eq_slotProj_pmat_conj`: the frame-adapted measurement is
  the plain measurement after the frame is removed.
* `FTQCLean.Tower.SlotCode.posSemidef_slotProjFr`,
  `FTQCLean.Tower.SlotCode.sum_trace_slotProjFr`: the measurement is a quantum instrument.
* `FTQCLean.Tower.sum_slotProjFr_frame_magicPair`: the decoded classes for the encoded `T` pair.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

/-- The entries of a Pauli conjugate: `(P ρ P†)(u, v) = (-1)^{b · (u + a)} ρ(u + a, v + a)
(-1)^{b · (v + a)}` for `P = X^a Z^b`. -/
private theorem pmat_conj_entry {Q : Type} [Fintype Q] [DecidableEq Q] (a b : Q → F2)
    (N : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (pmat a b * N * (pmat a b)ᴴ) u v =
      F2.sign ℂ (b ⬝ᵥ (u + a)) * N (u + a) (v + a) * F2.sign ℂ (b ⬝ᵥ (v + a)) := by
  rw [mul_pmat_conjTranspose_apply, pmat_mul_apply]

/-- Two Pauli conjugations compose to the conjugation by the product, whose sign cancels. -/
private theorem pmat_conj_pmat_conj {Q : Type} [Fintype Q] [DecidableEq Q] (a b a' b' : Q → F2)
    (N : Matrix (Q → F2) (Q → F2) ℂ) :
    pmat a b * (pmat a' b' * N * (pmat a' b')ᴴ) * (pmat a b)ᴴ =
      pmat (a + a') (b + b') * N * (pmat (a + a') (b + b'))ᴴ := by
  refine Matrix.ext fun u v => ?_
  rw [pmat_conj_entry, pmat_conj_entry, pmat_conj_entry, add_assoc u, add_assoc v]
  have hs := F2.sign_mul_self (R := ℂ) (b ⬝ᵥ a')
  simp only [dotProduct_add, add_dotProduct, F2.sign_add]
  linear_combination (-F2.sign ℂ (b ⬝ᵥ u) * F2.sign ℂ (b' ⬝ᵥ u) * F2.sign ℂ (b' ⬝ᵥ a) * F2.sign ℂ
    (b' ⬝ᵥ a') *
    N (u + (a + a')) (v + (a + a')) * F2.sign ℂ (b ⬝ᵥ v) * F2.sign ℂ (b' ⬝ᵥ v) * F2.sign ℂ (b' ⬝ᵥ a)
      *
    F2.sign ℂ (b' ⬝ᵥ a') * F2.sign ℂ (b ⬝ᵥ a) * F2.sign ℂ (b ⬝ᵥ a)) * hs

namespace SlotCode

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **The amplitude of the frame-adapted slot measurement**: `(-1)^{σ · c} ∏_i φ_i^{c_i}` with
`φ_i = φ` on the slots with `g i = 0` and `φ_i = φ⁻¹` on those with `g i = 1`, the amplitude of
the measurement of `D_g† X D_g` on every slot, `D_g = ⊗_i diag(1, φ_i)`. -/
noncomputable def slotAmpFr (A : SlotCode S) (g σ c : S → F2) : ℂ :=
  F2.sign ℂ (σ ⬝ᵥ c) * ∏ i, (if g i = 0 then A.slotPhase else A.slotPhase⁻¹) ^ (c i).val

/-- **The state left on `R` by the slot measurement adapted to a known `X` frame** (Gottesman
`arXiv:1310.2984v3`: a one-qubit measurement from a finite universal set, l.95, in the basis
adapted to the Pauli frame tracked classically, l.573). Every slot `i` of a state `ρ` of `R ⊕ S`
that carries the known operator `X^{g i}` is measured in the eigenbasis of
`X^{g i} D† X D X^{g i}`, `D = diag(1, φ)`; the outcome `σ i` labels the eigenvalue
`(-1)^{σ i}`. For `A.a = 1` this is the measurement of `T† X T` on the slots with `g i = 0` and of
`T X T†` on those with `g i = 1`; for `A.a = 7` the two are exchanged. The state is
unnormalized: its trace is the probability of `σ`. -/
noncomputable def slotProjFr {R : Type} (A : SlotCode S) (g σ : S → F2)
    (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) : Matrix (R → F2) (R → F2) ℂ :=
  Matrix.of fun u v => ((2 : ℂ) ^ Fintype.card S)⁻¹ * ∑ c : S → F2, ∑ c' : S → F2,
    A.slotAmpFr g σ c * ρ (Sum.elim u c) (Sum.elim v c') * star (A.slotAmpFr g σ c')

/-- **The frame-adapted measurement is linear** in the measured state. -/
theorem slotProjFr_smul {R : Type} (A : SlotCode S) (g σ : S → F2) (c : ℂ)
    (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProjFr g σ (c • ρ) = c • A.slotProjFr g σ ρ := by
  refine Matrix.ext fun u v => ?_
  simp only [slotProjFr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq S] in
/-- **The frame-adapted amplitude is a shifted plain amplitude**: up to the phase
`(-1)^{σ · g} φ^{-|g|}`, of modulus `1`, the amplitude at `c` is the plain amplitude at `c + g`,
since `|c + g| = |g| + ∑_{g_i = 0} c_i - ∑_{g_i = 1} c_i`. -/
theorem slotAmpFr_eq (A : SlotCode S) (g σ c : S → F2) :
    A.slotAmpFr g σ c =
      (F2.sign ℂ (σ ⬝ᵥ g) * A.slotPhase⁻¹ ^ hammingNorm g) * A.slotAmp σ (c + g) := by
  have hφ := A.slotPhase_ne_zero
  have hnorm : ∀ v : S → F2, hammingNorm v = ∑ i, (v i).val := fun v => by
    rw [hammingNorm, card_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (v i) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]
  have hprod : ∏ i, (if g i = 0 then A.slotPhase else A.slotPhase⁻¹) ^ (c i).val =
      A.slotPhase⁻¹ ^ hammingNorm g * A.slotPhase ^ hammingNorm (c + g) := by
    rw [hnorm, hnorm, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply]
    rcases F2.eq_zero_or_eq_one (g i) with hg | hg <;>
      rcases F2.eq_zero_or_eq_one (c i) with hc | hc <;>
      simp [hg, hc, hφ, show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 from rfl]
  rw [slotAmpFr, slotAmp, hprod, dotProduct_add, F2.sign_add]
  have hs := F2.sign_mul_self (R := ℂ) (σ ⬝ᵥ g)
  linear_combination (-F2.sign ℂ (σ ⬝ᵥ c) * A.slotPhase⁻¹ ^ hammingNorm g *
    A.slotPhase ^ hammingNorm (c + g)) * hs

/-- **The frame-adapted measurement is the plain measurement with the frame removed**: measuring
the slots of `ρ` in the basis adapted to the `X` frame `g` leaves what measuring the slots of
`X^g ρ X^g` in the plain basis leaves, at every outcome. -/
theorem slotProjFr_eq_slotProj_pmat_conj {R : Type} [Fintype R] [DecidableEq R] (A : SlotCode S)
    (g σ : S → F2) (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProjFr g σ ρ =
      A.slotProj σ (pmat (Sum.elim 0 g) 0 * ρ * (pmat (Sum.elim 0 g) 0)ᴴ) := by
  refine Matrix.ext fun u v => ?_
  rw [slotProj_apply, slotProjFr, Matrix.of_apply]
  refine congrArg (((2 : ℂ) ^ Fintype.card S)⁻¹ * ·) ?_
  have hκ : (F2.sign ℂ (σ ⬝ᵥ g) * A.slotPhase⁻¹ ^ hammingNorm g) *
      star (F2.sign ℂ (σ ⬝ᵥ g) * A.slotPhase⁻¹ ^ hammingNorm g) = 1 := by
    have hz : A.slotPhase⁻¹ ^ hammingNorm g * star (A.slotPhase⁻¹ ^ hammingNorm g) = 1 := by
      have h := Complex.mul_conj' (A.slotPhase⁻¹ ^ hammingNorm g)
      rw [norm_pow, norm_inv, norm_slotPhase, inv_one, one_pow] at h
      exact h.trans (by norm_num)
    have hs := F2.sign_mul_self (R := ℂ) (σ ⬝ᵥ g)
    rw [star_mul', star_sg]
    linear_combination (F2.sign ℂ (σ ⬝ᵥ g) * F2.sign ℂ (σ ⬝ᵥ g)) * hz + hs
  rw [← Equiv.sum_comp (Equiv.addRight g)]
  refine sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight g)]
  refine sum_congr rfl fun c' _ => ?_
  simp only [Equiv.coe_addRight]
  have hcg : ∀ d : S → F2, d + g + g = d := fun d => by
    rw [add_assoc, F2.vec_add_self, add_zero]
  have hel : ∀ (w : R → F2) (d : S → F2),
      Sum.elim w d + Sum.elim (0 : R → F2) g = Sum.elim w (d + g) := fun w d => by
    funext x
    rcases x with r | s <;> simp
  rw [pmat_conj_entry, zero_dotProduct, zero_dotProduct, F2.sign_zero, one_mul, mul_one, hel, hel,
    slotAmpFr_eq, slotAmpFr_eq, hcg, hcg, star_mul']
  linear_combination (A.slotAmp σ c * ρ (Sum.elim u (c + g)) (Sum.elim v (c' + g)) *
    star (A.slotAmp σ c')) * hκ

/-- With no frame, the frame-adapted measurement is the plain measurement. -/
theorem slotProjFr_zero {R : Type} (A : SlotCode S) (σ : S → F2)
    (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProjFr 0 σ ρ = A.slotProj σ ρ := by
  have hamp : ∀ c, A.slotAmpFr 0 σ c = A.slotAmp σ c := fun c => by
    rw [slotAmpFr_eq, dotProduct_zero, F2.sign_zero, hammingNorm_zero, pow_zero, mul_one, one_mul,
      add_zero]
  refine Matrix.ext fun u v => ?_
  simp only [slotProjFr, slotProj_apply, Matrix.of_apply, hamp]

/-- A sum over the words of `R ⊕ S` weighted by a kernel supported on the words that restrict to
`u` on `R` is a sum over the words of `S`. -/
private theorem sum_restrict_mul {R : Type} [Fintype R] [DecidableEq R]
    (a : (S → F2) → ℂ) (F : (R ⊕ S → F2) → ℂ) (u : R → F2) :
    ∑ x : R ⊕ S → F2, (if (fun r => x (Sum.inl r)) = u then a (fun s => x (Sum.inr s)) else 0) *
        F x = ∑ c : S → F2, a c * F (Sum.elim u c) := by
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow R S F2).symm _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  refine (Fintype.sum_eq_single u fun u' hu' => sum_eq_zero fun c _ => ?_).trans
    (sum_congr rfl fun c _ => ?_)
  · exact mul_eq_zero_of_left (ite_eq_right_iff.2 fun h => absurd h hu') _
  · simp only [ite_true]
    rfl

open scoped ComplexOrder in
/-- **The frame-adapted measurement leaves positive semidefinite states**: it is
`2^{-|S|} K ρ K†` with `K(u, u' ⊕ c) = δ_{u u'} a(c)` for the amplitude `a`. -/
theorem posSemidef_slotProjFr {R : Type} [Finite R] (A : SlotCode S)
    (g σ : S → F2) {ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ} (hρ : ρ.PosSemidef) :
    (A.slotProjFr g σ ρ).PosSemidef := by
  classical
  have : Fintype R := Fintype.ofFinite R
  let K : Matrix (R → F2) (R ⊕ S → F2) ℂ := Matrix.of fun u x =>
    if (fun r => x (Sum.inl r)) = u then A.slotAmpFr g σ (fun s => x (Sum.inr s)) else 0
  have hK : A.slotProjFr g σ ρ = ((2 : ℂ) ^ Fintype.card S)⁻¹ • (K * ρ * Kᴴ) := by
    refine Matrix.ext fun u v => ?_
    rw [slotProjFr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    have hstar : ∀ y : R ⊕ S → F2, Kᴴ y v =
        if (fun r => y (Sum.inl r)) = v then star (A.slotAmpFr g σ (fun s => y (Sum.inr s)))
        else 0 := fun y => by
      rw [conjTranspose_apply]
      simp only [K, Matrix.of_apply]
      split_ifs <;> simp
    simp only [hstar, mul_comm _ (ite _ _ _)]
    rw [sum_restrict_mul (fun c => star (A.slotAmpFr g σ c)), sum_comm]
    refine sum_congr rfl fun c' _ => ?_
    rw [Matrix.mul_apply]
    simp only [K, Matrix.of_apply]
    rw [sum_restrict_mul (A.slotAmpFr g σ) (fun x => ρ x (Sum.elim v c')), mul_sum]
    exact sum_congr rfl fun c _ => by ring
  rw [hK]
  refine (hρ.mul_mul_conjTranspose_same K).smul ?_
  exact inv_nonneg.2 (pow_nonneg (by norm_num) _)

/-- **The frame-adapted measurement is complete**: the traces of the states left at all outcomes
sum to the trace of the measured state. -/
theorem sum_trace_slotProjFr {R : Type} [Fintype R] [DecidableEq R] (A : SlotCode S)
    (g : S → F2) (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    ∑ σ, (A.slotProjFr g σ ρ).trace = ρ.trace := by
  simp only [slotProjFr_eq_slotProj_pmat_conj]
  rw [← trace_sum]
  simp only [trace, diag_apply, sum_slotProj_apply, pmat_conj_entry, zero_dotProduct, F2.sign_zero,
    one_mul, mul_one]
  rw [← Equiv.sum_comp (Equiv.addRight (Sum.elim (0 : R → F2) g)) fun x => ρ x x,
    ← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow R S F2).symm _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  rfl

end SlotCode

section Pair

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]

/-- **Each decoded class of frame-adapted slot outcomes for the encoded `T` pair has weight `1/2`**
(this library's preparation of the ancilla `(1 ⊗ T_q)|Φ⟩` of Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449, by one-qubit measurements from a finite universal set, l.95, in the
basis adapted to the tracked Pauli frame, l.573). Let the CSS state of the encoded Bell pairs of
`C` and the slots of `A` carry the Pauli frame `f` and the error `e`, such that the slots on
which `e` acts contain no bad set of `A`. Measure every slot in the basis adapted to the `X` part
of `f` on the slots, and read the outcomes `σ` together with the `Z` part of `f` on the slots.
The outcomes of the decoded class `j` leave in total `1/2` times the encoded `T` pair conjugated
by `f + e` restricted to the qubits of the pair, times the logical `Z^j` of the second block. -/
theorem sum_slotProjFr_frame_magicPair (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S)
    (f e : Symp ((Q ⊕ Q) ⊕ S) F2)
    (h : A.mal.Avoiding (univ.filter fun i => e (.inl (.inr i)) ≠ 0 ∨ e (.inr (.inr i)) ≠ 0))
    (j : F2) :
    ∑ σ with A.dec (σ + fun i => Symp.z f (.inr i)) = j,
        A.slotProjFr (fun i => Symp.x f (.inr i)) σ
          (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)) *
            cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A) *
            (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) =
      (2⁻¹ : ℂ) • (Pauli.toMatrix (GenPauli.ofSymp
          (Symp.comap Sum.inl (f + e) + Symp.mk 0 (j • pairLogZ C q)) : Pauli (Q ⊕ Q)) *
        cssPairInRho C (teleState (Clifford.tGate q)) *
        (Pauli.toMatrix (GenPauli.ofSymp
          (Symp.comap Sum.inl (f + e) + Symp.mk 0 (j • pairLogZ C q)) : Pauli (Q ⊕ Q)))ᴴ) := by
  set eR : Q ⊕ Q → F2 := fun r => (f + e) (.inl (.inl r)) with heR
  set fR : Q ⊕ Q → F2 := fun r => (f + e) (.inr (.inl r)) with hfR
  set eS : S → F2 := fun i => e (.inl (.inr i)) with heS
  set fS : S → F2 := fun i => e (.inr (.inr i)) with hfS
  set zS : S → F2 := fun i => Symp.z f (.inr i) with hzS
  have hsplit : ∀ σ : S → F2,
      A.slotProjFr (fun i => Symp.x f (.inr i)) σ
          (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)) *
            cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A) *
            (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) =
        A.slotProj (σ + zS) (pmat (Sum.elim eR eS) (Sum.elim fR fS) *
          cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A) *
          (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) := by
    intro σ
    have hx : Sum.elim (0 : Q ⊕ Q → F2) (fun i => Symp.x f (.inr i)) + Symp.x (f + e) =
        0 + Sum.elim eR eS := by
      funext t
      rcases t with r | i
      · simp [heR]
      · simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inr, Symp.x_apply, heS, zero_add]
        rw [← add_assoc, F2.add_self, zero_add]
    have hz : (0 : (Q ⊕ Q) ⊕ S → F2) + Symp.z (f + e) =
        Sum.elim (0 : Q ⊕ Q → F2) zS + Sum.elim fR fS := by
      funext t
      rcases t with r | i
      · simp [hfR]
      · simp [hzS, hfS]
    rw [SlotCode.slotProjFr_eq_slotProj_pmat_conj,
      show Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)) =
        pmat (Symp.x (f + e)) (Symp.z (f + e)) from rfl,
      pmat_conj_pmat_conj, hx, hz, ← pmat_conj_pmat_conj, SlotCode.slotProj_pmat_conj_zero]
  rw [sum_congr rfl fun σ _ => hsplit σ]
  refine (Finset.sum_equiv (Equiv.addRight zS) (t := univ.filter fun σ => A.dec σ = j)
    (g := fun σ => A.slotProj σ (pmat (Sum.elim eR eS) (Sum.elim fR fS) *
      cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A) *
      (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ)) (by simp) fun _ _ => rfl).trans ?_
  have hP : Pauli.toMatrix (GenPauli.ofSymp
      (Symp.comap Sum.inl (f + e) + Symp.mk 0 (j • pairLogZ C q)) : Pauli (Q ⊕ Q)) =
        pmat eR (fR + j • pairLogZ C q) := by
    rw [toMatrix_ofSymp]
    congr 1
    funext r
    simp [heR]
  rw [hP]
  exact sum_slotProj_pauli_conj_cssRho_magicPair C q A eR fR eS fS h j

end Pair

end FTQCLean.Tower
