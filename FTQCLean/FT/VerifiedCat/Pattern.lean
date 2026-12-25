/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.NoisyInput
import FTQCLean.Stabilizer.OctagonCode.Distance

/-!
# Cultivation at every odd distance

`VerifiedCat.colorCode_cultivation` needs a doubly even code, on which `T` acts on every qubit. Here
we allow `T` on some qubits and `T†` on the others, for self-dual CSS codes with checks of any even
weight, and apply the result to the codes `OctagonCode.code k`.

Let the faces have supports `S f` of even size and let `D` be the qubits with `T†`. If
`|S f| + 2 |S f ∩ D| ≡ 0 (mod 4)` for every face, the check `M = ∏ U_q X_q U_q†` preserves the code
(the condition of arXiv:2609.17706 and of Lemma 27 of arXiv:2611.24852, whose converse is not needed
here). With an odd number of qubits and one logical qubit, `M` anticommutes with `Z^{⊗ n}`, so its
`+1` eigenspace in the code is a line. Its vectors are the encoded magic states.

Together: for every odd `d ≥ 3` there are a code of the family and a circuit of `d` rounds, made of
checks with one verification each and real `T` and `T†` gates, that starts from an arbitrary state
and needs at least `d` faults to let a wrong state pass the ideal decoder
(`VerifiedCat.octagon_cultivation`). There is no hypothesis on the distance of the code.

The set `D` is obtained from the independence of the faces and is not written down. A bound on the
weights of the faces is not proved in the library; by construction they are at most eight.

## Main statements

* `VerifiedCat.exists_magic`: the magic state of a pattern.
* `VerifiedCat.pattern_cultivation`: cultivation with a pattern of `T` and `T†`.
* `VerifiedCat.octagon_cultivation`: cultivation at every odd distance.
-/

open Matrix Cultivation

namespace VerifiedCat

variable {κ : Type} [Fintype κ] {Φ : Type} [Fintype Φ]

/-! ### The check of a pattern -/

section Factor

variable [DecidableEq κ]

/-- `T†` on the qubits of `D` and `T` on the others. -/
noncomputable def patGate (D : Finset κ) (q : κ) : Matrix F2 F2 ℂ := if q ∈ D then tGateᴴ else tGate

omit [Fintype κ] in
theorem patGate_unitary (D : Finset κ) (q : κ) : patGate D q * (patGate D q)ᴴ = 1 := by
  rw [patGate]
  split_ifs
  · rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 tGate_unitary
  · exact tGate_unitary

/-- The factor `T X T†` or `T† X T` of the check. -/
noncomputable def patFactor (D : Finset κ) (q : κ) : Matrix F2 F2 ℂ :=
  patGate D q * xpow 1 * (patGate D q)ᴴ

/-- The check `∏ U_q X_q U_q†`. -/
noncomputable def patM (D : Finset κ) : Matrix (κ → F2) (κ → F2) ℂ := piKron (patFactor D)

omit [Fintype κ] in
theorem patFactor_mul_self (D : Finset κ) (q : κ) : patFactor D q * patFactor D q = 1 := by
  have h : (patGate D q)ᴴ * patGate D q = 1 := mul_eq_one_comm.1 (patGate_unitary D q)
  calc _ = patGate D q * (xpow 1 * ((patGate D q)ᴴ * patGate D q) * xpow 1) * (patGate D q)ᴴ := by
        simp only [patFactor, Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, xpow_mul_self, Matrix.mul_one, patGate_unitary]

theorem patM_mul_self (D : Finset κ) : patM D * patM D = 1 := by
  rw [patM, piKron_mul, funext fun q => patFactor_mul_self D q]
  exact piKron_one

/-- `Z` on one qubit. -/
def zMat : Matrix F2 F2 ℂ := Matrix.of fun i j => if i = j then (-1 : ℂ) ^ i.val else 0

theorem sqrt_two_facts : omega * omega = Complex.I ∧ omega⁻¹ * omega⁻¹ = -Complex.I := by
  have h : omega * omega = Complex.I := by rw [← pow_two, omega_sq]
  refine ⟨h, ?_⟩
  rw [← mul_inv, h, Complex.inv_I]

omit [Fintype κ] in
theorem patFactor_eq (D : Finset κ) (q : κ) : patFactor D q = Matrix.of fun i j =>
    if j = i + 1 then (if (i = 0) = (q ∈ D) then omega else omega⁻¹) else 0 := by
  have h2 : (1 : F2) + 1 = 0 := rfl
  have hc : (starRingEnd ℂ) omega = omega⁻¹ := star_omega
  have x00 : xpow 1 0 0 = 0 := by simp [xpow]
  have x01 : xpow 1 0 1 = 1 := by simp [xpow]
  have x10 : xpow 1 1 0 = 1 := by simp [xpow, h2]
  have x11 : xpow 1 1 1 = 0 := by simp [xpow, h2]
  ext i j
  rw [patFactor, patGate, Matrix.mul_apply, MagicTwirl.sum_F2, Matrix.mul_apply, Matrix.mul_apply,
    MagicTwirl.sum_F2, MagicTwirl.sum_F2]
  by_cases hq : q ∈ D <;> rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [hq, tGate, conjTranspose_apply, hc, x00, x01, x10, x11, h2]

omit [Fintype κ] in
/-- `M X M = ± i X Z` on one qubit. -/
theorem patFactor_X (D : Finset κ) (q : κ) : patFactor D q * xpow 1 * patFactor D q =
    ((if q ∈ D then -1 else 1) * Complex.I) • (xpow 1 * zMat) := by
  obtain ⟨h, h'⟩ := sqrt_two_facts
  have h2 : (1 : F2) + 1 = 0 := rfl
  have x00 : xpow 1 0 0 = 0 := by simp [xpow]
  have x01 : xpow 1 0 1 = 1 := by simp [xpow]
  have x10 : xpow 1 1 0 = 1 := by simp [xpow, h2]
  have x11 : xpow 1 1 1 = 0 := by simp [xpow, h2]
  rw [patFactor_eq]
  ext i j
  rw [Matrix.mul_apply, MagicTwirl.sum_F2, Matrix.mul_apply, Matrix.mul_apply, MagicTwirl.sum_F2,
    MagicTwirl.sum_F2, Matrix.smul_apply, Matrix.mul_apply, MagicTwirl.sum_F2]
  by_cases hq : q ∈ D <;> rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [hq, zMat, x00, x01, x10, x11, h2, h, h', ZMod.val_one]

omit [Fintype κ] in
/-- `M Z M = - Z` on one qubit. -/
theorem patFactor_Z (D : Finset κ) (q : κ) :
    patFactor D q * zMat * patFactor D q = (-1 : ℂ) • zMat := by
  have h2 : (1 : F2) + 1 = 0 := rfl
  rw [patFactor_eq]
  ext i j
  rw [Matrix.mul_apply, MagicTwirl.sum_F2, Matrix.mul_apply, Matrix.mul_apply, MagicTwirl.sum_F2,
    MagicTwirl.sum_F2, Matrix.smul_apply]
  by_cases hq : q ∈ D <;> rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [hq, zMat, h2, ZMod.val_one, omega_ne_zero]

/-- The product of `Z` over a set. -/
noncomputable def zs (A : Finset κ) : Matrix (κ → F2) (κ → F2) ℂ :=
  piKron fun q => if q ∈ A then zMat else 1

/-- The product of `X` over a set. -/
noncomputable def xProd (A : Finset κ) : Matrix (κ → F2) (κ → F2) ℂ :=
  piKron fun q => if q ∈ A then xpow 1 else 1

theorem piKron_smul_ite (A : Finset κ) (a : κ → ℂ) (g : κ → Matrix F2 F2 ℂ) :
    piKron (fun q => if q ∈ A then a q • g q else 1) =
      (∏ q ∈ A, a q) • piKron fun q => if q ∈ A then g q else 1 := by
  have h : ∏ q ∈ A, a q = ∏ q, if q ∈ A then a q else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  ext σ τ
  rw [Matrix.smul_apply, piKron_apply, piKron_apply, smul_eq_mul, h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : q ∈ A <;> simp [hq]

/-- `M X^S M = i^{|S|} (-1)^{|S ∩ D|} X^S Z^S`. -/
theorem patM_X (D S : Finset κ) : patM D * xProd S * patM D =
    (Complex.I ^ S.card * (-1) ^ (S ∩ D).card) • (xProd S * zs S) := by
  have h : ∏ q ∈ S, ((if q ∈ D then -1 else 1) * Complex.I) =
      Complex.I ^ S.card * (-1) ^ (S ∩ D).card := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, mul_comm]
  rw [← h, xProd, zs, piKron_mul, patM, piKron_mul, piKron_mul]
  have h1 : (fun q => (if q ∈ S then xpow 1 else 1) * if q ∈ S then zMat else 1) =
      fun q => if q ∈ S then xpow 1 * zMat else 1 := by
    funext q
    by_cases hq : q ∈ S <;> simp [hq]
  rw [h1, ← piKron_smul_ite]
  congr 1
  funext q
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceIte]
    exact patFactor_X D q
  · simp [hq, patFactor_mul_self]

/-- `M Z^S M = (-1)^{|S|} Z^S`. -/
theorem patM_Z (D S : Finset κ) : patM D * zs S * patM D = ((-1 : ℂ) ^ S.card) • zs S := by
  rw [zs, patM, piKron_mul, piKron_mul, ← Finset.prod_const, ← piKron_smul_ite]
  congr 1
  funext q
  by_cases hq : q ∈ S
  · simp only [hq, ↓reduceIte]
    exact patFactor_Z D q
  · simp [hq, patFactor_mul_self]

theorem xProd_eq (S : Finset κ) : xProd S = Pauli.toMatrix (Pauli.ofX (colorIndicator S)) := by
  rw [← piKron_X, xProd]
  simp

theorem zs_eq (S : Finset κ) : zs S = Pauli.toMatrix (Pauli.ofZ (colorIndicator S)) := by
  rw [← piKron_Z, zs]
  simp only [hadamard_conj]
  rfl

end Factor

/-! ### The magic state of a pattern -/

section Magic

variable [DecidableEq κ] (H : Matrix Φ κ F2) (h : H * Hᵀ = 0)

/-- The support of a face. -/
def faceSupp (f : Φ) : Finset κ := Finset.univ.filter fun q => H f q = 1

/-- The pattern condition: `|S| + 2 |S ∩ D|` is divisible by four for every face `S`. -/
def IsPattern (D : Finset κ) : Prop := ∀ f, 4 ∣ (faceSupp H f).card + 2 * (faceSupp H f ∩ D).card

omit [Fintype Φ] in
theorem colorIndicator_faceSupp (f : Φ) : colorIndicator (faceSupp H f) = H.row f := by
  funext q
  rcases F2.eq_zero_or_eq_one (H f q) with h | h <;> simp [faceSupp, Matrix.row, h]

omit [Fintype Φ] in
/-- The number of qubits of a face in a set, modulo two. -/
theorem mulVec_colorIndicator (D : Finset κ) (f : Φ) :
    (H *ᵥ colorIndicator D) f = ((faceSupp H f ∩ D).card : F2) := by
  change H f ⬝ᵥ colorIndicator D = _
  rw [show H f = H.row f from rfl, ← colorIndicator_faceSupp, dotProduct]
  simp only [colorIndicator_apply, mul_ite, mul_one, mul_zero, ← ite_and]
  rw [Finset.sum_boole]
  congr 2
  ext q
  simp [and_comm]

omit [Fintype Φ] in
include h in
/-- Independent faces have a pattern of `T` and `T†`. -/
theorem exists_pattern [Finite Φ] (hH : LinearIndependent F2 H.row) :
    ∃ D : Finset κ, IsPattern H D := by
  have := Fintype.ofFinite Φ
  have hsurj : Function.Surjective H.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin]
    exact hH.rank_matrix
  obtain ⟨x, hx⟩ := hsurj fun f => (((faceSupp H f).card / 2 : ℕ) : F2)
  refine ⟨Finset.univ.filter fun q => x q = 1, fun f => ?_⟩
  have hxD : colorIndicator (Finset.univ.filter fun q => x q = 1) = x := by
    funext q
    rcases F2.eq_zero_or_eq_one (x q) with h | h <;> simp [h]
  have h1 := mulVec_colorIndicator H (Finset.univ.filter fun q => x q = 1) f
  have h2 := mulVec_colorIndicator H (faceSupp H f) f
  have h3 : (H *ᵥ colorIndicator (faceSupp H f)) f = 0 := by
    rw [colorIndicator_faceSupp]
    exact congrFun (congrFun h f) f
  rw [hxD, show (H *ᵥ x) f = _ from congrFun hx f] at h1
  rw [h3, Finset.inter_self] at h2
  have h4 : 2 ∣ (faceSupp H f).card := (ZMod.natCast_eq_zero_iff _ 2).1 h2.symm
  have h5 := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 h1
  omega

theorem mem_code_iff {v : (κ → F2) → ℂ} : v ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace ↔
    (∀ f, xProd (faceSupp H f) *ᵥ v = v) ∧ ∀ f, zs (faceSupp H f) *ᵥ v = v := by
  rw [(CSSCode.ofCheck_isGeneratedBy H H h).mem_codeSpace_iff]
  simp only [xProd_eq, zs_eq, colorIndicator_faceSupp]
  exact ⟨fun hv => ⟨fun f => hv (.inl f), fun f => hv (.inr f)⟩,
    fun hv => fun i => by rcases i with f | f; exacts [hv.1 f, hv.2 f]⟩

variable {H} {D : Finset κ}

/-- The check of a pattern preserves the code. -/
theorem patM_mem (hD : IsPattern H D) {v : (κ → F2) → ℂ}
    (hv : v ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) :
    patM D *ᵥ v ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace := by
  obtain ⟨hx, hz⟩ := (mem_code_iff H h).1 hv
  have key : ∀ A : Matrix (κ → F2) (κ → F2) ℂ, (patM D * A * patM D) *ᵥ v = v →
      A *ᵥ (patM D *ᵥ v) = patM D *ᵥ v := by
    intro A hA
    calc A *ᵥ (patM D *ᵥ v) = (patM D * (patM D * A * patM D)) *ᵥ v := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, patM_mul_self, Matrix.one_mul,
            Matrix.mulVec_mulVec]
      _ = _ := by rw [← Matrix.mulVec_mulVec, hA]
  refine (mem_code_iff H h).2 ⟨fun f => key _ ?_, fun f => key _ ?_⟩
  · have hc : Complex.I ^ (faceSupp H f).card * (-1) ^ (faceSupp H f ∩ D).card = 1 := by
      rw [← Complex.I_sq, ← pow_mul, ← pow_add]
      exact I_pow_of_four_dvd (hD f)
    rw [patM_X, hc, one_smul, ← Matrix.mulVec_mulVec, hz f, hx f]
  · have hc : (-1 : ℂ) ^ (faceSupp H f).card = 1 := by
      refine Even.neg_one_pow ?_
      have := hD f
      rw [Nat.even_iff]
      omega
    rw [patM_Z, hc, one_smul, hz f]

/-- **The magic state of a pattern**: with one logical qubit and an odd number of qubits, the
eigenvectors of the check with eigenvalue `+1` in the code form a line. -/
theorem exists_magic (hD : IsPattern H D) (hn : Odd (Fintype.card κ))
    (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) :
    ∃ ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace, ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧
      ∀ v ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ := by
  set Q : Submodule ℂ ((κ → F2) → ℂ) := (CSSCode.ofCheck H H h).toStabCode.codeSpace with hQ
  let P (e : ℂ) : Submodule ℂ ((κ → F2) → ℂ) :=
    { carrier := {v | v ∈ Q ∧ patM D *ᵥ v = e • v}
      zero_mem' := ⟨Q.zero_mem, by simp⟩
      add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, by
        rw [Matrix.mulVec_add, ha.2, hb.2, smul_add]⟩
      smul_mem' := fun c a ha => ⟨Q.smul_mem c ha.1, by
        rw [Matrix.mulVec_smul, ha.2, smul_comm]⟩ }
  -- `Z` on all qubits exchanges the two eigenspaces
  have hZQ : ∀ v ∈ Q, zs Finset.univ *ᵥ v ∈ Q := by
    intro v hv
    rw [zs_eq]
    refine StabCode.toMatrix_mulVec_mem_codeSpace ?_ hv
    rw [CSSCode.mem_normalizer_toStabCode]
    refine ⟨Submodule.zero_mem _, ?_⟩
    rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext f
    change H f ⬝ᵥ colorIndicator Finset.univ = 0
    have h1 : H f ⬝ᵥ colorIndicator Finset.univ = ((faceSupp H f).card : F2) := by
      rw [← show H.row f = H f from rfl, ← colorIndicator_faceSupp]
      simp [dotProduct]
    obtain ⟨m, hm⟩ : ∃ m, (faceSupp H f).card = 2 * m := by
      have := hD f
      exact ⟨(faceSupp H f).card / 2, by omega⟩
    rw [h1, hm]
    push_cast
    rw [show (2 : F2) = 0 from rfl, zero_mul]
  have hZM : ∀ v : (κ → F2) → ℂ,
      patM D *ᵥ (zs Finset.univ *ᵥ v) = -(zs Finset.univ *ᵥ (patM D *ᵥ v)) := by
    intro v
    have h1 := patM_Z D (Finset.univ : Finset κ)
    rw [Finset.card_univ, hn.neg_one_pow, neg_smul, one_smul] at h1
    have h2 : patM D * zs Finset.univ = -(zs Finset.univ * patM D) := by
      calc patM D * zs Finset.univ = patM D * zs Finset.univ * patM D * patM D := by
            rw [Matrix.mul_assoc _ (patM D), patM_mul_self, Matrix.mul_one]
        _ = _ := by rw [h1, Matrix.neg_mul]
    rw [Matrix.mulVec_mulVec, h2, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have hZZ : ∀ v : (κ → F2) → ℂ, zs Finset.univ *ᵥ (zs Finset.univ *ᵥ v) = v := by
    intro v
    have h1 : zMat * zMat = 1 := by
      ext i j
      rw [Matrix.mul_apply, MagicTwirl.sum_F2]
      rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one j with rfl | rfl <;> simp [zMat, ZMod.val_one]
    have h2 : zs (Finset.univ : Finset κ) * zs Finset.univ = 1 := by
      rw [zs, piKron_mul]
      simp only [Finset.mem_univ, ↓reduceIte, h1]
      exact piKron_one
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  let Z : ((κ → F2) → ℂ) ≃ₗ[ℂ] ((κ → F2) → ℂ) :=
    LinearEquiv.ofInvolutive (Matrix.mulVecLin (zs (Finset.univ : Finset κ))) hZZ
  have hmap : ∀ e : ℂ, Module.finrank ℂ (P e) ≤ Module.finrank ℂ (P (-e)) := by
    intro e
    rw [← LinearEquiv.finrank_map_eq Z (P e)]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, ⟨hv, hev⟩, rfl⟩
    refine ⟨hZQ v hv, ?_⟩
    change patM D *ᵥ (zs Finset.univ *ᵥ v) = -e • (zs Finset.univ *ᵥ v)
    rw [hZM, hev, Matrix.mulVec_smul, neg_smul]
  have hsup : P 1 ⊔ P (-1) = Q := by
    refine le_antisymm (sup_le (fun v hv => hv.1) fun v hv => hv.1) fun v hv => ?_
    have hMv := patM_mem h hD hv
    have hMM : patM D *ᵥ (patM D *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, patM_mul_self, Matrix.one_mulVec]
    refine Submodule.mem_sup.2 ⟨(2⁻¹ : ℂ) • (v + patM D *ᵥ v),
      ⟨Q.smul_mem _ (Q.add_mem hv hMv), ?_⟩, (2⁻¹ : ℂ) • (v - patM D *ᵥ v),
      ⟨Q.smul_mem _ (Q.sub_mem hv hMv), ?_⟩, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_add, hMM, one_smul, add_comm]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hMM]
      module
    · module
  have hinf : P 1 ⊓ P (-1) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    have h1 : (1 : ℂ) • v = (-1 : ℂ) • v := hv.1.2.symm.trans hv.2.2
    have h2 : (2 : ℂ) • v = 0 := by
      have : (2 : ℂ) • v = (1 : ℂ) • v - (-1 : ℂ) • v := by module
      rw [this, h1]
      simp
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hdim : Module.finrank ℂ (P 1) = 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (P 1) (P (-1))
    have h2 : Module.finrank ℂ Q = 2 := by
      rw [hQ, StabCode.finrank_codeSpace, hk, pow_one]
    rw [hsup, hinf, finrank_bot, h2] at h1
    have h3 := hmap 1
    have h4 := hmap (-1)
    rw [neg_neg] at h4
    omega
  obtain ⟨⟨ψ, hψQ, hψM⟩, hne, hall⟩ := finrank_eq_one_iff'.1 hdim
  refine ⟨ψ, hψQ, fun h0 => hne (Subtype.ext h0), by rwa [one_smul] at hψM, fun v hv hMv => ?_⟩
  obtain ⟨z, hz⟩ := hall ⟨v, hv, by rwa [one_smul]⟩
  exact ⟨z, (congrArg Subtype.val hz).symm⟩

end Magic

/-! ### Cultivation with a pattern -/

section Cultivation

variable [LinearOrder κ] (H : Matrix Φ κ F2) (h : H * Hᵀ = 0)

/-- One round: the `X` and the `Z` check of every face, and then the check `M` with `T` or `T†` on
each qubit. Each cat is verified once, on all pairs of the face or on all pairs in a common face. -/
noncomputable def patRound (D : Finset κ) (hne : ∀ f, (faceSupp H f).Nonempty)
    (hn : (Finset.univ : Finset κ).Nonempty) : List (AnyCheck κ) :=
  (Finset.univ.toList.map fun f =>
      patCheck (faceSupp H f) (hne f) {faceSupp H f} (fun _ => 1) (fun _ => by simp)) ++
    (Finset.univ.toList.map fun f =>
      patCheck (faceSupp H f) (hne f) {faceSupp H f} (fun _ => hadamard)
        (fun _ => hadamard_unitary)) ++
      [patCheck Finset.univ hn (Finset.univ.image (faceSupp H)) (patGate D) (patGate_unitary D)]

/-- **Cultivation with a pattern of `T` and `T†`, from an arbitrary input.** Let a self-dual CSS
code with faces `H` have one logical qubit, an odd number of qubits and distance at least `d`, and
let `D` satisfy the pattern condition. Let `ψ` be its magic state, the eigenvector of `M` in the
code. At least `d` rounds on data in any state, with fewer than `d` faulty locations in all, leave
for every outcome a data state whose projection onto the code is a multiple of `ψ`. -/
theorem pattern_cultivation {D : Finset κ} (hD : IsPattern H D) (hodd : Odd (Fintype.card κ))
    (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) {d : ℕ}
    (hd : (CSSCode.ofCheck H H h).toStabCode.DistGE d) (hne : ∀ f, (faceSupp H f).Nonempty)
    (hn : (Finset.univ : Finset κ).Nonempty) {ψ : (κ → F2) → ℂ}
    (hψ : ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hψ0 : ψ ≠ 0)
    (hψM : patM D *ᵥ ψ = ψ) {r s : ℕ} (hr : d ≤ r) (hs : s < d) {v w : (κ → F2) → ℂ}
    (hrun : Rounds (List.replicate r (patRound H D hne hn)).flatten s v w) :
    ∃ z : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
      star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  set S := (CSSCode.ofCheck H H h).toStabCode with hS
  have hline : ∀ v ∈ S.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ := by
    obtain ⟨χ, -, -, -, hall⟩ := exists_magic h hD hodd hk
    obtain ⟨y, hy⟩ := hall ψ hψ hψM
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hψ0 (by rw [hy, zero_smul])
    intro v hv hMv
    obtain ⟨z, hz⟩ := hall v hv hMv
    exact ⟨z * y⁻¹, by rw [hz, hy, smul_smul, inv_mul_cancel_right₀ hy0]⟩
  have hgenby := CSSCode.ofCheck_isGeneratedBy H H h
  let gens : Set (Symp κ F2) := Set.range fun i => (CSSCode.checkGenerators H H i).toSymp
  have hgens : S.hat = Submodule.span F2 gens := hgenby.hat_eq
  have hsupp : ∀ g ∈ gens, ∃ f, Symp.support g ⊆ faceSupp H f := by
    rintro _ ⟨i, rfl⟩
    rcases i with f | f <;> refine ⟨f, fun q hq => ?_⟩ <;> by_contra hqf <;>
      refine Symp.notMem_support.2 ?_ hq
    · have h0 : H f q = 0 := (F2.eq_zero_or_eq_one _).resolve_right
        fun h1 => hqf (Finset.mem_filter.2 ⟨Finset.mem_univ q, h1⟩)
      exact ⟨h0, rfl⟩
    · have h0 : H f q = 0 := (F2.eq_zero_or_eq_one _).resolve_right
        fun h1 => hqf (Finset.mem_filter.2 ⟨Finset.mem_univ q, h1⟩)
      exact ⟨rfl, h0⟩
  let st : List (AnyCheck κ) :=
    (Finset.univ.toList.map fun f =>
      patCheck (faceSupp H f) (hne f) {faceSupp H f} (fun _ => 1) (fun _ => by simp)) ++
    (Finset.univ.toList.map fun f =>
      patCheck (faceSupp H f) (hne f) {faceSupp H f} (fun _ => hadamard)
        (fun _ => hadamard_unitary))
  have hXm : ∀ f, (patCheck (faceSupp H f) (hne f) {faceSupp H f} (fun _ => 1)
      (fun _ => by simp)).check.measured = Pauli.toMatrix (CSSCode.checkGenerators H H (.inl f)) :=
    fun f => by
      rw [patCheck_measured, piKron_X, colorIndicator_faceSupp]
      rfl
  have hZm : ∀ f, (patCheck (faceSupp H f) (hne f) {faceSupp H f} (fun _ => hadamard)
      (fun _ => hadamard_unitary)).check.measured =
        Pauli.toMatrix (CSSCode.checkGenerators H H (.inr f)) := fun f => by
      rw [patCheck_measured, piKron_Z, colorIndicator_faceSupp]
      rfl
  have hTm : (patCheck Finset.univ hn (Finset.univ.image (faceSupp H)) (patGate D)
      (patGate_unitary D)).check.measured = patM D := by
    rw [patCheck_measured, patM]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    rfl
  have hst : ∀ c ∈ st, c.Ideal ∧ c.check.VerifiedFor gens ∧
      ∃ i, c.check.measured = Pauli.toMatrix (CSSCode.checkGenerators H H i) := by
    intro c hc
    have hver : ∀ (f : Φ) (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1),
        (patCheck (faceSupp H f) (hne f) {faceSupp H f} U hU).check.VerifiedFor gens :=
      fun f U hU => Or.inr fun u hu v hv huv =>
        patCheck_paired (Finset.mem_singleton_self _) hu hv huv
    have hide : ∀ (f : Φ) (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1),
        (patCheck (faceSupp H f) (hne f) {faceSupp H f} U hU).Ideal := fun f U hU =>
      patCheck_ideal fun g hg => (Finset.mem_singleton.1 hg).subset
    rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    · exact ⟨hide _ _ _, hver _ _ _, .inl f, hXm f⟩
    · exact ⟨hide _ _ _, hver _ _ _, .inr f, hZm f⟩
  have hidT : (patCheck Finset.univ hn (Finset.univ.image (faceSupp H)) (patGate D)
      (patGate_unitary D)).Ideal := patCheck_ideal fun g _ => Finset.subset_univ g
  have hproj : ∀ v w, Rounds (patRound H D hne hn) 0 v w → ∃ z : ℂ, w = z • ψ := by
    intro v w hr
    obtain ⟨s₁, s₂, u, h0, h1, h2⟩ := Rounds.exists_append (cs := st) hr
    obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := by omega
    have hfix := h1.fixed (fun c hc => (hst c hc).1) fun c hc c' hc' => by
      obtain ⟨-, -, i, hi⟩ := hst c hc
      obtain ⟨-, -, j, hj⟩ := hst c' hc'
      rw [hi, hj]
      exact (hgenby.commute i j).map Pauli.toMatrix
    have hu : u ∈ S.codeSpace := by
      refine hgenby.mem_codeSpace_iff.2 ?_
      rintro (f | f)
      · rw [← hXm f]
        exact hfix _ (List.mem_append_left _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
      · rw [← hZm f]
        exact hfix _ (List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_univ f))))
    generalize hs2 : 0 = s₂ at h2
    cases h2 with
    | @cons _ _ s s' K' _ _ m hK h3 =>
      obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 0 := by omega
      cases h3
      obtain ⟨a, ha⟩ := hidT K' u m hK
      rw [hTm] at ha
      have hMM : patM D *ᵥ (patM D *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, patM_mul_self, Matrix.one_mulVec]
      obtain ⟨z, hz⟩ := hline (u + patM D *ᵥ u)
        (Submodule.add_mem _ hu (patM_mem h hD hu)) (by rw [Matrix.mulVec_add, hMM, add_comm])
      exact ⟨a * z, by rw [ha, hz, smul_smul]⟩
  have hall : ∀ c ∈ patRound H D hne hn, c.check.VerifiedFor gens ∧
      ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨-, hv, i, hi⟩ := hst c hc
      exact ⟨hv, 1, by rw [hi, one_smul]; exact hgenby.mem_codeSpace_iff.1 hψ i⟩
    · obtain rfl := List.mem_singleton.1 hc
      refine ⟨Or.inl fun g hg u hu v hv huv => ?_, 1, ?_⟩
      · obtain ⟨f, hgf⟩ := hsupp g hg
        exact patCheck_paired (Finset.mem_image_of_mem _ (Finset.mem_univ f)) (hgf hu) (hgf hv) huv
      · rw [hTm, one_smul, hψM]
  exact noisy_full_distance hk hd hgens (fun c hc => (hall c hc).1) hψ
    (fun c hc => (hall c hc).2) hproj hr hs hrun

end Cultivation

/-! ### Every odd distance -/

section Octagon

open OctagonCode

variable {k : ℕ}

/-- An order on the qubits, used only to list them. -/
noncomputable instance : LinearOrder (Qubit k) :=
  let L : LinearOrder (Qubit k) :=
    LinearOrder.lift' (Fintype.equivFin (Qubit k)) (Fintype.equivFin (Qubit k)).injective
  { L.toPartialOrder with
    le_total := L.le_total
    toDecidableLE := L.toDecidableLE
    toDecidableLT := L.toDecidableLT
    toDecidableEq := instDecidableEqSum
    compare := fun a b => @compareOfLessAndEq _ a b L.toLT (L.toDecidableLT a b) instDecidableEqSum
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

theorem faceSupp_nonempty (f : Face k) : (faceSupp (check k) f).Nonempty := by
  rcases f with p | ⟨⟨a, b⟩, hv⟩
  · exact ⟨.inr (p, true, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, ite_eq_left rfl⟩⟩
  · have hv' := mem_oct.1 hv
    dsimp only at hv'
    by_cases hb : b = 0
    · subst hb
      refine ⟨.inl ⟨a - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      change eqv (a, 0) (a - 1, 0) + eqv (a, 0) (a - 1 + 1, 0) = 1
      have h1 : ¬ a = a - 1 := by omega
      have h2 : a = a - 1 + 1 := by omega
      simp [eqv, h1, ← h2]
    · have hp : (a - 1, b - 1) ∈ ((Finset.range (2 * k) ×ˢ Finset.range k).filter fun p =>
          p.2 < p.1 ∧ p.1 + p.2 < 2 * k) := mem_sq.2 (by dsimp only; omega)
      refine ⟨.inr (⟨_, hp⟩, true, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      change eqv (a, b) (a - 1 + 1, b - 1 + 1) + eqv (a, b) (a - 1 + 1, b - 1) = 1
      have h1 : a - 1 + 1 = a := by omega
      have h2 : b - 1 + 1 = b := by omega
      have h3 : ¬ b = b - 1 := by omega
      simp [eqv, h1, h2, h3]

/-- **Cultivation at every odd distance `d = 2 k + 1 ≥ 3`**, with no hypothesis on the distance. On
the code `OctagonCode.code k` there are a pattern `D` of `T†` gates and a nonzero code state `ψ`,
the eigenvector of the check `M` in the code, unique up to a factor, such that at least `d` rounds
(`VerifiedCat.patRound`: every face, then `M`, each cat verified once) on data in any state, with
fewer than `d` faulty locations in all, leave for every outcome a data state whose projection onto
the code is a multiple of `ψ`. -/
theorem octagon_cultivation (k : ℕ) :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧ ψ ≠ 0 ∧
      patM D *ᵥ ψ = ψ ∧
      (∀ v ∈ (code k).toStabCode.codeSpace, patM D *ᵥ v = v → ∃ z : ℂ, v = z • ψ) ∧
      ∀ (r s : ℕ) (v w : (Qubit k → F2) → ℂ), 2 * k + 1 ≤ r → s < 2 * k + 1 →
        Rounds (List.replicate r (patRound (check k) D faceSupp_nonempty
          ⟨.inl 0, Finset.mem_univ _⟩)).flatten s v w →
        ∃ z : ℂ, ∀ φ ∈ (code k).toStabCode.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  exact ⟨D, ψ, h1, h2, h3, h4, fun r s v w hr hs hrun =>
    pattern_cultivation (check k) check_mul_transpose hD odd_card numLogical_code distGE_code
      faceSupp_nonempty _ h1 h2 h3 hr hs hrun⟩

end Octagon

end VerifiedCat
