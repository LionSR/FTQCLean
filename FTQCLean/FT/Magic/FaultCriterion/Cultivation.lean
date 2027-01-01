/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.FaultCriterion.TCount
import FTQCLean.FT.Magic.Cultivation.Pattern

/-!
# The criterion for a round of cultivation

Theorem 1 of arXiv:2611.24852 (`FaultCriterion.one_code_decides`) has hypotheses on the circuit and
its target. Here they are proved for a round of cultivation on a self-dual CSS code with one logical
qubit and an odd number of qubits, with a pattern of `T` and `T†` (`VerifiedCat.IsPattern`).

The circuit starts from `|0⟩` on every qubit, measures the `X` check of every face, applies `U†`
with `U` a product of `T` and `T†`, measures `X^{⊗ n}` and applies `U`. It has `2 n` non-Clifford
gates. All measurements are postselected on `+1`, and the ideal decoder of the code follows. Every
measurement is one operation here, with an arbitrary Pauli fault after it, so this is not a circuit
of one- and two-qubit gates.

## Main statements

* `FaultCriterion.eq_of_fix_magic`: a Pauli operator that fixes a magic state is a stabilizer.
* `FaultCriterion.round_output_ne_zero`, `FaultCriterion.round_magic`: without faults the round is
  kept with nonzero probability and prepares a magic state.
* `FaultCriterion.round_one_code_decides`: the criterion for this circuit.
* `FaultCriterion.octagon_one_code_decides`: the case of `OctagonCode.code k`, for every `k`. For
  `k = 1` this is a `[[7, 1, 3]]` code.
-/

open Matrix Pauli Cultivation

namespace FaultCriterion

open VerifiedCat (patM patM_X patM_Z patM_mul_self xProd zs xProd_eq zs_eq IsPattern mem_code_iff
  patM_mem patFactor patFactor_eq faceSupp colorIndicator_faceSupp)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Φ : Type} [Fintype Φ]

/-! ### Pauli operators that fix a magic state -/

section Magic

variable {H : Matrix Φ κ F2} (h : H * Hᵀ = 0)

theorem colorIndicator_univ : F2.indicator (Finset.univ : Finset κ) = 1 := by
  funext q
  simp

/-- A magic state is not an eigenvector of `Z`, `X` or `X Z` on all qubits. -/
theorem not_eigenvector {D : Finset κ} (hn : Odd (Fintype.card κ)) {τ : (κ → F2) → ℂ} (h0 : τ ≠ 0)
    (hM : patM D *ᵥ τ = τ) {e : ℂ} (he : e ≠ 0) : zs Finset.univ *ᵥ τ ≠ e • τ ∧
      xProd Finset.univ *ᵥ τ ≠ e • τ ∧ (xProd Finset.univ * zs Finset.univ) *ᵥ τ ≠ e • τ := by
  have hz : ∀ e : ℂ, e ≠ 0 → zs Finset.univ *ᵥ τ ≠ e • τ := by
    intro e he hZ
    have h1 := congrArg (· *ᵥ τ) (patM_Z D (Finset.univ : Finset κ))
    simp only [Finset.card_univ, hn.neg_one_pow] at h1
    rw [← Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, hZ, Matrix.mulVec_smul, hM,
      Matrix.smul_mulVec, hZ, smul_smul, ← sub_eq_zero, ← sub_smul] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · apply he
      have : 2 * e = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    · exact h0 h2
  have hXX : xProd (Finset.univ : Finset κ) * xProd Finset.univ = 1 := by
    rw [xProd_eq]
    refine toMatrix_mul_self_of_isHermitian ?_
    rw [GenPauli.isHermitian_iff_mul_self, colorIndicator_univ]
    ext j <;> simp [show (1 : F2) + 1 = 0 from rfl]
  set c : ℂ := Complex.I ^ (Finset.univ : Finset κ).card * (-1) ^ (Finset.univ ∩ D).card with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num))
  have hMX : patM D *ᵥ (xProd Finset.univ *ᵥ τ) =
      c • ((xProd Finset.univ * zs Finset.univ) *ᵥ τ) := by
    have h1 := congrArg (· *ᵥ τ) (patM_X D (Finset.univ : Finset κ))
    rwa [← Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec] at h1
  have hx : ∀ e : ℂ, e ≠ 0 → xProd Finset.univ *ᵥ τ ≠ e • τ := by
    intro e he hX
    rw [hX, Matrix.mulVec_smul, hM] at hMX
    refine hz (e * (c⁻¹ * e)) (mul_ne_zero he (mul_ne_zero (inv_ne_zero hc0) he)) ?_
    have h2 : (xProd Finset.univ * zs Finset.univ) *ᵥ τ = (c⁻¹ * e) • τ := by
      rw [mul_smul, hMX, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    calc zs Finset.univ *ᵥ τ = xProd Finset.univ *ᵥ
          ((xProd Finset.univ * zs Finset.univ) *ᵥ τ) := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hXX, Matrix.one_mul]
      _ = _ := by rw [h2, Matrix.mulVec_smul, hX, smul_smul, mul_comm]
  refine ⟨hz e he, hx e he, fun hY => ?_⟩
  rw [hY, smul_smul] at hMX
  refine hx (c * e) (mul_ne_zero hc0 he) ?_
  calc xProd Finset.univ *ᵥ τ = patM D *ᵥ (patM D *ᵥ (xProd Finset.univ *ᵥ τ)) := by
        rw [Matrix.mulVec_mulVec _ (patM D), patM_mul_self, Matrix.one_mulVec]
    _ = _ := by rw [hMX, Matrix.mulVec_smul, hM]

omit [DecidableEq κ] in
/-- With one logical qubit and an odd number of qubits, the dual of the row space is the row space
and its complements. -/
theorem mem_or_add_one_mem (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1)
    (h1 : (1 : κ → F2) ∈ (CSSCode.ofCheck H H h).C_Z.dual)
    (h1' : (1 : κ → F2) ∉ (CSSCode.ofCheck H H h).C_X) {y : κ → F2}
    (hy : y ∈ (CSSCode.ofCheck H H h).C_Z.dual) :
    y ∈ (CSSCode.ofCheck H H h).C_X ∨ y + 1 ∈ (CSSCode.ofCheck H H h).C_X := by
  set C := CSSCode.ofCheck H H h
  have hu_ne : (1 : κ → F2) ≠ 0 := fun h => h1' (h ▸ C.C_X.zero_mem)
  have hle : C.C_X ⊔ Submodule.span F2 {(1 : κ → F2)} ≤ C.C_Z.dual :=
    sup_le C.orth ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have hinf : C.C_X ⊓ Submodule.span F2 {(1 : κ → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 h1'
  have hfr_dual : Module.finrank F2 C.C_Z.dual = Module.finrank F2 C.C_X + 1 := by
    have hadd1 := C.numLogical_toStabCode_add
    have hadd2 := LinearCode.finrank_dual_add_finrank C.C_Z
    omega
  have hfr_sup : Module.finrank F2 ↥(C.C_X ⊔ Submodule.span F2 {(1 : κ → F2)}) =
      Module.finrank F2 C.C_Z.dual := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 {(1 : κ → F2)})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne] at h
    omega
  rw [← Submodule.eq_of_le_of_finrank_eq hle hfr_sup, Submodule.mem_sup] at hy
  obtain ⟨x, hx, z, hz, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · left; simpa using hx
  · right
    rw [one_smul, add_assoc, show (1 : κ → F2) + 1 = 0 from funext fun _ => rfl, add_zero]
    exact hx

/-- The words of the row space have even weight. -/
theorem dotProduct_one_of_mem {D : Finset κ} (hD : IsPattern H D) {y : κ → F2}
    (hy : y ∈ (CSSCode.ofCheck H H h).C_X) : y ⬝ᵥ (1 : κ → F2) = 0 := by
  rw [CSSCode.ofCheck_C_X, LinearCode.ofGenerator] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    have h1 : H.row f ⬝ᵥ (1 : κ → F2) = ((faceSupp H f).card : F2) := by
      rw [← colorIndicator_faceSupp]
      simp [dotProduct]
    obtain ⟨m, hm⟩ : ∃ m, (faceSupp H f).card = 2 * m := by
      have := hD f
      exact ⟨(faceSupp H f).card / 2, by omega⟩
    rw [h1, hm]
    push_cast
    rw [show (2 : F2) = 0 from rfl, zero_mul]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- **A Pauli operator that fixes the magic state is a stabilizer of the code.** -/
theorem eq_of_fix_magic {D : Finset κ} (hD : IsPattern H D) (hn : Odd (Fintype.card κ))
    (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) {τ : (κ → F2) → ℂ} (h0 : τ ≠ 0)
    (hτ : τ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace) (hM : patM D *ᵥ τ = τ) {P : Pauli κ}
    (hP : Pauli.toMatrix P *ᵥ τ = τ) : P ∈ (CSSCode.ofCheck H H h).toStabCode := by
  have hXZ : (CSSCode.ofCheck H H h).C_X = (CSSCode.ofCheck H H h).C_Z := rfl
  have h1 : (1 : κ → F2) ∈ (CSSCode.ofCheck H H h).C_Z.dual :=
    LinearCode.mem_dual.2 fun c hc => dotProduct_one_of_mem h hD hc
  have h1' : (1 : κ → F2) ∉ (CSSCode.ofCheck H H h).C_X := fun hc => by
    have := dotProduct_one_of_mem h hD hc
    obtain ⟨m, hm⟩ := hn
    simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, hm,
      nsmul_eq_mul] at this
    push_cast at this
    rw [show (2 : F2) = 0 from rfl, zero_mul, zero_add] at this
    exact one_ne_zero this
  -- the operator commutes with the stabilizers
  have hnorm : P ∈ (CSSCode.ofCheck H H h).toStabCode.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, Symp.mem_dual]
    intro v hv
    obtain ⟨R, hR, rfl⟩ := StabCode.mem_hat.1 hv
    refine (F2.eq_zero_or_eq_one _).resolve_right fun hf => ?_
    have e := congrArg (· *ᵥ τ) (toMatrix_mul_eq_neg_iff.2 hf)
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP,
      StabCode.mem_codeSpace.1 hτ R hR, hP] at e
    exact h0 (self_eq_neg.1 e)
  rw [CSSCode.mem_normalizer_toStabCode, hXZ] at hnorm
  -- split off a logical operator on all qubits
  have split : ∀ y ∈ (CSSCode.ofCheck H H h).C_Z.dual, ∃ e : F2,
      y + e • (1 : κ → F2) ∈ (CSSCode.ofCheck H H h).C_X := fun y hy => by
    rcases mem_or_add_one_mem h hk h1 h1' hy with h2 | h2
    · exact ⟨0, by simpa using h2⟩
    · exact ⟨1, by simpa using h2⟩
  obtain ⟨a, ha⟩ := split _ hnorm.1
  obtain ⟨b, hb⟩ := split _ hnorm.2
  let R : Pauli κ := ⟨P.x + a • 1, P.z + b • 1, 0⟩
  have hR : R ∈ (CSSCode.ofCheck H H h).toStabCode := CSSCode.mem_toStabCode.2 ⟨ha, hb, rfl⟩
  have hRτ := StabCode.mem_codeSpace.1 hτ R hR
  let S : Pauli κ := Pauli.ofX (a • 1) * Pauli.ofZ (b • 1)
  have hsymp : (S * R).toSymp = P.toSymp := by
    have h2 : ∀ (c : F2) (y : F2), c + (y + c) = y := by decide
    refine Symp.ext_xz (funext fun j => ?_) (funext fun j => ?_)
    · rw [GenPauli.x_toSymp, GenPauli.x_toSymp]
      simp [S, R, h2]
    · rw [GenPauli.z_toSymp, GenPauli.z_toSymp]
      simp [S, R, h2]
  obtain ⟨k, hkP⟩ := GenPauli.toSymp_eq_iff.1 hsymp
  have hS : Pauli.toMatrix S *ᵥ τ = (Complex.I ^ k.val)⁻¹ • τ := by
    have h2 := hP
    rw [hkP, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, map_mul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hRτ] at h2
    conv_rhs => rw [← h2]
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_smul]
  have hne := not_eigenvector hn h0 hM (inv_ne_zero (pow_ne_zero k.val Complex.I_ne_zero))
  rw [xProd_eq, zs_eq, colorIndicator_univ, ← map_mul] at hne
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · -- the operator is a phase times a stabilizer
    have hS1 : S = 1 := by ext j <;> simp [S]
    rw [hS1, map_one, Matrix.one_mulVec] at hS
    have h2 : Complex.I ^ k.val = 1 := by
      by_contra hne'
      apply h0
      have h3 : ((Complex.I ^ k.val)⁻¹ - 1) • τ = 0 := by rw [sub_smul, ← hS, one_smul, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left fun h4 => hne' (inv_eq_one.1 (sub_eq_zero.1 h4))
    have h3 : k = 0 := phaseChar_injective (by
      rw [phaseChar_apply, h2, AddChar.map_zero_eq_one])
    rw [hkP, hS1, one_mul, h3]
    simpa using hR
  · exact absurd (by simpa [S] using hS) hne.1
  · exact absurd (by simpa [S] using hS) hne.2.1
  · exact absurd (by simpa [S] using hS) hne.2.2

end Magic

/-! ### The circuit -/

section Round

theorem run_cons_zero {β ν : Type*} [Fintype β] [DecidableEq β] (w : ν → F2 → ℂ) (o : Op β ν)
    (cs : List (Op β ν)) (ψ : (β → F2) → ℂ) :
    run w (o :: cs) 0 ψ = run w cs 0 (o.toMatrix w 0 *ᵥ ψ) := by
  change run w cs 0 (W (0 : Symp β F2) *ᵥ (o.toMatrix w 0 *ᵥ ψ)) = _
  rw [W_zero, Matrix.one_mulVec]

theorem run_append_zero {β ν : Type*} [Fintype β] [DecidableEq β] (w : ν → F2 → ℂ) :
    ∀ (cs cs' : List (Op β ν)) (ψ : (β → F2) → ℂ),
      run w (cs ++ cs') 0 ψ = run w cs' 0 (run w cs 0 ψ)
  | [], _, _ => rfl
  | o :: cs, cs', ψ => by
    rw [List.cons_append, run_cons_zero, run_cons_zero, run_append_zero w cs cs']

/-- A layer of gates multiplies by their entries. -/
theorem run_gates {ν : Type*} (w : ν → F2 → ℂ) (j : κ → ν) : ∀ (l : List κ) (ψ : (κ → F2) → ℂ)
    (y : κ → F2), run w (l.map fun q => Op.gate (j q) q) 0 ψ y =
      (l.map fun q => w (j q) (y q)).prod * ψ y
  | [], ψ, y => by
    exact (one_mul (ψ y)).symm
  | q :: l, ψ, y => by
    rw [List.map_cons, run_cons_zero, run_gates w j l, List.map_cons, List.prod_cons]
    simp only [Op.toMatrix, Matrix.mulVec_diagonal]
    ring

omit [DecidableEq κ] in
theorem isHermitian_ofX (a : κ → F2) : (Pauli.ofX a : Pauli κ).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self]
  ext j <;> simp [F2.add_self]

theorem ofX_mulVec (a : κ → F2) (ψ : (κ → F2) → ℂ) (y : κ → F2) :
    (Pauli.toMatrix (Pauli.ofX a) *ᵥ ψ) y = ψ (y + a) := by
  have h : ∀ s : κ → F2, y = s + a ↔ s = y + a := fun s => by
    constructor <;> rintro rfl <;> funext j <;> simp [add_assoc, F2.add_self]
  simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, h]

/-- The projection of a measurement of `X` operators. -/
theorem measure_ofX_mulVec {ν : Type*} (w : ν → F2 → ℂ) (a : κ → F2) (ψ : (κ → F2) → ℂ)
    (y : κ → F2) : ((Op.measure (Pauli.ofX a) (isHermitian_ofX a) : Op κ ν).toMatrix w 0 *ᵥ ψ) y =
      2⁻¹ * (ψ y + ψ (y + a)) := by
  rw [Op.toMatrix, F2.sign_zero, one_smul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.add_apply, ofX_mulVec, smul_eq_mul]

variable (H : Matrix Φ κ F2) (D : Finset κ)

/-- The measurements of the `X` checks of the faces. -/
noncomputable def faceOps : List (Op κ (κ ⊕ κ)) :=
  Finset.univ.toList.map fun f => .measure (Pauli.ofX (H.row f)) (isHermitian_ofX _)

/-- A round: the `X` checks of the faces, `U†`, the measurement of `X` on all qubits, and `U`. -/
noncomputable def roundOps : List (Op κ (κ ⊕ κ)) :=
  faceOps H ++ ((Finset.univ.toList.map fun q => Op.gate (Sum.inl q) q) ++
    (.measure (Pauli.ofX 1) (isHermitian_ofX _) ::
      Finset.univ.toList.map fun q => Op.gate (Sum.inr q) q))

/-- The gates that are `T†`: the first gate off `D` and the second gate on `D`. -/
def roundDagger : κ ⊕ κ → Bool := Sum.elim (fun q => decide (q ∉ D)) fun q => decide (q ∈ D)

theorem labels_append {β ν : Type*} [Fintype β] [DecidableEq β] (cs cs' : List (Op β ν)) :
    labels (cs ++ cs') = labels cs ++ labels cs' := by simp [labels]

theorem labels_gates {ν : Type*} (j : κ → ν) (l : List κ) :
    labels (l.map fun q => Op.gate (j q) q) = l.map j := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons, List.map_cons, ← ih]; simp [labels, Op.label]

theorem labels_roundOps : labels (roundOps H) =
    (Finset.univ : Finset κ).toList.map Sum.inl ++ (Finset.univ : Finset κ).toList.map Sum.inr := by
  have h1 : labels (faceOps H) = [] := by simp [labels, faceOps, Op.label]
  have h2 : ∀ (P : Pauli κ) (hP : P.IsHermitian) (cs : List (Op κ (κ ⊕ κ))),
      labels (.measure P hP :: cs) = labels cs := fun P hP cs => rfl
  rw [roundOps, labels_append, labels_append, h1, h2, labels_gates, labels_gates, List.nil_append]

theorem nodup_labels_roundOps : (labels (roundOps H)).Nodup := by
  rw [labels_roundOps]
  refine List.nodup_append.2 ⟨(Finset.nodup_toList _).map Sum.inl_injective,
    (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q', -, rfl⟩ := List.mem_map.1 hb
  exact Sum.inl_ne_inr

theorem mem_labels_roundOps (j : κ ⊕ κ) : j ∈ labels (roundOps H) := by
  rw [labels_roundOps]
  rcases j with q | q <;> simp

/-! ### The run without faults -/

/-- The state after the measurements of the faces: nonnegative entries on the row space, positive at
zero, and invariant under the faces. -/
theorem exists_faceState (w : κ ⊕ κ → F2 → ℂ) (h : H * Hᵀ = 0) : ∃ r : (κ → F2) → ℝ,
    run w (faceOps H) 0 (Pi.single 0 1) = (fun y => (r y : ℂ)) ∧ 0 < r 0 ∧
      (∀ y, r y ≠ 0 → y ∈ (CSSCode.ofCheck H H h).C_X) ∧ ∀ f y, r (y + H.row f) = r y := by
  have key : ∀ (l : List Φ) (S : Set Φ) (r : (κ → F2) → ℝ), (∀ y, 0 ≤ r y) → 0 < r 0 →
      (∀ y, r y ≠ 0 → y ∈ (CSSCode.ofCheck H H h).C_X) → (∀ f ∈ S, ∀ y, r (y + H.row f) = r y) →
      ∃ r' : (κ → F2) → ℝ,
        run w (l.map fun f => Op.measure (Pauli.ofX (H.row f)) (isHermitian_ofX _)) 0
          (fun y => (r y : ℂ)) = (fun y => (r' y : ℂ)) ∧ 0 < r' 0 ∧
        (∀ y, r' y ≠ 0 → y ∈ (CSSCode.ofCheck H H h).C_X) ∧
        ∀ f, f ∈ S ∨ f ∈ l → ∀ y, r' (y + H.row f) = r' y := by
    intro l
    induction l with
    | nil => exact fun S r _ h0 h1 h2 => ⟨r, rfl, h0, h1, fun f hf => h2 f (by simpa using hf)⟩
    | cons g l ih =>
      intro S r hr h0 h1 h2
      have hgg : ∀ y : κ → F2, y + H.row g + H.row g = y := fun y => by
        funext j; simp [add_assoc, F2.add_self]
      have hrow : H.row g ∈ (CSSCode.ofCheck H H h).C_X := by
        rw [CSSCode.ofCheck_C_X]
        exact Submodule.subset_span ⟨g, rfl⟩
      let r₁ : (κ → F2) → ℝ := fun y => 2⁻¹ * (r y + r (y + H.row g))
      obtain ⟨r', e, h3, h4, h5⟩ := ih (insert g S) r₁
        (fun y => mul_nonneg (by norm_num) (add_nonneg (hr _) (hr _)))
        (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg h0 (hr _)))
        (fun y hy => by
          by_cases hy0 : r y = 0
          · have h6 : r (y + H.row g) ≠ 0 := fun h7 => hy (by simp [r₁, hy0, h7])
            have := Submodule.add_mem _ (h1 _ h6) hrow
            rwa [hgg] at this
          · exact h1 y hy0)
        (fun f hf y => by
          rcases hf with rfl | hf
          · simp only [r₁, hgg]
            rw [add_comm (r _)]
          · simp only [r₁]
            rw [h2 f hf, add_right_comm, h2 f hf])
      refine ⟨r', ?_, h3, h4, fun f hf => h5 f ?_⟩
      · rw [List.map_cons, run_cons_zero, ← e]
        congr 1
        funext y
        rw [measure_ofX_mulVec]
        simp only [r₁]
        push_cast
        rfl
      · rcases hf with hf | hf
        · exact Or.inl (Or.inr hf)
        · rcases List.mem_cons.1 hf with rfl | hf
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hf
  obtain ⟨r', e, h3, h4, h5⟩ := key Finset.univ.toList ∅ (Pi.single 0 1)
    (fun y => by by_cases hy : y = 0 <;> simp [hy])
    (by simp) (fun y hy => by
      have : y = 0 := by
        by_contra hne
        exact hy (by simp [hne])
      rw [this]
      exact Submodule.zero_mem _) (fun f hf => absurd hf (Set.notMem_empty f))
  refine ⟨r', ?_, h3, h4, fun f => h5 f (Or.inr (by simp))⟩
  rw [← e, faceOps]
  congr 1
  funext y
  by_cases hy : y = 0 <;> simp [hy]

omit [Fintype κ] in
/-- The gates of the check have the entries of `U† X U`. -/
theorem tEntries_mul (q : κ) (b : F2) : tEntries (roundDagger D) (Sum.inr q) b *
    tEntries (roundDagger D) (Sum.inl q) (b + 1) = patFactor D q b (b + 1) := by
  have h1 : Complex.exp ((1 : ℂ) * (Real.pi / 4) * Complex.I) = omega := by rw [one_mul, omega]
  have h2 : Complex.exp ((-1 : ℂ) * (Real.pi / 4) * Complex.I) = omega⁻¹ := by
    rw [omega, ← Complex.exp_neg]
    congr 1
    ring
  rw [one_mul] at h1
  rw [patFactor_eq]
  by_cases hq : q ∈ D <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [tEntries, roundDagger, hq, h1, ← h2, show (1 : F2) + 1 = 0 from rfl]

omit [Fintype κ] in
theorem tEntries_mul_self (q : κ) (b : F2) : tEntries (roundDagger D) (Sum.inr q) b *
    tEntries (roundDagger D) (Sum.inl q) b = 1 := by
  by_cases hq : q ∈ D <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [tEntries, roundDagger, hq, ← Complex.exp_add]

theorem patM_mulVec (φ : (κ → F2) → ℂ) (y : κ → F2) :
    (patM D *ᵥ φ) y = (∏ q, patFactor D q (y q) (y q + 1)) * φ (y + 1) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (y + 1)]
  · rw [patM, piKron_apply]; rfl
  · intro s _ hs
    obtain ⟨q, hq⟩ : ∃ q, s q ≠ y q + 1 := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    rw [patM, piKron_apply, Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
    rw [patFactor_eq]
    simp [hq]
  · simp

/-- Without faults, the part of the round after the faces measures the check `M`. -/
theorem run_check (φ : (κ → F2) → ℂ) : run (tEntries (roundDagger D))
    ((Finset.univ.toList.map fun q => Op.gate (Sum.inl q) q) ++
      (.measure (Pauli.ofX 1) (isHermitian_ofX _) ::
        Finset.univ.toList.map fun q => Op.gate (Sum.inr q) q)) 0 φ =
      (2⁻¹ : ℂ) • (φ + patM D *ᵥ φ) := by
  rw [run_append_zero, run_cons_zero]
  funext y
  rw [run_gates, measure_ofX_mulVec, run_gates, run_gates, Finset.prod_map_toList,
    Finset.prod_map_toList, Finset.prod_map_toList, Pi.smul_apply, Pi.add_apply, patM_mulVec,
    smul_eq_mul]
  have h1 : (∏ q, tEntries (roundDagger D) (Sum.inr q) (y q)) *
      ∏ q, tEntries (roundDagger D) (Sum.inl q) (y q) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun q _ => tEntries_mul_self D q _
  have h2 : (∏ q, tEntries (roundDagger D) (Sum.inr q) (y q)) *
      ∏ q, tEntries (roundDagger D) (Sum.inl q) ((y + 1) q) =
        ∏ q, patFactor D q (y q) (y q + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => tEntries_mul D q _
  rw [← h2]
  linear_combination (2⁻¹ * φ y) * h1

variable {H D}

/-- **The round without faults** is kept, and its output is a magic state: a nonzero state of the
code that the check fixes. -/
theorem round_magic (h : H * Hᵀ = 0) (hD : IsPattern H D) (hn : Odd (Fintype.card κ)) :
    output (tEntries (roundDagger D)) (roundOps H) (CSSCode.ofCheck H H h).toStabCode 0 ≠ 0 ∧
    output (tEntries (roundDagger D)) (roundOps H) (CSSCode.ofCheck H H h).toStabCode 0 ∈
      (CSSCode.ofCheck H H h).toStabCode.codeSpace ∧
    patM D *ᵥ output (tEntries (roundDagger D)) (roundOps H) (CSSCode.ofCheck H H h).toStabCode 0 =
      output (tEntries (roundDagger D)) (roundOps H) (CSSCode.ofCheck H H h).toStabCode 0 := by
  obtain ⟨r, hr, h0, hsupp, hinv⟩ := exists_faceState H (tEntries (roundDagger D)) h
  set φ : (κ → F2) → ℂ := fun y => (r y : ℂ) with hφ
  have hφQ : φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace := by
    refine (mem_code_iff H h).2 ⟨fun f => ?_, fun f => ?_⟩
    · funext y
      rw [xProd_eq, colorIndicator_faceSupp, ofX_mulVec, hφ]
      simp only [hinv]
    · funext y
      rw [zs_eq, colorIndicator_faceSupp]
      have e : (Pauli.toMatrix (Pauli.ofZ (H.row f)) *ᵥ φ) y = F2.sign ℂ (H.row f ⬝ᵥ y) * φ y := by
        simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, F2.sign]
      rw [e]
      by_cases hy : r y = 0
      · simp [hφ, hy]
      · have h1 : H.row f ⬝ᵥ y = 0 := LinearCode.mem_dual.1
          ((CSSCode.ofCheck H H h).orth (hsupp y hy)) _ (Submodule.subset_span ⟨f, rfl⟩)
        rw [h1, F2.sign_zero, one_mul]
  have hτ : output (tEntries (roundDagger D)) (roundOps H) (CSSCode.ofCheck H H h).toStabCode 0 =
      (2⁻¹ : ℂ) • (φ + patM D *ᵥ φ) := by
    rw [output, roundOps, run_append_zero, hr, run_check, StabCode.projector_eq_projMatrix]
    exact Submodule.projMatrix_mulVec_of_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _ hφQ (patM_mem h hD hφQ)))
  rw [hτ]
  refine ⟨fun hz => ?_, Submodule.smul_mem _ _ (Submodule.add_mem _ hφQ (patM_mem h hD hφQ)), ?_⟩
  · have h1 := congrFun hz 0
    have h2 : r (0 + 1) = 0 := by
      by_contra hne
      have h3 := dotProduct_one_of_mem h hD (hsupp _ hne)
      obtain ⟨m, hm⟩ := hn
      simp only [zero_add, dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
        hm, nsmul_eq_mul] at h3
      push_cast at h3
      rw [show (2 : F2) = 0 from rfl, zero_mul, zero_add] at h3
      exact one_ne_zero h3
    rw [Pi.smul_apply, Pi.add_apply, patM_mulVec, hφ] at h1
    simp only [h2, Complex.ofReal_zero, mul_zero, add_zero, smul_eq_mul, Pi.zero_apply] at h1
    have h4 : (r 0 : ℂ) = 0 := (mul_eq_zero.1 h1).resolve_left (by norm_num)
    exact h0.ne' (Complex.ofReal_eq_zero.1 h4)
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, patM_mul_self,
      Matrix.one_mulVec, add_comm]

/-- **Theorem 1 for a round of cultivation.** For a self-dual CSS code with one logical qubit, an
odd number of qubits and a pattern `D` of `T` and `T†`, the circuit `roundOps H` satisfies the
hypotheses of `one_code_decides_t`: one stabilizer code `C` with one logical qubit on the `2 n`
gates decides which faults are harmful. The target is the output without faults, which is a magic
state (`round_magic`). -/
theorem round_one_code_decides (h : H * Hᵀ = 0) (hD : IsPattern H D) (hn : Odd (Fintype.card κ))
    (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) :
    let Q := (CSSCode.ofCheck H H h).toStabCode
    let g := tEntries (roundDagger D)
    ∃ (C : StabCode (κ ⊕ κ)) (m : ℕ)
      (F' : (Fin (roundOps H).length → Fault κ) →ₗ[F2] (Fin m → F2))
      (E : (Fin (roundOps H).length → Fault κ) →ₗ[F2] Symp (κ ⊕ κ) F2),
      C.numLogical = 1 ∧ C.projector *ᵥ resource g ≠ 0 ∧
      (∀ F, F' F ≠ 0 → output g (roundOps H) Q F = 0) ∧
      ∀ F, Harmless g (roundOps H) Q (output g (roundOps H) Q 0) F ↔ F' F ≠ 0 ∨
        ∃ c : ℂ, C.projector *ᵥ (Pauli.toMatrix (herm (E F)) *ᵥ resource g) =
          c • (C.projector *ᵥ resource g) := by
  obtain ⟨h0, hQ, hM⟩ := round_magic h hD hn
  obtain ⟨C, m, F', E, h1, h2, -, h4, -, h6⟩ := one_code_decides_t (roundDagger D) (roundOps H)
    (nodup_labels_roundOps H) (mem_labels_roundOps H) (CSSCode.ofCheck H H h).toStabCode _
    ⟨1, (one_smul ℂ _).symm⟩ h0 fun P hP => eq_of_fix_magic h hD hn hk h0 hQ hM hP
  exact ⟨C, m, F', E, h4.trans hk, h1, h2, h6⟩

/-- Equality of pairs of qubit labels, from the instance for the qubits. -/
instance (k : ℕ) : DecidableEq (OctagonCode.Qubit k ⊕ OctagonCode.Qubit k) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The octagon codes of `Stabilizer/TopologicalCodes/ColorCode/OctagonFamily`, of distance
`2 k + 1` or more: a round has a pattern of `T` and `T†`, its output without faults is a magic
state, and one code decides which faults are harmful. -/
theorem octagon_one_code_decides (k : ℕ) :
    let H := OctagonCode.check k
    let Q := (OctagonCode.code k).toStabCode
    ∃ D : Finset (OctagonCode.Qubit k), IsPattern H D ∧
      let g := tEntries (roundDagger D)
      ∃ (C : StabCode (OctagonCode.Qubit k ⊕ OctagonCode.Qubit k)) (m : ℕ)
        (F' : (Fin (roundOps H).length → Fault (OctagonCode.Qubit k)) →ₗ[F2] (Fin m → F2))
        (E : (Fin (roundOps H).length → Fault (OctagonCode.Qubit k)) →ₗ[F2]
          Symp (OctagonCode.Qubit k ⊕ OctagonCode.Qubit k) F2),
        C.numLogical = 1 ∧ C.projector *ᵥ resource g ≠ 0 ∧
        (∀ F, F' F ≠ 0 → output g (roundOps H) Q F = 0) ∧
        ∀ F, Harmless g (roundOps H) Q (output g (roundOps H) Q 0) F ↔ F' F ≠ 0 ∨
          ∃ c : ℂ, C.projector *ᵥ (Pauli.toMatrix (herm (E F)) *ᵥ resource g) =
            c • (C.projector *ᵥ resource g) := by
  obtain ⟨D, hD⟩ := VerifiedCat.exists_pattern (OctagonCode.check k)
    OctagonCode.check_mul_transpose OctagonCode.linearIndependent_check
  exact ⟨D, hD, round_one_code_decides OctagonCode.check_mul_transpose hD OctagonCode.odd_card
    OctagonCode.numLogical_code⟩

end Round

end FaultCriterion
