/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.ExchangeOnlyEntangling

/-!
# Encoded universality from two-body exchange alone

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §18.1 (encoded universality on
decoherence-free subspaces from the exchange interaction; DiVincenzo–Bacon–Kempe–Burkard–Whaley,
Nature 408 (2000)). Continues `ExchangeOnlyEntangling`: two logical qubits in the six-qubit
total-singlet code `sixEncoder`, driven only by two-body exchange pulses
`e^{-iθ SWAP_{jk}}` (`twoBodyPulses`).

## Results

* `sixRealizes_blockGate`: every encoded single-qubit gate in `SU(2)` on either block, by five
  in-block pulses (`exists_five_exchange_pulses`).
* `rotAxis_mul_pulseL_entL`, `sixRealizes_ctrlMinusIZ`: one seven-pulse entangler of duration
  `θ* = arccos(1/√3)` followed by a local `Z`-rotation is a controlled rotation by `π` about an
  axis `k`; conjugating `k` to `z` by a local `SU(2)` gate (`exists_su2_adjAct_frame`) gives the
  exact controlled `-iZ`.
* `toPair_cz_eq_ctrlMinusIZ`, `sixPhaseRealizes_cz`: hence `CZ` up to a phase, and
  `sixPhaseRealizes_cnot`.
* `sixPhaseRealizes_unitary`, `exists_twoBody_of_unitary`: **every encoded two-qubit unitary up
  to a global phase** is a finite product of two-body exchange pulses (through the exact
  `CNOT + U(2)` decomposition `twoQubit_mem_cnotSingleSubgroup`).
* `SixRealizes.det_eq_one`: every gate realized by these sequences has determinant one.
* `sixRealizes_specialUnitary`, `exists_twoBody_of_specialUnitary`: **every encoded gate of
  `SU(4)` is realized exactly**, with no leftover phase (the scalars `±1, ±i` are realized
  explicitly).
* `sixRealizes_iff_det`: a unitary encoded gate is realized iff its determinant is `1`;
  `not_sixRealizes_cz` (the exact `CZ`, of determinant `-1`, is not).

## Restrictions

The realizing products preserve the code `sixEncoder` (the total-singlet subspace of six qubits);
they are not gates on the full three-qubit DFS subsystems with arbitrary gauge state, and the
four-qubit-block code of `ExchangeAndRouting` is not covered. Global phases of `U(4)` gates are
physically irrelevant, and the determinant obstruction concerns only the code-preserving families
`codePulses` used here. Pulse durations are exact real numbers (`θ*`, `π/4`, and the Euler angles
of `exists_five_exchange_pulses`); no compilation-length or noise bounds are proved.
-/

open Matrix
open scoped Kronecker

namespace ExchangeOnly

open NoiselessSubsystem ExchangeUniversality Universality

/-! ### Logical algebra of controlled gates -/

section Ctrl

theorem ctrlGate_mul (k k' : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    ctrlGate k * ctrlGate k' = ctrlGate fun a ↦ k a * k' a := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two]
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    simp [ctrlGate, Matrix.mul_apply, sum_zmod_two]

theorem ctrlGate_one : ctrlGate (fun _ ↦ 1) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c
  · subst h
    simp [ctrlGate, Matrix.one_apply]
  · simp [ctrlGate, Matrix.one_apply, h]

theorem blockGate_true_eq_ctrlGate (u : Matrix (ZMod 2) (ZMod 2) ℂ) :
    blockGate true u = ctrlGate fun _ ↦ u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c
  · subst h
    simp [blockGate, ctrlGate]
  · simp [blockGate, ctrlGate, h]

theorem blockGate_false_diagonal (e : ZMod 2 → ℂ) :
    blockGate false (diagonal e) = ctrlGate fun a ↦ e a • 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c
  · subst h
    simp [blockGate, ctrlGate, Matrix.one_apply]
  · simp [blockGate, ctrlGate, h]

theorem pulseL_ctrlGate (k : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) (θ : ℝ) :
    pulseL (ctrlGate k) θ = ctrlGate fun a ↦ pulseL (k a) θ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c
  · subst h
    simp [pulseL, ctrlGate, Matrix.one_apply]
  · simp [pulseL, ctrlGate, Matrix.one_apply, h]

theorem toPair_cz_eq_ctrlGate :
    toPair (Clifford.cz (0 : Fin 2) 1) = ctrlGate fun a ↦ if a = 0 then 1 else logicalZ := by
  rw [toPair_cz]
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    simp [ctrlGate, logicalZ]

end Ctrl

/-! ### The pulses as unit quaternions -/

section Quaternion

theorem pulseL_neg_logicalZ (θ : ℝ) :
    pulseL (-logicalZ) θ = su2OfAxis (Real.cos θ) 0 0 (-Real.sin θ) := by
  ext a b
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    apply Complex.ext <;>
    simp [pulseL, logicalZ, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem pulseL_nGate (θ : ℝ) :
    pulseL nGate θ =
      su2OfAxis (Real.cos θ) (Real.sin θ * (Real.sqrt 3 / 2)) 0 (Real.sin θ * (1 / 2)) := by
  ext a b
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    apply Complex.ext <;>
    simp [pulseL, nGate, logicalZ, logicalX, MagicTwirl.sqrt3, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]

theorem pulseL_mGate (θ : ℝ) :
    pulseL mGate θ =
      su2OfAxis (Real.cos θ) 0 (Real.sin θ * (Real.sqrt 3 / 2)) (Real.sin θ * (1 / 2)) := by
  ext a b
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    apply Complex.ext <;>
    simp [pulseL, mGate, logicalZ, logicalY, MagicTwirl.sqrt3, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]

end Quaternion

/-! ### Gates realized by two-body exchange -/

section Realized

/-- **All two-body exchange pulses** `e^{-iθ SWAP_{jk}} = cos θ - i sin θ SWAP_{jk}` on six qubits,
`j ≠ k`, of any duration. -/
def twoBodyPulses : Set (Matrix Six Six ℂ) :=
  {W | ∃ (j k : Fin 6) (θ : ℝ), j ≠ k ∧ W = exchangeGate (Equiv.swap j k) θ}

/-- The code-preserving families used: the exchanges inside the blocks and the seven-pulse
sequences `conjPulse θ`. -/
def codePulses : Set (Matrix Six Six ℂ) :=
  {W | ∃ θ : ℝ, (∃ b : Bool, W = exchangeGate (firstSwap b) θ ∨
      W = exchangeGate (secondSwap b) θ) ∨ W = conjPulse θ}

theorem exchangeGate_mem_closure {j k : Fin 6} (h : j ≠ k) (θ : ℝ) :
    exchangeGate (Equiv.swap j k) θ ∈ Submonoid.closure twoBodyPulses :=
  Submonoid.subset_closure ⟨j, k, θ, h, rfl⟩

theorem conjPulse_mem_closure (θ : ℝ) : conjPulse θ ∈ Submonoid.closure twoBodyPulses := by
  refine mul_mem (mul_mem ?_ (exchangeGate_mem_closure (by decide) θ)) ?_
  · exact mul_mem (mul_mem (exchangeGate_mem_closure (by decide) _)
      (exchangeGate_mem_closure (by decide) _)) (exchangeGate_mem_closure (by decide) _)
  · exact mul_mem (mul_mem (exchangeGate_mem_closure (by decide) _)
      (exchangeGate_mem_closure (by decide) _)) (exchangeGate_mem_closure (by decide) _)

/-- Every product of code-preserving pulses is a product of two-body exchange pulses. -/
theorem closure_codePulses_le : Submonoid.closure codePulses ≤ Submonoid.closure twoBodyPulses := by
  rw [Submonoid.closure_le]
  rintro W ⟨θ, ⟨b, rfl | rfl⟩ | rfl⟩
  · cases b <;> exact exchangeGate_mem_closure (by decide) θ
  · cases b <;> exact exchangeGate_mem_closure (by decide) θ
  · exact conjPulse_mem_closure θ

/-- The logical gate `M` of the two encoded qubits is realized by a product of code-preserving
two-body exchange sequences. -/
def SixRealizes (M : Matrix Pair Pair ℂ) : Prop :=
  ∃ W ∈ Submonoid.closure codePulses, W * sixEncoder = sixEncoder * M

theorem sixRealizes_one : SixRealizes 1 :=
  ⟨1, one_mem _, by rw [Matrix.one_mul, Matrix.mul_one]⟩

theorem SixRealizes.mul {M N : Matrix Pair Pair ℂ} (hM : SixRealizes M) (hN : SixRealizes N) :
    SixRealizes (M * N) := by
  obtain ⟨W, hW, h⟩ := hM
  obtain ⟨W', hW', h'⟩ := hN
  exact ⟨W * W', mul_mem hW hW', mul_intertwine h h'⟩

theorem sixRealizes_conjPulse (θ : ℝ) : SixRealizes (pulseL entL θ) :=
  ⟨_, Submonoid.subset_closure ⟨θ, Or.inr rfl⟩, conjPulse_mul_sixEncoder θ⟩

/-- **Every encoded single-qubit gate `u ∈ SU(2)` on either block is realized** by five exchange
pulses inside that block (the decomposition `exists_five_exchange_pulses`). -/
theorem sixRealizes_blockGate (b : Bool) (U : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    SixRealizes (blockGate b U) := by
  obtain ⟨α, β, γ, h⟩ := exists_five_exchange_pulses U
  have e1 := exchangeGate_mul_dfs4Encoder permOp_swap01_mul_dfs4Encoder
  have e2 := exchangeGate_mul_dfs4Encoder permOp_swap12_mul_dfs4Encoder
  have hV := mul_intertwine (mul_intertwine (mul_intertwine (mul_intertwine (e1 α)
    (e2 magicAngle)) (e1 β)) (e2 (-magicAngle))) (e1 γ)
  rw [h] at hV
  have hU := congrArg (dfs4Encoderᴴ * ·) hV
  simp only [← Matrix.mul_assoc, dfs4Encoder_isometry, Matrix.one_mul] at hU
  have f1 : ∀ θ, exchangeGate (firstSwap b) θ * sixEncoder =
      sixEncoder * blockGate b (pulseL (-logicalZ) θ) := fun θ ↦ by
    rw [exchangeGate_mul_sixEncoder (permOp_firstSwap_mul_sixEncoder b), pulseL_blockGate]
  have f2 : ∀ θ, exchangeGate (secondSwap b) θ * sixEncoder =
      sixEncoder * blockGate b (pulseL ((1 / 2 : ℂ) • logicalZ + (MagicTwirl.sqrt3 / 2) • logicalX)
      θ) :=
    fun θ ↦ by
      rw [exchangeGate_mul_sixEncoder (permOp_secondSwap_mul_sixEncoder b), pulseL_blockGate]
      rfl
  have m1 : ∀ θ, exchangeGate (firstSwap b) θ ∈ Submonoid.closure codePulses := fun θ ↦
    Submonoid.subset_closure ⟨θ, Or.inl ⟨b, Or.inl rfl⟩⟩
  have m2 : ∀ θ, exchangeGate (secondSwap b) θ ∈ Submonoid.closure codePulses := fun θ ↦
    Submonoid.subset_closure ⟨θ, Or.inl ⟨b, Or.inr rfl⟩⟩
  refine ⟨_, mul_mem (mul_mem (mul_mem (mul_mem (m1 α) (m2 magicAngle)) (m1 β))
    (m2 (-magicAngle))) (m1 γ), ?_⟩
  rw [mul_intertwine (mul_intertwine (mul_intertwine (mul_intertwine (f1 α) (f2 magicAngle))
    (f1 β)) (f2 (-magicAngle))) (f1 γ), hU]
  simp only [blockGate_mul, Matrix.mul_assoc]

/-- `M` is realized up to a global phase. -/
def SixPhaseRealizes (M : Matrix Pair Pair ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ SixRealizes (c • M)

theorem SixRealizes.phaseRealizes {M : Matrix Pair Pair ℂ} (h : SixRealizes M) :
    SixPhaseRealizes M :=
  ⟨1, by simp, by rwa [one_smul]⟩

theorem SixPhaseRealizes.mul {M N : Matrix Pair Pair ℂ} (hM : SixPhaseRealizes M)
    (hN : SixPhaseRealizes N) : SixPhaseRealizes (M * N) := by
  obtain ⟨c, hc, h⟩ := hM
  obtain ⟨d, hd, h'⟩ := hN
  refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
  have := h.mul h'
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this

theorem SixPhaseRealizes.of_smul {M : Matrix Pair Pair ℂ} {d : ℂ} (hd : ‖d‖ = 1)
    (h : SixPhaseRealizes (d • M)) : SixPhaseRealizes M := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c * d, by rw [norm_mul, hc, hd, one_mul], by rwa [smul_smul] at h⟩

/-- **Every encoded single-qubit unitary is realized up to a phase.** -/
theorem sixPhaseRealizes_blockGate (b : Bool) {u : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (ZMod 2) ℂ) : SixPhaseRealizes (blockGate b u) := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq u.det (show 0 < 2 by norm_num)
  have hμn : ‖μ‖ = 1 := by
    have h : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ, norm_det_of_mem_unitaryGroup hu]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμn
  have hn : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμn, inv_one]
  have hv : μ⁻¹ • u ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨smul_mem_unitaryGroup hn hu, ?_⟩
    rw [Matrix.det_smul, ZMod.card, ← hμ, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow]
  refine ⟨μ⁻¹, hn, ?_⟩
  rw [← blockGate_smul]
  exact sixRealizes_blockGate b ⟨_, hv⟩

end Realized

/-! ### The controlled-`Z` -/

section CZ

/-- The duration `θ* = arccos(1/√3)` of the middle pulse, for which the two branches of
`e^{-iθ* entL}` differ by a rotation by `π`. -/
noncomputable def thetaStar : ℝ := Real.arccos (1 / Real.sqrt 3)

theorem cos_thetaStar_sq : Real.cos thetaStar ^ 2 = 1 / 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [thetaStar, Real.cos_arccos (by linarith [one_div_pos.mpr h3])
    (div_le_one_of_le₀ h1 h3.le), div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem sin_thetaStar_sq : Real.sin thetaStar ^ 2 = 2 / 3 := by
  have := Real.sin_sq_add_cos_sq thetaStar
  rw [cos_thetaStar_sq] at this
  linarith

theorem vec3_apply (a b c : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) 0 = a ∧ (![a, b, c] : Fin 3 → ℝ) 1 = b ∧
      (![a, b, c] : Fin 3 → ℝ) 2 = c :=
  ⟨rfl, rfl, rfl⟩

/-- The rotation axis `k` of the second branch of `e^{-iθ* Z₂} e^{-iθ* entL}`. -/
noncomputable def kVec : Fin 3 → ℝ :=
  ![-(Real.sin thetaStar * Real.sin thetaStar) * (Real.sqrt 3 / 2),
    Real.cos thetaStar * Real.sin thetaStar * (Real.sqrt 3 / 2),
    3 / 2 * (Real.cos thetaStar * Real.sin thetaStar)]

/-- A unit vector orthogonal to `kVec`. -/
noncomputable def uVec : Fin 3 → ℝ := ![0, Real.sqrt 3 / 2, -1 / 2]

theorem normSq3_kVec : normSq3 kVec = 1 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hc := cos_thetaStar_sq
  have hs := sin_thetaStar_sq
  obtain ⟨e0, e1, e2⟩ := vec3_apply (-(Real.sin thetaStar * Real.sin thetaStar) *
    (Real.sqrt 3 / 2)) (Real.cos thetaStar * Real.sin thetaStar * (Real.sqrt 3 / 2))
    (3 / 2 * (Real.cos thetaStar * Real.sin thetaStar))
  rw [normSq3, dot3, kVec, e0, e1, e2]
  linear_combination (Real.sin thetaStar ^ 4 / 4 + Real.cos thetaStar ^ 2 *
    Real.sin thetaStar ^ 2 / 4) * h3 + 3 * Real.sin thetaStar ^ 2 * hc +
    (3 / 4 * Real.sin thetaStar ^ 2 + 3 / 2) * hs

theorem normSq3_uVec : normSq3 uVec = 1 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨e0, e1, e2⟩ := vec3_apply 0 (Real.sqrt 3 / 2) (-1 / 2)
  rw [normSq3, dot3, uVec, e0, e1, e2]
  linear_combination (1 / 4 : ℝ) * h3

theorem dot3_kVec_uVec : dot3 kVec uVec = 0 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  obtain ⟨e0, e1, e2⟩ := vec3_apply (-(Real.sin thetaStar * Real.sin thetaStar) *
    (Real.sqrt 3 / 2)) (Real.cos thetaStar * Real.sin thetaStar * (Real.sqrt 3 / 2))
    (3 / 2 * (Real.cos thetaStar * Real.sin thetaStar))
  obtain ⟨f0, f1, f2⟩ := vec3_apply 0 (Real.sqrt 3 / 2) (-1 / 2)
  rw [dot3, kVec, uVec, e0, e1, e2, f0, f1, f2]
  linear_combination (Real.cos thetaStar * Real.sin thetaStar / 4) * h3

/-- **One pulse of duration `θ*` and a local `Z`-rotation give a controlled rotation by `π`**:
`(1 ⊗ e^{-iθ* Z}) e^{-iθ* entL} = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ (-i k·σ)`. -/
theorem rotAxis_mul_pulseL_entL :
    blockGate true (rotAxis ez thetaStar) * pulseL entL thetaStar =
      ctrlGate fun a ↦ if a = 0 then 1 else su2OfAxis 0 (kVec 0) (kVec 1) (kVec 2) := by
  have hc := cos_thetaStar_sq
  have hs := sin_thetaStar_sq
  obtain ⟨z0, z1, z2⟩ := vec3_apply 0 0 1
  rw [blockGate_true_eq_ctrlGate, entL, pulseL_ctrlGate, ctrlGate_mul]
  congr 1
  funext a
  rcases Matrix.zmod_two_cases a with rfl | rfl
  · simp only [↓reduceIte]
    rw [pulseL_neg_logicalZ, rotAxis, ez, z0, z1, z2, su2OfAxis_mul, ← su2OfAxis_one]
    congr 1 <;> first | ring1 | linear_combination Real.sin_sq_add_cos_sq thetaStar
  · simp only [one_ne_zero, ↓reduceIte]
    rw [pulseL_mGate, rotAxis, ez, z0, z1, z2, su2OfAxis_mul, kVec]
    obtain ⟨e0, e1, e2⟩ := vec3_apply (-(Real.sin thetaStar * Real.sin thetaStar) *
      (Real.sqrt 3 / 2)) (Real.cos thetaStar * Real.sin thetaStar * (Real.sqrt 3 / 2))
      (3 / 2 * (Real.cos thetaStar * Real.sin thetaStar))
    rw [e0, e1, e2]
    congr 1 <;> first | ring1 | linear_combination hc - (1 / 2 : ℝ) * hs

/-- The controlled gate `|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ (-iZ)`. -/
noncomputable def ctrlMinusIZ : Matrix Pair Pair ℂ :=
  ctrlGate fun a ↦ if a = 0 then 1 else su2OfAxis 0 0 0 1

/-- **The controlled `-iZ` is realized exactly** by two-body exchange. -/
theorem sixRealizes_ctrlMinusIZ : SixRealizes ctrlMinusIZ := by
  obtain ⟨W, hWz, -⟩ := exists_su2_adjAct_frame normSq3_kVec normSq3_uVec dot3_kVec_uVec
  have hconj := conj_su2OfAxis_zero W ez
  obtain ⟨z0, z1, z2⟩ := vec3_apply 0 0 1
  rw [hWz] at hconj
  rw [ez, z0, z1, z2] at hconj
  have hWW : (W : Matrix (ZMod 2) (ZMod 2) ℂ) * (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem W.property.1
  have hWW' : (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem W.property.1
  have key : ctrlMinusIZ = blockGate true (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
      (blockGate true (rotAxis ez thetaStar) * pulseL entL thetaStar) * blockGate true W := by
    rw [rotAxis_mul_pulseL_entL, blockGate_true_eq_ctrlGate, blockGate_true_eq_ctrlGate,
      ctrlGate_mul, ctrlGate_mul, ctrlMinusIZ]
    congr 1
    funext a
    rcases Matrix.zmod_two_cases a with rfl | rfl
    · simp [hWW']
    · simp only [one_ne_zero, ↓reduceIte]
      rw [← hconj, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hWW', Matrix.one_mul, Matrix.mul_assoc, hWW', Matrix.mul_one]
  rw [key]
  have hWinv : ((W⁻¹ : Matrix.specialUnitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) =
      (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := rfl
  refine ((hWinv ▸ sixRealizes_blockGate true W⁻¹).mul ?_).mul (sixRealizes_blockGate true W)
  exact (sixRealizes_blockGate true (rotAxisSU ez normSq3_ez thetaStar)).mul
    (sixRealizes_conjPulse thetaStar)

/-- The phase gate `diag(1, i)`. -/
noncomputable def phaseOneI : Matrix (ZMod 2) (ZMod 2) ℂ :=
  diagonal fun a ↦ if a = 0 then 1 else Complex.I

theorem phaseOneI_mem_unitaryGroup : phaseOneI ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, phaseOneI,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases Matrix.zmod_two_cases i with rfl | rfl <;> simp

/-- **The controlled-`Z`**: `CZ = (diag(1, i) ⊗ 1) · ctrl(-iZ)`. -/
theorem toPair_cz_eq_ctrlMinusIZ :
    toPair (Clifford.cz (0 : Fin 2) 1) = blockGate false phaseOneI * ctrlMinusIZ := by
  rw [toPair_cz_eq_ctrlGate, phaseOneI, blockGate_false_diagonal, ctrlMinusIZ, ctrlGate_mul]
  congr 1
  funext a
  rcases Matrix.zmod_two_cases a with rfl | rfl
  · simp
  · ext b c
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
      rcases Matrix.zmod_two_cases c with rfl | rfl <;>
      apply Complex.ext <;> simp [logicalZ]

theorem sixPhaseRealizes_cz : SixPhaseRealizes (toPair (Clifford.cz (0 : Fin 2) 1)) := by
  rw [toPair_cz_eq_ctrlMinusIZ]
  exact (sixPhaseRealizes_blockGate false phaseOneI_mem_unitaryGroup).mul
    sixRealizes_ctrlMinusIZ.phaseRealizes

end CZ

/-! ### Every two-qubit unitary up to a phase -/

section UpToPhase

theorem sixPhaseRealizes_hadamard (j : Fin 2) :
    SixPhaseRealizes (toPair (Clifford.hadamard j)) := by
  have h : Qubit.hadamard = Complex.I • su2H := by
    rw [su2H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  refine SixPhaseRealizes.of_smul (d := -Complex.I) (by simp) ?_
  refine ⟨1, by simp, ?_⟩
  rw [one_smul]
  fin_cases j
  · change SixRealizes (-Complex.I • toPair (Qubit.onSite 0 Qubit.hadamard))
    rw [toPair_onSite_zero, h, blockGate_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul]
    exact sixRealizes_blockGate false ⟨_, su2H_mem_specialUnitaryGroup⟩
  · change SixRealizes (-Complex.I • toPair (Qubit.onSite 1 Qubit.hadamard))
    rw [toPair_onSite_one, h, blockGate_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul]
    exact sixRealizes_blockGate true ⟨_, su2H_mem_specialUnitaryGroup⟩

theorem sixPhaseRealizes_cnot {a b : Fin 2} (h : a ≠ b) :
    SixPhaseRealizes (toPair (Clifford.cnot a b)) := by
  have hcz : SixPhaseRealizes (toPair (Clifford.cz a b)) := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl h
    · exact sixPhaseRealizes_cz
    · change SixPhaseRealizes (toPair (Clifford.cz (1 : Fin 2) 0))
      rw [← cz_comm]
      exact sixPhaseRealizes_cz
    · exact absurd rfl h
  rw [cnot_eq_hadamard_cz h, toPair_mul, toPair_mul]
  exact ((sixPhaseRealizes_hadamard b).mul hcz).mul (sixPhaseRealizes_hadamard b)

theorem sixPhaseRealizes_onSite (j : Fin 2) {u : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (ZMod 2) ℂ) : SixPhaseRealizes (toPair (Qubit.onSite j u)) := by
  fin_cases j
  · exact (toPair_onSite_zero u).symm ▸ sixPhaseRealizes_blockGate false hu
  · exact (toPair_onSite_one u).symm ▸ sixPhaseRealizes_blockGate true hu

/-- Every two-qubit unitary on the register `Fin 2 → F2` is realized up to a global phase, through
the exact `CNOT + U(2)` decomposition `Universality.twoQubit_mem_cnotSingleSubgroup`. -/
theorem sixPhaseRealizes_toPair (U : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) :
    SixPhaseRealizes (toPair U) := by
  have hU := twoQubit_mem_cnotSingleSubgroup U
  rw [cnotSingleSubgroup] at hU
  refine Subgroup.closure_induction''
    (p := fun (x : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) _ ↦
      SixPhaseRealizes (toPair (x : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ)))
      ?_ ?_ ?_ ?_ hU
  · rintro x (⟨j, u, rfl⟩ | hx)
    · exact sixPhaseRealizes_onSite j u.property
    · rcases hx with rfl | rfl
      · exact sixPhaseRealizes_cnot (by decide)
      · exact sixPhaseRealizes_cnot (by decide)
  · rintro x (⟨j, u, rfl⟩ | hx)
    · rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
      change SixPhaseRealizes (toPair (Qubit.onSite j u.val)ᴴ)
      rw [Qubit.onSite_conjTranspose]
      exact sixPhaseRealizes_onSite j (u⁻¹).property
    · rcases hx with rfl | rfl
      · rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
        change SixPhaseRealizes (toPair (Clifford.cnot (0 : Fin 2) 1)ᴴ)
        rw [cnot_conjTranspose (by decide)]
        exact sixPhaseRealizes_cnot (by decide)
      · rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
        change SixPhaseRealizes (toPair (Clifford.cnot (1 : Fin 2) 0)ᴴ)
        rw [cnot_conjTranspose (by decide)]
        exact sixPhaseRealizes_cnot (by decide)
  · rw [Matrix.UnitaryGroup.one_val, toPair_one]
    exact sixRealizes_one.phaseRealizes
  · intro x y _ _ hx hy
    rw [Matrix.UnitaryGroup.mul_val, toPair_mul]
    exact hx.mul hy

/-- **Every encoded two-qubit unitary is realized up to a global phase.** -/
theorem sixPhaseRealizes_unitary (U : Matrix.unitaryGroup Pair ℂ) :
    SixPhaseRealizes (U : Matrix Pair Pair ℂ) := by
  set U' : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
    (U : Matrix Pair Pair ℂ).submatrix pairEquiv pairEquiv
  have hU' : U' ∈ Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp U.property, Matrix.submatrix_one_equiv]
  have h := sixPhaseRealizes_toPair ⟨U', hU'⟩
  have he : toPair U' = U := by
    simp [toPair, U', Matrix.submatrix_submatrix]
  rwa [he] at h

end UpToPhase

/-! ### Determinant one, and exact realization of `SU(4)` -/

section Exact

theorem det_ctrlGate (k : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (ctrlGate k).det = (k 0).det * (k 1).det := by
  have h : ctrlGate k = (blockDiagonal k).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [ctrlGate, blockDiagonal_apply]
  rw [h, det_submatrix_equiv_self, det_blockDiagonal]
  exact Fin.prod_univ_two (fun a ↦ (k a).det)

theorem det_blockGate (b : Bool) (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (blockGate b M).det = M.det ^ 2 := by
  cases b <;> simp [blockGate, det_kronecker, ZMod.card]

theorem det_su2OfAxis_one {c x y z : ℝ} (h : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (su2OfAxis c x y z).det = 1 := by
  rw [su2OfAxis_det, h, Complex.ofReal_one]

theorem det_pulseL_neg_logicalZ (θ : ℝ) : (pulseL (-logicalZ) θ).det = 1 := by
  rw [pulseL_neg_logicalZ]
  exact det_su2OfAxis_one (by linear_combination Real.cos_sq_add_sin_sq θ)

theorem det_pulseL_nGate (θ : ℝ) : (pulseL nGate θ).det = 1 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pulseL_nGate]
  exact det_su2OfAxis_one (by
    linear_combination Real.cos_sq_add_sin_sq θ + Real.sin θ ^ 2 / 4 * h3)

theorem det_pulseL_mGate (θ : ℝ) : (pulseL mGate θ).det = 1 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pulseL_mGate]
  exact det_su2OfAxis_one (by
    linear_combination Real.cos_sq_add_sin_sq θ + Real.sin θ ^ 2 / 4 * h3)

theorem det_pulseL_entL (θ : ℝ) : (pulseL entL θ).det = 1 := by
  rw [entL, pulseL_ctrlGate, det_ctrlGate]
  simp only [one_ne_zero, ↓reduceIte]
  rw [det_pulseL_neg_logicalZ, det_pulseL_mGate, one_mul]

/-- **Every product of the code-preserving pulses acts on the code with determinant one.** -/
theorem exists_det_one_of_mem_closure {W : Matrix Six Six ℂ}
    (hW : W ∈ Submonoid.closure codePulses) :
    ∃ M : Matrix Pair Pair ℂ, W * sixEncoder = sixEncoder * M ∧ M.det = 1 := by
  induction hW using Submonoid.closure_induction with
  | mem W hW =>
    obtain ⟨θ, ⟨b, rfl | rfl⟩ | rfl⟩ := hW
    · refine ⟨_, exchangeGate_mul_sixEncoder (permOp_firstSwap_mul_sixEncoder b) θ, ?_⟩
      rw [pulseL_blockGate, det_blockGate, det_pulseL_neg_logicalZ, one_pow]
    · refine ⟨_, exchangeGate_mul_sixEncoder (permOp_secondSwap_mul_sixEncoder b) θ, ?_⟩
      rw [pulseL_blockGate, det_blockGate, det_pulseL_nGate, one_pow]
    · exact ⟨_, conjPulse_mul_sixEncoder θ, det_pulseL_entL θ⟩
  | one => exact ⟨1, by rw [Matrix.one_mul, Matrix.mul_one], det_one⟩
  | mul W W' _ _ hW hW' =>
    obtain ⟨M, hM, hdM⟩ := hW
    obtain ⟨M', hM', hdM'⟩ := hW'
    exact ⟨M * M', mul_intertwine hM hM', by rw [det_mul, hdM, hdM', one_mul]⟩

/-- The logical action of an operator preserving the code is unique. -/
theorem logical_unique {W : Matrix Six Six ℂ} {M M' : Matrix Pair Pair ℂ}
    (h : W * sixEncoder = sixEncoder * M) (h' : W * sixEncoder = sixEncoder * M') : M = M' := by
  have := congrArg (sixEncoderᴴ * ·) (h.symm.trans h')
  simpa only [← Matrix.mul_assoc, sixEncoder_isometry, Matrix.one_mul] using this

/-- **Every realized logical gate has determinant one.** -/
theorem SixRealizes.det_eq_one {M : Matrix Pair Pair ℂ} (h : SixRealizes M) : M.det = 1 := by
  obtain ⟨W, hW, hWM⟩ := h
  obtain ⟨M', hM', hdet⟩ := exists_det_one_of_mem_closure hW
  rwa [logical_unique hWM hM']

theorem ctrlGate_smul_one (c : ℂ) : ctrlGate (fun _ ↦ c • 1) = c • 1 := by
  ext ⟨a, b⟩ ⟨d, e⟩
  by_cases h : a = d
  · subst h
    simp [ctrlGate, Matrix.one_apply]
  · simp [ctrlGate, Matrix.one_apply, h]

theorem ctrlMinusIZ_mul_self :
    ctrlMinusIZ * ctrlMinusIZ = ctrlGate fun a ↦ (if a = 0 then 1 else -1 : ℂ) • 1 := by
  rw [ctrlMinusIZ, ctrlGate_mul]
  congr 1
  funext a
  rcases Matrix.zmod_two_cases a with rfl | rfl
  · simp
  · simp only [one_ne_zero, ↓reduceIte]
    rw [su2OfAxis_mul, neg_one_smul, ← su2OfAxis_one]
    ext b c
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
      rcases Matrix.zmod_two_cases c with rfl | rfl <;>
      apply Complex.ext <;> simp

/-- `-1 ∈ SU(2)`. -/
theorem neg_one_mem_specialUnitaryGroup :
    (-1 : Matrix (ZMod 2) (ZMod 2) ℂ) ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ := by
  have h := I_smul_mem_specialUnitaryGroup (M := Complex.I • (1 : Matrix (ZMod 2) (ZMod 2) ℂ))
    (smul_mem_unitaryGroup (by simp) (one_mem _)) (by simp [ZMod.card])
  rwa [smul_smul, Complex.I_mul_I, neg_one_smul] at h

theorem sixRealizes_neg_one : SixRealizes ((-1 : ℂ) • 1) := by
  have h := sixRealizes_blockGate false ⟨_, neg_one_mem_specialUnitaryGroup⟩
  convert h using 1
  change _ = blockGate false (-1)
  rw [show (-1 : Matrix (ZMod 2) (ZMod 2) ℂ) = (-1 : ℂ) • 1 by simp, blockGate_smul,
    blockGate_one]

theorem sixRealizes_I : SixRealizes (Complex.I • 1) := by
  have hZ := sixRealizes_blockGate false ⟨_, I_smul_mem_specialUnitaryGroup
    logicalZ_mem_unitaryGroup det_logicalZ⟩
  have h := hZ.mul (sixRealizes_ctrlMinusIZ.mul sixRealizes_ctrlMinusIZ)
  convert h using 1
  rw [ctrlMinusIZ_mul_self]
  change Complex.I • 1 = blockGate false (Complex.I • logicalZ) * _
  rw [blockGate_smul, logicalZ, blockGate_false_diagonal, Matrix.smul_mul, ctrlGate_mul,
    ← ctrlGate_one]
  congr 2
  funext a
  rcases Matrix.zmod_two_cases a with rfl | rfl <;> simp

/-- The fourth roots of unity. -/
theorem eq_of_pow_four_eq_one {c : ℂ} (h : c ^ 4 = 1) :
    c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
  have hf : (c - 1) * ((c + 1) * ((c - Complex.I) * (c + Complex.I))) = 0 := by
    linear_combination h - (c ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.mp hf with h1 | hf
  · exact Or.inl (sub_eq_zero.mp h1)
  rcases mul_eq_zero.mp hf with h2 | hf
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
  rcases mul_eq_zero.mp hf with h3 | h4
  · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))

theorem sixRealizes_root {c : ℂ} (h : c ^ 4 = 1) : SixRealizes (c • 1) := by
  rcases eq_of_pow_four_eq_one h with rfl | rfl | rfl | rfl
  · rw [one_smul]
    exact sixRealizes_one
  · exact sixRealizes_neg_one
  · exact sixRealizes_I
  · have := sixRealizes_neg_one.mul sixRealizes_I
    rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_one_mul] at this

/-- **Every encoded gate of `SU(4)` is realized exactly**: no phase is left over. -/
theorem sixRealizes_specialUnitary (U : Matrix.specialUnitaryGroup Pair ℂ) :
    SixRealizes (U : Matrix Pair Pair ℂ) := by
  obtain ⟨c, hc, h⟩ := sixPhaseRealizes_unitary ⟨U, U.property.1⟩
  have hdet := h.det_eq_one
  have hU : (U : Matrix Pair Pair ℂ).det = 1 := U.property.2
  have hcard : Fintype.card Pair = 4 := by simp [ZMod.card]
  rw [det_smul, hU, mul_one, hcard] at hdet
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  have hinv : c⁻¹ ^ 4 = 1 := by rw [inv_pow, hdet, inv_one]
  have := (sixRealizes_root hinv).mul h
  rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this

end Exact

/-! ### Main theorems -/

section Main

/-- **Encoded universality from two-body exchange alone.** For every encoded two-qubit gate
`U ∈ SU(4)` there is a finite product `W` of two-body exchange pulses `e^{-iθ SWAP_{jk}}` on the six
physical qubits with `W V = V U`: `W` preserves the code and acts on it exactly as `U`. -/
theorem exists_twoBody_of_specialUnitary (U : Matrix.specialUnitaryGroup Pair ℂ) :
    ∃ W ∈ Submonoid.closure twoBodyPulses,
      W * sixEncoder = sixEncoder * (U : Matrix Pair Pair ℂ) := by
  obtain ⟨W, hW, h⟩ := sixRealizes_specialUnitary U
  exact ⟨W, closure_codePulses_le hW, h⟩

/-- **Every encoded two-qubit unitary up to a global phase** from two-body exchange alone. -/
theorem exists_twoBody_of_unitary (U : Matrix.unitaryGroup Pair ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ W ∈ Submonoid.closure twoBodyPulses,
      W * sixEncoder = sixEncoder * (c • (U : Matrix Pair Pair ℂ)) := by
  obtain ⟨c, hc, W, hW, h⟩ := sixPhaseRealizes_unitary U
  exact ⟨c, hc, W, closure_codePulses_le hW, h⟩

/-- **Exactly the gates of determinant one**: a unitary encoded gate is realized by the
code-preserving exchange sequences iff its determinant is `1`. -/
theorem sixRealizes_iff_det {U : Matrix Pair Pair ℂ} (hU : U ∈ Matrix.unitaryGroup Pair ℂ) :
    SixRealizes U ↔ U.det = 1 :=
  ⟨SixRealizes.det_eq_one, fun h ↦ sixRealizes_specialUnitary ⟨U, hU, h⟩⟩

/-- In particular the encoded controlled-`Z`, of determinant `-1`, is realized only up to a phase
(`sixPhaseRealizes_cz`), never exactly. -/
theorem not_sixRealizes_cz : ¬ SixRealizes (toPair (Clifford.cz (0 : Fin 2) 1)) := by
  intro h
  have hd := h.det_eq_one
  rw [toPair_cz_eq_ctrlGate, det_ctrlGate] at hd
  simp only [one_ne_zero, ↓reduceIte, det_one, one_mul] at hd
  rw [det_logicalZ] at hd
  norm_num at hd

end Main

end ExchangeOnly
