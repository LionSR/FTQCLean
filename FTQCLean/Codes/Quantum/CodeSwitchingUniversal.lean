/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CodeSwitching
import FTQCLean.Codes.Quantum.DistillationHilbert
import FTQCLean.FT.SolovayKitaev

/-!
# A universal encoded gate set on the `[[15, 1, 3]]` code by code switching

The `[[15, 1, 3]]` quantum Reed-Muller code `QRM15` has a transversal `T` gate
(`QRM15.transversalT_mul_encoder`: `T^{⊗ 15} E = E T†`) but no transversal Hadamard. Switching to
the self-dual code `QRM15Switch.faceCode`, applying `H^{⊗ 15}` there and switching back gives
the operator `QRM15Switch.hadamardSwitch`. On the code space it is the logical Hadamard up to the
factor `1/8`, the amplitude of the branch in which all six gauge outcomes are `+1`; the other
branches give the same logical gate after the gauge corrections
(`QRM15Switch.branch_mulVec`, `QRM15Switch.branch_swap_mulVec`).

We show `hadamardSwitch E = α E H` with `|α| = 1/8` (`QRM15Switch.hadamardSwitch_mul_encoder`).
Every letter of the Clifford + T gate set `{H, H†, T, T†}` is thus implemented on the code, up to
a global phase, by one of `8 · hadamardSwitch`, `T^{⊗ 15}` and `(T^{⊗ 15})†`
(`QRM15Switch.physWord`). With the Solovay–Kitaev theorem
(`SolovayKitaev.solovayKitaev_cliffordT_unitary`) every single-qubit unitary is implemented on
the encoded qubit within `ε`, up to a global phase, by `O(log^κ (1/ε))` of these operations
(`QRM15Switch.encoded_universal`).

Source: H. Anderson, E. T. Campbell and D. E. Browne, *Fault-tolerant conversion between the
Steane and Reed-Muller quantum codes*, Phys. Rev. Lett. 113, 080501 (2014); F. Butt, S. Heußen,
M. Rispler and M. Müller, PRX Quantum 5, 020345 (2024).

## Main statements

* `QRM15Switch.eq_encoder_mulVec`: every vector of the code space is encoded.
* `QRM15Switch.hadamardSwitch_mul_encoder`: the switched Hadamard is the logical Hadamard.
* `QRM15Switch.hadamardBranch_mul_encoder`, `QRM15Switch.sum_hadamardBranch_kraus`: every
  branch of the switch gives the same logical gate, and the branches form a complete Kraus
  family.
* `QRM15Switch.physWord`: words over Clifford + T are implemented on the code.
* `QRM15Switch.encoded_universal`: the encoded gate set is universal.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QRM15Switch

open QRM15 DistillationHilbert SolovayKitaev Universality

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- **The code space of `QRM15` is the image of the encoder**: a code vector `w` is
`E (4 w(0), 4 w(1))`, its amplitudes at `0` and at `1 = 1^{⊗ 15}` fix it. -/
theorem eq_encoder_mulVec {w : (Q15 → F2) → ℂ} (hw : w ∈ QRM15.toStabCode.codeSpace) :
    w = encoder *ᵥ fun a => 4 * w (a • 1) := by
  rw [encoder_mulVec, logicalKet_zero, logicalKet_one]
  funext y
  simp only [zero_smul, one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState,
    sub_zero]
  have h1 : ∀ x : Q15 → F2, x ∈ QRM15.C_X → x - 1 ∈ QRM15.C_X → False := fun x hx hx1 =>
    one_notMem_C_X (by simpa using QRM15.C_X.sub_mem hx hx1)
  by_cases hy : y ∈ QRM15.C_Z.dual
  · rw [dual_C_Z_eq_puncturedReedMuller_one, mem_puncturedReedMuller_iff_mem_even_or_one_add] at hy
    rcases hy with hy | ⟨x, hx, rfl⟩
    · have hy' : y ∈ QRM15.C_X := hy
      have hw0 := QRM15.apply_add_of_mem_codeSpace hw hy' 0
      rw [zero_add] at hw0
      simp only [sub_zero, hy', ↓reduceIte, show y - 1 ∉ QRM15.C_X from h1 y hy', hw0]
      ring
    · have hx' : x ∈ QRM15.C_X := hx
      have hnot : (1 + x : Q15 → F2) ∉ QRM15.C_X := fun h => h1 _ h (by simpa using hx')
      have hx1 : (1 + x : Q15 → F2) - 1 ∈ QRM15.C_X := by simpa using hx'
      simp only [sub_zero, hnot, hx1, ↓reduceIte, QRM15.apply_add_of_mem_codeSpace hw hx' 1]
      ring
  · have hC := QRM15.orth
    have hn0 : y ∉ QRM15.C_X := fun h => hy (hC h)
    have hn1 : y - 1 ∉ QRM15.C_X := fun h => hy (by
      simpa using QRM15.C_Z.dual.add_mem (hC h) one_mem_dual_C_Z)
    simp only [sub_zero, hn0, hn1, ↓reduceIte, QRM15.apply_eq_zero_of_mem_codeSpace hw hy]
    ring

theorem toMatrix_ofZ_one_mulVec_logicalKet_zero :
    Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ logicalKet 0 = logicalKet 0 := by
  rw [toMatrix_ofZ_one_mulVec_logicalKet]
  simp [show (0 : F2).val = 0 from rfl]

theorem toMatrix_ofZ_one_mulVec_logicalKet_one :
    Pauli.toMatrix (Pauli.ofZ 1 : Pauli Q15) *ᵥ logicalKet 1 = -logicalKet 1 := by
  rw [toMatrix_ofZ_one_mulVec_logicalKet]
  simp [show (1 : F2).val = 1 from rfl]

/-- **The switched Hadamard is the logical Hadamard**: `hadamardSwitch E = α E H` with
`|α| = 1/8`. -/
theorem hadamardSwitch_mul_encoder :
    ∃ α : ℂ, ‖α‖ = 1 / 8 ∧ hadamardSwitch * encoder = encoder * (α • Qubit.hadamard) := by
  set w := hadamardSwitch *ᵥ logicalKet 0 with hw_def
  have hw : w ∈ QRM15.toStabCode.codeSpace :=
    hadamardSwitch_mulVec_mem (logicalKet_mem_codeSpace 0)
  -- `w` is invariant under `X̄`, so its amplitudes at `0` and `1` agree
  have hX : Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ w = w := by
    rw [hw_def, ← hadamardSwitch_logicalZ, toMatrix_ofZ_one_mulVec_logicalKet_zero]
  have hw10 : w 1 = w 0 := by
    have h := congrFun hX 0
    rwa [Pauli.toMatrix_ofX_mulVec_apply, zero_add] at h
  set β : ℂ := 4 * w 0 with hβ
  have hw' : w = β • logicalKet 0 + β • logicalKet 1 := by
    have h := eq_encoder_mulVec hw
    rw [encoder_mulVec, zero_smul, one_smul, hw10] at h
    exact h
  -- the image of `|1̄⟩ = X̄ |0̄⟩`
  have hw1 : hadamardSwitch *ᵥ logicalKet 1 = β • logicalKet 0 - β • logicalKet 1 := by
    have h := toMatrix_ofX_one_mulVec_logicalKet 0
    rw [zero_add] at h
    calc hadamardSwitch *ᵥ logicalKet 1
        = hadamardSwitch *ᵥ (Pauli.toMatrix (Pauli.ofX 1 : Pauli Q15) *ᵥ logicalKet 0) := by
          rw [h]
      _ = β • logicalKet 0 - β • logicalKet 1 := by
          rw [hadamardSwitch_logicalX, ← hw_def, hw', mulVec_add, mulVec_smul, mulVec_smul,
            toMatrix_ofZ_one_mulVec_logicalKet_zero, toMatrix_ofZ_one_mulVec_logicalKet_one,
            smul_neg, sub_eq_add_neg]
  -- the norm
  have hnorm : star w ⬝ᵥ w = 1 / 64 := by
    rw [hw_def, star_hadamardSwitch_dotProduct (logicalKet_mem_codeSpace 0),
      star_logicalKet_dotProduct]
    simp
  have hβn : (‖β‖ : ℂ) ^ 2 * 2 = 1 / 64 := by
    rw [← hnorm, hw', star_add, star_smul, star_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [star_logicalKet_dotProduct, smul_eq_mul]
    simp only [show (0 : F2) ≠ 1 from by decide, show (1 : F2) ≠ 0 from by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.star_def, Complex.conj_mul']
    ring
  have hβr : ‖β‖ ^ 2 = 1 / 128 := by
    have h : ((‖β‖ ^ 2 : ℝ) : ℂ) = ((1 / 128 : ℝ) : ℂ) := by
      push_cast
      linear_combination hβn / 2
    exact_mod_cast h
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ) * β, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs : (Real.sqrt 2 * ‖β‖) ^ 2 = (1 / 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hβr]
      norm_num
    exact (sq_eq_sq₀ (by positivity) (by norm_num)).1 hs
  · have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    ext y a
    rw [mul_encoder_apply]
    simp only [Matrix.mul_apply, encoder, Matrix.of_apply, Matrix.smul_apply, Qubit.hadamard,
      smul_eq_mul, F2.sum_eq]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [← hw_def, hw']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
      field_simp
      ring
    · rw [hw1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
      field_simp
      ring

/-! ### Words over Clifford + T -/

/-- The operations on the code: the switched Hadamard `8 · hadamardSwitch` (normalized on the
code space), transversal `T` and its adjoint. -/
noncomputable def physGates : Set (Matrix (Q15 → F2) (Q15 → F2) ℂ) :=
  {(8 : ℂ) • hadamardSwitch, Clifford.transversalT Q15, (Clifford.transversalT Q15)ᴴ}

theorem hadamard_conjTranspose : (Qubit.hadamard)ᴴ = Qubit.hadamard := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Qubit.hadamard, Matrix.conjTranspose_apply, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl]

/-- Every letter of Clifford + T is implemented on the code by an operation of `physGates`, up
to a global phase. -/
theorem exists_physGate (g : SU[F2]) (hg : g ∈ cliffordTGateSet) :
    ∃ P ∈ physGates, ∃ μ : ℂ, ‖μ‖ = 1 ∧
      P * encoder = μ • (encoder * (g : Matrix F2 F2 ℂ)) := by
  obtain ⟨α, hα, hH⟩ := hadamardSwitch_mul_encoder
  have h8 : (8 : ℂ) • hadamardSwitch * encoder = (8 * α) • (encoder * Qubit.hadamard) := by
    rw [Matrix.smul_mul, hH, Matrix.mul_smul, smul_smul]
  simp only [cliffordTGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · refine ⟨_, Or.inl rfl, 8 * α * Complex.I, ?_, ?_⟩
    · rw [norm_mul, norm_mul, hα, Complex.norm_I]
      norm_num
    · rw [h8]
      change _ = _ • (encoder * ((-Complex.I) • Qubit.hadamard))
      rw [Matrix.mul_smul, smul_smul, mul_assoc, mul_neg, Complex.I_mul_I,
        neg_neg, mul_one]
  · refine ⟨_, Or.inl rfl, -(8 * α * Complex.I), ?_, ?_⟩
    · rw [norm_neg, norm_mul, norm_mul, hα, Complex.norm_I]
      norm_num
    · rw [h8, Matrix.specialUnitaryGroup.coe_inv]
      change _ = _ • (encoder * star ((-Complex.I) • Qubit.hadamard))
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hadamard_conjTranspose,
        Matrix.mul_smul, smul_smul, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg, neg_mul, mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
  · refine ⟨_, Or.inr (Or.inr rfl), 1, norm_one, ?_⟩
    rw [one_smul, conjTranspose_transversalT_mul_encoder]
    rfl
  · refine ⟨_, Or.inr (Or.inl rfl), 1, norm_one, ?_⟩
    rw [one_smul, transversalT_mul_encoder, Matrix.specialUnitaryGroup.coe_inv]
    change _ = encoder * star (Qubit.rot (Real.pi / 8))
    rw [Matrix.star_eq_conjTranspose, rot_conjTranspose]

/-- **Words over Clifford + T are implemented on the code**: for every word `l` over
`{H, H†, T, T†}` there is a word `Ps` of the same length over `physGates` with
`Ps.prod E = μ E l.prod`, `|μ| = 1`. -/
theorem physWord {l : List SU[F2]} (hl : IsWord cliffordTGateSet l) :
    ∃ Ps : List (Matrix (Q15 → F2) (Q15 → F2) ℂ), (∀ P ∈ Ps, P ∈ physGates) ∧
      Ps.length = l.length ∧ ∃ μ : ℂ, ‖μ‖ = 1 ∧
        Ps.prod * encoder = μ • (encoder * ((l.prod : SU[F2]) : Matrix F2 F2 ℂ)) := by
  induction l with
  | nil => exact ⟨[], by simp, rfl, 1, norm_one, by simp⟩
  | cons g t ih =>
    obtain ⟨P, hP, μ₁, hμ₁, hP'⟩ := exists_physGate g (hl g (List.mem_cons_self ..))
    obtain ⟨Ps, hPs, hlen, μ₂, hμ₂, hPs'⟩ := ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
    refine ⟨P :: Ps, ?_, by simp [hlen], μ₂ * μ₁, by rw [norm_mul, hμ₁, hμ₂, one_mul], ?_⟩
    · intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hP
      · exact hPs Q hQ
    · rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc, hPs', Matrix.mul_smul,
        ← Matrix.mul_assoc, hP', Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      rfl

/-- The encoder is an isometry, of operator norm one. -/
theorem norm_encoder : ‖encoder‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self encoder
  rw [← decoder, decoder_mul_encoder, norm_one] at h
  nlinarith [norm_nonneg encoder]

/-- **The encoded gate set is universal** (Anderson–Campbell–Browne; Gottesman, Section 15.1):
there is a constant `K` such that every single-qubit unitary `U` is implemented on the encoded
qubit of `QRM15` within `ε ∈ (0, 1/2]`, up to a global phase, by a word of length at most
`K log^κ (1/ε)` in the switched Hadamard and transversal `T^{±1}`. -/
theorem encoded_universal :
    ∃ K : ℝ, ∀ (U : Matrix.unitaryGroup F2 ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ (Ps : List (Matrix (Q15 → F2) (Q15 → F2) ℂ)) (μ : ℂ), (∀ P ∈ Ps, P ∈ physGates) ∧
        ‖μ‖ = 1 ∧ ‖Ps.prod * encoder - μ • (encoder * (U : Matrix F2 F2 ℂ))‖ < ε ∧
        (Ps.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponent := by
  obtain ⟨K, hK⟩ := solovayKitaev_cliffordT_unitary
  refine ⟨K, fun U ε hε hε2 => ?_⟩
  obtain ⟨μ₀, l, hμ₀, hl, hdist, hlen⟩ := hK U ε hε hε2
  obtain ⟨Ps, hPs, hPlen, μ₁, hμ₁, hP⟩ := physWord hl
  have hμ₀0 : μ₀ ≠ 0 := fun h => by simp [h] at hμ₀
  refine ⟨Ps, μ₁ * μ₀⁻¹, hPs, by rw [norm_mul, norm_inv, hμ₀, hμ₁, inv_one, one_mul], ?_,
    by rw [hPlen]; exact hlen⟩
  have heq : Ps.prod * encoder - (μ₁ * μ₀⁻¹) • (encoder * (U : Matrix F2 F2 ℂ)) =
      (μ₁ * μ₀⁻¹) •
        (encoder * (μ₀ • ((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - (U : Matrix F2 F2 ℂ))) := by
    rw [hP, Matrix.mul_sub, smul_sub, Matrix.mul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hμ₀0,
      mul_one]
  rw [heq, norm_smul, norm_mul, norm_inv, hμ₀, hμ₁, inv_one, one_mul, one_mul]
  calc ‖encoder * (μ₀ • ((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - (U : Matrix F2 F2 ℂ))‖
      ≤ ‖encoder‖ * ‖μ₀ • ((l.prod : SU[F2]) : Matrix F2 F2 ℂ) - (U : Matrix F2 F2 ℂ)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ < ε := by rw [norm_encoder, one_mul]; exact hdist

/-! ### All branches of the switched Hadamard -/

theorem hadamard_conjTranspose_mul : (Qubit.hadamard)ᴴ * Qubit.hadamard = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.1 su2H_mem_specialUnitaryGroup).1
  have hc : star (-Complex.I) * -Complex.I = 1 := by simp
  rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, su2H, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul] at h

/-- The switched Hadamard in the branch with the outcomes `s` of the three `X`-gauges and `s'` of
the three `Z`-gauges, each outcome `-1` followed by its gauge correction. -/
noncomputable def hadamardBranch (s s' : List Bool) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  GaugeFixing.branch ((CSSCode.gaugeMats gaugeVecs).map Prod.swap) s' *
    Clifford.transversalH Q15 * GaugeFixing.branch (CSSCode.gaugeMats gaugeVecs) s

/-- **Every branch implements the same logical gate**: whatever the six gauge outcomes, the
corrected branch acts on the code space as `hadamardSwitch`. -/
theorem hadamardBranch_mul_encoder {s s' : List Bool} (hs : s.length = 3) (hs' : s'.length = 3) :
    hadamardBranch s s' * encoder = hadamardSwitch * encoder := by
  ext y a
  rw [mul_encoder_apply, mul_encoder_apply, hadamardBranch, hadamardSwitch, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    branch_mulVec (logicalKet_mem_codeSpace a) s hs,
    branch_swap_mulVec (transversalH_mulVec_mem (switch_mulVec_mem (logicalKet_mem_codeSpace a)))
      s' hs']

/-- **The switching protocol is the logical Hadamard channel**: the `64` branches of the
switched Hadamard restricted to the code space are the Kraus operators `α_b E H`, each of weight
`1/64`, and they form a complete Kraus family on the encoded qubit. -/
theorem sum_hadamardBranch_kraus :
    ∑ s : Fin 3 → Bool, ∑ s' : Fin 3 → Bool,
      (hadamardBranch (List.ofFn s) (List.ofFn s') * encoder)ᴴ *
        (hadamardBranch (List.ofFn s) (List.ofFn s') * encoder) = 1 := by
  obtain ⟨α, hα, hH⟩ := hadamardSwitch_mul_encoder
  have hterm : ∀ s s' : Fin 3 → Bool,
      (hadamardBranch (List.ofFn s) (List.ofFn s') * encoder)ᴴ *
        (hadamardBranch (List.ofFn s) (List.ofFn s') * encoder) = (1 / 64 : ℂ) • 1 := by
    intro s s'
    rw [hadamardBranch_mul_encoder List.length_ofFn List.length_ofFn, hH, Matrix.mul_smul,
      conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc encoderᴴ, ← decoder, decoder_mul_encoder,
      Matrix.one_mul, hadamard_conjTranspose_mul, Complex.star_def, Complex.conj_mul', hα]
    norm_num
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => hterm s s']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin]
  simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

end QRM15Switch
