/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalInstances
import FTQCLean.FT.MagicM

/-!
# Transversal `V` on CSS codes with doubly even `X`-stabilizers

The notes prepare the encoded magic state `|M_L⟩` by measuring the logical operator
`V_L`, where `V = e^{−iπ/4} S X`, and claim that on a code with transversal `S` gates,
"`V_L` can be implemented transversally as `V_L = V_1 ⊗ V_2 ⊗ ⋯ ⊗ V_n`".

We compute the action of every transversal off-diagonal one-qubit gate
`W = α|0⟩⟨1| + αc|1⟩⟨0|` with `c⁴ = 1` on a CSS code whose `X`-stabilizers all have weight
divisible by `4`, in the logical basis `|0_L⟩ = |C_X⟩`, `|1_L⟩ = X^{⊗n}|0_L⟩ = |1 + C_X⟩`:
`W^{⊗n}` acts as the logical operator `αⁿ|0_L⟩⟨1_L| + αⁿcⁿ|1_L⟩⟨0_L|`. For `V` (`α = ω̄`,
`c = i`, `ω = e^{iπ/4}`) this is `ω̄ⁿ|0_L⟩⟨1_L| + ωⁿ|1_L⟩⟨0_L|`, which is `V_L` exactly when
`n ≡ 1 (mod 8)` and the conjugate `V̄_L = e^{iπ/4} S_L† X_L = X_L V_L X_L` when `n ≡ 7 (mod 8)`.

**Local fix (transversal `V` on the Steane code).** On the Steane `[[7, 1, 3]]` code, where the
notes themselves find that transversal `S` is the logical `S†`, the transversal `V^{⊗7}` is not
`V_L` but `V̄_L = ω|0_L⟩⟨1_L| + ω̄|1_L⟩⟨0_L|`, whose `+1` eigenvector is the conjugate magic
state `|0_L⟩ + e^{−iπ/4}|1_L⟩`. The logical `V_L` is implemented by the transversal conjugate
gate `V̄^{⊗7} = (e^{iπ/4} S† X)^{⊗7}` (`FT.Magic.steane_transversal_vBarGate`). Since `V` is
Hermitian, `(V†)^{⊗7} = V^{⊗7}` does not help. The phase conventions are those of the notes:
`|1_L⟩ = X^{⊗7}|0_L⟩`, `X_L = X^{⊗7}`, `Z_L = Z^{⊗7}`. Recorded in
`docs/paper-gaps/trivedi_transversal_v.tex`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.3 (the magic state `|M⟩`, the
operator `V` and the sentence on transversal `V_L`), with §2.1 (transversal phase gate on the
`[[7, 1, 3]]` code).

## Main definitions

* `FT.Magic.offDiag α c`: the one-qubit gate `α|0⟩⟨1| + αc|1⟩⟨0|`.
* `FT.Magic.vBarGate`: `V̄ = e^{iπ/4} S† X`, the complex conjugate of `V`.
* `CSSCode.encodeOne C ψ`: the encoding `ψ₀|0_L⟩ + ψ₁|1_L⟩` with `|a_L⟩ = |a·1 + C_X⟩`.

## Main statements

* `FT.Magic.piKronecker_offDiag_mulVec_apply`: `W^{⊗n}` on a vector.
* `FT.Magic.piKronecker_offDiag_mulVec_cosetState`: `W^{⊗n}` on coset states of constant weight
  modulo `4`.
* `FT.Magic.transversal_offDiag_encodeOne`: on doubly even `C_X`, `W^{⊗n}` acts as the logical
  `offDiag (αⁿ) (cⁿ)`.
* `FT.Magic.transversal_vGate_encodeOne_of_mod_eight_eq_one`,
  `FT.Magic.transversal_vGate_encodeOne_of_mod_eight_eq_seven`: `V^{⊗n}` acts as `V_L` for
  `n ≡ 1 (mod 8)` and as `V̄_L` for `n ≡ 7 (mod 8)`.
* `FT.Magic.steane_transversal_vGate`, `FT.Magic.steane_transversal_vBarGate`: on the Steane
  code, `V^{⊗7}` is `V̄_L` and `V̄^{⊗7}` is `V_L`.
-/

open Matrix

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The encoding of a one-qubit state `ψ` into a CSS code as `ψ₀|0_L⟩ + ψ₁|1_L⟩`, with the
logical basis `|0_L⟩ = |C_X⟩` and `|1_L⟩ = |1 + C_X⟩ = X^{⊗n}|0_L⟩` (Trivedi, NAT3045 (2026),
Part 3, §2.1, logical basis of the `[[7, 1, 3]]` code with `X_L = X^{⊗7}`). -/
noncomputable def encodeOne (C : CSSCode ι) (ψ : F2 → ℂ) : (ι → F2) → ℂ :=
  ψ 0 • C.cosetState 0 + ψ 1 • C.cosetState 1

/-- The logical basis state `|1_L⟩` is `X^{⊗n}|0_L⟩` (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
theorem toMatrix_ofX_one_mulVec_cosetState_zero (C : CSSCode ι) :
    Pauli.toMatrix (Pauli.ofX 1) *ᵥ C.cosetState 0 = C.cosetState 1 := by
  rw [toMatrix_ofX_mulVec_cosetState, zero_add]

end CSSCode

namespace FT

namespace Magic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Off-diagonal one-qubit gates -/

/-- The off-diagonal one-qubit gate `α|0⟩⟨1| + αc|1⟩⟨0|` (Trivedi, NAT3045 (2026), Part 3,
§2.3: `V` is of this form). -/
noncomputable def offDiag (α c : ℂ) : Matrix F2 F2 ℂ :=
  Matrix.single 0 1 α + Matrix.single 1 0 (α * c)

theorem offDiag_apply (α c : ℂ) (a b : F2) :
    offDiag α c a b = if b = a + 1 then α * c ^ a.val else 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [offDiag, show (1 + 1 : F2) = 0 from rfl, show (0 : F2) ≠ 1 by decide,
      show (1 : F2).val = 1 from rfl]

private theorem omega_mul_omega' : omega * omega = Complex.I := by
  rw [omega, ← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  ring

private theorem omegaBar_mul_omega' : omegaBar * omega = 1 := by
  rw [omega, omegaBar, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

private theorem omegaBar_mul_I : omegaBar * Complex.I = omega := by
  rw [← omega_mul_omega', ← mul_assoc, omegaBar_mul_omega', one_mul]

private theorem omega_mul_neg_I : omega * -Complex.I = omegaBar := by
  linear_combination Complex.I * omegaBar_mul_I + (-omegaBar) * Complex.I_mul_I

private theorem omega_pow_eight : omega ^ 8 = 1 := by
  rw [show omega ^ 8 = (omega * omega) ^ 4 by ring, omega_mul_omega', Complex.I_pow_four]

private theorem omegaBar_pow_eight : omegaBar ^ 8 = 1 := by
  have h := congrArg (· ^ 8) omegaBar_mul_omega'
  simp only [mul_pow, omega_pow_eight, mul_one, one_pow] at h
  exact h

/-- `V = e^{−iπ/4}|0⟩⟨1| + e^{iπ/4}|1⟩⟨0|` is the off-diagonal gate with `α = ω̄`, `c = i`
(Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem vGate_eq_offDiag : vGate = offDiag omegaBar Complex.I := by
  rw [vGate_eq_single, offDiag, omegaBar_mul_I]

/-- The conjugate gate `V̄ = e^{iπ/4} S† X = e^{iπ/4}|0⟩⟨1| + e^{−iπ/4}|1⟩⟨0|`, the entrywise
complex conjugate of `V`; its `+1` eigenvector is the conjugate magic state
`|0⟩ + e^{−iπ/4}|1⟩` (Trivedi, NAT3045 (2026), Part 3, §2.3, with the correction of the module
docstring). -/
noncomputable def vBarGate : Matrix F2 F2 ℂ := offDiag omega (-Complex.I)

/-- `V̄` is the entrywise complex conjugate of `V`.
Used for Trivedi, NAT3045 (2026), Part 3, §2.3. -/
theorem vGate_map_conj : vGate.map (starRingEnd ℂ) = vBarGate := by
  ext a b
  rw [vGate_eq_offDiag, vBarGate, map_apply, offDiag_apply, offDiag_apply]
  split_ifs <;> simp

/-- `V̄ = e^{iπ/4} S† X`, with `S† = diag(1, −i)` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem vBarGate_eq : vBarGate = omega • (sGateᴴ * Matrix.pauliX) := by
  ext a b
  rw [vBarGate, offDiag_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sGate, Matrix.pauliX, Matrix.mul_apply, show (1 + 1 : F2) = 0 from rfl,
      show (1 : F2).val = 1 from rfl, show (0 : F2) ≠ 1 by decide]

/-! ### Transversal off-diagonal gates on coset states -/

omit [DecidableEq ι] in
private theorem sum_val_eq_hammingNorm (x : ι → F2) : ∑ i, (x i).val = hammingNorm x := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

omit [DecidableEq ι] in
private theorem hammingNorm_one_add_add (x : ι → F2) :
    hammingNorm (1 + x) + hammingNorm x = Fintype.card ι := by
  rw [← sum_val_eq_hammingNorm, ← sum_val_eq_hammingNorm, ← Finset.sum_add_distrib,
    Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases F2.eq_zero_or_eq_one (x i) with h | h <;>
    simp [h, show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- **A transversal off-diagonal gate on a vector.** `(W^{⊗n} ψ)(s) = αⁿ c^{|s|} ψ(s + 1)` for
`W = α|0⟩⟨1| + αc|1⟩⟨0|` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem piKronecker_offDiag_mulVec_apply (α c : ℂ) (ψ : (ι → F2) → ℂ) (s : ι → F2) :
    ((Matrix.piKronecker fun _ : ι ↦ offDiag α c) *ᵥ ψ) s =
      α ^ Fintype.card ι * c ^ hammingNorm s * ψ (s + 1) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (s + 1)]
  · rw [Matrix.piKronecker_apply]
    simp only [offDiag_apply, Pi.add_apply, Pi.one_apply, ite_true, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Finset.prod_pow_eq_pow_sum, sum_val_eq_hammingNorm]
  · intro t _ ht
    rw [Matrix.piKronecker_apply, Finset.prod_eq_zero_iff.2, zero_mul]
    by_contra h
    push Not at h
    exact ht (funext fun i ↦ by
      have := h i (Finset.mem_univ i)
      rw [offDiag_apply] at this
      split_ifs at this with hi
      · exact hi
      · exact absurd rfl this)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **A transversal off-diagonal gate on coset states.** If `c⁴ = 1` and every vector of
`v + C_X` has the weight of `v` modulo `4`, then `W^{⊗n}|v + 1 + C_X⟩ = αⁿ c^{|v|}|v + C_X⟩`
(Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem piKronecker_offDiag_mulVec_cosetState (C : CSSCode ι) {α c : ℂ} (hc : c ^ 4 = 1)
    {v : ι → F2} (hv : ∀ x ∈ C.C_X, hammingNorm (v + x) % 4 = hammingNorm v % 4) :
    (Matrix.piKronecker fun _ : ι ↦ offDiag α c) *ᵥ C.cosetState (v + 1) =
      (α ^ Fintype.card ι * c ^ hammingNorm v) • C.cosetState v := by
  funext s
  rw [piKronecker_offDiag_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp only [CSSCode.cosetState]
  have hsub : s + 1 - (v + 1) = s - v := by abel
  rw [hsub]
  by_cases hs : s - v ∈ C.C_X
  · have hw : hammingNorm s % 4 = hammingNorm v % 4 := by
      have := hv (s - v) hs
      rwa [add_sub_cancel] at this
    have hpow : ∀ k, c ^ k = c ^ (k % 4) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hc, one_pow, one_mul]
    simp only [hs, ite_true, mul_one]
    rw [hpow (hammingNorm s), hw, ← hpow]
  · simp [hs]

/-- **Transversal off-diagonal gates on CSS codes with doubly even `X`-stabilizers.** If every
`X`-stabilizer vector has weight divisible by `4` and `c⁴ = 1`, then `W^{⊗n}`, for
`W = α|0⟩⟨1| + αc|1⟩⟨0|`, acts on the logical basis `|0_L⟩ = |C_X⟩`, `|1_L⟩ = |1 + C_X⟩` as the
logical gate `αⁿ|0_L⟩⟨1_L| + αⁿcⁿ|1_L⟩⟨0_L|` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem transversal_offDiag_encodeOne (C : CSSCode ι)
    (hDE : ∀ x ∈ C.C_X, 4 ∣ hammingNorm x) {α c : ℂ} (hc : c ^ 4 = 1) (ψ : F2 → ℂ) :
    (Matrix.piKronecker fun _ : ι ↦ offDiag α c) *ᵥ C.encodeOne ψ =
      C.encodeOne (offDiag (α ^ Fintype.card ι) (c ^ Fintype.card ι) *ᵥ ψ) := by
  have h0 := piKronecker_offDiag_mulVec_cosetState C (α := α) hc (v := 0) fun x hx ↦ by
    rw [zero_add, hammingNorm_zero, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (hDE x hx)
  have h1 := piKronecker_offDiag_mulVec_cosetState C (α := α) hc (v := 1) fun x hx ↦ by
    have h := hammingNorm_one_add_add x
    obtain ⟨k, hk⟩ := hDE x hx
    have h' := hammingNorm_one_add_add (0 : ι → F2)
    rw [add_zero, hammingNorm_zero] at h'
    omega
  rw [zero_add] at h0
  rw [show (1 : ι → F2) + 1 = 0 from funext fun _ ↦ rfl] at h1
  have hn : hammingNorm (1 : ι → F2) = Fintype.card ι := by
    have h' := hammingNorm_one_add_add (0 : ι → F2)
    rwa [add_zero, hammingNorm_zero, add_zero] at h'
  rw [hn, ← mul_pow] at h1
  rw [hammingNorm_zero, pow_zero, mul_one] at h0
  simp only [CSSCode.encodeOne, mulVec_add, mulVec_smul, h0, h1, mulVec, dotProduct,
    F2.sum_univ_two, offDiag_apply]
  simp only [show (0 : F2) + 1 = 1 from rfl, show (1 : F2) + 1 = 0 from rfl,
    show (1 : F2) ≠ 0 by decide, show (0 : F2) ≠ 1 by decide, ite_true, ite_false,
    ZMod.val_zero, show (1 : F2).val = 1 from rfl, pow_zero, pow_one, mul_one, zero_mul, zero_add,
    add_zero, smul_smul]
  rw [mul_pow, add_comm, mul_comm (ψ 0), mul_comm (ψ 1)]

/-! ### Transversal `V` -/

/-- **Transversal `V` for `n ≡ 1 (mod 8)`.** On a CSS code with doubly even `X`-stabilizers on
`n ≡ 1 (mod 8)` qubits, `V^{⊗n}` acts as the logical `V_L` on `|0_L⟩ = |C_X⟩`,
`|1_L⟩ = X^{⊗n}|0_L⟩` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem transversal_vGate_encodeOne_of_mod_eight_eq_one (C : CSSCode ι)
    (hDE : ∀ x ∈ C.C_X, 4 ∣ hammingNorm x) (hn : Fintype.card ι % 8 = 1) (ψ : F2 → ℂ) :
    (Matrix.piKronecker fun _ : ι ↦ vGate) *ᵥ C.encodeOne ψ = C.encodeOne (vGate *ᵥ ψ) := by
  rw [vGate_eq_offDiag, transversal_offDiag_encodeOne C hDE Complex.I_pow_four]
  rw [← Nat.div_add_mod (Fintype.card ι) 8, hn, pow_add, pow_mul, omegaBar_pow_eight, pow_add,
    pow_mul, show Complex.I ^ 8 = 1 by rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul,
      Complex.I_pow_four, one_pow]]
  simp

/-- **Transversal `V` for `n ≡ 7 (mod 8)`.** On a CSS code with doubly even `X`-stabilizers on
`n ≡ 7 (mod 8)` qubits, `V^{⊗n}` acts as the conjugate logical gate `V̄_L`, not as `V_L`
(Trivedi, NAT3045 (2026), Part 3, §2.3).

**Local fix (transversal `V`):** the notes claim `V_L = V^{⊗n}` for every code with transversal
`S`; for `n ≡ 7 (mod 8)`, as for the `[[7, 1, 3]]` code, `V^{⊗n}` is `V̄_L = X_L V_L X_L`. -/
theorem transversal_vGate_encodeOne_of_mod_eight_eq_seven (C : CSSCode ι)
    (hDE : ∀ x ∈ C.C_X, 4 ∣ hammingNorm x) (hn : Fintype.card ι % 8 = 7) (ψ : F2 → ℂ) :
    (Matrix.piKronecker fun _ : ι ↦ vGate) *ᵥ C.encodeOne ψ = C.encodeOne (vBarGate *ᵥ ψ) := by
  rw [vGate_eq_offDiag, transversal_offDiag_encodeOne C hDE Complex.I_pow_four, vBarGate]
  congr 3
  · rw [← Nat.div_add_mod (Fintype.card ι) 8, hn, pow_add, pow_mul, omegaBar_pow_eight, one_pow,
      one_mul]
    have h := congrArg (· ^ 7) omegaBar_mul_omega'
    simp only [mul_pow, one_pow] at h
    have h8 : omega ^ 7 * omega = 1 := by rw [← pow_succ, omega_pow_eight]
    linear_combination omega * h - omegaBar ^ 7 * h8 + 0 * omegaBar_mul_omega'
  · rw [← Nat.div_add_mod (Fintype.card ι) 8, hn, pow_add, pow_mul,
      show Complex.I ^ 8 = 1 by rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, Complex.I_pow_four,
        one_pow], one_pow, one_mul, show (7 : ℕ) = 4 + 3 from rfl, pow_add, Complex.I_pow_four,
      one_mul, pow_three, Complex.I_mul_I]
    ring

/-- **Transversal `V̄` for `n ≡ 7 (mod 8)` is the logical `V`.** On a CSS code with doubly even
`X`-stabilizers on `n ≡ 7 (mod 8)` qubits, `V̄^{⊗n} = (e^{iπ/4} S† X)^{⊗n}` acts as `V_L`
(Trivedi, NAT3045 (2026), Part 3, §2.3, corrected as in the module docstring). -/
theorem transversal_vBarGate_encodeOne_of_mod_eight_eq_seven (C : CSSCode ι)
    (hDE : ∀ x ∈ C.C_X, 4 ∣ hammingNorm x) (hn : Fintype.card ι % 8 = 7) (ψ : F2 → ℂ) :
    (Matrix.piKronecker fun _ : ι ↦ vBarGate) *ᵥ C.encodeOne ψ = C.encodeOne (vGate *ᵥ ψ) := by
  have hc : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  rw [vBarGate, transversal_offDiag_encodeOne C hDE hc, vGate_eq_offDiag]
  congr 3
  · rw [← Nat.div_add_mod (Fintype.card ι) 8, hn, pow_add, pow_mul, omega_pow_eight, one_pow,
      one_mul]
    have h8 : omega ^ 7 * omega = 1 := by rw [← pow_succ, omega_pow_eight]
    linear_combination omegaBar * h8 - omega ^ 7 * omegaBar_mul_omega'
  · rw [← Nat.div_add_mod (Fintype.card ι) 8, hn, pow_add, pow_mul,
      show (-Complex.I) ^ 8 = 1 by rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, hc, one_pow],
      one_pow, one_mul, show (7 : ℕ) = 4 + 3 from rfl, pow_add, hc, one_mul, pow_three]
    linear_combination (-Complex.I) * Complex.I_mul_I

/-! ### The Steane code -/

/-- **Transversal `V` on the Steane code is the logical `V̄`.** On the `[[7, 1, 3]]` code with
`|0_L⟩ = |C_X⟩`, `|1_L⟩ = X^{⊗7}|0_L⟩`, the operator `V^{⊗7}` acts as
`V̄_L = e^{iπ/4}|0_L⟩⟨1_L| + e^{−iπ/4}|1_L⟩⟨0_L|` (Trivedi, NAT3045 (2026), Part 3, §2.3).

**Local fix (transversal `V`):** the notes state `V_L = V^{⊗7}`; with transversal `S` acting
as `S_L†` on this code (§2.1), `V^{⊗7} = e^{iπ/4} S_L† X_L = V̄_L`. -/
theorem steane_transversal_vGate (ψ : F2 → ℂ) :
    (Matrix.piKronecker fun _ : Fin 7 ↦ vGate) *ᵥ Steane713.css.encodeOne ψ =
      Steane713.css.encodeOne (vBarGate *ᵥ ψ) :=
  transversal_vGate_encodeOne_of_mod_eight_eq_seven _
    (fun x hx ↦ Steane713.isDoublyEven x hx) (by simp) ψ

/-- **The logical `V` on the Steane code is transversal.** On the `[[7, 1, 3]]` code,
`V̄^{⊗7} = (e^{iπ/4} S† X)^{⊗7}` acts as the logical `V_L` (Trivedi, NAT3045 (2026), Part 3,
§2.3, corrected as in `FT.Magic.steane_transversal_vGate`). -/
theorem steane_transversal_vBarGate (ψ : F2 → ℂ) :
    (Matrix.piKronecker fun _ : Fin 7 ↦ vBarGate) *ᵥ Steane713.css.encodeOne ψ =
      Steane713.css.encodeOne (vGate *ᵥ ψ) :=
  transversal_vBarGate_encodeOne_of_mod_eight_eq_seven _
    (fun x hx ↦ Steane713.isDoublyEven x hx) (by simp) ψ

end Magic

end FT
