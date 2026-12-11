/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.OutBlock
import FTQCLean.FT.Tower.UnencodeMarginal

/-!
# Reduced states of encoded states with discarded qubits

An encoded state with discarded qubits `D` (`Noiseless.EncState`) is `Φ = J u` with
`u = enc ω ψ`, for an operator `J` that commutes with every operator placed off `D` and multiplies
squared norms by the weight `c` on states vanishing off `D`. This file shows that, on any qubits
outside `D`, the reduced state of `Φ` is `c` times the reduced state of the encoded state `u`
(`Noiseless.EncState.outTrace_eq`): the operator `J` is invisible to every observable placed off
`D`.

The proof is polarisation: a sesquilinear form vanishing on the diagonal of a complex subspace
vanishes on the subspace (`Noiseless.dotProduct_mulVec_eq_of_nsq`), so `J` multiplies inner
products by `c` on states vanishing off `D`; operators placed off `D` preserve these states and
commute with `J`; and the partial trace onto the outputs is read from the expectations of the
matrix units placed on the outputs (`Noiseless.outTrace_vecMulVec_apply`).

This is the reduction of the noiseless simulation of an encoded circuit to the state of its
output qubits (Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502).

## Main statements

* `FTQCLean.Tower.Noiseless.outTrace_vecMulVec_apply`: an entry of the reduced state of a pure
  state is the expectation of a matrix unit placed on the outputs.
* `FTQCLean.Tower.Noiseless.dotProduct_mulVec_eq_of_nsq`: an operator multiplying squared norms
  by `c` on a complex subspace multiplies inner products by `c` there.
* `FTQCLean.Tower.Noiseless.EncState.outTrace_eq`: off the discarded qubits, the reduced state of
  an encoded state with discarded qubits is the weight times the reduced encoded state.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace FTQCLean.Tower.Noiseless

/-! ### Reduced states as expectations of placed matrix units -/

section Reduced

variable {T O : Type} [Fintype T] [DecidableEq T] [Fintype O] (out : O ↪ T)

/-- The configurations of all qubits as pairs of a configuration of the image of `out` and one of
the other qubits (`outJoin`). -/
noncomputable def outJoinEquiv : (O → F2) × (OutRest out → F2) ≃ (T → F2) where
  toFun x := outJoin out x.1 x.2
  invFun t := (fun o => t (out o), fun r => t r.1)
  left_inv x := by
    refine Prod.ext (funext fun o => ?_) (funext fun r => ?_)
    · exact outJoin_out x.1 x.2 o
    · exact outJoin_rest x.1 x.2 r
  right_inv t := (eq_outJoin t).symm

/-- **An entry of the reduced state of a pure state** is the expectation of a matrix unit placed
on the outputs: `⟨a| tr_rest |Φ⟩⟨Φ| |b⟩ = ⟨Φ| (|b⟩⟨a| ⊗ 1) |Φ⟩`. -/
theorem outTrace_vecMulVec_apply (Φ : (T → F2) → ℂ) (a b : O → F2) :
    outTrace out (vecMulVec Φ (star Φ)) a b =
      star Φ ⬝ᵥ (ManyBody.placeAlong (X := fun _ : T => F2) out (Matrix.single b a 1) *ᵥ Φ) := by
  classical
  have hinner : ∀ σ : T → F2,
      (ManyBody.placeAlong (X := fun _ : T => F2) out (Matrix.single b a 1) *ᵥ Φ) σ =
        if (fun o => σ (out o)) = b then Φ (outJoin out a fun r => σ r.1) else 0 := by
    intro σ
    rw [mulVec, dotProduct, Finset.sum_eq_single (outJoin out a fun r => σ r.1)]
    · have hag : ∀ v, (∀ u, out u ≠ v) → σ v = outJoin out a (fun r => σ r.1) v :=
        fun v hv => (outJoin_rest a (fun r => σ r.1) ⟨v, hv⟩).symm
      have ha : (fun u => outJoin out a (fun r => σ r.1) (out u)) = a :=
        funext fun u => outJoin_out _ _ u
      rw [ManyBody.placeAlong_apply, ite_eq_left hag, Matrix.single_apply]
      simp only [ha, and_true]
      split_ifs with h1 h2 h2
      · rw [one_mul]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [zero_mul]
    · intro τ _ hτ
      rw [ManyBody.placeAlong_apply]
      split_ifs with hag
      · have hne : ¬ (b = (fun u => σ (out u)) ∧ a = fun u => τ (out u)) := by
          rintro ⟨-, hτa⟩
          refine hτ ((eq_outJoin (out := out) τ).trans ?_)
          rw [← hτa]
          congr 1
          funext r
          exact (hag r.1 r.2).symm
        rw [Matrix.single_apply, ite_eq_right hne, zero_mul]
      · rw [zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [dotProduct]
  simp only [hinner, Pi.star_apply, mul_ite, mul_zero]
  rw [← (outJoinEquiv out).sum_comp, Fintype.sum_prod_type]
  simp only [outJoinEquiv, Equiv.coe_fn_mk, outJoin_out, outJoin_rest]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => Finset.sum_ite_eq' univ b _]
  simp only [mem_univ, ite_true, outTrace, vecMulVec_apply, Pi.star_apply]
  exact sum_congr rfl fun c _ => mul_comm _ _

end Reduced

/-! ### Polarisation -/

theorem dotProduct_star_self_eq_nsq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = (nsq v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, nsq, Complex.ofReal_sum, Complex.star_def,
    mul_comm (starRingEnd ℂ _), Complex.mul_conj]

/-- **Polarisation**: an operator that multiplies squared norms by `c` on a complex subspace
(given by a predicate closed under sums and scalar multiples) multiplies inner products by `c`
on it. -/
theorem dotProduct_mulVec_eq_of_nsq {ι κ : Type} [Fintype ι] [Fintype κ]
    {J : Matrix κ ι ℂ} {c : ℝ} {V : (ι → ℂ) → Prop} (hadd : ∀ v w, V v → V w → V (v + w))
    (hsmul : ∀ (k : ℂ) v, V v → V (k • v)) (hJ : ∀ v, V v → nsq (J *ᵥ v) = c * nsq v)
    {v w : ι → ℂ} (hv : V v) (hw : V w) :
    star (J *ᵥ v) ⬝ᵥ (J *ᵥ w) = c * (star v ⬝ᵥ w) := by
  have key : ∀ x, V x → star (J *ᵥ x) ⬝ᵥ (J *ᵥ x) = c * (star x ⬝ᵥ x) := fun x hx => by
    rw [dotProduct_star_self_eq_nsq, dotProduct_star_self_eq_nsq, hJ x hx, Complex.ofReal_mul]
  have h1 := key (v + w) (hadd v w hv hw)
  have h2 := key (v + Complex.I • w) (hadd v _ hv (hsmul _ w hw))
  have hv' := key v hv
  have hw' := key w hw
  simp only [mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_I] at h1 h2
  linear_combination (1 / 2 : ℂ) * h1 + (-Complex.I / 2) * h2 +
    ((-1 + Complex.I) / 2) * hv' + ((-1 + Complex.I) / 2) * hw' +
    (star (J *ᵥ v) ⬝ᵥ (J *ᵥ w) / 2 - star (J *ᵥ w) ⬝ᵥ (J *ᵥ v) / 2 + c * (star w ⬝ᵥ v) / 2 -
      c * (star v ⬝ᵥ w) / 2 + c * (star w ⬝ᵥ w) * Complex.I / 2 -
      Complex.I * (star (J *ᵥ w) ⬝ᵥ (J *ᵥ w)) / 2) * Complex.I_sq

/-! ### Reduced states of encoded states -/

section EncState

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc]

theorem vanishOff_add {T : Type} {D : Finset T} {v w : (T → F2) → ℂ} (hv : VanishOff D v)
    (hw : VanishOff D w) : VanishOff D (v + w) := by
  intro y hy
  by_cases hvy : v y = 0
  · exact hw y (by simpa [hvy] using hy)
  · exact hv y hvy

theorem vanishOff_smul {T : Type} {D : Finset T} (k : ℂ) {v : (T → F2) → ℂ}
    (hv : VanishOff D v) : VanishOff D (k • v) :=
  fun y hy => hv y (right_ne_zero_of_mul hy)

/-- An operator placed off `D` preserves the states vanishing off `D`. -/
theorem vanishOff_placeAlong_mulVec {T S : Type} [Fintype T] [DecidableEq T] [Fintype S]
    {D : Finset T} (e : S ↪ T) (he : ∀ s, e s ∉ D)
    (K : Matrix (S → F2) (S → F2) ℂ) {v : (T → F2) → ℂ} (hv : VanishOff D v) :
    VanishOff D (ManyBody.placeAlong (X := fun _ : T => F2) e K *ᵥ v) := by
  intro y hy t ht
  obtain ⟨τ, hτ⟩ : ∃ τ, ManyBody.placeAlong (X := fun _ : T => F2) e K y τ * v τ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (by simp [mulVec, dotProduct, hc])
  have hP := left_ne_zero_of_mul hτ
  rw [ManyBody.placeAlong_apply] at hP
  split_ifs at hP with hag
  · rw [hag t fun s hs => he s (hs ▸ ht)]
    exact hv τ (right_ne_zero_of_mul hτ) t ht
  · exact absurd rfl hP

/-- **Off the discarded qubits, an encoded state is its encoded simulated state up to weight**
(Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, `arXiv:1310.2984v3`, Section 6):
for an encoded state `Φ` with discarded qubits `D` and weight `c`, whose encoded simulated state
`enc ω ψ` vanishes off `D`, the reduced state of `Φ` on any qubits outside `D` is `c` times the
reduced state of `enc ω ψ`. -/
theorem EncState.outTrace_eq {O : Type} [Fintype O]
    {D : Finset (Q × B ⊕ Anc)} {ω : Q → Matrix (B → F2) F2 ℂ} {c : ℝ}
    {Φ : (Q × B ⊕ Anc → F2) → ℂ} {ψ : (Q → F2) → ℂ} (h : EncState D ω c Φ ψ)
    (hv : VanishOff D (enc ω *ᵥ ψ)) (out : O ↪ Q × B ⊕ Anc) (hout : ∀ o, out o ∉ D) :
    outTrace out (vecMulVec Φ (star Φ)) =
      (c : ℂ) • outTrace out (vecMulVec (enc ω *ᵥ ψ) (star (enc ω *ᵥ ψ))) := by
  classical
  obtain ⟨Jm, rfl, hcomm, hnsq⟩ := h
  ext a b
  have hc : ∀ u, ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) out (Matrix.single b a 1) *ᵥ
      (Jm *ᵥ u) = Jm *ᵥ
        (ManyBody.placeAlong (X := fun _ : Q × B ⊕ Anc => F2) out (Matrix.single b a 1) *ᵥ u) := by
    intro u
    rw [mulVec_mulVec, mulVec_mulVec, (hcomm O out (Matrix.single b a 1) hout).eq]
  rw [Matrix.smul_apply, outTrace_vecMulVec_apply, outTrace_vecMulVec_apply, hc, smul_eq_mul]
  exact dotProduct_mulVec_eq_of_nsq (fun _ _ => vanishOff_add) (fun k _ => vanishOff_smul k)
    hnsq hv (vanishOff_placeAlong_mulVec out hout _ hv)

end EncState

/-! ### Reduced states through reshaping -/

section Reshape

variable {T Q O' O : Type} [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q] [Fintype O']
  [DecidableEq O'] [Fintype O] [DecidableEq O]

/-- A vector on the configurations of `Q` as a matrix from the configurations of the image of
`out` to those of the other qubits. -/
noncomputable def outMat (out : O ↪ Q) (v : (Q → F2) → ℂ) :
    Matrix (O → F2) (OutRest out → F2) ℂ :=
  Matrix.of fun a c => v (outJoin out a c)

/-- The reduced state of a pure state is the Gram matrix of its reshaping. -/
theorem outTrace_vecMulVec_eq (out : O ↪ Q) (v : (Q → F2) → ℂ) :
    outTrace out (vecMulVec v (star v)) = outMat out v * (outMat out v)ᴴ := by
  ext a b
  simp [outTrace, outMat, mul_apply, vecMulVec_apply]

/-- The reshaping of `M v`, for an operator `M` whose entries factor along `e` and `out`. -/
theorem outMat_mulVec (e : O' ↪ T) (out : O ↪ Q) {M : Matrix (T → F2) (Q → F2) ℂ}
    {A : Matrix (O' → F2) (O → F2) ℂ} {R : Matrix (OutRest e → F2) (OutRest out → F2) ℂ}
    (hM : ∀ a c x y, M (outJoin e a c) (outJoin out x y) = A a x * R c y)
    (v : (Q → F2) → ℂ) : outMat e (M *ᵥ v) = A * outMat out v * Rᵀ := by
  ext a c
  simp only [outMat, of_apply, mulVec, dotProduct, mul_apply, transpose_apply]
  rw [← (outJoinEquiv out).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [outJoinEquiv, Equiv.coe_fn_mk, hM]
  ring

/-- The entries of `Mᴴ M` factor when those of `M` do. -/
theorem conjTranspose_mul_apply_outJoin (e : O' ↪ T) (out : O ↪ Q)
    {M : Matrix (T → F2) (Q → F2) ℂ} {A : Matrix (O' → F2) (O → F2) ℂ}
    {R : Matrix (OutRest e → F2) (OutRest out → F2) ℂ}
    (hM : ∀ a c x y, M (outJoin e a c) (outJoin out x y) = A a x * R c y) (x y x' y') :
    (Mᴴ * M) (outJoin out x y) (outJoin out x' y') = (Aᴴ * A) x x' * (Rᴴ * R) y y' := by
  simp only [mul_apply, conjTranspose_apply]
  rw [← (outJoinEquiv e).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  simp only [outJoinEquiv, Equiv.coe_fn_mk, hM, star_mul']
  ring

/-- **The reduced state of an encoded pure state.** Let the entries of `M` factor as
`A a x * R c y` along `e` and `out`, with `A` an isometry, and let `v` be fixed by `Mᴴ M`. Then
the reduced state of `M v` on the image of `e` is `A` conjugating the reduced state of `v` on
the image of `out`. -/
theorem outTrace_mulVec_eq (e : O' ↪ T) (out : O ↪ Q) {M : Matrix (T → F2) (Q → F2) ℂ}
    {A : Matrix (O' → F2) (O → F2) ℂ} {R : Matrix (OutRest e → F2) (OutRest out → F2) ℂ}
    (hM : ∀ a c x y, M (outJoin e a c) (outJoin out x y) = A a x * R c y) (hA : Aᴴ * A = 1)
    {v : (Q → F2) → ℂ} (hv : (Mᴴ * M) *ᵥ v = v) :
    outTrace e (vecMulVec (M *ᵥ v) (star (M *ᵥ v))) =
      A * outTrace out (vecMulVec v (star v)) * Aᴴ := by
  have hfix : outMat out v * (Rᴴ * R)ᵀ = outMat out v := by
    have h := outMat_mulVec out out (conjTranspose_mul_apply_outJoin e out hM) v
    rw [hv, hA, Matrix.one_mul] at h
    exact h.symm
  have hR : Rᵀ * (Rᵀ)ᴴ = (Rᴴ * R)ᵀ := by
    rw [transpose_mul, conjTranspose_transpose, transpose_conjTranspose]
  rw [outTrace_vecMulVec_eq, outTrace_vecMulVec_eq, outMat_mulVec e out hM,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc A * outMat out v * Rᵀ * ((Rᵀ)ᴴ * ((outMat out v)ᴴ * Aᴴ))
      = A * (outMat out v * (Rᵀ * (Rᵀ)ᴴ)) * (outMat out v)ᴴ * Aᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR, hfix]; simp only [Matrix.mul_assoc]

/-- The entries of an operator placed along `e`, between configurations joined along `e`. -/
theorem placeAlong_outJoin (e : O' ↪ T) (K : Matrix (O' → F2) (O' → F2) ℂ) (a : O' → F2)
    (c : OutRest e → F2) (x : O' → F2) (y : OutRest e → F2) :
    ManyBody.placeAlong (X := fun _ : T => F2) e K (outJoin e a c) (outJoin e x y) =
      K a x * (1 : Matrix (OutRest e → F2) (OutRest e → F2) ℂ) c y := by
  rw [ManyBody.placeAlong_apply, one_apply]
  simp only [outJoin_out]
  by_cases hcy : c = y
  · subst hcy
    rw [ite_eq_left_iff.2 fun h => absurd ?_ h, ite_eq_left rfl, mul_one]
    intro v hv
    exact (outJoin_rest a c ⟨v, hv⟩).trans (outJoin_rest x c ⟨v, hv⟩).symm
  · rw [ite_eq_right hcy, mul_zero, ite_eq_right_iff.2 fun h => absurd ?_ hcy]
    exact funext fun r => (outJoin_rest a c r).symm.trans
      ((h r.1 r.2).trans (outJoin_rest x y r))

/-- **The reduced state after an operator placed on the kept qubits** is the conjugate of the
reduced state by the operator. -/
theorem outTrace_placeAlong_mulVec (e : O' ↪ T) (K : Matrix (O' → F2) (O' → F2) ℂ)
    (v : (T → F2) → ℂ) :
    outTrace e (vecMulVec (ManyBody.placeAlong (X := fun _ : T => F2) e K *ᵥ v)
        (star (ManyBody.placeAlong (X := fun _ : T => F2) e K *ᵥ v))) =
      K * outTrace e (vecMulVec v (star v)) * Kᴴ := by
  rw [outTrace_vecMulVec_eq, outTrace_vecMulVec_eq, outMat_mulVec e e (placeAlong_outJoin e K) v,
    transpose_one, Matrix.mul_one, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The partial trace is dual to the placement**: the expectation of an operator placed along
`e` is the expectation of the operator in the reduced state on the image of `e`. -/
theorem trace_placeAlong_mul (e : O' ↪ T) (K : Matrix (O' → F2) (O' → F2) ℂ)
    (M : Matrix (T → F2) (T → F2) ℂ) :
    (ManyBody.placeAlong (X := fun _ : T => F2) e K * M).trace = (K * outTrace e M).trace := by
  have h : ∀ σ : T → F2, (ManyBody.placeAlong (X := fun _ : T => F2) e K * M) σ σ =
      ∑ x, K (fun o => σ (e o)) x * M (outJoin e x fun r => σ r.1) σ := fun σ => by
    rw [mul_apply, ← (outJoinEquiv e).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun r => σ r.1)]
    · conv_lhs => rw [eq_outJoin (out := e) σ]
      simp only [outJoinEquiv, Equiv.coe_fn_mk, placeAlong_outJoin]
      rw [← eq_outJoin (out := e) σ, one_apply_eq, mul_one]
    · intro y _ hy
      conv_lhs => rw [eq_outJoin (out := e) σ]
      simp only [outJoinEquiv, Equiv.coe_fn_mk, placeAlong_outJoin, one_apply_ne (Ne.symm hy),
        mul_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  simp only [trace, Matrix.diag, h, mul_apply, outTrace, Finset.mul_sum]
  rw [← (outJoinEquiv e).sum_comp, Fintype.sum_prod_type]
  simp only [outJoinEquiv, Equiv.coe_fn_mk, outJoin_out, outJoin_rest]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- An entry of a matrix as the trace against a matrix unit. -/
theorem trace_single_mul {n : Type} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ) (a b : n) :
    (Matrix.single b a 1 * N).trace = N a b := by
  simp [trace, mul_apply, Matrix.single_apply, ite_and]

/-- **Partial traces compose**: tracing out the qubits outside `e` and then those outside `g`
is tracing out the qubits outside `g` followed by `e`. -/
theorem outTrace_trans {O'' : Type} [Fintype O''] [DecidableEq O''] (g : O'' ↪ O')
    (e : O' ↪ T) (M : Matrix (T → F2) (T → F2) ℂ) :
    outTrace (g.trans e) M = outTrace g (outTrace e M) := by
  ext a b
  rw [← trace_single_mul (outTrace (g.trans e) M), ← trace_single_mul (outTrace g _),
    ← trace_placeAlong_mul, ← trace_placeAlong_mul, ← trace_placeAlong_mul,
    ManyBody.placeAlong_placeAlong]

end Reshape

/-! ### The output blocks of an encoded register -/

section Blocks

variable {Q B Anc O : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc] [Fintype O] [DecidableEq O]

/-- A product over all qubits as the product over the image of `out` times the product over the
other qubits. -/
theorem prod_eq_prod_out_mul_prod_rest (out : O ↪ Q) (g : Q → ℂ) :
    ∏ q, g q = (∏ o, g (out o)) * ∏ r : OutRest out, g r.1 := by
  rw [← Finset.prod_mul_prod_compl (univ.map out) g, prod_map,
    Finset.prod_subtype ((univ.map out)ᶜ) (p := fun q => ∀ o, out o ≠ q) (by simp) g]

/-- The blocks of the qubits `out o` in the register of blocks `Q × B ⊕ Anc`. -/
def outBlocks (out : O ↪ Q) : O × B ↪ Q × B ⊕ Anc :=
  ⟨fun x => .inl (out x.1, x.2), fun x y h => by
    have h' := Prod.mk.inj (Sum.inl.inj h)
    exact Prod.ext (out.injective h'.1) h'.2⟩

/-- **The encoder of the blocks of `O`**: the block of `o` encoded by `ε o`. -/
noncomputable def blocksEnc (ε : O → Matrix (B → F2) F2 ℂ) : Matrix (O × B → F2) (O → F2) ℂ :=
  Matrix.of fun a x => ∏ o, ε o (fun b => a (o, b)) (x o)

/-- The encoder of the blocks of `O` is an isometry when every block encoder is. -/
theorem conjTranspose_blocksEnc_mul {ε : O → Matrix (B → F2) F2 ℂ}
    (hε : ∀ o, (ε o)ᴴ * ε o = 1) : (blocksEnc ε)ᴴ * blocksEnc ε = 1 := by
  ext x x'
  simp only [blocksEnc, mul_apply, conjTranspose_apply, of_apply, star_prod, ← prod_mul_distrib]
  have h : ∑ a : O × B → F2, ∏ o, star (ε o (fun b => a (o, b)) (x o)) *
      ε o (fun b => a (o, b)) (x' o) =
      ∏ o, ∑ z : B → F2, star (ε o z (x o)) * ε o z (x' o) := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.curry O B F2) _ _ fun _ => rfl
  rw [h]
  have h1 : ∀ o, ∑ z : B → F2, star (ε o z (x o)) * ε o z (x' o) =
      if x o = x' o then 1 else 0 := fun o => by
    have := congrFun (congrFun (hε o) (x o)) (x' o)
    simpa [mul_apply, one_apply] using this
  simp only [h1, prod_boole, one_apply, mem_univ, true_implies, funext_iff]

/-- The encoder of the qubits outside `out` and of the ancillas, on the qubits outside the
blocks of `out`. -/
noncomputable def restEnc (out : O ↪ Q) (ω : Q → Matrix (B → F2) F2 ℂ) :
    Matrix (OutRest (outBlocks (B := B) (Anc := Anc) out) → F2) (OutRest out → F2) ℂ :=
  Matrix.of fun c y => (if ∀ a, c ⟨.inr a, fun _ h => Sum.inl_ne_inr h⟩ = 0 then 1 else 0) *
    ∏ r : OutRest out, ω r.1 (fun b => c ⟨.inl (r.1, b), fun x h => r.2 x.1
      (Prod.mk.inj (Sum.inl.inj h)).1⟩) (y r)

/-- The encoder of a register factors along the blocks of `out` and the other qubits. -/
theorem enc_outJoin (out : O ↪ Q) (ω : Q → Matrix (B → F2) F2 ℂ)
    (a : O × B → F2) (c : OutRest (outBlocks (B := B) (Anc := Anc) out) → F2)
    (x : O → F2) (y : OutRest out → F2) :
    enc ω (outJoin (outBlocks out) a c) (outJoin out x y) =
      blocksEnc (fun o => ω (out o)) a x * restEnc out ω c y := by
  simp only [enc, blocksEnc, restEnc, of_apply]
  rw [prod_eq_prod_out_mul_prod_rest out]
  have h1 : ∀ o, blk (outJoin (outBlocks (B := B) (Anc := Anc) out) a c) (out o) =
      fun b => a (o, b) := fun o => funext fun b => outJoin_out (out := outBlocks out) a c (o, b)
  have h2 : ∀ r : OutRest out, blk (outJoin (outBlocks (B := B) (Anc := Anc) out) a c) r.1 =
      fun b => c ⟨.inl (r.1, b), fun x h => r.2 x.1 (Prod.mk.inj (Sum.inl.inj h)).1⟩ :=
    fun r => funext fun b => outJoin_rest (out := outBlocks out) a c ⟨_, _⟩
  have h3 : ∀ an : Anc, outJoin (outBlocks (B := B) (Anc := Anc) out) a c (.inr an) =
      c ⟨.inr an, fun _ h => Sum.inl_ne_inr h⟩ := fun an =>
    outJoin_rest (out := outBlocks out) a c ⟨_, _⟩
  simp only [h1, h2, h3, outJoin_out, outJoin_rest]
  ring

/-- **The reduced state of an encoded state on the blocks of `out`** is the encoder of these
blocks conjugating the reduced state of the encoded state on `out`, when the encoders of the
blocks of `out` are isometries and the projection of every encoder fixes the state. -/
theorem outTrace_enc (out : O ↪ Q) {ω : Q → Matrix (B → F2) F2 ℂ} {ψ : (Q → F2) → ℂ}
    (hiso : ∀ o, (ω (out o))ᴴ * ω (out o) = 1)
    (hω : ∀ q, ManyBody.placeAt (X := fun _ : Q => F2) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) :
    outTrace (outBlocks (B := B) (Anc := Anc) out)
        (vecMulVec (enc ω *ᵥ ψ) (star (enc ω *ᵥ ψ))) =
      blocksEnc (fun o => ω (out o)) * outTrace out (vecMulVec ψ (star ψ)) *
        (blocksEnc (fun o => ω (out o)))ᴴ :=
  outTrace_mulVec_eq _ out (enc_outJoin out ω) (conjTranspose_blocksEnc_mul hiso)
    (by rw [conjTranspose_enc_mul_enc, piKronecker_mulVec_eq_self _ ψ hω])

end Blocks

/-! ### The state of a record of locations -/

section RecState

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The state of the records of a flat circuit with given outcomes per position**: the sum of
the branch states `K ρ K†` over the records whose outcomes per position are `u` is the branch
operator per position conjugating `ρ`. -/
theorem sum_branchOp_conj (c : _root_.FlatCircuit Q) (u : ℕ → F2)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ r with ∀ n < c.length, posRecord c r n = u n,
        _root_.FlatCircuit.branchOp c r * ρ * (_root_.FlatCircuit.branchOp c r)ᴴ =
      posOp c u * ρ * (posOp c u)ᴴ := by
  induction c generalizing u ρ with
  | nil =>
    have : IsEmpty (Fin (_root_.FlatCircuit.numMeas ([] : _root_.FlatCircuit Q))) :=
      Fin.isEmpty'
    rw [Finset.filter_true_of_mem fun _ _ n hn => absurd hn (Nat.not_lt_zero n),
      Fintype.sum_unique]
    rfl
  | cons i c ih =>
    cases i with
    | gate g =>
      have hcond : ∀ r : Fin (_root_.FlatCircuit.numMeas c) → F2,
          (∀ n < (CircuitInstr.gate g :: c).length, posRecord (.gate g :: c) r n = u n) ↔
            u 0 = 0 ∧ ∀ n < c.length, posRecord c r n = u (n + 1) := by
        intro r
        constructor
        · intro h
          refine ⟨(h 0 (by simp)).symm.trans (posRecord_gate_zero g c r), fun n hn => ?_⟩
          rw [← posRecord_gate_succ g c r n]
          exact h (n + 1) (by simpa using hn)
        · rintro ⟨h0, h⟩ n hn
          rcases n with _ | n
          · rw [posRecord_gate_zero, h0]
          · rw [posRecord_gate_succ]
            exact h n (by simpa using hn)
      rw [sum_filter]
      trans ∑ r : Fin (_root_.FlatCircuit.numMeas c) → F2, if (u 0 = 0 ∧
          ∀ n < c.length, posRecord c r n = u (n + 1)) then
            _root_.FlatCircuit.branchOp c r * (g.toMatrix * ρ * g.toMatrixᴴ) *
              (_root_.FlatCircuit.branchOp c r)ᴴ else 0
      · refine sum_congr rfl fun r _ => if_congr (hcond r) ?_ rfl
        change _root_.FlatCircuit.branchOp c r * g.toMatrix * ρ *
          (_root_.FlatCircuit.branchOp c r * g.toMatrix)ᴴ = _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      by_cases h0 : u 0 = 0
      · simp only [h0, true_and]
        rw [← sum_filter, ih]
        simp [posOp, instrMat, h0, Matrix.mul_assoc]
      · simp [h0, posOp, instrMat]
    | mpp P =>
      have hcond : ∀ r : Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2,
          (∀ n < (CircuitInstr.mpp P :: c).length, posRecord (.mpp P :: c) r n = u n) ↔
            r (0 : Fin (_root_.FlatCircuit.numMeas c + 1)) = u 0 ∧
              ∀ n < c.length, posRecord c (fun m : Fin (_root_.FlatCircuit.numMeas c) =>
                r m.succ) n = u (n + 1) := by
        intro r
        constructor
        · intro h
          refine ⟨?_, fun n hn => ?_⟩
          · have := h 0 (by simp)
            rwa [posRecord_mpp_zero] at this
          · have := h (n + 1) (by simpa using hn)
            rwa [posRecord_mpp_succ] at this
        · rintro ⟨h0, h⟩ n hn
          rcases n with _ | n
          · rw [posRecord_mpp_zero]
            exact h0
          · rw [posRecord_mpp_succ]
            exact h n (by simpa using hn)
      let e : (Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2) ≃
          F2 × (Fin (_root_.FlatCircuit.numMeas c) → F2) :=
        (Fin.consEquiv fun _ : Fin (_root_.FlatCircuit.numMeas c + 1) => F2).symm
      rw [sum_filter, Fintype.sum_equiv e _ (fun p => if p.1 = u 0 ∧
          ∀ n < c.length, posRecord c p.2 n = u (n + 1) then
            _root_.FlatCircuit.branchOp c p.2 *
              (Pauli.measProj P p.1 * ρ * (Pauli.measProj P p.1)ᴴ) *
              (_root_.FlatCircuit.branchOp c p.2)ᴴ else 0)
          fun r => ?_, Fintype.sum_prod_type, Fintype.sum_eq_single (u 0)]
      · simp only [true_and, ← sum_filter]
        rw [ih]
        simp only [posOp, instrMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      · intro b hb
        exact sum_eq_zero fun r _ => ite_eq_right_iff.2 fun h => absurd h.1 hb
      · refine if_congr (hcond r) ?_ rfl
        change _root_.FlatCircuit.branchOp c _ * Pauli.measProj P _ * ρ *
          (_root_.FlatCircuit.branchOp c _ * Pauli.measProj P _)ᴴ = _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rfl

end RecState
end FTQCLean.Tower.Noiseless

namespace FTQCLean.Tower

open Noiseless

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- **The state of a record of locations is pure**: it is the projection onto the branch of
the record applied to `|0…0⟩`, unnormalized. -/
theorem recState_eq_vecMulVec (s : P.Loc → F2) :
    P.recState s = vecMulVec (P.locOp s *ᵥ Pi.single 0 1) (star (P.locOp s *ᵥ Pi.single 0 1)) := by
  rw [recState, filter_congr fun r _ => P.locRecord_eq_iff r s, sum_branchOp_conj,
    ← locOp_eq_posOp, ρ₀, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

end Frag

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

namespace IsLogical

variable (H : G.IsLogical)

/-- **The invariant of the simulation with its finished output blocks**, for the list `ℓ` of the
locations still to come: the invariant `Inv`, with the same discarded qubits and encoders, and
for every qubit `q` acted on by some location, by none of `ℓ`, and never measured, the block of
`q` is not discarded and is encoded by `H.enc (f q)`. -/
def InvOut (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ) (Φ : (G.EncQ C → F2) → ℂ)
    (ψ : (C.Q → F2) → ℂ) : Prop :=
  ℓ.Nodup ∧
  (∀ q, ℓ.Pairwise fun l l' => q ∈ (C.frag.op l).support → q ∈ (C.frag.op l').support →
      Kind.MayPrecede (C.frag.op l).kind (C.frag.op l').kind) ∧
  ∃ (D : Finset (G.EncQ C)) (ω : C.Q → Matrix (G.B → F2) F2 ℂ), EncState D ω c Φ ψ ∧
    (∀ q b, (.inl (q, b) : G.EncQ C) ∈ D →
      (∀ L ∈ ℓ, q ∉ (C.frag.op L).support) ∧ ∀ z w, ω q z w ≠ 0 → z = 0) ∧
    (∀ L a, (.inr (L, a) : G.EncQ C) ∈ D → L ∉ ℓ) ∧
    (∀ q L, ℓ.find? (fun L => q ∈ (C.frag.op L).support) = some L →
      ω q = if (C.frag.op L).kind.IsPrep then freshEnc G.B else H.enc (f q)) ∧
    (∀ q, ManyBody.placeAt (X := fun _ : C.Q => F2) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) ∧
    (∀ q L, ℓ.find? (fun L => q ∈ (C.frag.op L).support) = some L →
      (C.frag.op L).kind.IsPrep → f q = 0) ∧
    ∀ q, (∀ L ∈ ℓ, q ∉ (C.frag.op L).support) → (∃ L, q ∈ (C.frag.op L).support) →
      (∀ L, q ∈ (C.frag.op L).support → ¬(C.frag.op L).kind.IsMeas) →
        (∀ b, (.inl (q, b) : G.EncQ C) ∉ D) ∧ ω q = H.enc (f q)

/-- The invariant with its output blocks holds initially for a well-formed circuit. -/
theorem invOut_init (hC : C.frag.WellFormed) :
    H.InvOut C.frag.order (fun _ => 0) 1 (vac (G.EncQ C)) (vac C.Q) := by
  obtain ⟨h1, h2, D, ω, hE, hI1, hI2, hI3, hI4, hI5⟩ := H.inv_init hC
  exact ⟨h1, h2, D, ω, hE, hI1, hI2, hI3, hI4, hI5, fun q hq ⟨L, hL⟩ =>
    absurd hL (hq L (C.frag.mem_order L))⟩

/-- **The invariant with its output blocks is preserved by the rectangle of the next
location.** -/
theorem invOut_step (L : C.Loc) (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ)
    (Φ : (G.EncQ C → F2) → ℂ) (ψ : (C.Q → F2) → ℂ) (x : G.RectLoc (C.frag.op L).kind → F2)
    (h : H.InvOut (L :: ℓ) f c Φ ψ) :
    H.InvOut ℓ (G.frameStep C L f x).1 (c * H.wt L f x) (G.rectOp C L x *ᵥ Φ)
      ((C.frag.op L).locMat (G.frameStep C L f x).2 *ᵥ ψ) := by
  obtain ⟨hnd, hpw, D, ω, hE, hI1, hI2, hI3, hI4, hI5, hI6⟩ := h
  have hLsupp : ∀ j, (C.frag.op L).qubit j ∈ (C.frag.op L).support :=
    fun j => mem_map_of_mem _ (mem_univ j)
  have hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then freshEnc G.B
      else H.enc (f ((C.frag.op L).qubit j)) :=
    fun j => hI3 _ L (List.find?_cons_of_pos (by simpa using hLsupp j))
  have hD : ∀ s, G.embGate C L s ∉ D := by
    rintro (⟨j, b⟩ | a) hs
    · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp j)
    · exact hI2 L (.inl a) hs List.mem_cons_self
  have hDec : ∀ j s, G.embEC C L j s ∉ D := by
    rintro j (b | e) hs
    · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp _)
    · exact hI2 L _ hs List.mem_cons_self
  have hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
      ManyBody.placeAt (X := fun _ : C.Q => F2) ((C.frag.op L).qubit j) freshProj *ᵥ ψ = ψ := by
    intro hp j
    have := hI4 ((C.frag.op L).qubit j)
    rwa [hin j, ite_eq_left hp, conjTranspose_freshEnc_mul] at this
  have hzero : (C.frag.op L).kind.IsPrep → ∀ j, f ((C.frag.op L).qubit j) = 0 :=
    fun hp j => hI5 _ L (List.find?_cons_of_pos (by simpa using hLsupp j)) hp
  obtain ⟨D', ω', hE', hsub, hnew, hval, hoff⟩ := H.rect_step L f x hE hin hD hDec hfresh hzero
  have hmeasLast : (C.frag.op L).kind.IsMeas → ∀ j, ∀ L' ∈ ℓ,
      (C.frag.op L).qubit j ∉ (C.frag.op L').support := fun hm j L' hL' hq =>
    ((List.pairwise_cons.1 (hpw _)).1 L' hL' (hLsupp j) hq).2 hm
  have hnotL : ∀ q, q ∉ (C.frag.op L).support → ¬∃ j, (C.frag.op L).qubit j = q :=
    fun q hq ⟨j, hj⟩ => hq (hj ▸ hLsupp j)
  refine ⟨(List.nodup_cons.1 hnd).2, fun q => (List.pairwise_cons.1 (hpw q)).2, D', ω', hE',
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q b hqb
    by_cases hold : (.inl (q, b) : G.EncQ C) ∈ D
    · obtain ⟨h1, h2⟩ := hI1 q b hold
      refine ⟨fun L' hL' => h1 L' (List.mem_cons_of_mem _ hL'), ?_⟩
      rw [hoff q (hnotL q (h1 L List.mem_cons_self))]
      exact h2
    · rcases hnew _ hqb hold with ⟨a, ha⟩ | ⟨hm, j, b', hj⟩
      · exact absurd ha Sum.inl_ne_inr
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        refine ⟨hmeasLast hm j, ?_⟩
        rw [hval j, ite_eq_left hm]
        exact H.measEnc_zero _ _
  · intro L' a ha hL'
    by_cases hold : (.inr (L', a) : G.EncQ C) ∈ D
    · exact hI2 L' a hold (List.mem_cons_of_mem _ hL')
    · rcases hnew _ ha hold with ⟨a', ha'⟩ | ⟨-, j, b', hj⟩
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at ha'
        exact (List.nodup_cons.1 hnd).1 (ha'.1 ▸ hL')
      · exact Sum.inr_ne_inl hj
  · intro q L' hL'
    have hL'mem := List.mem_of_find?_eq_some hL'
    have hqL' : q ∈ (C.frag.op L').support := by simpa using List.find?_some hL'
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      obtain ⟨hp, hm⟩ := (List.pairwise_cons.1 (hpw _)).1 L' hL'mem (hLsupp j) hqL'
      rw [hval j, ite_eq_right hm, ite_eq_right hp]
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      rw [hoff q hq, frameStep_fst_of_not _ _ _ _ hq]
      exact hI3 q L' (by rw [List.find?_cons_of_neg (by simpa using hqL)]; exact hL')
  · intro q
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      rw [hval j]
      by_cases hm : (C.frag.op L).kind.IsMeas
      · rw [ite_eq_left hm, mulVec_mulVec, Op.locMat_eq_placeAlong, ← Op.placeAlong_placeAt,
          ← ManyBody.placeAlong_mul, H.measEnc_proj _ hm]
      · rw [ite_eq_right hm, H.enc_isometry, ManyBody.placeAt_one, one_mulVec]
    · have hc : Commute (ManyBody.placeAt (X := fun _ : C.Q => F2) q ((ω q)ᴴ * ω q))
          ((C.frag.op L).locMat (G.frameStep C L f x).2) := by
        rw [Op.locMat_eq_placeAlong, ManyBody.placeAt]
        refine ManyBody.commute_placeAlong_of_disjoint _ ?_ _ _
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨u, -, rfl⟩ := mem_map.1 h1
        obtain ⟨j, -, hj⟩ := mem_map.1 h2
        exact hq ⟨j, hj⟩
      rw [hoff q hq, mulVec_mulVec, hc.eq, ← mulVec_mulVec, hI4 q]
  · intro q L' hL' hp'
    have hL'mem := List.mem_of_find?_eq_some hL'
    have hqL' : q ∈ (C.frag.op L').support := by simpa using List.find?_some hL'
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      exact absurd hp' ((List.pairwise_cons.1 (hpw _)).1 L' hL'mem (hLsupp j) hqL').1
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      rw [frameStep_fst_of_not _ _ _ _ hq]
      exact hI5 q L' (by rw [List.find?_cons_of_neg (by simpa using hqL)]; exact hL') hp'
  · intro q hℓ hact hnm
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j₀, rfl⟩ := hq
      have hm := hnm L (hLsupp j₀)
      refine ⟨fun b hb => ?_, by rw [hval j₀, ite_eq_right hm]⟩
      by_cases hold : (.inl ((C.frag.op L).qubit j₀, b) : G.EncQ C) ∈ D
      · exact (hI1 _ b hold).1 L List.mem_cons_self (hLsupp j₀)
      · rcases hnew _ hb hold with ⟨a, ha⟩ | ⟨hm', -⟩
        · exact Sum.inl_ne_inr ha
        · exact hm hm'
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      obtain ⟨h1, h2⟩ := hI6 q (fun L' hL' => (List.mem_cons.1 hL').elim (fun h => h ▸ hqL)
        (hℓ L')) hact hnm
      refine ⟨fun b hb => ?_, by rw [hoff q hq, h2, frameStep_fst_of_not _ _ _ _ hq]⟩
      rcases hnew _ hb (h1 b) with ⟨a, ha⟩ | ⟨-, j, b', hj⟩
      · exact Sum.inl_ne_inr ha
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
        exact hq ⟨j, hj.1.symm⟩

theorem listOp_append_singleton {ι m : Type} [Fintype m] [DecidableEq m] (M : ι → Matrix m m ℂ)
    (ℓ : List ι) (i : ι) : listOp M (ℓ ++ [i]) = M i * listOp M ℓ := by
  simp [listOp]

/-- The invariant with its output blocks after the rectangles of the first `n` locations of `C`,
along the record `s` of the encoded circuit: the decoder frames after these rectangles, the
branch of the encoded circuit and the branch of `C` at the decoded record. -/
theorem invOut_take (hC : C.frag.WellFormed) (s : G.EncLoc C → F2) :
    ∀ n ≤ C.frag.order.length, ∃ c, H.InvOut (C.frag.order.drop n)
      (decState s (C.frag.order.take n)).1 c
      (listOp (fun L => G.rectOp C L (G.rectRec C s L)) (C.frag.order.take n) *ᵥ vac (G.EncQ C))
      (listOp (fun L => (C.frag.op L).locMat (G.decode C s L)) (C.frag.order.take n) *ᵥ
        vac C.Q)
  | 0, _ => ⟨1, by
    simp only [List.drop_zero, List.take_zero, decState, List.foldl_nil, listOp_nil, one_mulVec]
    exact H.invOut_init hC⟩
  | n + 1, hn => by
    have hn' : n < C.frag.order.length := hn
    obtain ⟨c, hc⟩ := invOut_take hC s n hn'.le
    rw [List.drop_eq_getElem_cons hn'] at hc
    have hst := H.invOut_step _ _ _ _ _ _ (G.rectRec C s C.frag.order[n]) hc
    have hdec : (G.frameStep C C.frag.order[n] (decState s (C.frag.order.take n)).1
        (G.rectRec C s C.frag.order[n])).2 = G.decode C s C.frag.order[n] := by
      rw [decode_eq, frameStep_snd, decFin, preLoc, List.takeWhile_ne_getElem C.frag.nodup hn']
      rfl
    have hf : (decState s (C.frag.order.take (n + 1))).1 = (G.frameStep C C.frag.order[n]
        (decState s (C.frag.order.take n)).1 (G.rectRec C s C.frag.order[n])).1 := by
      rw [take_succ_order hn', decState_append]
      rfl
    rw [hdec, ← hf] at hst
    have hl : ∀ {m : Type} [Fintype m] [DecidableEq m] (M : C.Loc → Matrix m m ℂ),
        listOp M (C.frag.order.take (n + 1)) = M C.frag.order[n] * listOp M (C.frag.order.take n) :=
      fun M => by rw [take_succ_order hn', listOp_append_singleton]
    refine ⟨c * H.wt C.frag.order[n] (decState s (C.frag.order.take n)).1
      (G.rectRec C s C.frag.order[n]), ?_⟩
    rw [hl, hl, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hst

/-- **The joint state of the output blocks of the fault-free encoded circuit** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`,
§3). Let `C` be well formed and let `out` designate qubits of `C` that are acted on and never
measured. At every record `s` of `G.compile C`, with `Φ` the branch of `G.compile C` and `ψ` the
branch of `C` at the decoded record `G.decode C s`, there is a weight `c` with
`‖Φ‖² = c ‖ψ‖²` such that the reduced state of `Φ` on the blocks of all the qubits `out o` is
`c` times the reduced state of `ψ` on the qubits `out o`, each encoded by the encoder `H.enc` of
the logical gadgets with the frame of its block tracked by the decoder at the end of `s`. -/
theorem exists_outTrace_compile (hC : C.frag.WellFormed) {O : Type} [Fintype O] [DecidableEq O]
    (out : O ↪ C.Q) (hact : ∀ o, ∃ L, out o ∈ (C.frag.op L).support)
    (hnm : ∀ o L, out o ∈ (C.frag.op L).support → ¬(C.frag.op L).kind.IsMeas)
    (s : G.EncLoc C → F2) :
    ∃ c : ℝ, nsq ((G.compile C).frag.locOp s *ᵥ vac (G.EncQ C)) =
        c * nsq (C.frag.locOp (G.decode C s) *ᵥ vac C.Q) ∧
      outTrace (outBlocks (B := G.B) (Anc := C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)) out)
          (vecMulVec ((G.compile C).frag.locOp s *ᵥ vac (G.EncQ C))
            (star ((G.compile C).frag.locOp s *ᵥ vac (G.EncQ C)))) =
        (c : ℂ) • (blocksEnc (fun o => H.enc ((decState s C.frag.order).1 (out o))) *
          outTrace out (vecMulVec (C.frag.locOp (G.decode C s) *ᵥ vac C.Q)
            (star (C.frag.locOp (G.decode C s) *ᵥ vac C.Q))) *
          (blocksEnc (fun o => H.enc ((decState s C.frag.order).1 (out o))))ᴴ) := by
  obtain ⟨c, -, -, D, ω, hE, hI1, -, -, hI4, -, hI6⟩ :=
    H.invOut_take hC s C.frag.order.length le_rfl
  rw [List.drop_length] at hI1 hI6
  rw [List.take_length] at hE hI4 hI6
  have hvan := vanishOff_enc ω (listOp (fun L => (C.frag.op L).locMat (G.decode C s L))
    C.frag.order *ᵥ vac C.Q) D fun q b hqb => (hI1 q b hqb).2
  have hout : ∀ o, (∀ b, (.inl (out o, b) : G.EncQ C) ∉ D) ∧
      ω (out o) = H.enc ((decState s C.frag.order).1 (out o)) := fun o =>
    hI6 (out o) (fun _ h => absurd h List.not_mem_nil) (hact o) (hnm o)
  have hΦ : (G.compile C).frag.locOp s = listOp (fun L => G.rectOp C L (G.rectRec C s L))
      C.frag.order := G.locOp_compile C s
  have hψ : C.frag.locOp (G.decode C s) =
      listOp (fun L => (C.frag.op L).locMat (G.decode C s L)) C.frag.order := rfl
  rw [hΦ, hψ]
  refine ⟨c, hE.nsq_eq hvan hI4, (hE.outTrace_eq hvan _ fun x => (hout x.1).1 x.2).trans ?_⟩
  rw [outTrace_enc out (fun o => by rw [(hout o).2, H.enc_isometry]) hI4]
  simp only [(hout _).2]

end IsLogical

end Gadgets

namespace Gadgets.Unenc

/-- The input blocks of one step of unencoding are the blocks of the output qubits. -/
theorem stepInp_eq_outBlocks {G : Gadgets} {Out O : Type} [Fintype O] [DecidableEq O]
    (X : OutCirc Out O) : stepInp (G := G) X = outBlocks X.out := rfl

end Gadgets.Unenc

end FTQCLean.Tower
