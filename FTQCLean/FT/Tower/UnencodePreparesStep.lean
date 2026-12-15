/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodePrepares
import FTQCLean.FT.Tower.Noiseless.OutJoint
import FTQCLean.FT.Tower.UnencodeDecodeState
import FTQCLean.FT.Tower.UnencodeRecords
import FTQCLean.ForMathlib.Fintype.SumArrow

/-!
# One step of unencoding preserves the preparation property

A tracking rule `fr` of a circuit `Y` with designated output qubits *prepares* `ρ`
(`OutCirc.Prepares`) when, at every record `s`, the state of the output qubits corrected by the
frame `fr s` is the probability of `s` times `ρ`. This file shows that one step of unencoding
(`Gadgets.Unenc.step`) preserves this property, with the tracking rule of the step (`frStep`) plus
`fr` on the decoded record (`Gadgets.Unenc.prepares_step`), so that by induction on the level the
circuit of preparation and unencoding at every level prepares the state of its logical circuit
(`Gadgets.Unenc.prepares_lev`; Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502 and
Figure `fig:FTprep`; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5).

The proof follows the branch vector of a record `s` of `U.step Y`:

* the branch operator is the Kronecker product of the branch operators of the copies of the
  decoding gadget, placed on their qubits, after the branch operator of the encoded circuit
  (`Gadgets.Unenc.locOp_step`, from `Frag.locOp_glue` and `Frag.locOp_par`);
* the copies act on the output blocks of the encoded circuit and on fresh ancillas, so the state
  on their qubits is the joint state of the output blocks with fresh ancillas
  (`Noiseless.outTrace_zeroExt_mulVec`), which is the encoded state of the output qubits of `Y`
  at the decoded record (`Gadgets.IsLogical.exists_outTrace_compile`);
* each copy maps its encoded block to its output qubit with the Pauli operator of the frame read
  from its record and its other qubits discarded in a junk state
  (`Gadgets.Unenc.IsLogicalDecoding`), so the state of the output qubits of the step is a
  multiple of the state of the output qubits of `Y` with the Pauli operator of `frStep`
  (`Gadgets.Unenc.exists_outTrace_recState_step`, through
  `Noiseless.outTrace_mul_mul_of_apply_outJoin`);
* the correction by `frStep` cancels that Pauli operator, the preparation property of `Y` at the
  decoded record gives `ρ`, and the scalar is fixed by taking traces
  (`OutCirc.trace_outTrace_outState`).

The preparation property is pointwise in the record: no sum over records is needed.

## Main definitions

* `FTQCLean.Tower.Noiseless.copyKron`, `FTQCLean.Tower.Noiseless.copyCol`: Kronecker products of
  matrices on copies of a register.
* `FTQCLean.Tower.Noiseless.zeroExt`: fresh ancillas.

## Main statements

* `FTQCLean.Tower.Frag.locOp_glue`, `FTQCLean.Tower.Frag.locOp_par`: branch operators of glued and
  parallel fragments.
* `FTQCLean.Tower.Frag.sum_recLaw_glue`, `FTQCLean.Tower.Frag.recLaw_inl_ne_zero_of_glue`: the
  record law of the first fragment of a glued pair is a marginal of that of the pair.
* `FTQCLean.Tower.Frag.adm_glue_inl`, `FTQCLean.Tower.Frag.adm_glue_inr`: faults of a glued pair
  restricted to each fragment.
* `FTQCLean.Tower.Gadgets.Unenc.exists_outTrace_recState_step`: the reduced output state of one
  step of unencoding.
* `FTQCLean.Tower.Gadgets.Unenc.prepares_step`: one step of unencoding preserves the preparation
  property.
* `FTQCLean.Tower.Gadgets.Unenc.prepares_lev`: the preparation property at every level.
* `FTQCLean.Tower.Noiseless.hadamard_inr_mulVec_zeroExt`,
  `FTQCLean.Tower.Noiseless.nsq_measProj_hadamard_zeroExt`: preparation of `|+⟩` and measurement
  of `Z` on a fresh qubit give either outcome with probability `1/2`.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

namespace Noiseless

/-! ### Kronecker products over copies -/

section Copies

variable {O Z Z' : Type} [Fintype O] [DecidableEq O] [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z']

/-- **The Kronecker product over copies**: the matrix `K o` on the copy `o` of the register `Z`,
for every `o`, on the register `O × Z`. -/
noncomputable def copyKron (K : O → Matrix (Z → F2) (Z' → F2) ℂ) :
    Matrix (O × Z → F2) (O × Z' → F2) ℂ :=
  Matrix.of fun a x => ∏ o, K o (fun z => a (o, z)) (fun z => x (o, z))

/-- **The Kronecker product over copies with one column index per copy**: the matrix `K o` from
`γ` to the copy `o` of the register `Z`. The encoder of blocks `blocksEnc` is the case
`γ = F2`. -/
noncomputable def copyCol {γ : Type} (K : O → Matrix (Z → F2) γ ℂ) :
    Matrix (O × Z → F2) (O → γ) ℂ :=
  Matrix.of fun a x => ∏ o, K o (fun z => a (o, z)) (x o)

/-- A sum over the configurations of `O × Z'` of a product over the copies is the product over
the copies of the sums. -/
theorem sum_prod_copy (f : O → (Z' → F2) → ℂ) :
    ∑ x : O × Z' → F2, ∏ o, f o (fun z => x (o, z)) = ∏ o, ∑ w : Z' → F2, f o w := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry O Z' F2) _ _ fun _ => rfl

/-- Kronecker products over copies multiply copywise. -/
theorem copyKron_mul_copyCol {γ : Type} (K : O → Matrix (Z → F2) (Z' → F2) ℂ)
    (L : O → Matrix (Z' → F2) γ ℂ) : copyKron K * copyCol L = copyCol fun o => K o * L o := by
  ext a y
  simp only [copyKron, copyCol, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact sum_prod_copy fun o w => K o (fun z => a (o, z)) w * L o w (y o)

theorem copyKron_mul {Z'' : Type} [Fintype Z''] [DecidableEq Z'']
    (K : O → Matrix (Z → F2) (Z' → F2) ℂ) (L : O → Matrix (Z' → F2) (Z'' → F2) ℂ) :
    copyKron K * copyKron L = copyKron fun o => K o * L o := by
  ext a y
  simp only [copyKron, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact sum_prod_copy fun o w => K o (fun z => a (o, z)) w * L o w (fun z => y (o, z))

theorem copyKron_one : copyKron (fun _ : O => (1 : Matrix (Z → F2) (Z → F2) ℂ)) = 1 := by
  ext a x
  simp only [copyKron, of_apply, Matrix.one_apply, prod_boole, mem_univ, true_implies]
  refine if_congr ⟨fun h => funext fun p => ?_, fun h o => by rw [h]⟩ rfl rfl
  exact congrFun (h p.1) p.2

theorem conjTranspose_copyKron (K : O → Matrix (Z → F2) (Z' → F2) ℂ) :
    (copyKron K)ᴴ = copyKron fun o => (K o)ᴴ := by
  ext a x
  simp [copyKron, star_prod]

/-- **A matrix on one copy** is the Kronecker product with the identity on the other copies. -/
theorem placeAlong_mk_eq_copyKron (i : O) (A : Matrix (Z → F2) (Z → F2) ℂ) :
    ManyBody.placeAlong (X := fun _ : O × Z => F2) ⟨Prod.mk i, Prod.mk_right_injective i⟩ A =
      copyKron (Function.update (fun _ => 1) i A) := by
  ext σ τ
  rw [ManyBody.placeAlong_apply, copyKron, of_apply, Fintype.prod_eq_mul_prod_compl i,
    Function.update_self]
  have hrest : ∏ o ∈ {i}ᶜ, Function.update (fun _ : O => (1 : Matrix (Z → F2) (Z → F2) ℂ)) i A o
      (fun z => σ (o, z)) (fun z => τ (o, z)) =
      ∏ o ∈ ({i}ᶜ : Finset O), if (fun z => σ (o, z)) = fun z => τ (o, z) then 1 else 0 := by
    refine prod_congr rfl fun o ho => ?_
    rw [Function.update_of_ne (by simpa using ho), Matrix.one_apply]
  rw [hrest, prod_boole]
  by_cases h : ∀ v, (∀ u, (⟨Prod.mk i, Prod.mk_right_injective i⟩ : Z ↪ O × Z) u ≠ v) →
      σ v = τ v
  · rw [ite_eq_left h, ite_eq_left fun o ho => funext fun z => h (o, z) fun u hu => by
      simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at hu
      exact (mem_compl.1 ho) (by simp [hu.1])]
    rw [mul_one]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun v hv => ?_, mul_zero]
    have hvi : v.1 ≠ i := fun hv' => hv v.2 (by
      simp only [Function.Embedding.coeFn_mk]
      exact Prod.ext hv'.symm rfl)
    exact congrFun (h' v.1 (by simpa using hvi)) v.2

end Copies

/-! ### Fresh ancillas and reduced states -/

section ZeroExt

variable {E R O Z₁ Z₂ : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]

/-- **Fresh ancillas**: the isometry extending a configuration of `Z₁` by `0` on `Z₂`. -/
noncomputable def zeroExt : Matrix (Z₁ ⊕ Z₂ → F2) (Z₁ → F2) ℂ :=
  Matrix.of fun a x => if (∀ z, a (Sum.inl z) = x z) ∧ ∀ u, a (Sum.inr u) = 0 then 1 else 0

theorem conjTranspose_zeroExt_mul :
    (zeroExt (Z₁ := Z₁) (Z₂ := Z₂))ᴴ * zeroExt (Z₁ := Z₁) (Z₂ := Z₂) = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Gadgets.Unenc.sum_eq_sum_elim_zero]
  · simp only [zeroExt, conjTranspose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      implies_true, and_true, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [implies_true, ite_true, star_one, one_mul]
      exact if_congr ⟨fun h => funext h, fun h z => congrFun h z⟩ rfl rfl
    · intro b _ hb
      rw [ite_eq_right_iff.2 fun h => absurd (funext h) hb, star_zero, zero_mul]
    · exact fun h => absurd (mem_univ x) h
  · rintro a ⟨u, hu⟩
    simp only [zeroExt, of_apply, conjTranspose_apply]
    rw [ite_eq_right_iff.2 fun h => absurd (h.2 u) hu, star_zero, zero_mul]

theorem zeroExt_mulVec_apply (Φ : (Z₁ → F2) → ℂ) (σ : Z₁ ⊕ Z₂ → F2) :
    (zeroExt *ᵥ Φ) σ = if ∀ u, σ (Sum.inr u) = 0 then Φ (fun z => σ (Sum.inl z)) else 0 := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (fun z => σ (Sum.inl z))]
  · simp only [zeroExt, of_apply, implies_true, true_and]
    split_ifs <;> simp
  · intro b _ hb
    simp only [zeroExt, of_apply]
    rw [ite_eq_right_iff.2 fun h => absurd (funext fun z => (h.1 z).symm) hb, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- An operator placed on the first summand of a register, applied to `|0…0⟩`, is its value on
`|0…0⟩` extended by fresh ancillas. -/
theorem placeAlong_inl_mulVec_vac (K : Matrix (E → F2) (E → F2) ℂ) :
    ManyBody.placeAlong (X := fun _ : E ⊕ R => F2) Function.Embedding.inl K *ᵥ Pi.single 0 1 =
      zeroExt *ᵥ (K *ᵥ Pi.single 0 1) := by
  funext σ
  rw [placeAlong_mulVec_single, zeroExt_mulVec_apply]
  refine if_congr ⟨fun h u => h (Sum.inr u) fun _ hv => Sum.inl_ne_inr hv, fun h v hv => ?_⟩
    rfl rfl
  rcases v with v | v
  · exact absurd rfl (hv v)
  · exact h v

theorem inl_notMem_range {β : O × Z₁ ↪ E} {e : O × (Z₁ ⊕ Z₂) ↪ E ⊕ R}
    (he₁ : ∀ o b, e (o, Sum.inl b) = Sum.inl (β (o, b)))
    (he₂ : ∀ o u, ∃ r, e (o, Sum.inr u) = Sum.inr r) (q : OutRest β) :
    ∀ i, e i ≠ Sum.inl q.val := by
  rintro ⟨o, b | u⟩ h
  · rw [he₁] at h
    exact q.property (o, b) (Sum.inl_injective h)
  · obtain ⟨r, hr⟩ := he₂ o u
    rw [hr] at h
    exact Sum.inr_ne_inl h

/-- **The reduced state with fresh ancillas.** Let `e` place the copies of a block `Z₁` and
ancillas `Z₂` into the register `E ⊕ R`, the blocks into `E` along `β` and the ancillas into
`R`. The reduced state on the image of `e` of a state of `E` with fresh qubits `R` is the reduced
state on the blocks with fresh ancillas on every copy. -/
theorem outTrace_zeroExt_mulVec (β : O × Z₁ ↪ E) (e : O × (Z₁ ⊕ Z₂) ↪ E ⊕ R)
    (he₁ : ∀ o b, e (o, Sum.inl b) = Sum.inl (β (o, b)))
    (he₂ : ∀ o u, ∃ r, e (o, Sum.inr u) = Sum.inr r) (Φ : (E → F2) → ℂ) :
    outTrace e (vecMulVec (zeroExt *ᵥ Φ) (star (zeroExt *ᵥ Φ))) =
      copyKron (fun _ => zeroExt) * outTrace β (vecMulVec Φ (star Φ)) *
        (copyKron fun _ : O => (zeroExt : Matrix (Z₁ ⊕ Z₂ → F2) (Z₁ → F2) ℂ))ᴴ := by
  refine outTrace_mulVec_eq e β (R := Matrix.of fun (c : OutRest e → F2) (y : OutRest β → F2) =>
      if (∀ q : OutRest β, c ⟨Sum.inl q.val, inl_notMem_range he₁ he₂ q⟩ = y q) ∧
        ∀ r : OutRest e, (∃ r', r.val = Sum.inr r') → c r = 0 then 1 else 0) ?_ ?_ ?_
  · intro a c x y
    simp only [zeroExt, copyKron, of_apply, prod_boole, mem_univ, true_implies,
      ite_zero_mul_ite_zero, mul_one]
    refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun o => ⟨fun b => ?_, fun u => ?_⟩, fun q => ?_,
      fun r ⟨r', hr⟩ => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨fun q => ?_, fun r => ?_⟩⟩ rfl rfl
    · have h := h1 (β (o, b))
      rw [← he₁, outJoin_out, outJoin_out] at h
      exact h
    · obtain ⟨r, hr⟩ := he₂ o u
      have h := h2 r
      rw [← hr, outJoin_out] at h
      exact h
    · exact (outJoin_rest a c ⟨_, inl_notMem_range he₁ he₂ q⟩).symm.trans
        ((h1 q.val).trans (outJoin_rest x y q))
    · have h := h2 r'
      rw [← hr, outJoin_rest] at h
      exact h
    · by_cases hq : ∃ i, β i = q
      · obtain ⟨⟨o, b⟩, rfl⟩ := hq
        rw [← he₁, outJoin_out, outJoin_out]
        exact (h1 o).1 b
      · have hq' : ∀ i, β i ≠ q := fun i hi => hq ⟨i, hi⟩
        exact (outJoin_rest a c ⟨_, inl_notMem_range he₁ he₂ ⟨q, hq'⟩⟩).trans
          ((h2 ⟨q, hq'⟩).trans (outJoin_rest x y ⟨q, hq'⟩).symm)
    · by_cases hr : ∃ i, e i = Sum.inr r
      · obtain ⟨⟨o, b | u⟩, hi⟩ := hr
        · rw [he₁] at hi
          exact absurd hi Sum.inl_ne_inr
        · rw [← hi, outJoin_out]
          exact (h1 o).2 u
      · have hr' : ∀ i, e i ≠ Sum.inr r := fun i hi => hr ⟨i, hi⟩
        exact (outJoin_rest a c ⟨_, hr'⟩).trans (h3 ⟨_, hr'⟩ ⟨r, rfl⟩)
  · rw [conjTranspose_copyKron, copyKron_mul]
    simp only [conjTranspose_zeroExt_mul]
    exact copyKron_one
  · rw [conjTranspose_zeroExt_mul, one_mulVec]

/-- **The Hadamard gate on a fresh qubit**: on a vector extended by `0` on the fresh qubits `Z₂`,
the Hadamard gate on the fresh qubit `r` leaves `2^{-1/2} ψ(τ)` at every configuration `τ ⊕ μ`
with `μ(u) = 0` for `u ≠ r`, whatever the bit of `r`. -/
theorem hadamard_inr_mulVec_zeroExt (ψ : (Z₁ → F2) → ℂ) (r : Z₂) (σ : Z₁ ⊕ Z₂ → F2) :
    (Clifford.hadamard (Sum.inr r : Z₁ ⊕ Z₂) *ᵥ (zeroExt (Z₂ := Z₂) *ᵥ ψ)) σ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        if ∀ u, u ≠ r → σ (Sum.inr u) = 0 then ψ (fun q => σ (Sum.inl q)) else 0 := by
  rw [mulVec, dotProduct]
  simp only [Clifford.hadamard, Qubit.onSite_apply]
  rw [Finset.sum_eq_single (Function.update σ (Sum.inr r) 0)]
  · rw [ite_eq_left fun i hi => (Function.update_of_ne hi _ _).symm, zeroExt_mulVec_apply]
    have hc : (∀ u, Function.update σ (Sum.inr r) 0 (Sum.inr u) = 0) ↔
        ∀ u, u ≠ r → σ (Sum.inr u) = 0 := by
      constructor
      · intro h u hu
        have h' := h u
        rwa [Function.update_of_ne (fun e => hu (Sum.inr_injective e))] at h'
      · intro h u
        by_cases hu : u = r
        · subst hu
          simp
        · rw [Function.update_of_ne (fun e => hu (Sum.inr_injective e))]
          exact h u hu
    have hq : (fun q => Function.update σ (Sum.inr r) 0 (Sum.inl q)) = fun q => σ (Sum.inl q) :=
      funext fun q => Function.update_of_ne Sum.inl_ne_inr _ _
    simp only [hc, hq, Function.update_self, Qubit.hadamard, Matrix.smul_apply, of_apply,
      ZMod.val_zero, mul_zero, pow_zero, smul_eq_mul, mul_one]
  · intro τ _ hτ
    split_ifs with h
    · have h0 : τ (Sum.inr r) ≠ 0 := fun h0 => hτ (by
        funext i
        by_cases hi : i = Sum.inr r
        · subst hi
          simp [h0]
        · rw [Function.update_of_ne hi]
          exact (h i hi).symm)
      rw [zeroExt_mulVec_apply, ite_eq_right fun h' => absurd (h' r) h0, mul_zero]
    · rw [zero_mul]
  · simp

/-- **Preparation of `|+⟩` and measurement of `Z` on a fresh qubit**: either outcome of the
measurement of `Z` on the fresh qubit `r`, after the Hadamard gate there, has probability `1/2`,
whatever the vector `ψ` of the other qubits. -/
theorem nsq_measProj_hadamard_zeroExt (ψ : (Z₁ → F2) → ℂ) (r : Z₂) (b : F2) :
    nsq (Pauli.measProj (Pauli.Z (Sum.inr r : Z₁ ⊕ Z₂)) b *ᵥ
        (Clifford.hadamard (Sum.inr r : Z₁ ⊕ Z₂) *ᵥ (zeroExt (Z₂ := Z₂) *ᵥ ψ))) = 2⁻¹ * nsq ψ := by
  have hn : Complex.normSq ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt zero_le_two]
  rw [GateTeleportation.measProj_Z_eq_diagonal, nsq, Fintype.sum_sumArrow, nsq, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [mulVec_diagonal, hadamard_inr_mulVec_zeroExt, Sum.elim_inr, Sum.elim_inl]
  rw [Finset.sum_eq_single (Pi.single r b)]
  · simp [Complex.normSq_mul, hn]
  · intro v _ hv
    have hv' : ¬ (v r = b ∧ ∀ u', u' ≠ r → v u' = 0) := fun ⟨h1, h2⟩ => hv (by
      funext u'
      by_cases hu : u' = r
      · subst hu
        rw [h1, Pi.single_eq_same]
      · rw [h2 u' hu, Pi.single_eq_of_ne hu])
    by_cases h1 : v r = b
    · have h2 : ¬ ∀ u', u' ≠ r → v u' = 0 := fun h2 => hv' ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  · simp

end ZeroExt

/-! ### Reduced states of discarded registers -/

/-- **A register discarded in a junk state**: if the entries of `N` factor as a junk amplitude
`X c` of the configuration `c` off the image of `g` times `K a x`, the reduced state of
`N σ N†` on the image of `g` is `K σ K†` times the squared norm of the junk amplitude. -/
theorem outTrace_mul_mul_of_apply_outJoin {T O : Type} [Fintype T] [DecidableEq T] [Fintype O]
    [DecidableEq O] (g : O ↪ T) {N : Matrix (T → F2) (O → F2) ℂ} {X : (OutRest g → F2) → ℂ}
    {K : Matrix (O → F2) (O → F2) ℂ} (hN : ∀ a c x, N (outJoin g a c) x = X c * K a x)
    (σ : Matrix (O → F2) (O → F2) ℂ) :
    outTrace g (N * σ * Nᴴ) = (∑ c, X c * star (X c)) • (K * σ * Kᴴ) := by
  ext a b
  simp only [outTrace, Matrix.mul_apply, conjTranspose_apply, hN, Matrix.smul_apply, smul_eq_mul,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring

/-- Reassociating two conjugations of a scaled conjugate. -/
theorem mul_conj_conj_smul {m n p q : Type} [Fintype n] [Fintype p] [Fintype q]
    (K : Matrix m n ℂ) (L : Matrix n p ℂ) (B : Matrix p q ℂ) (σ : Matrix q q ℂ) (c : ℂ) :
    K * (L * (c • (B * σ * Bᴴ)) * Lᴴ) * Kᴴ = c • ((K * L * B) * σ * (K * L * B)ᴴ) := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The trace of a partial trace is the trace. -/
theorem trace_outTrace {T O : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]
    (g : O ↪ T) (M : Matrix (T → F2) (T → F2) ℂ) : (outTrace g M).trace = M.trace := by
  have h := trace_placeAlong_mul g (1 : Matrix (O → F2) (O → F2) ℂ) M
  rwa [ManyBody.placeAlong_one, Matrix.one_mul, Matrix.one_mul, eq_comm] at h

/-- **A Pauli operator on `O` is the Kronecker product of its one-qubit factors.** -/
theorem toMatrix_ofSymp_apply_eq_prod {O : Type} [Fintype O] [DecidableEq O] (v : Symp O F2)
    (a x : O → F2) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli O) a x =
      ∏ o, Pauli.toMatrix (GenPauli.ofSymp (Symp.mk (fun _ : Unit => Symp.x v o)
        (fun _ => Symp.z v o)) : Pauli Unit) (fun _ => a o) (fun _ => x o) := by
  have h : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (w : Symp ι F2) (a x : ι → F2),
      Pauli.toMatrix (GenPauli.ofSymp w : Pauli ι) a x =
        Tableau.sgnC (Symp.z w ⬝ᵥ (a + Symp.x w)) * if a + Symp.x w = x then 1 else 0 := by
    intro ι _ _ w a x
    rw [← Matrix.mul_one (Pauli.toMatrix _), Tableau.ofSymp_mul_apply, Matrix.one_apply]
  simp only [h, prod_mul_distrib, ← Tableau.sgnC_sum, prod_boole, mem_univ, true_implies]
  congr 1
  · simp [dotProduct]
  · refine if_congr ⟨fun h o => ?_, fun h => funext fun o => ?_⟩ rfl rfl
    · rw [← h]
      rfl
    · exact congrFun (h o) ()

end Noiseless

/-! ### Branch operators of glued and parallel fragments -/

namespace Frag

open Noiseless

section Glue

variable {Q₁ Q₂ I : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]

/-- The branch operators of the locations of a fragment embedded along `ι`, in time order, are
the branch operator of the fragment placed along `ι`. -/
theorem prod_map_embed {Q A L : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (P : Frag A) (ι : A ↪ Q) (m : P.Loc → L) (op : L → Op Q) (hop : ∀ y, op (m y) = (P.op y).map ι)
    (s : L → F2) :
    ((P.order.map m).map fun l => instrMat (op l).instr (s l)).reverse.prod =
      ManyBody.placeAlong (X := fun _ : Q => F2) ι (P.locOp fun y => s (m y)) := by
  rw [List.map_map, Frag.locOp, ← ManyBody.placeAlongHom_apply, ← List.map_reverse,
    ← List.map_reverse, map_list_prod, List.map_map]
  congr 2
  funext y
  simp only [Function.comp_apply, ManyBody.placeAlongHom_apply]
  rw [hop]
  exact Op.locMat_map ι (P.op y) _

/-- **The branch operator of a glued pair**: the branch operator of the second fragment placed on
its qubits, after that of the first. -/
theorem locOp_glue (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)
    (s : (P₁.glue P₂ ι₁ ι₂).Loc → F2) :
    (P₁.glue P₂ ι₁ ι₂).locOp s =
      ManyBody.placeAlong (X := fun _ : Q₁ ⊕ Q₂ => F2) (glueMap ι₁ ι₂)
          (P₂.locOp fun l => s (Sum.inr l)) *
        ManyBody.placeAlong (X := fun _ : Q₁ ⊕ Q₂ => F2) Function.Embedding.inl
          (P₁.locOp fun l => s (Sum.inl l)) := by
  have hord : (P₁.glue P₂ ι₁ ι₂).order =
      (P₁.order.map Sum.inl : List (P₁.glue P₂ ι₁ ι₂).Loc) ++
        (P₂.order.map Sum.inr : List (P₁.glue P₂ ι₁ ι₂).Loc) := rfl
  rw [locOp, hord, List.map_append, List.reverse_append, List.prod_append]
  exact congrArg₂ (· * ·)
    (prod_map_embed P₂ (glueMap ι₁ ι₂) (Sum.inr : P₂.Loc → (P₁.glue P₂ ι₁ ι₂).Loc) _
      (fun _ => rfl) s)
    (prod_map_embed P₁ Function.Embedding.inl (Sum.inl : P₁.Loc → (P₁.glue P₂ ι₁ ι₂).Loc) _
      (fun _ => rfl) s)

variable (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)

/-- **The record law of the first fragment of a glued pair is a marginal**: the ideal
probabilities of the records of the glued pair that restrict to `s₁` on the first fragment add
up to the ideal probability of `s₁`. The branch operators of the second fragment form a complete
set of Kraus operators (Gottesman, eq. (6.61)), so nothing is assumed about it. -/
theorem sum_recLaw_glue (s₁ : P₁.Loc → F2) :
    ∑ s₂ : P₂.Loc → F2, (P₁.glue P₂ ι₁ ι₂).recLaw (Sum.elim s₁ s₂) = P₁.recLaw s₁ := by
  let P₂' : Frag (Q₁ ⊕ Q₂) :=
    { Loc := P₂.Loc
      op := fun l => (P₂.op l).map (glueMap ι₁ ι₂)
      order := P₂.order
      nodup := P₂.nodup
      mem_order := P₂.mem_order }
  have h₂ : ∀ s₂ : P₂.Loc → F2, ManyBody.placeAlong (X := fun _ : Q₁ ⊕ Q₂ => F2)
      (glueMap ι₁ ι₂) (P₂.locOp s₂) = P₂'.locOp s₂ := fun s₂ => by
    have h := prod_map_embed P₂ (glueMap ι₁ ι₂) id (fun l => (P₂.op l).map (glueMap ι₁ ι₂))
      (fun _ => rfl) s₂
    rw [List.map_id] at h
    exact h.symm
  have key : ∀ s₂ : P₂.Loc → F2, (P₁.glue P₂ ι₁ ι₂).recLaw (Sum.elim s₁ s₂) =
      Noiseless.nsq (P₂'.locOp s₂ *ᵥ (ManyBody.placeAlong (X := fun _ : Q₁ ⊕ Q₂ => F2)
        Function.Embedding.inl (P₁.locOp s₁) *ᵥ Pi.single 0 1)) := fun s₂ => by
    refine ((P₁.glue P₂ ι₁ ι₂).recLaw_eq_nsq _).trans ?_
    exact (congrArg (fun M => Noiseless.nsq (M *ᵥ Pi.single 0 1))
      (locOp_glue P₁ P₂ ι₁ ι₂ (Sum.elim s₁ s₂))).trans (congrArg Noiseless.nsq
        ((Matrix.mulVec_mulVec _ _ _).symm.trans (congrArg (· *ᵥ _) (h₂ s₂))))
  refine (Finset.sum_congr rfl fun s₂ _ => key s₂).trans ?_
  rw [Tableau.sum_nsq_locOp_mulVec P₂', Noiseless.placeAlong_inl_mulVec_vac,
    Tableau.nsq_mulVec_of_isometry _ Noiseless.conjTranspose_zeroExt_mul, recLaw_eq_nsq]

/-- **A record of a glued pair of nonzero probability restricts to a record of the first
fragment of nonzero probability.** -/
theorem recLaw_inl_ne_zero_of_glue {s : (P₁.glue P₂ ι₁ ι₂).Loc → F2}
    (hs : (P₁.glue P₂ ι₁ ι₂).recLaw s ≠ 0) : P₁.recLaw (fun l => s (Sum.inl l)) ≠ 0 := by
  intro h0
  rw [← sum_recLaw_glue P₁ P₂ ι₁ ι₂] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun s₂ _ => le_of_le_of_eq
    (Noiseless.nsq_nonneg _) ((P₁.glue P₂ ι₁ ι₂).recLaw_eq_nsq _).symm).1 h0
      (fun l => s (Sum.inr l)) (mem_univ _)
  have he : Sum.elim (fun l => s (Sum.inl l)) (fun l => s (Sum.inr l)) = s :=
    Sum.elim_comp_inl_inr s
  rw [he] at h
  exact hs h

variable {P₁ P₂ ι₁ ι₂}

/-- **Faults of a glued pair restricted to the first fragment**: faults on the fault path `Φ`
acting on the qubits of their locations restrict to faults of the first fragment on the part of
`Φ` in it, acting on the qubits of their locations. -/
theorem adm_glue_inl {Φ : Finset (P₁.glue P₂ ι₁ ι₂).Loc}
    {F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2} (h : (P₁.glue P₂ ι₁ ι₂).Adm Φ F) :
    P₁.Adm (Φ.preimage Sum.inl Sum.inl_injective.injOn)
      (fun l => Symp.comap Sum.inl (F (Sum.inl l))) :=
  ⟨fun l hl => (congrArg (Symp.comap Sum.inl)
      (h.1 (Sum.inl l) fun h' => hl (mem_preimage.2 h'))).trans (map_zero _),
    fun l => Gadgets.support_comap_subset (P₁.op l) Function.Embedding.inl (h.2 (Sum.inl l))⟩

/-- **Faults of a glued pair restricted to the second fragment**: faults on the fault path `Φ`
acting on the qubits of their locations restrict to faults of the second fragment, read on its
qubits, on the part of `Φ` in it, acting on the qubits of their locations. -/
theorem adm_glue_inr {Φ : Finset (P₁.glue P₂ ι₁ ι₂).Loc}
    {F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2} (h : (P₁.glue P₂ ι₁ ι₂).Adm Φ F) :
    P₂.Adm (Φ.preimage Sum.inr Sum.inr_injective.injOn)
      (fun l => Symp.comap (glueMap ι₁ ι₂) (F (Sum.inr l))) :=
  ⟨fun l hl => (congrArg (Symp.comap (glueMap ι₁ ι₂))
      (h.1 (Sum.inr l) fun h' => hl (mem_preimage.2 h'))).trans (map_zero _),
    fun l => Gadgets.support_comap_subset (P₂.op l) (glueMap ι₁ ι₂) (h.2 (Sum.inr l))⟩

end Glue

variable {Q : Type} [Fintype Q] [DecidableEq Q] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The branch operator of parallel copies** is the Kronecker product of the branch operators
of the copies. -/
theorem locOp_par (P : Frag Q) (r : (Frag.par ι P).Loc → F2) :
    (Frag.par ι P).locOp r = copyKron fun i => P.locOp fun y => r (i, y) := by
  have key : ∀ l : List ι, l.Nodup →
      ((l ×ˢ P.order).map fun x : ι × P.Loc =>
        instrMat ((P.op x.2).map ⟨Prod.mk x.1, Prod.mk_right_injective x.1⟩).instr
          (r x)).reverse.prod =
        copyKron fun i => if i ∈ l then P.locOp (fun y => r (i, y)) else 1 := by
    intro l hl
    induction l with
    | nil =>
      simpa using copyKron_one.symm
    | cons i l ih =>
      obtain ⟨hil, hl⟩ := List.nodup_cons.1 hl
      rw [List.product_cons, List.map_append, List.reverse_append, List.prod_append, ih hl]
      refine (congrArg (_ * ·) (prod_map_embed P ⟨Prod.mk i, Prod.mk_right_injective i⟩
        (Prod.mk i)
          (fun x : ι × P.Loc => (P.op x.2).map ⟨Prod.mk x.1, Prod.mk_right_injective x.1⟩)
          (fun _ => rfl) r)).trans ?_
      rw [placeAlong_mk_eq_copyKron, copyKron_mul]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hil]
      · simp [hj]
  rw [locOp]
  refine (key _ (nodup_toList _)).trans ?_
  simp

end Frag


/-! ### One step of unencoding on branch vectors -/

namespace Gadgets.Unenc

open Noiseless

variable {G : Gadgets} (U : G.Unenc)

/-- **The entries of the decoded output with a junk state**, after a matrix on the output qubit:
the junk amplitude of the discarded qubits times the matrix at the output qubit. -/
theorem junkMat_outEnc_mul_apply (χ : (U.JunkQ → F2) → ℂ) {γ : Type}
    (M : Matrix (Unit → F2) γ ℂ) (z : G.B ⊕ U.UAnc → F2) (w : γ) :
    (junkMat U.junkEmb χ U.outEnc * M) z w =
      χ (z ∘ U.junkEmb) * M (fun _ => z (.inr U.out)) w := by
  classical
  have hmem : ∀ q : G.B ⊕ U.UAnc, q ∈ univ.map U.junkEmb ↔ q ≠ .inr U.out := fun q => by
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  rw [junkMat_mul]
  simp only [junkMat]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ => z (.inr U.out))]
  · rw [outEnc, ite_eq_left_iff.2 fun h => absurd ⟨fun q hq => by simp [zeroOn, (hmem q).2 hq],
      by simp [zeroOn, hmem]⟩ h, one_mul]
  · intro w' _ hw'
    rw [outEnc, ite_eq_right_iff.2 fun h => absurd (funext fun _ => ?_) hw', zero_mul]
    rw [← h.2]
    simp [zeroOn, hmem]
  · exact fun h => absurd (mem_univ _) h

/-- **Fresh ancillas give the encoded input** of the decoding gadget. -/
theorem mul_zeroExt_mul_apply (A : Matrix (G.B ⊕ U.UAnc → F2) (G.B ⊕ U.UAnc → F2) ℂ)
    (E : Matrix (G.B → F2) F2 ℂ) (z : G.B ⊕ U.UAnc → F2) (x : F2) :
    (A * ((zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ) * E)) z x =
      (A * U.inEnc E) z (fun _ => x) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun z' _ => congrArg (A z z' * ·) ?_
  have h : ((zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ) * E) z' x =
      ((zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ) *ᵥ fun b => E b x) z' := rfl
  rw [h, zeroExt_mulVec_apply]
  simp [inEnc, encLoc]

variable {Out O : Type} [Fintype O] [DecidableEq O] (Y : OutCirc Out O)

/-- The qubits of the copies of the decoding gadget in one step of unencoding. -/
noncomputable def copyReg : O × (G.B ⊕ U.UAnc) ↪ (U.step Y).circ.Q :=
  Frag.glueMap (stepInp Y) U.copyInp

/-- **The branch operator of one step of unencoding**: the Kronecker product of the branch
operators of the copies of the decoding gadget, placed on their qubits, after the branch operator
of the encoded circuit. -/
theorem locOp_step (s : (U.step Y).circ.frag.Loc → F2) :
    (U.step Y).circ.frag.locOp s =
      ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) (U.copyReg Y)
          (copyKron fun o => U.frag.locOp fun y => s (U.locCopy Y o y)) *
        ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) Function.Embedding.inl
          ((G.compile Y.circ).frag.locOp fun l => s (Sum.inl l)) :=
  (Frag.locOp_glue _ _ _ _ s).trans (by rw [Frag.locOp_par]; rfl)

/-- The output qubit of each copy of the decoding gadget. -/
def outSel : O ↪ O × (G.B ⊕ U.UAnc) :=
  ⟨fun o => (o, .inr U.out), fun _ _ h => (Prod.mk.inj h).1⟩

theorem out_step_eq : (U.step Y).out = (U.outSel (O := O)).trans (U.copyReg Y) :=
  Function.Embedding.ext fun _ => rfl


/-- **The reduced output state of one step of unencoding** (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, the decoding of a
block to the physical level). Let the decoding gadget map encoded blocks to its output qubit
(`IsLogicalDecoding`), and let `Y` be well formed with output qubits that are acted on and never
measured. At every record `s` of `U.step Y`, the state of `s` traced onto the output qubits is a
multiple of the state of the decoded record of `Y` traced onto the output qubits of `Y`,
conjugated by the Pauli operator of the frame `frStep` read from the copies of the decoding
gadget. -/
theorem exists_outTrace_recState_step (H : G.IsLogical) {trX trZ : (U.frag.Loc → F2) → F2}
    (hU : U.IsLogicalDecoding H trX trZ) (hY : Y.circ.frag.WellFormed)
    (hact : ∀ o, ∃ L, Y.out o ∈ (Y.circ.frag.op L).support)
    (hnm : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬(Y.circ.frag.op L).kind.IsMeas)
    (s : (U.step Y).circ.frag.Loc → F2) :
    ∃ κ : ℂ, outTrace (U.step Y).out ((U.step Y).circ.frag.recState s) =
      κ • (Pauli.toMatrix (GenPauli.ofSymp (U.frStep Y trX trZ s) : Pauli O) *
        outTrace Y.out (Y.circ.frag.recState (G.decode Y.circ fun l => s (Sum.inl l))) *
        (Pauli.toMatrix (GenPauli.ofSymp (U.frStep Y trX trZ s) : Pauli O))ᴴ) := by
  classical
  choose χ hχ using hU.exists_junk
  obtain ⟨c, -, hc⟩ := H.exists_outTrace_compile hY Y.out hact hnm fun l => s (Sum.inl l)
  have hg : ∀ (o o' : O) (j : U.JunkQ), U.outSel o' ≠ (o, j.val) := fun o o' j h =>
    j.property (Prod.mk.inj h).2.symm
  set f : O → Symp G.B F2 := fun o =>
    (decState (G := G) (fun l => s (Sum.inl l)) Y.circ.frag.order).1 (Y.out o)
  set Xc : (OutRest (U.outSel (O := O)) → F2) → ℂ := fun c' => ∏ o,
    χ (f o) (fun y => s (U.locCopy Y o y)) (fun j => c' ⟨(o, j.val), fun o' => hg o o' j⟩) with hXc
  refine ⟨c * ∑ c', Xc c' * star (Xc c'), ?_⟩
  have he₁ : ∀ o b, U.copyReg Y (o, Sum.inl b) =
      Sum.inl (outBlocks (B := G.B) (Anc := Y.circ.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)) Y.out
        (o, b)) :=
    fun o b => Frag.glueFun_inp (stepInp Y) U.copyInp (o, b)
  have he₂ : ∀ o u, ∃ r', U.copyReg Y (o, Sum.inr u) = Sum.inr r' :=
    fun o u => ⟨_, U.copyEmb_inr Y o u⟩
  set N : Matrix (O × (G.B ⊕ U.UAnc) → F2) (O → F2) ℂ := copyCol fun o =>
    U.frag.locOp (fun y => s (U.locCopy Y o y)) * zeroExt * H.enc (f o) with hN
  have hNeq : copyKron (fun o => U.frag.locOp fun y => s (U.locCopy Y o y)) *
      copyKron (fun _ : O => (zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ)) *
      blocksEnc (fun o => H.enc (f o)) = N := by
    rw [copyKron_mul]
    exact copyKron_mul_copyCol _ _
  have hNe : ∀ a c' x, N (outJoin U.outSel a c') x =
      Xc c' * Pauli.toMatrix (GenPauli.ofSymp (U.frStep Y trX trZ s) : Pauli O) a x := by
    intro a c' x
    rw [toMatrix_ofSymp_apply_eq_prod]
    simp only [hN, hXc, copyCol, of_apply, ← prod_mul_distrib]
    refine prod_congr rfl fun o _ => ?_
    have h1 : (fun y => outJoin U.outSel a c' (o, y)) ∘ U.junkEmb =
        fun j => c' ⟨(o, j.val), fun o' => hg o o' j⟩ :=
      funext fun j => outJoin_rest a c' ⟨(o, j.val), fun o' => hg o o' j⟩
    have h2 : outJoin U.outSel a c' (o, Sum.inr U.out) = a o := outJoin_out a c' o
    rw [Matrix.mul_assoc, mul_zeroExt_mul_apply, hχ, junkMat_outEnc_mul_apply, h1, h2]
    rfl
  have hΨ : (U.step Y).circ.frag.locOp s *ᵥ Pi.single 0 1 =
      ManyBody.placeAlong (X := fun _ : (U.step Y).circ.Q => F2) (U.copyReg Y)
          (copyKron fun o => U.frag.locOp fun y => s (U.locCopy Y o y)) *ᵥ
        (zeroExt *ᵥ (((G.compile Y.circ).frag.locOp fun l => s (Sum.inl l)) *ᵥ
          Pi.single 0 1)) := by
    rw [locOp_step, ← mulVec_mulVec]
    exact congrArg _ (placeAlong_inl_mulVec_vac _)
  have hZ : outTrace (U.copyReg Y) (vecMulVec
      (zeroExt *ᵥ (((G.compile Y.circ).frag.locOp fun l => s (Sum.inl l)) *ᵥ Pi.single 0 1))
      (star (zeroExt *ᵥ (((G.compile Y.circ).frag.locOp fun l => s (Sum.inl l)) *ᵥ
        Pi.single 0 1)))) =
      copyKron (fun _ : O => (zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ)) *
        outTrace (outBlocks (B := G.B) (Anc := Y.circ.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)) Y.out)
          (vecMulVec (((G.compile Y.circ).frag.locOp fun l => s (Sum.inl l)) *ᵥ
            vac (G.EncQ Y.circ))
            (star (((G.compile Y.circ).frag.locOp fun l => s (Sum.inl l)) *ᵥ
              vac (G.EncQ Y.circ)))) *
        (copyKron fun _ : O => (zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ))ᴴ :=
    outTrace_zeroExt_mulVec _ _ he₁ he₂ _
  replace hZ := hZ.trans (congrArg (fun T =>
    copyKron (fun _ : O => (zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ)) * T *
      (copyKron fun _ : O => (zeroExt : Matrix (G.B ⊕ U.UAnc → F2) (G.B → F2) ℂ))ᴴ) hc)
  rw [Frag.recState_eq_vecMulVec, Frag.recState_eq_vecMulVec, hΨ, out_step_eq, outTrace_trans,
    outTrace_placeAlong_mulVec, hZ, mul_conj_conj_smul, outTrace_smul, ← smul_smul]
  congr 1
  have key := outTrace_mul_mul_of_apply_outJoin U.outSel hNe
  rw [← hNeq] at key
  exact key _

end Gadgets.Unenc


/-! ### The preparation property through unencoding -/

namespace OutCirc

open Noiseless

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

/-- The corrected output state traced onto the output qubits is the output state traced onto
them, conjugated by the Pauli operator of the frame. -/
theorem outTrace_outState (fr : (X.circ.Loc → F2) → Symp O F2) (s : X.circ.Loc → F2) :
    outTrace X.out (X.outState fr s) =
      Pauli.toMatrix (GenPauli.ofSymp (fr s) : Pauli O) * outTrace X.out (X.circ.frag.recState s) *
        (Pauli.toMatrix (GenPauli.ofSymp (fr s) : Pauli O))ᴴ := by
  rw [outState, Frag.corrState, outTrace_conj, GenPauli.toSymp_ofSymp, comap_extendOut]

/-- The trace of the corrected output state traced onto the output qubits is the probability of
the record. -/
theorem trace_outTrace_outState (fr : (X.circ.Loc → F2) → Symp O F2) (s : X.circ.Loc → F2) :
    (outTrace X.out (X.outState fr s)).trace = (X.circ.frag.recLaw s : ℂ) := by
  have hu : (Pauli.toMatrix (GenPauli.ofSymp (X.extendOut (fr s)) : Pauli X.circ.Q))ᴴ *
      Pauli.toMatrix (GenPauli.ofSymp (X.extendOut (fr s)) : Pauli X.circ.Q) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 (Pauli.toMatrix_mem_unitaryGroup _)
  rw [trace_outTrace, outState, Frag.corrState, Matrix.trace_mul_cycle, hu, Matrix.one_mul,
    Frag.recState_eq_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_star_self_eq_nsq,
    Frag.recLaw_eq_nsq]

end OutCirc

namespace Gadgets.Unenc

variable {G : Gadgets} {U : G.Unenc} {Out O : Type} [Fintype O] [DecidableEq O]

/-- **One step of unencoding preserves the preparation property** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). Let the decoding gadget map encoded blocks to its output qubit (`IsLogicalDecoding`),
and let `Y` be well formed with output qubits that are acted on and never measured. If the
tracking rule `fr` of `Y` prepares `ρ`, then the tracking rule of `U.step Y`, the frame
`frStep` read from the copies of the decoding gadget plus `fr` on the decoded record of the
encoded circuit, prepares `ρ`. -/
theorem prepares_step (H : G.IsLogical) {trX trZ : (U.frag.Loc → F2) → F2}
    (hU : U.IsLogicalDecoding H trX trZ) {Y : OutCirc Out O} (hYw : Y.circ.frag.WellFormed)
    (hact : ∀ o, ∃ L, Y.out o ∈ (Y.circ.frag.op L).support)
    (hnm : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬(Y.circ.frag.op L).kind.IsMeas)
    {fr : (Y.circ.Loc → F2) → Symp O F2} {ρ : Matrix (O → F2) (O → F2) ℂ}
    (hY : Y.Prepares fr ρ) :
    (U.step Y).Prepares
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) ρ := by
  intro s
  obtain ⟨κ, hκ⟩ := U.exists_outTrace_recState_step Y H hU hYw hact hnm s
  have hsymp : ((GenPauli.ofSymp (U.frStep Y trX trZ s +
      fr (G.decode Y.circ fun l => s (Sum.inl l))) : Pauli O) *
        (GenPauli.ofSymp (U.frStep Y trX trZ s) : Pauli O)).toSymp =
      (GenPauli.ofSymp (fr (G.decode Y.circ fun l => s (Sum.inl l))) : Pauli O).toSymp := by
    simp only [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]
    rw [add_comm, ← add_assoc, F2.vec_add_self, zero_add]
  have hL : outTrace (U.step Y).out ((U.step Y).outState
      (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) s) =
      κ • ((Y.circ.frag.recLaw (G.decode Y.circ fun l => s (Sum.inl l)) : ℂ) • ρ) := by
    rw [OutCirc.outTrace_outState, hκ, Matrix.mul_smul, Matrix.smul_mul, pauli_conj_conj,
      pauli_conj_eq_of_toSymp_eq hsymp, ← OutCirc.outTrace_outState, hY]
  have htr := (U.step Y).trace_outTrace_outState
    (fun r => U.frStep Y trX trZ r + fr (G.decode Y.circ fun l => r (Sum.inl l))) s
  have htrY := Y.trace_outTrace_outState fr (G.decode Y.circ fun l => s (Sum.inl l))
  rw [hY] at htrY
  rw [hL, Matrix.trace_smul, htrY, smul_eq_mul] at htr
  rw [hL, smul_smul, htr]

variable (U) in
/-- **Preparation and unencoding at every level prepares the state of the logical circuit**
(Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502 and Figure `fig:FTprep`;
Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5). Let the decoding gadget map encoded
blocks to its output qubit (`IsLogicalDecoding`), let the gadgets and the decoding gadget be well
formed, and let the logical circuit `X` be well formed with output qubits that are acted on and
never measured. If `X` prepares `ρ` with no correction, then at every level `n` the tracking rule
`frLev n` of preparation and unencoding prepares `ρ`. -/
theorem prepares_lev (H : G.IsLogical) {trX trZ : (U.frag.Loc → F2) → F2}
    (hU : U.IsLogicalDecoding H trX trZ) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (X : OutCirc Out O) (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h0 : X.Prepares 0 ρ) :
    ∀ n, (U.lev X n).Prepares (U.frLev X trX trZ n) ρ
  | 0 => h0
  | n + 1 => prepares_step H hU (U.wellFormed_lev X hG hUW hX hXout hmeas n)
      (U.exists_out_mem_support X hUW hXout n) (U.not_isMeas_of_out_mem X hmeas hUW.out_not_meas n)
      (prepares_lev H hU hG hUW X hX hXout hmeas h0 n)

end Gadgets.Unenc

end FTQCLean.Tower
