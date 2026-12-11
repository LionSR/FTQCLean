/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.State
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

end FTQCLean.Tower.Noiseless
