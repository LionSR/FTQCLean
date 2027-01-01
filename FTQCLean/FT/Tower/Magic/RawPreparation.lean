/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Noise.ChargedNoise
import FTQCLean.FT.Tower.CSS.Inputs.Born
import FTQCLean.FT.Tower.Magic.InjectTower
import FTQCLean.FT.Tower.Coherent.QubitBathOps

/-!
# Noisy preparation of the raw magic states under Pauli faults

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.4: the magic states
that enter distillation are prepared at noisy physical locations. The levels of the Clifford + `T`
tower (`MInj.jlevel`) start from the state `σ` of the register qubits. This file adds a
preparation location for every register qubit: a Pauli fault `e r` of the preparation of the qubit
`r` acts on the prepared state, so the level starts from `P σ Pᴴ` with `P` the product of the faults
(`MInj.prepState`). The first location on every register qubit is a wait, and a fault of the
preparation is a fault of this wait (`MInj.physLaw_prepState`). So the preparations are charged to
the waits (`AdvNoise.charge`), and a rate at most `p` at every location becomes a rate at most
`2 p`.

## Main definitions

* `MInj.prepState`: the register state with Pauli faults after its preparations.
* `MInj.prepNoisy`: a level with its preparations, as a `NoisyCircuit`.

## Main statements

* `MInj.recDistI_prepState`, `MInj.physLaw_prepState`: faults of the preparations are faults of the
  first waits.
* `MInj.exists_snoisy_of_prep`: adversarial noise of rate `p` on the level with its preparations
  has the outcome distribution of adversarial noise of rate `2 p` on the level.
-/

open Matrix Finset
open scoped ComplexOrder

namespace MInj

open CSSTower HTower STower ATower MTower CSSInput QCoh

/-! ### Pauli faults of prepared qubits -/

section Pauli

variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]

/-- **Conjugation by a Pauli operator is a sign**: `Pᴴ X^u Z^v P = (-1)^(v · a + b · u) X^u Z^v` for
`P = X^a Z^b`. -/
theorem pmat_conj_pmat (a b u v : Q → F2) :
    (pmat a b)ᴴ * pmat u v * pmat a b = F2.sign ℂ (v ⬝ᵥ a + b ⬝ᵥ u) • pmat u v := by
  have h : pmat u v * pmat a b = F2.sign ℂ (v ⬝ᵥ a + b ⬝ᵥ u) • (pmat a b * pmat u v) := by
    rw [CSSTower.pmat_mul_pmat, CSSTower.pmat_mul_pmat, smul_smul, F2.sign_add, mul_assoc,
      F2.sign_mul_self, mul_one,
      add_comm u, add_comm v]
  rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, pmat_conjTranspose_mul_self,
    Matrix.one_mul]

/-- A Pauli operator of the register before it is placed on the qubits `ι` is one after it. -/
theorem isoM_mul_pmat {ι : R → Q} (hι : Function.Injective ι) (a b : R → F2) :
    isoM ι * pmat a b = pmat (ext ι a) (ext ι b) * isoM ι := by
  ext x t
  simp only [Matrix.mul_apply, isoM, pmat_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  rw [dot_ext hι, ext_comp hι, ext_add hι]
  split_ifs <;> simp

/-- **The register state `σ` with the Pauli faults `e` after the preparations of its qubits.** -/
noncomputable def prepState (e : R → Fault) (σ : Matrix (R → F2) (R → F2) ℂ) :
    Matrix (R → F2) (R → F2) ℂ :=
  pmat (toF fun r => (e r).1.1.1) (toF fun r => (e r).2.1.1) * σ *
    (pmat (toF fun r => (e r).1.1.1) (toF fun r => (e r).2.1.1))ᴴ

/-- Without faults the prepared state is the ideal one. -/
theorem prepState_zero (σ : Matrix (R → F2) (R → F2) ℂ) : prepState 0 σ = σ := by
  have h : pmat (0 : R → F2) 0 = 1 := by
    ext s t
    simp [pmat_apply, Matrix.one_apply]
  change pmat (toF 0) (toF 0) * σ * (pmat (toF 0) (toF 0))ᴴ = σ
  rw [toF_zero, h, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- A state with Pauli faults is a state. -/
theorem isDensity_prepState (e : R → Fault) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) :
    IsDensity (prepState e σ) where
  psd := hσ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [prepState, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pmat_conjTranspose_mul_self,
      Matrix.one_mul, hσ.trace_eq]

/-- **The expectation of a Pauli operator in a register state with faults**: a sign, that of the
faults against the operator on the register qubits. -/
theorem trace_embed_prepState {ι : R → Q} (hι : Function.Injective ι) (e : R → Fault)
    (σ : Matrix (R → F2) (R → F2) ℂ) (w : PV Q) :
    trace (embed ι (prepState e σ) * pmat4 w) =
      trace (embed ι σ * pmat4 (w.1 + sgn4 (∑ r, eterm (e r) (ι r) w), w.2)) := by
  set a : R → F2 := toF fun r => (e r).1.1.1
  set b : R → F2 := toF fun r => (e r).2.1.1
  have h1 : embed ι (prepState e σ) =
      pmat (ext ι a) (ext ι b) * embed ι σ * (pmat (ext ι a) (ext ι b))ᴴ := by
    have h := isoM_mul_pmat hι a b
    calc isoM ι * (pmat a b * σ * (pmat a b)ᴴ) * (isoM ι)ᴴ
        = isoM ι * pmat a b * σ * (isoM ι * pmat a b)ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by simp only [h, embed, conjTranspose_mul, Matrix.mul_assoc]
  have h2 : F2.ofBool (∑ r, eterm (e r) (ι r) w) =
      toF w.2.2 ⬝ᵥ ext ι a + ext ι b ⬝ᵥ toF w.2.1 := by
    rw [dot_ext hι, dotProduct_comm (ext ι b), dot_ext hι, CSSTower.bf_sum, dotProduct, dotProduct,
      ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [eterm, bf_add, Function.comp_apply, toF_apply, a, b]
    cases (e r).1.1.1 <;> cases (e r).2.1.1 <;> cases w.2.1 (ι r) <;> cases w.2.2 (ι r) <;>
      decide
  rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  congr 1
  simp only [pmat4, Matrix.mul_smul, Matrix.smul_mul, AddChar.map_add_eq_mul, phaseChar_sgn4, h2,
    pmat_conj_pmat, smul_smul]

end Pauli

/-! ### Faults of the preparations are faults of the first waits -/

section Law

variable {Out : Type}

/-- **Faults after the preparations of the register qubits are faults of the first waits on them**:
the record distribution on the faulty register state is that on the ideal one with the faults of the
preparations added at the waits. -/
theorem recDistI_prepState (C : STower.Circuit Out) {R : Type} [Fintype R] [DecidableEq R]
    {ι : R → C.Q} (hι : Function.Injective ι) {s : R → C.L}
    (hs : ∀ r, FirstOn (ι r) (s r) C.prog) (hh : ∀ r, C.had (s r) = false)
    (hp : ∀ r, C.ph (s r) = false) (σ : Matrix (R → F2) (R → F2) ℂ) (F : C.L → Fault)
    (e : R → Fault) :
    recDistI C (embed ι (prepState e σ)) F =
      recDistI C (embed ι σ) (F + ∑ r, Pi.single (s r) (e r)) := by
  refine eq_of_fhat_eq fun a => ?_
  rw [fourier_recDistI, fourier_recDistI, STower.Circuit.heis, STower.Circuit.heis,
    sback_addWaits C.nodup s ι hs C.basis C.had C.ph C.dg a hh hp F e univ]
  rcases sback C.basis C.had C.ph C.dg a F C.prog (some (0, 0, 0)) with _ | w
  · simp [pmatO]
  · exact congrArg Complex.re (trace_embed_prepState hι e σ w)

variable [DecidableEq Out] {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- The outcome distribution of a level depends on its input only through the record distributions
of its slices. -/
theorem physLaw_congr_inp (lv : ILevel A) (ρ₀ : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    {F F' : lv.B.L → Fault}
    (h : ∀ κ, recDistI (lv.slice κ) ρ₀ F = recDistI (lv.slice κ) lv.inp F') :
    ILevel.physLaw { lv with inp := ρ₀ } F = lv.physLaw F' :=
  funext fun x => sum_congr rfl fun ρ _ =>
    congrArg (fun y => if A.C.readout (lv.dec ρ) = x then y else 0) (congrFun (h (lv.dec ρ)) ρ)

/-- **The outcome distribution of a level with faulty preparations of its register**: that of the
level with the faults of the preparations added at the first waits. -/
theorem physLaw_prepState {lv : JLevel A R} (hg : LateMagic.JGood A lv)
    (σ : Matrix (R → F2) (R → F2) ℂ) (F : lv.B.L → Fault) (e : R → Fault) :
    (lv.toI (prepState e σ)).physLaw F =
      (lv.toI σ).physLaw (F + ∑ r, Pi.single (lv.wl r) (e r)) :=
  physLaw_congr_inp (lv.toI σ) (embed lv.ι (prepState e σ)) fun κ =>
    recDistI_prepState ((lv.toI σ).slice κ) hg.inj hg.first
      (fun r => (hg.wlf κ r).1) (fun r => (hg.wlf κ r).2) σ F e

/-- **A level with noisy preparations of its register state `σ`**, as a noisy circuit in the sense
of Definition 14.1: the locations are those of the level and one preparation for every register
qubit; a realization confined to the fault path `Φ` is a Pauli fault at every location of `Φ`. -/
noncomputable def prepNoisy [Fintype Out] {lv : JLevel A R} (hg : LateMagic.JGood A lv)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) : NoisyCircuit (lv.B.L ⊕ R) Out where
  Real Φ := {F : lv.B.L ⊕ R → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := (lv.toI (prepState (F.val ∘ Sum.inr) σ)).physLaw (F.val ∘ Sum.inl)
  ideal := (lv.toI σ).physLaw 0
  isProbDist_out _ := ILevel.isProbDist_physLaw (hg.igood (isDensity_prepState _ hσ)) _
  isProbDist_ideal := ILevel.isProbDist_physLaw (hg.igood hσ) _
  out_empty F := by
    have h : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    rw [h]
    exact congrArg (fun τ => (lv.toI τ).physLaw 0) (prepState_zero σ)

omit [DecidableEq R] in
/-- The faults of the preparations added at the locations `s r`, no fault outside the charged
locations. -/
theorem add_sum_single_eq_zero {L : Type} [DecidableEq L] {s : R → L} {Φ : Finset (L ⊕ R)}
    {F : L ⊕ R → Fault} (hF : ∀ l, l ∉ Φ → F l = 0) (l : L) (hl : l ∉ chargePath s Φ) :
    (F ∘ Sum.inl + ∑ r, Pi.single (s r) (F (Sum.inr r)) : L → Fault) l = 0 := by
  rw [chargePath, mem_union, not_or] at hl
  rw [Pi.add_apply, Function.comp_apply, hF _ fun h => hl.1 (mem_toLeft.mpr h),
    Finset.sum_apply, zero_add]
  refine sum_eq_zero fun r _ => ?_
  by_cases h : l = s r
  · subst h
    rw [Pi.single_eq_same]
    exact hF _ fun h => hl.2 (mem_image_of_mem _ (mem_toRight.mpr h))
  · exact Pi.single_eq_of_ne h _

/-- **Noisy preparations are faults of the first waits** (Gottesman, Section 13.4 with
Definition 14.1): an adversarial local stochastic noise with rates at most `p` on the level with its
preparations has the outcome distribution of one with rates at most `2 p` on the level. -/
theorem exists_snoisy_of_prep [Fintype Out] {lv : JLevel A R} (hg : LateMagic.JGood A lv)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) {I : Type*} [Fintype I]
    (ν : AdvNoise (prepNoisy hg hσ) I) {p : ℝ} (hp : 0 ≤ p) (hν : ∀ l, ν.rate l ≤ p) :
    ∃ ν' : AdvNoise (snoisy lv.B) I,
      (fun x => ∑ i, ν'.w i * (lv.toI σ).physLaw (ν'.real i).val x) = ν.out ∧
        ∀ l, ν'.rate l ≤ 2 * p := by
  refine ⟨ν.charge (N₀ := snoisy lv.B) (Sum.elim id lv.wl) (chargePath lv.wl)
    (exists_of_mem_chargePath lv.wl)
    (fun Φ (F : {F : lv.B.L ⊕ R → Fault // ∀ l, l ∉ Φ → F l = 0}) =>
      ⟨_, add_sum_single_eq_zero F.property⟩),
    funext fun x => sum_congr rfl fun i _ => ?_, ν.charge_rate_elim_le hg.wlinj hp hν⟩
  exact congrArg (ν.w i * ·) (congrFun (physLaw_prepState hg σ _ _) x).symm

end Law

end MInj
