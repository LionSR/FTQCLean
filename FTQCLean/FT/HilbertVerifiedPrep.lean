/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertShorEC
import FTQCLean.FT.VerifiedCSSPrep

/-!
# Verified CSS ancillas and the CSS Bell pair as Hilbert-space circuits

`FTQCLean.FT.VerifiedCSSPrep` and `FTQCLean.FT.FTPreparation` prove in the Pauli-frame model that
the verified preparations of encoded CSS states (Figures 13.1–13.3) and the CSS Bell pair
(Section 13.1.3) satisfy the PPP and PCP. This file builds these preparations as circuits with
locations in Hilbert space on the infrastructure of `FTQCLean.FT.HilbertShorEC`, proves that their
Pauli branches realize the frame gadgets, and deduces the Hilbert PPP and PCP (and, for the Bell
pair, Theorem 12.6 for Knill EC with this ancilla) under arbitrary CP faults.

## The model

* **CSS-type states.** For a binary code `A`, `subState A` is the uniform superposition of `A`
  (`|0̄⟩ = subState C_X`, `|+̄⟩ = subState C_Z^⊥`); `stateCode A` is the CSS code with `X`
  stabilizers `A` and `Z` stabilizers `A^⊥`, whose code space contains `subState A`
  (`subState_mem_codeSpace`) and whose stabilizer space is `cssHat A A^⊥`.
* **Encoders.** A copy is made by any preparation circuit whose Pauli branches realize a frame
  preparation gadget `E` (`RealizesPrep`), exact when it has no fault, as in the frame model
  (for instance a Clifford encoder, or `idealPrep` with a fault location on each qubit).
* **Phase comparison** (Figure 13.1): a transversal `CNOT` from a copy to the kept block and the
  transversal `X` readout of the copy; it is the ancilla step of `FTQCLean.FT.HilbertShorEC` with
  the layer of controlled `X` gates (`xLayer`, `phaseStep_realizes`).
* **Bit-flip comparison** (Figure 13.1): a transversal `CNOT` from the kept block to a copy
  (`cnotDAMat`) and the transversal `Z` readout of the copy (`contractZ`); `bitGadget` for a copy
  made on its own block, `bitGadgetQ` for a copy made by a circuit on a larger register (the group
  survivors of Figure 13.2).
* **Figure 13.3** (`fig133Circuit`): one bit-flip comparison of two copies. **Figure 13.2**
  (`twoLevelCircuit`): `t + 1` groups (`survCircuit`: a kept copy and `t` phase comparisons),
  then bit-flip comparisons of the survivor of group `0` with the survivors of the other groups.
  Every record is fixed and accepted (post-selection); every gate and readout is a location.
* **The CSS Bell pair** (`bellCircuit`): preparations of `|+̄⟩` and `|0̄⟩` on two blocks and a
  transversal `CNOT` with a fault location on each pair of qubits; the transversal `CNOT` maps
  `|+̄⟩ ⊗ |0̄⟩` to a multiple of the encoded Bell pair `bellState` (`bcnotMat_mulVec_plus_zero`,
  from the code projector of a CSS code, `projector_mulVec_single`).

## Main statements

* `PauliFrame.AncCircuit.phaseStep_realizes`, `PauliFrame.AncCircuit.bitGadget_realizes`:
  **Figure 13.1**, the two comparisons realize `phaseOut`/`phaseRec` and `bitOut`/`bitRec`.
* `PauliFrame.AncCircuit.fig133Circuit_hilbert_isPrep`,
  `PauliFrame.AncCircuit.steane_fig133Circuit_hilbert_isPrep`: **Figure 13.3 in Hilbert space**
  (`t = 1`, every code whose `Z` frames are within one error of `A^⊥`; the Steane code
  unconditionally).
* `PauliFrame.AncCircuit.twoLevelCircuit_hilbert_isPrep`,
  `PauliFrame.AncCircuit.twoLevelCircuit_zero_ideal_hilbert_isPrep`: **Figure 13.2 in Hilbert
  space** (every CSS-type state, every `t`; `|0̄⟩` of every CSS code unconditionally).
* `PauliFrame.AncCircuit.bellCircuit_realizes`: **Section 13.1.3**, the CSS Bell-pair circuit
  realizes `PauliFrame.cssBellPrep`.
* `PauliFrame.AncCircuit.knillCircuit_cssBell_hilbert_isFTECH`,
  `PauliFrame.AncCircuit.knillCircuit_cssBell_ideal_hilbert_isFTECH`: Theorem 12.6 in Hilbert
  space with the CSS Bell pair as ancilla.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.4.1, 13.1.2 (Figures 13.1–13.3) and 13.1.3, Theorem 12.6.
-/

open Finset Matrix

namespace PauliFrame

namespace AncCircuit

open ECCircuit

/-! ### A transversal `CNOT` between two blocks -/

section TwoBlocks

variable {ι : Type*}

/-- The basis-state map of the transversal `CNOT` from block `0` to block `1` of `Fin 2 × ι`. -/
def bcnotMap (t : Fin 2 × ι → F2) : Fin 2 × ι → F2 :=
  fun q => t q + if q.1 = 1 then t (0, q.2) else 0

/-- Its action on `Z` parts: block `0` is increased by block `1`. -/
def bcnotAdj (z : Fin 2 × ι → F2) : Fin 2 × ι → F2 :=
  fun q => z q + if q.1 = 0 then z (1, q.2) else 0

theorem bcnotMap_add (s t : Fin 2 × ι → F2) : bcnotMap (s + t) = bcnotMap s + bcnotMap t := by
  funext q
  simp only [bcnotMap, Pi.add_apply]
  split_ifs <;> ring

theorem bcnotMap_bcnotMap (t : Fin 2 × ι → F2) : bcnotMap (bcnotMap t) = t := by
  funext q
  by_cases hq : q.1 = 1 <;> simp [bcnotMap, hq, add_assoc, f2_add_self]

theorem bcnotAdj_dotProduct [Fintype ι] (z u : Fin 2 × ι → F2) :
    bcnotAdj z ⬝ᵥ u = z ⬝ᵥ bcnotMap u := by
  simp only [dotProduct, bcnotAdj, bcnotMap, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp [ite_mul, mul_ite]

variable [Fintype ι] [DecidableEq ι]

/-- The matrix of the transversal `CNOT` from block `0` to block `1`. -/
noncomputable def bcnotMat : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (bcnotMap (ι := ι)))

theorem bcnotMat_mulVec (f : (Fin 2 × ι → F2) → ℂ) : bcnotMat *ᵥ f = f ∘ bcnotMap := by
  rw [bcnotMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- The conjugate of a Pauli operator by the transversal `CNOT` from block `0` to block `1`. -/
def bcnotConj (P : Pauli (Fin 2 × ι)) : Pauli (Fin 2 × ι) :=
  ⟨bcnotMap P.x, bcnotAdj P.z, P.phase⟩

/-- **Pushing a Pauli operator through the transversal `CNOT` of two blocks.** -/
theorem bcnotMat_mulVec_toMatrix (P : Pauli (Fin 2 × ι)) (f : (Fin 2 × ι → F2) → ℂ) :
    bcnotMat *ᵥ (Pauli.toMatrix P *ᵥ f) = Pauli.toMatrix (bcnotConj P) *ᵥ (bcnotMat *ᵥ f) := by
  funext s
  rw [bcnotMat_mulVec, bcnotMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply,
    toMatrix_mulVec_apply, Function.comp_apply]
  have h1 : bcnotMap (s + bcnotMap P.x) = bcnotMap s + P.x := by
    rw [bcnotMap_add, bcnotMap_bcnotMap]
  change _ = Pauli.phaseChar P.phase * sgn (bcnotAdj P.z ⬝ᵥ (s + bcnotMap P.x)) *
    f (bcnotMap (s + bcnotMap P.x))
  rw [h1, bcnotAdj_dotProduct, h1]

end TwoBlocks

/-! ### The projector of a CSS code -/

section CSSProjector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The code projector of a CSS code on a basis state**: `Π |a⟩ = |C_X|⁻¹ |a + C_X⟩` when
`a ∈ C_Z^⊥`, and `0` otherwise. -/
theorem projector_mulVec_single (C : CSSCode ι) (a : ι → F2) :
    C.toStabCode.projector *ᵥ Pi.single a 1 =
      if a ∈ C.C_Z.dual then ((Nat.card C.C_X : ℂ)⁻¹) • C.cosetState a else 0 := by
  classical
  rw [StabCode.projector_eq_projMatrix]
  have hcard : (Nat.card C.C_X : ℂ) ≠ 0 := by
    have : 0 < Nat.card C.C_X := Nat.card_pos
    exact_mod_cast this.ne'
  refine eq_of_forall_star_dotProduct_eq (Submodule.projMatrix_mulVec_mem _ _) ?_ fun χ hχ => ?_
  · split_ifs with ha
    · exact Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace ha)
    · exact Submodule.zero_mem _
  · rw [Submodule.star_dotProduct_projMatrix_mulVec _ hχ, dotProduct_single, mul_one]
    split_ifs with ha
    · rw [dotProduct_smul, smul_eq_mul]
      have hsum : star χ ⬝ᵥ C.cosetState a = (Nat.card C.C_X : ℂ) * star (χ a) := by
        have h1 : star χ ⬝ᵥ C.cosetState a =
            star (χ a) * (star (C.cosetState a) ⬝ᵥ C.cosetState a) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y - a ∈ C.C_X
          · have : y = a + (y - a) := by abel
            simp only [CSSCode.cosetState, hy, ↓reduceIte, star_one, mul_one]
            rw [this, cssCodeword_add hχ hy]
          · simp [CSSCode.cosetState, hy]
        rw [h1, CSSCode.star_cosetState_dotProduct_self, mul_comm]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      rfl
    · rw [dotProduct_zero, Pi.star_apply, cssCodeword_eq_zero hχ ha, star_zero]

end CSSProjector

/-! ### The CSS Bell pair (Section 13.1.3) -/

section Bell

variable {ι Lp L0 : Type*} [Fintype ι] [DecidableEq ι]

/-- **The encoded Bell pair of a CSS code from `|+̄⟩ ⊗ |0̄⟩` and a transversal `CNOT`**: the
transversal `CNOT` from the `|+̄⟩` block to the `|0̄⟩` block maps `|+̄⟩ ⊗ |0̄⟩` to `|C_X|` times
the encoded Bell pair `bellState` (the vectorized code projector). -/
theorem bcnotMat_mulVec_plus_zero (C : CSSCode ι) :
    bcnotMat *ᵥ tensor (pairEquiv ι) (plusState C) (zeroState C) =
      (Nat.card C.C_X : ℂ) • bellState C.toStabCode := by
  classical
  have hcard : (Nat.card C.C_X : ℂ) ≠ 0 := by
    have : 0 < Nat.card C.C_X := Nat.card_pos
    exact_mod_cast this.ne'
  funext u
  rw [bcnotMat_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, bellState]
  set a : ι → F2 := fun i => u (0, i)
  set c : ι → F2 := fun i => u (1, i)
  have hP : C.toStabCode.projector c a = (C.toStabCode.projector *ᵥ Pi.single a 1) c := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hP, projector_mulVec_single]
  have e1 : (fun i => bcnotMap u (pairEquiv ι (Sum.inl i))) = a := by
    funext i
    simp [bcnotMap, pairEquiv, a]
  have e2 : (fun i => bcnotMap u (pairEquiv ι (Sum.inr i))) = c + a := by
    funext i
    simp [bcnotMap, pairEquiv, a, c]
  simp only [tensor, e1, e2, plusState, zeroState]
  by_cases ha : a ∈ C.C_Z.dual
  · have hc : c - a = c + a := f2fun_sub c a
    simp only [ha, ↓reduceIte, Pi.smul_apply, CSSCode.cosetState, hc, smul_eq_mul, one_mul]
    split_ifs <;> field_simp
  · simp [ha]

/-- The locations of the CSS Bell-pair preparation: those of the `|+̄⟩` and `|0̄⟩` preparations
and one location per site after the transversal `CNOT`. -/
abbrev BellLoc (ι Lp L0 : Type*) := (Lp ⊕ L0) ⊕ ι

/-- The qubits of the locations of the CSS Bell-pair preparation (`|+̄⟩` on block `0`, `|0̄⟩` on
block `1`). -/
def bellSupp (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) :
    BellLoc ι Lp L0 → Finset (Fin 2 × ι)
  | Sum.inl (Sum.inl l) => (Pp.supp l).image fun i => (0, i)
  | Sum.inl (Sum.inr l) => (P0.supp l).image fun i => (1, i)
  | Sum.inr i => {(0, i), (1, i)}

/-- **The CSS Bell-pair preparation as a circuit** (Gottesman, Section 13.1.3): the
preparation circuits `Pp` of `|+̄⟩` (block `0`) and `P0` of `|0̄⟩` (block `1`), the transversal
`CNOT` from block `0` to block `1`, and a fault location on each pair of qubits after it. -/
noncomputable def bellCircuit (Pp : LocGadget ι Lp ((ι → F2) → ℂ))
    (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) :
    LocGadget (Fin 2 × ι) (BellLoc ι Lp L0) ((Fin 2 × ι → F2) → ℂ) where
  supp := bellSupp Pp P0
  eval := mlSumElim applyBil
    (mlSumElim (tensorBil (pairEquiv ι))
      (Pp.eval.compLinearMap fun _ => restrictLin fun i : ι => ((0 : Fin 2), i))
      (P0.eval.compLinearMap fun _ => restrictLin fun i : ι => ((1 : Fin 2), i)))
    (layerQ bcnotMat)

/-- The block `b` of a Pauli operator on two blocks. -/
def blk2 (b : Fin 2) (P : Pauli (Fin 2 × ι)) : Symp ι F2 :=
  Symp.mk (fun i => P.x (b, i)) (fun i => P.z (b, i))

omit [Fintype ι] [DecidableEq ι] in
theorem ofSymp_toSymp_eq_glueP (P : Pauli (Fin 2 × ι)) :
    (GenPauli.ofSymp P.toSymp : Pauli (Fin 2 × ι)) =
      glueP (pairEquiv ι) (GenPauli.ofSymp (blk2 0 P)) (GenPauli.ofSymp (blk2 1 P)) := by
  ext q
  · rcases q with ⟨b, i⟩
    fin_cases b <;> rfl
  · rcases q with ⟨b, i⟩
    fin_cases b <;> rfl
  · rfl

/-- **The Pauli branches of the CSS Bell-pair preparation realize the frame gadget
`cssBellPrep`** (Section 13.1.3), when those of the `|+̄⟩` and `|0̄⟩` preparations realize frame
preparation gadgets `A₁` and `A₂`. -/
theorem bellCircuit_realizes (C : CSSCode ι) {Φ₁ Φ₂ : Type*} {A₁ : PrepGadget ι Φ₁}
    {A₂ : PrepGadget ι Φ₂} {Pp : LocGadget ι Lp ((ι → F2) → ℂ)}
    {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    (hPp : ∀ (Ψ : Finset Lp) (Pf : Lp → Pauli ι), Pp.IsPauliFault Ψ Pf →
      RealizesPrep A₁ Ψ.card (plusState C) (Pp.pauliBranch Pf))
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A₂ Ψ.card (zeroState C) (P0.pauliBranch Pf))
    {Φ : Finset (BellLoc ι Lp L0)} {Pf : BellLoc ι Lp L0 → Pauli (Fin 2 × ι)}
    (hPf : (bellCircuit Pp P0).IsPauliFault Φ Pf) :
    RealizesTwoPrep (cssBellPrep A₁ A₂) Φ.card (bellState C.toStabCode)
      ((bellCircuit Pp P0).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  have hinj : ∀ b : Fin 2, Function.Injective fun i : ι => (b, i) :=
    fun b _ _ h => (Prod.mk.inj h).2
  obtain ⟨hF1, hr1⟩ := restrict_pauli Pp (hinj 0) (Pf := fun l => Pf (Sum.inl (Sum.inl l)))
    (Φ' := Φ.toLeft.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨hF2, hr2⟩ := restrict_pauli P0 (hinj 1) (Pf := fun l => Pf (Sum.inl (Sum.inr l)))
    (Φ' := Φ.toLeft.toRight) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φ₁, hφ₁, c₁, h₁⟩ := hPp _ _ hF1
  obtain ⟨φ₂, hφ₂, c₂, h₂⟩ := hP0 _ _ hF2
  set G := lprod fun i => Pf (Sum.inr i)
  have hG : ∀ q ∈ G.support, ∃ i ∈ Φ.toRight, q ∈ ({(0, i), (1, i)} : Finset (Fin 2 × ι)) :=
    fun q hq => mem_support_lprod (supp := fun i => {(0, i), (1, i)})
      (fun i hi => hPf1 _ (by simpa using hi)) (fun i hi => hPf2 _ (by simpa using hi)) hq
  have hGi : ∀ i ∉ Φ.toRight, ∀ b : Fin 2, G.x (b, i) = 0 ∧ G.z (b, i) = 0 := by
    intro i hi b
    refine pauli_eq_zero_of_support (Q := Fin 2 × ι) fun hq => ?_
    obtain ⟨l, hl, hq'⟩ := hG _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq'
    rcases hq' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact hi hl
  set P := G * bcnotConj (glueP (pairEquiv ι) (GenPauli.ofSymp (A₁.out φ₁))
    (GenPauli.ofSymp (A₂.out φ₂)))
  set φ : CSSBellFaults ι Φ₁ Φ₂ := ⟨φ₁, φ₂, blk2 0 G, blk2 1 G⟩
  have hcount : (cssBellPrep A₁ A₂).faults φ ≤ Φ.card := by
    have h1 : gateCount (blk2 0 G) (blk2 1 G) ≤ Φ.toRight.card := by
      refine Finset.card_le_card fun i hi => ?_
      by_contra hi'
      simp only [Finset.mem_union, Symp.mem_support, blk2] at hi
      simp [(hGi i hi' 0).1, (hGi i hi' 0).2, (hGi i hi' 1).1, (hGi i hi' 1).2] at hi
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    have h4 : #Φ.toLeft.toLeft + #Φ.toLeft.toRight = #Φ.toLeft :=
      Finset.card_toLeft_add_card_toRight (u := Φ.toLeft)
    change A₁.faults φ₁ + A₂.faults φ₂ + gateCount (blk2 0 G) (blk2 1 G) ≤ Φ.card
    omega
  have hout : (cssBellPrep A₁ A₂).out φ = (blk2 0 P, blk2 1 P) := by
    change cnotFrame (A₁.out φ₁) (A₂.out φ₂) + (blk2 0 G, blk2 1 G) = _
    ext1 <;> apply Symp.ext_xz <;> funext i <;>
      simp only [cnotFrame, blk2, P, Prod.fst_add, Prod.snd_add, map_add, Symp.x_mk, Symp.z_mk,
        Pi.add_apply, GenPauli.mul_x, GenPauli.mul_z, bcnotConj, bcnotMap, bcnotAdj, glueP,
        GenPauli.ofSymp_x, GenPauli.ofSymp_z, Fin.isValue, pairEquiv_symm_zero,
        pairEquiv_symm_one, Sum.elim_inl, Sum.elim_inr, ↓reduceIte,
        zero_ne_one, one_ne_zero, add_zero] <;> ring
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp P
  refine ⟨φ, hcount, c₁ * c₂ * (Nat.card C.C_X : ℂ) * μ, ?_⟩
  have hanc : (mlSumElim (tensorBil (pairEquiv ι))
      (Pp.eval.compLinearMap fun _ => restrictLin fun i : ι => ((0 : Fin 2), i))
      (P0.eval.compLinearMap fun _ => restrictLin fun i : ι => ((1 : Fin 2), i)))
        (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
      (c₁ * c₂) • tensor (pairEquiv ι) (frameState (A₁.out φ₁) (plusState C))
        (frameState (A₂.out φ₂) (zeroState C)) := by
    change tensor (pairEquiv ι) (Pp.eval _) (P0.eval _) = _
    rw [congrArg Pp.eval hr1, congrArg P0.eval hr2]
    change tensor (pairEquiv ι) (Pp.pauliBranch _) (P0.pauliBranch _) = _
    rw [h₁, h₂, tensor_smul_left, tensor_smul_right, smul_smul]
  change layerQ bcnotMat (fun i => Pauli.toMatrix (Pf (Sum.inr i))) *ᵥ
    (mlSumElim (tensorBil (pairEquiv ι)) _ _) (fun l => Pauli.toMatrix (Pf (Sum.inl l))) = _
  rw [hanc, layerQ_pauli, Matrix.mulVec_smul, frameState, frameState,
    toMatrix_glueP_mulVec_tensor (pairEquiv ι) _ (GenPauli.ofSymp_phase _),
    ← Matrix.mulVec_mulVec, bcnotMat_mulVec_toMatrix, toMatrix_mulVec_toMatrix,
    bcnotMat_mulVec_plus_zero, Matrix.mulVec_smul, hμ, Matrix.smul_mulVec, smul_smul, smul_smul,
    ofSymp_toSymp_eq_glueP, hout]

end Bell

/-! ### Knill error correction with the CSS Bell pair, in Hilbert space -/

section KnillBell

variable {ι Lp L0 lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.6 in Hilbert space with the CSS Bell pair of Section 13.1.3, arbitrary CP
faults.** For a CSS code of distance at least `2 t + 1`, Knill error correction (minimum-weight
decoder) whose encoded Bell pair is made from preparations of `|+̄⟩` and `|0̄⟩` satisfying PPP and
PCP (realized by the circuits `Pp`, `P0`) and a transversal `CNOT`: for every Bell record, every
fault path of the whole circuit (both preparations, the `CNOT`, the Bell measurement and the
correction) and every choice of Kraus operators of arbitrary CP maps at its locations, the
Kraus operator satisfies the Hilbert ECRP and ECCP. -/
theorem knillCircuit_cssBell_hilbert_isFTECH [Fintype κs] [DecidableEq κs] [Finite Lp]
    [Finite L0] (C : CSSCode ι) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1)) {Φ₁ Φ₂ : Type*}
    {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (h₁P : A₁.IsPPP C.toStabCode.hat t) (h₁C : A₁.IsPCP (plusHat C) t)
    (h₂P : A₂.IsPPP C.toStabCode.hat t) (h₂C : A₂.IsPCP (zeroHat C) t)
    {Pp : LocGadget ι Lp ((ι → F2) → ℂ)} {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    (hPp : ∀ (Ψ : Finset Lp) (Pf : Lp → Pauli ι), Pp.IsPauliFault Ψ Pf →
      RealizesPrep A₁ Ψ.card (plusState C) (Pp.pauliBranch Pf))
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A₂ Ψ.card (zeroState C) (P0.pauliBranch Pf))
    (F : C.toStabCode.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι (BellLoc ι Lp L0))}
    {A : KnillLoc ι (BellLoc ι Lp L0) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (knillCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (bellCircuit Pp P0) mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((knillCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (bellCircuit Pp P0) mx mz).krausOp K a) Φ.card :=
  knillCircuit_hilbert_isFTECH (span_range_subtype_val _) hd
    (isSympDecoder_minWeightSympDecoder _ t) (cssBellPrep_isPPP hd h₁P h₁C h₂P h₂C)
    (cssBellPrep_isPCP hd h₁P h₁C h₂P h₂C) (fun _ _ hPf => bellCircuit_realizes C hPp hP0 hPf)
    F z hMin mx mz hK a

/-- **Theorem 12.6 in Hilbert space with the CSS Bell pair, unconditionally**: with ideal
preparations of `|+̄⟩` and `|0̄⟩` followed by a fault location on each qubit. -/
theorem knillCircuit_cssBell_ideal_hilbert_isFTECH [Fintype κs] [DecidableEq κs] (C : CSSCode ι)
    {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1)) (F : C.toStabCode.Frame lam κs)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (mx mz : ι → F2)
    {Φ : Finset (KnillLoc ι (BellLoc ι ι ι))} {A : KnillLoc ι (BellLoc ι ι ι) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (knillCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val)
        (bellCircuit (idealPrep (plusState C)) (idealPrep (zeroState C))) mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((knillCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val)
        (bellCircuit (idealPrep (plusState C)) (idealPrep (zeroState C))) mx mz).krausOp K a)
      Φ.card :=
  knillCircuit_cssBell_hilbert_isFTECH C hd (PrepGadget.idealWithError_isPPP t)
    (PrepGadget.idealWithError_isPCP _ t) (PrepGadget.idealWithError_isPPP t)
    (PrepGadget.idealWithError_isPCP _ t) (fun _ _ hPf => idealPrep_realizesPrep _ hPf)
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf) F z hMin mx mz hK a

end KnillBell

/-! ### Figure 13.1: the phase comparison of two copies -/

section Phase

variable {ι Lc : Type*} [Fintype ι] [DecidableEq ι]

/-- The transversal `CNOT` from a copy (the controls) to the kept block (the targets), as a layer
of controlled Paulis: copy qubit `i` controls `X` on kept qubit `i`. -/
def xLayer (ι : Type*) [Fintype ι] [DecidableEq ι] : CtrlLayer ι ι where
  op i := GenPauli.ofX (Pi.single i 1)
  isHermitian i := by
    rw [Pauli.isHermitian_iff_eq_herm]
    left
    ext j
    · rfl
    · rfl
    · change (0 : ZMod 4) = (Pauli.numY (Symp.mk (Pi.single i 1) 0) : ZMod 4)
      simp [Pauli.numY]
  commute i j := Pauli.commute_iff.2 (by simp [Symp.form_apply, GenPauli.toSymp])

/-- The cat-state description of the transversal `CNOT` from a copy: copy qubit `i` controls the
Pauli `X` on kept qubit `i`. -/
def xCat (ι : Type*) [Fintype ι] : CatCircuit ι ι where
  pos := id
  pos_injective := Function.injective_id
  ctrl := Symp.mk 1 0

theorem xLayer_toSymp (i : ι) :
    ((xLayer ι).op i).toSymp = push (xCat ι).pos (mask (Pi.single i 1) (xCat ι).ctrl) := by
  rw [show (xCat ι).pos = id from rfl, push_id]
  apply Symp.ext_xz <;> funext j <;> simp [xLayer, xCat, mask, GenPauli.toSymp]

/-- The data operators of the transversal `CNOT` from a copy are the `X` operators without
phase. -/
theorem xLayer_word (c : ι → F2) : (xLayer ι).word c = GenPauli.ofX c := by
  have hmem : (xLayer ι).word c ∈ (⟨⟨{P : Pauli ι | P.z = 0 ∧ P.phase = 0}, fun {P Q} hP hQ => by
      refine ⟨by simp [hP.1, hQ.1], ?_⟩
      simp [GenPauli.mul_phase, hP.1, hP.2, hQ.2]⟩, ⟨rfl, rfl⟩⟩ : Submonoid (Pauli ι)) :=
    Submonoid.noncommProd_mem _ _ _ _ fun i _ => by
      unfold CtrlLayer.factor
      split_ifs
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  have hs := (xLayer ι).toSymp_word c
  simp_rw [xLayer_toSymp] at hs
  rw [sum_smul_push_mask] at hs
  ext i
  · have h1 : Symp.x ((xLayer ι).word c).toSymp i = c i := by
      simpa [xCat, mask, push_id] using congrFun (congrArg Symp.x hs) i
    exact h1
  · exact congrFun hmem.1 i
  · exact hmem.2

/-- The `X` operators of the words of `A` fix the vectors invariant under `A`. -/
theorem xLayer_fix {A : Submodule F2 (ι → F2)} {χ : (ι → F2) → ℂ}
    (hχ : ∀ c ∈ A, ∀ d, χ (d + c) = χ d) (c : ι → F2) (hc : c ∈ A) :
    Pauli.toMatrix ((xLayer ι).word c) *ᵥ χ = χ := by
  funext d
  rw [xLayer_word, toMatrix_mulVec_apply]
  simp [hχ c hc d]

/-- The faults of a step as the faults of a comparison: the control (copy) side, the target
(kept) side and the readout flips. -/
def catToCompare (ψ : CatFaults ι) : CompareFaults ι := ⟨ψ.gateCat, ψ.gateData, ψ.flip⟩

/-- **Figure 13.1, phase comparison, in Hilbert space.** A copy of the state of `A` from a
preparation circuit whose Pauli branches realize a frame gadget `E`, a transversal `CNOT` from
the copy to the kept block, faults, and the transversal `X` readout of the copy with the record
`r`: every Pauli branch maps the frame `k` on an `A`-invariant vector to a multiple of the frame
`phaseOut k a ψ` (`a` the frame of the copy), and when the multiple does not vanish the record
plus `phaseRec k a ψ` lies in `A^⊥`. -/
theorem phaseStep_realizes {A : Submodule F2 (ι → F2)} {X : Set ((ι → F2) → ℂ)}
    (hX : ∀ χ ∈ X, ∀ c ∈ A, ∀ d, χ (d + c) = χ d) {Φa : Type*} {Ga : PrepGadget ι Φa}
    {Pc : LocGadget ι Lc ((ι → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli ι), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Ga Ψ.card (subState A) (Pc.pauliBranch Pf))
    (r : ι → F2) {Φ : Finset (StepLoc Lc ι)} {Pf : StepLoc Lc ι → Pauli (ι ⊕ ι)}
    (hPf : (stepGadget (xLayer ι) (xCat ι).pos Pc r).IsPauliFault Φ Pf) :
    RealizesTr X (fun k (b : Φa × CatFaults ι) => phaseOut k (Ga.out b.1) (catToCompare b.2))
      (fun k b => (r + phaseRec k (Ga.out b.1) (catToCompare b.2)) ∈ LinearCode.dual A)
      (fun b => Ga.faults b.1 + (catToCompare b.2).count) Φ.card
      ((stepGadget (xLayer ι) (xCat ι).pos Pc r).pauliBranch Pf) := by
  have h := stepGadget_realizes (xLayer ι) (xCat ι) xLayer_toSymp A
    (fun χ hχ c hc => xLayer_fix (hX χ hχ) c hc) hPc r hPf
  intro k
  obtain ⟨b, hb, c, hok, hχ⟩ := h k
  have hout : (xCat ι).dataOut k (Ga.out b.1) b.2 = phaseOut k (Ga.out b.1) (catToCompare b.2) := by
    apply Symp.ext_xz <;> funext i <;>
      simp [CatCircuit.dataOut, phaseOut, cnotFrame, xCat, mask, push_id, catToCompare]
  have hrec : (fun i => (xCat ι).catZ k (Ga.out b.1) b.2 i + b.2.flip i) =
      phaseRec k (Ga.out b.1) (catToCompare b.2) := by
    funext i
    rw [phaseRec_eq]
    simp [CatCircuit.catZ, xCat, catToCompare]
  refine ⟨b, hb, c, fun hc => ?_, fun χ hχS => ?_⟩
  · have := hok hc
    simp only at this
    rwa [hrec] at this
  · simp only [hχ χ hχS, hout]

end Phase

/-! ### Figure 13.1: the bit-flip comparison of two copies -/

section Bit

variable {ι Lc : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis-state map of the transversal `CNOT` from the kept block (data, `Sum.inl`) to a
copy (`Sum.inr`): the copy bits are increased by the kept bits. -/
def cnotDA (t : ι ⊕ ι → F2) : ι ⊕ ι → F2 :=
  t + Sum.elim (fun _ => (0 : F2)) fun i => t (Sum.inl i)

/-- Its action on `Z` parts: the kept `Z` parts are increased by those of the copy. -/
def cnotDAAdj (z : ι ⊕ ι → F2) : ι ⊕ ι → F2 :=
  z + Sum.elim (fun i => z (Sum.inr i)) fun _ => (0 : F2)

omit [Fintype ι] [DecidableEq ι] in
theorem cnotDA_add (s t : ι ⊕ ι → F2) : cnotDA (s + t) = cnotDA s + cnotDA t := by
  funext q
  rcases q with i | i
  · simp [cnotDA]
  · simp only [cnotDA, Pi.add_apply, Sum.elim_inr]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem cnotDA_cnotDA (t : ι ⊕ ι → F2) : cnotDA (cnotDA t) = t := by
  funext q
  rcases q with i | i
  · simp [cnotDA]
  · simp [cnotDA, add_assoc, f2_add_self]

omit [DecidableEq ι] in
theorem cnotDAAdj_dotProduct (z u : ι ⊕ ι → F2) : cnotDAAdj z ⬝ᵥ u = z ⬝ᵥ cnotDA u := by
  simp only [dotProduct, Fintype.sum_sum_type, cnotDAAdj, cnotDA, Pi.add_apply, Sum.elim_inl,
    Sum.elim_inr, add_mul, mul_add, Finset.sum_add_distrib, zero_mul, mul_zero,
    Finset.sum_const_zero]
  ring

/-- The matrix of the transversal `CNOT` from the kept block to the copy. -/
noncomputable def cnotDAMat : Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (cnotDA (ι := ι)))

theorem cnotDAMat_mulVec (f : (ι ⊕ ι → F2) → ℂ) : cnotDAMat *ᵥ f = f ∘ cnotDA := by
  rw [cnotDAMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- The conjugate of a Pauli operator by the transversal `CNOT` from the kept block to the
copy. -/
def cnotDAConj (P : Pauli (ι ⊕ ι)) : Pauli (ι ⊕ ι) := ⟨cnotDA P.x, cnotDAAdj P.z, P.phase⟩

theorem cnotDAMat_mulVec_toMatrix (P : Pauli (ι ⊕ ι)) (f : (ι ⊕ ι → F2) → ℂ) :
    cnotDAMat *ᵥ (Pauli.toMatrix P *ᵥ f) = Pauli.toMatrix (cnotDAConj P) *ᵥ (cnotDAMat *ᵥ f) := by
  funext s
  rw [cnotDAMat_mulVec, cnotDAMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply,
    toMatrix_mulVec_apply, Function.comp_apply]
  have h1 : cnotDA (s + cnotDA P.x) = cnotDA s + P.x := by rw [cnotDA_add, cnotDA_cnotDA]
  change _ = Pauli.phaseChar P.phase * sgn (cnotDAAdj P.z ⬝ᵥ (s + cnotDA P.x)) *
    f (cnotDA (s + cnotDA P.x))
  rw [h1, cnotDAAdj_dotProduct, h1]

/-- The ideal transversal `CNOT` from the kept block to the copy leaves `χ ⊗ ζ_A` invariant when
`χ` is supported on `A`. -/
theorem cnotDAMat_mulVec_tensor {A : Submodule F2 (ι → F2)} {χ : (ι → F2) → ℂ}
    (hχ : ∀ d ∉ A, χ d = 0) :
    cnotDAMat *ᵥ tensor (Equiv.refl (ι ⊕ ι)) χ (subState A) =
      tensor (Equiv.refl (ι ⊕ ι)) χ (subState A) := by
  classical
  funext t
  rw [cnotDAMat_mulVec, Function.comp_apply]
  simp only [tensor, Equiv.refl_apply, cnotDA, Pi.add_apply, Sum.elim_inl, Sum.elim_inr,
    add_zero]
  by_cases hd : (fun i => t (Sum.inl i)) ∈ A
  · have hmem : ((fun i => t (Sum.inr i) + t (Sum.inl i)) ∈ A) ↔
        (fun i => t (Sum.inr i)) ∈ A := by
      constructor
      · intro h
        have := A.add_mem h hd
        convert this using 1
        funext i
        simp [add_assoc, f2_add_self]
      · intro h
        exact A.add_mem h hd
    simp only [subState, hmem]
  · rw [hχ _ hd, zero_mul, zero_mul]

/-- **The transversal `Z` readout of the copy**, keeping the data: `Ψ ↦ Ψ(·, r)`. -/
noncomputable def contractZLin (r : ι → F2) : ((ι ⊕ ι → F2) → ℂ) →ₗ[ℂ] ((ι → F2) → ℂ) where
  toFun Ψ d := Ψ (Sum.elim d r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Kraus operator of the transversal `Z` readout of the copy with the record `r`. -/
noncomputable def contractZ (r : ι → F2) : Matrix (ι → F2) (ι ⊕ ι → F2) ℂ :=
  LinearMap.toMatrix' (contractZLin r)

theorem contractZ_mulVec (r : ι → F2) (Ψ : (ι ⊕ ι → F2) → ℂ) (d : ι → F2) :
    (contractZ r *ᵥ Ψ) d = Ψ (Sum.elim d r) := by
  rw [contractZ, LinearMap.toMatrix'_mulVec]
  rfl

/-- **Pauli operators before the `Z` readout of the copy** shift the record by their copy `X`
part, contribute a sign and act on the data by their data part. -/
theorem contractZ_mulVec_toMatrix (r : ι → F2) (P : Pauli (ι ⊕ ι)) (Ψ : (ι ⊕ ι → F2) → ℂ) :
    contractZ r *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn ((fun k => P.z (Sum.inr k)) ⬝ᵥ
        (r + fun k => P.x (Sum.inr k)))) •
        (Pauli.toMatrix (GenPauli.ofSymp (dataSymp P)) *ᵥ
          (contractZ (r + fun k => P.x (Sum.inr k)) *ᵥ Ψ)) := by
  funext d
  have h : (contractZ (r + fun k => P.x (Sum.inr k)) *ᵥ Ψ) =
      fun d' => Ψ (Sum.elim d' (r + fun k => P.x (Sum.inr k))) :=
    funext (contractZ_mulVec _ Ψ)
  rw [contractZ_mulVec, toMatrix_mulVec_sumElim, Pi.smul_apply, smul_eq_mul, h]
  rfl

theorem contractZ_mulVec_tensor (r : ι → F2) (χ ζ : (ι → F2) → ℂ) :
    contractZ r *ᵥ tensor (Equiv.refl (ι ⊕ ι)) χ ζ = ζ r • χ := by
  funext d
  rw [contractZ_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The total Pauli operator of a branch of a bit-flip comparison pushed to the readout. -/
def bitTotal (G M : Pauli (ι ⊕ ι)) (k a : Symp ι F2) : Pauli (ι ⊕ ι) :=
  M * (G * cnotDAConj (inPauli k a))

/-- **One bit-flip comparison on a Pauli branch, in Hilbert space.** -/
theorem bit_chain {A : Submodule F2 (ι → F2)} (r : ι → F2) (G M : Pauli (ι ⊕ ι))
    (k a : Symp ι F2) {χ : (ι → F2) → ℂ} (hχ : ∀ d ∉ A, χ d = 0) :
    contractZ r *ᵥ (Pauli.toMatrix M *ᵥ (Pauli.toMatrix G *ᵥ (cnotDAMat *ᵥ
      tensor (Equiv.refl (ι ⊕ ι)) (frameState k χ) (frameState a (subState A))))) =
      (Pauli.phaseChar (bitTotal G M k a).phase *
        sgn ((fun i => (bitTotal G M k a).z (Sum.inr i)) ⬝ᵥ
          (r + fun i => (bitTotal G M k a).x (Sum.inr i))) *
        subState A (r + fun i => (bitTotal G M k a).x (Sum.inr i))) •
        frameState (dataSymp (bitTotal G M k a)) χ := by
  rw [frameState, frameState, toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ ι)) _
    (GenPauli.ofSymp_phase a), ← inPauli, cnotDAMat_mulVec_toMatrix, cnotDAMat_mulVec_tensor hχ,
    toMatrix_mulVec_toMatrix, toMatrix_mulVec_toMatrix, contractZ_mulVec_toMatrix,
    contractZ_mulVec_tensor, Matrix.mulVec_smul, smul_smul, frameState, mul_assoc M]
  rfl

/-- **The bit-flip comparison as a circuit** with the record `r`: the preparation circuit `Pc` of
the copy, the transversal `CNOT` from the kept block to the copy, its faults, the faults before
the readout and the transversal `Z` readout of the copy. -/
noncomputable def bitGadget (Pc : LocGadget ι Lc ((ι → F2) → ℂ)) (r : ι → F2) :
    LocGadget (ι ⊕ ι) (StepLoc Lc ι) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := stepSupp Pc id
  eval := mlSumElim (LinearMap.mk₂ ℂ (fun ζ M => contractZ r * M * embedX ζ)
      (fun ζ ζ' M => by rw [map_add, Matrix.mul_add])
      (fun c ζ M => by rw [map_smul, Matrix.mul_smul])
      (fun ζ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
      (fun c ζ M => by rw [Matrix.mul_smul, Matrix.smul_mul]))
    (Pc.eval.compLinearMap fun _ => restrictLin Sum.inr)
    (mlSumElim seqBilQ (layerQ cnotDAMat) (layerQ 1))

theorem bitGadget_pauliBranch (Pc : LocGadget ι Lc ((ι → F2) → ℂ)) (r : ι → F2)
    (Pf : StepLoc Lc ι → Pauli (ι ⊕ ι)) :
    (bitGadget Pc r).pauliBranch Pf =
      contractZ r * (Pauli.toMatrix (lprod fun k => Pf (Sum.inr (Sum.inr k))) * 1 *
        (Pauli.toMatrix (lprod fun k => Pf (Sum.inr (Sum.inl k))) * cnotDAMat)) *
        embedX (Pc.eval fun l => restrictLin Sum.inr (Pauli.toMatrix (Pf (Sum.inl l)))) := by
  simp only [LocGadget.pauliBranch, bitGadget, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
    LinearMap.mul_apply', layerQ_pauli, LinearMap.mk₂_apply, MultilinearMap.compLinearMap_apply]

/-- The faults of a bit-flip comparison read off the layers of Pauli faults: the kept side
(control) and the copy side (target) of the gate faults and the `X` parts of the readout faults
of the copy. -/
def bitFaults (G M : Pauli (ι ⊕ ι)) : CompareFaults ι :=
  ⟨Symp.mk (fun i => G.x (Sum.inl i)) (fun i => G.z (Sum.inl i)),
    Symp.mk (fun i => G.x (Sum.inr i)) (fun i => G.z (Sum.inr i)), fun i => M.x (Sum.inr i)⟩

/-- **Figure 13.1, bit-flip comparison, in Hilbert space.** A copy of the state of `A` from a
preparation circuit whose Pauli branches realize a frame gadget `E`, a transversal `CNOT` from
the kept block to the copy, faults, and the transversal `Z` readout of the copy with the record
`r`: every Pauli branch maps the frame `k` on a vector supported on `A` to a multiple of the
frame `bitOut k a ψ`, and when the multiple does not vanish the record plus `bitRec k a ψ` lies
in `A`. -/
theorem bitGadget_realizes {A : Submodule F2 (ι → F2)} {X : Set ((ι → F2) → ℂ)}
    (hX : ∀ χ ∈ X, ∀ d ∉ A, χ d = 0) {Φa : Type*} {Ga : PrepGadget ι Φa}
    {Pc : LocGadget ι Lc ((ι → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli ι), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Ga Ψ.card (subState A) (Pc.pauliBranch Pf))
    (r : ι → F2) {Φ : Finset (StepLoc Lc ι)} {Pf : StepLoc Lc ι → Pauli (ι ⊕ ι)}
    (hPf : (bitGadget Pc r).IsPauliFault Φ Pf) :
    RealizesTr X (fun k (b : Φa × CompareFaults ι) => bitOut k (Ga.out b.1) b.2)
      (fun k b => (r + bitRec k (Ga.out b.1) b.2) ∈ A)
      (fun b => Ga.faults b.1 + b.2.count) Φ.card ((bitGadget Pc r).pauliBranch Pf) := by
  classical
  obtain ⟨hPf1, hPf2⟩ := hPf
  obtain ⟨hF, hr⟩ := restrict_pauli Pc Sum.inr_injective (Pf := fun l => Pf (Sum.inl l))
    (Φ' := Φ.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φa, hφa, cα, hα⟩ := hPc _ _ hF
  set G := lprod fun k => Pf (Sum.inr (Sum.inl k))
  set Mf := lprod fun k => Pf (Sum.inr (Sum.inr k))
  have hG : ∀ q ∈ G.support, ∃ k ∈ Φ.toRight.toLeft,
      q ∈ ({Sum.inl k, Sum.inr k} : Finset (ι ⊕ ι)) :=
    fun q hq => mem_support_lprod (supp := fun k => {Sum.inl k, Sum.inr k})
      (fun k hk => hPf1 _ (by simpa using hk)) (fun k hk => hPf2 _ (by simpa using hk)) hq
  have hM : ∀ q ∈ Mf.support, ∃ k ∈ Φ.toRight.toRight, q ∈ ({Sum.inr k} : Finset (ι ⊕ ι)) :=
    fun q hq => mem_support_lprod (supp := fun k => {Sum.inr k})
      (fun k hk => hPf1 _ (by simpa using hk)) (fun k hk => hPf2 _ (by simpa using hk)) hq
  have hGk : ∀ k ∉ Φ.toRight.toLeft, (G.x (Sum.inl k) = 0 ∧ G.z (Sum.inl k) = 0) ∧
      (G.x (Sum.inr k) = 0 ∧ G.z (Sum.inr k) = 0) := by
    intro k hk
    constructor <;> refine pauli_eq_zero_of_support fun hq => ?_ <;>
      obtain ⟨k', hk', hq'⟩ := hG _ hq <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at hq' <;>
      exact hk (hq' ▸ hk')
  have hMd : ∀ i, Mf.x (Sum.inl i) = 0 ∧ Mf.z (Sum.inl i) = 0 := fun i =>
    pauli_eq_zero_of_support fun hq => by
      obtain ⟨k, -, hk⟩ := hM _ hq
      simp at hk
  have hMk : ∀ k ∉ Φ.toRight.toRight, Mf.x (Sum.inr k) = 0 := fun k hk =>
    (pauli_eq_zero_of_support fun hq => by
      obtain ⟨k', hk', hq'⟩ := hM _ hq
      simp only [Finset.mem_singleton, Sum.inr.injEq] at hq'
      exact hk (hq' ▸ hk')).1
  have hcount : Ga.faults φa + (bitFaults G Mf).count ≤ Φ.card := by
    have h1 : gateCount (bitFaults G Mf).ctrl (bitFaults G Mf).tgt ≤ Φ.toRight.toLeft.card := by
      refine Finset.card_le_card fun k hk => ?_
      by_contra hk'
      have h := hGk k hk'
      simp only [Finset.mem_union, Symp.mem_support, bitFaults] at hk
      simp [h.1.1, h.1.2, h.2.1, h.2.2] at hk
    have h2 : hammingNorm (bitFaults G Mf).flip ≤ Φ.toRight.toRight.card :=
      hammingNorm_le_card_of_forall _ fun k hk => hMk k hk
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    have h4 : #Φ.toRight.toLeft + #Φ.toRight.toRight = #Φ.toRight :=
      Finset.card_toLeft_add_card_toRight (u := Φ.toRight)
    unfold CompareFaults.count
    omega
  intro k
  refine ⟨(φa, bitFaults G Mf), hcount, ?_⟩
  have hx : (fun i => (bitTotal G Mf k (Ga.out φa)).x (Sum.inr i)) + r =
      r + bitRec k (Ga.out φa) (bitFaults G Mf) := by
    funext i
    rw [bitRec_eq]
    simp [bitTotal, cnotDAConj, cnotDA, inPauli, glueP, bitFaults]
    ring
  have hdata : dataSymp (bitTotal G Mf k (Ga.out φa)) = bitOut k (Ga.out φa) (bitFaults G Mf) := by
    apply Symp.ext_xz <;> funext i
    · rw [x_bitOut]
      simp [dataSymp, bitTotal, cnotDAConj, cnotDA, inPauli, glueP, bitFaults, (hMd i).1]
      ring
    · rw [z_bitOut]
      simp [dataSymp, bitTotal, cnotDAConj, cnotDAAdj, inPauli, glueP, bitFaults, (hMd i).2]
      ring
  refine ⟨cα * (Pauli.phaseChar (bitTotal G Mf k (Ga.out φa)).phase *
    sgn ((fun i => (bitTotal G Mf k (Ga.out φa)).z (Sum.inr i)) ⬝ᵥ
      (r + fun i => (bitTotal G Mf k (Ga.out φa)).x (Sum.inr i))) *
    subState A (r + fun i => (bitTotal G Mf k (Ga.out φa)).x (Sum.inr i))), fun hc => ?_,
    fun χ hχ => ?_⟩
  · have h0 := right_ne_zero_of_mul (right_ne_zero_of_mul hc)
    by_contra hA
    apply h0
    have hA' : (r + fun i => (bitTotal G Mf k (Ga.out φa)).x (Sum.inr i)) ∉ A := by
      rwa [add_comm, hx]
    simp [subState, hA']
  · have hanc : Pc.eval (fun l => restrictLin Sum.inr (Pauli.toMatrix (Pf (Sum.inl l)))) =
        cα • frameState (Ga.out φa) (subState A) := by
      rw [← hα]
      exact congrArg Pc.eval hr
    rw [bitGadget_pauliBranch, hanc, map_smul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, embedX_mulVec, bit_chain r G Mf k _ (hX χ hχ), hdata, smul_smul]

end Bit

/-! ### CSS-type encoded states as stabilizer codes -/

section StateCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The stabilizer code of the CSS-type state of a binary code `A`**: `X` stabilizers from `A`
and `Z` stabilizers from `A^⊥`; its code space is spanned by `subState A` (for `A = C_X` this is
`|0̄…0̄⟩` of a CSS code, for `A = C_Z^⊥` it is `|+̄…+̄⟩`). -/
def stateCode (A : Submodule F2 (ι → F2)) : CSSCode ι where
  C_X := A
  C_Z := LinearCode.dual A
  orth := le_of_eq (LinearCode.dual_dual A).symm

omit [DecidableEq ι] in
theorem hat_stateCode (A : Submodule F2 (ι → F2)) :
    (stateCode A).toStabCode.hat = cssHat A (LinearCode.dual A) := by
  ext v
  rw [CSSCode.mem_hat_toStabCode, mem_cssHat]
  rfl

omit [DecidableEq ι] in
theorem isStateHat_stateCode (A : Submodule F2 (ι → F2)) :
    IsStateHat (stateCode A).toStabCode.hat := by
  rw [hat_stateCode]
  exact isStateHat_zeroHat (stateCode A)

theorem subState_mem_codeSpace (A : Submodule F2 (ι → F2)) :
    subState A ∈ (stateCode A).toStabCode.codeSpace := by
  classical
  have h := CSSCode.cosetState_mem_codeSpace (C := stateCode A) (u := 0)
    ((stateCode A).C_Z.dual.zero_mem)
  convert h using 1
  funext y
  simp [subState, CSSCode.cosetState, stateCode]

/-- The codewords of the code of the state of `A` are supported on `A`. -/
theorem stateCode_support {A : Submodule F2 (ι → F2)} {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ (stateCode A).toStabCode.codeSpace) : ∀ d ∉ A, χ d = 0 := fun d hd =>
  cssCodeword_eq_zero hχ (by
    change d ∉ LinearCode.dual (LinearCode.dual A)
    rwa [LinearCode.dual_dual])

/-- The codewords of the code of the state of `A` are invariant under the words of `A`. -/
theorem stateCode_invariant {A : Submodule F2 (ι → F2)} {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ (stateCode A).toStabCode.codeSpace) : ∀ c ∈ A, ∀ d, χ (d + c) = χ d :=
  fun _ hc d => cssCodeword_add hχ hc d

omit [DecidableEq ι] in
/-- A CSS code lies below the code of its `|0̄⟩`. -/
theorem toStabCode_le_stateCode_zero (C : CSSCode ι) :
    C.toStabCode ≤ (stateCode C.C_X).toStabCode := fun _ hP =>
  ⟨hP.1, C.C_Z_le_C_X_dual hP.2.1, hP.2.2⟩

end StateCode

/-! ### Figure 13.3: the optimized verified `|0̄⟩` in Hilbert space -/

section Fig133

variable {ι Lk La lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **The verification of Figure 13.3 as a circuit** with the record `r` of the readout: the
kept copy from the encoder circuit `Pk` (the data block), the compared copy from the encoder
circuit `Pa`, the transversal `CNOT` from the kept copy to the compared one, faults and the
transversal `Z` readout of the compared copy. -/
noncomputable def fig133Circuit [Fintype Lk] (Pk : LocGadget ι Lk ((ι → F2) → ℂ))
    (Pa : LocGadget ι La ((ι → F2) → ℂ)) (r : ι → F2) :
    LocGadget (ι ⊕ ι) (Lk ⊕ StepLoc La ι) ((ι → F2) → ℂ) :=
  applyGadget Pk Sum.inl (bitGadget Pa r)

/-- **Figure 13.3 in Hilbert space, arbitrary CP faults** (Gottesman, Section 13.1.2, `t = 1`).
Let every `Z` frame be within one error of `A^⊥` (for `|0̄⟩` of the Steane code, `A^⊥` is the
perfect Hamming code), and let the two copies be made by encoder circuits whose Pauli branches
realize a frame preparation gadget `E` that is exact when it has no fault. For every accepted
record `r ∈ A`, every fault path `Φ` (both encoders, the `CNOT` and the readout) and every choice
of Kraus operators of arbitrary CP maps at the locations of `Φ`, the kept copy satisfies the
Hilbert PPP and PCP with `#Φ` faults for every code `S` below the code of the state of `A` (of
distance at least `3`), the target being the logical state of `subState A`. -/
theorem fig133Circuit_hilbert_isPrep [Finite κs] [Fintype Lk] [Finite La]
    {A : Submodule F2 (ι → F2)} {S : StabCode ι} (hST : S ≤ (stateCode A).toStabCode)
    (hcov : ∀ z : ι → F2, ∃ b ∈ LinearCode.dual A, hammingNorm (z + b) ≤ 1) {Φe : Type*}
    {E : PrepGadget ι Φe} (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A (LinearCode.dual A))
    {Pk : LocGadget ι Lk ((ι → F2) → ℂ)} {Pa : LocGadget ι La ((ι → F2) → ℂ)}
    (hPk : ∀ (Ψ : Finset Lk) (Pf : Lk → Pauli ι), Pk.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (subState A) (Pk.pauliBranch Pf))
    (hPa : ∀ (Ψ : Finset La) (Pf : La → Pauli ι), Pa.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (subState A) (Pa.pauliBranch Pf))
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE 3) (r : ι → F2) (hr : r ∈ A) {Φ : Finset (Lk ⊕ StepLoc La ι)}
    {B : Lk ⊕ StepLoc La ι → Type*} {K : ∀ l, B l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ}
    (hK : (fig133Circuit Pk Pa r).IsKrausFault Φ K) (a : ∀ l, B l) :
    Gadget.IsPrep F z 1 ((F.encoderMatrix z)ᴴ *ᵥ subState A)
      ((fig133Circuit Pk Pa r).krausOp K a) Φ.card := by
  let := Fintype.ofFinite La
  have hζT := subState_mem_codeSpace A
  have henc : F.encoderMatrix z *ᵥ ((F.encoderMatrix z)ᴴ *ᵥ subState A) = subState A :=
    Gadget.encoderMatrix_mulVec_conjTranspose_mulVec F z (StabCode.codeSpace_anti hST hζT)
  have hFB := fig133_decodes hE hcov
  have hP := hFB.isPPP (V := S.hat) (by
    rw [← hat_stateCode]
    exact hat_le_dual_of_le hST (isStateHat_stateCode A))
  have hC := hFB.isPCP
  rw [← hat_stateCode] at hC
  refine Gadget.mem_prepSpace.1 (LocGadget.krausOp_mem_of_forall_pauli _
    (fun Pf hPf => Gadget.mem_prepSpace.2 ?_) hK a)
  obtain ⟨hF, h2, hval⟩ := applyGadget_pauli Pk Sum.inl_injective _ hPf
  rw [fig133Circuit, hval]
  obtain ⟨φk, hφk, ck, hk⟩ := hPk _ _ hF
  have hbit := (bitGadget_realizes (X := {F.encoderMatrix z *ᵥ
    ((F.encoderMatrix z)ᴴ *ᵥ subState A)}) (A := A) (fun χ hχ => by
      rw [Set.mem_singleton_iff.1 hχ, henc]
      exact stateCode_support hζT) hPa r h2)
  refine isPrep_of_realizesTr hST F z hMin (t := 1) hd (by rw [henc]; exact hζT) hP hC hbit
    {E.out φk} (fun w hw b hok hb => ?_) ?_
  · obtain rfl := Set.mem_singleton_iff.1 hw
    have hacc : bitRec (E.out φk) (E.out b.1) b.2 ∈ A := by
      have := A.add_mem hok hr
      rwa [add_comm r, add_assoc, f2_add_self, add_zero] at this
    refine ⟨⟨⟨φk, b.1, b.2⟩, hacc⟩, ?_, rfl⟩
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    change E.faults φk + E.faults b.1 + b.2.count ≤ _
    change E.faults b.1 + b.2.count ≤ #Φ.toRight at hb
    omega
  · rw [hk, henc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨E.out φk, rfl, rfl⟩)

/-- **Figure 13.3 in Hilbert space for `|0̄⟩` of a CSS code** whose `Z` frames are all within one
error of `C_X^⊥` (for instance the Steane code, `steane_covering`). -/
theorem fig133Circuit_zero_hilbert_isPrep [Finite κs] [Fintype Lk] [Finite La] (C : CSSCode ι)
    (hcov : ∀ z : ι → F2, ∃ b ∈ C.C_X.dual, hammingNorm (z + b) ≤ 1) {Φe : Type*}
    {E : PrepGadget ι Φe} (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat C)
    {Pk : LocGadget ι Lk ((ι → F2) → ℂ)} {Pa : LocGadget ι La ((ι → F2) → ℂ)}
    (hPk : ∀ (Ψ : Finset Lk) (Pf : Lk → Pauli ι), Pk.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (zeroState C) (Pk.pauliBranch Pf))
    (hPa : ∀ (Ψ : Finset La) (Pf : La → Pauli ι), Pa.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (zeroState C) (Pa.pauliBranch Pf))
    (F : C.toStabCode.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : C.toStabCode.DistGE 3) (r : ι → F2) (hr : r ∈ C.C_X)
    {Φ : Finset (Lk ⊕ StepLoc La ι)} {B : Lk ⊕ StepLoc La ι → Type*}
    {K : ∀ l, B l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ}
    (hK : (fig133Circuit Pk Pa r).IsKrausFault Φ K) (a : ∀ l, B l) :
    Gadget.IsPrep F z 1 ((F.encoderMatrix z)ᴴ *ᵥ zeroState C)
      ((fig133Circuit Pk Pa r).krausOp K a) Φ.card :=
  fig133Circuit_hilbert_isPrep (toStabCode_le_stateCode_zero C) hcov hE hPk hPa F z hMin hd r hr
    hK a

/-- **Figure 13.3 in Hilbert space for the Steane code, unconditionally**: `|0̄⟩` of the
`[[7, 1, 3]]` code verified as in Figure 13.3, both copies from the ideal preparation of `|0̄⟩`
followed by a fault location on each qubit, satisfies the Hilbert PPP and PCP for `t = 1`
under arbitrary CP faults, for every accepted record. -/
theorem steane_fig133Circuit_hilbert_isPrep [Finite κs] {lam' : Type*} [Fintype lam']
    [DecidableEq lam'] (F : Steane713.code.Frame lam' κs) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (r : Fin 7 → F2) (hr : r ∈ Steane713.css.C_X)
    {Φ : Finset (Fin 7 ⊕ StepLoc (Fin 7) (Fin 7))} {B : Fin 7 ⊕ StepLoc (Fin 7) (Fin 7) → Type*}
    {K : ∀ l, B l → Matrix (Fin 7 ⊕ Fin 7 → F2) (Fin 7 ⊕ Fin 7 → F2) ℂ}
    (hK : (fig133Circuit (idealPrep (zeroState Steane713.css))
      (idealPrep (zeroState Steane713.css)) r).IsKrausFault Φ K) (a : ∀ l, B l) :
    Gadget.IsPrep F z 1 ((F.encoderMatrix z)ᴴ *ᵥ zeroState Steane713.css)
      ((fig133Circuit (idealPrep (zeroState Steane713.css))
        (idealPrep (zeroState Steane713.css)) r).krausOp K a) Φ.card := by
  have hE : ∀ φ, (PrepGadget.idealWithError (Fin 7)).faults φ = 0 →
      (PrepGadget.idealWithError (Fin 7)).out φ ∈ zeroHat Steane713.css := fun φ h => by
    change Symp.weight φ = 0 at h
    rw [Symp.weight_eq_zero.1 h]
    exact (zeroHat Steane713.css).zero_mem
  exact fig133Circuit_zero_hilbert_isPrep Steane713.css steane_covering hE
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf) (fun _ _ hPf => idealPrep_realizesPrep _ hPf)
    F z hMin Steane713.distGE_code r hr hK a

end Fig133

/-! ### Figure 13.2: one group of the two-level verification -/

section Survivor

variable {ι Le : Type*} [Fintype ι] [DecidableEq ι] {Φe : Type*}

/-- The frame of a group survivor of Figure 13.2 for a branch `b = (enc, phase)` of the encoders
and the phase comparisons of the group. -/
def survOut (E : PrepGadget ι Φe) (t : ℕ) (b : (ℕ → Φe) × (ℕ → CompareFaults ι)) : Symp ι F2 :=
  groupTraj (E.out (b.1 0)) (fun i => E.out (b.1 (i + 1))) b.2 t

/-- The faults of a group: its `t + 1` encoders and `t` phase comparisons. -/
def survFaults (E : PrepGadget ι Φe) (t : ℕ) (b : (ℕ → Φe) × (ℕ → CompareFaults ι)) : ℕ :=
  ∑ i ∈ range (t + 1), E.faults (b.1 i) + ∑ i ∈ range t, (b.2 i).count

/-- The phase comparisons of a group are consistent with the records `rph`. -/
def survOk (E : PrepGadget ι Φe) (A : Submodule F2 (ι → F2)) (t : ℕ) (rph : ℕ → ι → F2)
    (b : (ℕ → Φe) × (ℕ → CompareFaults ι)) : Prop :=
  ∀ i < t, rph i + phaseRec (groupTraj (E.out (b.1 0)) (fun i => E.out (b.1 (i + 1))) b.2 i)
    (E.out (b.1 (i + 1))) (b.2 i) ∈ LinearCode.dual A

/-- **One group of Figure 13.2 as a circuit**: the kept copy from the encoder circuit `Pe` (data
block) and `t` phase comparisons with copies from the same encoder circuit (records `rph i`). -/
noncomputable def survCircuit [Fintype Le] (Pe : LocGadget ι Le ((ι → F2) → ℂ)) (t : ℕ)
    (rph : ℕ → ι → F2) : LocGadget (ι ⊕ ι) (Le ⊕ SeqLoc (StepLoc Le ι) t) ((ι → F2) → ℂ) :=
  applyGadget Pe Sum.inl (seqGadget (fun i => stepGadget (xLayer ι) (xCat ι).pos Pe (rph i)) t)

omit [DecidableEq ι] in
theorem genTraj_eq_groupTraj {β : Type*} (E : PrepGadget ι Φe) (k : Symp ι F2)
    (ψ : ℕ → Φe × β) (g : β → CompareFaults ι) :
    ∀ n, genTraj (fun _ k b => phaseOut k (E.out b.1) (g b.2)) k ψ n =
      groupTraj k (fun i => E.out (ψ i).1) (fun i => g (ψ i).2) n
  | 0 => rfl
  | n + 1 => by
    change phaseOut (genTraj _ k ψ n) _ _ = phaseOut (groupTraj k _ _ n) _ _
    rw [genTraj_eq_groupTraj E k ψ g n]

/-- **The Pauli branches of one group realize its survivor**: a multiple of the frame state of the
survivor for one branch with at most as many faults as faulty locations, consistent with the
accepted phase records when the multiple does not vanish. -/
theorem survCircuit_realizes [Fintype Le] {A : Submodule F2 (ι → F2)} {E : PrepGadget ι Φe}
    {Pe : LocGadget ι Le ((ι → F2) → ℂ)}
    (hPe : ∀ (Ψ : Finset Le) (Pf : Le → Pauli ι), Pe.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (subState A) (Pe.pauliBranch Pf))
    (t : ℕ) (rph : ℕ → ι → F2) {Φ : Finset (Le ⊕ SeqLoc (StepLoc Le ι) t)}
    {Pf : Le ⊕ SeqLoc (StepLoc Le ι) t → Pauli (ι ⊕ ι)}
    (hPf : (survCircuit Pe t rph).IsPauliFault Φ Pf) :
    ∃ b, survFaults E t b ≤ Φ.card ∧ ∃ c : ℂ, (c ≠ 0 → survOk E A t rph b) ∧
      (survCircuit Pe t rph).pauliBranch Pf = c • frameState (survOut E t b) (subState A) := by
  have hne : Nonempty (Φe × CatFaults ι) := ⟨((hPe ∅ (fun _ => 1)
    ⟨fun l hl => absurd hl (Finset.notMem_empty l), fun _ _ => rfl⟩).choose, ⟨0, 0, 0⟩)⟩
  obtain ⟨hF, h2, hval⟩ := applyGadget_pauli Pe Sum.inl_injective _ hPf
  obtain ⟨φ0, hφ0, c0, h0⟩ := hPe _ _ hF
  have hseq := seqGadget_realizesTr {subState A} _
    (fun _ k (b : Φe × CatFaults ι) => phaseOut k (E.out b.1) (catToCompare b.2))
    (fun i k b => (rph i + phaseRec k (E.out b.1) (catToCompare b.2)) ∈ LinearCode.dual A)
    (fun _ b => E.faults b.1 + (catToCompare b.2).count)
    (fun i _ _ h => phaseStep_realizes (A := A) (X := {subState A}) (fun χ hχ => by
      rw [Set.mem_singleton_iff.1 hχ]
      exact stateCode_invariant (subState_mem_codeSpace A)) hPe (rph i) h) t h2
  obtain ⟨ψ, hψ, c1, hok, hχ⟩ := hseq (E.out φ0)
  set b : (ℕ → Φe) × (ℕ → CompareFaults ι) :=
    (fun i => Nat.casesOn i φ0 fun j => (ψ j).1, fun i => catToCompare (ψ i).2) with hbdef
  have hout : survOut E t b =
      groupTraj (E.out φ0) (fun i => E.out (ψ i).1) (fun i => catToCompare (ψ i).2) t := rfl
  refine ⟨b, ?_, c1 * c0, fun hc i hi => ?_, ?_⟩
  · change ∑ i ∈ range (t + 1), E.faults (b.1 i) + ∑ i ∈ range t, (b.2 i).count ≤ _
    rw [Finset.sum_range_succ']
    change ∑ i ∈ range t, E.faults (ψ i).1 + E.faults φ0 +
      ∑ i ∈ range t, (catToCompare (ψ i).2).count ≤ _
    change ∑ j ∈ range t, (E.faults (ψ j).1 + (catToCompare (ψ j).2).count) ≤ _ at hψ
    rw [Finset.sum_add_distrib] at hψ
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    omega
  · have h := hok (left_ne_zero_of_mul hc) i hi
    rwa [genTraj_eq_groupTraj E (E.out φ0) ψ catToCompare] at h
  · rw [survCircuit, hval, h0, Matrix.mulVec_smul, hχ _ rfl, smul_smul, hout]
    simp only [genTraj_eq_groupTraj E (E.out φ0) ψ catToCompare, mul_comm c0]

end Survivor

/-! ### The bit-flip comparison with a copy produced on a larger register -/

section BitQ

variable {ι Qa Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype Qa] [DecidableEq Qa]

/-- The qubits of the locations of a bit-flip comparison with a copy made by a circuit on the
register `Qa`, whose output block is `ea (ι)`. -/
def bitSuppQ (Pc : LocGadget Qa Lc ((ι → F2) → ℂ)) (ea : ι → Qa) :
    StepLoc Lc ι → Finset (ι ⊕ Qa)
  | Sum.inl l => (Pc.supp l).image Sum.inr
  | Sum.inr (Sum.inl i) => {Sum.inl i, Sum.inr (ea i)}
  | Sum.inr (Sum.inr i) => {Sum.inr (ea i)}

/-- A layer of fault locations of the register `ι ⊕ Qa` acting on `ι ⊕ ea (ι)`, read on the two
blocks, after the matrix `F`. -/
noncomputable def layerR (ea : ι → Qa) (F : Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι => Matrix (ι ⊕ Qa → F2) (ι ⊕ Qa → F2) ℂ)
      (Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ) :=
  (LinearMap.mulRight ℂ F).compMultilinearMap
    ((prodML ι _).compLinearMap fun _ => restrictLin (Sum.map id ea))

/-- **The bit-flip comparison of the kept block with a copy produced by a circuit `Pc` on a larger
register** (the survivors of Figure 13.2): transversal `CNOT` from the kept block to the output
block `ea (ι)` of the copy, faults, and the transversal `Z` readout of the copy. -/
noncomputable def bitGadgetQ (Pc : LocGadget Qa Lc ((ι → F2) → ℂ)) (ea : ι → Qa) (r : ι → F2) :
    LocGadget (ι ⊕ Qa) (StepLoc Lc ι) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := bitSuppQ Pc ea
  eval := mlSumElim (LinearMap.mk₂ ℂ (fun ζ M => contractZ r * M * embedX ζ)
      (fun ζ ζ' M => by rw [map_add, Matrix.mul_add])
      (fun c ζ M => by rw [map_smul, Matrix.mul_smul])
      (fun ζ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
      (fun c ζ M => by rw [Matrix.mul_smul, Matrix.smul_mul]))
    (Pc.eval.compLinearMap fun _ => restrictLin Sum.inr)
    (mlSumElim seqBilQ (layerR ea cnotDAMat) (layerR ea 1))

/-- **The Pauli branches of the bit-flip comparison with a copy from a larger register realize
the frame comparison** `bitOut`, `bitRec`, when the Pauli branches of the copy circuit are
multiples of frame states of the state of `A` (consistently with their own records). -/
theorem bitGadgetQ_realizes {A : Submodule F2 (ι → F2)} {X : Set ((ι → F2) → ℂ)}
    (hX : ∀ χ ∈ X, ∀ d ∉ A, χ d = 0) {β : Type*} {OutA : β → Symp ι F2} {okA : β → Prop}
    {fA : β → ℕ} {Pc : LocGadget Qa Lc ((ι → F2) → ℂ)} {ea : ι → Qa}
    (hea : Function.Injective ea)
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli Qa), Pc.IsPauliFault Ψ Pf →
      ∃ b, fA b ≤ Ψ.card ∧ ∃ c : ℂ, (c ≠ 0 → okA b) ∧
        Pc.pauliBranch Pf = c • frameState (OutA b) (subState A))
    (r : ι → F2) {Φ : Finset (StepLoc Lc ι)} {Pf : StepLoc Lc ι → Pauli (ι ⊕ Qa)}
    (hPf : (bitGadgetQ Pc ea r).IsPauliFault Φ Pf) :
    RealizesTr X (fun k (b : β × CompareFaults ι) => bitOut k (OutA b.1) b.2)
      (fun k b => okA b.1 ∧ (r + bitRec k (OutA b.1) b.2) ∈ A)
      (fun b => fA b.1 + b.2.count) Φ.card ((bitGadgetQ Pc ea r).pauliBranch Pf) := by
  classical
  obtain ⟨hPf1, hPf2⟩ := hPf
  have hem : Function.Injective (Sum.map id ea : ι ⊕ ι → ι ⊕ Qa) :=
    Sum.map_injective.2 ⟨Function.injective_id, hea⟩
  obtain ⟨hF, hr⟩ := restrict_pauli Pc Sum.inr_injective (Pf := fun l => Pf (Sum.inl l))
    (Φ' := Φ.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨bA, hbA, cα, hokA, hα⟩ := hPc _ _ hF
  have hrange : ∀ l, (∀ q ∉ Set.range (Sum.map id ea), (Pf l).x q = 0 ∧ (Pf l).z q = 0) ∨
      Pf l = 1 → restrictLin (Sum.map id ea) (Pauli.toMatrix (Pf l)) =
        Pauli.toMatrix (pullP (Sum.map id ea) (Pf l)) := fun l h => by
    rcases h with h | h
    · exact restrictLin_toMatrix hem h
    · exact restrictLin_toMatrix hem fun q _ => by rw [h]; exact ⟨rfl, rfl⟩
  have hgate : ∀ i, (∀ q ∉ Set.range (Sum.map id ea),
      (Pf (Sum.inr (Sum.inl i))).x q = 0 ∧ (Pf (Sum.inr (Sum.inl i))).z q = 0) ∨
        Pf (Sum.inr (Sum.inl i)) = 1 := fun i => by
    by_cases hi : Sum.inr (Sum.inl i) ∈ Φ
    · left
      intro q hq
      refine pauli_eq_zero_of_support fun hq' => hq ?_
      have := hPf1 _ hi hq'
      simp only [bitGadgetQ, bitSuppQ, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
    · exact Or.inr (hPf2 _ hi)
  have hmeas : ∀ i, (∀ q ∉ Set.range (Sum.map id ea),
      (Pf (Sum.inr (Sum.inr i))).x q = 0 ∧ (Pf (Sum.inr (Sum.inr i))).z q = 0) ∨
        Pf (Sum.inr (Sum.inr i)) = 1 := fun i => by
    by_cases hi : Sum.inr (Sum.inr i) ∈ Φ
    · left
      intro q hq
      refine pauli_eq_zero_of_support fun hq' => hq ?_
      have := hPf1 _ hi hq'
      simp only [bitGadgetQ, bitSuppQ, Finset.mem_singleton] at this
      rw [this]
      exact ⟨Sum.inr i, rfl⟩
    · exact Or.inr (hPf2 _ hi)
  set G := lprod fun i => pullP (Sum.map id ea) (Pf (Sum.inr (Sum.inl i)))
  set Mf := lprod fun i => pullP (Sum.map id ea) (Pf (Sum.inr (Sum.inr i)))
  have hpull : ∀ l ∈ Φ, ∀ q ∈ (pullP (Sum.map id ea) (Pf l)).support,
      Sum.map id ea q ∈ (Pf l).support := fun l _ q hq => by
    simpa [GenPauli.mem_support] using hq
  have hG : ∀ q ∈ G.support, ∃ k ∈ Φ.toRight.toLeft,
      q ∈ ({Sum.inl k, Sum.inr k} : Finset (ι ⊕ ι)) := by
    intro q hq
    refine mem_support_lprod (supp := fun k => {Sum.inl k, Sum.inr k}) (fun k hk j hj => ?_)
      (fun k hk => by rw [hPf2 _ (by simpa using hk)]; rfl) hq
    have h1 := hPf1 _ (by simpa using hk) (hpull _ (by simpa using hk) j hj)
    simp only [bitGadgetQ, bitSuppQ, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    rcases j with j | j <;> simp_all [hea.eq_iff]
  have hM : ∀ q ∈ Mf.support, ∃ k ∈ Φ.toRight.toRight, q ∈ ({Sum.inr k} : Finset (ι ⊕ ι)) := by
    intro q hq
    refine mem_support_lprod (supp := fun k => {Sum.inr k}) (fun k hk j hj => ?_)
      (fun k hk => by rw [hPf2 _ (by simpa using hk)]; rfl) hq
    have h1 := hPf1 _ (by simpa using hk) (hpull _ (by simpa using hk) j hj)
    simp only [bitGadgetQ, bitSuppQ, Finset.mem_singleton] at h1 ⊢
    rcases j with j | j <;> simp_all [hea.eq_iff]
  have hGk : ∀ k ∉ Φ.toRight.toLeft, (G.x (Sum.inl k) = 0 ∧ G.z (Sum.inl k) = 0) ∧
      (G.x (Sum.inr k) = 0 ∧ G.z (Sum.inr k) = 0) := by
    intro k hk
    constructor <;> refine pauli_eq_zero_of_support fun hq => ?_ <;>
      obtain ⟨k', hk', hq'⟩ := hG _ hq <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or] at hq' <;>
      exact hk (hq' ▸ hk')
  have hMd : ∀ i, Mf.x (Sum.inl i) = 0 ∧ Mf.z (Sum.inl i) = 0 := fun i =>
    pauli_eq_zero_of_support fun hq => by
      obtain ⟨k, -, hk⟩ := hM _ hq
      simp at hk
  have hMk : ∀ k ∉ Φ.toRight.toRight, Mf.x (Sum.inr k) = 0 := fun k hk =>
    (pauli_eq_zero_of_support fun hq => by
      obtain ⟨k', hk', hq'⟩ := hM _ hq
      simp only [Finset.mem_singleton, Sum.inr.injEq] at hq'
      exact hk (hq' ▸ hk')).1
  have hcount : fA bA + (bitFaults G Mf).count ≤ Φ.card := by
    have h1 : gateCount (bitFaults G Mf).ctrl (bitFaults G Mf).tgt ≤ Φ.toRight.toLeft.card := by
      refine Finset.card_le_card fun k hk => ?_
      by_contra hk'
      have h := hGk k hk'
      simp only [Finset.mem_union, Symp.mem_support, bitFaults] at hk
      simp [h.1.1, h.1.2, h.2.1, h.2.2] at hk
    have h2 : hammingNorm (bitFaults G Mf).flip ≤ Φ.toRight.toRight.card :=
      hammingNorm_le_card_of_forall _ fun k hk => hMk k hk
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    have h4 : #Φ.toRight.toLeft + #Φ.toRight.toRight = #Φ.toRight :=
      Finset.card_toLeft_add_card_toRight (u := Φ.toRight)
    unfold CompareFaults.count
    omega
  have hval : (bitGadgetQ Pc ea r).pauliBranch Pf =
      contractZ r * (Pauli.toMatrix Mf * 1 * (Pauli.toMatrix G * cnotDAMat)) *
        embedX (cα • frameState (OutA bA) (subState A)) := by
    rw [← hα]
    change _ = contractZ r * (Pauli.toMatrix Mf * 1 * (Pauli.toMatrix G * cnotDAMat)) *
      embedX (Pc.eval fun l => Pauli.toMatrix (pullP Sum.inr (Pf (Sum.inl l))))
    rw [← hr]
    simp only [LocGadget.pauliBranch, bitGadgetQ, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
      LinearMap.mul_apply', layerR, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, LinearMap.mk₂_apply, LinearMap.mulRight_apply]
    rw [funext fun i => hrange _ (hgate i), funext fun i => hrange _ (hmeas i),
      prodML_toMatrix_lprod, prodML_toMatrix_lprod]
  intro k
  refine ⟨(bA, bitFaults G Mf), hcount, ?_⟩
  have hx : (fun i => (bitTotal G Mf k (OutA bA)).x (Sum.inr i)) + r =
      r + bitRec k (OutA bA) (bitFaults G Mf) := by
    funext i
    rw [bitRec_eq]
    simp [bitTotal, cnotDAConj, cnotDA, inPauli, glueP, bitFaults]
    ring
  have hdata : dataSymp (bitTotal G Mf k (OutA bA)) = bitOut k (OutA bA) (bitFaults G Mf) := by
    apply Symp.ext_xz <;> funext i
    · rw [x_bitOut]
      simp [dataSymp, bitTotal, cnotDAConj, cnotDA, inPauli, glueP, bitFaults, (hMd i).1]
      ring
    · rw [z_bitOut]
      simp [dataSymp, bitTotal, cnotDAConj, cnotDAAdj, inPauli, glueP, bitFaults, (hMd i).2]
      ring
  refine ⟨cα * (Pauli.phaseChar (bitTotal G Mf k (OutA bA)).phase *
    sgn ((fun i => (bitTotal G Mf k (OutA bA)).z (Sum.inr i)) ⬝ᵥ
      (r + fun i => (bitTotal G Mf k (OutA bA)).x (Sum.inr i))) *
    subState A (r + fun i => (bitTotal G Mf k (OutA bA)).x (Sum.inr i))), fun hc => ⟨?_, ?_⟩,
    fun χ hχ => ?_⟩
  · exact hokA (left_ne_zero_of_mul hc)
  · have h0 := right_ne_zero_of_mul (right_ne_zero_of_mul hc)
    by_contra hA
    apply h0
    have hA' : (r + fun i => (bitTotal G Mf k (OutA bA)).x (Sum.inr i)) ∉ A := by
      rwa [add_comm, hx]
    simp [subState, hA']
  · rw [hval, map_smul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, embedX_mulVec, bit_chain r G Mf k _ (hX χ hχ), hdata, smul_smul]

end BitQ

/-! ### Figure 13.2: the two-level verification in Hilbert space -/

section TwoLevel

variable {ι Le lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {Φe : Type*}

/-- The locations of one group of Figure 13.2. -/
abbrev SurvLoc (Le ι : Type*) (t : ℕ) := Le ⊕ SeqLoc (StepLoc Le ι) t

/-- **The two-level verification of Figure 13.2 as a circuit** (Gottesman, Section 13.1.2): the
survivor of group `0` is the kept block; it is compared for bit flips with the survivors of the
groups `1, …, t` in turn (records `rbit g`); group `g` has its own phase records `rph g`. All
`(t + 1)²` copies come from the encoder circuit `Pe`. The register is the kept block, the copy of
the current group's comparisons and the copies of its phase comparisons. -/
noncomputable def twoLevelCircuit [Fintype Le] (Pe : LocGadget ι Le ((ι → F2) → ℂ)) (t : ℕ)
    (rph : ℕ → ℕ → ι → F2) (rbit : ℕ → ι → F2) :
    LocGadget (ι ⊕ (ι ⊕ ι)) (SurvLoc Le ι t ⊕ SeqLoc (StepLoc (SurvLoc Le ι t) ι) t)
      ((ι → F2) → ℂ) :=
  applyGadget (survCircuit Pe t (rph 0)) (Sum.map id Sum.inr)
    (seqGadget (fun g => bitGadgetQ (survCircuit Pe t (rph (g + 1))) Sum.inl (rbit g)) t)

omit [DecidableEq ι] in
theorem genTraj_eq_keepTraj {β : Type*} (Out : β → Symp ι F2) (k : Symp ι F2)
    (ψ : ℕ → β × CompareFaults ι) :
    ∀ n, genTraj (fun _ k b => bitOut k (Out b.1) b.2) k ψ n =
      keepTraj k (fun g => Out (ψ g).1) (fun g => (ψ g).2) n
  | 0 => rfl
  | n + 1 => by
    change bitOut (genTraj _ k ψ n) _ _ = bitOut (keepTraj k _ _ n) _ _
    rw [genTraj_eq_keepTraj Out k ψ n]

/-- **Figure 13.2 in Hilbert space, arbitrary CP faults** (Gottesman, Section 13.1.2, every CSS
code and every `t`). Let the `(t + 1)²` copies be made by an encoder circuit whose Pauli branches
realize a frame preparation gadget `E` that is exact when it has no fault. For every accepted
record (every phase record in `A^⊥`, every bit-flip record in `A`), every fault path `Φ` and every
choice of Kraus operators of arbitrary CP maps at the locations of `Φ`, the kept block
satisfies the Hilbert PPP and PCP with `#Φ` faults, for every code `S` below the code of the
state of `A` of distance at least `2 t + 1`, the target being the logical state of
`subState A`. -/
theorem twoLevelCircuit_hilbert_isPrep [Finite κs] [Fintype Le] {A : Submodule F2 (ι → F2)}
    {S : StabCode ι} (hST : S ≤ (stateCode A).toStabCode) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {E : PrepGadget ι Φe} (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A (LinearCode.dual A))
    {Pe : LocGadget ι Le ((ι → F2) → ℂ)}
    (hPe : ∀ (Ψ : Finset Le) (Pf : Le → Pauli ι), Pe.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (subState A) (Pe.pauliBranch Pf))
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (rph : ℕ → ℕ → ι → F2) (rbit : ℕ → ι → F2)
    (hrph : ∀ g ≤ t, ∀ i < t, rph g i ∈ LinearCode.dual A) (hrbit : ∀ g < t, rbit g ∈ A)
    {Φ : Finset (SurvLoc Le ι t ⊕ SeqLoc (StepLoc (SurvLoc Le ι t) ι) t)}
    {B : SurvLoc Le ι t ⊕ SeqLoc (StepLoc (SurvLoc Le ι t) ι) t → Type*}
    {K : ∀ l, B l → Matrix (ι ⊕ (ι ⊕ ι) → F2) (ι ⊕ (ι ⊕ ι) → F2) ℂ}
    (hK : (twoLevelCircuit Pe t rph rbit).IsKrausFault Φ K) (a : ∀ l, B l) :
    Gadget.IsPrep F z t ((F.encoderMatrix z)ᴴ *ᵥ subState A)
      ((twoLevelCircuit Pe t rph rbit).krausOp K a) Φ.card := by
  have hζT := subState_mem_codeSpace A
  have henc : F.encoderMatrix z *ᵥ ((F.encoderMatrix z)ᴴ *ᵥ subState A) = subState A :=
    Gadget.encoderMatrix_mulVec_conjTranspose_mulVec F z (StabCode.codeSpace_anti hST hζT)
  have hP := twoLevelPrep_isPPP (t := t) (V := S.hat) (by
    rw [← hat_stateCode]
    exact hat_le_dual_of_le hST (isStateHat_stateCode A)) hE
  have hC := twoLevelPrep_isPCP (t := t) hE
  rw [← hat_stateCode] at hC
  refine Gadget.mem_prepSpace.1 (LocGadget.krausOp_mem_of_forall_pauli _
    (fun Pf hPf => Gadget.mem_prepSpace.2 ?_) hK a)
  have hep : Function.Injective (Sum.map id Sum.inr : ι ⊕ ι → ι ⊕ (ι ⊕ ι)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
  obtain ⟨hF, h2, hval⟩ := applyGadget_pauli _ hep _ hPf
  rw [twoLevelCircuit, hval]
  obtain ⟨b0, hb0, c0, hok0, h0⟩ := survCircuit_realizes hPe t (rph 0) hF
  rw [h0, Matrix.mulVec_smul]
  by_cases hc0 : c0 = 0
  · rw [hc0, zero_smul]
    exact Gadget.mem_prepSpace.1 (Submodule.zero_mem _)
  have hok0' := hok0 hc0
  have hne : Nonempty (((ℕ → Φe) × (ℕ → CompareFaults ι)) × CompareFaults ι) :=
    ⟨(b0, ⟨0, 0, 0⟩)⟩
  have hseq := seqGadget_realizesTr {F.encoderMatrix z *ᵥ ((F.encoderMatrix z)ᴴ *ᵥ subState A)}
    _ (fun _ k (b : ((ℕ → Φe) × (ℕ → CompareFaults ι)) × CompareFaults ι) =>
      bitOut k (survOut E t b.1) b.2)
    (fun g k b => survOk E A t (rph (g + 1)) b.1 ∧ (rbit g + bitRec k (survOut E t b.1) b.2) ∈ A)
    (fun _ b => survFaults E t b.1 + b.2.count)
    (fun g _ _ h => bitGadgetQ_realizes (A := A) (fun χ hχ => by
        rw [Set.mem_singleton_iff.1 hχ, henc]
        exact stateCode_support hζT) Sum.inl_injective
      (fun _ _ hPf => survCircuit_realizes hPe t (rph (g + 1)) hPf) (rbit g) h) t h2
  have hsmul := Submodule.smul_mem (Gadget.prepSpace F z t ((F.encoderMatrix z)ᴴ *ᵥ subState A)
    Φ.card) c0 (Gadget.mem_prepSpace.2 (isPrep_of_realizesTr hST F z hMin hd
      (by rw [henc]; exact hζT) hP hC hseq {survOut E t b0} (fun w hw ψ hok hb => ?_)
      (by rw [henc]; exact Submodule.subset_span ⟨survOut E t b0, rfl, rfl⟩)))
  · exact Gadget.mem_prepSpace.1 hsmul
  obtain rfl := Set.mem_singleton_iff.1 hw
  set φ : TwoLevelFaults ι Φe := ⟨fun g => Nat.casesOn g b0.1 fun g => (ψ g).1.1,
    fun g => Nat.casesOn g b0.2 fun g => (ψ g).1.2, fun g => (ψ g).2⟩ with hφ
  have hsurv0 : survivor E t φ 0 = survOut E t b0 := rfl
  have hsurv : ∀ g, survivor E t φ (g + 1) = survOut E t (ψ g).1 := fun _ => rfl
  have hkeep : ∀ n, keepTraj (survivor E t φ 0) (fun g => survivor E t φ (g + 1)) φ.bit n =
      genTraj (fun _ k b => bitOut k (survOut E t b.1) b.2) (survOut E t b0) ψ n := fun n =>
    (genTraj_eq_keepTraj (survOut E t) (survOut E t b0) ψ n).symm
  have hacc : φ.Accepted E A (LinearCode.dual A) t := by
    refine ⟨fun g hg i hi => ?_, fun g hg => ?_⟩
    · rcases g with _ | g
      · have := (LinearCode.dual A).add_mem (hok0' i hi) (hrph 0 (Nat.zero_le _) i hi)
        rwa [add_comm (rph 0 i), add_assoc, f2_add_self, add_zero] at this
      · have := (LinearCode.dual A).add_mem ((hok g (by omega)).1 i hi) (hrph (g + 1) hg i hi)
        rwa [add_comm (rph (g + 1) i), add_assoc, f2_add_self, add_zero] at this
    · have h1 := (hok g hg).2
      have := A.add_mem h1 (hrbit g hg)
      rw [add_comm (rbit g), add_assoc, f2_add_self, add_zero] at this
      change bitRec (keepTraj (survivor E t φ 0) (fun g => survivor E t φ (g + 1)) φ.bit g)
        (survivor E t φ (g + 1)) (φ.bit g) ∈ A
      rw [hkeep, hsurv]
      exact this
  refine ⟨⟨φ, hacc⟩, ?_, ?_⟩
  · change ∑ g ∈ range (t + 1), φ.groupFaults E t g + ∑ g ∈ range t, (φ.bit g).count ≤ _
    rw [Finset.sum_range_succ']
    change ∑ g ∈ range t, survFaults E t (ψ g).1 + survFaults E t b0 +
      ∑ g ∈ range t, ((ψ g).2).count ≤ _
    change ∑ g ∈ range t, (survFaults E t (ψ g).1 + (ψ g).2.count) ≤ #Φ.toRight at hb
    rw [Finset.sum_add_distrib] at hb
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    omega
  · exact hkeep t

/-- **Figure 13.2 in Hilbert space for `|0̄⟩` of every CSS code, unconditionally**: all
`(t + 1)²` copies from the ideal preparation of `|0̄⟩` followed by a fault location on each qubit,
for every CSS code of distance at least `2 t + 1`, every accepted record and arbitrary CP faults
on any fault path. -/
theorem twoLevelCircuit_zero_ideal_hilbert_isPrep [Finite κs] (C : CSSCode ι) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) (F : C.toStabCode.Frame lam κs)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (rph : ℕ → ℕ → ι → F2)
    (rbit : ℕ → ι → F2) (hrph : ∀ g ≤ t, ∀ i < t, rph g i ∈ C.C_X.dual)
    (hrbit : ∀ g < t, rbit g ∈ C.C_X)
    {Φ : Finset (SurvLoc ι ι t ⊕ SeqLoc (StepLoc (SurvLoc ι ι t) ι) t)}
    {B : SurvLoc ι ι t ⊕ SeqLoc (StepLoc (SurvLoc ι ι t) ι) t → Type*}
    {K : ∀ l, B l → Matrix (ι ⊕ (ι ⊕ ι) → F2) (ι ⊕ (ι ⊕ ι) → F2) ℂ}
    (hK : (twoLevelCircuit (idealPrep (zeroState C)) t rph rbit).IsKrausFault Φ K)
    (a : ∀ l, B l) :
    Gadget.IsPrep F z t ((F.encoderMatrix z)ᴴ *ᵥ zeroState C)
      ((twoLevelCircuit (idealPrep (zeroState C)) t rph rbit).krausOp K a) Φ.card := by
  have hE : ∀ φ, (PrepGadget.idealWithError ι).faults φ = 0 →
      (PrepGadget.idealWithError ι).out φ ∈ cssHat C.C_X (LinearCode.dual C.C_X) := fun φ h => by
    change Symp.weight φ = 0 at h
    rw [Symp.weight_eq_zero.1 h]
    exact (cssHat _ _).zero_mem
  exact twoLevelCircuit_hilbert_isPrep (toStabCode_le_stateCode_zero C) hd hE
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf) F z hMin rph rbit hrph hrbit hK a

end TwoLevel

end AncCircuit

end PauliFrame
