/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.MagicTower.DistFactor
import FTQCLean.FT.Hamiltonian.MagicTower.Listing
import FTQCLean.FT.Hamiltonian.Model.FeedForward

/-!
# Families of fault-path operators of a circuit with classical feed-forward

Lemma 15.7 (p. 312) is about fault-path operators `W Φ` that perform the ideal circuit outside `Φ`
(eqs. (15.59) and (15.60)) and are locally bounded (eq. (15.61)). A universal circuit consumes
magic states and applies Clifford corrections that depend on earlier outcomes, so its ideal
circuit depends on the record: a level `lv : MTower.ILevel A` has one Clifford circuit
`lv.slice κ` for every logical record `κ`. A family for such a level consists of operators
`W κ Φ`, one family for every record; the operator with feed-forward is, at a configuration, the
one of the record decoded from the configuration (`QHam.ffFam`).

The family with feed-forward does not determine by itself the operators of the records that are
not decoded, and the good part of one record is normalized only together with the other records.
The hypotheses are therefore asked for every controller that reads the record through a causal map
`g` (`QHam.IsCausalMap`), the identity for the circuit itself; the map that freezes a part of the
record is another example. The Hamiltonian noise of Definition 15.2 with feed-forward satisfies
them, for integrable terms and for any dynamics of the bath
(`HamNoise.HamModel.IsRegular.isFFFaultFamily`, `HamNoise.HamModel.isFFFaultFamily_bathEvolution`).

## Main definitions

* `QHam.glueL`: a family of operators glued along a function of the configuration.
* `QHam.ffFam`: the fault-path operator with feed-forward of a family.
* `QHam.IsFFFaultFamily`: locally bounded families of fault-path operators of a level.
* `HamNoise.HamModel.fam`, `HamNoise.HamModel.bathFam`: the family of a Hamiltonian model with
  feed-forward, and the same for any dynamics of the bath.

## Main statements

* `HamNoise.HamModel.IsRegular.isFFFaultFamily`, `HamNoise.HamModel.isFFFaultFamily_bathEvolution`:
  **Lemma 15.6 with feed-forward**: a Hamiltonian model gives such a family.
* `QHam.outDistQ_dec_ffFam`: causality of the decoded record.
* `QHam.exists_qlawW_factor`: on good fault paths the law of every record factors through the
  ideal law of the consumer of the magic states, if the Gram forms of the good fault runs do
  (`QHam.GramFactors`).
* `QHam.statDist_ffFam_le_of_qlawW`, `QHam.statDist_ffFam_le`: the outcome distribution from the
  laws of the records, and from the Gram forms of the good fault runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312), eqs. (15.59)-(15.61);
Section 13.2 for corrections that depend on measurement outcomes.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower
  QFF MInj DistillTower

/-! ### Gluing -/

section Glue

variable {X K : Type} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A family of operators glued along a function `f` of the configuration**: the component at
`p` is that of the operator with the label `f p`. -/
noncomputable def glueL (f : X → K) (W : K → H₀ →L[ℂ] StateSp X H) : H₀ →L[ℂ] StateSp X H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : X => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : X => PiLp.proj (𝕜 := ℂ) 2 (fun _ : X => H) p ∘L W (f p)

theorem glueL_apply (f : X → K) (W : K → H₀ →L[ℂ] StateSp X H) (h₀ : H₀) (p : X) :
    glueL f W h₀ p = W (f p) h₀ p := by
  simp [glueL]

end Glue

/-! ### Families with feed-forward -/

variable {Out : Type} {A : FCircuit Out} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The fault-path operators with feed-forward of a family of operators for every record**, with
a controller that reads the record through `g`: at a configuration, the operator of the record
`g κ`, where `κ` is the logical record decoded from the configuration. For `g = id` it is the
operator of the level itself. -/
noncomputable def ffFam (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (Φ : Finset lv.B.L) : H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H :=
  glueL (fun p => (lv.withCtrl g).dec (regRec lv.B.prog p.1)) fun κ => W (g κ) Φ

theorem ffFam_apply (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (Φ : Finset lv.B.L) (h₀ : H₀) (p : Cfg lv.B.L lv.B.Q) :
    ffFam lv g W Φ h₀ p = W (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ h₀ p :=
  glueL_apply _ _ _ _

/-- A sum of fault-path operators with feed-forward, at a configuration. -/
theorem sum_ffFam_apply (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (s : Finset (Finset lv.B.L)) (h₀ : H₀) (p : Cfg lv.B.L lv.B.Q) :
    (∑ Φ ∈ s, ffFam lv g W Φ) h₀ p =
      (∑ Φ ∈ s, W (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ) h₀ p := by
  rw [_root_.sum_apply, _root_.sum_apply, sum_apply_X, sum_apply_X]
  exact sum_congr rfl fun Φ _ => ffFam_apply lv g W Φ h₀ p

/-- **A locally bounded family of fault-path operators of a level with feed-forward**, from the
register `φ` on the qubits, with the rate `p` (Gottesman, the hypotheses of Lemma 15.7,
eqs. (15.59)-(15.61), for a circuit whose gates depend on the record): for every record `κ` the
operator `W κ Φ` performs the circuit of the record ideally outside `Φ`, and for every controller
that reads the record through a causal map the sums of the operators with feed-forward over the
fault paths through a set `S` have norm at most the product of the rates over `S`. No Hamiltonian
is involved. -/
structure IsFFFaultFamily (lv : ILevel A) (φ : (lv.B.Q → F2) → ℂ)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : lv.B.L → ℝ) : Prop where
  mem : ∀ (κ : A.C.L → Bool) (Φ : Finset lv.B.L) (h₀ : H₀),
    W κ Φ h₀ ∈ QRead.runSpanF (H := H) (lv.slice κ) Φ (QCoh.cfgOf φ) lv.B.prog
  bound : ∀ g, IsCausalMap A g → IsLocallyBounded (ffFam lv g W) p

/-! ### The families of Hamiltonian models -/

section Ham

/-- **The register `φ` with a state of the bath**, the record clear, as an operator from the
states of the bath. -/
noncomputable def regI (L : Type) {Q : Type} [Fintype L] [DecidableEq L] [Fintype Q]
    [DecidableEq Q] (φ : (Q → F2) → ℂ) : H →L[ℂ] StateSp (Cfg L Q) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cfg L Q => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : Cfg L Q => QCoh.cfgOf φ p • ContinuousLinearMap.id ℂ H

theorem regI_apply (L : Type) {Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (φ : (Q → F2) → ℂ) (h : H) : regI L φ h = vec 0 φ h := by
  rw [QCoh.vec_eq_tensV]
  ext p
  simp [regI, tensV_apply]

/-- On a normalized register the state has the norm of the state of the bath. -/
theorem norm_vec_zero_of_normalized (L : Type) {Q : Type} [Fintype L] [DecidableEq L] [Fintype Q]
    [DecidableEq Q] {φ : (Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) (h₀ : H) :
    ‖vec (0 : L → Bool) φ h₀‖ = ‖h₀‖ := by
  have h1 := QRead.norm_vec_zero (L := L) φ h₀
  rw [hφ, one_mul] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- The register `φ` with a state of the bath, on a normalized register, has norm at most one. -/
theorem norm_regI_le (L : Type) {Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {φ : (Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) :
    ‖(regI L φ : H →L[ℂ] StateSp (Cfg L Q) H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h₀ => ?_
  rw [regI_apply, one_mul, norm_vec_zero_of_normalized L hφ]

section Comp

variable {lv : ILevel A} {g : (A.C.L → Bool) → A.C.L → Bool}
  {U : (A.C.L → Bool) → Finset lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H}
  {V : Finset lv.B.L → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H}

/-- **Operators on computer and bath that act by the decoded record**: if at every configuration
`V Φ` is the operator `U (g κ) Φ` of the decoded record `κ`, then on the initial states with the
register `φ` it is the operator with feed-forward of the family `U`. -/
theorem ffFam_comp_regI (hV : ∀ Φ Ψ p, V Φ Ψ p =
      U (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ Ψ p) (φ : (lv.B.Q → F2) → ℂ)
    (Φ : Finset lv.B.L) :
    ffFam lv g (fun κ Φ => U κ Φ ∘L regI lv.B.L φ) Φ = V Φ ∘L regI lv.B.L φ := by
  ext h₀ p
  rw [ffFam_apply]
  exact (hV Φ (regI lv.B.L φ h₀) p).symm

/-- The total operator with feed-forward of such a family, on the initial states. -/
theorem sum_ffFam_comp_regI (hV : ∀ Φ Ψ p, V Φ Ψ p =
      U (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ Ψ p) (φ : (lv.B.Q → F2) → ℂ) (h₀ : H) :
    (∑ Φ, ffFam lv g (fun κ Φ => U κ Φ ∘L regI lv.B.L φ) Φ) h₀ = (∑ Φ, V Φ) (vec 0 φ h₀) := by
  rw [_root_.sum_apply, _root_.sum_apply]
  exact sum_congr rfl fun Φ _ => by
    rw [ffFam_comp_regI hV, ContinuousLinearMap.comp_apply, regI_apply]

/-- **The rates of such a family** are those of the operators `V`, on a normalized register. -/
theorem isLocallyBounded_ffFam_comp_regI (hV : ∀ Φ Ψ p, V Φ Ψ p =
      U (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1))) Φ Ψ p) {φ : (lv.B.Q → F2) → ℂ}
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {q : lv.B.L → ℝ} (hq : IsLocallyBounded V q) :
    IsLocallyBounded (ffFam lv g fun κ Φ => U κ Φ ∘L regI lv.B.L φ) q := fun S => by
  have e : ∑ Φ with S ⊆ Φ, ffFam lv g (fun κ Φ => U κ Φ ∘L regI lv.B.L φ) Φ =
      (∑ Φ with S ⊆ Φ, V Φ) ∘L regI lv.B.L φ := by
    ext1 h₀
    rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.sum_apply]
    exact sum_congr rfl fun Φ _ => by rw [ffFam_comp_regI hV, ContinuousLinearMap.comp_apply]
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_regI_le _ hφ)).trans (hq S))

end Comp

end Ham

end QHam

namespace HamNoise.HamModel

open QHam QCoh CSSTower CoherentTower NonMarkovianModel NonMarkovianLimit MTower

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ} (M : HamModel (levelData lv) H r)

/-- **The fault-path operators of a Hamiltonian model with feed-forward**, one family for every
record, on the initial states of the bath and with the register `φ`. -/
noncomputable def fam (φ : (lv.B.Q → F2) → ℂ) (κ : A.C.L → Bool) (Φ : Finset lv.B.L) :
    H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H :=
  (M.slice κ).W Φ ∘L regI lv.B.L φ

/-- **The same family when the bath evolves by itself by the operators `U s`**
(`HamNoise.HamModel.bathW`). -/
noncomputable def bathFam (U : ℝ → H →L[ℂ] H) (φ : (lv.B.Q → F2) → ℂ) (κ : A.C.L → Bool)
    (Φ : Finset lv.B.L) : H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H :=
  (M.slice κ).bathW U Φ ∘L regI lv.B.L φ

variable {M} {g : (A.C.L → Bool) → A.C.L → Bool} {U : ℝ → H →L[ℂ] H}

/-- The fault-path operators of the model read through a causal map `g` act at a configuration as
those of the model at the record `g κ`, where `κ` is the decoded record. -/
theorem IsRegular.W_withCtrl_apply (hM : M.IsRegular) (hg : IGood A lv) (hc : IsCausalMap A g)
    (Φ : Finset lv.B.L) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    (M.withCtrl g hc).W Φ Ψ p =
      (M.slice (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1)))).W Φ Ψ p := by
  rw [← M.slice_withCtrl hc]
  exact (hM.withCtrl hc).W_apply (igood_withCtrl hg hc) Φ Ψ p

/-- The same for any dynamics of the bath. -/
theorem bathW_withCtrl_apply (hM : (M.interactionPicture U).IsRegular) (hg : IGood A lv)
    (hc : IsCausalMap A g) (Φ : Finset lv.B.L) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    (M.withCtrl g hc).bathW U Φ Ψ p =
      (M.slice (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1)))).bathW U Φ Ψ p := by
  rw [← M.slice_withCtrl hc]
  exact bathW_apply (M := M.withCtrl g hc) (hM.withCtrl hc) (igood_withCtrl hg hc) Φ Ψ p

/-- The total operator with feed-forward of the family of a model is its evolution. -/
theorem IsRegular.sum_ffFam_fam (hM : M.IsRegular) (hg : IGood A lv) (φ : (lv.B.Q → F2) → ℂ)
    (hc : IsCausalMap A g) (h₀ : H) :
    (∑ Φ, ffFam lv g (M.fam φ) Φ) h₀ = (M.withCtrl g hc).evolution (vec 0 φ h₀) := by
  rw [← (M.withCtrl g hc).sum_W]
  exact sum_ffFam_comp_regI (U := fun κ => (M.slice κ).W) (hM.W_withCtrl_apply hg hc) φ h₀

/-- The total operator of the family of a model, read by the controller of the level, is its
evolution. -/
theorem IsRegular.sum_ffFam_fam_id (hM : M.IsRegular) (hg : IGood A lv) (φ : (lv.B.Q → F2) → ℂ)
    (h₀ : H) : (∑ Φ, ffFam lv id (M.fam φ) Φ) h₀ = M.evolution (vec 0 φ h₀) := by
  have h := hM.sum_ffFam_fam hg φ isCausalMap_id h₀
  rwa [M.withCtrl_id] at h

/-- The total operator with feed-forward of the family is the evolution, for any dynamics of the
bath. -/
theorem sum_ffFam_bathFam (hM : (M.interactionPicture U).IsRegular) (hg : IGood A lv)
    (φ : (lv.B.Q → F2) → ℂ) (hc : IsCausalMap A g) (h₀ : H) :
    (∑ Φ, ffFam lv g (M.bathFam U φ) Φ) h₀ =
      (M.withCtrl g hc).bathEvolution U (vec 0 φ h₀) := by
  rw [← (M.withCtrl g hc).sum_bathW]
  exact sum_ffFam_comp_regI (U := fun κ => (M.slice κ).bathW U) (bathW_withCtrl_apply hM hg hc)
    φ h₀

/-- **A Hamiltonian model with feed-forward gives a locally bounded family** (Lemma 15.6): for
integrable terms, with coupling terms of norm at most `η` and a normalized register `φ`, the rate
of a location is `η` times the number of coupling terms there. -/
theorem IsRegular.isFFFaultFamily (hM : M.IsRegular) (hg : IGood A lv) {φ : (lv.B.Q → F2) → ℂ}
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsFFFaultFamily lv φ (M.fam φ) fun l => locCount M.cloc M.steps (some l) * η :=
  ⟨fun κ Φ h₀ => by
    rw [fam, ContinuousLinearMap.comp_apply, regI_apply]
    exact (hM.slice κ).W_mem_runSpanF Φ φ h₀,
  fun _ hc => isLocallyBounded_ffFam_comp_regI (U := fun κ => (M.slice κ).W)
    (hM.W_withCtrl_apply hg hc) hφ ((hM.withCtrl hc).isLocallyBounded_W hη)⟩

/-- **The same for any dynamics of the bath**: for unitary operators `U s` as its evolution by
itself, whatever its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem isFFFaultFamily_bathEvolution (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular) (hg : IGood A lv) {φ : (lv.B.Q → F2) → ℂ}
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsFFFaultFamily lv φ (M.bathFam U φ) fun l => locCount M.cloc M.steps (some l) * η :=
  ⟨fun κ Φ h₀ => by
    rw [bathFam, ContinuousLinearMap.comp_apply, regI_apply]
    exact bathW_mem_runSpanF (M := M.slice κ) (hM.slice κ) Φ φ h₀,
  fun g hc => isLocallyBounded_ffFam_comp_regI (U := fun κ => (M.slice κ).bathW U)
    (bathW_withCtrl_apply hM hg hc) hφ
    (isLocallyBounded_bathW (M := M.withCtrl g hc) hU (hM.withCtrl hc) hη)⟩

/-- The rate `m η` of a family of a model with at most `m` coupling terms of norm at most `η` at
each location. -/
theorem isFFFaultFamily_mul {φ : (lv.B.Q → F2) → ℂ}
    {W : (A.C.L → Bool) → Finset lv.B.L → H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H} {η : ℝ} {m : ℕ}
    (h : IsFFFaultFamily lv φ W fun l => locCount M.cloc M.steps (some l) * η)
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) : IsFFFaultFamily lv φ W fun _ => m * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  exact ⟨h.mem, fun g hc => IsLocallyBounded.mono_rate (h.bound g hc) (fun _ => by positivity)
    fun l => mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0⟩

end HamNoise.HamModel

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower
  QFF MInj DistillTower

variable {Out : Type} {A : FCircuit Out} {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The laws of the records -/

section Law

variable {lv : ILevel A}

/-- **The decoded law of the good part of a record**: the probability that the good part of the
family of the record `κ'` gives the logical record `κ`, decoded with the decoder of `κ'`. -/
noncomputable def qlawW
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀) (κ' κ : A.C.L → Bool) : ℝ :=
  outDistQ (readQ (lv.slice κ')) ((∑ Φ with good Φ, W κ' Φ) h₀) κ

/-- **Causality of the good part**: the probability that the good part with feed-forward decodes
to `κ` is the probability that the good part of the record `g κ` gives `κ`. -/
theorem outDistQ_dec_ffFam (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀) (κ : A.C.L → Bool) :
    outDistQ (fun p => (lv.withCtrl g).dec (regRec lv.B.prog p.1))
        ((∑ Φ with good Φ, ffFam lv g W Φ) h₀) κ = qlawW W good h₀ (g κ) κ := by
  have hiff := fun p : Cfg lv.B.L lv.B.Q =>
    ILevel.roK_eq_iff (igood_withCtrl hg hc) (regRec lv.B.prog p.1) κ
  unfold outDistQ qlawW
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun p hp => ?_
  · change _ = κ ↔ lv.roK (g κ) (regRec lv.B.prog p.1) = κ
    exact eq_comm.trans (hiff p).symm
  · have hp' : (lv.withCtrl g).dec (regRec lv.B.prog p.1) = κ :=
      ((hiff p).mp (mem_filter.mp hp).2).symm
    rw [sum_ffFam_apply, hp']

/-- **The squared norm of the good part with feed-forward** is the sum over the logical records of
the decoded laws of the good parts of the records. -/
theorem norm_sq_ffFam_eq_sum_qlawW (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g)
    (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀) :
    ‖(∑ Φ with good Φ, ffFam lv g W Φ) h₀‖ ^ 2 = ∑ κ, qlawW W good h₀ (g κ) κ := by
  rw [← sum_outDistQ (fun p => (lv.withCtrl g).dec (regRec lv.B.prog p.1))]
  exact sum_congr rfl fun κ _ => outDistQ_dec_ffFam hg hc W good h₀ κ

/-- **A normalized sum splits into a good part of norm close to one and a small bad part.** -/
theorem norm_filter_bounds {Loc : Type*} [Fintype Loc] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (W : Loc → H₀ →L[ℂ] E) (good : Loc → Prop) [DecidablePred good] {h₀ : H₀}
    (hn : ‖(∑ Φ, W Φ) h₀‖ = 1) {e : ℝ} (hbad : ‖(∑ Φ with ¬ good Φ, W Φ) h₀‖ ≤ e) :
    ‖(∑ Φ with good Φ, W Φ) h₀‖ ≤ 1 + e ∧ |‖(∑ Φ with good Φ, W Φ) h₀‖ ^ 2 - 1| ≤
      2 * e + e ^ 2 := by
  have hs : (∑ Φ, W Φ) h₀ =
      (∑ Φ with good Φ, W Φ) h₀ + (∑ Φ with ¬ good Φ, W Φ) h₀ := by
    rw [← _root_.add_apply, sum_filter_add_sum_filter_not]
  rw [hs] at hn
  have h1 := norm_add_le ((∑ Φ with good Φ, W Φ) h₀) ((∑ Φ with ¬ good Φ, W Φ) h₀)
  have h2 := norm_sub_le ((∑ Φ with good Φ, W Φ) h₀ + (∑ Φ with ¬ good Φ, W Φ) h₀)
    ((∑ Φ with ¬ good Φ, W Φ) h₀)
  rw [add_sub_cancel_right, hn] at h2
  rw [hn] at h1
  have h3 := norm_nonneg ((∑ Φ with good Φ, W Φ) h₀)
  have h4 := norm_nonneg ((∑ Φ with ¬ good Φ, W Φ) h₀)
  refine ⟨by linarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

end Law

/-! ### Gluing the laws of the records -/

section Dist

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MagicIn A Rm} {F : Fac} {Λ : Listing (compW A M F)}
  {lv : ILevel (relist (compW A M F) Λ)}

omit [Fintype Out] [DecidableEq Out] in
/-- **Freezing the consumer's part of the record is causal** in every order of the locations of
the composite circuit. -/
theorem isCausalMap_freeze (f : A.C.L → Bool) :
    IsCausalMap (relist (compW A M F) Λ) (freeze A M F f) := by
  intro n κ κ' h i hi
  rcases i with x | x | x
  · exact h _ hi
  · exact h _ hi
  · rfl

/-- **The good fault runs of every record factor through the consumer's law** (the conclusion of
Lemma 15.7 for the factories): for two fault runs of the record `κ'` on good fault paths, from the
register `φ`, the Gram form on the logical records with the factory part of `κ'` is the consumer's
law under the flags of `κ'` times a constant. -/
def GramFactors (lv : ILevel (relist (compW A M F) Λ)) (φ : (lv.B.Q → F2) → ℂ)
    (good : Finset lv.B.L → Prop) : Prop :=
  ∀ (κ' : (compW A M F).C.L → Bool) ⦃Ω Ω' : Finset lv.B.L⦄, good Ω → good Ω' →
    ∀ ⦃N N' : lv.B.L → Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ⦄,
      N ∈ Frames (lv.slice κ') Ω → N' ∈ Frames (lv.slice κ') Ω' →
        ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
          gramQ (readQ (lv.slice κ')) (QCoh.runF (QCoh.cfgOf φ) lv.B.prog N)
              (QCoh.runF (QCoh.cfgOf φ) lv.B.prog N') κ =
            c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ)

omit [Fintype Out] [DecidableEq Out] in
/-- **On the good fault paths the law of every record factors through the ideal law of the
consumer** (Lemma 15.7 for the factories), for every family of fault-path operators from the
register `φ`: the law of the good part of the record `κ'`, on the logical records with the factory
part of `κ'`, is the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlawW_factor {φ : (lv.B.Q → F2) → ℂ}
    {W : ((compW A M F).C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H}
    {p : lv.B.L → ℝ} (hW : IsFFFaultFamily lv φ W p) {good : Finset lv.B.L → Prop}
    [DecidablePred good] (hF : GramFactors lv φ good) (h₀ : H₀) (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawW W good h₀ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a := by
  let S : Set (Cfg lv.B.L lv.B.Q → ℂ) := {ξ | ∃ Ω, good Ω ∧ ∃ N ∈ Frames (lv.slice κ') Ω,
    ξ = QCoh.runF (QCoh.cfgOf φ) lv.B.prog N}
  have hv : (∑ Ω with good Ω, W κ' Ω) h₀ ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_ (hW.mem κ' Ω h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ (lv.slice κ')) ξ ξ' κ =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    exact hF κ' hΩ hΩ' hN hN'
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ (lv.slice κ')) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

omit [Fintype Out] [DecidableEq Out] in
/-- **The mass of a frozen family**: if the laws of the records factor, the squared norm of the
good part of the family frozen at the consumer's branch `f` is the total weight of `f`. -/
theorem norm_sq_ffFam_freeze (hg : IGood (relist (compW A M F) Λ) lv)
    (W : ((compW A M F).C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] (h₀ : H₀)
    (a : ((compW A M F).C.L → Bool) → ℝ)
    (hfac : ∀ κ' κ, fac A M F κ = fac A M F κ' →
      qlawW W good h₀ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a κ') (f : A.C.L → Bool) :
    ‖(∑ Φ with good Φ, ffFam lv (freeze A M F f) W Φ) h₀‖ ^ 2 =
      ∑ x, a ((recSplit A M F).symm (x, f)) := by
  rw [norm_sq_ffFam_eq_sum_qlawW hg (isCausalMap_freeze f)]
  have e : ∀ κ, qlawW W good h₀ (freeze A M F f κ) κ =
      pA A M f (cons A M F κ) * a (freeze A M F f κ) := fun κ =>
    hfac (freeze A M F f κ) κ (fac_freeze A M F f κ).symm
  have hfr : ∀ x f', freeze A M F f ((recSplit A M F).symm (x, f')) =
      (recSplit A M F).symm (x, f) := fun x f' => by
    funext l
    rcases l with l | l | l <;> rfl
  rw [sum_congr rfl fun κ _ => e κ, ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [hfr]
  rw [← sum_mul]
  exact (congrArg (· * _) (sum_pA A M f)).trans (one_mul _)

/-- **The outcome distribution from the laws of the records.** Let `W` be a family of fault-path
operators for the records of a level of the composite circuit (a consumer of magic states with its
factories) and `good` a property of the fault paths such that, for the controller of the level and
for every controller with the consumer's part of the record frozen,
* the total operator with feed-forward has a normalized value at `h₀`;
* the bad part has norm at most `e` there;

and such that on the records with the factory part of `κ'` the law of the good part of every
record `κ'` is the consumer's law of the flags of `κ'` times a weight. Then the outcome
distribution is within statistical distance `e (2 + 2 e)` of the ideal distribution of the
consumer on perfect `|T⟩` states. -/
theorem statDist_ffFam_le_of_qlawW (hg : IGood (relist (compW A M F) Λ) lv)
    (W : ((compW A M F).C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
    (good : Finset lv.B.L → Prop) [DecidablePred good] {h₀ : H₀} {e : ℝ}
    (hn : ∀ g, IsCausalMap (relist (compW A M F) Λ) g → ‖(∑ Φ, ffFam lv g W Φ) h₀‖ = 1)
    (hbad : ∀ g, IsCausalMap (relist (compW A M F) Λ) g →
      ‖(∑ Φ with ¬ good Φ, ffFam lv g W Φ) h₀‖ ≤ e)
    (hfac : ∀ κ', ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawW W good h₀ κ' κ = pA A M (cons A M F κ') (cons A M F κ) * a) :
    statDist (outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Φ, ffFam lv id W Φ) h₀)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  choose a ha using hfac
  set rd : Cfg lv.B.L lv.B.Q → Out :=
    fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)) with hrd
  have hpA : ∑ f, pA A M f f = 1 := by
    have h := sum_adaptLaw A (isDensity_embed M.inj isDensity_sigmaT)
    simp only [adaptLaw_eq_sum_pA] at h
    rw [sum_comm] at h
    simpa only [sum_ite_eq, mem_univ, ite_true] using h
  have hmass : ∀ f, |∑ y, a ((recSplit A M F).symm (y, f)) - 1| ≤ 2 * e + e ^ 2 := fun f => by
    have hf := isCausalMap_freeze (Λ := Λ) (M := M) (F := F) f
    rw [← norm_sq_ffFam_freeze hg W good h₀ a ha f]
    exact (norm_filter_bounds _ good (hn _ hf) (hbad _ hf)).2
  set G := (∑ Φ with good Φ, ffFam lv id W Φ) h₀ with hGdef
  set B := (∑ Φ with ¬ good Φ, ffFam lv id W Φ) h₀ with hBdef
  have hout : ∀ x, outDistQ rd G x = ∑ f, if A.C.readout f = x then
        pA A M f f * ∑ y, a ((recSplit A M F).symm (y, f)) else 0 := fun x => by
    have h1 := outDistQ_comp (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1))
      (compW A M F).C.readout G x
    have h2 : ∀ κ, outDistQ (fun p : Cfg lv.B.L lv.B.Q => lv.dec (regRec lv.B.prog p.1)) G κ =
        qlawW W good h₀ κ κ := fun κ => outDistQ_dec_ffFam hg isCausalMap_id W good h₀ κ
    rw [hrd, h1]
    rw [sum_congr rfl fun κ _ => by rw [h2, ha κ κ rfl],
      ← (recSplit A M F).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    change ∑ y, (if A.C.readout f = x then pA A M f f * a ((recSplit A M F).symm (y, f))
      else 0) = _
    split_ifs
    · exact (mul_sum _ _ _).symm
    · exact sum_const_zero
  have h2 : ∑ x, |outDistQ rd G x - A.adaptLaw (embed M.ι sigmaT) x| ≤ 2 * e + e ^ 2 :=
    calc ∑ x, |outDistQ rd G x - A.adaptLaw (embed M.ι sigmaT) x|
        = ∑ x, |∑ f, if A.C.readout f = x then
            pA A M f f * (∑ y, a ((recSplit A M F).symm (y, f)) - 1) else 0| := by
          refine sum_congr rfl fun x _ => congrArg abs ?_
          rw [hout, adaptLaw_eq_sum_pA, ← sum_sub_distrib]
          refine sum_congr rfl fun f _ => ?_
          split_ifs
          · ring
          · exact sub_zero 0
      _ ≤ ∑ x, ∑ f, if A.C.readout f = x then pA A M f f * (2 * e + e ^ 2) else 0 := by
          refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun f _ => ?_)
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pA_nonneg A M f f)]
            exact mul_le_mul_of_nonneg_left (hmass f) (pA_nonneg A M f f)
          · exact abs_zero.le
      _ = 2 * e + e ^ 2 := by
          rw [sum_comm]
          simp only [sum_ite_eq, mem_univ, ite_true]
          rw [← sum_mul, hpA, one_mul]
  have hB : ‖B‖ ≤ e := hbad id isCausalMap_id
  have hG : ‖G‖ ≤ 1 + e := (norm_filter_bounds _ good (hn id isCausalMap_id) hB).1
  have he : 0 ≤ e := (norm_nonneg _).trans hB
  have hs : (∑ Φ, ffFam lv id W Φ) h₀ = G + B := by
    rw [hGdef, hBdef, ← _root_.add_apply, sum_filter_add_sum_filter_not]
  rw [hs]
  have h1 := sum_abs_outDistQ_add_sub_le rd G B
  have hb : ‖B‖ * (2 * ‖G‖ + ‖B‖) ≤ e * (2 * (1 + e) + e) := by gcongr
  unfold statDist
  calc 1 / 2 * ∑ o, |outDistQ rd (G + B) o - A.adaptLaw (embed M.ι sigmaT) o|
      ≤ 1 / 2 * ∑ o, (|outDistQ rd (G + B) o - outDistQ rd G o| +
          |outDistQ rd G o - A.adaptLaw (embed M.ι sigmaT) o|) := by
        gcongr with o
        exact abs_sub_le _ _ _
    _ ≤ 1 / 2 * (e * (2 * (1 + e) + e) + (2 * e + e ^ 2)) := by
        rw [sum_add_distrib]
        gcongr
        exact h1.trans hb
    _ = e * (2 + 2 * e) := by ring

/-- **The outcome distribution of a family of fault-path operators** (Theorem 15.5 from
Lemma 15.7). Let `W` be a locally bounded family of fault-path operators, from the register `φ`,
of a level of the composite circuit, and `good` a property of the fault paths for which the good
fault runs of every record factor through the consumer's law. Suppose that for every controller
that reads the record through a causal map the total operator has a normalized value at `h₀`,
`‖h₀‖ ≤ 1`, and the bad part has norm at most `e`. Then the outcome distribution is within
statistical distance `e (2 + 2 e)` of the ideal distribution of the consumer on perfect `|T⟩`
states. -/
theorem statDist_ffFam_le (hg : IGood (relist (compW A M F) Λ) lv) {φ : (lv.B.Q → F2) → ℂ}
    {W : ((compW A M F).C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H}
    {p : lv.B.L → ℝ} (hW : IsFFFaultFamily lv φ W p) {good : Finset lv.B.L → Prop}
    [hd : DecidablePred good] (hF : GramFactors lv φ good) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) {e : ℝ}
    (hn : ∀ g, IsCausalMap (relist (compW A M F) Λ) g → ‖(∑ Φ, ffFam lv g W Φ) h₀‖ = 1)
    (hbad : ∀ g, IsCausalMap (relist (compW A M F) Λ) g →
      ‖∑ Φ with ¬ good Φ, ffFam lv g W Φ‖ ≤ e) :
    statDist (outDistQ (fun p => (compW A M F).C.readout (lv.dec (regRec lv.B.prog p.1)))
        ((∑ Φ, ffFam lv id W Φ) h₀)) (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) :=
  statDist_ffFam_le_of_qlawW hg W good hn
    (fun g hc => (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (hbad g hc)))
    fun κ' => exists_qlawW_factor hW hF h₀ κ'

end Dist

end QHam
