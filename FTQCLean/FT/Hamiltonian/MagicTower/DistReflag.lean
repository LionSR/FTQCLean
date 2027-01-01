/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.Level
import FTQCLean.FT.Tower.Magic.DistillTower

/-!
# Controllers that read the logical record through a causal map

A Hamiltonian model with feed-forward (Definition 15.2 with a controller, p. 308) chooses the
terms of every location from the logical record decoded so far. Reading that record through a
causal map `g` gives another model of the same physical level. Its slice at `κ` is the slice of
the original model at `g κ`.

The proof of Theorem 15.5 (p. 309) with the statistical distance uses this construction for the
composite circuit of a consumer fed by distillation factories. The map `freeze f` keeps the
records of the waits and of the factories and replaces the consumer's records by `f`. The good
part of the model frozen at `f` then has squared norm close to `1`, and that norm is the total
weight of the consumer's branch `f`.

## Main definitions

* `QHam.IsCausalMap A g`: the part of `g κ` below a rank depends only on the part of `κ` below
  that rank.
* `MTower.ILevel.withCtrl`, `HamNoise.HamModel.withCtrl`: the level and the model whose
  controller reads the record through `g`.
* `QHam.cons`, `QHam.fac`, `QHam.freeze`: the consumer's part and the factory part of a record of
  the composite circuit, and the record with the consumer's part replaced.
* `QHam.pA`: the consumer's law of a record under fixed flags, on perfect `|T⟩` states.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF
  MInj DistillTower

section Ctrl

variable {Out : Type} {A : FCircuit Out}

variable (A) in
/-- **A causal map of logical records**: the values of `g κ` at the ranks below `n` depend only
on the values of `κ` at the ranks below `n`. -/
def IsCausalMap (g : (A.C.L → Bool) → A.C.L → Bool) : Prop :=
  ∀ (n : ℕ) (κ κ' : A.C.L → Bool), (∀ i, A.rk i < n → κ i = κ' i) →
    ∀ i, A.rk i < n → g κ i = g κ' i

/-- The identity map of records is causal. -/
theorem isCausalMap_id : IsCausalMap A id := fun _ _ _ h => h

/-- **The level whose controller reads the logical record through `g`**: the same circuit,
owners and input; the flags and the decoder of the record `κ` are those of `g κ`. -/
abbrev _root_.MTower.ILevel.withCtrl (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool) :
    ILevel A where
  B := lv.B
  hadK κ := lv.hadK (g κ)
  phK κ := lv.phK (g κ)
  roK κ := lv.roK (g κ)
  own := lv.own
  inp := lv.inp

/-- The slice of the level read through `g` at `κ` is the slice at `g κ`. -/
theorem slice_withCtrl (lv : ILevel A) (g : (A.C.L → Bool) → A.C.L → Bool)
    (κ : A.C.L → Bool) : (lv.withCtrl g).slice κ = lv.slice (g κ) := rfl

/-- **The invariants survive a causal map.** -/
theorem igood_withCtrl {lv : ILevel A} (hg : IGood A lv) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) : IGood A (lv.withCtrl g) where
  flags κ κ' s h := hg.flags (g κ) (g κ') s (hc _ κ κ' h)
  sorted := hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := hg.ro (g κ) (g κ') ρ ρ' i (hc _ κ κ' hκ) hρ
  inp := hg.inp

end Ctrl

end QHam

namespace HamNoise.HamModel

open QHam MTower

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ} (M : HamModel (levelData lv) H r)

/-- **The model whose controller reads the logical record through a causal map `g`**: the terms
of the record `κ` are those of `g κ`; the schedule, the bath and the coupling are unchanged. -/
def withCtrl (g : (A.C.L → Bool) → A.C.L → Bool) (hc : IsCausalMap A g) :
    HamModel (levelData (lv.withCtrl g)) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  causal l := ⟨fun κ κ' h => (M.causal l).1 (g κ) (g κ') (hc _ κ κ' h), (M.causal l).2⟩
  k l p := M.k l fun i => g (pastExt (lv := lv) l p) i.val
  k_isHermitian l _ := M.k_isHermitian l _
  k_isTerm l _ := M.k_isTerm l _
  k_ideal l p := (M.slice (g (pastExt (lv := lv) l p))).k_ideal l ()
  HB := M.HB
  HB_isSelfAdjoint := M.HB_isSelfAdjoint
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  cloc := M.cloc
  cloc_some := M.cloc_some
  cloc_none := M.cloc_none

/-- Reading the logical record through the identity changes nothing. -/
theorem withCtrl_id : M.withCtrl id isCausalMap_id = M := by
  have hk : (M.withCtrl id isCausalMap_id).k = M.k :=
    funext fun l => funext fun p => congrArg (M.k l) (funext fun i =>
      pastExt_of_lt (lv := lv) p i.property)
  exact HamModel.ext rfl rfl hk rfl rfl rfl

/-- **The slices of the model read through `g` are the slices of the model at `g κ`.** -/
theorem slice_withCtrl {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (κ : A.C.L → Bool) : (M.withCtrl g hc).slice κ = M.slice (g κ) := by
  have hk : ((M.withCtrl g hc).slice κ).k = (M.slice (g κ)).k :=
    funext fun l => funext fun _ => congrArg (M.k l) (funext fun i =>
      hc _ _ _ (fun _ hi => pastExt_of_lt (lv := lv) _ hi) i.val i.property)
  exact HamModel.ext rfl rfl hk rfl rfl rfl

variable {M}

/-- The terms stay integrable when the controller reads the record through a causal map. -/
theorem IsRegular.withCtrl (hM : M.IsRegular) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) : (M.withCtrl g hc).IsRegular where
  k_integrable l _ := hM.k_integrable l _
  HB_integrable := hM.HB_integrable
  hSB_integrable := hM.hSB_integrable

end HamNoise.HamModel

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF
  MInj DistillTower

/-! ### The parts of a record of the composite circuit -/

section Parts

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The consumer's part of a record of the composite circuit.** -/
def cons (κ : (compW A M F).C.L → Bool) : A.C.L → Bool := fun j => κ (.inr (.inr j))

/-- **The factory part of a record of the composite circuit**: the records of the input waits
of the raw magic states and of the factories. -/
def fac (κ : (compW A M F).C.L → Bool) : (Rm × F.Lv) ⊕ (Rm × F.L) → Bool :=
  Sum.elim (fun x => κ (.inl x)) fun x => κ (.inr (.inl x))

/-- **The record with the consumer's part replaced by `f`.** -/
def freeze (f : A.C.L → Bool) (κ : (compW A M F).C.L → Bool) : (compW A M F).C.L → Bool :=
  Sum.elim (fun x => κ (.inl x)) (Sum.elim (fun x => κ (.inr (.inl x))) f)

theorem fac_freeze (f : A.C.L → Bool) (κ : (compW A M F).C.L → Bool) :
    fac A M F (freeze A M F f κ) = fac A M F κ := by
  funext x
  rcases x with x | x <;> rfl

/-- **The splitting of the records of the composite circuit** into the factory part and the
consumer's part. -/
noncomputable def recSplit :
    ((compW A M F).C.L → Bool) ≃ (((Rm × F.Lv) ⊕ (Rm × F.L) → Bool) × (A.C.L → Bool)) where
  toFun κ := (fac A M F κ, cons A M F κ)
  invFun e := Sum.elim (fun x => e.1 (.inl x)) (Sum.elim (fun x => e.1 (.inr x)) e.2)
  left_inv κ := by
    funext x
    rcases x with x | x | x <;> rfl
  right_inv e := by
    obtain ⟨e₁, e₂⟩ := e
    refine Prod.ext ?_ rfl
    funext x
    rcases x with x | x <;> rfl

/-- **The consumer's law of the record `o` under the flags of `f`**, on perfect `|T⟩` states
in the magic qubits: the Born probability of `o` in the consumer with the flags `had f`,
`ph f`. -/
noncomputable def pA (f o : A.C.L → Bool) : ℝ :=
  recDistI (reflag A.C (A.had f) (A.ph f) A.C.readout) (embed M.ι sigmaT) 0 o

/-- `pA` is nonnegative. -/
theorem pA_nonneg (f o : A.C.L → Bool) : 0 ≤ pA A M f o := by
  unfold pA
  exact recDistI_nonneg (reflag A.C (A.had f) (A.ph f) A.C.readout)
    (isDensity_embed M.inj isDensity_sigmaT).psd 0 o

/-- **Under fixed flags the consumer's law sums to one.** -/
theorem sum_pA (f : A.C.L → Bool) : ∑ o, pA A M f o = 1 := by
  unfold pA
  exact sum_recDistI_eq_one (C := reflag A.C (A.had f) (A.ph f) A.C.readout)
    (isDensity_embed M.inj isDensity_sigmaT) _

/-- The ideal law of the consumer is the diagonal of `pA`. -/
theorem adaptLaw_eq_sum_pA [DecidableEq Out] (x : Out) :
    A.adaptLaw (embed M.ι sigmaT) x = ∑ f, if A.C.readout f = x then pA A M f f else 0 := rfl

end Parts

end QHam
