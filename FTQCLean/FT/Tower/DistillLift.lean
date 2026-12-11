/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillCircuit
import FTQCLean.FT.Tower.MagicInjectTower
import FTQCLean.FT.Tower.MagicRealize

/-!
# Programs moved along injective maps of qubits, and outputs in the state `|T⟩`

Tools for composing the distillation gadget of `FTQCLean.FT.Tower.DistillCircuit` with itself and
with the circuits that consume its output.

## Programs on a part of the qubits

A program on the qubits `Q`, moved along an injective map `g : Q → Q'` (`STower.Op.map`), acts on
`Q'` as its Kraus operators tensored with the identity on the qubits outside the image of `g`:

* `DistillTower.liftM g K` (`K ⊗ 1`): the entry `(σ, τ)` is `K (σ ∘ g) (τ ∘ g)` if `σ` and `τ`
  agree outside the image of `g`, and `0` otherwise. It is multiplicative (`liftM_mul`), and acts
  on a vector slice by slice (`liftM_mulVec`): `(K ⊗ 1) v (σ) = ∑ᵤ K (σ ∘ g) u v (σ[g ↦ u])`.
* `DistillTower.liftM_skraus`, `DistillTower.liftM_skprod`: **the fault-free Kraus operators of a
  moved program are those of the program, tensored with the identity**, for every location of
  the Clifford class (preparations and measurements in both bases, `CNOT`, Hadamard and phase
  gates).

## Outputs in the state `|T⟩`

* `DistillTower.FacT v q`: the vector `v` is in the state `|T⟩` on the qubit `q`, in a product
  with the rest (`v (τ[q ↦ 1]) ⟨0|T⟩ = v (τ[q ↦ 0]) ⟨1|T⟩`), the conclusion of
  `DistillCircuit.gadget_output_T`.
* `DistillTower.facT_liftM_of_ne`: a program acting away from `q` keeps `FacT` at `q`;
  `DistillTower.facT_liftM_out`: a moved program puts its output in `|T⟩` if it does so on every
  slice; `DistillTower.facT_slice`: the slices inherit `FacT`.
* `DistillTower.facT_prod`: `FacT` on a set of qubits is the product form
  `v τ = ∏_q ⟨τ_q|T⟩ ⟨0|T⟩⁻¹ · v (τ with these qubits in 0)`.

## Bookkeeping

`DistillTower.qrec_zero` (the record of a fault-free branch is its outcome on the measurements and
`0` elsewhere), `DistillTower.pairwise_flatMap_blocks` (concatenated programs sorted by rank),
`DistillTower.prepFirstH_mapQ` (preparation before use, along a map of qubits).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4 (magic states, distillation).
-/

open Matrix Finset

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation

/-! ### Operators tensored with the identity -/

section Basic

variable {Q Q' : Type} {g : Q → Q'}

/-- Two basis states agree outside the image of `g`. -/
def Off (g : Q → Q') (σ τ : Q' → F2) : Prop := ∀ q', (∀ q, g q ≠ q') → σ q' = τ q'

theorem off_extend (u : Q → F2) (σ : Q' → F2) : Off g σ (Function.extend g u σ) := by
  intro q' hq'
  rw [Function.extend_apply' _ _ _ fun ⟨q, h⟩ => hq' q h]

theorem extend_comp (hg : Function.Injective g) (u : Q → F2) (σ : Q' → F2) :
    Function.extend g u σ ∘ g = u :=
  funext fun q => hg.extend_apply u σ q

theorem eq_extend_of_off (hg : Function.Injective g) {σ τ : Q' → F2} (h : Off g σ τ) :
    τ = Function.extend g (τ ∘ g) σ := by
  funext q'
  by_cases hq : ∃ q, g q = q'
  · obtain ⟨q, rfl⟩ := hq
    rw [hg.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ hq]
    exact (h q' fun q e => hq ⟨q, e⟩).symm

theorem extend_injective (hg : Function.Injective g) (σ : Q' → F2) :
    Function.Injective fun u : Q → F2 => Function.extend g u σ := by
  intro u u' h
  have := congrArg (· ∘ g) h
  simpa only [extend_comp hg] using this

theorem off_trans {σ τ ρ : Q' → F2} (h1 : Off g σ τ) (h2 : Off g τ ρ) : Off g σ ρ :=
  fun q' hq => (h1 q' hq).trans (h2 q' hq)

theorem off_symm {σ τ : Q' → F2} (h : Off g σ τ) : Off g τ σ := fun q' hq => (h q' hq).symm

theorem off_refl (σ : Q' → F2) : Off g σ σ := fun _ _ => rfl

theorem extend_zero : Function.extend g (0 : Q → F2) 0 = 0 := by
  funext x
  simp

theorem extend_single [DecidableEq Q] [DecidableEq Q'] (hg : Function.Injective g) (q : Q)
    (c : F2) :
    Function.extend g (Pi.single q c) 0 = Pi.single (g q) c := by
  funext x
  by_cases hr : ∃ i, g i = x
  · obtain ⟨i, rfl⟩ := hr
    rw [hg.extend_apply]
    by_cases hi : i = q
    · subst hi; simp
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne fun e => hi (hg e)]
  · rw [Function.extend_apply' _ _ _ hr, Pi.single_eq_of_ne fun e => hr ⟨q, e.symm⟩]
    rfl

end Basic

section Lift

variable {Q Q' : Type} [Fintype Q] [Fintype Q'] [DecidableEq Q']

instance (g : Q → Q') (σ τ : Q' → F2) : Decidable (Off g σ τ) := by
  unfold Off; infer_instance

/-- **The operator `K ⊗ 1`** on the qubits `Q'`, `K` acting on the image of `g`. -/
noncomputable def liftM (g : Q → Q') (K : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Q' → F2) (Q' → F2) ℂ :=
  Matrix.of fun σ τ => if Off g σ τ then K (σ ∘ g) (τ ∘ g) else 0

variable {g : Q → Q'}


theorem liftM_zero : liftM g (0 : Matrix (Q → F2) (Q → F2) ℂ) = 0 := by
  ext σ τ
  simp [liftM]

theorem liftM_add (K₁ K₂ : Matrix (Q → F2) (Q → F2) ℂ) :
    liftM g (K₁ + K₂) = liftM g K₁ + liftM g K₂ := by
  ext σ τ
  simp only [liftM, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem liftM_smul (c : ℂ) (K : Matrix (Q → F2) (Q → F2) ℂ) :
    liftM g (c • K) = c • liftM g K := by
  ext σ τ
  simp only [liftM, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

variable [DecidableEq Q] (hg : Function.Injective g)

include hg in
/-- **`K ⊗ 1` acts slice by slice.** -/
theorem liftM_mulVec (K : Matrix (Q → F2) (Q → F2) ℂ) (v : (Q' → F2) → ℂ) (σ : Q' → F2) :
    (liftM g K *ᵥ v) σ = ∑ u : Q → F2, K (σ ∘ g) u * v (Function.extend g u σ) := by
  classical
  simp only [mulVec, dotProduct, liftM, Matrix.of_apply]
  have hz : ∀ τ ∉ (Finset.univ.image fun u : Q → F2 => Function.extend g u σ),
      (if Off g σ τ then K (σ ∘ g) (τ ∘ g) else 0) * v τ = 0 := by
    intro τ hτ
    rw [ite_eq_right fun h => hτ (Finset.mem_image.mpr ⟨τ ∘ g, Finset.mem_univ _,
      (eq_extend_of_off hg h).symm⟩)]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ _) fun τ _ h => hz τ h,
    Finset.sum_image fun u _ u' _ h => extend_injective hg σ h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ite_eq_left (off_extend u σ), extend_comp hg]

include hg in
theorem liftM_mul (K₁ K₂ : Matrix (Q → F2) (Q → F2) ℂ) :
    liftM g (K₁ * K₂) = liftM g K₁ * liftM g K₂ := by
  ext σ τ
  have e : (liftM g K₁ * liftM g K₂) σ τ = (liftM g K₁ *ᵥ fun ρ => liftM g K₂ ρ τ) σ := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [e, liftM_mulVec hg]
  simp only [liftM, Matrix.of_apply]
  by_cases h : Off g σ τ
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ite_eq_left (off_trans (off_symm (off_extend u σ)) h), extend_comp hg]
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [ite_eq_right fun h' => h (off_trans (off_extend u σ) h')]
    simp

omit [DecidableEq Q] in
include hg in
theorem liftM_one : liftM g (1 : Matrix (Q → F2) (Q → F2) ℂ) = 1 := by
  ext σ τ
  simp only [liftM, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp [off_refl]
  · rw [ite_eq_right h]
    by_cases ho : Off g σ τ
    · refine (ite_eq_left ho).trans (ite_eq_right fun he => h ?_)
      rw [eq_extend_of_off hg ho, ← he, ← eq_extend_of_off hg (off_refl σ)]
    · exact ite_eq_right ho


include hg in
theorem liftM_onSite (q : Q) (M : Matrix F2 F2 ℂ) :
    liftM g (Qubit.onSite q M) = Qubit.onSite (g q) M := by
  ext σ τ
  simp only [liftM, Matrix.of_apply, CompilingEmbedded.onSite_apply_entry', Function.comp_apply]
  have key : (Off g σ τ ∧ ∀ i ≠ q, σ (g i) = τ (g i)) ↔ ∀ x ≠ g q, σ x = τ x := by
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hr : ∃ i, g i = x
      · obtain ⟨i, rfl⟩ := hr
        exact h2 i fun e => hx (by rw [e])
      · exact h1 x fun i e => hr ⟨i, e⟩
    · intro h
      exact ⟨fun x hx => h x (hx q).symm, fun i hi => h (g i) fun e => hi (hg e)⟩
  by_cases h : ∀ x ≠ g q, σ x = τ x
  · obtain ⟨h1, h2⟩ := key.mpr h
    rw [ite_eq_left h1]
    exact (ite_eq_left h2).trans (ite_eq_left h).symm
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (key.mp ⟨h1, h2⟩) h

omit [DecidableEq Q'] [DecidableEq Q] in
include hg in
theorem extend_dot (b : Q → F2) (τ : Q' → F2) :
    Function.extend g b 0 ⬝ᵥ τ = b ⬝ᵥ (τ ∘ g) := by
  simp only [dotProduct]
  refine (Fintype.sum_of_injective g hg _ _ (fun q' hq' => ?_) fun q => ?_).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨q, h⟩ => hq' ⟨q, h⟩]
    simp
  · rw [hg.extend_apply]
    rfl

include hg in
theorem liftM_pmat (a b : Q → F2) :
    liftM g (pmat a b) = pmat (Function.extend g a 0) (Function.extend g b 0) := by
  ext σ τ
  simp only [liftM, Matrix.of_apply, pmat_apply]
  have key : (Off g σ τ ∧ σ ∘ g = τ ∘ g + a) ↔ σ = τ + Function.extend g a 0 := by
    constructor
    · rintro ⟨h1, h2⟩
      funext x
      by_cases hr : ∃ i, g i = x
      · obtain ⟨i, rfl⟩ := hr
        simp only [Pi.add_apply, hg.extend_apply]
        exact congrFun h2 i
      · rw [Pi.add_apply, Function.extend_apply' _ _ _ hr, h1 x fun i e => hr ⟨i, e⟩]
        simp
    · intro h
      refine ⟨fun x hx => ?_, funext fun i => ?_⟩
      · rw [h, Pi.add_apply, Function.extend_apply' _ _ _ fun ⟨i, e⟩ => hx i e]
        simp
      · rw [h]
        simp [hg.extend_apply]
  rw [extend_dot hg]
  by_cases h : σ = τ + Function.extend g a 0
  · obtain ⟨h1, h2⟩ := key.mpr h
    rw [ite_eq_left h1]
    exact (ite_eq_left h2).trans (ite_eq_left h).symm
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (key.mp ⟨h1, h2⟩) h

include hg in
theorem liftM_measZ (q : Q) (b : F2) :
    liftM g (Pauli.measProj (Pauli.Z q) b) = Pauli.measProj (Pauli.Z (g q)) b := by
  rw [measProj_Z, measProj_Z, liftM_smul, liftM_add, liftM_one hg, liftM_smul, liftM_pmat hg,
    extend_single hg]
  congr
  funext x
  by_cases hr : ∃ i, g i = x
  · obtain ⟨i, rfl⟩ := hr
    rw [hg.extend_apply]
    rfl
  · exact Function.extend_apply' _ _ _ hr

include hg in
theorem liftM_measX (q : Q) (b : F2) :
    liftM g (Pauli.measProj (Pauli.X q) b) = Pauli.measProj (Pauli.X (g q)) b := by
  rw [measProj_X, measProj_X, liftM_smul, liftM_add, liftM_one hg, liftM_smul, liftM_pmat hg,
    extend_single hg]
  congr
  funext x
  by_cases hr : ∃ i, g i = x
  · obtain ⟨i, rfl⟩ := hr
    rw [hg.extend_apply]
    rfl
  · exact Function.extend_apply' _ _ _ hr

include hg in
theorem liftM_cnot {a c : Q} (hac : a ≠ c) :
    liftM g (Clifford.cnot a c) = Clifford.cnot (g a) (g c) := by
  ext σ τ
  simp only [liftM, Matrix.of_apply, Clifford.cnot, Function.comp_apply]
  have hac' : g a ≠ g c := fun e => hac (hg e)
  have key : (Off g σ τ ∧ σ ∘ g = Function.update (τ ∘ g) c (τ (g c) + τ (g a))) ↔
      σ = Function.update τ (g c) (τ (g c) + τ (g a)) := by
    constructor
    · rintro ⟨h1, h2⟩
      funext x
      by_cases hr : ∃ i, g i = x
      · obtain ⟨i, rfl⟩ := hr
        have := congrFun h2 i
        simp only [Function.comp_apply] at this
        rw [this]
        by_cases hi : i = c
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne fun e => hi (hg e)]
          rfl
      · rw [Function.update_of_ne fun e => hr ⟨c, e.symm⟩]
        exact h1 x fun i e => hr ⟨i, e⟩
    · intro h
      refine ⟨fun x hx => ?_, funext fun i => ?_⟩
      · rw [h, Function.update_of_ne fun e => hx c e.symm]
      · rw [h]
        by_cases hi : i = c
        · subst hi; simp
        · simp [Function.update_of_ne hi, Function.update_of_ne fun e : g i = g c => hi (hg e)]
  by_cases h : σ = Function.update τ (g c) (τ (g c) + τ (g a))
  · obtain ⟨h1, h2⟩ := key.mpr h
    rw [ite_eq_left h1]
    exact (ite_eq_left h2).trans (ite_eq_left h).symm
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (key.mp ⟨h1, h2⟩) h

omit [Fintype Q] in
theorem toF_single (q : Q) (c : Bool) : toF (Pi.single q c) = Pi.single q (bf c) := by
  funext i
  by_cases hi : i = q
  · subst hi; simp [toF]
  · simp [toF, hi, bf]

include hg in
/-- **The fault-free Kraus operator of a moved location** is that of the location, tensored with
the identity. -/
theorem liftM_skraus (β h p d : Bool) (op : Op Q) (m : Bool) :
    liftM g (skraus β h p d op 0 m) = skraus β h p d (op.map g hg) 0 m := by
  cases op with
  | wait q =>
    simp only [skraus, hkraus, baseH, baseKraus, Op.map, DistillCircuit.pmat_fault_noPauli _
      DistillCircuit.noPauli_zero, Matrix.one_mul]
    cases p <;> cases h <;> cases m <;>
      simp [liftM_zero, liftM_one hg, liftM_onSite hg, Clifford.hadamard,
        DistillCircuit.sgate_eq_onSite]
  | prep q =>
    simp only [skraus, hkraus, baseH, baseKraus, Op.map, DistillCircuit.pmat_fault_noPauli _
      DistillCircuit.noPauli_zero, Matrix.one_mul, toF_single]
    cases β
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [liftM_mul hg, liftM_pmat hg, liftM_measZ hg, extend_single hg, extend_zero]
    · simp only [↓reduceIte]
      rw [liftM_mul hg, liftM_pmat hg, liftM_measX hg, extend_single hg, extend_zero]
  | cnot a c hac =>
    simp only [skraus, hkraus, baseH, baseKraus, Op.map, DistillCircuit.pmat_fault_noPauli _
      DistillCircuit.noPauli_zero, Matrix.one_mul]
    cases m
    · cases β
      · simp [liftM_cnot hg hac]
      · simp [liftM_cnot hg (Ne.symm hac)]
    · simp [liftM_zero]
  | meas q =>
    simp only [skraus, hkraus, baseH, baseKraus, Op.map, DistillCircuit.pmat_fault_noPauli _
      DistillCircuit.noPauli_zero, Matrix.one_mul]
    cases β
    · simp [liftM_measZ hg]
    · simp [liftM_measX hg]

end Lift

section Prog

variable {Q Q' L : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
  {g : Q → Q'} (hg : Function.Injective g)

include hg in
/-- **The fault-free Kraus operator of a moved program** is that of the program, tensored with
the identity. -/
theorem liftM_skprod (β had ph dg : L → Bool) (P : List (L × Op Q)) (m : L → Bool) :
    liftM g (skprod β had ph dg 0 P m) =
      skprod β had ph dg 0 (P.map fun x => (x.1, x.2.map g hg)) m := by
  induction P using List.reverseRecOn with
  | nil => exact liftM_one hg
  | append_singleton P x ih =>
    rw [skprod_snoc, List.map_append, List.map_singleton, skprod_snoc, liftM_mul hg, ih]
    congr 1
    exact liftM_skraus hg _ _ _ _ _ _

end Prog

section MapL

/-- Relabelling the locations of a program. -/
theorem skprod_mapL {Q' L L' : Type} [Fintype Q'] [DecidableEq Q'] (f : L → L')
    (β had ph dg : L' → Bool) (F : L' → Fault)
    (P : List (L × Op Q')) (m : L' → Bool) :
    skprod β had ph dg F (P.map fun x => (f x.1, x.2)) m =
      skprod (β ∘ f) (had ∘ f) (ph ∘ f) (dg ∘ f) (F ∘ f) P (m ∘ f) := by
  simp only [skprod, List.foldl_map]
  rfl

end MapL

/-! ### Outputs in the state `|T⟩` -/

section Fac

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The vector `v` is in the state `|T⟩` on the qubit `q`**, in a product with the rest. -/
def FacT (v : (Q → F2) → ℂ) (q : Q) : Prop :=
  ∀ τ, v (Function.update τ q 1) * magicStateT 0 = v (Function.update τ q 0) * magicStateT 1

omit [Fintype Q] in
theorem facT_zero (q : Q) : FacT (0 : (Q → F2) → ℂ) q := fun _ => by simp

omit [Fintype Q] in
theorem FacT.gen {v : (Q → F2) → ℂ} {q : Q} (h : FacT v q) (τ : Q → F2) (a b : F2) :
    v (Function.update τ q a) * magicStateT b = v (Function.update τ q b) * magicStateT a := by
  rcases DistillCircuit.F2_cases a with rfl | rfl <;>
    rcases DistillCircuit.F2_cases b with rfl | rfl
  · rfl
  · exact (h τ).symm
  · exact h τ
  · rfl

omit [Fintype Q] in
theorem update_update_self' (τ : Q → F2) (q : Q) : Function.update τ q (τ q) = τ := by simp

omit [Fintype Q] [DecidableEq Q] in
theorem magicStateT_ne_zero (a : F2) : magicStateT a ≠ 0 := by
  rw [DistillCircuit.magicStateT_apply, DistillCircuit.gT_eq]
  exact mul_ne_zero (pow_ne_zero _ DistillCircuit.w8_ne_zero) (by simp)

/-- Reset the qubits of `S` to `0`. -/
def reset (S : Finset Q) (τ : Q → F2) : Q → F2 := fun q => if q ∈ S then 0 else τ q

omit [Fintype Q] in
/-- **`FacT` on a set of qubits is a product form.** -/
theorem facT_prod {v : (Q → F2) → ℂ} (S : Finset Q) (h : ∀ q ∈ S, FacT v q) (τ : Q → F2) :
    v τ * ∏ _q ∈ S, magicStateT 0 = (∏ q ∈ S, magicStateT (τ q)) * v (reset S τ) := by
  induction S using Finset.induction_on generalizing τ with
  | empty =>
    have : reset ∅ τ = τ := funext fun q => by simp [reset]
    simp [this]
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have h1 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) τ
    have h2 := (h q (Finset.mem_insert_self q S)).gen (reset S τ) (τ q) 0
    have e1 : Function.update (reset S τ) q (τ q) = reset S τ := by
      funext x
      by_cases hx : x = q
      · subst hx; simp [reset, hq]
      · simp [Function.update_of_ne hx]
    have e2 : Function.update (reset S τ) q 0 = reset (insert q S) τ := by
      funext x
      by_cases hx : x = q
      · subst hx; simp [reset]
      · simp [reset, hx]
    rw [e1, e2] at h2
    calc v τ * (magicStateT 0 * ∏ _x ∈ S, magicStateT 0)
        = magicStateT 0 * (v τ * ∏ _x ∈ S, magicStateT 0) := by ring
      _ = magicStateT 0 * ((∏ x ∈ S, magicStateT (τ x)) * v (reset S τ)) := by rw [h1]
      _ = (∏ x ∈ S, magicStateT (τ x)) * (v (reset S τ) * magicStateT 0) := by ring
      _ = _ := by rw [h2]; ring

variable {Q₀ : Type} [Fintype Q₀] [DecidableEq Q₀] {g : Q₀ → Q} (hg : Function.Injective g)

omit [Fintype Q] [Fintype Q₀] [DecidableEq Q₀] in
include hg in
theorem extend_update_of_ne {q : Q} (hq : ∀ x, g x ≠ q) (u : Q₀ → F2) (τ : Q → F2) (a : F2) :
    Function.extend g u (Function.update τ q a) = Function.update (Function.extend g u τ) q a := by
  funext y
  by_cases hy : y = q
  · subst hy
    rw [Function.update_self, Function.extend_apply' _ _ _ fun ⟨x, e⟩ => hq x e,
      Function.update_self]
  · rw [Function.update_of_ne hy]
    by_cases hr : ∃ x, g x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hg.extend_apply, hg.extend_apply]
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr,
        Function.update_of_ne hy]

omit [Fintype Q] [Fintype Q₀] [DecidableEq Q₀] in
include hg in
theorem extend_update_mem (u : Q₀ → F2) (τ : Q → F2) (o : Q₀) (a : F2) :
    Function.extend g u (Function.update τ (g o) a) = Function.extend g u τ := by
  funext y
  by_cases hr : ∃ x, g x = y
  · obtain ⟨x, rfl⟩ := hr
    rw [hg.extend_apply, hg.extend_apply]
  · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr,
      Function.update_of_ne fun e => hr ⟨o, e.symm⟩]

omit [Fintype Q] [Fintype Q₀] in
include hg in
theorem extend_update_inner (u : Q₀ → F2) (τ : Q → F2) (o : Q₀) (a : F2) :
    Function.extend g (Function.update u o a) τ =
      Function.update (Function.extend g u τ) (g o) a := by
  funext y
  by_cases hr : ∃ x, g x = y
  · obtain ⟨x, rfl⟩ := hr
    rw [hg.extend_apply]
    by_cases hx : x = o
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne fun e => hx (hg e), hg.extend_apply]
  · rw [Function.extend_apply' _ _ _ hr, Function.update_of_ne fun e => hr ⟨o, e.symm⟩,
      Function.extend_apply' _ _ _ hr]

omit [DecidableEq Q₀] in
include hg in
/-- **A program acting away from `q` keeps the state `|T⟩` on `q`.** -/
theorem facT_liftM_of_ne {q : Q} (hq : ∀ x, g x ≠ q) (K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ)
    {v : (Q → F2) → ℂ} (hv : FacT v q) : FacT (liftM g K *ᵥ v) q := by
  classical
  intro τ
  rw [liftM_mulVec hg, liftM_mulVec hg, Finset.sum_mul, Finset.sum_mul]
  have hc : ∀ a, Function.update τ q a ∘ g = τ ∘ g := fun a =>
    funext fun x => Function.update_of_ne (hq x) _ _
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hc, hc, extend_update_of_ne hg hq, extend_update_of_ne hg hq, mul_assoc, mul_assoc, hv]

include hg in
/-- **A moved program puts its output in `|T⟩`** if it does so on every slice. -/
theorem facT_liftM_out (o : Q₀) (K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ) (v : (Q → F2) → ℂ)
    (h : ∀ σ, FacT (K *ᵥ fun u => v (Function.extend g u σ)) o) :
    FacT (liftM g K *ᵥ v) (g o) := by
  intro τ
  rw [liftM_mulVec hg, liftM_mulVec hg]
  have hc : ∀ a, Function.update τ (g o) a ∘ g = Function.update (τ ∘ g) o a := fun a =>
    Function.update_comp_eq_of_injective _ hg _ _
  simp only [hc, extend_update_mem hg]
  exact h τ (τ ∘ g)

omit [Fintype Q] [Fintype Q₀] in
include hg in
/-- **The slices inherit `FacT`.** -/
theorem facT_slice {v : (Q → F2) → ℂ} {q : Q₀} (hv : FacT v (g q)) (σ : Q → F2) :
    FacT (fun u => v (Function.extend g u σ)) q := by
  intro u
  simp only [extend_update_inner hg]
  exact hv _

/-- The vector vanishes unless the qubit `q` is `0`. -/
def ZeroAt (v : (Q → F2) → ℂ) (q : Q) : Prop := ∀ τ, τ q ≠ 0 → v τ = 0

omit [DecidableEq Q₀] in
include hg in
theorem zeroAt_liftM {q : Q} (hq : ∀ x, g x ≠ q) (K : Matrix (Q₀ → F2) (Q₀ → F2) ℂ)
    {v : (Q → F2) → ℂ} (hv : ZeroAt v q) : ZeroAt (liftM g K *ᵥ v) q := by
  classical
  intro τ hτ
  rw [liftM_mulVec hg]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [hv _ (by rwa [Function.extend_apply' _ _ _ fun ⟨x, e⟩ => hq x e]), mul_zero]

end Fac

/-! ### Records, ranks and preparations -/

section Rec

variable {Q L : Type} [DecidableEq L]

omit [DecidableEq L] in
theorem flipOf_zero (b : Bool) : flipOf b (0 : Fault) = false := by cases b <;> rfl

theorem foldl_qupd_zero (β m : L → Bool) :
    ∀ (P : List (L × Op Q)) (r : L → Bool), (P.map Prod.fst).Nodup → ∀ l,
      P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) ((0 : L → Fault) x.1)) r) r l =
        if (P.any fun x => decide (x.1 = l) && isMeas x.2) then m l else r l
  | [], r, _, l => by simp
  | (l', op) :: P, r, hn, l => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons, foldl_qupd_zero β m P _ hn.2 l, List.any_cons]
    by_cases h : (P.any fun x => decide (x.1 = l) && isMeas x.2) = true
    · rw [ite_eq_left h, ite_eq_left (by rw [h, Bool.or_true])]
    · rw [ite_eq_right h]
      simp only [Bool.not_eq_true] at h
      rw [h, Bool.or_false]
      by_cases hl : l' = l
      · subst hl
        have hn1 := hn.1
        cases op <;> simp [qupd, isMeas, flipOf_zero]
      · cases op <;> simp [qupd, isMeas, hl, Function.update_of_ne (Ne.symm hl)]

/-- **The record of a fault-free branch** is its outcome on the measurements, `0` elsewhere. -/
theorem qrec_zero (β : L → Bool) (P : List (L × Op Q)) (hP : (P.map Prod.fst).Nodup)
    (m : L → Bool) (l : L) :
    qrec β 0 P m l = if (P.any fun x => decide (x.1 = l) && isMeas x.2) then m l else false :=
  foldl_qupd_zero β m P 0 hP l

end Rec

section Sorted

/-- **Concatenated blocks sorted by rank**: the block `j` has its ranks in
`[idx j * D, (idx j + 1) * D)`. -/
theorem pairwise_flatMap_blocks {α J : Type} (js : List J) (blk : J → List α) (key : α → ℕ)
    (idx : J → ℕ) (D : ℕ) (hj : js.Pairwise fun a b => idx a < idx b)
    (hb : ∀ j ∈ js, (blk j).Pairwise fun x y => key x ≤ key y)
    (hr : ∀ j ∈ js, ∀ x ∈ blk j, idx j * D ≤ key x ∧ key x < (idx j + 1) * D) :
    (js.flatMap blk).Pairwise fun x y => key x ≤ key y := by
  rw [List.pairwise_flatMap]
  refine ⟨hb, hj.imp_of_mem fun {a b} ha hb' hab x hx y hy => ?_⟩
  have h1 := (hr a ha x hx).2
  have h2 := (hr b hb' y hy).1
  have : (idx a + 1) * D ≤ idx b * D := Nat.mul_le_mul_right _ hab
  omega

end Sorted

section Prep

variable {Q Q' L : Type} {g : Q → Q'} (hg : Function.Injective g)

include hg in
/-- **Preparation before use, along an injective map of qubits.** -/
theorem prepFirstH_mapQ (had : L → Bool) :
    ∀ {S : Set Q} {P : List (L × Op Q)}, PrepFirstH had S P →
      PrepFirstH had (g '' S) (P.map fun x => (x.1, x.2.map g hg))
  | _, [], _ => trivial
  | S, (l, op) :: P, h => by
    cases op with
    | prep q =>
      have := prepFirstH_mapQ had (S := insert q S) (P := P) h
      rw [Set.image_insert_eq] at this
      exact this
    | cnot a b _ => exact ⟨⟨a, h.1, rfl⟩, ⟨b, h.2.1, rfl⟩, prepFirstH_mapQ had h.2.2⟩
    | meas q => exact ⟨⟨q, h.1, rfl⟩, prepFirstH_mapQ had h.2⟩
    | wait q => exact ⟨fun hh => ⟨q, h.1 hh, rfl⟩, prepFirstH_mapQ had h.2⟩

theorem prepSet_mapQ (P : List (L × Op Q)) :
    g '' prepSet P ⊆ prepSet (P.map fun x => (x.1, x.2.map g hg)) := by
  rintro _ ⟨q, ⟨l, hl⟩, rfl⟩
  exact ⟨l, List.mem_map.mpr ⟨_, hl, rfl⟩⟩

/-- A program whose locations act on qubits of `S` prepares before use. -/
theorem prepFirstH_of_supp (had : L → Bool) {S : Set Q'} :
    ∀ {P : List (L × Op Q')}, (∀ x ∈ P, ∀ q ∈ x.2.supp, q ∈ S) → PrepFirstH had S P
  | [], _ => trivial
  | (l, op) :: P, h => by
    have h' : ∀ x ∈ P, ∀ q ∈ x.2.supp, q ∈ S := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h0 := h (l, op) List.mem_cons_self
    cases op with
    | prep q => exact (prepFirstH_of_supp had h').mono (Set.subset_insert _ _)
    | cnot a b _ => exact ⟨h0 a (by simp [Op.supp]), h0 b (by simp [Op.supp]),
        prepFirstH_of_supp had h'⟩
    | meas q => exact ⟨h0 q (by simp [Op.supp]), prepFirstH_of_supp had h'⟩
    | wait q => exact ⟨fun _ => h0 q (by simp [Op.supp]), prepFirstH_of_supp had h'⟩

end Prep

end DistillTower
