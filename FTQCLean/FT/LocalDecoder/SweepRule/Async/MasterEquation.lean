/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.SmallSteps
import FTQCLean.Quantum.BoundMagic.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# A master equation with Pauli jumps that depend on the syndrome

Every jump is a Pauli operator times a projector onto some outcomes of checks. The solutions that
start in a code state are mixtures of Pauli errors, and their weights are a classical Markov chain.

* `generator`: the right hand side `∑ j, r j (J ρ J† - ½ (J† J ρ + ρ J† J))`.
* `solution_eq`: **the solution of the master equation is the mixture for `exp (t G)`**, where `G`
  is the generator of the classical chain.
* `recovery`: measure all checks and apply a Pauli correction. `recovery_mix`: its effect.
-/

open Finset Matrix BoundMagic
open scoped ComplexOrder

namespace SweepRule.MasterEquation

open SmallSteps

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Pauli errors on code states -/

/-- The state after the Pauli error `a`. -/
noncomputable def err (ρ : QubitOp ι) (a : Symp ι F2) : QubitOp ι := pauli a * ρ * pauli a

theorem err_add (ρ : QubitOp ι) (a b : Symp ι F2) : err ρ (a + b) = err (err ρ b) a := by
  obtain ⟨c, hc⟩ := (GenPauli.toSymp_eq_iff (P := Pauli.herm a * Pauli.herm b)
    (Q := Pauli.herm (a + b))).1 (by simp)
  obtain ⟨u, hu⟩ : ∃ u : ℂ, pauli (a + b) = u • (pauli a * pauli b) :=
    ⟨_, by rw [pauli, hc, map_mul, map_mul, Pauli.toMatrix, GenPauli.toMatrix_scalar,
      Matrix.smul_mul, Matrix.one_mul]; rfl⟩
  have h1 : pauli (a + b) = star u • (pauli b * pauli a) := by
    have := congrArg conjTranspose hu
    rwa [conjTranspose_smul, conjTranspose_mul, conjTranspose_pauli, conjTranspose_pauli,
      conjTranspose_pauli] at this
  have h2 : u * star u = 1 := by
    have h3 := pauli_mul_self (a + b)
    nth_rw 1 [hu] at h3
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauli b), pauli_mul_self, Matrix.one_mul, pauli_mul_self] at h3
    simpa using congrFun (congrFun h3 0) 0
  rw [err]
  nth_rw 1 [hu]
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm, h2, one_smul]
  simp only [err, Matrix.mul_assoc]

/-- The projector onto the outcome `(-1)^b` of the check `h`. -/
noncomputable def outcome (z : Symp ι F2 × F2) : QubitOp ι :=
  (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ z.2.val • pauli z.1)

/-- The product of the projectors for a list of checks and outcomes. -/
noncomputable def proj (l : List (Symp ι F2 × F2)) : QubitOp ι := (l.map outcome).prod

/-- The checks of `l` do not change `ρ`. -/
def Fixed (ρ : QubitOp ι) (l : List (Symp ι F2 × F2)) : Prop := ∀ z ∈ l, pauli z.1 * ρ = ρ

theorem outcome_mul {ρ : QubitOp ι} {z : Symp ι F2 × F2} (h : pauli z.1 * ρ = ρ) (a : Symp ι F2) :
    outcome z * (pauli a * ρ) = if Symp.form z.1 a = z.2 then pauli a * ρ else 0 := by
  obtain ⟨v, b⟩ := z
  have h1 : pauli v * (pauli a * ρ) = (-1 : ℂ) ^ (Symp.form v a).val • (pauli a * ρ) := by
    rw [← Matrix.mul_assoc]
    rcases F2.eq_zero_or_eq_one (Symp.form v a) with h0 | h0 <;> rw [h0]
    · rw [show pauli v * pauli a = pauli a * pauli v by
        rw [pauli, pauli, Pauli.toMatrix_mul_eq_iff, Pauli.toSymp_herm, Pauli.toSymp_herm, h0],
        Matrix.mul_assoc, h]
      simp
    · rw [show pauli v * pauli a = -(pauli a * pauli v) by
        rw [pauli, pauli, Pauli.toMatrix_mul_eq_neg_iff, Pauli.toSymp_herm, Pauli.toSymp_herm, h0],
        Matrix.neg_mul, Matrix.mul_assoc, h]
      simp [show (1 : F2).val = 1 from rfl]
  simp only [outcome, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h1, smul_smul]
  have h2 : ∀ x y : F2, (1 / 2 : ℂ) * (1 + (-1) ^ y.val * (-1) ^ x.val) =
      if x = y then 1 else 0 := by
    intro x y
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> norm_num [show (1 : F2).val = 1 from rfl]
  rw [← one_smul ℂ (pauli a * ρ), smul_smul, ← add_smul, smul_smul, mul_one, h2]
  split_ifs <;> simp

theorem proj_mul {ρ : QubitOp ι} {l : List (Symp ι F2 × F2)} (h : Fixed ρ l) (a : Symp ι F2) :
    proj l * (pauli a * ρ) = if ∀ z ∈ l, Symp.form z.1 a = z.2 then pauli a * ρ else 0 := by
  induction l with
  | nil => simp [proj]
  | cons z l ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem z hy)
    unfold proj at ih ⊢
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih]
    by_cases h1 : ∀ z ∈ l, Symp.form z.1 a = z.2
    · rw [ite_eq_left h1, outcome_mul (h z List.mem_cons_self)]
      exact if_congr ⟨fun h2 => List.forall_mem_cons.2 ⟨h2, h1⟩,
        fun h2 => h2 z List.mem_cons_self⟩ rfl rfl
    · rw [ite_eq_right h1, Matrix.mul_zero,
        ite_eq_right fun h2 => h1 fun y hy => h2 y (List.mem_cons_of_mem z hy)]

theorem conjTranspose_proj (l : List (Symp ι F2 × F2)) : (proj l)ᴴ = proj l.reverse := by
  have h : ∀ z : Symp ι F2 × F2, (outcome z)ᴴ = outcome z := fun z => by
    simp [outcome, conjTranspose_pauli]
  rw [proj, conjTranspose_list_prod, List.map_map, proj, List.map_reverse]
  exact congrArg (fun l => (List.reverse l).prod) (List.map_congr_left fun z _ => h z)

/-- The effect of the projectors on both sides. -/
theorem proj_err {ρ : QubitOp ι} (hρ : ρᴴ = ρ) {l : List (Symp ι F2 × F2)} (h : Fixed ρ l)
    (a : Symp ι F2) : (proj l * err ρ a = if ∀ z ∈ l, Symp.form z.1 a = z.2 then err ρ a else 0) ∧
      (proj l)ᴴ * err ρ a = (if ∀ z ∈ l, Symp.form z.1 a = z.2 then err ρ a else 0) ∧
      err ρ a * proj l = (if ∀ z ∈ l, Symp.form z.1 a = z.2 then err ρ a else 0) ∧
      err ρ a * (proj l)ᴴ = if ∀ z ∈ l, Symp.form z.1 a = z.2 then err ρ a else 0 := by
  have h1 : ∀ {l : List (Symp ι F2 × F2)}, Fixed ρ l →
      proj l * err ρ a = if ∀ z ∈ l, Symp.form z.1 a = z.2 then err ρ a else 0 := fun hl => by
    rw [err, ← Matrix.mul_assoc, proj_mul hl]
    split_ifs <;> simp
  have h2 := h1 h
  have h3 := h1 (l := l.reverse) fun z hz => h z (List.mem_reverse.1 hz)
  simp only [List.mem_reverse, ← conjTranspose_proj] at h3
  have herr : (err ρ a)ᴴ = err ρ a := by
    simp [err, conjTranspose_pauli, hρ, Matrix.mul_assoc]
  refine ⟨h2, h3, ?_, ?_⟩
  · have := congrArg conjTranspose h3
    rw [conjTranspose_mul, conjTranspose_conjTranspose, herr] at this
    rw [this]
    split_ifs <;> simp [herr]
  · have := congrArg conjTranspose h2
    rw [conjTranspose_mul, herr] at this
    rw [this]
    split_ifs <;> simp [herr]

/-! ### The master equation -/

variable {J : Type}

/-- The dissipator `A ρ A† - ½ (A† A ρ + ρ A† A)`. -/
noncomputable def dissipator (A ρ : QubitOp ι) : QubitOp ι :=
  A * ρ * Aᴴ - (1 / 2 : ℂ) • (Aᴴ * A * ρ + ρ * (Aᴴ * A))

/-- The jump operator: the Pauli operator `v j` after the projector for the outcomes `l j`. -/
noncomputable def jump (v : J → Symp ι F2) (l : J → List (Symp ι F2 × F2)) (j : J) : QubitOp ι :=
  pauli (v j) * proj (l j)

/-- **The generator** with the rates `r j` of the jumps. -/
noncomputable def generator [Fintype J] (v : J → Symp ι F2) (l : J → List (Symp ι F2 × F2))
    (r : J → ℝ) (ρ : QubitOp ι) : QubitOp ι := ∑ j, (r j : ℂ) • dissipator (jump v l j) ρ

theorem dissipator_err {ρ : QubitOp ι} (hρ : ρᴴ = ρ) {v : J → Symp ι F2}
    {l : J → List (Symp ι F2 × F2)} (h : ∀ j, Fixed ρ (l j)) (j : J) (a : Symp ι F2) :
    dissipator (jump v l j) (err ρ a) =
      err ρ (if ∀ z ∈ l j, Symp.form z.1 a = z.2 then v j + a else a) - err ρ a := by
  obtain ⟨h1, h2, h3, h4⟩ := proj_err hρ (h j) a
  have h5 : (jump v l j)ᴴ * jump v l j = (proj (l j))ᴴ * proj (l j) := by
    rw [jump, conjTranspose_mul, conjTranspose_pauli, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauli _), pauli_mul_self, Matrix.one_mul]
  have h6 : jump v l j * err ρ a * (jump v l j)ᴴ =
      pauli (v j) * (proj (l j) * err ρ a * (proj (l j))ᴴ) * pauli (v j) := by
    rw [jump, conjTranspose_mul, conjTranspose_pauli]
    simp only [Matrix.mul_assoc]
  rw [dissipator, h5, h6, h1, Matrix.mul_assoc _ (proj (l j)), h1,
    ← Matrix.mul_assoc (err ρ a)]
  split_ifs at * with hf
  · rw [h2, h4, h3, err_add, ← two_smul ℂ, smul_smul]
    norm_num
    rfl
  · simp [h4]

/-! ### Mixtures of errors -/

/-- The mixture of the errors `a` with the weights `μ a`. -/
noncomputable def mix (ρ : QubitOp ι) (μ : Symp ι F2 → ℝ) : QubitOp ι := ∑ a, (μ a : ℂ) • err ρ a

theorem mix_push (ρ : QubitOp ι) (f : Symp ι F2 → Symp ι F2) (μ : Symp ι F2 → ℝ) :
    mix ρ (push f μ) = ∑ a, (μ a : ℂ) • err ρ (f a) := by
  simp only [mix, push_apply, Complex.ofReal_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a) (fun b _ hb => by simp [hb.symm]) (by simp), ite_eq_left rfl]

/-- The mixture as a linear map. -/
noncomputable def mixHom (ρ : QubitOp ι) :
    (Symp ι F2 → ℝ) →ₗ[ℝ] ((ι → F2) → (ι → F2) → ℂ) where
  toFun := mix ρ
  map_add' μ ν := by
    simp only [mix, Pi.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib]
    rfl
  map_smul' c μ := by
    simp only [mix, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul, RingHom.id_apply]
    rw [← smul_sum]
    rfl

variable [Fintype J]

/-- The generator as a linear map. -/
noncomputable def generatorHom (v : J → Symp ι F2) (l : J → List (Symp ι F2 × F2)) (r : J → ℝ) :
    QubitOp ι →ₗ[ℂ] QubitOp ι where
  toFun := generator v l r
  map_add' X Y := by
    simp only [generator, dissipator, Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub,
      sum_add_distrib, sum_sub_distrib]
    abel
  map_smul' c X := by
    simp only [generator, dissipator, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_add, smul_comm _ c, ← smul_sub, smul_comm _ c]

/-- **The master equation on mixtures is the classical chain.** -/
theorem generator_mix {ρ : QubitOp ι} (hρ : ρᴴ = ρ) {v : J → Symp ι F2}
    {l : J → List (Symp ι F2 × F2)} (h : ∀ j, Fixed ρ (l j)) (r : J → ℝ)
    {step : Finset J → Symp ι F2 → Symp ι F2} (hstep : ∀ j a, step {j} a =
      if ∀ z ∈ l j, Symp.form z.1 a = z.2 then v j + a else a) (μ : Symp ι F2 → ℝ) :
    generator v l r (mix ρ μ) = mix ρ (gen step r μ) := by
  have h1 : mix ρ (gen step r μ) = ∑ j, (r j : ℂ) • (mix ρ (push (step {j}) μ) - mix ρ μ) := by
    change mixHom ρ _ = _
    simp only [gen, _root_.sum_apply, map_sum, _root_.smul_apply, map_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [_root_.sub_apply, map_sub]
    rfl
  have h2 : generator v l r (mix ρ μ) =
      ∑ a, (μ a : ℂ) • generator v l r (err ρ a) := by
    change generatorHom v l r (∑ a, _) = _
    rw [map_sum]
    exact sum_congr rfl fun a _ => map_smul _ _ _
  rw [h1, h2]
  simp only [generator, dissipator_err hρ h, smul_sum, mix_push, ← hstep]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mix, ← sum_sub_distrib, smul_sum]
  exact sum_congr rfl fun a _ => by rw [smul_comm, smul_sub]

/-- `σ` solves the master equation `dσ/dt = 𝓛 σ` for `t ≥ 0`, entry by entry. -/
def IsSolution (𝓛 : QubitOp ι → QubitOp ι) (σ : ℝ → QubitOp ι) : Prop := ∀ t ≥ 0, ∀ x y,
  HasDerivWithinAt (fun s => σ s x y) (𝓛 (σ t) x y) (Set.Ici 0) t

theorem isSolution_mix {ρ : QubitOp ι} (hρ : ρᴴ = ρ) {v : J → Symp ι F2}
    {l : J → List (Symp ι F2 × F2)} (h : ∀ j, Fixed ρ (l j)) (r : J → ℝ)
    {step : Finset J → Symp ι F2 → Symp ι F2} (hstep : ∀ j a, step {j} a =
      if ∀ z ∈ l j, Symp.form z.1 a = z.2 then v j + a else a) (μ : Symp ι F2 → ℝ) :
    IsSolution (generator v l r) fun t => mix ρ (NormedSpace.exp (t • gen step r) μ) := by
  intro t _ x y
  rw [generator_mix hρ h r hstep]
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (gen step r) t).clm_apply (hasDerivAt_const t μ)
  have h2 := (LinearMap.toContinuousLinearMap (mixHom ρ)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 x) y
  refine HasDerivWithinAt.congr_deriv h3.hasDerivWithinAt ?_
  rw [map_zero, add_zero]
  rfl

/-- **The solution of the master equation.** -/
theorem solution_eq {ρ : QubitOp ι} (hρ : ρᴴ = ρ) {v : J → Symp ι F2}
    {l : J → List (Symp ι F2 × F2)} (h : ∀ j, Fixed ρ (l j)) (r : J → ℝ)
    {step : Finset J → Symp ι F2 → Symp ι F2} (hstep : ∀ j a, step {j} a =
      if ∀ z ∈ l j, Symp.form z.1 a = z.2 then v j + a else a) {σ : ℝ → QubitOp ι}
    (hσ : IsSolution (generator v l r) σ) (h0 : σ 0 = ρ) {t : ℝ} (ht : 0 ≤ t) :
    σ t = mix ρ (NormedSpace.exp (t • gen step r) (Pi.single 0 1)) := by
  let Λ : ((ι → F2) → (ι → F2) → ℂ) →L[ℂ] ((ι → F2) → (ι → F2) → ℂ) :=
    LinearMap.toContinuousLinearMap (generatorHom v l r)
  have key : ∀ {τ : ℝ → QubitOp ι}, IsSolution (generator v l r) τ →
      ∀ s ≥ 0, HasDerivWithinAt (F := (ι → F2) → (ι → F2) → ℂ) τ (Λ (τ s)) (Set.Ici 0) s :=
    fun hτ s hs => hasDerivWithinAt_pi.2 fun x => hasDerivWithinAt_pi.2 fun y => hτ s hs x y
  have h1 := key hσ
  have h2 := key (isSolution_mix hρ h r hstep (Pi.single 0 1))
  refine ODE_solution_unique (v := fun _ => Λ) (fun _ => Λ.lipschitzWith)
    (fun s hs => (h1 s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs => (h1 s hs.1).mono (Set.Ici_subset_Ici.2 hs.1))
    (fun s hs => (h2 s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs => (h2 s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)) ?_ (Set.right_mem_Icc.2 ht)
  rw [h0, zero_smul, NormedSpace.exp_zero]
  change ρ = mix ρ (Pi.single 0 1)
  rw [mix, sum_eq_single 0 (fun a _ ha => by simp [ha]) (by simp)]
  have hp : pauli (0 : Symp ι F2) = 1 := by rw [pauli, Pauli.herm_zero, map_one]
  simp [err, hp]

/-! ### Recovery -/

variable {κ : Type} [Fintype κ]

/-- **The recovery channel**: measure all checks `h k`, and apply the Pauli operator `C s` for the
syndrome `s`. -/
noncomputable def recovery (h : κ → Symp ι F2) (C : (κ → F2) → Symp ι F2) (X : QubitOp ι) :
    QubitOp ι :=
  open Classical in ∑ s : κ → F2, let A := pauli (C s) * proj (univ.toList.map fun k => (h k, s k))
    A * X * Aᴴ

theorem recovery_mix {ρ : QubitOp ι} (hρ : ρ.PosSemidef) {h : κ → Symp ι F2}
    (hfix : ∀ k, pauli (h k) * ρ = ρ) (C : (κ → F2) → Symp ι F2) {μ : Symp ι F2 → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (good : Symp ι F2 → Prop) [DecidablePred good]
    (hgood : ∀ a, good a → err ρ (C (fun k => Symp.form (h k) a) + a) = ρ) :
    (recovery h C (mix ρ μ) - ((∑ a with good a, μ a : ℝ) : ℂ) • ρ).PosSemidef := by
  classical
  have h1 : recovery h C (mix ρ μ) =
      ∑ a, (μ a : ℂ) • err ρ (C (fun k => Symp.form (h k) a) + a) := by
    simp only [recovery, mix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    have h2 : ∀ s : κ → F2, pauli (C s) * proj (univ.toList.map fun k => (h k, s k)) * err ρ a *
        (pauli (C s) * proj (univ.toList.map fun k => (h k, s k)))ᴴ =
          if (fun k => Symp.form (h k) a) = s then err ρ (C s + a) else 0 := by
      intro s
      have hl : Fixed ρ (univ.toList.map fun k => (h k, s k)) := fun z hz => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
        exact hfix k
      obtain ⟨e1, -, -, e4⟩ := proj_err hρ.isHermitian.eq hl a
      have hiff : (∀ z ∈ univ.toList.map fun k => (h k, s k), Symp.form z.1 a = z.2) ↔
          (fun k => Symp.form (h k) a) = s := by simp [funext_iff]
      rw [conjTranspose_mul, conjTranspose_pauli, Matrix.mul_assoc (pauli _), e1]
      simp only [hiff] at e4 ⊢
      split_ifs with hs
      · rw [ite_eq_left hs] at e4
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (pauli _), e4, err_add]; rfl
      · simp
    simp only [h2]
    rw [← smul_sum, sum_ite_eq, ite_eq_left (mem_univ _)]
  have h3 : recovery h C (mix ρ μ) - ((∑ a with good a, μ a : ℝ) : ℂ) • ρ =
      ∑ a with ¬ good a, (μ a : ℂ) • err ρ (C (fun k => Symp.form (h k) a) + a) := by
    rw [h1, ← sum_filter_add_sum_filter_not univ good, Complex.ofReal_sum, sum_smul,
      sum_congr rfl fun a ha => by rw [hgood a (mem_filter.1 ha).2], add_sub_cancel_left]
  rw [h3]
  refine Matrix.posSemidef_sum _ fun a _ => Matrix.PosSemidef.smul ?_ (by exact_mod_cast hμ a)
  have := hρ.mul_mul_conjTranspose_same (pauli (C (fun k => Symp.form (h k) a) + a))
  rwa [conjTranspose_pauli] at this

end SweepRule.MasterEquation
