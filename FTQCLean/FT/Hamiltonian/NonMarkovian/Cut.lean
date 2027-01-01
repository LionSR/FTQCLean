/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Stepwise
import FTQCLean.FT.Hamiltonian.Model.BathTensor
import FTQCLean.FT.Hamiltonian.Model.RegularityLemma156

/-!
# The fault paths of an evolution with an operator between two time steps

Gottesman, Section 15.8.3. The first part of a computation with Hamiltonian noise prepares the
encoded state `|0…0⟩`. To follow the computation from another encoded state, an operator `V` is
inserted between the time steps `c - 1` and `c`: the evolution with the interaction switched off
outside `Ξ` becomes `E₂(Ξ) V E₁(Ξ)`, with `E₁(Ξ)` the evolution over the steps before `c` and
`E₂(Ξ)` the evolution over the others. The fault-path operators are defined from it as in
Lemma 15.6. They are linear in `V`, they sum to the evolution with `V` inserted, and for a unitary
`V` they are the product of `V` and the fault-path operators of the Hamiltonian that is conjugated
by `V` from the step `c` on, so they are locally bounded with the same rates.

## Main definitions

* `NonMarkovianLimit.stepEvolution`: the evolution of a time step.
* `NonMarkovianLimit.cutEvolution`: `V ↦ E₂(Ξ) V E₁(Ξ)`.
* `NonMarkovianLimit.cutW`: **the fault-path operators with an operator inserted.**

## Main statements

* `NonMarkovianLimit.cutEvolution_one`: with `V = 1` the evolution is the one of Lemma 15.6.
* `NonMarkovianLimit.sum_cutW`: the fault-path operators sum to the evolution.
* `NonMarkovianLimit.cutEvolution_mem_unitary`: for a unitary `V` the evolution is unitary.
* `NonMarkovianLimit.isLocallyBounded_cutW`: **eq. (15.42) with a unitary operator inserted.**

The statements are for terms that are continuous on each time step.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.6 and Theorem 15.5, eqs. (15.33)-(15.43).
-/

open Finset

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion

variable {A : Type*} [CStarAlgebra A] {r : ℕ} (HS HB : ℝ → A) (h : Fin (r + 1) → ℝ → A)
  {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc)

/-- **The evolution over the time step `j` with the interaction switched off outside `Ξ`.** -/
noncomputable def stepEvolution (Ξ : Finset Loc) (j : ℕ) : A :=
  timeOrderedExp (fun s => ∑ i, blockTerms HS HB h cloc Ξ j i s) 1

/-- **The evolution with an operator inserted before the time step `c`**, with the interaction
switched off outside `Ξ`, as a linear map of the operator. -/
noncomputable def cutEvolution (D c : ℕ) (Ξ : Finset Loc) : A →ₗ[ℂ] A :=
  LinearMap.mulLeftRight ℂ (tprod (fun j => stepEvolution HS HB h cloc Ξ (c + j)) (D - c),
    tprod (stepEvolution HS HB h cloc Ξ) c)

/-- **The fault-path operators with an operator inserted before the time step `c`**, as linear
maps of the operator. -/
noncomputable def cutW (D c : ℕ) (Ω : Finset Loc) : A →ₗ[ℂ] A :=
  ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • cutEvolution HS HB h cloc D c Ξ

theorem cutEvolution_apply (D c : ℕ) (Ξ : Finset Loc) (V : A) :
    cutEvolution HS HB h cloc D c Ξ V =
      tprod (fun j => stepEvolution HS HB h cloc Ξ (c + j)) (D - c) * V *
        tprod (stepEvolution HS HB h cloc Ξ) c :=
  LinearMap.mulLeftRight_apply _ _ _

theorem cutW_apply (D c : ℕ) (Ω : Finset Loc) (V : A) :
    cutW HS HB h cloc D c Ω V =
      ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • cutEvolution HS HB h cloc D c Ξ V := by
  rw [cutW, LinearMap.sum_apply]
  rfl

/-- Without an operator the evolution is the one of Lemma 15.6. -/
theorem cutEvolution_one {D c : ℕ} (hc : c ≤ D) (Ξ : Finset Loc) :
    cutEvolution HS HB h cloc D c Ξ 1 = switchedEvolution HS HB h cloc D Ξ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [cutEvolution_apply, mul_one, Nat.add_sub_cancel_left]
  exact (tprod_add (stepEvolution HS HB h cloc Ξ) c b).symm

/-- **The fault-path operators sum to the evolution with the operator inserted**
(eq. (15.39)). -/
theorem sum_cutW [Fintype Loc] (D c : ℕ) :
    ∑ Ω, cutW HS HB h cloc D c Ω = cutEvolution HS HB h cloc D c univ := by
  have h1 := sum_powerset_sum_neg_one_pow_smul (cutEvolution HS HB h cloc D c) univ
  rwa [powerset_univ] at h1

/-- The Hamiltonian during a time step. -/
theorem sum_blockTerms (Ξ : Finset Loc) (j : ℕ) (s : ℝ) :
    ∑ i, blockTerms HS HB h cloc Ξ j i s =
      HS (j + s) + HB (j + s) + ∑ a, if cloc j a ∈ Ξ then h a (j + s) else 0 := by
  simp only [blockTerms, sum_fullTerms]

variable {HS HB h cloc} {D c : ℕ}

/-- **The evolution over a time step is unitary.** -/
theorem stepEvolution_mem_unitary (hHS : ∀ s, IsSelfAdjoint (HS s))
    (hHB : ∀ s, IsSelfAdjoint (HB s)) (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : IsStepwiseContinuous HS D) (hcB : IsStepwiseContinuous HB D)
    (hch : ∀ a, IsStepwiseContinuous (h a) D) (Ξ : Finset Loc) {j : ℕ} (hj : j < D) :
    stepEvolution HS HB h cloc Ξ j ∈ unitary A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (stepEvolution HS HB h cloc Ξ j) 1]
    exact one_mem _
  obtain ⟨G, hG, hFG⟩ := exists_blockTerms_eqOn (cloc := cloc) hcS hcB hch Ξ hj
  have h1 : Set.EqOn (fun s => ∑ i, blockTerms HS HB h cloc Ξ j i s) (fun s => ∑ i, G i s)
      (Set.Ico 0 1) := fun s hs => sum_congr rfl fun i _ => hFG i hs
  rw [stepEvolution, timeOrderedExp_congr_Ico h1]
  refine timeOrderedExp_mem_unitary zero_le_one (continuousOn_finsetSum _ fun i _ => hG i)
    fun s hs => ?_
  have h2 := h1 hs
  simp only [sum_blockTerms] at h2
  rw [← h2]
  refine ((hHS _).add (hHB _)).add (isSelfAdjoint_sum _ fun a _ => ?_)
  split_ifs
  exacts [hh a _, .zero A]

theorem tprod_mem_unitary {f : ℕ → A} {N : ℕ} (hf : ∀ j < N, f j ∈ unitary A) :
    tprod f N ∈ unitary A := by
  induction N with
  | zero => exact one_mem _
  | succ N ih => exact mul_mem (hf N (by omega)) (ih fun j hj => hf j (by omega))

/-- **The evolution with a unitary operator inserted is unitary.** -/
theorem cutEvolution_mem_unitary (hc : c ≤ D) (hHS : ∀ s, IsSelfAdjoint (HS s))
    (hHB : ∀ s, IsSelfAdjoint (HB s)) (hh : ∀ a s, IsSelfAdjoint (h a s))
    (hcS : IsStepwiseContinuous HS D) (hcB : IsStepwiseContinuous HB D)
    (hch : ∀ a, IsStepwiseContinuous (h a) D) (Ξ : Finset Loc) {V : A} (hV : V ∈ unitary A) :
    cutEvolution HS HB h cloc D c Ξ V ∈ unitary A := by
  have h1 := fun j (hj : j < D) => stepEvolution_mem_unitary (cloc := cloc) hHS hHB hh hcS hcB
    hch Ξ hj
  rw [cutEvolution_apply]
  exact mul_mem (mul_mem (tprod_mem_unitary fun j hj => h1 _ (by omega)) hV)
    (tprod_mem_unitary fun j hj => h1 _ (by omega))

/-! ### The conjugated Hamiltonian -/

/-- A term of the Hamiltonian, conjugated by `V` from the time step `c` on. -/
noncomputable def conjFrom (c : ℕ) (V : A) (X : ℝ → A) (s : ℝ) : A :=
  if s < c then X s else star V * X s * V

theorem conjFrom_of_lt {j : ℕ} (hj : j < c) (V : A) (X : ℝ → A) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : conjFrom c V X (j + s) = X (j + s) := by
  have h1 : (j : ℝ) + 1 ≤ c := by exact_mod_cast hj
  exact ite_eq_left (by linarith [hs.2])

theorem conjFrom_of_le {j : ℕ} (hj : c ≤ j) (V : A) (X : ℝ → A) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : conjFrom c V X (j + s) = star V * X (j + s) * V := by
  have h1 : (c : ℝ) ≤ j := by exact_mod_cast hj
  exact ite_eq_right (by linarith [hs.1])

theorem isSelfAdjoint_conjFrom {X : ℝ → A} (hX : ∀ s, IsSelfAdjoint (X s)) (V : A) (s : ℝ) :
    IsSelfAdjoint (conjFrom c V X s) := by
  unfold conjFrom
  split_ifs
  exacts [hX s, (hX s).conjugate' V]

theorem IsStepwiseContinuous.conjFrom {X : ℝ → A} (hX : IsStepwiseContinuous X D) (V : A) :
    IsStepwiseContinuous (conjFrom c V X) D := by
  intro j hj
  obtain ⟨g, hg, h1⟩ := hX j hj
  rcases lt_or_ge j c with h2 | h2
  · exact ⟨g, hg, fun s hs => (conjFrom_of_lt h2 V X hs).trans (h1 hs)⟩
  · exact ⟨fun s => star V * g s * V, (continuousOn_const.mul hg).mul continuousOn_const,
      fun s hs => (conjFrom_of_le h2 V X hs).trans (congrArg (star V * · * V) (h1 hs))⟩

theorem norm_conjFrom_le {V : A} (hV : V ∈ unitary A) (X : ℝ → A) (s : ℝ) :
    ‖conjFrom c V X s‖ ≤ ‖X s‖ := by
  unfold conjFrom
  split_ifs
  · exact le_rfl
  · rw [CStarRing.norm_mul_mem_unitary _ hV,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hV)]

/-- The evolution over a step before `c` is not changed. -/
theorem stepEvolution_conjFrom_of_lt (V : A) (Ξ : Finset Loc) {j : ℕ} (hj : j < c) :
    stepEvolution (conjFrom c V HS) (conjFrom c V HB) (fun a => conjFrom c V (h a)) cloc Ξ j =
      stepEvolution HS HB h cloc Ξ j := by
  refine timeOrderedExp_congr_Ico fun s hs => ?_
  simp only [sum_blockTerms, conjFrom_of_lt hj V _ hs]

/-- The evolution over a step from `c` on is conjugated. -/
theorem stepEvolution_conjFrom_of_le (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D) {V : A}
    (hV : V ∈ unitary A) (Ξ : Finset Loc) {j : ℕ} (hj : c ≤ j) (hjD : j < D) :
    stepEvolution (conjFrom c V HS) (conjFrom c V HB) (fun a => conjFrom c V (h a)) cloc Ξ j =
      star V * stepEvolution HS HB h cloc Ξ j * V := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  obtain ⟨G, hG, hFG⟩ := exists_blockTerms_eqOn (cloc := cloc) hcS hcB hch Ξ hjD
  have h1 : Set.EqOn (fun s => ∑ i, blockTerms HS HB h cloc Ξ j i s) (fun s => ∑ i, G i s)
      (Set.Ico 0 1) := fun s hs => sum_congr rfl fun i _ => hFG i hs
  let φ : A →ₐ[ℂ] A := (Unitary.conjStarAlgAut ℂ A (star ⟨V, hV⟩)).toAlgEquiv.toAlgHom
  have hφ : ∀ X, φ X = star V * X * V := fun X => by
    change star V * X * star (star V) = _
    rw [star_star]
  have hφc : Continuous φ := by
    have h2 : (φ : A → A) = fun X => star V * X * V := funext hφ
    rw [h2]
    exact (continuous_const.mul continuous_id).mul continuous_const
  rw [stepEvolution, stepEvolution, timeOrderedExp_congr_Ico h1, ← hφ,
    QHam.map_timeOrderedExp φ hφc zero_le_one (continuousOn_finsetSum _ fun i _ => hG i)]
  refine timeOrderedExp_congr_Ico fun s hs => ?_
  have h2 := h1 hs
  simp only [sum_blockTerms] at h2 ⊢
  rw [← h2, hφ]
  simp only [conjFrom_of_le hj V _ hs, mul_add, add_mul, mul_sum, sum_mul]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  split_ifs
  · rfl
  · rw [mul_zero, zero_mul]

theorem tprod_conj {V : A} (hV : V ∈ unitary A) (f : ℕ → A) (N : ℕ) :
    V * tprod (fun j => star V * f j * V) N = tprod f N * V := by
  induction N with
  | zero => exact (mul_one V).trans (one_mul V).symm
  | succ N ih =>
    rw [tprod_succ, tprod_succ, mul_assoc (f N), ← ih]
    simp only [← mul_assoc]
    rw [Unitary.mul_star_self_of_mem hV, one_mul]

/-- **The evolution with a unitary operator `V` inserted** is the product of `V` and the evolution
of the Hamiltonian conjugated by `V` from the step `c` on. -/
theorem cutEvolution_eq_mul (hc : c ≤ D) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D) {V : A}
    (hV : V ∈ unitary A) (Ξ : Finset Loc) :
    cutEvolution HS HB h cloc D c Ξ V = V * switchedEvolution (conjFrom c V HS) (conjFrom c V HB)
      (fun a => conjFrom c V (h a)) cloc D Ξ := by
  rw [← cutEvolution_one _ _ _ _ hc, cutEvolution_apply, cutEvolution_apply, mul_one, ← mul_assoc,
    tprod_congr fun j hj => stepEvolution_conjFrom_of_lt V Ξ hj,
    tprod_congr fun j (hj : j < D - c) => stepEvolution_conjFrom_of_le hcS hcB hch hV Ξ
      (Nat.le_add_right c j) (by omega), tprod_conj hV]

/-- **The fault-path operators with a unitary operator `V` inserted** are the products of `V` and
those of the Hamiltonian conjugated by `V` from the step `c` on. -/
theorem cutW_eq_mul (hc : c ≤ D) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D) {V : A}
    (hV : V ∈ unitary A) (Ω : Finset Loc) :
    cutW HS HB h cloc D c Ω V = V * limitW (conjFrom c V HS) (conjFrom c V HB)
      (fun a => conjFrom c V (h a)) cloc D Ω := by
  rw [cutW_apply, limitW, mul_sum]
  exact sum_congr rfl fun Ξ _ => by rw [cutEvolution_eq_mul hc hcS hcB hch hV, mul_smul_comm]

/-- **The fault-path operators with a unitary operator inserted are locally bounded**
(eq. (15.42)), with the rates of Lemma 15.6. -/
theorem isLocallyBounded_cutW [Fintype Loc] [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) {V : A} (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Ω => cutW HS HB h cloc D c Ω V) fun L => locCount cloc D L * η := by
  intro S
  have h1 := isLocallyBounded_limitW_of_stepwise (cloc := cloc) (HS := conjFrom c V HS)
    (HB := conjFrom c V HB) (h := fun a => conjFrom c V (h a)) hD (isSelfAdjoint_conjFrom hHS V)
    (isSelfAdjoint_conjFrom hHB V) (fun a => isSelfAdjoint_conjFrom (hh a) V) (hcS.conjFrom V)
    (hcB.conjFrom V) (fun a => (hch a).conjFrom V)
    (fun a s hs => (norm_conjFrom_le hV (h a) s).trans (hη a s hs)) S
  simp only [cutW_eq_mul hc hcS hcB hch hV, ← mul_sum]
  rwa [CStarRing.norm_mem_unitary_mul _ hV]

end NonMarkovianLimit
