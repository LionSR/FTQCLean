/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.TensorCodes.SystematicProduct
import FTQCLean.Classical.Weights.GeneralizedHammingWeights

/-!
# The binary tri-colored sum-free bound

The binary case of Blasiak, Church, Cohn, Grochow, Naslund,
Sawin and Umans, *On cap sets and the group-theoretic approach
to matrix multiplication*, Lemma 4.7, Proposition 4.8 and
Theorem 4.14 (arXiv:1605.06702). We give a direct argument
using the duals of three evaluation codes. We also allow
unequal degree cutoffs, improving the finite-length bound.
-/

open Finset Module LinearCode

namespace F2

variable {I ρ : Type*} {x y z : I → ρ → F2}

/-- A tri-colored sum-free set with diagonal indexed by `I`. -/
def Tricolor (x y z : I → ρ → F2) : Prop :=
  ∀ i j k, x i + y j = z k ↔ i = j ∧ i = k

theorem Tricolor.add (h : Tricolor x y z) (i : I) : x i + y i = z i :=
  (h i i i).mpr ⟨rfl, rfl⟩

theorem Tricolor.left_injective (h : Tricolor x y z) : Function.Injective x := by
  intro i j he
  exact ((h i j j).mp (he.symm ▸ h.add j : x i + y j = z j)).1

theorem Tricolor.right_injective (h : Tricolor x y z) : Function.Injective y := by
  intro i j he
  exact ((h i j i).mp (by rw [← he, h.add])).1

theorem Tricolor.sum_injective (h : Tricolor x y z) : Function.Injective z := by
  intro i j he
  exact ((h i i j).mp ((h.add i).trans he)).2

/-- Cartesian powers preserve the diagonal condition. -/
theorem Tricolor.power (h : Tricolor x y z) (D : Type*) :
    Tricolor (fun i : D → I => fun t : D × ρ => x (i t.1) t.2)
      (fun i t => y (i t.1) t.2) (fun i t => z (i t.1) t.2) := by
  intro i j k
  constructor
  · intro he
    have hv (d : D) := (h (i d) (j d) (k d)).mp (funext fun a => congrFun he (d, a))
    exact ⟨funext fun d => (hv d).1, funext fun d => (hv d).2⟩
  rintro ⟨rfl, rfl⟩
  exact funext fun t => congrFun (h.add (i t.1)) t.2

namespace Tricolor

variable [Fintype I]

/-- Binary diagonal lemma in dual form (Blasiak et al., Lemma 4.7).
The trilinear diagonal form cannot vanish on three spaces of
total codimension strictly less than the size of its diagonal. -/
theorem diagonal (C D E : LinearCode F2 I)
    (h : ∀ u ∈ C.dual, ∀ v ∈ D.dual, ∀ w ∈ E.dual, ∑ i, u i * v i * w i = 0) :
    Fintype.card I ≤ finrank F2 C + finrank F2 D + finrank F2 E := by
  classical
  obtain ⟨p, e, he⟩ := C.dual.exists_informationSet
  let s := univ.map p
  let u := e.symm 1
  have hu : ∀ i ∈ s, u.val i = 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    rw [← he, show e u = 1 from e.apply_symm_apply _]
    rfl
  have he' : (D.dual ⊓ supported s : LinearCode F2 I) ≤ E := by
    intro v hv
    rw [← dual_dual E, mem_dual]
    intro w hw
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) (h u u.property v hv.1 w hw)
    by_cases hi : i ∈ s
    · rw [hu _ hi, one_mul, mul_comm]
    rw [mem_supported.mp hv.2 i hi, mul_zero, mul_zero, zero_mul]
  have hc : #s = finrank F2 C.dual := by simp [s]
  have hd := D.finrank_inf_supported_dual sᶜ
  rw [compl_compl, card_compl, hc] at hd
  have := Submodule.finrank_mono he'
  have := C.finrank_dual_add_finrank
  omega

private def mono (x : I → ρ → F2) (T : Finset ρ) (i : I) := ∏ a ∈ T, x i a

variable [Fintype ρ]

private abbrev Terms (ρ : Type*) [Fintype ρ] (a : ℕ) :=
  Σ j : Fin a, ↥((univ : Finset ρ).powersetCard j.val)

/-- Evaluation code of squarefree monomials of degree less than the cutoff. -/
noncomputable def low (x : I → ρ → F2) (a : ℕ) : LinearCode F2 I :=
  Submodule.span F2 (Set.range fun t : Terms ρ a => mono x t.2)

omit [Fintype I] in
theorem rank_low (x : I → ρ → F2) (a : ℕ) :
    finrank F2 (low x a) ≤ ∑ d ∈ range a, (Fintype.card ρ).choose d := by
  classical
  refine (finrank_range_le_card (fun t : Terms ρ a => mono x t.2)).trans_eq ?_
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  simp

variable {a b c : ℕ} {u v w : I → F2}

private theorem low_vanish (hu : u ∈ (low x a).dual) {T : Finset ρ} (ht : #T < a) :
    ∑ i, u i * mono x T i = 0 := by
  have h := mem_dual_span.mp hu (mono x T)
    ⟨⟨⟨_, ht⟩, T, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, rfl⟩
  rwa [dotProduct_comm] at h

omit [Fintype I] [Fintype ρ] in
private theorem mono_insert [DecidableEq ρ] (x : I → ρ → F2) (T : Finset ρ) (d : ρ) (i : I) :
    mono x (insert d T) i = x i d * mono x T i := by
  unfold mono
  by_cases hd : d ∈ T
  · rw [insert_eq_of_mem hd, ← mul_prod_erase T _ hd, ← mul_assoc,
      show x i d * x i d = x i d from (by
        rcases F2.eq_zero_or_eq_one (x i d) with e | e <;> simp [e])]
  exact prod_insert hd

private theorem vanish (hu : u ∈ (low x a).dual) (hv : v ∈ (low y b).dual)
    (hw : w ∈ (low z c).dual) (S X Y Z : Finset ρ)
    (hs : #S + #X + #Y + #Z < a + b + c) :
    ∑ i, ∑ j, ∑ k, (u i * mono x X i) * (v j * mono y Y j) * (w k * mono z Z k) *
      ∏ d ∈ S, (1 + x i d + y j d + z k d) = 0 := by
  classical
  induction S using Finset.induction_on generalizing X Y Z with
  | empty =>
    simp only [card_empty] at hs
    simp only [prod_empty, mul_one, ← mul_sum, ← sum_mul]
    rcases (by omega : #X < a ∨ #Y < b ∨ #Z < c) with h | h | h
    · simp [low_vanish hu h]
    · simp [low_vanish hv h]
    · simp [low_vanish hw h]
  | @insert d S hd ih =>
    rw [card_insert_of_notMem hd] at hs
    have h₀ := ih X Y Z (by omega)
    have h₁ := ih (insert d X) Y Z (by have := card_insert_le d X; omega)
    have h₂ := ih X (insert d Y) Z (by have := card_insert_le d Y; omega)
    have h₃ := ih X Y (insert d Z) (by have := card_insert_le d Z; omega)
    refine Eq.trans ?_ (show _ = (0 : F2) from
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₀ h₁) h₂) h₃ |>.trans
        (by simp))
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [prod_insert hd, mono_insert, mono_insert, mono_insert]
    ring

/-- Orthogonality for an arbitrary additive incidence tensor.
This step does not require the solutions to form a matching. -/
theorem orthogonal_add [DecidableEq (ρ → F2)] (ht : Fintype.card ρ < a + b + c)
    (hu : u ∈ (low x a).dual) (hv : v ∈ (low y b).dual) (hw : w ∈ (low z c).dual) :
    ∑ i, ∑ j, ∑ k, u i * v j * w k * (if x i + y j = z k then 1 else 0) = 0 := by
  have he (i j k : I) :
      ∏ d, (1 + x i d + y j d + z k d) = if x i + y j = z k then 1 else 0 := by
    have he : (∀ d, x i d + y j d + z k d = 0) ↔ x i + y j = z k := by
      rw [← F2.vec_add_eq_zero_iff, funext_iff]
      rfl
    split_ifs with hh
    · apply prod_eq_one
      intro d _
      rw [add_assoc, add_assoc, ← add_assoc (x i d), he.mpr hh d, add_zero]
    rw [← he] at hh
    push Not at hh
    obtain ⟨d, hd⟩ := hh
    apply prod_eq_zero (mem_univ d)
    rw [add_assoc, add_assoc, ← add_assoc (x i d),
      (F2.eq_zero_or_eq_one _).resolve_left hd, F2.add_self]
  simpa only [mono, prod_empty, mul_one, he] using
    vanish hu hv hw univ ∅ ∅ ∅ (by simpa using ht)

/-- Binary polynomial-method bound with independent cutoffs.
If the three first excluded degrees sum to more than the
ambient dimension, the three low-degree spaces suffice. -/
theorem volume_bound (h : Tricolor x y z) (ht : Fintype.card ρ < a + b + c) :
    Fintype.card I ≤ (∑ d ∈ range a, (Fintype.card ρ).choose d) +
      (∑ d ∈ range b, (Fintype.card ρ).choose d) + ∑ d ∈ range c, (Fintype.card ρ).choose d := by
  classical
  refine le_trans (diagonal (low x a) (low y b) (low z c) ?_)
    (Nat.add_le_add (Nat.add_le_add (rank_low _ _) (rank_low _ _)) (rank_low _ _))
  intro u hu v hv w hw
  unfold Tricolor at h
  simpa [h, ite_and, mul_ite] using orthogonal_add ht hu hv hw

end Tricolor

end F2
