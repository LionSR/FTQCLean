/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap
import FTQCLean.Quantum.Code.Subsystem.HarperProfile
import FTQCLean.Quantum.Register.Support

/-!
# Sections of a subspace of qubits

Let V be a subspace and W contain all its images under errors on a
single qubit in a set S. For a distinguished site i, take the image
under projection onto zero, and the intersection with its kernel.
Their dimensions add to the dimension of V. The other sites commute
with this projection. The single-site matrix units at i send each
section of V into the opposite section of W.

Consequently the dimension of W satisfies the same lower bound as the
size of a closed neighborhood in the binary cube. There is no assumption
that V is spanned by computational basis vectors.
-/

open Matrix Module

namespace Reliability.Harper

variable {ι : Type*} [DecidableEq ι]

/-- Computational labels for the qubits. -/
abbrev Word (ι : Type*) := ι → ZMod 2

/-- Subspaces of the physical Hilbert space. -/
abbrev Space (ι : Type*) := Submodule ℂ (Word ι → ℂ)

private def unitAt (i : ι) (a b : ZMod 2) : (Word ι → ℂ) →ₗ[ℂ] (Word ι → ℂ) where
  toFun v x := if x i = a then v (Function.update x i b) else 0
  map_add' v w := by ext x; simp [ite_add_ite]
  map_smul' c v := by ext x; simp

private theorem unit_apply (i : ι) (a b : ZMod 2) (v : Word ι → ℂ) (x : Word ι) :
    unitAt i a b v x = if x i = a then v (Function.update x i b) else 0 := rfl

private theorem commute {i j : ι} (h : i ≠ j) (a b c d : ZMod 2) (v : Word ι → ℂ) :
    unitAt i a b (unitAt j c d v) = unitAt j c d (unitAt i a b v) := by
  ext x
  simp only [unit_apply, Function.update_of_ne h, Function.update_of_ne h.symm]
  rw [Function.update_comm h]
  split <;> split <;> rfl

private theorem project (i : ι) (v : Word ι → ℂ) :
    unitAt i 0 1 (unitAt i 1 0 v) = unitAt i 0 0 v := by
  ext x
  simp [unit_apply]

private theorem vanish (i : ι) (v : Word ι → ℂ) :
    unitAt i 0 0 (unitAt i 1 0 v) = 0 := by
  ext x
  simp [unit_apply]

private theorem recover (i : ι) (v : Word ι → ℂ) (hv : unitAt i 0 0 v = 0) :
    unitAt i 1 0 (unitAt i 0 0 (unitAt i 0 1 v)) = v := by
  ext x
  have hx : x i = 0 ∨ x i = 1 := by generalize x i = a; revert a; decide
  rcases hx with h | h
  · have he := congrFun hv x
    rw [unit_apply, ite_eq_left h, ← h, Function.update_eq_self] at he
    simpa [unit_apply, h] using he.symm
  · simp only [unit_apply, Function.update_self, Function.update_idem, ite_eq_left h, ↓reduceIte]
    rw [← h, Function.update_eq_self]

private def Includes (s : Finset ι) (V W : Space ι) : Prop :=
  V ≤ W ∧ ∀ i ∈ s, ∀ (a b : ZMod 2) (v : Word ι → ℂ), v ∈ V → unitAt i a b v ∈ W

variable {V W : Space ι} {s : Finset ι}

private theorem sections [Finite ι] (h : Includes s V W) :
    Expands s.card (finrank ℂ V) (finrank ℂ W) := by
  induction s using Finset.induction_on generalizing V W with
  | empty => exact base (Submodule.finrank_mono h.1)
  | @insert i s hi ih =>
    let P := unitAt i 0 0
    have hu : Includes s (V.map P) (W.map P) := by
      refine ⟨Submodule.map_mono h.1, ?_⟩
      rintro j hj a b _ ⟨v, hv, rfl⟩
      have hne : i ≠ j := by rintro rfl; contradiction
      exact ⟨_, h.2 j (Finset.mem_insert_of_mem hj) a b v hv, commute hne 0 0 a b v⟩
    have hv : Includes s (V ⊓ LinearMap.ker P) (W ⊓ LinearMap.ker P) := by
      refine ⟨inf_le_inf h.1 le_rfl, ?_⟩
      rintro j hj a b v ⟨hv, hv'⟩
      have hne : i ≠ j := by rintro rfl; contradiction
      refine ⟨h.2 j (Finset.mem_insert_of_mem hj) a b v hv, ?_⟩
      change P (unitAt j a b v) = 0
      rw [show P (unitAt j a b v) = unitAt j a b (P v) from commute hne _ _ _ _ _,
        LinearMap.mem_ker.mp hv', map_zero]
    have h₀ : (V ⊓ LinearMap.ker P : Space ι) ≤ (W.map P).map (unitAt i 1 0) := by
      rintro v ⟨hv, hv'⟩
      exact ⟨_, ⟨_, h.2 i (Finset.mem_insert_self _ _) 0 1 v hv, rfl⟩,
        recover i v (LinearMap.mem_ker.mp hv')⟩
    have h₁ : V.map P ≤ (W ⊓ LinearMap.ker P : Space ι).map (unitAt i 0 1) := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, ⟨h.2 i (Finset.mem_insert_self _ _) 1 0 v hv,
        LinearMap.mem_ker.mpr (vanish i v)⟩, project i v⟩
    rw [Finset.card_insert_of_notMem hi, ← V.finrank_map_add_finrank_inf_ker P,
      ← W.finrank_map_add_finrank_inf_ker P]
    exact combine (ih hu) (ih hv)
      ((Submodule.finrank_mono h₀).trans (Submodule.finrank_map_le _ _))
      ((Submodule.finrank_mono h₁).trans (Submodule.finrank_map_le _ _))

variable [Fintype ι]

private def entry (i : ι) (a b : ZMod 2) : Matrix (Word ι) (Word ι) ℂ :=
  Matrix.of fun x y ↦ if y = Function.update x i b then if x i = a then 1 else 0 else 0

private theorem entry_supported (i : ι) (a b : ZMod 2) :
    (entry i a b).IsSupportedOn {i} := by
  have he (x y : Word ι) (h : ∀ j ∉ ({i} : Finset ι), x j = y j) :
      y = Function.update x i b ↔ y i = b := by
    refine ⟨fun hy ↦ by rw [hy, Function.update_self], fun hy ↦ ?_⟩
    ext j
    by_cases hj : j = i
    · simp [hj, hy]
    exact (h j (by simpa using hj)).symm.trans (Function.update_of_ne hj _ _).symm
  constructor
  · rintro x y ⟨j, hj, hxy⟩
    have hne : j ≠ i := by simpa using hj
    have h : y ≠ Function.update x i b := by
      intro hy
      exact hxy (by rw [hy, Function.update_of_ne hne])
    simp [entry, h]
  · intro x y x' y' hx hy h h'
    simp only [entry, Matrix.of_apply, he x y h, he x' y' h',
      hx i (by simp), hy i (by simp)]

private theorem entry_apply (i : ι) (a b : ZMod 2) (v : Word ι → ℂ) :
    entry i a b *ᵥ v = unitAt i a b v := by
  ext x
  simp [mulVec, dotProduct, entry, unit_apply]

/-- Every image of V by the t-site error space belongs to W. -/
def After (t : ℕ) (V W : Space ι) : Prop :=
  ∀ E ∈ siteErrors (fun _ : ι ↦ ZMod 2) t, ∀ v ∈ V, E *ᵥ v ∈ W

theorem After.le {t : ℕ} (h : After t V W) : V ≤ W := by
  intro v hv
  simpa using h _ (one_mem_siteErrors t) v hv

/-- Linear interpolation between the dimensions of Hamming balls for
a single error on an unknown site. -/
theorem one_site (h : After 1 V W) :
    Expands (Fintype.card ι) (finrank ℂ V) (finrank ℂ W) := by
  rw [← Finset.card_univ]
  apply sections
  refine ⟨h.le, fun i _ a b v hv ↦ ?_⟩
  rw [← entry_apply]
  exact h _ ((entry_supported i a b).mem_siteErrors (by simp)) v hv

/-- **Subspace ball inequality.** If the initial dimension is at least
the size of a binary ball of radius r, the error images span at least
the size of a ball of radius r + t. This includes arbitrary entangled
subspaces. Compare Harper's vertex isoperimetric theorem, in the ball
case of Theorem 9.4.3 of MIT 18.226 (2022). -/
theorem After.ball {t r : ℕ} (h : After t V W)
    (hv : hammingBallCard 2 (Fintype.card ι) r ≤ finrank ℂ V) :
    hammingBallCard 2 (Fintype.card ι) (r + t) ≤ finrank ℂ W := by
  induction t generalizing W with
  | zero => exact hv.trans (Submodule.finrank_mono h.le)
  | succ t ih =>
    let U : Space ι :=
      ⨅ E : siteErrors (fun _ : ι ↦ ZMod 2) 1, W.comap E.val.mulVecLin
    have hu : After t V U := by
      intro F hF v hv
      apply (Submodule.mem_iInf _).mpr
      intro E
      change E.val *ᵥ (F *ᵥ v) ∈ W
      rw [mulVec_mulVec]
      exact h _ (by rw [Nat.add_comm]; exact mul_mem_siteErrors E.property hF) v hv
    have hw : After 1 U W :=
      fun E hE v hv ↦ (Submodule.mem_iInf _).mp hv ⟨E, hE⟩
    exact (one_site hw).ball (ih hu)

end Reliability.Harper
