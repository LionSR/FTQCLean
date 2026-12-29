/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.BornSample
import FTQCLean.Machine.Transport.Trajectory

/-!
# Adaptive instruments on physical atoms

Choose a legal operation, draw its independent movement flags, and
apply any complete quantum instrument obeying that contact and break
pattern. Both the flags and the full Kraus index may control every
subsequent action. The tree ends by choosing the data carriers and
resolving discard in the computational basis. The input amplitude
matrix may have any untouched reference register.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

/-- A finite tree of physical instruments. Classical side information
is free. The next operation must be chosen before its flags are drawn. -/
inductive InstrumentTree (A Ω : Type) : Type 1 where
  | stop (out : Ω)
  | act (o : Op A) (M : (A → F2) → KrausFamily (A → F2) (A → F2))
      (next : ∀ j, (M j).Index → InstrumentTree A Ω)

namespace InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ}

/-- The quantum part is specified by matrices. The matching, movement
limit and contact validity come from the checked machine. A one-bit
charge allows CZ layers. A two-bit charge allows arbitrary pair gates. -/
inductive Valid (params : Params) (r u : ℕ) (H : ℕ → ℕ) :
    Conf A → InstrumentTree A Ω → Prop where
  | stop (c : Conf A) (ω : Ω) : Valid params r u H c (.stop ω)
  | act {c : Conf A} {o : Op A} {M : (A → F2) → KrausFamily (A → F2) (A → F2)}
      {next : ∀ j, (M j).Index → InstrumentTree A Ω}
      (hv : (Machine params A).valid c o = true) (hm : MoveLimit u H c o)
      (ht : ∀ j, (M j).IsTP)
      (hs : ∀ j i ψ, Intervention r o j ψ ((M j).op i *ᵥ ψ))
      (tail : ∀ j i, Valid params r u H ((Machine params A).next c o) (next j i)) :
      Valid params r u H c (.act o M next)

/-- A resolved leaf. The matrix retains all columns of the reference.
The mask probabilities are accounted for separately. -/
structure Result (f : Ω → δ ↪ A) (I : Type) where
  out : Ω
  bits : Outside (f out)
  amplitude : Matrix (δ → F2) I ℂ

/-- Sum an unnormalized test over all leaves. Setting the test to
squared Frobenius norm gives the total Born mass. -/
noncomputable def integrate (κ : SiteLaw A) (params : Params) (f : Ω → δ ↪ A)
    (T : Result f I → ℝ) :
    InstrumentTree A Ω → Conf A → Matrix (A → F2) I ℂ → ℝ
  | .stop ω, _, X =>
    ∑ a : Outside (f ω), T ⟨ω, a, (outsideReadout (f ω)).op a * X⟩
  | .act o M next, c, X =>
    ∑ j, κ.masks c o j * ∑ i,
      integrate κ params f T (next j i) ((Machine params A).next c o) ((M j).op i * X)

/-- Complete execution paths with the actual terminal output. -/
inductive Branch (K : κ.Split ν params) (f : Ω → δ ↪ A) :
    InstrumentTree A Ω → Conf A → Matrix (A → F2) I ℂ → Result f I →
      List (Op A) → List (MaskedLayer A) → Prop where
  | stop (c : Conf A) (X : Matrix (A → F2) I ℂ) (ω : Ω) (a : Outside (f ω)) :
      Branch K f (.stop ω) c X ⟨ω, a, (outsideReadout (f ω)).op a * X⟩ [] []
  | act {c : Conf A} {X : Matrix (A → F2) I ℂ} {o : Op A}
      {M : (A → F2) → KrausFamily (A → F2) (A → F2)}
      {next : ∀ j, (M j).Index → InstrumentTree A Ω}
      {y : Result f I} {σ : List (Op A)} {R : List (MaskedLayer A)}
      (j : A → F2) (i : (M j).Index)
      (tail : Branch K f (next j i) ((Machine params A).next c o) ((M j).op i * X) y σ R) :
      Branch K f (.act o M next) c X y (o :: σ) (K.layer c o j :: R)

omit [DecidableEq δ] in
/-- Pure trajectories for every column, sharing one contact history,
even though the amplitude matrix may be highly entangled. -/
theorem Branch.column {y : Result f I} {σ : List (Op A)} {R : List (MaskedLayer A)}
    (h : Branch K f p c X y σ R) (hv : Valid params r u H c p) (x : I) :
    ∃ φ, Trajectory r (X.col x) σ R φ ∧
      postselect (f y.out) (pad (f y.out) y.bits) φ = y.amplitude.col x := by
  induction h with
  | stop c X ω a => exact ⟨_, .done _, (outsideReadout_col (f ω) a X x).symm⟩
  | @act c X o M next y σ R j i _ ih =>
    cases hv with
    | act _ _ _ hs tail =>
      obtain ⟨φ, ht, he⟩ := ih (tail j i)
      rw [col_mul_eq_mulVec_col] at ht
      exact ⟨φ, .step (by rw [K.mask_eq]; exact hs j i _) ht, he⟩

variable [Fintype I]

/-- **Normalization of the entire adaptive instrument**, including
unbounded classical control and location-dependent final discard. -/
theorem Valid.total (hv : Valid params r u H c p) (κ : SiteLaw A) (f : Ω → δ ↪ A)
    (X : Matrix (A → F2) I ℂ) :
    integrate κ params f (fun y => ‖y.amplitude‖ ^ 2) p c X = ‖X‖ ^ 2 := by
  induction hv generalizing X with
  | stop c ω => exact (outsideReadout_tp (f ω)).sum_frobenius_sq_mul X
  | @act c o M next _ _ ht _ _ ih =>
    rw [integrate]
    simp only [ih, fun j => (ht j).sum_frobenius_sq_mul X]
    rw [← Finset.sum_mul, SiteLaw.masks, KrausFamily.sum_phaseLaw, one_mul]

end InstrumentTree

end AtomArray.Transport.PhaseNoise
