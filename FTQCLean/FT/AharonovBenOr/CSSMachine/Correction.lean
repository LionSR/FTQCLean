/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Library
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Simulation
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Error correction in both bases

`Corrects P a U V` says that the program `P`, run without faults, sends every error on at most `a`
columns of `U` to a multiple of `V`. This is the part of error correction which the relation `Moves`
does not contain.

`recovery C` corrects shifts with the linear code `C`, applies Fourier transforms, corrects shifts
again and transforms back. It corrects any encoder `E` whose columns are supported on `C` and which
is carried to an encoder of the same kind by the Fourier transforms.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open Network ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J K X Y X' Y' Z : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
  {G : Alphabet (fieldPorts p)} {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {N : Layout (fieldPorts p) Z} {L' : Layout (fieldPorts p) X'} {M' : Layout (fieldPorts p) Y'}

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- If `A` sends the matrices of `S` into `D`, it sends their combinations into `D`. -/
theorem mul_span {A : Matrix (I → Y) (I → X) ℂ} {S : Set (Matrix (I → X) J ℂ)}
    {D : Submodule ℂ (Matrix (I → Y) J ℂ)} (h : ∀ B ∈ S, A * B ∈ D) {T : Matrix (I → X) J ℂ}
    (hT : T ∈ Submodule.span ℂ S) : A * T ∈ D :=
  (Submodule.span_le (p := D.comap (mulLeftLinearMap J ℂ A))).mpr h hT

/-- Without faults, `P` sends every error on at most `a` columns of `U` to a multiple of `V`. -/
def Corrects (P : Program G (L.many I) (M.many I)) (a : ℕ)
    (U : Matrix (I → X) J ℂ) (V : Matrix (I → Y) J ℂ) : Prop :=
  ∀ ⦃A⦄, P.act 0 A → ∀ s : Finset I, s.card ≤ a → ∀ T ∈ Window s U, ∃ z : ℂ, A * T = z • V

omit [DecidableEq Z] [Fintype Z] in
theorem Corrects.seq {P : Program G (L.many I) (M.many I)} {R : Program G (M.many I) (N.many I)}
    {a : ℕ} {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {W : Matrix (I → Z) J ℂ}
    (h : Moves P a U V) (g : Corrects R a V W) : Corrects (P.seq R) a U W := by
  intro A hA s hs T hT
  obtain ⟨B, D, hB, hD, rfl⟩ := Program.seq_clean hA
  obtain ⟨t, ht, hm⟩ := h (Nat.zero_le _) hB
  have hT' := hm T hs hT
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero ht), empty_union] at hT'
  obtain ⟨z, hz⟩ := g hD s hs _ hT'
  exact ⟨z, by rw [Matrix.mul_assoc, hz]⟩

theorem Corrects.then {P : Program G (L.many I) (M.many I)} {R : Program G (M.many I) (N.many I)}
    {a k : ℕ} {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} {W : Matrix (I → Z) J ℂ}
    (h : Corrects P a U V) (g : Moves R k V W) : Corrects (P.seq R) a U W := by
  intro A hA s hs T hT
  obtain ⟨B, D, hB, hD, rfl⟩ := Program.seq_clean hA
  obtain ⟨y, hy⟩ := h hB s hs T hT
  obtain ⟨z, hz⟩ := g.line hD
  exact ⟨y * z, by rw [Matrix.mul_assoc, hy, Matrix.mul_smul, hz, smul_smul]⟩

omit [DecidableEq Y] [Fintype Y] in
theorem Corrects.pre [Fintype J] {P : Program G (L.many I) (M.many I)} {a : ℕ}
    {U : Matrix (I → X) J ℂ} {V : Matrix (I → Y) J ℂ} (h : Corrects P a U V) (W : Matrix J K ℂ) :
    Corrects P a (U * W) (V * W) := by
  intro A hA s hs T hT
  suffices A * T ∈ Submodule.span ℂ {V * W} from
    (Submodule.mem_span_singleton.mp this).imp fun _ => Eq.symm
  refine mul_span ?_ hT
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨z, hz⟩ := h hA s hs _ (Submodule.subset_span ⟨D, hD, rfl⟩)
  rw [← Matrix.mul_assoc (piKronecker D), ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

omit [DecidableEq X'] [DecidableEq Y'] [Fintype X'] [Fintype Y'] in
theorem Corrects.parallel {P : Program (polynomialAlphabet p) (L.many I) (L'.many I)}
    {R : Program (polynomialAlphabet p) (M.many I) (M'.many I)} {a : ℕ}
    {U : Matrix (I → X) J ℂ} {U' : Matrix (I → X') J ℂ}
    {V : Matrix (I → Y) K ℂ} {V' : Matrix (I → Y') K ℂ}
    (h : Corrects P a U U') (g : Corrects R a V V') (ht : P.time = R.time) :
    Corrects (inParallel P R ht) a (paired U V) (paired U' V') := by
  intro A hA s hs T hT
  obtain ⟨F, hF, rfl⟩ := Program.route_act hA
  obtain ⟨m, n, B, D, hmn, hB, hD, rfl⟩ := Program.par_act hF
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hmn
  suffices T ∈ (Submodule.span ℂ {paired U' V'}).comap
      (mulLeftLinearMap (J × K) ℂ (together B D)) from
    (Submodule.mem_span_singleton.mp this).imp fun _ => Eq.symm
  refine paired_induction hT _ fun M hM N hN => ?_
  obtain ⟨y, hy⟩ := h hB s hs M hM
  obtain ⟨z, hz⟩ := g hD s hs N hN
  refine Submodule.mem_span_singleton.mpr ⟨y * z, ?_⟩
  change _ = together B D * paired M N
  rw [paired_mul, hy, hz]
  ext x j
  exact mul_mul_mul_comm _ _ _ _

/-! ### Errors as shifts and phases -/

/-- An error on the columns `s` is a combination of phases followed by shifts on these columns. -/
theorem window_pauli {s : Finset I} {U T : Matrix (I → ZMod p) J ℂ} (h : T ∈ Window s U) :
    T ∈ Submodule.span ℂ {A | ∃ e z : I → ZMod p, (∀ i ∉ s, e i = 0) ∧ (∀ i ∉ s, z i = 0) ∧
      A = translated e (syndromePhaseError p z * U)} := by
  refine (Submodule.span_le (p := Submodule.span ℂ _)).mpr ?_ h
  rintro _ ⟨D, hD, rfl⟩
  have hs : piKronecker D ∈ Subalgebra.toSubmodule
      (ManyBody.supportedOperators (fun _ : I => ZMod p) s).toSubalgebra :=
    product_support (Q := fieldPorts p) (S := positionsOf I) (s := s) (R := D) hD
  rw [← GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p)] at hs
  refine (Submodule.span_le (p := (Submodule.span ℂ _).comap
    (mulRightLinearMap (I → ZMod p) ℂ U))).mpr ?_ hs
  rintro _ ⟨P, hP, rfl⟩
  have hs' {i : I} (hi : i ∉ s) : P.x i = 0 ∧ P.z i = 0 := by
    simpa [GenPauli.mem_support] using fun h => hi (hP h)
  have he : QuditPauli.toMatrix P * U =
      QuditPauli.phaseChar p P.phase • translated P.x (syndromePhaseError p P.z * U) := by
    ext x j
    refine (RecoveryLaneFault.pauli_mulVec P (fun y => U y j) x).trans ?_
    rw [Matrix.smul_apply, translated, Matrix.of_apply, syndromePhaseError, Matrix.diagonal_mul,
      dotProduct, AddChar.map_sum_eq_prod, smul_eq_mul, mul_assoc]
  change QuditPauli.toMatrix P * U ∈ Submodule.span ℂ _
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, fun i hi => (hs' hi).1, fun i hi => (hs' hi).2, rfl⟩)

/-- An operator supported on the columns `s` sends `U` into the window of these columns. -/
theorem support_window {s : Finset I} {A : Matrix (I → X) (I → X) ℂ}
    (h : ManyBody.IsSupportedOn (X := fun _ : I => X) A s) (U : Matrix (I → X) J ℂ) :
    A * U ∈ Window s U := by
  change A ∈ Subalgebra.toSubmodule
    (ManyBody.supportedOperators (fun _ : I => X) s).toSubalgebra at h
  rw [ManyBody.supportedOperators_toSubmodule_eq_span] at h
  refine (Submodule.span_le (p := (Window s U).comap (mulRightLinearMap (I → X) ℂ U))).mpr ?_ h
  rintro _ ⟨B, hB, rfl⟩
  exact Submodule.subset_span ⟨B, hB, rfl⟩

/-! ### Recovery -/

variable [Nonempty I]

/-- Correct shifts, exchange the bases, correct shifts, and exchange the bases back. -/
def recovery (C : LinearCode (ZMod p) I) :
    Program (polynomialAlphabet p) ((cell p).many I) ((cell p).many I) :=
  (((ditPass C).seq (spin fun _ => 1)).seq (ditPass C)).seq (spin fun _ => -1)

variable {C : LinearCode (ZMod p) I} [Fintype J] {E : Matrix (I → ZMod p) J ℂ} {W : Matrix J J ℂ}

/-- `recovery C` corrects `a` shifts and `a` phases and tolerates `b ≤ 1` faults if the distance of
`C` is at least `2 (a + b) + 1`. -/
theorem recovery_disturbed (hE : SupportedRows C E)
    (hW : (weightedFourierCircuit p fun _ : I => 1).op * E = E * W) {a b : ℕ} (hb : b ≤ 1)
    (hd : ((2 * (a + b) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))
    {e z : I → ZMod p} (he : hammingNorm e ≤ a) (hz : hammingNorm z ≤ a) :
    Moves (recovery C) b (translated e (syndromePhaseError p z * E)) E := by
  have h₁ : SupportedRows C (syndromePhaseError p z * E) := fun x hx j => by
    rw [syndromePhaseError, Matrix.diagonal_mul, hE x hx, mul_zero]
  have h₂ : SupportedRows C (E * W) := fun x hx j =>
    sum_eq_zero fun i _ => mul_eq_zero_of_left (hE x hx i) _
  have h₃ := spin_moves (k := b) (fun _ => 1) (syndromePhaseError p z * E)
  rw [← Matrix.mul_assoc, weightedFourierCircuit_phaseError, Matrix.mul_assoc,
    forward_translate, hW] at h₃
  have h₄ := unspin_moves (k := b) (fun _ => 1) (E * W)
  rw [← hW, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp
    (weightedFourierCircuit p fun _ => 1).op_mem_unitaryGroup, Matrix.one_mul] at h₄
  exact (((dit_moves h₁ he hb hd).seq h₃).seq (dit_moves h₂
    (by rwa [hammingNorm_weightedFourierPhaseShift]) hb hd)).seq (hW ▸ h₄)

theorem recovery_moves (hE : SupportedRows C E)
    (hW : (weightedFourierCircuit p fun _ : I => 1).op * E = E * W)
    (hd : 3 ≤ ClassicalCode.minDist (C : Set (I → ZMod p))) :
    Moves (recovery C) 1 E E := by
  have h := recovery_disturbed hE hW (a := 0) le_rfl hd (e := 0) (z := 0) (by simp) (by simp)
  rwa [show translated 0 (syndromePhaseError p 0 * E) = E by
    ext x j; simp [translated, syndromePhaseError]] at h

theorem recovery_corrects (hE : SupportedRows C E)
    (hW : (weightedFourierCircuit p fun _ : I => 1).op * E = E * W) {a : ℕ}
    (hd : ((2 * a + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p))) :
    Corrects (recovery C) a E E := by
  intro A hA s hs T hT
  suffices A * T ∈ Submodule.span ℂ {E} from
    (Submodule.mem_span_singleton.mp this).imp fun _ => Eq.symm
  refine mul_span ?_ (window_pauli hT)
  rintro _ ⟨e, z, he, hz, rfl⟩
  have hn {x : I → ZMod p} (hx : ∀ i ∉ s, x i = 0) : hammingNorm x ≤ a :=
    (card_le_card (s := univ.filter (x · ≠ 0)) fun i hi =>
      by_contra fun h => (mem_filter.mp hi).2 (hx i h)).trans hs
  exact Submodule.mem_span_singleton.mpr
    (((recovery_disturbed hE hW (Nat.zero_le 1) hd (hn he) (hn hz)).line hA).imp fun _ => Eq.symm)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
