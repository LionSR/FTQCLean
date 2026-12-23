/-
Copyright (c) 2026 Sirui Lu and FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.PhysicalGoodRecovery
import QICLean.Analysis.TraceNorm.Variational

/-!
# Unconditional trace error from recovery event mass

Environment ports are traced inside each coherent branch. Different true
reports and classical fault patterns are then summed, not postselected.
A positive bad-event operator has trace norm equal to its trace.
-/

open Matrix
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr

noncomputable section

/-- The reduced matrix of one ket, with an explicit finite environment. -/
def recoveryReduced {X E : Type*} [Fintype E] (v : X → E → ℂ) : Matrix X X ℂ :=
  ∑ e, vecMulVec (fun x => v x e) (fun x => star (v x e))

@[simp]
theorem recoveryReduced_apply {X E : Type*} [Fintype E] (v : X → E → ℂ) (i j : X) :
    recoveryReduced v i j = ∑ e, v i e * star (v j e) := by
  simp [recoveryReduced, Matrix.sum_apply, vecMulVec]

theorem recoveryReduced_posSemidef {X E : Type*} [Fintype E]
    (v : X → E → ℂ) : (recoveryReduced v).PosSemidef :=
  Matrix.posSemidef_sum _ fun e _ => Matrix.posSemidef_vecMulVec_self_star (fun x => v x e)

theorem recoveryReduced_trace {X E : Type*} [Fintype X] [Fintype E] (v : X → E → ℂ) :
    (recoveryReduced v).trace = ∑ x, ∑ e, star (v x e) * v x e := by
  simp only [Matrix.trace, Matrix.diag_apply, recoveryReduced_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Summing quantum outputs for a classical event retains positivity
while retaining the off-diagonal entries inside each branch. -/
theorem recoveryEvent_posSemidef {X P : Type*}
    (a : Finset P) (F : P → Matrix X X ℂ) (hF : ∀ t ∈ a, (F t).PosSemidef) :
    (∑ t ∈ a, F t).PosSemidef :=
  Matrix.posSemidef_sum a hF

theorem recoveryTraceNorm_of_posSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) : traceNorm A = A.trace.re := by
  rw [traceNorm_eq_re_trace_abs, CFC.abs_of_nonneg A (nonneg_iff_posSemidef.mpr hA)]

/-- A trace-one ideal output plus a positive residual of mass `β` has
trace distance at most `β`, i.e. trace norm error at most `2 * β`. -/
theorem recoveryTraceNorm_of_bad {d : ℕ} (ρ B : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hB : B.PosSemidef)
    (β : ℝ) (hβ : B.trace.re = β) :
    traceNorm (((1 - (β : ℂ)) • ρ + B) - ρ) ≤ 2 * β := by
  have hn : 0 ≤ β := by
    rw [← hβ, ← recoveryTraceNorm_of_posSemidef B hB]
    exact traceNorm_nonneg _
  have hid : ((1 - (β : ℂ)) • ρ + B) - ρ = (-(β : ℂ)) • ρ + B := by
    simp only [sub_smul, one_smul, neg_smul]
    abel
  rw [hid]
  calc
    _ ≤ traceNorm ((-(β : ℂ)) • ρ) + traceNorm B := traceNorm_add_le _ _
    _ = _ := by
      rw [traceNorm_smul, recoveryTraceNorm_of_posSemidef ρ hρ,
        recoveryTraceNorm_of_posSemidef B hB, hρtr, hβ, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hn, Complex.one_re, mul_one, two_mul]

/-- Convert a certified good-event weight into a bound for the full
output. No condition is imposed on the states in the complement. -/
theorem recoveryTraceNorm_of_goodEvent {d : ℕ} {P : Type*}
    (a good : Finset P) (hg : good ⊆ a)
    (F : P → Matrix (Fin d) (Fin d) ℂ) (hF : ∀ t ∈ a, (F t).PosSemidef)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1)
    (hfull : (∑ t ∈ a, F t).trace = 1)
    (g : ℝ) (hgood : (∑ t ∈ good, F t) = (g : ℂ) • ρ) :
    traceNorm ((∑ t ∈ a, F t) - ρ) ≤ 2 * (1 - g) := by
  classical
  let B := ∑ t ∈ a \ good, F t
  have hB : B.PosSemidef :=
    recoveryEvent_posSemidef _ F fun t ht => hF t (Finset.mem_sdiff.mp ht).1
  have hs : B + ∑ t ∈ good, F t = ∑ t ∈ a, F t := Finset.sum_sdiff hg
  rw [hgood] at hs
  have hBt : B.trace.re = 1 - g := by
    have H := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A.trace.re) hs
    change (B + (g : ℂ) • ρ).trace.re = _ at H
    rw [Matrix.trace_add, Matrix.trace_smul, hfull, hρtr, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.one_re] at H
    linarith
  rw [← hs, add_comm B, show (g : ℂ) = 1 - ((1 - g : ℝ) : ℂ) by push_cast; ring]
  exact recoveryTraceNorm_of_bad ρ B hρ hρtr hB (1 - g) hBt

/-- Trace normalization controls the coefficient of an exact ideal
term even when the remaining contribution is a signed operator.
The error bound here uses its trace norm, not its trace mass. -/
theorem recoveryTraceNorm_of_signedRemainder {d : ℕ} (F ρ B : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hρtr : ρ.trace = 1) (hFtr : F.trace = 1)
    (a : ℂ) (hF : F = a • ρ + B) : traceNorm (F - ρ) ≤ 2 * traceNorm B := by
  have ht : 1 = a + B.trace := by rw [← hFtr, hF, trace_add, trace_smul, hρtr, smul_eq_mul, mul_one]
  have hc : a - 1 = -B.trace := by rw [ht]; ring
  have htrace : ‖B.trace‖ ≤ traceNorm B := by
    have H := norm_trace_conjTranspose_mul_unitary_le B (U := 1) (one_mem _)
    rw [Matrix.mul_one, trace_conjTranspose] at H
    simpa using H
  have hrepr : F - ρ = (a - 1) • ρ + B := by
    rw [hF, sub_smul, one_smul]
    abel
  rw [hrepr]
  calc
    _ ≤ traceNorm ((a - 1) • ρ) + traceNorm B := traceNorm_add_le _ _
    _ = ‖B.trace‖ + traceNorm B := by
      rw [traceNorm_smul, recoveryTraceNorm_of_posSemidef ρ hρ, hρtr, Complex.one_re,
        hc, norm_neg, mul_one]
    _ ≤ _ := by linarith

end
end FTQCLean.AharonovBenOr

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open QuantumCircuit FeedbackGate AddressedFaultSupport
open JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Record" => Raw I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance outputEnvFintype : Fintype Env := inferInstance

/-- An equivalence for gathering the three discarded workspaces while
keeping the logical word and the external reference as matrix indices. -/
def recoveryOutputOrder (R : Type) :
    (R × W) × ((Env × Env) × Env × Env) ≃ (((R × (Env × Env)) × Env) × Output I p) where
  toFun y := (((y.1.1, y.2.1), y.2.2.1), outputSplit.symm (y.1.2, y.2.2.2))
  invFun y := ((y.1.1.1, (outputSplit y.2).1), (y.1.1.2, y.1.2, (outputSplit y.2).2))
  left_inv := by
    rintro ⟨⟨r, x⟩, u, t, v⟩
    simp
  right_inv := by
    rintro ⟨⟨⟨r, u⟩, t⟩, y⟩
    simp

/-- The full logical/reference matrix produced by the actual clean
terminal pair on a particular subnormalized outcome. -/
noncomputable def recoveryOutputMatrix {R X : Type}
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) : Matrix X X ℂ :=
  let out := cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier w)
  recoveryReduced fun x y => out (recoveryOutputOrder R (i x, y))

theorem recoveryOutputMatrix_entry {R X : Type}
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) (x y : X) :
    recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ w x y =
      recoveryTraceEntry B C qX qZ sX sZ c bTX bTZ w (i x).1 (i y).1 (i x).2 (i y).2 := by
  rw [recoveryOutputMatrix, recoveryReduced_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Env) (α₂ := Env),
    recoveryTraceEntry, recoveryOutputOrder, Equiv.coe_fn_mk]

theorem recoveryOutputMatrix_posSemidef {R X : Type}
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) :
    (recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ w).PosSemidef := by
  unfold recoveryOutputMatrix
  exact recoveryReduced_posSemidef _

theorem recoveryOutputMatrix_trace {R X : Type} [Fintype R] [Fintype X]
    (i : X ≃ R × W) (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bTX bTZ : W)
    (w : (R × Env) × Output I p → ℂ) :
    (recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ w).trace = jointPair w w := by
  classical
  let out := cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier w)
  let f (z : (((R × (Env × Env)) × Env) × Output I p)) := star (out z) * out z
  rw [← cleanWeylKet_stitched_jointPair B C qX qZ sX sZ c bTX bTZ w w]
  unfold recoveryOutputMatrix
  rw [recoveryReduced_trace]
  change (∑ x : X, ∑ y : (Env × Env) × Env × Env, f (recoveryOutputOrder R (i x, y))) =
    jointPair out out
  let a := (i.prodCongr (Equiv.refl ((Env × Env) × Env × Env))).trans (recoveryOutputOrder R)
  calc
    _ = ∑ z, f (a z) := (Fintype.sum_prod_type (fun z => f (a z))).symm
    _ = ∑ z, f z := Equiv.sum_comp a f
    _ = _ := Fintype.sum_prod_type f

/-- An unconditional trace-norm guarantee for a whole normalized
stochastic draw, not merely its good branch. This still assumes complete
conditional instruments, common code support and a clean terminal pair. -/
theorem stochasticRecovery_traceNorm_le {R P K L J M : Type} {d : ℕ}
    [Fintype R] [Fintype K] [Fintype L] [Fintype J] [Fintype M]
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports} (i : Fin d ≃ R × W)
    (HX : P → K → ExtractionHistory sX p)
    (TX : P → L → TailHistory B qX sX.order waitsX)
    (HZ : P → K × L → J → ExtractionHistory sZ p)
    (TZ : P → K × L → M → TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (a good : Finset P) (hsub : good ⊆ a) (weight : P → ℝ)
    (hw : ∀ t ∈ a, 0 ≤ weight t) (hnorm : ∑ t ∈ a, weight t = 1)
    (hA : ∀ t ∈ a, ∑ k, (evalHistory (HX t k).steps)ᴴ * evalHistory (HX t k).steps = 1)
    (hT : ∀ t ∈ a, ∑ l, (evalHistory (TX t l).steps)ᴴ * evalHistory (TX t l).steps = 1)
    (hD : ∀ t ∈ a, ∀ kl, ∑ j,
      (evalHistory (HZ t kl j).steps)ᴴ * evalHistory (HZ t kl j).steps = 1)
    (hE : ∀ t ∈ a, ∀ kl, ∑ m,
      (evalHistory (TZ t kl m).steps)ᴴ * evalHistory (TZ t kl m).steps = 1)
    (hg : ∀ t ∈ good, ∀ (kl : K × L) (jm : J × M),
      (historyMasks (HX t kl.1) (TX t kl.2) (HZ t kl jm.1) (TZ t kl jm.2)).Good e z qX qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) :
    let w (t : P) (kl : K × L) (jm : J × M) (rs : Record × Record) :=
      (Real.sqrt (weight t) : ℂ) • historyOutcome (HX t kl.1) (TX t kl.2) (HZ t kl jm.1)
        (TZ t kl jm.2) c bX bZ rs (dataWeyl e z ψ)
    let F (t : P) := ∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      recoveryOutputMatrix i B C qX qZ sX sZ c bTX bTZ (w t kl jm rs)
    let ρ := vecMulVec (ψ ∘ i) (fun x => star (ψ (i x)))
    traceNorm ((∑ t ∈ a, F t) - ρ) ≤ 2 * (1 - ∑ t ∈ good, weight t) := by
  classical
  intro w F ρ
  have hρtr : ρ.trace = 1 := by
    rw [← hunit]
    change (∑ x, ψ (i x) * star (ψ (i x))) = jointPair ψ ψ
    simp_rw [mul_comm (ψ _)]
    let f (y : R × W) := star (ψ y) * ψ y
    calc
      _ = ∑ y, f y := Equiv.sum_comp i f
      _ = _ := Fintype.sum_prod_type f
  refine recoveryTraceNorm_of_goodEvent a good hsub F ?_ ρ
    (posSemidef_vecMulVec_self_star (ψ ∘ i)) hρtr ?_ _ ?_
  · intro t _
    exact posSemidef_sum _ fun kl _ => posSemidef_sum _ fun jm _ => posSemidef_sum _ fun rs _ =>
      recoveryOutputMatrix_posSemidef i B C qX qZ sX sZ c bTX bTZ (w t kl jm rs)
  · simp only [F, Matrix.trace_sum, recoveryOutputMatrix_trace]
    have H := physicalPattern_event_jointPair B C c bX bZ
      (fun t k => evalHistory (HX t k).steps) (fun t l => evalHistory (TX t l).steps)
      (fun t kl j => evalHistory (HZ t kl j).steps) (fun t kl m => evalHistory (TZ t kl m).steps)
      a weight hw hA hT hD hE (dataWeyl e z ψ) (dataWeyl e z ψ)
    rw [dataWeyl_jointPair, hunit, hnorm, Complex.ofReal_one, mul_one] at H
    exact H
  · ext x y
    simp only [F, ρ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec,
      Function.comp_apply, recoveryOutputMatrix_entry]
    exact stochasticGoodRecovery_traceEntry HX TX HZ TZ c e z bX bZ bTX bTZ
      good weight (fun t ht => hw t (hsub ht)) (fun t ht => hA t (hsub ht))
      (fun t ht => hT t (hsub ht)) (fun t ht => hD t (hsub ht)) (fun t ht => hE t (hsub ht))
      hg hB hC ψ hψ hF hunit (i x).1 (i y).1 (i x).2 (i y).2

end FTQCLean.AharonovBenOr.RecoveryFaultSets
