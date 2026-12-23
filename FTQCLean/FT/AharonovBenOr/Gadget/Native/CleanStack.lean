/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanNativeReportTrace

/-!
# Retained records for the native clean correction half

Keep the raw extract and discarded word together. The same linear
amplitude family represents both acceptance and reserve swap. Its
reduced cross Gram is the physical report trace on arbitrary input dyads.
-/

open Matrix
open scoped Matrix BigOperators
namespace FTQCLean.AharonovBenOr.NativeCleanStack

open CleanReserveOutput CleanNativeReportTrace CleanRawSyndromeInstrument

noncomputable section

/-- Cross dyad with independent input kets on its two legs. -/
def dyad {A : Type} (u v : A → ℂ) : Matrix A A ℂ :=
  fun x y => u x * star (v y)

/-- Keep the output record when taking amplitudes; only trace it in the Gram. -/
def crossGram {A E : Type} [Fintype E] (u v : A × E → ℂ) : Matrix A A ℂ :=
  fun x y => ∑ e, u (x, e) * star (v (y, e))

section Composition

variable {A B C E F : Type}

/-- Run a second retained-record family on each first family column.
A fixed second family cannot depend on the unknown generator. -/
def bindStack (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (N : (B → ℂ) →ₗ[ℂ] (C × F → ℂ)) :
    (A → ℂ) →ₗ[ℂ] (C × (E × F) → ℂ) where
  toFun u x := N (fun y => M u (y, x.2.1)) (x.1, x.2.2)
  map_add' u v := by
    funext x
    change N (fun y => M (u + v) (y, x.2.1)) (x.1, x.2.2) = _
    simp only [map_add, Pi.add_apply]
    have h : (fun y => M u (y, x.2.1) + M v (y, x.2.1)) =
        (fun y => M u (y, x.2.1)) + (fun y => M v (y, x.2.1)) := rfl
    rw [h, map_add, Pi.add_apply]
  map_smul' z u := by
    funext x
    change N (fun y => M (z • u) (y, x.2.1)) (x.1, x.2.2) = _
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    have h : (fun y => z • M u (y, x.2.1)) = z • (fun y => M u (y, x.2.1)) := rfl
    rw [h, map_smul, Pi.smul_apply]

theorem bindStack_apply (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (N : (B → ℂ) →ₗ[ℂ] (C × F → ℂ)) (u : A → ℂ) (x : C) (e : E) (f : F) :
    bindStack M N u (x, e, f) = N (fun y => M u (y, e)) (x, f) := rfl

/-- Composition reduces to the ordered pair of record indices. -/
theorem bindStack_crossGram [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (N : (B → ℂ) →ₗ[ℂ] (C × F → ℂ)) (u v : A → ℂ) :
    crossGram (bindStack M N u) (bindStack M N v) =
      ∑ e : E, crossGram (N (fun y => M u (y, e))) (N (fun y => M v (y, e))) := by
  ext x y
  simp only [Matrix.sum_apply, crossGram, Fintype.sum_prod_type, bindStack_apply]

/-- Erasing the joint record after composition agrees with applying the
second superoperator to the first reduced operator. The two sides are
identical on arbitrary cross inputs, not merely on basis probabilities. -/
theorem bindStack_observes [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (N : (B → ℂ) →ₗ[ℂ] (C × F → ℂ))
    (Φ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ)
    (hΦ : ∀ u v, crossGram (N u) (N v) = Φ (dyad u v)) (u v : A → ℂ) :
    crossGram (bindStack M N u) (bindStack M N v) =
      Φ (crossGram (M u) (M v)) := by
  rw [bindStack_crossGram]
  have h (e : E) := hΦ (fun y => M u (y, e)) (fun y => M v (y, e))
  simp_rw [h]
  rw [← map_sum]
  congr 1
  ext x y
  simp only [Matrix.sum_apply, crossGram, dyad]

/-- A trace-complete second stage preserves the trace of the first stack.
No equality between different histories' conditional norms is used. -/
theorem bindStack_trace [Fintype B] [Fintype C] [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (N : (B → ℂ) →ₗ[ℂ] (C × F → ℂ))
    (hN : ∀ u v, (crossGram (N u) (N v)).trace = (dyad u v).trace)
    (u v : A → ℂ) :
    (crossGram (bindStack M N u) (bindStack M N v)).trace = (crossGram (M u) (M v)).trace := by
  rw [bindStack_crossGram, Matrix.trace_sum]
  have h (e : E) := hN (fun y => M u (y, e)) (fun y => M v (y, e))
  simp_rw [h]
  change (∑ e : E, ∑ y : B, M u (y, e) * star (M v (y, e))) =
    ∑ y : B, ∑ e : E, M u (y, e) * star (M v (y, e))
  exact Finset.sum_comm

/-- The basis Gram delta of any trace-complete linear stack. This form
can be used unchanged after composing stages with different record types. -/
theorem stack_basis_complete [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (a b : A) :
    (∑ x : B, ∑ e : E, M (Pi.single a 1) (x, e) * star (M (Pi.single b 1) (x, e))) =
      if a = b then 1 else 0 := by
  change (crossGram (M (Pi.single a 1)) (M (Pi.single b 1))).trace = _
  rw [hM]
  simp [Matrix.trace, Matrix.diag, dyad, Pi.single_apply, mul_ite, eq_comm]

end Composition

variable {I R : Type} {p : ℕ} [Fact p.Prime] [Fintype I]

local notation "W" => I → ZMod p
local notation "V" => W × R
local notation "Raw" => I → W
local notation "E" => Raw × W

/-- Inverse image of the kept and discarded words under one actual report
action. The spectator reference index always comes from the kept output. -/
def preimage {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (q : ℕ) (c : ℂ)
    (j : I) (reserve : W → ℂ) (output : V × E) : ℂ × V :=
  let raw := output.2.1
  let l := correctionLeader C (raw j)
  let a := (wireAction (decide (q < hammingNorm l)) l).symm (output.1.1, output.2.2)
  (reserve a.2 * rawMultiplier check c raw a.1, (a.1, output.1.2))

/-- The linear amplitude map for the physical half after the report footprint
has been identified. No record is removed and no branch is renormalized. -/
def halfStack {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (q : ℕ) (c : ℂ)
    (j : I) (reserve : W → ℂ) : (V → ℂ) →ₗ[ℂ] (V × E → ℂ) where
  toFun u output :=
    let a := preimage check C q c j reserve output
    a.1 * u a.2
  map_add' u v := by
    funext output
    exact mul_add _ _ _
  map_smul' z u := by
    funext output
    change _ * (z * _) = z * (_ * _)
    ring

variable [DecidableEq I]

/-- The superoperator of the half, using the same ordered record index as
its linear stack. This form is composable on mixed input matrices. -/
def halfObserved {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (q : ℕ) (c : ℂ)
    (j : I) (reserve : W → ℂ) : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ where
  toFun ρ x y := ∑ e : E,
    let a := preimage check C q c j reserve (x, e)
    let b := preimage check C q c j reserve (y, e)
    a.1 * ρ a.2 b.2 * star b.1
  map_add' ρ σ := by
    funext x y
    let f (τ : Matrix V V ℂ) : ℂ := ∑ e : E,
      let a := preimage check C q c j reserve (x, e)
      let b := preimage check C q c j reserve (y, e)
      a.1 * τ a.2 b.2 * star b.1
    change f (ρ + σ) = f ρ + f σ
    simp only [f, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z ρ := by
    funext x y
    let f (τ : Matrix V V ℂ) : ℂ := ∑ e : E,
      let a := preimage check C q c j reserve (x, e)
      let b := preimage check C q c j reserve (y, e)
      a.1 * τ a.2 b.2 * star b.1
    change f (z • ρ) = z * f ρ
    simp only [f, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

/-- This is the matrix observation of the same stack, with no phase data
discarded before forming the cross dyad. -/
theorem halfObserved_dyad {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (q : ℕ) (c : ℂ)
    (j : I) (reserve : W → ℂ) (u v : V → ℂ) :
    halfObserved check C q c j reserve (dyad u v) =
      crossGram (halfStack check C q c j reserve u) (halfStack check C q c j reserve v) := by
  ext x y
  unfold halfObserved crossGram
  simp only [LinearMap.coe_mk]
  apply Finset.sum_congr rfl
  intro e _
  simp only [dyad, halfStack, LinearMap.coe_mk, AddHom.coe_mk, star_mul]
  ring

omit [DecidableEq I] in
/-- An accepted report keeps the input's reference and reads the untouched
reserve on the discarded-word coordinate. -/
theorem halfStack_accept {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (q : ℕ) (c : ℂ)
    (j : I) (reserve : W → ℂ) (u : V → ℂ) (x : V) (raw : Raw) (z : W)
    (h : hammingNorm (correctionLeader C (raw j)) ≤ q) :
    halfStack check C q c j reserve u (x, raw, z) =
      (reserve z * rawMultiplier check c raw (x.1 + correctionLeader C (raw j))) *
        u (x.1 + correctionLeader C (raw j), x.2) := by
  simp only [halfStack, preimage, LinearMap.coe_mk, AddHom.coe_mk,
    decide_eq_false (not_lt.mpr h), wireAction_inv_accept]

omit [DecidableEq I] in
/-- A rejected report keeps the reserve, but the discarded output must still
carry the full input amplitude and its dependence on the reference. -/
theorem halfStack_reject {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (q : ℕ) (c : ℂ)
    (j : I) (reserve : W → ℂ) (u : V → ℂ) (x : V) (raw : Raw) (z : W)
    (h : q < hammingNorm (correctionLeader C (raw j))) :
    halfStack check C q c j reserve u (x, raw, z) =
      (reserve x.1 * rawMultiplier check c raw z) * u (z, x.2) := by
  simp only [halfStack, preimage, LinearMap.coe_mk, AddHom.coe_mk,
    decide_eq_true h, wireAction_inv_reject]

/-- The assembled linear observation agrees with the native compiler trace
for arbitrary operators, including those from previous recovery stages. -/
theorem halfObserved_eq_physical {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ) (ρ : Matrix V V ℂ) :
    halfObserved check C q c j reserve ρ =
      ∑ raw : Raw, physicalBranch check C q order c raw reserve ρ := by
  ext x y
  simp only [Matrix.sum_apply, halfObserved, LinearMap.coe_mk,
    Fintype.sum_prod_type, native_report_trace check C hker q order hn hall c _ j]
  apply Finset.sum_congr rfl
  intro raw _
  unfold output
  apply Finset.sum_congr rfl
  intro z _
  simp only [preimage, branch, reserveDensity, star_mul]
  ring

/-- At fixed raw record, the discarded-word sum is the actual physical branch.
The identity preserves cross dyads, not just diagonal input probabilities. -/
theorem physicalBranch_crossGram {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (c : ℂ) (raw : Raw) (j : I) (reserve : W → ℂ) (u v : V → ℂ) (x y : V) :
    physicalBranch check C q order c raw reserve (dyad u v) x y =
      ∑ z : W, halfStack check C q c j reserve u (x, raw, z) *
        star (halfStack check C q c j reserve v (y, raw, z)) := by
  rw [native_report_trace check C hker q order hn hall c raw j]
  unfold output
  apply Finset.sum_congr rfl
  intro z _
  simp only [reserveDensity, branch, dyad, halfStack, LinearMap.coe_mk,
    AddHom.coe_mk, preimage, star_mul]
  ring

/-- Collect the entire raw and discarded-word family into one cross Gram. -/
theorem sum_physicalBranch_crossGram {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ) (u v : V → ℂ) :
    (∑ raw : Raw, physicalBranch check C q order c raw reserve (dyad u v)) =
      crossGram (halfStack check C q c j reserve u) (halfStack check C q c j reserve v) := by
  ext x y
  simp only [Matrix.sum_apply, crossGram, Fintype.sum_prod_type,
    physicalBranch_crossGram check C hker q order hn hall c _ j]

/-- Completeness holds on *cross* inputs. Hence the stacked family
preserves the full inner product, including for different basis columns. -/
theorem halfStack_trace [Fintype R] {S : Type} [AddCommGroup S]
    (check : W →+ S) (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hv : ∑ w : W, reserve w * star (reserve w) = 1)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    (u v : V → ℂ) :
    (crossGram (halfStack check C q c j reserve u) (halfStack check C q c j reserve v)).trace =
      (dyad u v).trace := by
  rw [← sum_physicalBranch_crossGram check C hker q order hn hall c j]
  simp only [Matrix.trace_sum]
  exact sum_physicalBranch_trace check C hker q order hn hall c j reserve hv hc (dyad u v)

/-- Kronecker-delta Gram for the actual half, summing every output and record. -/
theorem halfStack_basis_complete [Fintype R] [DecidableEq R]
    {S : Type} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C)
    (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (c : ℂ) (j : I) (reserve : W → ℂ)
    (hv : ∑ w : W, reserve w * star (reserve w) = 1)
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    (a b : V) :
    (∑ x : V, ∑ e : E, halfStack check C q c j reserve (Pi.single a 1) (x, e) *
      star (halfStack check C q c j reserve (Pi.single b 1) (x, e))) =
      if a = b then 1 else 0 := by
  exact stack_basis_complete _ (halfStack_trace check C hker q order hn hall c j reserve hv hc) a b

end

end FTQCLean.AharonovBenOr.NativeCleanStack
