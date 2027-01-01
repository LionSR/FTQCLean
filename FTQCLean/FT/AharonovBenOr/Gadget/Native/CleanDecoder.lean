/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.ObservationCut
import FTQCLean.FT.Noise.Location.DecodedCutSpan

/-!
# The clean decoder of the native correction

Retained records of the clean correction, and the decoder of one block and of two blocks.
-/

open Matrix

/-!
## Retained records for the native clean correction half

Keep the raw extract and discarded word together. The same linear
amplitude family represents both acceptance and reserve swap. Its
reduced cross Gram is the physical report trace on arbitrary input dyads.
-/

section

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

end

/-!
## Compose the native clean decoder with addressed Fourier gates
The Fourier stages carry only a unit record, while both extraction stages
retain their original ordered raw reports and discarded words.
-/

section

open scoped Matrix BigOperators Kronecker

namespace FTQCLean.AharonovBenOr.NativeCleanStack

open CleanPhaseRange NativeEncodedCut CleanRawSyndromeInstrument
open CleanNativeReportTrace CleanReserveOutput

noncomputable section

section AddressedGate

variable {W R : Type} [Fintype W]

/-- Apply the data matrix once, leaving the full spectator untouched. -/
def gateStack (U : Matrix W W ℂ) :
    (W × R → ℂ) →ₗ[ℂ] ((W × R) × Unit → ℂ) where
  toFun u x := ∑ a : W, U x.1.1 a * u (a, x.1.2)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z u := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- Linear form of the existing addressed matrix observation. -/
def gateObserved (U : Matrix W W ℂ) :
    Matrix (W × R) (W × R) ℂ →ₗ[ℂ] Matrix (W × R) (W × R) ℂ where
  toFun := conjData U
  map_add' ρ σ := by
    funext x y
    simp only [conjData, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z ρ := by
    funext x y
    simp only [conjData, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem gateStack_observes (U : Matrix W W ℂ) (u v : W × R → ℂ) :
    crossGram (gateStack U u) (gateStack U v) = gateObserved U (dyad u v) := by
  ext x y
  change crossGram (gateStack U u) (gateStack U v) x y = conjData U (dyad u v) x y
  simp only [crossGram, Fintype.sum_unique, gateStack, LinearMap.coe_mk, AddHom.coe_mk,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, conjData, dyad]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Completeness needs only orthonormal columns, not any assumption about
the spectator or the state put into the matrix gate. -/
theorem gateStack_trace [Fintype R] [DecidableEq W] (U : Matrix W W ℂ)
    (hU : Uᴴ * U = 1) (u v : W × R → ℂ) :
    (crossGram (gateStack U u) (gateStack U v)).trace = (dyad u v).trace := by
  classical
  rw [gateStack_observes]
  change (conjData U (dyad u v)).trace = (dyad u v).trace
  rw [conjData_eq_kronecker]
  let V := U ⊗ₖ (1 : Matrix R R ℂ)
  change (V * dyad u v * Vᴴ).trace = _
  have hV : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
    simp
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, one_mul]

end AddressedGate

section Word

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p
local notation "V" => W × R
local notation "E" => (I → W) × W
local notation "Hist" => ((E × Unit) × E) × Unit

/-- Native chronological order: dit report, Fourier, phase report,
inverse Fourier. The two discarded words remain separate. -/
def wordStack (F G : Matrix W W ℂ) (checkDit : W →+ S) (checkPhase : W →+ T)
    (CD CZ : LinearCode (ZMod p) I) (qx qz : ℕ) (cx cz : ℂ) (j : I)
    (reserveDit reservePhase : W → ℂ) : (V → ℂ) →ₗ[ℂ] (V × Hist → ℂ) :=
  bindStack (bindStack (bindStack (halfStack checkDit CD qx cx j reserveDit)
    (gateStack F)) (halfStack checkPhase CZ qz cz j reservePhase)) (gateStack G)

/-- On arbitrary cross inputs, the reduced observation is the physical
linear composition, not a combination of branch-by-branch probabilities. -/
theorem wordStack_observes (F G : Matrix W W ℂ) (checkDit : W →+ S) (checkPhase : W →+ T)
    (CD CZ : LinearCode (ZMod p) I) (qx qz : ℕ) (cx cz : ℂ) (j : I)
    (reserveDit reservePhase : W → ℂ) (u v : V → ℂ) :
    crossGram (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase u)
      (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase v) =
      gateObserved G (halfObserved checkPhase CZ qz cz j reservePhase
        (gateObserved F (halfObserved checkDit CD qx cx j reserveDit (dyad u v)))) := by
  unfold wordStack
  rw [bindStack_observes _ _ _ (gateStack_observes G),
    bindStack_observes _ _ _ (fun a b => (halfObserved_dyad checkPhase CZ qz cz j
      reservePhase a b).symm),
    bindStack_observes _ _ _ (gateStack_observes F),
    ← halfObserved_dyad]

/-- Every chronological layer is complete on cross dyads, hence the whole
physical decoder preserves the input Gram before erasing records. -/
theorem wordStack_trace [Fintype R] (F G : Matrix W W ℂ)
    (hF : Fᴴ * F = 1) (hG : Gᴴ * G = 1)
    (checkDit : W →+ S) (checkPhase : W →+ T) (CD CZ : LinearCode (ZMod p) I)
    (hD : ∀ w, checkDit w = 0 ↔ w ∈ CD) (hZ : ∀ w, checkPhase w = 0 ↔ w ∈ CZ)
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (u v : V → ℂ) :
    (crossGram (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase u)
      (wordStack F G checkDit checkPhase CD CZ qx qz cx cz j reserveDit reservePhase v)).trace =
      (dyad u v).trace := by
  unfold wordStack
  rw [bindStack_trace _ _ (gateStack_trace G hG),
    bindStack_trace _ _ (halfStack_trace checkPhase CZ hZ qz order hn hall cz j reservePhase
      hvZ hcZ), bindStack_trace _ _ (gateStack_trace F hF)]
  exact halfStack_trace checkDit CD hD qx order hn hall cx j reserveDit hvD hcD u v

/-- Specializing the two matrices to the paper's weighted Fourier circuit
recovers precisely the native encoded-cut observation. -/
theorem wordStack_native [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hD : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hZ : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I)
    (reserveDit reservePhase : W → ℂ) (u v : W × (R × W) → ℂ) :
    let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
    let M := wordStack F.op F.adjoint.op checkDit checkPhase (reedSolomon α (d + 1))
      (reedSolomon α (2 * d + 1)) qx qz cx cz j reserveDit reservePhase
    crossGram (M u) (M v) = cleanWordObservation α hα hα₀ d checkDit checkPhase qx qz
      order cx cz reserveDit reservePhase (dyad u v) := by
  dsimp only
  rw [wordStack_observes]
  simp only [gateObserved]
  rw [halfObserved_eq_physical checkDit _ hD qx order hn hall cx j,
    halfObserved_eq_physical checkPhase _ hZ qz order hn hall cz j]
  rfl

/-- Completeness for the actual weighted Fourier sandwich, not separately
assumed for its forward and inverse implementations. -/
theorem wordStack_weighted_trace [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ) (checkDit : W →+ S) (checkPhase : W →+ T)
    (hD : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hZ : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (u v : V → ℂ) :
    let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
    let M := wordStack F.op F.adjoint.op checkDit checkPhase (reedSolomon α (d + 1))
      (reedSolomon α (2 * d + 1)) qx qz cx cz j reserveDit reservePhase
    (crossGram (M u) (M v)).trace = (dyad u v).trace := by
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  exact wordStack_trace F.op F.adjoint.op
    (Matrix.mem_unitaryGroup_iff'.mp F.op_mem_unitaryGroup)
    (Matrix.mem_unitaryGroup_iff'.mp F.adjoint.op_mem_unitaryGroup)
    checkDit checkPhase _ _ hD hZ qx qz order hn hall cx cz j
    reserveDit reservePhase hvD hvZ hcD hcZ u v

end Word

end

end FTQCLean.AharonovBenOr.NativeCleanStack

end

/-!
## The two-block clean decoder with both report records retained

Changing the active word is a coordinate equivalence, not a physical
gate or a new record. The output remains in the second active-word
convention of the native clean pair observation.
-/

section

open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeCleanStack

open CleanPhaseRange NativeEncodedCut CleanRawSyndromeInstrument

noncomputable section

section Reindex

variable {A B C E F : Type}

/-- Move only the input coordinates of a linear stack. -/
def pullKet (e : B ≃ A) : (A → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun u := u ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same coordinate change on both matrix legs. -/
def pullOperator (e : B ≃ A) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ x y := ρ (e x) (e y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullOperator_dyad (e : B ≃ A) (u v : A → ℂ) :
    pullOperator e (dyad u v) = dyad (pullKet e u) (pullKet e v) := rfl

theorem pullOperator_trace [Fintype A] [Fintype B] (e : B ≃ A) (ρ : Matrix A A ℂ) :
    (pullOperator e ρ).trace = ρ.trace := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Transfer to the next active register without adding an ancilla or
erasing any of the first stage's records. -/
def bindReindexed (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ)) :
    (A → ℂ) →ₗ[ℂ] (C × (E × F) → ℂ) :=
  bindStack M (N.comp (pullKet e))

theorem bindReindexed_apply (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ)) (u : A → ℂ) (x : C) (a : E) (b : F) :
    bindReindexed M e N u (x, a, b) = N (fun y => M u (e y, a)) (x, b) := rfl

theorem bindReindexed_observes [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ)) (Φ : Matrix C C ℂ →ₗ[ℂ] Matrix C C ℂ)
    (hΦ : ∀ u v, crossGram (N u) (N v) = Φ (dyad u v)) (u v : A → ℂ) :
    crossGram (bindReindexed M e N u) (bindReindexed M e N v) =
      Φ (pullOperator e (crossGram (M u) (M v))) := by
  apply bindStack_observes M (N.comp (pullKet e)) (Φ.comp (pullOperator e))
  intro a b
  exact hΦ (pullKet e a) (pullKet e b)

theorem bindReindexed_trace [Fintype B] [Fintype C] [Fintype E] [Fintype F]
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (e : C ≃ B)
    (N : (C → ℂ) →ₗ[ℂ] (C × F → ℂ))
    (hN : ∀ u v, (crossGram (N u) (N v)).trace = (dyad u v).trace) (u v : A → ℂ) :
    (crossGram (bindReindexed M e N u) (bindReindexed M e N v)).trace =
      (crossGram (M u) (M v)).trace := by
  apply bindStack_trace M (N.comp (pullKet e))
  intro a b
  change (crossGram (N (pullKet e a)) (N (pullKet e b))).trace = _
  rw [hN, ← pullOperator_dyad, pullOperator_trace]

end Reindex

/-- Raw and discarded words kept by one correction half. -/
abbrev HalfHist (I : Type) (p : ℕ) := (I → I → ZMod p) × (I → ZMod p)

/-- Raw records plus discarded words of a complete single-block decoder. -/
abbrev WordHist (I : Type) (p : ℕ) :=
  (((HalfHist I p × Unit) × HalfHist I p) × Unit)

local instance wordHistFintype {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] :
    Fintype (WordHist I p) :=
  @instFintypeProd _ _ (@instFintypeProd _ _
    (@instFintypeProd _ _ (inferInstance : Fintype (HalfHist I p)) inferInstance)
    inferInstance) inferInstance

section Pair

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p
local notation "V" => W × (R × W)
local notation "Hist" => WordHist I p

/-- The actual cut swap, preserving the middle reference index. -/
def activeSwap : V ≃ V where
  toFun := swapCut
  invFun := swapCut
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Run the same fixed clean decoder on both blocks. The output cut is in
the convention with the second block active, as in the paper-facing lemma. -/
def pairStack (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ) :
    (V → ℂ) →ₗ[ℂ] (V × (Hist × Hist) → ℂ) :=
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  let M := wordStack (R := R × W) F.op F.adjoint.op checkDit checkPhase
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) qx qz cx cz j reserveDit reservePhase
  bindReindexed M activeSwap M

/-- Linear observed channel on a single word for use between record stacks. -/
def encodedWordObserved (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ) :
    Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ :=
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  (gateObserved F.adjoint.op).comp
    ((halfObserved checkPhase (reedSolomon α (2 * d + 1)) qz cz j reservePhase).comp
      ((gateObserved F.op).comp (halfObserved checkDit (reedSolomon α (d + 1))
        qx cx j reserveDit)))

/-- Identify the linear stage on arbitrary matrices, not only on a
generator's diagonal dyad. -/
theorem encodedWordObserved_native [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (ρ : Matrix V V ℂ) :
    encodedWordObserved α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase ρ =
      cleanWordObservation α hα hα₀ d checkDit checkPhase qx qz order
        cx cz reserveDit reservePhase ρ := by
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  change conjData F.adjoint.op (halfObserved checkPhase (reedSolomon α (2 * d + 1))
    qz cz j reservePhase (conjData F.op
      (halfObserved checkDit (reedSolomon α (d + 1)) qx cx j reserveDit ρ))) = _
  rw [halfObserved_eq_physical checkDit _ hd qx order hn hall cx j,
    halfObserved_eq_physical checkPhase _ hz qz order hn hall cz j]
  rfl

/-- The chronological pair stack realizes exactly the two native
observations with the same active-word change between them. -/
theorem pairStack_native [Fintype R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (u v : V → ℂ) :
    let M := pairStack α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase
    let C := cleanWordObservation (R := R) α hα hα₀ d checkDit checkPhase qx qz
      order cx cz reserveDit reservePhase
    crossGram (M u) (M v) = C (swapCutOperator (C (dyad u v))) := by
  dsimp only
  let F := weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)
  let Φ := encodedWordObserved (R := R) α hα hα₀ d checkDit checkPhase qx qz
    cx cz j reserveDit reservePhase
  let N := wordStack (R := R × W) F.op F.adjoint.op checkDit checkPhase
    (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1))
    qx qz cx cz j reserveDit reservePhase
  let C := cleanWordObservation (R := R) α hα hα₀ d checkDit checkPhase qx qz
    order cx cz reserveDit reservePhase
  let e : V ≃ V := activeSwap
  have hobs (a b : V → ℂ) : crossGram (N a) (N b) = Φ (dyad a b) :=
    wordStack_observes F.op F.adjoint.op checkDit checkPhase _ _ qx qz cx cz j
      reserveDit reservePhase a b
  have hfirst : crossGram (N u) (N v) = C (dyad u v) :=
    wordStack_native α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall cx cz j
      reserveDit reservePhase u v
  change crossGram (bindReindexed N e N u) (bindReindexed N e N v) =
    C (pullOperator e (C (dyad u v)))
  calc
    _ = Φ (pullOperator e (crossGram (N u) (N v))) :=
      bindReindexed_observes N e N Φ hobs u v
    _ = Φ (pullOperator e (C (dyad u v))) := congrArg (fun x => Φ (pullOperator e x)) hfirst
    _ = _ := encodedWordObserved_native α hα hα₀ d checkDit checkPhase hd hz qx qz
      order hn hall cx cz j reserveDit reservePhase _

/-- Completeness for the actual pair stack holds on every cross input,
including those entangled with an arbitrary external reference. -/
theorem pairStack_trace [Fintype R] (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (u v : V → ℂ) :
    let M := pairStack α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase
    (crossGram (M u) (M v)).trace = (dyad u v).trace := by
  dsimp only
  have h := wordStack_weighted_trace (R := R × W) α hα hα₀ d checkDit checkPhase hd hz
    qx qz order hn hall cx cz j reserveDit reservePhase hvD hvZ hcD hcZ
  unfold pairStack
  dsimp only
  exact (bindReindexed_trace _ _ _ h u v).trans (h u v)

end Pair

section Coherent

open TwoBlockSumBoundary
open FTQCLean.Location.DecodedCutSpan

/-- Cross coherences of two columns in one decoded ray are fixed by their
full cross trace, even when their environment vectors are different. -/
theorem crossGram_of_common_ray {A E : Type} [Fintype A] [Fintype E]
    (ψ : A → ℂ) (hψ : (dyad ψ ψ).trace = 1) (u v : A × E → ℂ)
    (hu : u ∈ ray ψ) (hv : v ∈ ray ψ) :
    crossGram u v = (crossGram u v).trace • dyad ψ ψ := by
  obtain ⟨η, rfl⟩ := hu
  obtain ⟨θ, rfl⟩ := hv
  have h :
      crossGram (fun x => ψ x.1 * η x.2) (fun x => ψ x.1 * θ x.2) =
        (∑ e, η e * star (θ e)) • dyad ψ ψ := by
    ext x y
    change (∑ e, (ψ x * η e) * star (ψ y * θ e)) =
      (∑ e, η e * star (θ e)) * (ψ x * star (ψ y))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [star_mul]
    ring
  change crossGram (fun x => ψ x.1 * η x.2) (fun x => ψ x.1 * θ x.2) =
    (crossGram (fun x => ψ x.1 * η x.2) (fun x => ψ x.1 * θ x.2)).trace • dyad ψ ψ
  rw [h, Matrix.trace_smul, hψ, smul_eq_mul, mul_one]

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]

variable {S T : Type} [AddCommGroup S] [AddCommGroup T]

local notation "W" => I → ZMod p
local notation "V" => W × (R × W)

/-- The coordinate bijection from the first active cut to the actual
addressed SUM wires, keeping the reference as an independent index. -/
def firstCutEquiv : V ≃ (R × WordPair I p) where
  toFun x := (x.2.1, RepeatedExtraction.wordBasis.symm (x.1, fun _ => x.2.2))
  invFun x := ((RepeatedExtraction.wordBasis x.2).1,
    x.1, (RepeatedExtraction.wordBasis x.2).2 ())
  left_inv x := by simp
  right_inv x := by
    have h : (fun _ : Unit => (RepeatedExtraction.wordBasis x.2).2 ()) =
        (RepeatedExtraction.wordBasis x.2).2 := by
      funext b
      cases b
      rfl
    change (x.1, RepeatedExtraction.wordBasis.symm
      ((RepeatedExtraction.wordBasis x.2).1, fun _ => (RepeatedExtraction.wordBasis x.2).2 ())) = x
    rw [h, Prod.eta, Equiv.symm_apply_apply]

/-- Reexpress an addressed SUM output in the first active-word basis.
This acts on amplitudes before any report is observed. -/
def firstCut : (R × WordPair I p → ℂ) →ₗ[ℂ] (V → ℂ) :=
  pullKet firstCutEquiv

theorem firstCut_trace (u v : R × WordPair I p → ℂ) :
    (dyad (firstCut u) (firstCut v)).trace = (dyad u v).trace := by
  exact pullOperator_trace firstCutEquiv (dyad u v)

omit [Fintype I] [DecidableEq I] [Fact p.Prime] [Fintype R] in
theorem firstCut_dyad (u v : R × WordPair I p → ℂ) :
    dyad (firstCut u) (firstCut v) = NativeCutPauli.cutDyad u v := rfl

set_option maxHeartbeats 1000000 in
-- The addressed Pauli and two-block report types must normalize at the span interface.
omit [Fintype R] in
/-- A single native decoder puts every coherent linear combination of
admitted physical Pauli successors on the same encoded target ray. The
amplitudes of the retained records can still depend on the successor. -/
theorem pairStack_coherent_ray [Finite R] (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W))
    (A : Finset I) (hx : A.card ≤ qx) (hz' : A.card ≤ qz)
    (hxx : A.card + qx < DX) (hzz : A.card + qz < DZ)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (k : V) (hk : pairCutKet true α hα₀ d ψ k ≠ 0)
    (u : R × WordPair I p → ℂ) (hu : u ∈ pairSpan A (encodedPair α hα₀ d ψ)) :
    pairStack α hα hα₀ d checkDit checkPhase qx qz cx cz j reserveDit reservePhase
      (firstCut u) ∈ ray (pairCutKet true α hα₀ d ψ) := by
  let _ : Fintype R := Fintype.ofFinite R
  let M := pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
    cx cz j reserveDit reservePhase
  change (M.comp firstCut) u ∈ ray (pairCutKet true α hα₀ d ψ)
  let G : Set (R × WordPair I p → ℂ) :=
    {v | ∃ Q : QuditPauli p (Wire I), Q.support ⊆ region A ∧
      onPair (QuditPauli.toMatrix Q) (encodedPair α hα₀ d ψ) = v}
  change u ∈ Submodule.span ℂ G at hu
  refine maps_span_to_ray (M.comp firstCut) _ G ?_ hu
  rintro _ ⟨Q, hQ, rfl⟩
  let v := onPair (QuditPauli.toMatrix Q) (encodedPair α hα₀ d ψ)
  exact mem_ray_of_reduced (pairCutKet true α hα₀ d ψ) (M (firstCut v)) k hk 1 (by
    intro x y
    change crossGram (M (firstCut v)) (M (firstCut v)) x y =
      1 * (pairCutKet true α hα₀ d ψ x * star (pairCutKet true α hα₀ d ψ y))
    have h := pairStack_native α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall cx cz j
      reserveDit reservePhase (firstCut v) (firstCut v)
    rw [firstCut_dyad] at h
    have hQ' := NativeCutPauli.clean_pair_generator α hα hα₀ hm checkDit checkPhase hd hz
      qx qz order hn hall j cx cz reserveDit reservePhase hvD hvZ hcD hcZ hDX hDZ
      A Q hQ hx hz' hxx hzz ψ ψ
    have hfixed := h.trans hQ'
    rw [one_mul]
    exact congrFun (congrFun hfixed x) y)

/-- The full observed cross output on the ray has precisely the physical
input inner product as its coefficient. In particular this is not a
per-generator probability mixture. -/
theorem pairStack_reduced_on_ray (α : W) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : W →+ S) (checkPhase : W →+ T)
    (hd : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hz : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ k, k ∈ order)
    (cx cz : ℂ) (j : I) (reserveDit reservePhase : W → ℂ)
    (hvD : ∑ w : W, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : W, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : W, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : W, target checkPhase cz w * star (target checkPhase cz w) = 1)
    (ψ : V → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (u v : R × WordPair I p → ℂ) :
    let M := pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
      cx cz j reserveDit reservePhase
    M (firstCut u) ∈ ray ψ → M (firstCut v) ∈ ray ψ →
    crossGram (M (firstCut u)) (M (firstCut v)) = (dyad u v).trace • dyad ψ ψ := by
  intro M hu hv
  rw [crossGram_of_common_ray ψ hψ _ _ hu hv]
  dsimp only [M]
  rw [pairStack_trace α hα hα₀ d checkDit checkPhase hd hz qx qz order hn hall
    cx cz j reserveDit reservePhase hvD hvZ hcD hcZ, firstCut_trace]

end Coherent

end

end FTQCLean.AharonovBenOr.NativeCleanStack

end
