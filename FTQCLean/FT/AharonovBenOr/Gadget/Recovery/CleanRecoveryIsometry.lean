/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CleanKetRecovery
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Norm preservation of native clean recovery

The clean targets and reserve are supplied. Loading them into the
scheduled unitary imposes no condition on the incoming data word.
The output keeps every physical port, including reports on rejection.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

/-- Sum the quantum basis while holding two reference indices fixed. -/
def slicePair {R A : Type*} [Fintype A] (v w : R × A → ℂ) (r s : R) : ℂ :=
  ∑ a, star (v (r, a)) * w (s, a)

/-- Preserve all data inner products at fixed reference indices. -/
def PreservesSlicePair {R A B : Type*} [Fintype A] [Fintype B]
    (F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)) : Prop :=
  ∀ v w r s, slicePair (F v) (F w) r s = slicePair v w r s

theorem PreservesSlicePair.comp {R A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {F : (R × B → ℂ) →ₗ[ℂ] (R × D → ℂ)}
    {G : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)}
    (hF : PreservesSlicePair F) (hG : PreservesSlicePair G) : PreservesSlicePair (F.comp G) := by
  intro v w r s
  exact (hF (G v) (G w) r s).trans (hG v w r s)

theorem dotProduct_unitary_mulVec {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (hM : Mᴴ * M = 1) (v w : A → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

section Embed

variable {A T B : Type*} [Fintype A] [Fintype T] [Fintype B]

/-- Tensor with a supplied resource and place the result injectively
into a larger computational basis, setting all other entries to zero. -/
noncomputable def embeddedResource (f : (A × T) ↪ B) (η : T → ℂ) (v : A → ℂ) (b : B) : ℂ :=
  open Classical in
  ∑ a, ∑ t, if b = f (a, t) then η t * v a else 0

omit [Fintype B] in
theorem embeddedResource_on (f : (A × T) ↪ B) (η : T → ℂ) (v : A → ℂ) (a : A) (t : T) :
    embeddedResource f η v (f (a, t)) = η t * v a := by
  classical
  unfold embeddedResource
  simp only [f.injective.eq_iff, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

omit [Fintype B] in
theorem embeddedResource_off (f : (A × T) ↪ B) (η : T → ℂ) (v : A → ℂ) (b : B)
    (hb : b ∉ Set.range f) : embeddedResource f η v b = 0 := by
  classical
  unfold embeddedResource
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro t _
  exact ite_eq_right fun h => hb ⟨(a, t), h.symm⟩

/-- The embedded resource contributes exactly its overlap, also when
the two incoming amplitudes differ. -/
theorem embeddedResource_pair (f : (A × T) ↪ B) (η ξ : T → ℂ) (v w : A → ℂ) :
    (∑ b, star (embeddedResource f η v b) * embeddedResource f ξ w b) =
      (∑ t, star (η t) * ξ t) * ∑ a, star (v a) * w a := by
  classical
  let S : Finset B := Finset.univ.map f
  let F (b : B) := star (embeddedResource f η v b) * embeddedResource f ξ w b
  have hoff : ∀ b ∉ S, F b = 0 := by
    intro b hb
    have hr : b ∉ Set.range f := by simpa [S] using hb
    change star (embeddedResource f η v b) * embeddedResource f ξ w b = 0
    rw [embeddedResource_off f η v b hr, star_zero, zero_mul]
  change (∑ b, F b) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => hoff b hb)]
  change (∑ b ∈ Finset.univ.map f, F b) = _
  rw [Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [F, embeddedResource_on, star_mul]
  ring

end Embed

namespace RecoveryFaultSets

open FeedbackGate
open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p

noncomputable local instance cleanEnvFintype : Fintype Env := inferInstance

noncomputable local instance cleanCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- The actual load map includes the preceding complete SUM circuit
and inserts the fixed reserve and zero scratch. -/
theorem loaded_injective (visits : List (I × I)) (b : W) :
    Function.Injective (loaded visits b) := by
  intro x y h
  apply (schedulePerm (RepeatedExtraction.extractionSchedule visits)).injective
  apply (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).injective
  exact Prod.ext (congrArg readData h) (congrArg PrivateReports.readRaw h)

/-- The complete physical action on a data word and the supplied
target tuple. Off the image the amplitude is exactly zero. -/
noncomputable def cleanBasisEmbedding (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W) :
    (W × (I → C)) ↪ Output I p where
  toFun u := schedulePerm (PrivateReports.reportAndUse C q order)
    (loaded visits b (RepeatedExtraction.wordBasis.symm (u.1, fun j => (u.2 j).val)))
  inj' := by
    rintro ⟨x, t⟩ ⟨y, s⟩ h
    have h' := (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).symm.injective
      (loaded_injective visits b
        ((schedulePerm (PrivateReports.reportAndUse C q order)).injective h))
    have hdata : x = y := congrArg (fun u : W × (I → W) => u.1) h'
    have htarget : t = s := funext fun j =>
      Subtype.ext (congrArg (fun u : W × (I → W) => u.2 j) h')
    exact Prod.ext hdata htarget

theorem targetTuple_normalized (C : LinearCode (ZMod p) I) :
    ∑ _t : I → C, star (targetAmplitude C) * targetAmplitude C = 1 := by
  let n := Nat.card C
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt (Nat.card_pos (α := C)))
  have hc : (Nat.card C.toAddSubgroup : ℂ) = n := rfl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ← Nat.card_eq_fintype_card]
  rw [targetAmplitude, star_pow, ← mul_pow, syndromeAmplitude_star_mul, hc]
  rw [nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hn, one_pow]

/-- The amplitude of the actual clean recovery is the embedding of
the supplied resource. This identity includes rejected reports. -/
theorem runInput_eq_embeddedResource {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W)
    (w : R × W → ℂ) (r : R) (y : Output I p) :
    runInput C q visits order b w (r, y) =
      embeddedResource (cleanBasisEmbedding C q visits order b)
        (fun _ => targetAmplitude C) (fun x => w (r, x)) y := by
  classical
  simp only [runInput, runInputWithTail, LinearMap.coe_mk, AddHom.coe_mk,
    tailGates, eval_addressed, Qudit.permMatrix_apply, embeddedResource,
    cleanBasisEmbedding, ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  let h := y = cleanBasisEmbedding C q visits order b (x, t)
  by_cases hh : h
  · exact (ite_eq_left hh).trans (ite_eq_left hh).symm
  · exact (ite_eq_right hh).trans (ite_eq_right hh).symm

/-- The actual clean dit circuit preserves the full quantum inner
product, not merely total probability on an accepted code coset. -/
theorem runInput_preservesSlicePair {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W) :
    PreservesSlicePair (runInput (R := R) C q visits order b) := by
  intro v w r s
  simp only [slicePair, runInput_eq_embeddedResource]
  rw [embeddedResource_pair, targetTuple_normalized, one_mul]

theorem wordAction_preservesSlicePair {R : Type} (M : Matrix W W ℂ) (hM : Mᴴ * M = 1) :
    PreservesSlicePair (wordAction (R := R) M) := by
  intro v w r s
  change star (M *ᵥ fun x => v (r, x)) ⬝ᵥ (M *ᵥ fun x => w (s, x)) =
    star (fun x => v (r, x)) ⬝ᵥ fun x => w (s, x)
  exact dotProduct_unitary_mulVec M hM _ _

/-- The inverse weighted layer acts on data only. Each retained bank
is summed separately in the inner-product check. -/
theorem onData_preservesSlicePair {R : Type} (M : Matrix W W ℂ) (hM : Mᴴ * M = 1) :
    PreservesSlicePair (onData (R := R) M) := by
  classical
  intro v w r s
  unfold slicePair
  rw [← Equiv.sum_comp outputSplit.symm, ← Equiv.sum_comp outputSplit.symm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x u => star (v (r, outputSplit.symm (x, u))) * w (s, outputSplit.symm (x, u)))]
  apply Finset.sum_congr rfl
  intro u _
  have hset (x y : W) :
      setData (outputSplit.symm (x, u)) y = outputSplit.symm (y, u) := by
    funext a
    by_cases ha : a.2 = .inr 0
    · simp [setData, outputSplit, ha]
    · simp [setData, outputSplit, ha]
  have hread (x : W) : readData (outputSplit.symm (x, u)) = x :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (x, u))
  simpa only [onData, LinearMap.coe_mk, AddHom.coe_mk, hset, hread, dotProduct, Pi.star_apply]
    using dotProduct_unitary_mulVec M hM
      (fun x => v (r, outputSplit.symm (x, u))) (fun x => w (s, outputSplit.symm (x, u)))

/-- No data or reference support condition is needed for clean
normalization in the conjugated phase half. -/
theorem cleanPhaseKet_preservesSlicePair {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (b : W) :
    PreservesSlicePair (cleanPhaseKet (R := R) C q s c b) := by
  let U := weightedFourierCircuit p c
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hV := Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  exact (onData_preservesSlicePair U.adjoint.op hV).comp
    ((runInput_preservesSlicePair C q s.visits s.order b).comp
      (wordAction_preservesSlicePair U.op hU))


/-- The conjugate-first pairing on the whole reference/data ket. -/
def jointPair {R A : Type*} [Fintype R] [Fintype A] (v w : R × A → ℂ) : ℂ :=
  ∑ r : R, slicePair v w r r

theorem jointPair_of_preservesSlicePair {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    {F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)} (hF : PreservesSlicePair F)
    (v w : R × A → ℂ) :
    jointPair (F v) (F w) = jointPair v w := by
  exact Finset.sum_congr rfl fun r _ => hF v w r r

/-- Moving the first physical workspace into the reference changes
only summation order. Its coherent amplitudes remain untouched. -/
theorem keepEarlierPorts_jointPair {R : Type} [Fintype R] (v w : R × Output I p → ℂ) :
    jointPair (keepEarlierPorts v) (keepEarlierPorts w) = jointPair v w := by
  classical
  unfold jointPair
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  unfold slicePair
  rw [← Equiv.sum_comp outputSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Both actual clean halves preserve the pair of arbitrary input
amplitudes. Specializing to equal inputs gives probability
preservation without postselecting reports or narrowing the domain. -/
theorem cleanWeylKet_jointPair {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (v w : R × W → ℂ) :
    jointPair (cleanWeylKet B C qX qZ sX sZ c bX bZ v)
      (cleanWeylKet B C qX qZ sX sZ c bX bZ w) = jointPair v w := by
  simp only [cleanWeylKet, LinearMap.comp_apply,
    jointPair_of_preservesSlicePair (cleanPhaseKet_preservesSlicePair C qZ sZ c bZ),
    keepEarlierPorts_jointPair,
    jointPair_of_preservesSlicePair (runInput_preservesSlicePair B qX sX.visits sX.order bX)]

/-- Reindexing both old workspaces in the clean-terminal interface is
also a coherent isometry, not two independent replacements. -/
theorem keepBothEarlier_jointPair {R : Type} [Fintype R]
    (v w : (R × Env) × Output I p → ℂ) :
    jointPair (keepBothEarlier v) (keepBothEarlier w) = jointPair v w := by
  classical
  unfold jointPair
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  unfold slicePair
  rw [← Equiv.sum_comp outputSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The clean terminal pair preserves the cross weight of two
unnormalized input histories before any trace or acceptance test. -/
theorem cleanWeylKet_stitched_jointPair {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (v w : (R × Env) × Output I p → ℂ) :
    jointPair (cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier v))
      (cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w)) = jointPair v w := by
  rw [cleanWeylKet_jointPair, keepBothEarlier_jointPair]

/-- The full pairing of factored terminal kets splits into the
physical environment overlap and the prescribed logical overlap. -/
theorem terminalSpectator_jointPair {R S : Type} [Fintype R] [Fintype S]
    (ψ φ : R × W → ℂ) (η ξ : S × (Env × Env) → ℂ) :
    jointPair (terminalSpectatorLinear ψ η) (terminalSpectatorLinear φ ξ) =
      (∑ u : S, ∑ t : Env, ∑ v : Env, star (η (u, t, v)) * ξ (u, t, v)) *
        jointPair ψ φ := by
  classical
  let K (u : S) (t v : Env) := star (η (u, t, v)) * ξ (u, t, v)
  let L (r : R) (x : W) := star (ψ (r, x)) * φ (r, x)
  have h (r : R) (u : S) (t : Env) :
      slicePair (terminalSpectatorLinear ψ η) (terminalSpectatorLinear φ ξ)
        ((r, u), t) ((r, u), t) = ∑ x : W, ∑ v : Env, K u t v * L r x := by
    unfold slicePair
    rw [← Equiv.sum_comp outputSplit.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro v _
    have hs := (outputSplit (I := I) (p := p)).apply_symm_apply (x, v)
    change star (ψ (r, (outputSplit (outputSplit.symm (x, v))).1) *
        η (u, t, (outputSplit (outputSplit.symm (x, v))).2)) *
      (φ (r, (outputSplit (outputSplit.symm (x, v))).1) *
        ξ (u, t, (outputSplit (outputSplit.symm (x, v))).2)) = _
    rw [hs, star_mul]
    dsimp [K, L]
    ring
  unfold jointPair
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [h]
  change (∑ r : R, ∑ u : S, ∑ t : Env, ∑ x : W, ∑ v : Env, K u t v * L r x) =
    (∑ u : S, ∑ t : Env, ∑ v : Env, K u t v) * ∑ r : R, ∑ x : W, L r x
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he (u : S) : (∑ t : Env, ∑ x : W, ∑ v : Env, K u t v * L r x) =
      ∑ x : W, ∑ t : Env, ∑ v : Env, K u t v * L r x := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_mul]

/-- For a unit prescribed ket, an admitted good branch has unchanged
mass. The entire coherent sum of its paths, not separate path
probabilities, determines the environment weight. -/
theorem goodHistory_environmentMass {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W)
    (ψ : R × W → ℂ) (hψ : jointPair ψ ψ = 1)
    (w : (R × Env) × Output I p → ℂ) (η : (Env × Env) × (Env × Env) → ℂ)
    (h : cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w) = terminalSpectatorLinear ψ η) :
    (∑ u : Env × Env, ∑ t : Env, ∑ v : Env, star (η (u, t, v)) * η (u, t, v)) =
      jointPair w w := by
  have hs := cleanWeylKet_stitched_jointPair B C qX qZ sX sZ c bX bZ w w
  rw [h, terminalSpectator_jointPair, hψ, mul_one] at hs
  exact hs

/-- The conditional good operator is exactly the original operator
times the unnormalized input history weight, entry by entry. -/
theorem goodHistory_traceEntry {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W)
    (ψ : R × W → ℂ) (hψ : jointPair ψ ψ = 1)
    (w : (R × Env) × Output I p → ℂ) (η : (Env × Env) × (Env × Env) → ℂ)
    (h : cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w) = terminalSpectatorLinear ψ η)
    (r r' : R) (x x' : W) :
    let out := cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w)
    (∑ u : Env × Env, ∑ t : Env, ∑ v : Env,
      out (((r, u), t), outputSplit.symm (x, v)) *
        star (out (((r', u), t), outputSplit.symm (x', v)))) =
      jointPair w w * (ψ (r, x) * star (ψ (r', x'))) := by
  dsimp only
  rw [h, terminalSpectator_trace_cross]
  have hs := goodHistory_environmentMass B C qX qZ sX sZ c bX bZ ψ hψ w η h
  simp_rw [mul_comm (η (_, _, _))] at ⊢
  rw [hs]

/-- The coherent good-span certificate is enough for the exact
subnormalized output formula. No environment witness is an input. -/
theorem stitchedGoodSpan_traceEntry {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W)
    (D : Finset I) (hX : D.card ≤ qX) (hZ : D.card ≤ qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) (w : (R × Env) × Output I p → ℂ) (hw : w ∈ stitchedWeylSpan D ψ)
    (r r' : R) (x x' : W) :
    let out := cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w)
    (∑ u : Env × Env, ∑ t : Env, ∑ v : Env,
      out (((r, u), t), outputSplit.symm (x, v)) *
        star (out (((r', u), t), outputSplit.symm (x', v)))) =
      jointPair w w * (ψ (r, x) * star (ψ (r', x'))) := by
  obtain ⟨η, hη⟩ :=
    cleanWeylKet_stitchedGoodSpan B C qX qZ sX sZ c bX bZ D hX hZ hB hC ψ hψ hψF w hw
  exact goodHistory_traceEntry B C qX qZ sX sZ c bX bZ ψ hunit w η hη.symm r r' x x'

end RecoveryFaultSets
end FTQCLean.AharonovBenOr
