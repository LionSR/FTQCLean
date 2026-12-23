/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanStack
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.TwoBlockSumBoundary
import FTQCLean.FT.Location.PhysicalRecordWitness

/-!
# From retained native amplitudes to signed record blocks

The decoder is a fixed linear map on Hermitian matrices. Its environment
is summed, as are the prefixes' classical histories. The contractivity
proof applies to arbitrary signed input blocks, not just clean kets.
-/

open Matrix Finset
open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.NativeSUMSignedCut

open NativeCleanStack HermitianRecordChronology RecordChronology

noncomputable section

variable {m n : ℕ} {E H : Type}

/-- Extract the physical Kraus matrix for one environment label from
the retained-amplitude decoder. -/
def decoderColumn (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ)) (e : E) :
    Matrix (Fin n) (Fin m) ℂ :=
  fun i j => M (Pi.single j 1) (i, e)

theorem decoderColumn_action (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (e : E) (u : Fin m → ℂ) (i : Fin n) :
    (decoderColumn M e *ᵥ u) i = M u (i, e) := by
  have hu : (∑ j : Fin m, u j • Pi.single j (1 : ℂ)) = u := by
    ext j
    simp [Pi.single_apply, mul_ite]
  conv_rhs => rw [← hu]
  simp [Matrix.mulVec, dotProduct, decoderColumn, map_sum, map_smul, mul_comm]

variable [Fintype E]

/-- Trace preservation of cross dyads implies completeness on the whole
physical register. The two basis vectors test each entry of the Gram. -/
theorem decoderColumn_complete (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace) :
    ∑ e, (decoderColumn M e)ᴴ * decoderColumn M e = 1 := by
  ext i j
  have h := hM (Pi.single j 1) (Pi.single i 1)
  simp only [Matrix.trace, Matrix.diag, crossGram, dyad] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, decoderColumn]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (star _)]
  rw [h]
  by_cases hij : i = j
  · subst j
    simp [Pi.single_apply]
  · simp [Pi.single_apply, hij, mul_ite]

theorem sandwich_dyad (K : Matrix (Fin n) (Fin m) ℂ) (u v : Fin m → ℂ) :
    K * dyad u v * Kᴴ = dyad (K *ᵥ u) (K *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dyad, Matrix.mulVec, dotProduct,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A physical pure input block is Hermitian without normalizing its ket. -/
def pureBlock (u : Fin m → ℂ) : Hermitian m :=
  ⟨dyad u u, by ext i j; simp [dyad, star_mul]⟩


/-- The chronological matrix operation and retained-amplitude transition
agree on a pure history block, even when that block has zero weight. -/
theorem sandwich_pureBlock (K : Matrix (Fin n) (Fin m) ℂ) (u : Fin m → ℂ) :
    sandwich K (pureBlock u) = pureBlock (K *ᵥ u) :=
  Subtype.ext (sandwich_dyad K u u)

section Routing

variable {J O : Type} [Fintype H] [Fintype O] [DecidableEq H] [DecidableEq O]

/-- With an injective routing of history/outcome pairs, there is no
mixture within a record. In particular this applies to the full raw
history of a feed-forward step before any later label coarsening. -/
theorem routedStep_full_history
    (K : H → O → Matrix (Fin n) (Fin m) ℂ) (u : H → Fin m → ℂ)
    (h : H) (o : O) :
    routedStep K Prod.mk (fun i => pureBlock (u i)) (h, o) =
      pureBlock (K h o *ᵥ u h) := by
  classical
  rw [routedStep, stream_apply]
  simp only [routedColumn_apply, Prod.mk.injEq, Finset.sum_filter]
  simp [ite_and, sandwich_pureBlock, eq_comm]

/-- Choose the second operation on the actual first record. Keeping both
outcomes gives the pure history leaf of the composed instrument. -/
theorem routedStep_two_full_histories [Fintype J] [DecidableEq J]
    {q : ℕ} (K : H → O → Matrix (Fin n) (Fin m) ℂ)
    (L : H × O → J → Matrix (Fin q) (Fin n) ℂ) (u : H → Fin m → ℂ)
    (h : H) (o : O) (j : J) :
    routedStep L Prod.mk (routedStep K Prod.mk (fun i => pureBlock (u i))) ((h, o), j) =
      pureBlock ((L (h, o) j * K h o) *ᵥ u h) := by
  rw [show routedStep K Prod.mk (fun i => pureBlock (u i)) =
      fun v => pureBlock (K v.1 v.2 *ᵥ u v.1) from
    funext fun ⟨a, b⟩ => routedStep_full_history K u a b]
  rw [routedStep_full_history, Matrix.mulVec_mulVec]

end Routing

/-- One fixed observation discards both the physical history and the
decoder environment, keeping the full requested output matrix. -/
def decodeRecord [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ)) :
    (H → Hermitian m) →ₗ[ℝ] Hermitian n :=
  ∑ h : H, (∑ e, sandwich (decoderColumn M e)).comp (LinearMap.proj h)

theorem decodeRecord_apply [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (y : H → Hermitian m) :
    decodeRecord M y = ∑ h, ∑ e, sandwich (decoderColumn M e) (y h) := by
  simp [decodeRecord, LinearMap.sum_apply]

theorem decodeRecord_contracts [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (y : H → Hermitian m) :
    (traceGauge n).size (decodeRecord M y) ≤
      (Gauge.record fun _ : H => traceGauge m).size y := by
  rw [decodeRecord_apply]
  exact ((traceGauge n).sum_le _ _).trans (Finset.sum_le_sum fun h _ =>
    ((traceGauge n).sum_le _ _).trans
      (complete_column_le _ (decoderColumn_complete M hM) (y h)))

theorem decodeRecord_pure [Fintype H] (M : (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (u : H → Fin m → ℂ) :
    (decodeRecord M (fun h => pureBlock (u h))).val =
      ∑ h, crossGram (M (u h)) (M (u h)) := by
  rw [decodeRecord_apply]
  change (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)).subtype (∑ h, ∑ e,
    sandwich (decoderColumn M e) (pureBlock (u h))) = _
  simp only [map_sum]
  ext i j
  simp only [AddSubgroup.subtype_apply, Matrix.sum_apply, sandwich_val, pureBlock,
    sandwich_dyad, dyad, crossGram, decoderColumn_action]

section Reindex

variable {A B : Type}

/-- Use arbitrary native coordinate types without changing the physical
cut, nor introducing a permutation of the environment labels. -/
def reindexDecoder (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin n × E → ℂ) where
  toFun u x := M (u ∘ a.symm) (b x.1, x.2)
  map_add' u v := by
    ext x
    change M ((u ∘ a.symm) + (v ∘ a.symm)) (b x.1, x.2) = _
    rw [map_add]
    rfl
  map_smul' c u := by
    ext x
    change M (c • (u ∘ a.symm)) (b x.1, x.2) = _
    rw [map_smul]
    rfl

theorem reindexDecoder_trace [Fintype A] [Fintype B] (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (u v : Fin m → ℂ) :
    (crossGram (reindexDecoder a b M u) (reindexDecoder a b M v)).trace =
      (dyad u v).trace := by
  change (∑ i, crossGram (M (u ∘ a.symm)) (M (v ∘ a.symm)) (b i) (b i)) = _
  rw [b.sum_comp (fun i => crossGram (M (u ∘ a.symm)) (M (v ∘ a.symm)) i i)]
  change (crossGram (M (u ∘ a.symm)) (M (v ∘ a.symm))).trace = _
  rw [hM]
  exact a.symm.sum_comp (fun i => dyad u v i i)

theorem reindexDecoder_crossGram (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ)) (u v : A → ℂ) :
    crossGram (reindexDecoder a b M (u ∘ a)) (reindexDecoder a b M (v ∘ a)) =
      (crossGram (M u) (M v)).submatrix b b := by
  have hu : (u ∘ a) ∘ a.symm = u := by ext i; simp
  have hv : (v ∘ a) ∘ a.symm = v := by ext i; simp
  ext i j
  simp only [crossGram, Matrix.submatrix_apply,
    reindexDecoder, LinearMap.coe_mk, AddHom.coe_mk, hu, hv]

/-- Native pure-history equalities have exactly the observable type
needed for signed hybrid cancellation. No history bijection is required. -/
theorem decodeRecord_eq_of_native {J : Type} [Fintype H] [Fintype J]
    (a : Fin m ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (u : H → A → ℂ) (v : J → A → ℂ)
    (h : (∑ i, crossGram (M (u i)) (M (u i))) =
      ∑ j, crossGram (M (v j)) (M (v j))) :
    decodeRecord (reindexDecoder a b M) (fun i => pureBlock (u i ∘ a)) =
      decodeRecord (reindexDecoder a b M) (fun j => pureBlock (v j ∘ a)) := by
  apply Subtype.ext
  rw [decodeRecord_pure, decodeRecord_pure]
  ext i j
  simpa only [reindexDecoder_crossGram, Matrix.sum_apply, Matrix.submatrix_apply]
    using congrArg (fun K : Matrix B B ℂ => K (b i) (b j)) h

end Reindex


section NativeReference

open TwoBlockSumBoundary KrausRecordTraceNorm

variable {I R : Type} {p : ℕ}
  [Fintype I] [DecidableEq I] [Fact p.Prime] [Finite R] [DecidableEq R]

local notation "W" => WordPair I p

/-- Coordinate choice is not a physical permutation: the chronological
matrix acts exactly on the native pair slice with the reference fixed. -/
theorem referenced_pair_action (a : Fin m ≃ R × W) (b : Fin n ≃ R × W)
    (K : Matrix W W ℂ) (u : R × W → ℂ) :
    referenced a b K *ᵥ (u ∘ a) = onPair K u ∘ b := by
  let _ := Fintype.ofFinite R
  funext i
  change (∑ j, referenced a b K i j * u (a j)) =
    (∑ w : W, K (b i).2 w * u ((b i).1, w))
  simp only [referenced_apply]
  rw [a.sum_comp (fun x => (if (b i).1 = x.1 then K (b i).2 x.2 else 0) * u x),
    Fintype.sum_prod_type]
  simp [ite_mul]

/-- Two physically referenced native operations keep exactly the two
history labels. The amplitude of their chronological leaf is the
slicewise action of the second matrix times the first, without acting
on the shared reference. -/
theorem routedStep_native_pair_prefix {O J : Type}
    [Fintype H] [Fintype O] [Fintype J] [DecidableEq H] [DecidableEq O] [DecidableEq J]
    {q : ℕ} (a : Fin m ≃ R × W) (b : Fin n ≃ R × W) (c : Fin q ≃ R × W)
    (K : H → O → Matrix W W ℂ) (L : H × O → J → Matrix W W ℂ)
    (u : H → R × W → ℂ) (h : H) (o : O) (j : J) :
    routedStep (fun v f => referenced b c (L v f)) Prod.mk
      (routedStep (fun v f => referenced a b (K v f)) Prod.mk
        (fun i => pureBlock (u i ∘ a))) ((h, o), j) =
      pureBlock (onPair (L (h, o) j * K h o) (u h) ∘ c) := by
  rw [routedStep_two_full_histories, ← Matrix.mulVec_mulVec, referenced_pair_action,
    referenced_pair_action, onPair_mul]

end NativeReference

section Schedule

open SignedExpansion

variable {k : ℕ} {Record : ℕ → Type} {d : ℕ → ℕ}
  [∀ i, Fintype (Record i)] [∀ i, DecidableEq (Record i)]
  {Raw : Fin k → Type} [∀ i, Fintype (Raw i)]

variable (route : ∀ i : Fin k, Record i.val → Raw i → Record (i.val + 1))

/-- A complete amplitude decoder supplies the contractivity leg of the
signed bound without requiring contractivity to be separately assumed
for each native cut. Native evaluation still supplies the good identities
and one whole-column deviation estimate per physical occurrence. -/
theorem signed_decoded_le
    (x : RecordedState Record d 0)
    (M : (Fin (d k) → ℂ) →ₗ[ℂ] (Fin n × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (actual ideal : PhysicalSchedule Raw Record d) (ε : Fin k → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (hA : ∀ i h, ∑ o, (actual i h o)ᴴ * actual i h o = 1)
    (hDev : RawBudget actual ideal ε)
    (ws : List (Finset (Fin k))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws, decodeRecord M (eval (RecordedState Record d) k x
        (F.piecewise (scheduledStep route actual) (scheduledStep route ideal))) =
      decodeRecord M (eval (RecordedState Record d) k x (scheduledStep route ideal))) :
    (traceGauge n).size
        (decodeRecord M (eval (RecordedState Record d) k x (scheduledStep route actual)) -
          decodeRecord M (eval (RecordedState Record d) k x (scheduledStep route ideal))) ≤
      (∑ S : Finset (Fin k), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (cutGauge Record d 0).size x := by
  exact signed_routed_decoded_le route (traceGauge n) x (decodeRecord M)
    actual ideal ε hε hA hDev ws h0 hgood (decodeRecord_contracts M hM)


/-- End-to-end use of native history identities. The schedule proof
identifies its actual pure blocks (including zero-weight padding), and
the native calculation compares the resulting sums of Grams. This
adapter keeps the observable and its trace-norm contraction identical
across the whole signed expansion. -/
theorem signed_decoded_le_of_native_histories
    {A B : Type} [Fintype A] [Fintype B]
    (a : Fin (d k) ≃ A) (b : Fin n ≃ B)
    (M : (A → ℂ) →ₗ[ℂ] (B × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (x : RecordedState Record d 0)
    (actual ideal : PhysicalSchedule Raw Record d) (ε : Fin k → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (hA : ∀ i h, ∑ o, (actual i h o)ᴴ * actual i h o = 1)
    (hDev : RawBudget actual ideal ε)
    (ws : List (Finset (Fin k))) (h0 : ∅ ∉ ws)
    (v : Record k → A → ℂ)
    (hv : eval (RecordedState Record d) k x (scheduledStep route ideal) =
      fun j => pureBlock (v j ∘ a))
    (hNative : ∀ F ∈ witnessFree ws, ∃ u : Record k → A → ℂ,
      eval (RecordedState Record d) k x
        (F.piecewise (scheduledStep route actual) (scheduledStep route ideal)) =
          (fun j => pureBlock (u j ∘ a)) ∧
      (∑ j, crossGram (M (u j)) (M (u j))) = ∑ j, crossGram (M (v j)) (M (v j))) :
    let D := decodeRecord (H := Record k) (reindexDecoder a b M)
    (traceGauge n).size
        (D (eval (RecordedState Record d) k x (scheduledStep route actual)) -
          D (eval (RecordedState Record d) k x (scheduledStep route ideal))) ≤
      (∑ S : Finset (Fin k), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (cutGauge Record d 0).size x := by
  dsimp only
  apply signed_decoded_le route x (reindexDecoder a b M) (reindexDecoder_trace a b M hM)
    actual ideal ε hε hA hDev ws h0
  intro F hF
  obtain ⟨u, hu, h⟩ := hNative F hF
  rw [hu, hv]
  exact decodeRecord_eq_of_native a b M u v h

end Schedule

end

end FTQCLean.AharonovBenOr.NativeSUMSignedCut
