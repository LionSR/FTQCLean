/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.FT.Decoding.SyndromeTransfer.ChannelMasks
import FTQCLean.FT.Decoding.SyndromeTransfer.MinWeightRecovery
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Quantum.Channel.KrausCenter

/-!
# Ordered local channels, including overlapping locations

A local Kraus family `K j` can be split into a scalar part `c j • 1` with
`∑ j, ‖c j‖² ≤ 1` and a local remainder `R j` with `∑ j, (R j)ᴴ * R j ≤ η² • 1`.
There is no commutation requirement on operators at different locations and no
restriction on their number other than the incidence bounds. Any depth-`D` circuit
of disjoint `r`-qubit channels per layer has at most `D` locations per qubit.

We use a full supported Pauli expansion of the remainder to certify the decoder.
For the norm estimate the remainder is kept together as an operator. Consequently
the strength `η` does not incur a factor counting the local Pauli strings.
-/

open Finset Matrix ClusterChannels LocationChannels
open scoped MatrixOrder ComplexOrder Kronecker

namespace SyndromeTransfer

/-- The physical syndrome law is normalized without any small-noise condition. -/
theorem sum_syndromeLaw {V κ B J : Type} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] [Fintype B] [DecidableEq B] [Fintype J]
    {M : κ → Pauli V} {S : StabCode V} {K : J → QubitOp V} {ψ : (V → F2) × B → ℂ}
    (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1) (hK : ∑ j, (K j)ᴴ * K j = 1) :
    ∑ s, syndromeLaw M K ψ s = 1 := by
  let L := fun s => (Pauli.syndromeSpace M s).projMatrix
  have hL : ∑ s, (L s)ᴴ * L s = 1 := by
    simp only [L, Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self]
    exact sum_projMatrix_syndromeSpace hM.isHermitian hM.commute
  unfold syndromeLaw
  dsimp only
  rw [sum_comm]
  simp only [← Complex.re_sum]
  rw [instrument_mass L hL K, hK, act, one_kronecker_one, one_mulVec, hψ, Complex.one_re]

namespace LocalChannel

variable {V κ J B : Type} [Fintype V] [DecidableEq V] [Fintype J]
  {n : ℕ} {T : Fin n → Finset V} {K : Fin n → J → QubitOp V} {η : ℝ}

open IndependentNoise

/-- Two ways of charging error locations in a matrix element. In the paired
convention, each nonzero side costs one amplitude. In the joint convention, each
location that is nonzero on either side costs one channel difference. -/
inductive Charge
  | paired
  | joint

/-- Copies of each location in the fault expansion, also the multiplicity with which
each reported site is charged. -/
def Charge.copies : Charge → ℕ
  | .paired => 2
  | .joint => 1

/-- Minimum number of faulty site incidences on a dangerous component. -/
def Charge.distance (d : ℕ) : Charge → ℕ
  | .paired => d
  | .joint => (d + 1) / 2

/-- Paired amplitude or full diamond strength. -/
def Charge.small (K : J → QubitOp V) (η : ℝ) : Charge → Prop
  | .paired => ∃ c : J → ℂ, ∑ j, ‖c j‖ ^ 2 ≤ 1 ∧
      ∑ j, (K j - c j • 1)ᴴ * (K j - c j • 1) ≤ η ^ 2 • (1 : QubitOp V)
  | .joint => diamondNorm ((KrausFamily.mk J K).map - LinearMap.id) ≤ η

/-- Local trace preservation, support and a bound on the strength at each location.
The paired convention allows a separate scalar vector at each location. -/
structure Noise (T : Fin n → Finset V) (K : Fin n → J → QubitOp V) (η : ℝ)
    (mode : Charge := .paired) : Prop where
  complete : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1
  support : ∀ l j, Matrix.IsSupportedOn (X := fun _ : V => F2) (K l j) (T l)
  small : ∀ l, mode.small (K l) η

/-- Use the local half-diamond distance directly, charging the location only once. -/
theorem Noise.of_channel (hK : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1)
    (hs : ∀ l j, Matrix.IsSupportedOn (X := fun _ : V => F2) (K l j) (T l))
    (h : ∀ l, diamondNorm ((KrausFamily.mk J (K l)).map - LinearMap.id) / 2 ≤ η) :
    Noise T K (2 * η) .joint := by
  refine ⟨hK, hs, fun l => ?_⟩
  rw [Charge.small]
  linarith [h l]

/-- Worst-input entanglement infidelity parameterization, with no factor for dimension. -/
theorem Noise.of_infidelity (hK : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1)
    (hs : ∀ l j, Matrix.IsSupportedOn (X := fun _ : V => F2) (K l j) (T l))
    (h : ∀ l, ∀ ρ : QubitOp V, ρ.PosSemidef → ρ.trace = 1 →
      1 - ‖KrausCenter.center (K l) ρ‖ ^ 2 ≤ η ^ 2) : Noise T K η :=
  ⟨hK, hs, fun l => (KrausCenter.exists_residual_le_iff (hK l)).mpr (h l)⟩

/-- For general channels half-diamond strength `η²` suffices. -/
theorem Noise.of_diamond (hK : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1)
    (hs : ∀ l j, Matrix.IsSupportedOn (X := fun _ : V => F2) (K l j) (T l))
    (h : ∀ l, diamondNorm ((KrausFamily.mk J (K l)).map - LinearMap.id) / 2 ≤ η ^ 2) :
    Noise T K η :=
  ⟨hK, hs, fun l => KrausCenter.exists_residual_le_of_diamond (hK l) (h l)⟩

/-- For coherent noise half-diamond strength `η` suffices. -/
theorem Noise.of_unitary {U : Fin n → QubitOp V} (hU : ∀ l, (U l)ᴴ * U l = 1)
    (hs : ∀ l, Matrix.IsSupportedOn (X := fun _ : V => F2) (U l) (T l))
    (h : ∀ l, diamondNorm (sandwich (U l) (U l) - LinearMap.id) / 2 ≤ η) :
    Noise T (fun l (_ : Unit) => U l) η :=
  ⟨fun l => by simpa using hU l, fun l _ => hs l,
    fun l => KrausCenter.exists_residual_le_of_unitary (hU l) (h l)⟩

/-- Locations touching a given qubit. -/
def near (T : Fin n → Finset V) (v : V) := univ.filter fun l => v ∈ T l

local instance : Zero (Option (Pauli V)) := ⟨none⟩

/-- All Pauli labels are allowed. Unsupported labels are mapped to the identity, so that
every assignment has the required support even when its coefficient vanishes. -/
def localPauli (U : Finset V) : Option (Pauli V) → Pauli V
  | none => 1
  | some P => if P.support ⊆ U then P else 1

theorem support_localPauli (U : Finset V) (y : Option (Pauli V)) :
    (localPauli U y).support ⊆ U := by
  cases y with
  | none => simp [localPauli, GenPauli.support_def]
  | some P =>
    by_cases h : P.support ⊆ U
    · simp only [localPauli, h, ite_true]
    · rw [localPauli, ite_eq_right h]
      simp [GenPauli.support_def]

/-- The symbol `none` is reserved for the scalar term. Every local operator admits a
supported Pauli expansion with any prescribed scalar term. -/
theorem exists_coefficients {U : Finset V} {L : QubitOp V}
    (h : Matrix.IsSupportedOn (X := fun _ : V => F2) L U) (c : ℂ) :
    ∃ a : Option (Pauli V) → ℂ, a none = c ∧
      ∑ P, a (some P) • Pauli.toMatrix (localPauli U (some P)) = L - c • 1 := by
  have hs := h.sub ((isSupportedOn_one (X := fun _ : V => F2) U).smul c)
  have hspan : L - c • 1 ∈ Submodule.span ℂ
      (Set.range fun P : Pauli V => Pauli.toMatrix (localPauli U (some P))) := by
    have hsub : Pauli.toMatrix '' {P : Pauli V | P.support ⊆ U} ⊆
        Set.range (fun P : Pauli V => Pauli.toMatrix (localPauli U (some P))) := by
      rintro _ ⟨P, hp, rfl⟩
      change P.support ⊆ U at hp
      exact ⟨P, by simp only [localPauli, hp, ite_true]⟩
    refine Submodule.span_mono hsub ?_
    rw [Pauli.toMatrix, GenPauli.span_toMatrix_support_subset Pauli.phaseChar
      Pauli.isPrimitive_phaseChar_toPhase]
    exact hs
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
  exact ⟨fun x => x.elim c a, rfl, ha⟩

/-- Expand a location in its allowed Pauli matrices. -/
noncomputable def op (U : Finset V) (a : Option (Pauli V) → ℂ) : QubitOp V :=
  ∑ y, a y • Pauli.toMatrix (localPauli U y)

/-- The product of definite Pauli labels along a path, retaining its phase. -/
def history (T : Fin n → Finset V) (u : Fin n → Option (Pauli V)) : Pauli V :=
  (List.ofFn fun l => localPauli (T l) (u l)).prod

theorem history_support (T : Fin n → Finset V) (u : Fin n → Option (Pauli V)) :
    ∀ v ∈ (history T u).support, (near T v ∩ faults u).Nonempty := by
  let Y := {v | (near T v ∩ faults u).Nonempty}
  have h : history T u ∈ GenPauli.supportedOn Y := by
    refine Subgroup.list_prod_mem _ fun P hp => ?_
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    by_cases hl : u l = 0
    · rw [hl]
      exact Subgroup.one_mem _
    refine GenPauli.mem_supportedOn_iff_support.2 fun v hv =>
      ⟨l, mem_inter.2 ⟨?_, mem_filter.2 ⟨mem_univ _, hl⟩⟩⟩
    exact mem_filter.2 ⟨mem_univ _, support_localPauli _ _ hv⟩
  exact fun _ hv => GenPauli.mem_supportedOn_iff_support.1 h hv

variable [Fintype B] [DecidableEq B] {S : StabCode V} {M : κ → Pauli V}
  {C : (κ → F2) → Symp V F2} {ψ : (V → F2) × B → ℂ}

/-- The response to a path of definite Pauli labels. -/
noncomputable def response (M : κ → Pauli V) (C : (κ → F2) → Symp V F2)
    (ψ : (V → F2) × B → ℂ) (T : Fin n → Finset V) (u : Fin n → Option (Pauli V))
    (s : κ → F2) : (V → F2) × B → ℂ :=
  act (correct M C s * Pauli.toMatrix (history T u)) ψ

theorem pauliResponse (hM : S.IsGeneratedBy M)
    (hψ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace) :
    PauliResponse S M C (near T) (response M C ψ T) ψ := by
  let F := fun (u : Fin n → Option (Pauli V)) (v : V) =>
    ((history T u).x v, (history T u).z v)
  have hf (u) : err (F u) = (history T u).toSymp := rfl
  refine pauliResponse_of_vec hM hψ F (fun u => ?_) fun u s => ?_
  · rw [hf, ← GenPauli.support_def]
    exact history_support T u
  · have he : (GenPauli.ofSymp (err (F u)) : Pauli V).toSymp = (history T u).toSymp := by
      rw [GenPauli.toSymp_ofSymp, hf]
    obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 he
    refine ⟨Pauli.phaseChar a, ?_⟩
    rw [response, ha, map_mul, Pauli.toMatrix, GenPauli.toMatrix_scalar, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, act, smul_kronecker, smul_mulVec]
    rfl

/-- Coherent recombination gives exactly the ordered product of the given local operators. -/
theorem out_response (T : Fin n → Finset V) (M : κ → Pauli V) (C : (κ → F2) → Symp V F2)
    (ψ : (V → F2) × B → ℂ) (a : Fin n → Option (Pauli V) → ℂ) (s : κ → F2) :
    out (response M C ψ T) a s =
      act (correct M C s * (List.ofFn fun l => op (T l) (a l)).prod) ψ := by
  let O := fun l y => Pauli.toMatrix (localPauli (T l) y)
  have he (u : Fin n → Option (Pauli V)) : ordered O u = Pauli.toMatrix (history T u) := by
    rw [history, map_list_prod, List.map_ofFn]
    rfl
  unfold op
  rw [ordered_sum O, Matrix.mul_sum]
  simp only [Matrix.mul_smul, act_sum, he]
  rfl

/-- A family of Pauli coefficients for all locations with the scalar part separated. -/
structure Expansion (T : Fin n → Finset V) (K : Fin n → J → QubitOp V) (η : ℝ)
    (A : Fin n → J → Option (Pauli V) → ℂ) : Prop where
  full : ∀ l j, op (T l) (A l j) = K l j
  scalar : ∀ l, ∑ j, ‖A l j none‖ ^ 2 ≤ 1
  error : ∀ l, ∑ j, (K l j - A l j none • 1)ᴴ * (K l j - A l j none • 1)
    ≤ η ^ 2 • (1 : QubitOp V)

theorem Noise.expansion (h : Noise T K η) :
    ∃ A, Expansion T K η A := by
  choose c hc he using h.small
  choose A hA hsum using fun l j => exists_coefficients (h.support l j) (c l j)
  refine ⟨A, fun l j => ?_, ?_, ?_⟩
  · rw [op, Fintype.sum_option, hsum, hA, localPauli, map_one]
    abel
  · simpa only [hA] using hc
  · simpa only [hA] using he

/-- For a channel difference, choose the coefficient of the identity label to
give exactly the identity channel when both labels are zero. The full local Pauli
basis remains available in the other labels, including another copy of the identity. -/
theorem Noise.joint_expansion (h : Noise T K η .joint) :
    ∃ A : Fin n → J → Option (Pauli V) → ℂ,
      (∀ l j, op (T l) (A l j) = K l j) ∧ ∀ l, gram (A l) (A l) 0 = 1 := by
  classical
  have hn (l : Fin n) : Nonempty J := by
    by_contra! he
    have := h.complete l
    simp at this
  let i (l : Fin n) := Classical.choice (hn l)
  choose A hA hsum using fun l j =>
    exists_coefficients (h.support l j) (if j = i l then 1 else 0)
  refine ⟨A, fun l j => ?_, fun l => ?_⟩
  · rw [op, Fintype.sum_option, hsum, hA, localPauli, map_one]
    abel
  · change ∑ j, A l j none * star (A l j none) = 1
    simp [hA]

variable {A : Fin n → J → Option (Pauli V) → ℂ}

theorem Expansion.op_mask (h : Expansion T K η A) (U W : Finset (Fin n))
    (l : Fin n) (j : J) :
    op (T l) (mask A U W l j) = if l ∈ U then
      if l ∈ W then K l j - A l j none • 1 else A l j none • 1 else K l j := by
  by_cases hu : l ∈ U
  swap
  · have hm : mask A U W l j = A l j := by funext y; simp [mask, hu]
    rw [hm, h.full, ite_eq_right hu]
  have hn : (none : Option (Pauli V)) = 0 := rfl
  have hs (P : Pauli V) : (some P : Option (Pauli V)) ≠ 0 := fun h => by cases h
  have he := h.full l j
  rw [op, Fintype.sum_option, localPauli, map_one] at he
  rw [op, Fintype.sum_option, localPauli, map_one]
  by_cases hw : l ∈ W
  · simp only [mask, hu, hw, ite_true, hn, ne_eq, not_true_eq_false, iff_true, ite_false,
      zero_smul, zero_add, hs, not_false_eq_true]
    rw [← he, hn, add_sub_cancel_left]
  · simp only [mask, hu, hw, ite_true, hn, ne_eq, not_true_eq_false, iff_false, ite_false,
      zero_smul, add_zero, hs, sum_const_zero, not_false_eq_true]

omit [Fintype V] [DecidableEq V] in
private theorem scalar_complete {I : Type} [Fintype I] [DecidableEq I] (c : J → ℂ)
    (hc : ∑ j, ‖c j‖ ^ 2 ≤ 1) :
    ∑ j, (c j • (1 : Matrix I I ℂ))ᴴ * (c j • 1) ≤ 1 := by
  have he (j) : (c j • (1 : Matrix I I ℂ))ᴴ * (c j • 1) =
      ‖c j‖ ^ 2 • (1 : Matrix I I ℂ) := by
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
    ext i k
    simp [Complex.real_smul]
  simp_rw [he]
  rw [← Finset.sum_smul]
  exact (smul_le_smul_of_nonneg_right hc (nonneg_iff_posSemidef.2 PosSemidef.one)).trans_eq
    (one_smul _ _)

/-- The one-location energy inequality before multiplying the mask bounds. -/
theorem Expansion.local_mask_le (h : Expansion T K η A)
    (hK : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1)
    (U W : Finset (Fin n)) (hw : W ⊆ U) (l : Fin n) :
    ∑ j, (op (T l) (mask A U W l j))ᴴ * op (T l) (mask A U W l j) ≤
      (if l ∈ W then η ^ 2 else 1) • (1 : QubitOp V) := by
  by_cases hu : l ∈ U
  · by_cases hl : l ∈ W
    · simp only [h.op_mask, hu, hl, ite_true]
      exact h.error l
    · simp only [h.op_mask, hu, hl, ite_true, ite_false, one_smul]
      exact scalar_complete _ (h.scalar l)
  · simp only [h.op_mask, hu, mt (@hw l) hu, ite_false, one_smul, hK, le_refl]

theorem Expansion.mask_le (h : Expansion T K η A) (hK : Noise T K η)
    (U W : Finset (Fin n)) (hw : W ⊆ U) :
    let L := fun l j => op (T l) (mask A U W l j)
    ∑ u : Fin n → J, (ordered L u)ᴴ * ordered L u ≤ (η ^ #W) ^ 2 • (1 : QubitOp V) := by
  intro L
  let b := fun l => if l ∈ W then η ^ 2 else 1
  have hprod : ∏ l, b l = (η ^ #W) ^ 2 := by
    unfold b
    rw [prod_ite_mem, univ_inter, prod_const, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [← hprod]
  refine ordered_le L b (fun _ => ite_nonneg (sq_nonneg _) zero_le_one) ?_
  exact h.local_mask_le hK.complete U W hw

variable [Fintype κ] [DecidableEq κ]

/-- The local operator estimates certify the two-sided Pauli path bound. -/
theorem Expansion.pairBound (h : Expansion T K η A) (hK : Noise T K η)
    (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1) (hη : 0 ≤ η) :
    PairBound (near T) (reported C) (response M C ψ T) A η := by
  refine pairBound_of_energy ?_ hη (fun U W hw => ?_) _ _
  · refine normalized_of_complete hM hψ (C := C) (K := ordered K) ?_
      (FT.sum_conjTranspose_mul_prod_ofFn n K hK.complete)
    intro j s
    simp only [out_response, h.full, ordered]
  · refine energy_le_of_sum_le (C := C) hM hψ ?_ (h.mask_le hK U W hw)
    intro j s
    exact out_response _ _ _ _ _ _

/-- Recombine the full local coefficients and the instrument on the output to
certify the one-charge estimate. -/
theorem Noise.joint_cylinder (hK : Noise T K η .joint)
    (hA : ∀ l j, op (T l) (A l j) = K l j) (ha : ∀ l, gram (A l) (A l) 0 = 1)
    (hM : S.IsGeneratedBy M) (hψ : star ψ ⬝ᵥ ψ = 1)
    {H : Matrix ((V → F2) × B) ((V → F2) × B) ℂ} (hH : Contracts H) :
    (ChannelMasks.joint (near T) (reported C)).CylinderBound
      (weight (response M C ψ T) H A) η := by
  let O := fun l y => Pauli.toMatrix (localPauli (T l) y)
  let L := fun s => correct M C s ⊗ₖ (1 : Matrix B B ℂ)
  have he (l) : ChannelMasks.combo (O l) (gram (A l) (A l)) =
      (KrausFamily.mk J (K l)).map := by
    rw [ChannelMasks.combo_gram]
    exact congrArg (fun f => (KrausFamily.mk J f).map) (funext (hA l))
  refine ChannelMasks.joint_cylinder ha (O := O) (L := L) ?_ ?_ hH hψ ?_ ?_ ?_ _ _
  · intro l
    exact map_one Pauli.toMatrix
  · simp only [L, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, sum_kronecker_one, sum_correct hM.isHermitian hM.commute,
      one_kronecker_one]
  · intro u s
    rw [response, act, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, history,
      map_list_prod, List.map_ofFn]
    rfl
  · intro l
    rw [he]
    exact diamondNorm_map_le_one (hK.complete l)
  · intro l
    rw [he]
    exact hK.small l

/-- The actual joint output of the full Kraus family after ideal measurement
and syndrome-dependent correction. -/
noncomputable def recovered {I : Type} [Fintype I] (M : κ → Pauli V)
    (C : (κ → F2) → Symp V F2) (L : I → QubitOp V) (ψ : (V → F2) × B → ℂ) :
    Matrix ((V → F2) × B) ((V → F2) × B) ℂ :=
  ∑ j, ∑ s, let v := act (correct M C s * L j) ψ
            vecMulVec v (star v)

/-- **Ordered local channel theorem.** Let an arbitrary sequence of local Kraus
channels act before ideal measurement. Each location touches at most `r` sites and
each site sees at most `D` locations. The ideal syndrome distribution is exactly that
of locally stochastic Pauli errors. The corrected state has a uniform distance bound
for any input with a reference.

The paired bound has report rate `p z²` and distance exponent `d`, at amplitude
strength `η`. The joint bound has rate `p z` and exponent `⌈d/2⌉`, at full diamond
strength `η`. Both use one rate condition for all input states. -/
theorem Noise.recovery {mode : Charge} (hK : Noise T K η mode)
    (hM : S.IsGeneratedBy M) (hC : IsMinWeight M C)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) (hψ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace)
    {w b D r : ℕ} (hw : ∀ k, Symp.weight (M k).toSymp ≤ w)
    (hb : ∀ v, #{k | v ∈ Symp.support (M k).toSymp} ≤ b)
    (hD : ∀ v, #(near T v) ≤ D) (hr : ∀ l, #(T l) ≤ r)
    {p z : ℝ} (hrate : Rates (b * (w - 1)) (mode.copies * D) r mode.copies η p z) :
    ReadoutLaw M C (syndromeLaw M (ordered K) ψ) (p * z ^ mode.copies) ∧
    ∀ d, S.DistGE d → traceDistance (vecMulVec ψ (star ψ)) (recovered M C (ordered K) ψ) ≤
      Real.exp (z ^ mode.distance d * (Fintype.card V * p)) - 1 := by
  classical
  have ha : ∃ A : Fin n → J → Option (Pauli V) → ℂ,
      (∀ l j, op (T l) (A l j) = K l j) ∧
        match mode with
        | .paired => Expansion T K η A
        | .joint => ∀ l, gram (A l) (A l) 0 = 1 := by
    cases mode with
    | paired =>
      obtain ⟨A, hA⟩ := hK.expansion
      exact ⟨A, hA.full, hA⟩
    | joint => exact hK.joint_expansion
  obtain ⟨A, hfull, hA⟩ := ha
  have hl : Layout (coCheck M) (near T) (b * (w - 1)) D r := {
    degree := degree_coCheck_le hw hb
    size := hD
    spread l := by
      simpa only [near, mem_filter, mem_univ, true_and, filter_mem_eq_inter, univ_inter]
        using hr l }
  have hp := pauliResponse (T := T) (C := C) hM hψ
  have ho (j : Fin n → J) (s) : out (response M C ψ T) (fun l => A l (j l)) s =
      act (correct M C s * ordered K j) ψ := by
    simp only [out_response, hfull, ordered]
  have heq : recovered M C (ordered K) ψ = outState (response M C ψ T) A := by
    simp only [recovered, outState, ho]
  rw [heq, ← readout_eq_syndromeLaw ho]
  cases mode with
  | paired =>
    change Expansion T K η A at hA
    have hpair := hA.pairBound (C := C) hK hM hψ1 hrate.ha
    exact ⟨hp.readoutLaw hC hpair hl hrate, fun d hd =>
      hpair.traceDistance_le hl (hp.balanced hC) hrate hψ1 (hp.restores hM hd hC)⟩
  | joint =>
    simp only [Charge.copies, one_mul] at hrate
    have hn := normalized_of_complete hM hψ1 ho
      (FT.sum_conjTranspose_mul_prod_ofFn n K hK.complete)
    have hb' (H) (hH : Contracts H) :=
      ChannelMasks.joint_bounds hl (hp.balanced hC) (hK.joint_cylinder hfull hA hM hψ1 hH)
    constructor
    · refine hp.readoutLaw_of_support hC hn ?_
      have h1 : Contracts (1 : Matrix ((V → F2) × B) ((V → F2) × B) ℂ) :=
        contracts_of_effect (nonneg_iff_posSemidef.2 PosSemidef.one) le_rfl
      exact (hb' _ h1).isLocalStochasticSet hrate fun R =>
        sum_readout_filter _ _ (fun s => R ⊆ reported C s)
    · intro d hd
      exact traceDistance_le_of_bounds hn hb' hrate hψ1
        (ChannelMasks.joint_restores (hp.restores hM hd hC))

omit [Fintype V] in
/-- A partition into `D` layers with disjoint supports in each gives the incidence bound.
The layer labels need not be consecutive in the ordered representation. -/
theorem near_le_of_layers {D : ℕ} (layer : Fin n → Fin D)
    (hl : ∀ i j, layer i = layer j → i ≠ j → Disjoint (T i) (T j)) (v : V) :
    #(near T v) ≤ D := by
  have hinj : Set.InjOn layer (near T v) := by
    intro i hi j hj he
    by_contra hne
    exact disjoint_left.1 (hl i j he hne) (mem_filter.1 hi).2 (mem_filter.1 hj).2
  simpa only [card_image_of_injOn hinj, Fintype.card_fin] using
    card_le_univ ((near T v).image layer)

end LocalChannel

end SyndromeTransfer
