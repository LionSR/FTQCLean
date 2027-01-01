/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.LocalChannelRecovery
import FTQCLean.Quantum.Channel.Diamond.PureDiamond
import FTQCLean.Quantum.Code.Encoder

/-!
# The encoded channel for minimum-weight recovery

An encoder is an arbitrary isometry onto the stabilizer code. We compare the channel
from its input through noise and recovery with the ideal encoding, before any final
decoding of the logical register. This form also controls downstream processing.
-/

open Finset Matrix ClusterChannels IndependentNoise
open scoped Kronecker

namespace SyndromeTransfer.LocalChannel

variable {V κ I B k : Type} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
  [Fintype I] [Fintype B] [DecidableEq B] [Fintype k] [DecidableEq k]
  {S : StabCode V} {M : κ → Pauli V} {C : (κ → F2) → Symp V F2}

/-- Full physical process including the syndrome instrument and correction. -/
noncomputable def process (M : κ → Pauli V) (C : (κ → F2) → Symp V F2)
    (L : I → QubitOp V) : KrausFamily (V → F2) (V → F2) :=
  (KrausFamily.mk (κ → F2) (correct M C)).comp (KrausFamily.mk I L)

theorem process_isTP (hM : S.IsGeneratedBy M) {L : I → QubitOp V} (hL : ∑ i, (L i)ᴴ * L i = 1) :
    (process M C L).IsTP :=
  KrausFamily.IsTP.comp (sum_correct hM.isHermitian hM.commute C) hL

theorem process_pure (L : I → QubitOp V) (ψ : (V → F2) × B → ℂ) :
    blockExt (process M C L).map B (vecMulVec ψ (star ψ)) = recovered M C L ψ := by
  rw [blockExt_kraus]
  change ∑ p : (κ → F2) × I, ((correct M C p.1 * L p.2) ⊗ₖ (1 : Matrix B B ℂ)) *
    vecMulVec ψ (star ψ) * ((correct M C p.1 * L p.2) ⊗ₖ (1 : Matrix B B ℂ))ᴴ = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, recovered, act]

/-- Apply the encoder to one half of an input with a reference. -/
noncomputable def encoded (U : Encoder S.codeSpace k) (x : k × B → ℂ) :
    (V → F2) × B → ℂ :=
  (U.toMatrix ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ x

theorem encoded_norm (U : Encoder S.codeSpace k) {x : k × B → ℂ} (hx : star x ⬝ᵥ x = 1) :
    star (encoded U x) ⬝ᵥ encoded U x = 1 := by
  refine (star_mulVec_dotProduct_mulVec_of_isometry ?_ x x).trans hx
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, U.isometry,
    Matrix.one_mul, one_kronecker_one]

theorem encoded_mem (U : Encoder S.codeSpace k) (x : k × B → ℂ) (a : B) :
    (fun b => encoded U x (b, a)) ∈ S.codeSpace := by
  convert U.mulVec_mem (fun j => x (j, a)) using 1
  ext i
  simp only [encoded, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true]

theorem blockExt_encoded (U : Encoder S.codeSpace k) (x : k × B → ℂ) :
    blockExt (KrausFamily.single U.toMatrix).map B (vecMulVec x (star x)) =
      vecMulVec (encoded U x) (star (encoded U x)) := by
  have he : (KrausFamily.single U.toMatrix).map = sandwich U.toMatrix U.toMatrix :=
    LinearMap.ext (KrausFamily.map_single U.toMatrix)
  rw [he, blockExt_sandwich, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  rfl

/-- Lift any estimate valid for inputs entangled with a reference to the diamond norm
on the full logical register. -/
theorem diamond_le_of_recovered (U : Encoder S.codeSpace k) {L : I → QubitOp V} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ ψ : (V → F2) × (k ⊕ k) → ℂ, star ψ ⬝ᵥ ψ = 1 →
      (∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace) →
      traceDistance (vecMulVec ψ (star ψ)) (recovered M C L ψ) ≤ ε) :
    diamondNorm ((process M C L).map ∘ₗ (KrausFamily.single U.toMatrix).map -
      (KrausFamily.single U.toMatrix).map) / 2 ≤ ε := by
  let E := KrausFamily.single U.toMatrix
  have he : (process M C L).map ∘ₗ E.map = ((process M C L).comp E).map :=
    (LinearMap.ext (KrausFamily.map_comp _ _)).symm
  rw [he]
  refine half_diamondNorm_le_of_pure hε fun x hx => ?_
  rw [← he, blockExt_comp, blockExt_encoded, process_pure, traceDistance_comm]
  exact h _ (encoded_norm U hx) (encoded_mem U x)

variable {n : ℕ} {J : Type} [Fintype J] {T : Fin n → Finset V} {K : Fin n → J → QubitOp V}
  {η : ℝ} {mode : Charge}

/-- The ordered local noise and ideal recovery together are trace preserving. -/
theorem Noise.process_isTP (hK : Noise T K η mode) (hM : S.IsGeneratedBy M) :
    (process M C (ordered K)).IsTP :=
  LocalChannel.process_isTP hM (FT.sum_conjTranspose_mul_prod_ofFn n K hK.complete)

/-- **Uniform encoded-channel estimate.** Compare the whole encoder followed by ordered
local noise and ideal minimum-weight recovery to the ideal encoder in half-diamond
distance. There is no factor for the number of encoded qubits. -/
theorem Noise.diamond (hK : Noise T K η mode) (U : Encoder S.codeSpace k)
    (hM : S.IsGeneratedBy M) (hC : IsMinWeight M C)
    {w b D r : ℕ} (hw : ∀ i, Symp.weight (M i).toSymp ≤ w)
    (hb : ∀ v, #{i | v ∈ Symp.support (M i).toSymp} ≤ b)
    (hD : ∀ v, #(near T v) ≤ D) (hr : ∀ l, #(T l) ≤ r)
    {p z : ℝ} (hrate : Rates (b * (w - 1)) (mode.copies * D) r mode.copies η p z)
    {d : ℕ} (hd : S.DistGE d) :
    diamondNorm ((process M C (ordered K)).map ∘ₗ (KrausFamily.single U.toMatrix).map -
      (KrausFamily.single U.toMatrix).map) / 2 ≤
      Real.exp (z ^ mode.distance d * (Fintype.card V * p)) - 1 := by
  refine diamond_le_of_recovered U (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ?_))
    fun ψ hψ hs => (hK.recovery hM hC hψ hs hw hb hD hr hrate).2 d hd
  exact mul_nonneg (pow_nonneg hrate.hz _) (mul_nonneg (Nat.cast_nonneg _) hrate.hp)

section Operations

variable {a b c l m : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype l] [Fintype m]
  [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq l] [DecidableEq m]
  {A : QCode a} {B' : QCode b} {C' : QCode c} {U : Encoder A k} {W : Encoder B' l}
  {Z : Encoder C' m} {P : KrausFamily a b} {Q : KrausFamily b c}
  {G : KrausFamily k l} {H : KrausFamily l m} {ε δ : ℝ}

/-- A comparison on the *ideal* encoded input. A circuit may visit different codes and
even change the number of logical qubits. Only its initial input must be ideal. -/
structure Implements (U : Encoder A k) (W : Encoder B' l) (P : KrausFamily a b)
    (G : KrausFamily k l) (ε : ℝ) : Prop where
  physical : P.IsTP
  logical : G.IsTP
  bound : diamondNorm (P.map ∘ₗ (KrausFamily.single U.toMatrix).map -
    (KrausFamily.single W.toMatrix).map ∘ₗ G.map) / 2 ≤ ε

/-- Error adds under typed composition. There is no assumption that the actual state
at the intermediate boundary is in the code space. -/
theorem Implements.comp (hQ : Implements W Z Q H δ) (hP : Implements U W P G ε) :
    Implements U Z (Q.comp P) (H.comp G) (ε + δ) := by
  refine ⟨hQ.physical.comp hP.physical, hQ.logical.comp hP.logical, ?_⟩
  let E := (KrausFamily.single U.toMatrix).map
  let F := (KrausFamily.single W.toMatrix).map
  let L := (KrausFamily.single Z.toMatrix).map
  have he : (Q.comp P).map ∘ₗ E - L ∘ₗ (H.comp G).map =
      Q.map ∘ₗ (P.map ∘ₗ E - F ∘ₗ G.map) + (Q.map ∘ₗ F - L ∘ₗ H.map) ∘ₗ G.map := by
    rw [show (Q.comp P).map = Q.map ∘ₗ P.map from LinearMap.ext (KrausFamily.map_comp _ _),
      show (H.comp G).map = H.map ∘ₗ G.map from LinearMap.ext (KrausFamily.map_comp _ _)]
    simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc]
    abel
  rw [he]
  have h₁ := (diamondNorm_comp_le Q.map (P.map ∘ₗ E - F ∘ₗ G.map)).trans
    (mul_le_of_le_one_left (diamondNorm_nonneg _) (diamondNorm_map_le_one hQ.physical))
  have h₂ := (diamondNorm_comp_le (Q.map ∘ₗ F - L ∘ₗ H.map) G.map).trans
    (mul_le_of_le_one_right (diamondNorm_nonneg _) (diamondNorm_map_le_one hP.logical))
  refine (div_le_div_of_nonneg_right
    ((diamondNorm_add_le _ _).trans (add_le_add h₁ h₂)) zero_le_two).trans ?_
  rw [add_div]
  exact add_le_add hP.bound hQ.bound

/-- Postcompose a logical operation with a physical noise-and-recovery step. The
single-round estimate is needed only for the output code. -/
theorem Implements.protect (hP : Implements U W P G ε) {L : KrausFamily b b}
    (hL : L.IsTP) (h : diamondNorm (L.map ∘ₗ (KrausFamily.single W.toMatrix).map -
      (KrausFamily.single W.toMatrix).map) / 2 ≤ δ) :
    Implements U W (L.comp P) G (ε + δ) := by
  let Id := KrausFamily.single (1 : Matrix l l ℂ)
  have hi : Id.map = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    rw [KrausFamily.map_single, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    rfl
  have hi' : Id.IsTP := (Fintype.sum_unique (ι := Unit) _).trans (by
    change (1 : Matrix l l ℂ)ᴴ * 1 = 1
    rw [conjTranspose_one, Matrix.one_mul])
  have hs : Implements W W L Id δ :=
    ⟨hL, hi', by rw [hi, LinearMap.comp_id]; exact h⟩
  have hb := (hs.comp hP).bound
  have he : (Id.comp G).map = G.map := by
    rw [show (Id.comp G).map = Id.map ∘ₗ G.map from LinearMap.ext (KrausFamily.map_comp _ _),
      hi, LinearMap.id_comp]
  rw [he] at hb
  exact ⟨hL.comp hP.physical, hP.logical, hb⟩

/-- The noiseless starting point for a logical isometry. In particular, there is no
restriction here to Clifford gates. -/
theorem Implements.isometry {X : Matrix b a ℂ} {Y : Matrix l k ℂ}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (h : X * U.toMatrix = W.toMatrix * Y) :
    Implements U W (KrausFamily.single X) (KrausFamily.single Y) 0 := by
  refine ⟨(Fintype.sum_unique (ι := Unit) _).trans hX,
    (Fintype.sum_unique (ι := Unit) _).trans hY, ?_⟩
  have he : (KrausFamily.single X).map ∘ₗ (KrausFamily.single U.toMatrix).map =
      (KrausFamily.single W.toMatrix).map ∘ₗ (KrausFamily.single Y).map := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, KrausFamily.map_single]
    have hh := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul, conjTranspose_mul] at hh
    simp only [Matrix.mul_assoc]
    rw [hh, ← Matrix.mul_assoc X U.toMatrix, h, Matrix.mul_assoc]
  rw [he, sub_self, diamondNorm_zero, zero_div]

end Operations

end SyndromeTransfer.LocalChannel
