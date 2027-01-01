/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessRegions
import FTQCLean.Quantum.Channel.Erasure.Achievability

/-!
# Entanglement fidelity of recovery from a subset of the transmitted sites

Relate the recovery vectors to the trace formula for entanglement fidelity,
then decompose the actual erasure channel. All statements allow arbitrary
Kraus encoders and decoders and arbitrary finite input alphabets.
-/

open Matrix Finset

namespace Capacity.Access

noncomputable section

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (enc : KrausFamily K (∀ i, X i))

/-- Entanglement fidelity when the sites of `S` have been lost. -/
def score (S : Finset ι) (D : KrausFamily (Part X (fun i => i ∉ S)) K) :=
  entFidelity (D.comp ((KrausFamily.traceOut (X := X) S).comp enc)).map

/-- Tracing out sites and decoding amounts to a sum of squared contractions
of the decoder with the encoded state. -/
theorem score_eq (S : Finset ι) (D : KrausFamily (Part X (fun i => i ∉ S)) K) :
    score enc S D =
      vecNormSq (apply (Register.cut X S) D (input enc)) / (Fintype.card K : ℝ) ^ 2 := by
  let T := KrausFamily.traceOut (X := X) S
  have he (j : D.Index) (a : Part X (fun i => i ∈ S)) (s : enc.Index) :
      (D.op j * (T.op a * enc.op s)).trace =
        apply (Register.cut X S) D (input enc) (s,a,j) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,T,KrausFamily.traceOut_op_apply,
      ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,apply,input]
  rw [score,entFidelity_map]
  congr 1
  change (∑ p : D.Index × (Part X (fun i => i ∈ S)) × enc.Index,
    Complex.normSq (D.op p.1 * (T.op p.2.1 * enc.op p.2.2)).trace) = _
  simp only [Fintype.sum_prod_type,he,vecNormSq_eq_sum_norm_sq,Complex.sq_norm]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]

theorem score_nonneg (S : Finset ι) (D : KrausFamily (Part X (fun i => i ∉ S)) K) :
    0 ≤ score enc S D := entFidelity_map_nonneg _

theorem score_le_one {enc : KrausFamily K (∀ i, X i)} (he : enc.IsTP) (S : Finset ι)
    {D : KrausFamily (Part X (fun i => i ∉ S)) K} (hd : D.IsTP) :
    score enc S D ≤ 1 := by
  refine entFidelity_map_le_one (hd.comp ((KrausFamily.isTP_traceOut S).comp he))

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Decoder restricted to a fixed flag pattern. -/
def restrict (D : KrausFamily (ι → Option α) K) (S : Finset ι) :=
  D.comp (KrausFamily.single (flagEmbed S))

omit [DecidableEq K] in
theorem restrict_isTP {D : KrausFamily (ι → Option α) K} (hd : D.IsTP) (S : Finset ι) :
    (restrict D S).IsTP := by
  apply hd.comp
  rw [KrausFamily.isTP_iff_effect_eq_one,KrausFamily.effect_single]
  exact conjTranspose_flagEmbed_mul_self _

variable {p : ℝ} {n M : ℕ}

/-- The actual code fidelity split according to the erasure pattern. -/
theorem fidelity_eq (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : CapacityCode (erasureChannel α p) n M) :
    C.fidelity = ∑ S : Finset (Fin n), erasureWeight p S *
      score (X := fun _ => α) C.enc S (restrict C.dec S) := by
  let Λ (S : Finset (Fin n)) := ((restrict C.dec S).comp
    ((KrausFamily.traceOut (X := fun _ => α) S).comp C.enc)).map
  have h : C.channel = ∑ S, (erasureWeight p S : ℂ) • Λ S := by
    refine LinearMap.ext fun ρ => ?_
    change C.dec.map ((KrausFamily.pi fun _ : Fin n => erasureChannel α p).map
      (C.enc.map ρ)) = _
    rw [map_pi_erasureChannel hp hp']
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Λ,
      flaggedErasure,restrict,KrausFamily.map_comp]
  rw [CapacityCode.fidelity,h,entFidelity_sum_smul]
  rfl

end

end Capacity.Access
