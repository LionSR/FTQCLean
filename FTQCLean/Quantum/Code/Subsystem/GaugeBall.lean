/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.GaugeSupport
import FTQCLean.Quantum.Code.Subsystem.InvariantGauge
import FTQCLean.Quantum.Code.Subsystem.SubspaceSections

/-!
# Growth of a correctable gauge under errors on unknown sites

Apply the subspace ball inequality to a single logical basis vector
and its whole gauge system. Correctability means that the spaces
obtained for different logical basis vectors are mutually orthogonal
copies. The volume bound therefore holds for the gauge dimension alone.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι A G H : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype H]

/-- Every error in the allowed span is absorbed by the change of
gauge. No state of the gauge has been specified. -/
def Carries (W : Matrix (Word ι) (A × G) ℂ) (V : Matrix (Word ι) (A × H) ℂ)
    (t : ℕ) : Prop :=
  ∀ E ∈ siteErrors (fun _ : ι ↦ ZMod 2) t, ∃ B : Matrix H G ℂ,
    E * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B)

/-- The smallest gauge that represents the whole noisy support can
absorb every allowed error, including coherent sums. -/
theorem carries_image [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty A] {t : ℕ}
    {W : Matrix (Word ι) (A × G) ℂ} {N : KrausFamily (Word ι) (Word ι)}
    (hw : Wᴴ * W = 1) (hn : N.IsTP) (hc : Correctable N W)
    (ht : siteErrors (fun _ : ι ↦ ZMod 2) t ≤ Submodule.span ℂ (Set.range N.op)) :
    ∃ (m : ℕ) (V : Matrix (Word ι) (A × Fin m) ℂ), 0 < m ∧ Vᴴ * V = 1 ∧
      outputRank W N = Fintype.card A * m ∧ Carries W V t := by
  obtain ⟨m, V, hm, hv, he, _, B, _, hb, _⟩ := hc.support hw hn
  have h (i : N.Index) : ∃ K : Matrix (Fin m) G ℂ,
      (1 : Matrix (Word ι) (Word ι) ℂ) * (N.op i * W) = V * ((1 : Matrix A A ℂ) ⊗ₖ K) := by
    refine ⟨B.submatrix id (Prod.mk i), ?_⟩
    rw [Matrix.one_mul]
    ext x ⟨a, g⟩
    exact congrArg (fun M ↦ M x (a, i, g)) hb
  have hall (E) (hE : E ∈ siteErrors (fun _ : ι ↦ ZMod 2) t) :
      ∃ K : Matrix (Fin m) G ℂ, E * W = V * ((1 : Matrix A A ℂ) ⊗ₖ K) := by
    simpa only [Matrix.one_mul] using factor_span h (ht hE)
  exact ⟨m, V, hm, hv, he, hall⟩

end Reliability.ExactMemory.LocalFaults

namespace Reliability.Harper

open ExactMemory.LocalFaults

variable {ι A G H : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] {r t : ℕ}
  {W : Matrix (Word ι) (A × G) ℂ} {V : Matrix (Word ι) (A × H) ℂ}

omit [Fintype A] [Fintype G] in
theorem fibre_iso (hw : Wᴴ * W = 1) (a : A) :
    (W.submatrix id (Prod.mk a))ᴴ * W.submatrix id (Prod.mk a) = 1 := by
  ext g k
  have he := congrArg (fun M ↦ M (a, g) (a, k)) hw
  simpa [Matrix.mul_apply, Matrix.one_apply] using he

omit [Fintype G] [DecidableEq G] [DecidableEq H] in
theorem fibre_mul {E : Matrix (Word ι) (Word ι) ℂ} {B : Matrix H G ℂ}
    (h : E * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B)) (a : A) :
    E * W.submatrix id (Prod.mk a) = V.submatrix id (Prod.mk a) * B := by
  ext x g
  have he := congrArg (fun M ↦ M x (a, g)) h
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_irrel] using he

/-- Dimension bound for an error space intertwining two subsystem codes.
The input and output gauges may have different dimensions. -/
theorem subsystem_ball [Nonempty A] (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (h : Carries W V t)
    (hr : hammingBallCard 2 (Fintype.card ι) r ≤ Fintype.card G) :
    hammingBallCard 2 (Fintype.card ι) (r + t) ≤ Fintype.card H := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let W₀ := W.submatrix id (Prod.mk a)
  let V₀ := V.submatrix id (Prod.mk a)
  have he : After t (LinearMap.range W₀.mulVecLin) (LinearMap.range V₀.mulVecLin) := by
    rintro E hE _ ⟨u, rfl⟩
    obtain ⟨B, hB⟩ := h E hE
    refine ⟨B *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec]
    rw [show E * W₀ = V₀ * B from fibre_mul hB a]
  rw [← IsIsometry.rank_eq_card W₀ (fibre_iso hw a), ← finrank_range_mulVecLin] at hr
  rw [← IsIsometry.rank_eq_card V₀ (fibre_iso hv a), ← finrank_range_mulVecLin]
  exact he.ball hr

variable {N : KrausFamily (Word ι) (Word ι)}

/-- Correcting a channel whose Kraus operators span the local errors
forces the same growth before the controller acts. -/
theorem rank_ball [Nonempty A] [Nonempty G] (hw : Wᴴ * W = 1)
    (hn : N.IsTP) (hc : Correctable N W)
    (ht : siteErrors (fun _ : ι ↦ ZMod 2) t ≤ Submodule.span ℂ (Set.range N.op))
    (hr : hammingBallCard 2 (Fintype.card ι) r ≤ Fintype.card G) :
    Fintype.card A * hammingBallCard 2 (Fintype.card ι) (r + t) ≤ outputRank W N := by
  obtain ⟨m, V, _, hv, he, hall⟩ := carries_image hw hn hc ht
  rw [he]
  exact Nat.mul_le_mul_left _ (by simpa using subsystem_ball hw hv hall hr)

end Reliability.Harper
