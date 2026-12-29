/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationPairs
import FTQCLean.FT.Noise.AmplitudeMasks

/-!
# A trace-distance threshold for repeated coherent extraction

The restrictions of the fault amplitudes are in the span of physical
factory and contact responses. The noise hypothesis is an exact local
mask bound in the dilation space. The Pauli witness step only determines
which weights can be nonzero. No absolute sum over Pauli labels or over
the observed transcripts enters the rate.
-/

open Finset Matrix AmplitudeMasks PermutationCat.Syndrome
open ClusterChannels (act act_apply)
open LocationChannels (Contracts traceDistance_le_of_centered_test)

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V L R A : Type} {r T : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  [Fintype L] [DecidableEq L] [Fintype R] [Fintype A] [DecidableEq A]
  {C : CSSCode Q} {D : Design C J K V r}

/-- A fault expansion at elementary locations `L`, with orthogonal
record `R`. The operator includes the input code projection, the noisy
rounds and the final recovery. It can be a coherent sum of trajectories
with a common record. -/
structure Execution (D : Design C J K V r) (T : ℕ) (L R : Type) where
  mark : L → Site J K Q V r T
  read : R → Record J K V r T
  last : R → J ⊕ K → F2
  op : Finset L → R → Op Q
  valid : ∀ F y, op F y ∈ D.responses (read y) (last y) (F.image mark)

namespace Execution

variable (P : Execution D T L R) {ψ : (Q → F2) × A → ℂ}
  {H : Matrix ((Q → F2) × A) ((Q → F2) × A) ℂ}

/-- Apply each term with identity on the reference system. -/
def amplitudes (ψ : (Q → F2) × A → ℂ) (F : Finset L) (y : R) :=
  act (P.op F y) ψ

/-- The output on the data and reference after discarding all outcomes. -/
def output (ψ : (Q → F2) × A → ℂ) := state (P.amplitudes ψ)

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem supports (ω : Paths L R)
    (hn : weight (P.amplitudes ψ) H ω ≠ 0) :
    D.Possible (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∧
      D.Possible (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  constructor
  · apply D.possible (P.valid _ _)
    intro he
    exact hn (by simp [weight, amplitudes, he, act])
  · apply D.possible (P.valid _ _)
    intro he
    exact hn (by simp [weight, amplitudes, he, act])

omit [Fintype L] [DecidableEq L] [Fintype R] in
private theorem mismatched (hc : act C.toStabCode.projector ψ = ψ)
    (hz : star ψ ⬝ᵥ H *ᵥ ψ = 0) (ω : Paths L R)
    (hn : weight (P.amplitudes ψ) H ω ≠ 0) :
    D.Mismatch (P.read ω.2.2) (P.last ω.2.2) (ω.1.image P.mark) ∨
      D.Mismatch (P.read ω.2.2) (P.last ω.2.2) (ω.2.1.image P.mark) := by
  have h (F : Finset L) (hg : ¬ D.Mismatch (P.read ω.2.2) (P.last ω.2.2) (F.image P.mark)) :
      ∃ c : ℂ, P.amplitudes ψ F ω.2.2 = c • ψ := by
    obtain ⟨c,he⟩ := D.scalar (P.valid _ _) hg
    refine ⟨c, ?_⟩
    rw [amplitudes, he]
    conv => rhs; rw [← hc]
    funext ⟨q,a⟩
    rw [act_apply, Pi.smul_apply, act_apply, smul_mulVec, Pi.smul_apply]
  by_contra! hh
  obtain ⟨c,hc⟩ := h _ hh.1
  obtain ⟨d,hd⟩ := h _ hh.2
  apply hn
  rw [weight, hc, hd, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, hz,
    smul_zero, smul_zero]

/-- **Coherent memory with exponent equal to the original CSS distance.**
The exact mask hypothesis `hv` and normalization concern the actual noisy
implementation. A reference system of any finite dimension is allowed.
The ideal terminal syndrome is part of the recovery. -/
theorem traceDistance_le {w c k d : ℕ} {η u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ)
    (hn : mass (∑ F, P.amplitudes ψ F) = 1) (hv : Bounded (P.amplitudes ψ) η)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ pairBudget (2 * degree w w c c) k u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (P.output ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  apply traceDistance_le_of_centered_test hψ (hermitian _) ((trace_state _).trans hn)
  intro H hH h0
  rw [← sum_weight]
  exact D.paired_bound P.mark (fun ω : Paths L R => ω.1) (fun ω => ω.2.1)
    (fun ω => P.read ω.2.2) (fun ω => P.last ω.2.2) hd hwA hwB hcA hcB hk
    (hv.cylinder hη hH (near P.mark) (fun y => D.report (P.read y) (P.last y)))
    (P.supports (H := H) (ψ := ψ)) (P.mismatched hc h0) hu hu' hb hz hz' hη ha

end Execution

end

end PermutationCat.Quantum
