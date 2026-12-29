/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.LocalCommutant
import FTQCLean.Quantum.Code.Workspace

/-!
# Logical protection under coherent output errors

The radius-`e` ball of a code is the span of all states obtained by
errors on at most `e` sites, allowing arbitrary superpositions of error
locations and codewords. A logical dimension protected at weight
`2*e + q` in the original code is still protected at weight `q` in the
ball. Conversely, at positive weight, the action of every operator in
the ball's local commutant is determined on the ball by its action on
the original code.

For the usual error correction criterion see Gottesman, Corollary 2.8,
and the converse on p. 38. Here the residual commutant can be nontrivial
without correcting the entire logical algebra.
-/

open Matrix Module

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {e r q K : ℕ} {v : (ι → X) → ℂ}
    {B E F : Matrix (ι → X) (ι → X) ℂ}

/-- The space reached by errors on at most `e` sites and their linear combinations. -/
def noiseBall (Q : QCode (ι → X)) (e : ℕ) : QCode (ι → X) :=
  Q.errorSpan (siteErrors (fun _ : ι => X) e)

theorem mem_noiseBall (he : E ∈ siteErrors (fun _ : ι => X) e) (hv : v ∈ Q) :
    E *ᵥ v ∈ Q.noiseBall e :=
  mem_errorSpan he hv

theorem le_noiseBall (Q : QCode (ι → X)) (e : ℕ) : Q ≤ Q.noiseBall e := by
  intro v hv
  simpa only [one_mulVec] using mem_noiseBall (one_mem_siteErrors e) hv

theorem DistGE.protects (hd : Q.DistGE (q + 1)) : Q.Protects q (finrank ℂ Q) :=
  protects_iff.2 ⟨_, Q.logicalDimensionGE_self, hd.commute_logical⟩

/-- Transferring logical protection through any set of errors in the
weight-`e` span costs only twice the radius. -/
theorem Protects.errorSpan (h : Q.Protects (2 * e + q) K)
    {D : Set (Matrix (ι → X) (ι → X) ℂ)}
    (hd : ∀ E ∈ D, E ∈ siteErrors (fun _ : ι => X) e) :
    (Q.errorSpan D).Protects q K := by
  apply LogicalDimensionGE.errorSpan (D := D) h
    (T := {H : Matrix (ι → X) (ι → X) ℂ | H.opWeight ≤ q}) (by simp)
  intro H hH E he F hf B hb
  apply commute_siteErrors hb
  rw [show 2 * e + q = e + q + e by omega]
  exact mul_mem_siteErrors (mul_mem_siteErrors (conjTranspose_mem_siteErrors (hd E he))
    (mem_siteErrors_of_opWeight_le hH)) (hd F hf)

/-- **Uniform coherent noise budget.** There is no cost for the number
of allowed error locations or for degeneracies between error images. -/
theorem Protects.noiseBall (h : Q.Protects (2 * e + q) K) :
    (Q.noiseBall e).Protects q K :=
  Protects.errorSpan h (fun _ he => he)

private theorem commute_on_step (hB : B ∈ (Q.noiseBall e).localCommutant q) (hv : v ∈ Q)
    {a b : ℕ} (ha : a ≤ q) (hab : a + b ≤ e)
    (he : E ∈ siteErrors (fun _ : ι => X) a) (hf : F ∈ siteErrors (fun _ : ι => X) b) :
    B *ᵥ (E *ᵥ (F *ᵥ v)) = E *ᵥ (B *ᵥ (F *ᵥ v)) := by
  rw [siteErrors_eq_span] at he
  induction he using Submodule.span_induction with
  | mem E hw =>
    refine commute_on_transition hB (le_trans hw ha)
      (mem_noiseBall (siteErrors_mono (by omega) hf) hv) ?_
    rw [mulVec_mulVec]
    exact mem_noiseBall (siteErrors_mono hab
      (mul_mem_siteErrors (mem_siteErrors_of_opWeight_le hw) hf)) hv
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mulVec, mulVec_add, hx, hy, add_mulVec]
  | smul _ _ _ hx => rw [smul_mulVec, mulVec_smul, hx, smul_mulVec]

/-- Every logical action commuting with the compressed single-site
errors propagates through the entire ball, even when the site error
acting on a given word is nonunitary. -/
theorem commute_on_noiseBall (hB : B ∈ (Q.noiseBall e).localCommutant q) (hq : 0 < q)
    (hv : v ∈ Q) (he : E ∈ siteErrors (fun _ : ι => X) e) :
    B *ᵥ (E *ᵥ v) = E *ᵥ (B *ᵥ v) := by
  suffices ∀ r ≤ e, ∀ F ∈ siteErrors (fun _ : ι => X) r,
      B *ᵥ (F *ᵥ v) = F *ᵥ (B *ᵥ v) from this e le_rfl E he
  intro r
  induction r with
  | zero =>
    intro hr F hf
    simpa only [one_mulVec] using commute_on_step hB hv (Nat.zero_le q) (by omega) hf
      (one_mem_siteErrors 0)
  | succ r ih =>
    intro hr F hf
    rw [add_comm] at hf
    have hh := siteErrors_add_le_span_mul 1 r hf
    clear hf
    induction hh using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨P, hp, R, hR, rfl⟩ := hm
      rw [← mulVec_mulVec, ← mulVec_mulVec, commute_on_step hB hv hq
        (by omega) (conjTranspose_mem_siteErrors hp) hR, ih (by omega) R hR]
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mulVec, mulVec_add, hx, hy, add_mulVec]
    | smul _ _ _ hx => rw [smul_mulVec, mulVec_smul, hx, smul_mulVec]

end QCode
