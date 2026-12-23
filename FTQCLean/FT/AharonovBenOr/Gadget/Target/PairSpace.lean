/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.RecoverySpace

/-!
# Recovery of entangled blocks with no common support hypothesis

The incoming amplitude can be a coherent sum over different column
sets. The same holds for each of the two independently wired physical
recovery matrices. The output weight depends only on fresh faults.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RecoveryFaultSets JointExtractionFault JointPhaseExtractionFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {R : Type}

local notation "U" => JointExtractionFault.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "Op" => Matrix U U ℂ
local notation "Env" => OtherPorts I p

noncomputable local instance tierEnv : Fintype Env := inferInstance

/-- Weight bound for an amplitude, distinct from a single known set. -/
def tier (n : ℕ) (ψ : R × W → ℂ) : Submodule ℂ (R × W → ℂ) :=
  ⨆ D : {D : Finset I // D.card ≤ n}, pairSpan D.val ψ

theorem mem_tier {n : ℕ} {D : Finset I} {ψ v : R × W → ℂ}
    (h : D.card ≤ n) (hv : v ∈ pairSpan D ψ) : v ∈ tier n ψ :=
  Submodule.mem_iSup_of_mem (⟨D, h⟩ : {D : Finset I // D.card ≤ n}) hv

theorem tier_ideal (n : ℕ) (ψ : R × W → ℂ) : ψ ∈ tier n ψ :=
  mem_tier (by simp : (∅ : Finset I).card ≤ n) (ideal_mem _ _)

theorem tier_induction {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {ψ v : R × W → ℂ} (hv : v ∈ tier n ψ) (L : (R × W → ℂ) →ₗ[ℂ] V)
    (M : Submodule ℂ V) (h : ∀ D : Finset I, D.card ≤ n →
      ∀ u ∈ pairSpan D ψ, L u ∈ M) : L v ∈ M := by
  change v ∈ M.comap L
  have hsub : tier n ψ ≤ M.comap L := by
    unfold tier
    refine iSup_le ?_
    intro D u hu
    exact h _ D.property u hu
  exact hsub hv

def coupled (A B : Op) : Matrix W W ℂ := Matrix.of fun y x =>
  A (fun i => y (none, i)) (fun i => x (none, i)) *
    B (fun i => y (some (), i)) (fun i => x (some (), i))

def together (A B : KrausFamily U U) : KrausFamily W W :=
  ⟨A.Index × B.Index, fun a => coupled (A.op a.1) (B.op a.2)⟩

private def extra (A : Op) : Matrix (Unit × U) U ℂ := A.submatrix Prod.snd id

private theorem extra_gram (A : Op) : (extra A)ᴴ * extra A = Aᴴ * A := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

theorem together_tp {A B : KrausFamily U U} (hA : A.IsTP) (hB : B.IsTP) :
    (together A B).IsTP := by
  have ha : ∑ i, (extra (A.op i))ᴴ * extra (A.op i) = 1 := by
    simp_rw [extra_gram]
    exact hA
  have hb : ∑ i, (extra (B.op i))ᴴ * extra (B.op i) = 1 := by
    simp_rw [extra_gram]
    exact hB
  have h := pairRecoveryOperator_complete _ _ ha hb
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] at h
  change ∑ a : A.Index × B.Index, (coupled (A.op a.1) (B.op a.2))ᴴ *
    coupled (A.op a.1) (B.op a.2) = 1
  rw [Fintype.sum_prod_type]
  exact h

def coupledLeft (B : Op) : Op →ₗ[ℂ] Matrix W W ℂ where
  toFun A := coupled A B
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; exact mul_assoc _ _ _

def coupledRight (A : Op) : Op →ₗ[ℂ] Matrix W W ℂ where
  toFun B := coupled A B
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' _ _ := by ext; exact mul_left_comm _ _ _

def actOn (v : R × W → ℂ) : Matrix W W ℂ →ₗ[ℂ] (R × W → ℂ) where
  toFun M := onPair M v
  map_add' _ _ := by
    funext y
    exact congrFun (Matrix.add_mulVec _ _ _) y.2
  map_smul' _ _ := by
    funext y
    exact congrFun (Matrix.smul_mulVec _ _ _) y.2

namespace PolynomialFrame

variable (f : PolynomialFrame I p) {w : Waits I p}

theorem pieceFits {j : Bool} (k : Piece (f.schedule w j)) {D : Finset I}
    (hd : D.card ≤ f.budget) (hk : k.masks.charge ≤ f.budget) :
    k.masks.InputFits D (2 * f.budget) (2 * f.budget) := by
  have hm := k.masks.terminal_le_charge.trans hk
  have h (E : Finset I) (he : E ⊆ k.masks.terminal) : (D ∪ E).card ≤ 2 * f.budget :=
    (card_union_le _ _).trans ((Nat.add_le_add hd ((card_le_card he).trans hm)).trans
      (by omega))
  exact ⟨h _ k.masks.ditExtract_subset_terminal, h _ k.masks.beforePhaseTail_subset_terminal⟩

theorem pieceResponse {j : Bool} (k : Piece (f.schedule w j)) {D : Finset I}
    (hd : D.card ≤ f.budget) (hk : k.masks.charge ≤ f.budget)
    (e z : U) (he : wordSupport e ⊆ D) (hz : wordSupport z ⊆ D) :
    Nonempty (LocalResponse (ZMod p) (Env × Env)
      (SupportedLabels (p := p) k.masks.terminal) k.masks.terminal
      (polynomialLabelKet f.points f.nz f.degree) (k.full f.weights e z)) := by
  have hf := f.pieceFits k hd hk
  exact selectedRecovery_localResponse k.dx k.tx k.dz k.tz f.weights e z
    k.ditReserve k.phaseReserve
    (earlierRaw k.x) (earlierRaw k.z) (hf.ditBudget he) f.dit_dist
    (hf.phaseBudget_le hz) f.phase_dist _ f.dit_support f.phase_support

set_option maxHeartbeats 800000 in
-- Simultaneous amplitude calculation for both sides on a fixed incoming support.
theorem piece_pair (a : Piece (f.schedule w false)) (b : Piece (f.schedule w true))
    {D : Finset I} (hd : D.card ≤ f.budget)
    (ha : a.masks.charge ≤ f.budget) (hb : b.masks.charge ≤ f.budget)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D (f.code ψ)) :
    onPair (coupled (a.op f.weights) (b.op f.weights)) u ∈
      pairSpan (a.masks.terminal ∪ b.masks.terminal) (f.code ψ) := by
  let L := a.full f.weights 0 0
  let N := b.full f.weights 0 0
  let v : (R × Unit) × W → ℂ := fun y => u (y.1.1, y.2)
  have hv : RecordedPairSpan D (f.code ψ) v := fun _ => hu
  have hre : RecordedPairSpan (a.masks.terminal ∪ b.masks.terminal) (f.code ψ)
      (appendPairRecovery L N v) := by
    apply appendPairRecovery_recordedSpan _ _ hv
    apply applyLocalPair_spanGenerator
    intro x z y t hx hz hy ht
    dsimp only [L, N]
    rw [Piece.mul, Piece.mul]
    exact pairedSpan_of_ownedResponses f.points f.nz f.degree
      (f.pieceResponse a hd ha x z hx hz) (f.pieceResponse b hd hb y t hy ht) ψ
  have he : onPair (coupled (a.op f.weights) (b.op f.weights)) u =
      fun y => appendPairRecovery L N v ((y.1, ((), (a.x, a.z), (b.x, b.z))), y.2) := by
    funext y
    exact pairRecoveryOperator_onPair L N (a.x, a.z) (b.x, b.z) u y.1 y.2
  rw [he]
  exact hre ((), (a.x, a.z), (b.x, b.z))

/-- The two coherent expansions need not share a support or depend
on the incoming amplitude in any way. -/
theorem coupled_tier {A B : Op} {a b : ℕ}
    (hA : A ∈ blockSpace (f.schedule w false) f.weights a)
    (hB : B ∈ blockSpace (f.schedule w true) f.weights b)
    (hab : a + b ≤ f.budget) (ψ : R × Q → ℂ) {u : R × W → ℂ}
    (hu : u ∈ tier f.budget (f.code ψ)) :
    onPair (coupled A B) u ∈ tier (a + b) (f.code ψ) := by
  apply tier_induction hu
  intro D hd v hv
  let M := tier (a + b) (f.code ψ)
  change A ∈ M.comap ((actOn v).comp (coupledLeft B))
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨g, hg, rfl⟩
  change B ∈ M.comap ((actOn v).comp (coupledRight (g.op f.weights)))
  refine (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨k, hk, rfl⟩
  have h := f.piece_pair g k hd (by omega) (by omega) ψ hv
  exact mem_tier ((card_union_le _ _).trans (Nat.add_le_add
    (g.masks.terminal_le_charge.trans hg) (k.masks.terminal_le_charge.trans hk))) h

end PolynomialFrame
end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
