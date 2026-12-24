import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFeedbackCircuit

open scoped Polynomial Matrix
open Polynomial FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.FeedbackCircuit FTQCLean.AharonovBenOr.FeedbackGate

namespace AharonovBenOrPolynomialFeedbackCircuitTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev F := ZMod 5
private abbrev W := Fin 4 → F
private def nodes (i : Fin 4) : F := i.val + 1
private theorem nodes_inj : Function.Injective nodes := by decide
private noncomputable def C := reedSolomon nodes 2
private def errorWord : W := Pi.single 0 1

private theorem leader_error : correctionLeader C errorWord = errorWord := by
  apply correctionLeader_eq_error C errorWord errorWord (by simp)
  apply reedSolomon_correctable_radius nodes nodes_inj (by decide : 1 ≤ 2) (by decide)
  change 2 * hammingNorm errorWord ≤ Fintype.card (Fin 4) - 2
  rw [show hammingNorm errorWord = 1 from hammingNorm_single _ one_ne_zero]
  decide

/- All data and work sites start and end zero. The nonzero raw record is
retained exactly after the synthesized full-table correction. -/
example :
    schedulePerm (correctionSchedule C) (clean errorWord errorWord) =
      clean 0 errorWord := by
  rw [correctionSchedule_apply, leader_error, sub_self]

/- A nonmatching raw word leaves the data unchanged through the addressed
row, including all workspace uncomputation. -/
example : schedulePerm (rowSchedule errorWord (-errorWord)) (clean 0 (0 : W)) = clean 0 0 := by
  have hne : (0 : W) ≠ errorWord := by decide
  rw [rowSchedule_apply, ite_eq_right hne, add_zero]

private theorem leader_zero : correctionLeader C 0 = 0 := by
  apply correctionLeader_eq_error C 0 0 (by simp)
  apply reedSolomon_correctable_radius nodes nodes_inj (by decide : 1 ≤ 2) (by decide)
  simp

private abbrev Joint := FeedbackBasis Bool (Fin 4) 5

private def coherentInput (s : Joint) : ℂ :=
  if s = ((false, errorWord), errorWord) ∨ s = ((true, 0), 0) then 1 else 0

/- Keep the off-diagonal term between two different retained raw
records, correlated with different reference labels, after discarding
the zero workspace of the synthesized feedback. -/
example : scheduledFeedbackChannel C (Matrix.vecMulVec coherentInput (star coherentInput))
    ((false, 0), errorWord) ((true, 0), 0) = 1 := by
  rw [scheduledFeedbackChannel_eq, KrausFamily.map_single, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  simp only [Matrix.vecMulVec_apply, FTQCLean.ReversibleArithmetic.forwardMatrix_mulVec,
    Pi.star_apply]
  change coherentInput ((false, 0 + correctionLeader C errorWord), errorWord) *
    star (coherentInput ((true, 0 + correctionLeader C 0), 0)) = 1
  simp [leader_error, leader_zero, coherentInput]

private def quadratic : W := fun i => nodes i ^ 2

private theorem quadratic_mem : quadratic ∈ reedSolomon nodes 3 := by
  refine mem_reedSolomon.mpr ⟨X ^ 2, ?_, fun i => ?_⟩
  · rw [degree_X_pow]
    decide
  · simp [quadratic]

private theorem quadratic_not_mem : quadratic ∉ C := by
  intro h
  obtain ⟨g, hg, hv⟩ := mem_reedSolomon.mp h
  have hgd : g.natDegree < 4 := by
    by_cases hzero : g = 0
    · simp [hzero]
    · exact ((natDegree_lt_iff_degree_lt hzero).mpr hg).trans (by decide)
  have heq := eq_of_natDegree_lt_card_of_eval_eq g (X ^ 2) nodes_inj
    (fun i => by simpa [quadratic] using hv i) (by
      rw [Fintype.card_fin, natDegree_X_pow]
      exact max_lt hgd (by decide))
  rw [heq, degree_X_pow] at hg
  exact (lt_irrefl _) hg

private theorem quadratic_leader_weight : 1 < hammingNorm (correctionLeader C quadratic) := by
  have hcoset := correctionLeader_same_coset C quadratic
  have hmem : correctionLeader C quadratic ∈ reedSolomon nodes 3 := by
    have hm : quadratic - correctionLeader C quadratic ∈ reedSolomon nodes 3 :=
      reedSolomon_mono nodes (by decide : 2 ≤ 3) hcoset
    have h := (reedSolomon nodes 3).sub_mem quadratic_mem hm
    rwa [sub_sub_cancel] at h
  have hne : correctionLeader C quadratic ≠ 0 := by
    intro he
    rw [he, sub_zero] at hcoset
    exact quadratic_not_mem hcoset
  have h := card_lt_hammingNorm_add_of_mem_reedSolomon nodes_inj hmem hne
  rw [Fintype.card_fin] at h
  omega

/- One fault replaces the selector wait on a clean zero raw record.
It applies the actual minimum-weight table row for the quadratic record,
so at least two data coordinates are changed regardless of the tie rule. -/
example :
    let bad := rowWithSelectorShift quadratic (-correctionLeader C quadratic)
      (selectorScale quadratic)
    1 < hammingNorm (fun i => schedulePerm bad (clean 0 (0 : W)) (.data i)) := by
  have hne : (0 : W) ≠ quadratic := by decide
  change 1 < hammingNorm (fun i =>
    schedulePerm (rowWithSelectorShift quadratic (-correctionLeader C quadratic)
      (selectorScale quadratic)) (clean 0 (0 : W)) (.data i))
  have he : (fun i => schedulePerm (rowWithSelectorShift quadratic (-correctionLeader C quadratic)
      (selectorScale quadratic)) (clean 0 (0 : W)) (.data i)) = -correctionLeader C quadratic := by
    funext i
    simpa using rowSelectorFault_data quadratic (-correctionLeader C quadratic) 0 0 hne i
  rw [he, hammingNorm_neg]
  exact quadratic_leader_weight

end AharonovBenOrPolynomialFeedbackCircuitTests
