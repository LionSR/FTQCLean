/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.BadBlocks
import FTQCLean.FT.Noise.BlockMarginal
import FTQCLean.Stabilizer.LDPC.ErasureClusters
import FTQCLean.Stabilizer.LDPC.GallagerOuter

/-!
# Amplifying one reliable finite stabilizer code with sparse checks

A physical loss process need only admit a dominating internal model
driven by disjoint groups of triggers. Erasures can cross block
boundaries. The decoder needs to see neither the triggers nor the bad
blocks. The degree and weight cost depends on the inner block length
and the rate gap of the outer code, never on the number of blocks.
-/

open Finset SmallSetFlip GallagerOuter StabCode

namespace PatternLoss

variable {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Finite γ] [DecidableEq γ]
  {m r t : ℕ} {T : StabCode (Fin m)}

/-- Each test acts on its own triggers. Unused triggers may affect the
physical erasures but do not enter this upper bound on failed blocks. -/
private theorem local_failures (e : γ × β ↪ α) (p : α → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (inner : Finset β → Finset (Fin m)) {δ : ℝ}
    (h : ∀ i, erasureFailure inner T (faultWeight (fun j => p (e (i, j)))) ≤ δ) :
    ∃ B : Finset α → Finset γ, IsLocalStochasticSet (faultWeight p) B δ ∧
      ∀ A, ∀ i ∉ B A, T.CorrectsErasure (inner (univ.filter fun j => e (i, j) ∈ A)) := by
  classical
  let _ := Fintype.ofFinite γ
  let P (A : Finset β) := ¬ T.CorrectsErasure (inner A)
  let B (A : Finset α) := univ.filter fun i => P (univ.filter fun j => e (i, j) ∈ A)
  refine ⟨B, fun C => ?_, ?_⟩
  · have he := sum_faultWeight_block_events e p (fun _ => P) C
    have he' : (∑ A with C ⊆ B A, faultWeight p A) =
        ∏ i ∈ C, erasureFailure inner T (faultWeight fun j => p (e (i, j))) := by
      refine Eq.trans ?_ he
      refine sum_congr ?_ fun _ _ => rfl
      ext A
      simp [B, subset_iff]
    rw [he', ← prod_const]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun A _ =>
      faultWeight_nonneg (fun j => hp (e (i, j))) (fun j => hp' (e (i, j))) A) (fun i _ => h i)
  intro A i hi
  exact not_not.mp (fun h' => hi (mem_filter.mpr ⟨mem_univ _, h'⟩))

/-- Inner failure budget. The added one makes the formula work also
for a degree-zero graph. -/
noncomputable def blockBudget (r : ℕ) : ℝ :=
  (1 / 2) / (1 + Real.exp 1 * ((r + r : ℕ) * ((r + 14 - 1 : ℕ) : ℝ)))

theorem blockBudget_pos (r : ℕ) : 0 < blockBudget r := by
  unfold blockBudget
  positivity

/-- **Finite sparse amplification.** At scale t both check parameters
are bounded by 2rm, the distance is at least t+1, and the failure
probability is at most one half to the t+1 per outer site. -/
theorem sparse_blocks (hr : 14 ≤ r) (hm : 0 < m)
    (loss : Finset α → Finset ι) (p : α → ℝ) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (a : Sites r t × Fin m ↪ ι) (e : Sites r t × β ↪ α)
    (inner : Finset β → Finset (Fin m))
    (hd : ∀ A i, (univ.filter fun j => a (i, j) ∈ loss A) ⊆
      inner (univ.filter fun j => e (i, j) ∈ A))
    (h : ∀ i, erasureFailure inner T (faultWeight (fun j => p (e (i, j)))) ≤ blockBudget r) :
    ∃ W : StabCode ι, W.HasBoundedChecks (2 * r * m) (2 * r * m) ∧
      payload r * t ^ 2 * T.numLogical ≤ W.numLogical ∧ W.DistGE (t + 1) ∧
      erasureFailure loss W (faultWeight p) ≤
        ((size r * t ^ 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by
  obtain ⟨B, hB, hc⟩ := local_failures e p hp hp' inner h
  obtain ⟨A, ha, hk, hd'⟩ := exists_code hr t
  have hw := faultWeight_nonneg hp hp'
  obtain ⟨W, hW, hK, hD, he⟩ := sparse_reduction loss hw a ha (by omega)
    hd' T.distGE_one B (fun Z i hi => LocalCode.correctsErasure_of_subset (hd Z i) (hc Z i hi))
  have hpos : 1 ≤ 2 * r * m := Nat.mul_pos (by omega) hm
  refine ⟨W, hW.mono ?_ ?_, ?_, by simpa using hD, he.trans ?_⟩
  · rw [Fintype.card_fin]
    exact max_le (Nat.mul_le_mul_right _ (by omega)) hpos
  · have heq : T.rank + T.numLogical = m := by simpa using T.rank_add_numLogical
    have hr' : 1 ≤ r + r := by omega
    refine max_le ?_ hpos
    rw [two_mul, Nat.mul_comm (r + r)]
    calc
      _ ≤ T.rank * (r + r) + T.numLogical * (r + r) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hr') _
      _ = _ := by rw [← Nat.add_mul, heq]
  · rw [hK]
    exact Nat.mul_le_mul_right _ hk
  have hp₀ := (blockBudget_pos r).le
  have hmul : (1 + Real.exp 1 * ((r + r : ℕ) * ((r + 14 - 1 : ℕ) : ℝ))) *
      blockBudget r = 1 / 2 := by
    rw [blockBudget, mul_div_cancel₀ _ (by positivity)]
  rw [add_mul, one_mul] at hmul
  have h₁ : blockBudget r ≤ 1 / 2 := by
    rw [← hmul]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ := ha.erasure_le_pow hd' (by omega) hp₀ hw hB h₁ (by linarith only [hmul, hp₀])
  rw [card_sites] at h₂
  exact h₂

end PatternLoss
