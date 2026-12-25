/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.CharKernel
import FTQCLean.FT.Sweep.HistoryBound
import FTQCLean.FT.VacuumRealization
import FTQCLean.FT.UnionCover

/-!
# The two-sided expansion of the state with the vacuum kernel

At a fixed classical field, the state of the data qubits with the vacuum kernel is
`∑_{S, Φ, Φ'} Y(S, Φ, Φ')`: the sets `S` of edges of the expansion `∏_e (1 + E_e)` of the kernel,
and the fault paths `Φ` of the ket and `Φ'` of the bra (`docs/research/noncommuting_bath_proof.md`,
Lemma 4). Every term is a combination of pairs of noisy circuits with their faults in
`loc S ∪ Φ ∪ Φ'` and the forced locations (`Y_mem_twoSpan`). The sums over the terms with
`loc S ⊇ Q₁`, `Φ ⊇ Q₂`, `Φ' ⊇ Q₃` have trace norm at most `(q_v e^{q_v²})^#Q₁ p^#Q₂ p^#Q₃`
(`traceNorm_Ysum_le`, Lemmas 5 and 6), so the sums over the terms whose locations cover `Q` have
trace norm at most `((1 + q_v e^{q_v²}) (1 + p)² − 1)^#Q` (Lemma 7).
-/

open Finset Matrix Complex HistoryState
open scoped InnerProductSpace

namespace HistoryState

variable {α : Type*}

theorem gammaForm_add_right (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' a b : Hist α) :
    gammaForm Γ a' (a + b) = gammaForm Γ a' a + gammaForm Γ a' b := by
  unfold gammaForm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w' _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by ring) fun _ _ _ => by ring]

theorem gammaForm_add_left (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' b' a : Hist α) :
    gammaForm Γ (a' + b') a = gammaForm Γ a' a + gammaForm Γ b' a := by
  unfold gammaForm
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ => by rw [star_add]; ring]

theorem gammaForm_zero_right (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' : Hist α) :
    gammaForm Γ a' 0 = 0 := by
  simp [gammaForm]

theorem gammaForm_zero_left (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a : Hist α) :
    gammaForm Γ 0 a = 0 := by
  simp [gammaForm]

theorem gammaForm_kernel_add (Γ Γ' : FreeMonoid α → FreeMonoid α → ℂ) (a' a : Hist α) :
    gammaForm (fun w w' => Γ w w' + Γ' w w') a' a = gammaForm Γ a' a + gammaForm Γ' a' a := by
  unfold gammaForm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w' _ => ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun w _ => by ring

theorem gammaForm_kernel_smul (c : ℂ) (Γ : FreeMonoid α → FreeMonoid α → ℂ) (a' a : Hist α) :
    gammaForm (fun w w' => c * Γ w w') a' a = c * gammaForm Γ a' a := by
  unfold gammaForm
  simp only [Finsupp.sum, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gammaForm_kernel_zero (a' a : Hist α) : gammaForm (fun _ _ => 0) a' a = 0 := by
  simp [gammaForm]

variable {K N M : Type*} [Fintype K] [Fintype M]

theorem pairHist_kernel_add (Γ Γ' : FreeMonoid α → FreeMonoid α → ℂ)
    (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist (fun w w' => Γ w w' + Γ' w w') A A' v = pairHist Γ A A' v + pairHist Γ' A A' v := by
  ext y y'
  simp only [pairHist, Matrix.add_apply, Matrix.sum_apply, of_apply, gammaForm_kernel_add,
    mul_add, sum_add_distrib]

theorem pairHist_kernel_smul (c : ℂ) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist (fun w w' => c * Γ w w') A A' v = c • pairHist Γ A A' v := by
  ext y y'
  simp only [pairHist, Matrix.smul_apply, Matrix.sum_apply, of_apply, gammaForm_kernel_smul,
    smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairHist_kernel_sum {ι : Type*} (s : Finset ι) (Γ : ι → FreeMonoid α → FreeMonoid α → ℂ)
    (A A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist (fun w w' => ∑ i ∈ s, Γ i w w') A A' v = ∑ i ∈ s, pairHist (Γ i) A A' v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y y'
    simp [pairHist, gammaForm_kernel_zero]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [pairHist_kernel_add, ih]

theorem pairHist_add_left (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A B A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ (A + B) A' v = pairHist Γ A A' v + pairHist Γ B A' v := by
  ext y y'
  simp only [pairHist, Matrix.add_apply, Matrix.sum_apply, of_apply, Pi.add_apply,
    gammaForm_add_right, mul_add, sum_add_distrib]

theorem pairHist_add_right (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A A' B' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ A (A' + B') v = pairHist Γ A A' v + pairHist Γ A B' v := by
  ext y y'
  simp only [pairHist, Matrix.add_apply, Matrix.sum_apply, of_apply, Pi.add_apply,
    gammaForm_add_left, mul_add, sum_add_distrib]

theorem pairHist_sum_left {ι : Type*} (s : Finset ι) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A : ι → K → Matrix N M (Hist α)) (A' : K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ (fun k => ∑ i ∈ s, A i k) A' v = ∑ i ∈ s, pairHist Γ (A i) A' v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y y'
    simp [pairHist, gammaForm_zero_right]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [show (fun k => A i k + ∑ j ∈ s, A j k) = A i + fun k => ∑ j ∈ s, A j k from rfl,
      pairHist_add_left, ih]

theorem pairHist_sum_right {ι : Type*} (s : Finset ι) (Γ : FreeMonoid α → FreeMonoid α → ℂ)
    (A : K → Matrix N M (Hist α)) (A' : ι → K → Matrix N M (Hist α)) (v : M → ℂ) :
    pairHist Γ A (fun k => ∑ i ∈ s, A' i k) v = ∑ i ∈ s, pairHist Γ A (A' i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext y y'
    simp [pairHist, gammaForm_zero_left]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [show (fun k => A' i k + ∑ j ∈ s, A' j k) = A' i + fun k => ∑ j ∈ s, A' j k from rfl,
      pairHist_add_right, ih]

end HistoryState

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant WeylDephasing
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The factor `E_e = e^{u_e} − 1` of an edge as a kernel on words. -/
noncomputable def edgeK (f : Fin T × Slot L → H) (e : Finset (Fin T × Slot L))
    (w w' : FreeMonoid (Letter L T)) : ℂ :=
  cexp (edgeExp f e (bitsOf w) (bitsOf w')) - 1

/-- **The vacuum kernel is the sum over the sets of edges** of the products of their factors. -/
theorem vacKernel_eq_sum (f : Fin T × Slot L → H) {w w' : FreeMonoid (Letter L T)}
    (hw : IsCanon w) (hw' : IsCanon w') :
    vacKernel (letterCoupling f) w w' = ∑ S ∈ (edges L T).powerset, ∏ e ∈ S, edgeK f e w w' := by
  rw [vacKernel_edges f hw hw', ← prod_one_add]
  exact prod_congr rfl fun e _ => by rw [edgeK]; ring

/-- **The sum over the sets of edges that cover `Q`** is the kernel of the covering sets of the
edges touching `Q` times the vacuum kernel of the couplings with those of `Q` set to `0`. -/
theorem sum_cover_eq (f : Fin T × Slot L → H) (Q : Finset (Fin T × Slot L))
    {w w' : FreeMonoid (Letter L T)} (hw : IsCanon w) (hw' : IsCanon w') :
    ∑ S ∈ (edges L T).powerset with Q ⊆ S.biUnion id, ∏ e ∈ S, edgeK f e w w' =
      coverKernel f Q w w' * vacKernel (letterCoupling (restrictTo f Q)) w w' := by
  classical
  set A := touchEdges (L := L) (T := T) Q
  set B := (edges L T).filter (Disjoint · Q)
  have hAB : A ∪ B = edges L T := by
    rw [union_comm]
    exact filter_union_filter_not_eq _ _
  have hd : Disjoint A B := disjoint_filter_filter_not _ _ _ |>.symm
  rw [vacKernel_restrict f Q hw hw', coverKernel, sum_mul]
  have hB : ∏ e ∈ B, cexp (edgeExp f e (bitsOf w) (bitsOf w')) =
      ∑ S ∈ B.powerset, ∏ e ∈ S, edgeK f e w w' := by
    rw [← prod_one_add]
    exact prod_congr rfl fun e _ => by rw [edgeK]; ring
  rw [hB]
  simp only [mul_sum]
  have h1 := PeriodAmplitudes.sum_powerset_disjoint (Q := ∅) hd (empty_subset _)
    (fun S S' => if Q ⊆ S.biUnion id then (∏ e ∈ S, edgeK f e w w') * ∏ e ∈ S', edgeK f e w w'
      else 0)
  simp only [empty_subset, filter_true_of_mem, empty_inter, implies_true] at h1
  rw [hAB] at h1
  have hS : ∀ S ∈ (edges L T).powerset, (if Q ⊆ S.biUnion id then ∏ e ∈ S, edgeK f e w w' else 0) =
      if Q ⊆ (S ∩ A).biUnion id then (∏ e ∈ S ∩ A, edgeK f e w w') * ∏ e ∈ S ∩ B, edgeK f e w w'
        else 0 := by
    intro S hS
    have e1 : S = S ∩ A ∪ S ∩ B := by
      rw [← inter_union_distrib_left, hAB, inter_eq_left.2 (mem_powerset.1 hS)]
    have hdS : Disjoint (S ∩ A) (S ∩ B) := hd.mono inter_subset_right inter_subset_right
    have hQB : Disjoint Q ((S ∩ B).biUnion id) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun e he => ?_
      exact (mem_filter.1 (mem_inter.1 he).2).2.symm
    have hiff : Q ⊆ S.biUnion id ↔ Q ⊆ (S ∩ A).biUnion id := by
      conv_lhs => rw [e1, union_biUnion]
      constructor
      · intro h x hx
        rcases mem_union.1 (h hx) with h' | h'
        · exact h'
        · exact absurd h' (Finset.disjoint_left.1 hQB hx)
      · exact fun h => h.trans subset_union_left
    rw [← prod_union hdS, ← e1]
    simp only [hiff]
  rw [sum_filter, sum_congr rfl hS, h1, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs
  · rfl
  · simp

end LocalDecoder.Sweep.Circuit
