/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.Witness
import FTQCLean.FT.AlgorithmicFT.Propagation
import FTQCLean.FT.Counting.Peierls

/-!
# A local-stochastic threshold for the toric extraction circuit

The noise distribution is on occupied physical locations. Pauli and readout
labels may be correlated with the support and with one another. The reference
estimate minimizes the number of charged locations given the full record.
The storage experiment starts encoded and includes a perfect terminal readout.
-/

open Finset Filter

namespace Toric.Extraction

variable {L T : ℕ}

/-- A record-only reference estimate. Choose a minimum-count preimage on
attainable records and the empty assignment on all other inputs. -/
noncomputable def referenceEstimate (hL : 2 ≤ L) (T : ℕ) (rs : List (Anc L → F2)) :
    FaultAssignment L T := by
  classical
  exact if h : ∃ A : FaultAssignment L T, records hL (assignedRounds A) 1 = rs then
    (exists_minimum_assignment hL h.choose).choose else emptyAssignment L T

theorem referenceEstimate_spec (hL : 2 ≤ L) (A : FaultAssignment L T) :
    let r := records hL (assignedRounds A) 1
    let B := referenceEstimate hL T r
    records hL (assignedRounds B) 1 = r ∧
      ∀ F : FaultAssignment L T, records hL (assignedRounds F) 1 = r →
        occupied B univ ≤ occupied F univ := by
  classical
  let r := records hL (assignedRounds A) 1
  have h : ∃ F : FaultAssignment L T, records hL (assignedRounds F) 1 = r := ⟨A,rfl⟩
  dsimp only
  rw [referenceEstimate, dite_eq_left h]
  obtain ⟨fit,minimum⟩ := (exists_minimum_assignment hL h.choose).choose_spec
  exact ⟨fit.trans h.choose_spec, fun F eq => minimum F (eq.trans h.choose_spec.symm)⟩

/-- Hardware fault support, counting a CNOT once for its full two-output label. -/
def occupiedSites (A : FaultAssignment L T) : Finset (ChargedLocation L T) :=
  univ.filter fun i => (A i).isSome

theorem occupied_inter (A : FaultAssignment L T) (C : Finset (ChargedLocation L T)) :
    (C ∩ occupiedSites A).card = occupied A C := by
  unfold occupied
  congr 1
  ext i
  simp [occupiedSites]

/-- Probability mass of each occupied location set under a finite ensemble
of labelled histories. -/
noncomputable def supportLaw {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T)
    (w : Ω → ℝ) (S : Finset (ChargedLocation L T)) : ℝ :=
  ∑ ω with occupiedSites (A ω) = S, w ω

/-- Failure of the physical data recovery up to a scalar and a stabilizer. -/
noncomputable def circuitFailureMass (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A : Ω → FaultAssignment L T) (w : Ω → ℝ) : ℝ := by
  classical
  exact ∑ ω with CircuitLogicalFailure hL (A ω)
    (referenceEstimate hL T (records hL (assignedRounds (A ω)) 1)), w ω

/-- Finite-size joint Pauli memory bound for local-stochastic hardware supports.
The ratio uses the proved degree bound of the physical detector overlap graph. -/
theorem circuitFailureMass_le (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {p : ℝ}
    (noise : IsLocalStochastic (supportLaw A w) (fun _ => p))
    (hr : 2 * Real.exp 1 * 115200 * Real.sqrt p < 1) :
    circuitFailureMass hL A w ≤
      (Fintype.card (ChargedLocation L T) : ℝ) / (Real.exp 1 * 115200) *
      (2 * Real.exp 1 * 115200 * Real.sqrt p) ^ L /
      (1 - 2 * Real.exp 1 * 115200 * Real.sqrt p) := by
  classical
  let G := detectorOverlap hL T
  let bad (S : Finset (ChargedLocation L T)) :=
    ∃ C : Finset (ChargedLocation L T), L ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ 2 * (C ∩ S).card
  have sub (ω : Ω) (fail : CircuitLogicalFailure hL (A ω)
      (referenceEstimate hL T (records hL (assignedRounds (A ω)) 1))) :
      bad (occupiedSites (A ω)) := by
    obtain ⟨fit,minimum⟩ := referenceEstimate_spec hL (A ω)
    obtain ⟨C,conn,_,_,_,large,half⟩ := exists_connected_circuit_witness hL _ _ fit.symm
      (fun F eq => minimum F (eq.trans fit)) fail
    exact ⟨C,large,conn,by simpa only [occupied_inter] using half⟩
  calc
    circuitFailureMass hL A w ≤ ∑ ω with bad (occupiedSites (A ω)), w ω := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hw ω)
      intro ω hf
      exact mem_filter.mpr ⟨mem_univ _, sub ω (mem_filter.mp hf).2⟩
    _ = ∑ S with bad S, supportLaw A w S := by
      unfold supportLaw
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ _ := G.prob_exists_halfFaulty_connected_le (Δ := 115200)
      (detectorOverlap_degree_le hL) (by decide) (by omega) noise hr

/-- Geometric suppression dominates the number of charged hardware sites
for any polynomial number of toric memory rounds. -/
theorem charged_geometric_tendsto_zero {T : ℕ → ℕ} {Δ d : ℕ} {r c : ℝ}
    (hΔ : 1 ≤ Δ) (h₀ : 0 ≤ r) (hr : r < 1)
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => (Fintype.card (ChargedLocation (n+2) (T n)) : ℝ) /
      (Real.exp 1 * Δ) * r ^ (n+2) / (1-r)) atTop (nhds 0) := by
  apply AFT.tendsto_zero_of_poly_in_dist (Δ := Δ) (A := 18 * c) (a := d + 2)
    hΔ h₀ hr (fun _ => by positivity)
  · intro n
    calc
      _ ≤ 18 * (T n : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast card_chargedLocation_le
      _ ≤ 18 * (c * ((n + 2 : ℕ) : ℝ) ^ d) * ((n + 2 : ℕ) : ℝ) ^ 2 := by
        gcongr
        exact time n
      _ = _ := by rw [pow_add]; ring
  · exact tendsto_add_atTop_nat 2

/-- With polynomially many extraction rounds, the reference decoder's failure
probability tends to zero at every rate below the stated conservative constant.
The finite sample space and distribution of Pauli labels may vary with size. -/
theorem circuitFailureMass_tendsto_zero {T : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (A : ∀ n, Ω n → FaultAssignment (n + 2) (T n)) (w : ∀ n, Ω n → ℝ)
    (hw : ∀ n ω, 0 ≤ w n ω) {p : ℝ} (hp : 0 ≤ p)
    (noise : ∀ n, IsLocalStochastic (supportLaw (A n) (w n)) (fun _ => p))
    (small : p < ((2 * Real.exp 1 * 115200) ^ 2)⁻¹) {c : ℝ} {d : ℕ}
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => circuitFailureMass (L := n + 2) (by omega) (A n) (w n)) atTop (nhds 0) := by
  classical
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 115200) (by decide) hp small
  apply squeeze_zero (fun n => Finset.sum_nonneg fun ω _ => hw n ω)
    (fun n => circuitFailureMass_le (by omega) (A n) (w n) (hw n) (noise n) hr)
  exact charged_geometric_tendsto_zero (Δ := 115200) (by decide) (by positivity) hr time

end Toric.Extraction
