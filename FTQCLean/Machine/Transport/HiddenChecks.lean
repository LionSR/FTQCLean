/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SyndromeLaw
import FTQCLean.Machine.Transport.VisibleChecks
import FTQCLean.Stabilizer.CutPacking

/-!
# The fair bits forced by a masked circuit

A missing check alone has zero expectation on any computational input.
Choose a basis of the checks modulo the visible space. Now every nonidentity
product of the chosen checks has zero expectation. The syndrome on the
chosen coordinates is exactly uniform for every input and Pauli frame.
This gives stochastic domination of the total number of defects.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily Module

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {C : StabCode δ} {G : B → Pauli δ}

/-- Evaluate a function of the final defect count after the record-dependent frame.
The data input is the computational string `x`, with the other atoms initialized by `a`. -/
noncomputable def defectTest [Fintype B] [DecidableEq B] (G : B → Pauli δ)
    (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
    (x : δ → F2) (u : ℕ → ℝ) (m : FlatCircuit A) : ℝ :=
  (corrected m g f a F).defects G x u

namespace MaskedLayer

theorem mix_mul (L : List (MaskedLayer A)) (c : ℝ) (F : FlatCircuit A → ℝ) :
    mix L (fun m => c * F m) = c * mix L F :=
  mix_map L (LinearMap.mul ℝ ℝ c) F

private theorem disjoint_projector (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (T : StabCode δ)
    (ht : Disjoint T.hat (visible L f)) :
    2 ^ T.rank * mix L (fun m => ((corrected m g f a F).adjoint.map T.projector x x).re) = 1 := by
  classical
  let e (P : T) (m : FlatCircuit A) :=
    ((corrected m g f a F).adjoint.map (toMatrix P.val) x x).re
  have he (m : FlatCircuit A) :
      2 ^ T.rank * ((corrected m g f a F).adjoint.map T.projector x x).re = ∑ P, e P m := by
    rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      ← smul_eq_mul, ← Matrix.smul_apply, ← map_smul, T.scaled_projector, map_sum,
      Matrix.sum_apply, Complex.re_sum]
  let I : T := ⟨1, T.toSubgroup.one_mem⟩
  rw [← mix_mul]
  simp only [he]
  rw [mix_sum, sum_eq_single I]
  · have hi (m : FlatCircuit A) (hm : m.MeasHermitian) : e I m = 1 := by
      have ht' : (corrected m g f a F).IsTP := (dataFamily_isTP hm g f a).unframe _
      change ((corrected m g f a F).adjoint.map (toMatrix 1) x x).re = 1
      rw [map_one, ht'.adjoint_one, Matrix.one_apply_eq, Complex.one_re]
    rw [← mix_const L (1 : ℝ)]
    exact le_antisymm (mix_le _ _ _ fun m hm => (hi m hm).le)
      (mix_le _ _ _ fun m hm => (hi m hm).ge)
  · intro P _ hp
    refine basis_eq_zero L g f a F x ?_
    rintro u ⟨w, ⟨hw, he'⟩, hu⟩ h
    exact hp (Subtype.ext (T.eq_one_of_toSymp_eq_zero P.property (Submodule.disjoint_def.mp ht
      _ (StabCode.toSymp_mem_hat P.property) ⟨u, w, h, hu, hw, he'⟩)))
  · simp

/-- A fixed set of the supplied checks is jointly fair. The set works
simultaneously for all basis inputs and all classical Pauli corrections. -/
theorem fair_subset (L : List (MaskedLayer A)) (f : δ ↪ A) (hG : C.IsGeneratedBy G) :
    ∃ J : Finset B, J.card + finrank F2 (checks L f C) = C.rank ∧
      ∀ (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
        (x : δ → F2) (s : J → F2), 2 ^ J.card *
          mix L (fun m => (corrected m g f a F).syndromeLaw (fun j : J => G j) x s) = 1 := by
  obtain ⟨J, T, _, hT, ht, _, hc⟩ := hG.exists_basis_mod (visible L f)
  refine ⟨J, hc, ?_⟩
  intro g a F x s
  obtain ⟨P, rfl⟩ := hT.exists_syndrome_eq s
  simp only [syndromeLaw_eq, hT.isGeneratedBy.syndromeSpace_syndrome,
    ← StabCode.projector_eq_projMatrix]
  have he := hT.card_eq
  rw [Fintype.card_coe] at he
  rw [he, ← StabCode.rank_conj P T]
  exact disjoint_projector L g f a F x _ (by rwa [StabCode.hat_conj])

variable [Fintype B] [DecidableEq B]

/-- The number of defects stochastically dominates a fair binomial with as
many trials as there are missing independent checks. No bound on redundancy
or on the number of measured bits is required. -/
theorem binomial_defects (L : List (MaskedLayer A)) (hG : C.IsGeneratedBy G)
    (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
    (x : δ → F2) {u : ℕ → ℝ} (hu : Antitone u) :
    let t := C.rank - finrank F2 (checks L f C)
    2 ^ t * mix L (defectTest G g f a F x u) ≤
      ∑ j ∈ range (t + 1), t.choose j * u j := by
  intro t
  obtain ⟨J, hc, hf⟩ := fair_subset L f hG
  have ht : t = J.card := by unfold t; omega
  rw [ht]
  let M (j : J) := G j
  let p (s : J → F2) (m : FlatCircuit A) := (corrected m g f a F).syndromeLaw M x s
  calc
    _ ≤ 2 ^ J.card * mix L (fun m => ∑ s, u (hammingNorm s) * p s m) :=
      mul_le_mul_of_nonneg_left (mix_le _ _ _ fun _ _ => defects_le_restrict _ hG x J hu)
        (by positivity)
    _ = ∑ s : J → F2, u (hammingNorm s) := by
      rw [mix_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mix_mul, mul_left_comm, show 2 ^ J.card * mix L (p s) = 1 from hf g a F x s, mul_one]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' (g := hammingNorm) (t := range (J.card + 1))
        (by intro s _; simpa [Nat.lt_succ_iff] using (hammingNorm_le_card_fintype (x := s))) u]
      exact sum_congr rfl fun j _ => by
        simp [nsmul_eq_mul, card_hammingNorm_eq, ZMod.card]

/-- Sharp conditional Laplace-transform bound, including the exact code-space
test at `p = 0`. -/
theorem defect_moment (L : List (MaskedLayer A)) (hG : C.IsGeneratedBy G)
    (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
    (x : δ → F2) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let t := C.rank - finrank F2 (checks L f C)
    2 ^ t * mix L (defectTest G g f a F x (p ^ ·)) ≤ (1 + p) ^ t := by
  intro t
  refine (binomial_defects L hG g f a F x
    (u := (p ^ ·)) (fun _ _ h => pow_le_pow_of_le_one hp hp' h)).trans_eq ?_
  rw [add_comm (1 : ℝ) p, add_pow]
  exact sum_congr rfl fun j _ => by simp [t, mul_comm]

end MaskedLayer

end AtomArray.Transport
