/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageFrameTrajectory
import FTQCLean.FT.Assumptions.DephasingStorageStaticFrame

/-!
# A logarithmic time bound for storage with a stabilizer sign frame

This is an unconditional fixed-noise counterpart of Theorem `thm:cond`
in `docs/new-results/bgh-log-clifford.tex`. Smith, *The lifetime of a
quantum memory under independent dephasing*, Hexagon 2612.09711v1,
Theorem 1, gives fixed-noise scaling for more general quantum controls.
Here the proof uses the entropy of the frame and gives explicit constants
also when the target Bell fidelity is close to one half.
-/

open Matrix DephasingStorage EntropyFresh DephasingStorageClifford
open scoped Kronecker ComplexOrder

namespace DephasingStorageGeneral

variable {r n T : ℕ}

local notation "Word" => Fin r → F2
local notation "Mem" => Fin (2 ^ n)
local notation "State" => Matrix (Fin 2 × Mem) (Fin 2 × Mem) ℂ
local notation "Axis" => Matrix (Fin 2) (Fin 2) ℂ

variable {G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
  {V : Matrix (Fin 2) (Fin 2) ℂ} {M : Fin n → Fin r → F2} {t tX tZ : Fin r → F2}

open Real Finset

variable {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  {D : ℕ → Fin n → Fin r → F2} {P : (Fin r → F2) → ℝ}
  {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
  {p ε : ℝ}

open scoped Classical in
private theorem by_thirds (hp : 0 < p) (hp' : 2 * p < 1)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hP : FrameLaw P)
    (M : Fin T → Fin n → Word) (t : Word)
    (hd : T ≤ 3 * (univ.filter fun i => InLayer (M i) t).card)
    (ht : lam t (runSteps p T M P) ≤ ε) :
    2 * p * T * (1 - 2 * ε) * log (T * (1 - 2 * ε) / (6 * ε)) ≤
      3 * r * (-log (2 * p)) := by
  have hQ := hP.run hp.le (by linarith) M
  have hu : 1 - 2 * ε ≤ tv t (runSteps p T M P) := by
    rw [tv_eq_one_sub_two_lam hQ.total]
    linarith only [ht]
  let S := univ.filter fun i => InLayer (M i) t
  have hm : (T : ℝ) / 3 ≤ S.card := by
    rw [div_le_iff₀' (by norm_num)]
    exact_mod_cast hd
  have h := entropy_of_visibility hp hp' M S (fun i hi => (mem_filter.mp hi).2)
    (by positivity) hm hP (by linarith) (by linarith) hu
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (shannonEntropy_le_mul_log_two hQ.nonneg hQ.total)
    (neg_nonneg.mpr (log_nonpos (by positivity) hp'.le)))
  rw [show (T : ℝ) / 3 * (1 - 2 * ε) / (1 - (1 - 2 * ε)) =
    T * (1 - 2 * ε) / (6 * ε) by ring] at h'
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1 : ℝ) < 2))
  linarith only [h']

/-- **Logarithmic converse for a quantum memory.** The controls are
unitary on the memory alone. They must preserve commutation signs of
each transported frame with one-site phase flips. The input can be
any mixture of normalized stabilizer sectors. The terminal decoder
is any Kraus channel. With fixed `p, ε` this gives `T log T = O(r)`.
At small `p` the factor `log(1/(2p))` remains. -/
theorem NormalizedFrame.log_time (hG : NormalizedFrame G)
    (hX : RefSigns G FinTwo.pauliX tX) (hZ : RefSigns G FinTwo.pauliZ tZ)
    (hP : FrameLaw P) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hD : ∀ i, PhaseSigns (conjGens U G (i + 1)) (D i))
    (hp : 0 < p) (hp' : 2 * p < 1) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hDec : IsKrausCPTP Dec)
    (hs : 1 - ε ≤ bellFidelity (idTensorMap Dec
      (storageState (fun _ => 1 - 2 * p) U (frameMix r n G P) T))) :
    2 * p * T * (1 - 2 * ε) * log (T * (1 - 2 * ε) / (6 * ε)) ≤
      3 * r * (-log (2 * p)) := by
  classical
  let M : Fin T → Fin n → Word := fun i => D i.val
  have hx (i : ℕ) : RefSigns (conjGens U G i) FinTwo.pauliX tX :=
    onRef_comm_conj_unitary _ U hU _ tX hX i
  have hz (i : ℕ) : RefSigns (conjGens U G i) FinTwo.pauliZ tZ :=
    onRef_comm_conj_unitary _ U hU _ tZ hZ i
  have hcov (i : Fin T) : InLayer (M i) tX ∨ InLayer (M i) tZ ∨ InLayer (M i) (tX + tZ) := by
    have h := hG.evolve hU (i.val + 1)
    exact (hD i.val).cover h.invol (hx _) (hz _) (h.positive _) (h.trace _)
  rw [storageState_frameMix p U hU G D hD P T] at hs
  have hf := hG.evolve hU T
  have hQ := hP.run hp.le (by linarith) M
  have hh {V : Axis} {t : Word} (hv : V = FinTwo.pauliX ∨ V = FinTwo.pauliY ∨ V = FinTwo.pauliZ)
      (hvh : V.IsHermitian) (hvs : V * V = 1) (ht : RefSigns (conjGens U G T) V t) :
      lam t (runSteps p T M P) ≤ ε := by
    refine (lam_le_one_sub_bellFidelity_frameMix F2.vec_add_self hv t _
      hf.positive hf.trace (onRef_conj_stabState hvh hvs _ _ ht)
      hQ.nonneg hQ.total hDec).trans ?_
    exact sub_le_comm.mp hs
  rcases exists_logical_damaged_third (fun i => InLayer (M i) tX)
    (fun i => InLayer (M i) tZ) (fun i => InLayer (M i) (tX + tZ)) hcov with h | h | h
  · exact by_thirds hp hp' hε hε' hP M _ h (hh (Or.inl rfl) pX_herm FinTwo.pauliX_mul_self (hx T))
  · exact by_thirds hp hp' hε hε' hP M _ h (hh (Or.inr (Or.inr rfl)) pZ_herm
      FinTwo.pauliZ_mul_self (hz T))
  exact by_thirds hp hp' hε hε' hP M _ h (hh (Or.inr (Or.inl rfl)) pY_herm FinTwo.pauliY_mul_self
    (onRef_pY_sign _ _ _ (hx T) (hz T)))

end DephasingStorageGeneral
