/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.Decoder
import FTQCLean.Quantum.Channel.Phase.Clock

/-!
# Sharpness of the cumulative dephasing converse

An unencoded register with no checks achieves equality at all times
under independent Markovian storage noise. Waits and transport can be
arbitrarily subdivided, including zero duration operations.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {T₂ : ℝ}

local notation "H" => A → F2

/-- Reference score for an unencoded register retained in its entirety.
The syndrome family is empty and there are no discarded data qubits. -/
noncomputable def bareScore (m : FlatCircuit A) : ℝ :=
  syndromeScore (fun i : Empty => i.elim) m (.refl A) (.refl A) 0 (fun _ _ => 0)

private theorem kick_path (xs : List H) (r : Fin (numMeas (xs.map kick)) → F2) :
    branchOp (xs.map kick) r = toMatrix (ofZ xs.sum) := by
  induction xs with
  | nil => exact (map_one _).symm
  | cons x xs ih =>
    change branchOp (xs.map kick) r * toMatrix (ofZ x) = _
    erw [ih r, List.sum_cons, add_comm, GenPauli.ofZ_add, map_mul]

theorem bareScore_kicks (xs : List H) : bareScore (xs.map kick) = if xs.sum = 0 then 1 else 0 := by
  let g := Function.Embedding.refl A
  let K := dataFamily (xs.map kick) g g 0 univ
  have he : syndromeSpace (fun i : Empty => i.elim : Empty → Pauli A) 0 = ⊤ :=
    eq_top_iff.mpr fun _ _ => mem_syndromeSpace.mpr fun i => i.elim
  have ho (i : K.Index) : K.op i = toMatrix (ofZ xs.sum) := by
    change dataOp (branchOp (xs.map kick) i.1.val) g g 0 (pad g i.2) = _
    have hf (b x : H) : fill g b x = x := funext fun j => fill_apply g b x j
    ext u v
    rw [kick_path, dataOp, submatrix_apply, hf, hf]
  simp only [bareScore, syndromeScore, he, Submodule.projMatrix_top]
  change (∑ i, lineWeight 1 (K.op i)) / (Fintype.card H : ℝ) = _
  split_ifs with h
  · have hm : MeasHermitian (xs.map kick) := by
      clear h ho K
      induction xs with
      | nil => trivial
      | cons _ _ ih => exact ih
    have ht : K.IsTP := dataFamily_isTP hm g g 0
    rw [div_eq_iff (by positivity), one_mul, ← ht.sum_sq_norm]
    refine sum_congr rfl fun i _ => ?_
    rw [ho, h, GenPauli.ofZ_zero, map_one, lineWeight, hsPair_self, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq (_ ^ 2), mul_div_cancel_left₀]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr one_ne_zero)
  have hn : (ofZ xs.sum : Pauli A).toSymp ≠ 0 := fun hx => h (by
    simpa only [GenPauli.z_toSymp, GenPauli.ofZ_z, map_zero] using congrArg Symp.z hx)
  simp [lineWeight, ho, hsPair, trace_toMatrix, hn]

namespace PhaseNoise

private theorem storage_shift (hT : 0 < T₂) (params : Params) (c : Conf A) (σ : List (Op A))
    (he : ∀ o ∈ σ, ∀ c, (Machine params A).emit c o = []) (xs : List H) :
    (storage A hT).average params c σ (fun m => bareScore (xs.map kick ++ m)) =
      clockLaw T₂ (fun _ => (σ.map idle).sum) xs.sum := by
  induction σ generalizing c xs with
  | nil =>
    change bareScore (xs.map kick ++ []) = clockLaw T₂ 0 xs.sum
    rw [List.append_nil, bareScore_kicks, clockLaw_zero]
  | cons o os ih =>
    let c' := (Machine params A).next c o
    have ht := fun a (ha : a ∈ os) => he a (List.mem_cons_of_mem _ ha)
    have hx (x : H) :
        (storage A hT).average params c' os (fun m => bareScore (xs.map kick ++ kick x :: m)) =
          clockLaw T₂ (fun _ => (os.map idle).sum) (x + xs.sum) := by
      simpa only [List.map_append, List.map_singleton, List.append_assoc, List.cons_append,
        List.nil_append, List.sum_append, List.sum_singleton, add_comm xs.sum] using
        ih c' ht (xs ++ [x])
    let d := fun _ : A => idle o
    let e := fun _ : A => (os.map idle).sum
    rw [show (fun _ : A => ((o :: os).map idle).sum) = d + e by rfl, clockLaw_add]
    rw [average, he o List.mem_cons_self c]
    exact sum_congr rfl fun x _ => congrArg (clockLaw T₂ d x * ·) (hx x)

/-- Exact attainment of the cumulative bound on a bare register.
Only emissions need be empty, as for an arbitrary idle trajectory. -/
theorem storage_bare (hT : 0 < T₂) (params : Params) (c : Conf A) (σ : List (Op A))
    (he : ∀ o ∈ σ, ∀ c, (Machine params A).emit c o = []) :
    (storage A hT).average params c σ bareScore =
      ((1 + exp (-T₂⁻¹ * (σ.map idle).sum)) / 2) ^ Fintype.card A := by
  refine (storage_shift hT params c σ he []).trans ?_
  simp only [clockLaw, phaseLaw, List.sum_nil, Pi.zero_apply, ↓reduceIte, prod_const, card_univ]
  congr 1
  rw [t2DephasingParam, show -((σ.map idle).sum : ℝ) / T₂ =
    -T₂⁻¹ * (σ.map idle).sum by ring]
  ring

end PhaseNoise

end AtomArray.Transport
