/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GHZDoubleCheckTNoiseless

/-!
# The double check with `T` gates on code states: code space and statistics

Gidney–Shutty–Jones (arXiv:2409.17595, §3, figure `cat-check-d3` with `S` replaced by `T`) check
the logical `T` state by measuring the transversal `H̄_XY = H_XY^{⊗7}` of the Steane code `tri7`.
By `GHZDoubleCheckT.tBranch_mulVec` the noiseless check is the projection
`(1 + (-1)^{r_6} H̄_XY)/2` on the record with every other outcome `0`, and `0` otherwise. This
file adds what happens on code states.

* `GHZDoubleCheckT.hxyPhase_add`: the phase of `H̄_XY` changes by the sign `(-1)^{c · s}` when
  `s` is shifted by a set `c` of data qubits of size divisible by `4`, for `ω⁴ = -1`.
* `GHZDoubleCheckT.hbarXY_mulVec_mem`: `H̄_XY` maps a vector fixed by the face checks `Z(f)` and
  `X(f)` of a code with faces of size divisible by `4` to a vector fixed by them, since
  `Z(f) H̄_XY = H̄_XY Z(f)` and `X(f) H̄_XY = H̄_XY X(f) Z(f)`.
* `GHZDoubleCheckT.tBranch_mulVec_mem_code`: the output of the noiseless check on a code state
  with the partners in `|+⟩` is again a code state with the partners in `|+⟩`.
* `GHZDoubleCheckT.norm_sq_tBranch_mulVec`: the postselection statistics. The record with root
  outcome `b` and every other outcome `0` has probability `(‖v‖² + (-1)^b ⟨v, H̄_XY v⟩)/2`, every
  other record probability `0`; the probabilities of the two outcomes add to `‖v‖²`.
* `GHZDoubleCheckT.faulted_output_face`: in the third case of `tCheck_single_fault`, with the
  noiseless output in the code space, the faulted output is fixed by every face check `Z(f)`, and
  by `X(f)` or by `-X(f)` according to the overlap of the data `Z` part of the propagated fault
  with the face: a fault of odd overlap is flagged by the face check `X(f)`, a fault in the span
  of the faces leaves the output in the code space.

**Scope restriction (no injection stage):** the input is a code state of `tri7` with the
partners in `|+⟩`; faults at the `T` layers are reduced to faults of the core
(`tLayer_conj_mul_X`, `tLayer_conj_mul_of_x_zero`) but their combination is not analysed
(`docs/paper-gaps/gsj_transversal_hxy.tex`).

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §3 and the figure `cat-check-d3`.
-/

open Matrix ComplexConjugate

namespace GHZDoubleCheckT

section General

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (D : Finset Q) {ω : ℂ}

private theorem neg_one_pow_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl]

omit [Fintype Q] in
private theorem add_self_vec (x : Q → F2) : x + x = 0 :=
  funext fun q ↦ CharTwo.add_self_eq_zero (x q)

omit [Fintype Q] in
private theorem neg_one_pow_sum (s : Finset Q) (f : Q → F2) :
    (-1 : ℂ) ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, (-1 : ℂ) ^ (f j).val := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_add, ih]

theorem toMatrix_ofZ_mulVec (c : Q → F2) (v : (Q → F2) → ℂ) (t : Q → F2) :
    (Pauli.toMatrix (GenPauli.ofZ c) *ᵥ v) t = (-1 : ℂ) ^ (c ⬝ᵥ t).val * v t := by
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofZ_x, GenPauli.ofZ_z,
    GenPauli.ofZ_phase, add_zero, ZMod.val_zero, pow_zero, one_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem toMatrix_ofX_mulVec (c : Q → F2) (v : (Q → F2) → ℂ) (t : Q → F2) :
    (Pauli.toMatrix (GenPauli.ofX c) *ᵥ v) t = v (t + c) := by
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z,
    GenPauli.ofX_phase, ZMod.val_zero, pow_zero, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (t + c)]
  · simp [add_assoc, add_self_vec]
  · intro s _ hs
    have hne : t ≠ s + c := by
      rintro rfl
      exact hs (by rw [add_assoc, add_self_vec, add_zero])
    simp [hne]
  · simp

/-- The indicator of `D`. -/
def indD : Q → F2 := fun q ↦ if q ∈ D then 1 else 0

theorem hbarXY_mulVec_apply (v : (Q → F2) → ℂ) (t : Q → F2) :
    (hbarXY D ω *ᵥ v) t = hxyPhase D ω (t + indD D) * v (t + indD D) := by
  simp only [mulVec, dotProduct, hbarXY_apply, ite_mul, zero_mul, indD]
  rw [Finset.sum_eq_single (t + fun q ↦ if q ∈ D then 1 else 0)]
  · simp [add_assoc, add_self_vec]
  · intro s _ hs
    have hne : t ≠ s + fun q ↦ if q ∈ D then 1 else 0 := by
      rintro rfl
      exact hs (by rw [add_assoc, add_self_vec, add_zero])
    simp [hne]
  · simp

/-- **The phase of `H̄_XY` under a shift.** If `ω⁴ = -1`, `|ω| = 1`, and `c` is supported on `D`
with a number of ones divisible by `4`, then shifting `s` by `c` multiplies the phase
`∏_{q ∈ D} (ω if s_q = 0, ω̄ if s_q = 1)` by `(-1)^{c · s}`. -/
theorem hxyPhase_add (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1) {c : Q → F2}
    (hcD : ∀ q, c q ≠ 0 → q ∈ D) (h4 : 4 ∣ (Finset.univ.filter fun q ↦ c q ≠ 0).card)
    (s : Q → F2) :
    hxyPhase D ω (s + c) = (-1 : ℂ) ^ (c ⬝ᵥ s).val * hxyPhase D ω s := by
  have hconj : conj ω = -ω ^ 3 := by
    have : conj ω * ω ^ 4 = -ω ^ 3 * ω ^ 4 := by
      rw [hω, show conj ω * ω ^ 4 = (conj ω * ω) * ω ^ 3 by ring, hu]; ring
    exact mul_right_cancel₀ (by rw [hω]; norm_num) this
  have hstep : ∀ a b : F2, (if a + b = 0 then ω else conj ω) =
      (if a = 0 then ω else conj ω) *
        (if b = 0 then 1 else -ω ^ 2 * (-1 : ℂ) ^ a.val) := by
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [hconj, show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl] <;>
      linear_combination (-ω) * hω
  set S := Finset.univ.filter fun q ↦ c q ≠ 0
  have hS : S ⊆ D := fun q hq ↦ hcD q (Finset.mem_filter.1 hq).2
  simp only [hxyPhase, Pi.add_apply, hstep, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun q ↦ c q ≠ 0)]
  have h1 : ∏ q ∈ D.filter (fun q ↦ ¬c q ≠ 0),
      (if c q = 0 then (1 : ℂ) else -ω ^ 2 * (-1 : ℂ) ^ (s q).val) = 1 :=
    Finset.prod_eq_one fun q hq ↦ by
      rw [if_pos (not_not.1 (Finset.mem_filter.1 hq).2)]
  have hDS : D.filter (fun q ↦ c q ≠ 0) = S := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcD q h, h⟩⟩
  rw [h1, mul_one, hDS, Finset.prod_congr rfl fun q hq ↦
    by rw [if_neg (Finset.mem_filter.1 hq).2], Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨m, hm⟩ := h4
  have h8 : (-ω ^ 2) ^ S.card = 1 := by
    rw [hm, pow_mul, show (-ω ^ 2) ^ 4 = (ω ^ 4) ^ 2 by ring, hω]; norm_num
  rw [h8, one_mul, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun q ↦ c q ≠ 0)]
  have h0 : ∑ q ∈ Finset.univ.filter (fun q ↦ ¬c q ≠ 0), c q * s q = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by rw [not_not.1 (Finset.mem_filter.1 hq).2, zero_mul]
  rw [h0, add_zero, neg_one_pow_sum]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [F2.eq_one_of_ne_zero (Finset.mem_filter.1 hq).2, one_mul]

variable {D}

/-- **`H̄_XY` preserves the face checks.** Let `c` be supported on `D` with a number of ones
divisible by `4`, and `ω⁴ = -1`, `|ω| = 1`. If `v` is fixed by `Z(c)` and `X(c)`, so is
`H̄_XY v`. -/
theorem hbarXY_mulVec_mem (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1) {c : Q → F2}
    (hcD : ∀ q, c q ≠ 0 → q ∈ D) (h4 : 4 ∣ (Finset.univ.filter fun q ↦ c q ≠ 0).card)
    {v : (Q → F2) → ℂ} (hZ : Pauli.toMatrix (GenPauli.ofZ c) *ᵥ v = v)
    (hX : Pauli.toMatrix (GenPauli.ofX c) *ᵥ v = v) :
    Pauli.toMatrix (GenPauli.ofZ c) *ᵥ (hbarXY D ω *ᵥ v) = hbarXY D ω *ᵥ v ∧
      Pauli.toMatrix (GenPauli.ofX c) *ᵥ (hbarXY D ω *ᵥ v) = hbarXY D ω *ᵥ v := by
  have hcc : c ⬝ᵥ c = 0 := by
    obtain ⟨m, hm⟩ := h4
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ c q ≠ 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun q ↦ ¬c q ≠ 0)) fun q hq ↦ by
      rw [not_not.1 (Finset.mem_filter.1 hq).2, zero_mul], add_zero,
      Finset.sum_congr rfl fun q hq ↦ by rw [F2.eq_one_of_ne_zero (Finset.mem_filter.1 hq).2],
      Finset.sum_const, hm]
    simp only [nsmul_eq_mul, mul_one, Nat.cast_mul]
    rw [show ((4 : ℕ) : F2) = 0 by decide, zero_mul]
  have hcD1 : c ⬝ᵥ indD D = 0 := by
    have h := congrArg (fun t ↦ c ⬝ᵥ t) (show indD D = indD D from rfl)
    clear h
    rw [dotProduct]
    rw [Finset.sum_congr rfl fun q _ ↦ show c q * indD D q = c q * c q by
      by_cases hq : c q = 0
      · rw [hq, zero_mul, zero_mul]
      · rw [F2.eq_one_of_ne_zero hq, indD, if_pos (hcD q hq)]]
    exact hcc
  have hZt : ∀ t, (-1 : ℂ) ^ (c ⬝ᵥ t).val * v t = v t := fun t ↦ by
    rw [← toMatrix_ofZ_mulVec, hZ]
  have hXt : ∀ t, v (t + c) = v t := fun t ↦ by rw [← toMatrix_ofX_mulVec, hX]
  constructor
  · funext t
    rw [toMatrix_ofZ_mulVec, hbarXY_mulVec_apply, hbarXY_mulVec_apply, ← hZt (t + indD D),
      dotProduct_add, hcD1, add_zero]
    ring
  · funext t
    rw [toMatrix_ofX_mulVec, hbarXY_mulVec_apply, hbarXY_mulVec_apply,
      show t + c + indD D = t + indD D + c by abel, hxyPhase_add D hu hω hcD ⟨_, h4.choose_spec⟩,
      hXt, ← hZt (t + indD D)]
    ring

end General

end GHZDoubleCheckT
