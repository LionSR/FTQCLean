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
* `GHZDoubleCheckT.isGridCodeState_tBranch`: the output of the noiseless check on a code state
  with the partners in `|+⟩` (`IsGridCodeState`) is again a code state with the partners in
  `|+⟩`.
* `GHZDoubleCheckT.norm_sq_tBranch_mulVec`: the postselection statistics. The record with root
  outcome `b` and every other outcome `0` has probability `(‖v‖² + (-1)^b ⟨v, H̄_XY v⟩)/2`, every
  other record probability `0`.
* `GHZDoubleCheckT.tCheck_mulVec_faces`: in the third case of `tCheck_single_fault`, with the
  noiseless output in the code space, the faulted output is fixed by every face check `Z(f)`, and
  by `X(f)` or by `-X(f)` according to the overlap of the data `Z` part of the propagated fault
  with the face: a fault of odd overlap is flagged by the face check `X(f)`, a fault in the span
  of the faces leaves the output in the code space.

**Scope restriction (no injection stage):** the input is a code state of `tri7` with the
partners in `|+⟩`; faults at the `T` layers are reduced to faults of the core
(`tLayer_conj_mul_X`, `tLayer_conj_mul_of_x_zero`) but their combination is not analysed
(`docs/paper-gaps/gsj24_transversal_hxy.tex`).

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

omit [Fintype Q] [DecidableEq Q] in
private theorem add_self_vec (x : Q → F2) : x + x = 0 :=
  funext fun q ↦ CharTwo.add_self_eq_zero (x q)

omit [Fintype Q] [DecidableEq Q] in
private theorem neg_one_pow_sum (s : Finset Q) (f : Q → F2) :
    (-1 : ℂ) ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, (-1 : ℂ) ^ (f j).val := by
  classical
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
  unfold indD
  simp only [mulVec, dotProduct, hbarXY_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (t + fun q ↦ if q ∈ D then 1 else 0)]
  · simp [add_assoc, add_self_vec]
  · intro s _ hs
    have hne : t ≠ s + fun q ↦ if q ∈ D then 1 else 0 := by
      rintro rfl
      exact hs (by rw [add_assoc, add_self_vec, add_zero])
    simp [hne]
  · simp

omit [DecidableEq Q] in
/-- **The phase of `H̄_XY` under a shift.** If `ω⁴ = -1`, `|ω| = 1`, and `c` is supported on `D`
with a number of ones divisible by `4`, then shifting `s` by `c` multiplies the phase
`∏_{q ∈ D} (ω if s_q = 0, ω̄ if s_q = 1)` by `(-1)^{c · s}`. -/
theorem hxyPhase_add (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1) {c : Q → F2}
    (hcD : ∀ q, c q ≠ 0 → q ∈ D) (h4 : 4 ∣ (Finset.univ.filter fun q ↦ c q ≠ 0).card)
    (s : Q → F2) :
    hxyPhase D ω (s + c) = (-1 : ℂ) ^ (c ⬝ᵥ s).val * hxyPhase D ω s := by
  classical
  have hconj : conj ω = -ω ^ 3 :=
    calc conj ω = conj ω * -(ω ^ 4) := by rw [hω]; ring
      _ = -((conj ω * ω) * ω ^ 3) := by ring
      _ = -ω ^ 3 := by rw [hu]; ring
  have hstep : ∀ a b : F2, (if a + b = 0 then ω else conj ω) =
      (if a = 0 then ω else conj ω) *
        (if b = 0 then 1 else -ω ^ 2 * (-1 : ℂ) ^ a.val) := by
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp only [hconj, show (1 : F2) + 1 = 0 by decide, show (1 : F2).val = 1 from rfl,
        zero_add, add_zero, one_ne_zero, ↓reduceIte, ZMod.val_zero, pow_zero, pow_one, mul_one,
        mul_neg, neg_mul, neg_neg] <;>
      first
      | ring1
      | linear_combination ω * hω
  set S := Finset.univ.filter fun q ↦ c q ≠ 0
  have hS : S ⊆ D := fun q hq ↦ hcD q (Finset.mem_filter.1 hq).2
  simp only [hxyPhase, Pi.add_apply, hstep, Finset.prod_mul_distrib]
  rw [mul_comm ((-1 : ℂ) ^ (c ⬝ᵥ s).val)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun q ↦ c q ≠ 0)]
  have h1 : ∏ q ∈ D.filter (fun q ↦ ¬c q ≠ 0),
      (if c q = 0 then (1 : ℂ) else -ω ^ 2 * (-1 : ℂ) ^ (s q).val) = 1 :=
    Finset.prod_eq_one fun q hq ↦ by simp [not_not.1 (Finset.mem_filter.1 hq).2]
  have hDS : D.filter (fun q ↦ c q ≠ 0) = S := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcD q h, h⟩⟩
  have h2 : ∏ q ∈ S, (if c q = 0 then (1 : ℂ) else -ω ^ 2 * (-1 : ℂ) ^ (s q).val) =
      ∏ q ∈ S, (-ω ^ 2 * (-1 : ℂ) ^ (s q).val) :=
    Finset.prod_congr rfl fun q hq ↦ by simp [(Finset.mem_filter.1 hq).2]
  obtain ⟨m, hm⟩ := h4
  have h8 : (-ω ^ 2) ^ S.card = 1 := by
    rw [hm, pow_mul, show (-ω ^ 2) ^ 4 = (ω ^ 4) ^ 2 by ring, hω]; norm_num
  have h0 : ∑ q ∈ Finset.univ.filter (fun q ↦ ¬c q ≠ 0), c q * s q = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by rw [not_not.1 (Finset.mem_filter.1 hq).2, zero_mul]
  have hR : (-1 : ℂ) ^ (c ⬝ᵥ s).val = ∏ q ∈ S, (-1 : ℂ) ^ (s q).val := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ c q ≠ 0), h0,
      add_zero, neg_one_pow_sum]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [F2.eq_one_of_ne_zero (Finset.mem_filter.1 hq).2, one_mul]
  rw [h1, mul_one, hDS, h2, Finset.prod_mul_distrib, Finset.prod_const, h8, one_mul, hR]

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
      · simp [F2.eq_one_of_ne_zero hq, indD, hcD q hq]]
    exact hcc
  have hZt : ∀ t, (-1 : ℂ) ^ (c ⬝ᵥ t).val * v t = v t := fun t ↦ by
    have h := congrFun hZ t
    rwa [toMatrix_ofZ_mulVec] at h
  have hXt : ∀ t, v (t + c) = v t := fun t ↦ by
    have h := congrFun hX t
    rwa [toMatrix_ofX_mulVec] at h
  have hZ1 : ∀ t, (-1 : ℂ) ^ (c ⬝ᵥ t).val * v (t + indD D) = v (t + indD D) := fun t ↦ by
    have h := hZt (t + indD D)
    rwa [dotProduct_add, hcD1, add_zero] at h
  constructor
  · funext t
    rw [toMatrix_ofZ_mulVec, hbarXY_mulVec_apply]
    linear_combination hxyPhase D ω (t + indD D) * hZ1 t
  · funext t
    rw [toMatrix_ofX_mulVec, hbarXY_mulVec_apply, hbarXY_mulVec_apply,
      show t + c + indD D = t + indD D + c by abel, hxyPhase_add D hu hω hcD h4,
      hXt (t + indD D), dotProduct_add, hcD1, add_zero]
    linear_combination hxyPhase D ω (t + indD D) * hZ1 t

/-- `H̄_XY` commutes with `X(c)` for `c` disjoint from `D`: if `v` is fixed by `X(c)`, so is
`H̄_XY v`. -/
theorem hbarXY_mulVec_mem_of_disjoint {c : Q → F2} (hc : ∀ q ∈ D, c q = 0)
    {v : (Q → F2) → ℂ} (hX : Pauli.toMatrix (GenPauli.ofX c) *ᵥ v = v) :
    Pauli.toMatrix (GenPauli.ofX c) *ᵥ (hbarXY D ω *ᵥ v) = hbarXY D ω *ᵥ v := by
  have hXt : ∀ t, v (t + c) = v t := fun t ↦ by
    have h := congrFun hX t
    rwa [toMatrix_ofX_mulVec] at h
  have hph : ∀ s, hxyPhase D ω (s + c) = hxyPhase D ω s := fun s ↦
    Finset.prod_congr rfl fun q hq ↦ by rw [Pi.add_apply, hc q hq, add_zero]
  funext t
  rw [toMatrix_ofX_mulVec, hbarXY_mulVec_apply, hbarXY_mulVec_apply,
    show t + c + indD D = t + indD D + c by abel, hph, hXt]

end General

/-! ### The grid of the double check -/

/-- A Pauli commutation with its sign: `P Q = (-1)^{⟨P, Q⟩} Q P`. -/
theorem toMatrix_mul_eq_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Pauli ι) :
    Pauli.toMatrix A * Pauli.toMatrix B =
      (-1 : ℂ) ^ (Symp.form A.toSymp B.toSymp).val • (Pauli.toMatrix B * Pauli.toMatrix A) := by
  rcases F2.eq_zero_or_eq_one (Symp.form A.toSymp B.toSymp) with h | h
  · rw [h, ZMod.val_zero, pow_zero, one_smul]
    exact Pauli.toMatrix_mul_eq_iff.2 h
  · rw [h, show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul]
    exact Pauli.toMatrix_mul_eq_neg_iff.2 h

theorem faceVec_mem_dataSet : ∀ f q, faceVec f q ≠ 0 → q ∈ dataSet := by decide

theorem four_dvd_card_faceVec : ∀ f, 4 ∣ (Finset.univ.filter fun q ↦ faceVec f q ≠ 0).card := by
  decide

/-- The code space of the grid: the face checks `Z(f)`, `X(f)` of `tri7` on the data and the
partners in `|+⟩`. -/
def IsGridCodeState (v : (Fin 13 → F2) → ℂ) : Prop :=
  (∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ v = v) ∧
    (∀ f, Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ v = v) ∧
    ∀ f, Pauli.toMatrix (GenPauli.ofX (faceVec f)) *ᵥ v = v

variable {ω : ℂ}

theorem isGridCodeState_hbarXY (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1)
    {v : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v) :
    IsGridCodeState (hbarXY dataSet ω *ᵥ v) := by
  obtain ⟨hP, hZ, hX⟩ := hv
  refine ⟨fun P hPm ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hPm
    exact hbarXY_mulVec_mem_of_disjoint (prep_x_data _ hPm) (hP _ hPm)
  · exact (hbarXY_mulVec_mem hu hω (faceVec_mem_dataSet f) (four_dvd_card_faceVec f) (hZ f)
      (hX f)).1
  · exact (hbarXY_mulVec_mem hu hω (faceVec_mem_dataSet f) (four_dvd_card_faceVec f) (hZ f)
      (hX f)).2

theorem IsGridCodeState.add {v w : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v)
    (hw : IsGridCodeState w) : IsGridCodeState (v + w) :=
  ⟨fun P hP ↦ by rw [mulVec_add, hv.1 P hP, hw.1 P hP],
    fun f ↦ by rw [mulVec_add, hv.2.1 f, hw.2.1 f],
    fun f ↦ by rw [mulVec_add, hv.2.2 f, hw.2.2 f]⟩

theorem IsGridCodeState.smul {v : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v) (a : ℂ) :
    IsGridCodeState (a • v) :=
  ⟨fun P hP ↦ by rw [mulVec_smul, hv.1 P hP], fun f ↦ by rw [mulVec_smul, hv.2.1 f],
    fun f ↦ by rw [mulVec_smul, hv.2.2 f]⟩

theorem isGridCodeState_zero : IsGridCodeState 0 :=
  ⟨fun _ _ ↦ mulVec_zero _, fun _ ↦ mulVec_zero _, fun _ ↦ mulVec_zero _⟩

/-- **The noiseless check keeps code states in the code space** (Gidney–Shutty–Jones,
arXiv:2409.17595, §3). For `|ω| = 1` and `ω⁴ = -1` (the phase of `T`), the output of the
noiseless `T` check on a code state of `tri7` with the partners in `|+⟩` is again such a state,
on every record. -/
theorem isGridCodeState_tBranch (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1)
    {v : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v) (r : Fin cc.numMeas → F2) :
    IsGridCodeState (tBranch ω r *ᵥ v) := by
  rw [tBranch_mulVec hu v hv.1 r]
  split_ifs
  · exact (hv.add ((isGridCodeState_hbarXY hu hω hv).smul _)).smul _
  · exact isGridCodeState_zero

theorem hbarXY_conjTranspose : (hbarXY dataSet ω)ᴴ = hbarXY dataSet ω := by
  have hinv : (xOn dataSet)⁻¹ = xOn dataSet := inv_eq_of_mul_eq_one_right (xOn_mul_xOn dataSet)
  rw [← tLayer_conj_xOn, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Pauli.conjTranspose_toMatrix, hinv, Matrix.mul_assoc]

/-- **The postselection statistics of the noiseless check.** On a state `v` with the partners in
`|+⟩`, the record of the `T` check with root outcome `b` and every other outcome `0` has
probability `(⟨v, v⟩ + (-1)^b ⟨v, H̄_XY v⟩)/2`, and every other record has probability `0`. -/
theorem norm_sq_tBranch_mulVec (hu : conj ω * ω = 1) (v : (Fin 13 → F2) → ℂ)
    (hv : ∀ P ∈ prepPaulis, Pauli.toMatrix P *ᵥ v = v) (r : Fin cc.numMeas → F2) :
    star (tBranch ω r *ᵥ v) ⬝ᵥ (tBranch ω r *ᵥ v) =
      if ∀ i : Fin cc.numMeas, i.val ≠ 6 → r i = 0 then
        (2 : ℂ)⁻¹ * (star v ⬝ᵥ v + (-1 : ℂ) ^ (r ⟨6, by rw [numMeas_cc]; norm_num⟩).val *
          (star v ⬝ᵥ (hbarXY dataSet ω *ᵥ v)))
      else 0 := by
  rw [tBranch_mulVec hu v hv r]
  split_ifs
  · set H := hbarXY dataSet ω
    set σ : ℂ := (-1 : ℂ) ^ (r ⟨6, by rw [numMeas_cc]; norm_num⟩).val
    have hσ : star σ = σ := by simp [σ]
    have hσ2 : σ * σ = 1 := by
      simp only [σ, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hHH : star (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, hbarXY_conjTranspose, mulVec_mulVec,
        hbarXY_mul_self hu, one_mulVec]
    have hHv : star (H *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (H *ᵥ v) := by
      rw [star_mulVec, ← dotProduct_mulVec, hbarXY_conjTranspose]
    simp only [star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
      dotProduct_add, hHH, hHv, smul_eq_mul, hσ, star_inv₀, star_ofNat]
    linear_combination (2⁻¹ * 2⁻¹ * (star v ⬝ᵥ v)) * hσ2
  · simp

/-- **Faults of the third case on code states.** Let `μ` be a single fault of the core whose
propagation `P` has data `X` part `0` or all of the data (the third case of
`tCheck_single_fault`), `|ω| = 1`, `ω⁴ = -1`, and `v` a code state of `tri7` with the partners
in `|+⟩`. On every branch the faulted output is fixed by every face check `Z(f)`, and `X(f)` acts
on it by the sign `(-1)^{P_z · f}`: a fault whose data `Z` part has odd overlap with a face is
flagged by that face check, and one in the span of the faces leaves every face check satisfied. -/
theorem tCheck_mulVec_faces (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1) (μ : CoreMech)
    (hx : (∀ q ∈ dataSet,
        (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).x q = 0) ∨
      ∀ q ∈ dataSet, (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).x q = 1)
    {v : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v)
    (p : (FlatCircuit.toFaultedQICCircuit cc (cc.singleFault μ.step μ.pauli)).Index) (f : Fin 3) :
    Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ (tCheck ω μ p *ᵥ v) = tCheck ω μ p *ᵥ v ∧
      Pauli.toMatrix (GenPauli.ofX (faceVec f)) *ᵥ (tCheck ω μ p *ᵥ v) =
        (-1 : ℂ) ^ ((cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).z ⬝ᵥ
          faceVec f).val • (tCheck ω μ p *ᵥ v) := by
  obtain ⟨Q, hQx, hQz, σ, -, hw⟩ := tCheck_mulVec_of_x_const hu μ hx v hv.1 p
  set w := tBranch ω (FlatCircuit.rawFaultedReadout cc (cc.singleFault μ.step μ.pauli) p +
    cc.recordShift (cc.singleFault μ.step μ.pauli) 0) *ᵥ v
  have hwc := isGridCodeState_tBranch hu hω hv
    (FlatCircuit.rawFaultedReadout cc (cc.singleFault μ.step μ.pauli) p +
      cc.recordShift (cc.singleFault μ.step μ.pauli) 0)
  have hsupp : ∀ g : Fin 13 → F2, (∀ q ∈ dataSet, g q = 0) → faceVec f ⬝ᵥ g = 0 := by
    intro g hg
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : faceVec f q = 0
    · rw [hq, zero_mul]
    · rw [hg q (faceVec_mem_dataSet f q hq), mul_zero]
  have hZQ : Symp.form (GenPauli.ofZ (faceVec f) : Pauli (Fin 13)).toSymp Q.toSymp = 0 := by
    rw [Symp.form_apply]
    simp [GenPauli.toSymp, hsupp _ hQx]
  have hXQ : Symp.form (GenPauli.ofX (faceVec f) : Pauli (Fin 13)).toSymp Q.toSymp =
      (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).z ⬝ᵥ faceVec f := by
    rw [Symp.form_apply]
    simp only [GenPauli.toSymp, Symp.x_mk, Symp.z_mk, GenPauli.ofX_z, GenPauli.ofX_x]
    have h := hsupp (Q.z - (cc.cumErr (cc.singleFault μ.step μ.pauli) (Fin.last cc.length)).z)
      fun q hq ↦ by rw [Pi.sub_apply, hQz q hq, sub_self]
    rw [dotProduct_sub, sub_eq_zero] at h
    rw [zero_dotProduct, zero_sub, h, CharTwo.neg_eq, dotProduct_comm]
  rw [hw]
  constructor
  · rw [mulVec_smul, mulVec_mulVec, toMatrix_mul_eq_sign, hZQ, ZMod.val_zero, pow_zero,
      one_smul, ← mulVec_mulVec, hwc.2.1 f]
  · rw [mulVec_smul, mulVec_mulVec, toMatrix_mul_eq_sign, hXQ, smul_mulVec, ← mulVec_mulVec,
      hwc.2.2 f, smul_comm]

/-! ### Full `T` double-check single faults (core + `T†` and `T` layers unified) -/

section FullTCircuit

open GHZDoubleCheck FTQCLean.Cert MaskFlip FTQCLean.Semantics

/-- `Pauli.Y q` as `i • (X_q * Z_q)` on matrices. -/
theorem toMatrix_Y_eq_I_smul_X_mul_Z {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) :
    Pauli.toMatrix (Pauli.Y q) = Complex.I • Pauli.toMatrix (Pauli.X q * Pauli.Z q) := by
  ext t s
  rw [Pauli.toMatrix_Y_apply, Matrix.smul_apply, toMatrix_X_mul_Z_apply]
  split_ifs <;> simp

/-- `T_D† Y_q T_D` expansion on a data qubit `q ∈ D`:
`T_D K T_D† Y_q = ((ω + ω̄)/2) T_D (K Y_q) T_D† + i ((conj ω - ω)/2) T_D (K X_q) T_D†`. -/
theorem tLayer_conj_mul_Y {Q : Type*} [Fintype Q] [DecidableEq Q] (D : Finset Q) {ω : ℂ}
    (hu : conj ω * ω = 1) (K : Matrix (Q → F2) (Q → F2) ℂ) {q : Q} (hq : q ∈ D) :
    tLayer D ω * K * (tLayer D ω)ᴴ * Pauli.toMatrix (Pauli.Y q) =
      ((ω + conj ω) / 2) • (tLayer D ω * (K * Pauli.toMatrix (Pauli.Y q)) * (tLayer D ω)ᴴ) +
        (Complex.I * ((conj ω - ω) / 2)) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q)) * (tLayer D ω)ᴴ) := by
  have hX := tLayer_conj_mul_X D hu K hq
  have hZZ : Pauli.toMatrix (Pauli.Z q) * Pauli.toMatrix (Pauli.Z q) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Pauli.toMatrix_Z_apply, Pauli.toMatrix_Z_apply, ite_eq_left rfl, Matrix.one_apply]
      split_ifs with hij
      · rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      · simp
    · intro k _ hkj
      rw [Pauli.toMatrix_Z_apply, Pauli.toMatrix_Z_apply, ite_eq_right hkj, mul_zero]
    · simp
  have hXZZ : Pauli.toMatrix (Pauli.X q * Pauli.Z q) * Pauli.toMatrix (Pauli.Z q) =
      Pauli.toMatrix (Pauli.X q) := by
    rw [map_mul, Matrix.mul_assoc, hZZ, Matrix.mul_one]
  calc tLayer D ω * K * (tLayer D ω)ᴴ * Pauli.toMatrix (Pauli.Y q)
      = Complex.I • ((tLayer D ω * K * (tLayer D ω)ᴴ * Pauli.toMatrix (Pauli.X q)) *
          Pauli.toMatrix (Pauli.Z q)) := by
        rw [toMatrix_Y_eq_I_smul_X_mul_Z, map_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
    _ = Complex.I • ((((ω + conj ω) / 2) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q)) * (tLayer D ω)ᴴ) +
        ((conj ω - ω) / 2) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q * Pauli.Z q)) * (tLayer D ω)ᴴ)) *
          Pauli.toMatrix (Pauli.Z q)) := by rw [hX]
    _ = Complex.I • (((ω + conj ω) / 2) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q * Pauli.Z q)) * (tLayer D ω)ᴴ) +
        ((conj ω - ω) / 2) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q)) * (tLayer D ω)ᴴ)) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
          (tLayer_conj_mul_of_x_zero D hu _ (Pauli.Z q) fun _ _ => rfl).1,
          (tLayer_conj_mul_of_x_zero D hu _ (Pauli.Z q) fun _ _ => rfl).1,
          Matrix.mul_assoc K, Matrix.mul_assoc K, ← map_mul, hXZZ]
    _ = ((ω + conj ω) / 2) • (tLayer D ω * (K * Pauli.toMatrix (Pauli.Y q)) * (tLayer D ω)ᴴ) +
        (Complex.I * ((conj ω - ω) / 2)) •
          (tLayer D ω * (K * Pauli.toMatrix (Pauli.X q)) * (tLayer D ω)ᴴ) := by
        rw [toMatrix_Y_eq_I_smul_X_mul_Z, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          smul_add, smul_smul, smul_smul, smul_smul, mul_comm Complex.I]

/-- The branch index of `toFaultedQICCircuit cc (cc.singleFault μ.step μ.pauli)` corresponding to
raw measurement record `r`. -/
def coreBranchIdx (μ : CoreMech) (r : Fin cc.numMeas → F2) :
    (FlatCircuit.toFaultedQICCircuit cc (cc.singleFault μ.step μ.pauli)).Index :=
  (FlatCircuit.rawFaultedReadoutEquiv cc (cc.singleFault μ.step μ.pauli)).symm r

/-- **Identification of a step-0 faulted branch with the circuit semantics**: for any single-qubit
Pauli `(q, τ)` whose `X` part vanishes on the data, inserting it before `T_D†` equals `tCheck` for
the core fault `CoreMech.one 0 q τ`. -/
theorem tBranch_mul_of_x_zero_eq_tCheck (hu : conj ω * ω = 1) (q : Fin 13) (τ : SinglePauliType)
    (hx : ∀ d ∈ dataSet, (τ.toPauli q).x d = 0) (r : Fin cc.numMeas → F2) :
    tBranch ω r * Pauli.toMatrix (τ.toPauli q) =
      tCheck ω (.one 0 q τ) (coreBranchIdx (.one 0 q τ) r) := by
  rw [tBranch, (tLayer_conj_mul_of_x_zero dataSet hu _ (τ.toPauli q) hx).1]
  have h0 := FlatCircuit.branchOp_mul_toMatrix_eq_toFaultedQICCircuit_kraus cc (τ.toPauli q) r
  have hsf : cc.singleFault (CoreMech.one 0 q τ).step (CoreMech.one 0 q τ).pauli =
      Function.update (fun _ => (1 : Pauli (Fin 13))) 0 (τ.toPauli q) := rfl
  rw [h0]
  rfl

/-- **Identification of a final-step faulted branch with the circuit semantics**: for any
single-qubit Pauli `(q, τ)` whose `X` part vanishes on the data, inserting it after `T_D` equals
`tCheck` for the core fault `CoreMech.one ⟨37, _⟩ q τ`. -/
theorem toMatrix_mul_tBranch_of_x_zero_eq_tCheck (hu : conj ω * ω = 1) (q : Fin 13)
    (τ : SinglePauliType) (hx : ∀ d ∈ dataSet, (τ.toPauli q).x d = 0) (r : Fin cc.numMeas → F2) :
    Pauli.toMatrix (τ.toPauli q) * tBranch ω r =
      tCheck ω (.one ⟨37, by omega⟩ q τ) (coreBranchIdx (.one ⟨37, by omega⟩ q τ) r) := by
  rw [tBranch, (tLayer_conj_mul_of_x_zero dataSet hu _ (τ.toPauli q) hx).2]
  have hL := FlatCircuit.toMatrix_mul_branchOp_eq_toFaultedQICCircuit_kraus cc (τ.toPauli q) r
  have hstep : (CoreMech.one ⟨37, by omega⟩ q τ).step = Fin.last cc.length := by
    apply Fin.ext
    change 37 = cc.length
    exact length_cc.symm
  have hsf : cc.singleFault (CoreMech.one ⟨37, by omega⟩ q τ).step
      (CoreMech.one ⟨37, by omega⟩ q τ).pauli =
      Function.update (fun _ => (1 : Pauli (Fin 13))) (Fin.last cc.length) (τ.toPauli q) := by
    rw [hstep]; rfl
  rw [tCheck, coreBranchIdx, hL]
  revert hsf
  generalize cc.singleFault (CoreMech.one ⟨37, by omega⟩ q τ).step
    (CoreMech.one ⟨37, by omega⟩ q τ).pauli = f
  rintro rfl
  rfl

/-- **Step-0 circuit-semantics form of `X_q` before `T_D†`**: for `q ∈ dataSet`, inserting `X_q`
before `T_D†` is a linear combination of the two step-0 core Kraus operators `tCheck` for `X_q`
and `Y_q`. -/
theorem tBranch_mul_X_eq_tCheck (hu : conj ω * ω = 1) {q : Fin 13} (hq : q ∈ dataSet)
    (r : Fin cc.numMeas → F2) :
    tBranch ω r * Pauli.toMatrix (Pauli.X q) =
      ((ω + conj ω) / 2) • tCheck ω (.one 0 q .X) (coreBranchIdx (.one 0 q .X) r) +
        ((-Complex.I) * ((conj ω - ω) / 2)) •
          tCheck ω (.one 0 q .Y) (coreBranchIdx (.one 0 q .Y) r) := by
  rw [tBranch, tLayer_conj_mul_X dataSet hu _ hq]
  have hXZ : Pauli.toMatrix (Pauli.X q * Pauli.Z q) =
      (-Complex.I) • Pauli.toMatrix (Pauli.Y q) := by
    rw [toMatrix_Y_eq_I_smul_X_mul_Z, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hX0 := FlatCircuit.branchOp_mul_toMatrix_eq_toFaultedQICCircuit_kraus cc (Pauli.X q) r
  have hY0 := FlatCircuit.branchOp_mul_toMatrix_eq_toFaultedQICCircuit_kraus cc (Pauli.Y q) r
  rw [hXZ, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm _ (-Complex.I),
    hX0, hY0]
  rfl

/-- **Step-0 circuit-semantics form of `Y_q` before `T_D†`**: for `q ∈ dataSet`, inserting `Y_q`
before `T_D†` is a linear combination of the two step-0 core Kraus operators `tCheck` for `Y_q`
and `X_q`. -/
theorem tBranch_mul_Y_eq_tCheck (hu : conj ω * ω = 1) {q : Fin 13} (hq : q ∈ dataSet)
    (r : Fin cc.numMeas → F2) :
    tBranch ω r * Pauli.toMatrix (Pauli.Y q) =
      ((ω + conj ω) / 2) • tCheck ω (.one 0 q .Y) (coreBranchIdx (.one 0 q .Y) r) +
        (Complex.I * ((conj ω - ω) / 2)) •
          tCheck ω (.one 0 q .X) (coreBranchIdx (.one 0 q .X) r) := by
  rw [tBranch, tLayer_conj_mul_Y dataSet hu _ hq]
  have hX0 := FlatCircuit.branchOp_mul_toMatrix_eq_toFaultedQICCircuit_kraus cc (Pauli.X q) r
  have hY0 := FlatCircuit.branchOp_mul_toMatrix_eq_toFaultedQICCircuit_kraus cc (Pauli.Y q) r
  rw [hX0, hY0]
  rfl

/-- **All single faults of the full `T` double-check circuit**: a single-qubit Pauli before `T_D†`,
any single fault of the Clifford core (`CoreMech`), or a single-qubit Pauli after `T_D`. -/
inductive FullTMech where
  /-- A single-qubit Pauli `τ` on qubit `q` immediately before the `T_D†` layer. -/
  | beforeT (q : Fin 13) (τ : SinglePauliType) : FullTMech
  /-- A single Pauli fault `μ` inside the Clifford core (1-qubit before any step, or 2-qubit after
  any controlled-NOT gate). -/
  | core (μ : CoreMech) : FullTMech
  /-- A single-qubit Pauli `τ` on qubit `q` immediately after the `T_D` layer. -/
  | afterT (q : Fin 13) (τ : SinglePauliType) : FullTMech
  deriving DecidableEq, Fintype

/-- The branch operator of the full `T` double-check circuit with fault `μ : FullTMech` at raw
measurement record `r`. -/
noncomputable def fullTBranch (ω : ℂ) : FullTMech → (Fin cc.numMeas → F2) →
    Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ
  | .beforeT q τ, r => tBranch ω r * Pauli.toMatrix (τ.toPauli q)
  | .core m, r => tCheck ω m (coreBranchIdx m r)
  | .afterT q τ, r => Pauli.toMatrix (τ.toPauli q) * tBranch ω r

/-- Every data qubit of `tri7` belongs to at least one face, and both `X_q` and `Y_q` injected at
step `0` of `core` propagate to a Pauli anticommuting with that face's `Z(f)` check. -/
private theorem exists_face_step0_anticomm {q : Fin 13} (hq : q ∈ dataSet) :
    ∃ f : Fin 3, faceVec f q = 1 ∧
      dotNat 13 (propMask core 0 (CoreMech.one 0 q .X).masks).1 (faceMask f) = true ∧
      dotNat 13 (propMask core 0 (CoreMech.one 0 q .Y).masks).1 (faceMask f) = true := by
  have hall : ∀ q' ∈ dataList, ∃ f : Fin 3, faceVec f q' = 1 ∧
      dotNat 13 (propMask core 0 (CoreMech.one 0 q' .X).masks).1 (faceMask f) = true ∧
      dotNat 13 (propMask core 0 (CoreMech.one 0 q' .Y).masks).1 (faceMask f) = true := by
    decide +kernel
  exact hall q (mem_dataSet.1 hq)

private theorem tCheck_mulVec_ofZ_neg (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1) (m : CoreMech)
    (f : Fin 3)
    (hf : (cc.cumErr (cc.singleFault m.step m.pauli) (Fin.last cc.length)).x ⬝ᵥ faceVec f = 1)
    {v : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v) (r : Fin cc.numMeas → F2) :
    Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ (tCheck ω m (coreBranchIdx m r) *ᵥ v) =
      -(tCheck ω m (coreBranchIdx m r) *ᵥ v) := by
  set P := cc.cumErr (cc.singleFault m.step m.pauli) (Fin.last cc.length)
  have hform : Symp.form P.toSymp (GenPauli.ofZ (faceVec f) : Pauli (Fin 13)).toSymp = 1 := by
    rw [Symp.form_apply]
    simpa [GenPauli.toSymp] using hf
  have hanti := tLayer_conj_anticomm_ofZ dataSet hu P (faceVec f) hform
  have hanti' : Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *
      (tLayer dataSet ω * Pauli.toMatrix P * (tLayer dataSet ω)ᴴ) =
      -((tLayer dataSet ω * Pauli.toMatrix P * (tLayer dataSet ω)ᴴ) *
        Pauli.toMatrix (GenPauli.ofZ (faceVec f))) := by
    rw [hanti, neg_neg]
  have hbranch := (tCheck_single_fault ω hu m).1 (coreBranchIdx m r)
  set r' : Fin cc.numMeas → F2 :=
    FlatCircuit.rawFaultedReadout cc (cc.singleFault m.step m.pauli) (coreBranchIdx m r) +
      cc.recordShift (cc.singleFault m.step m.pauli) 0
  have hwc := (isGridCodeState_tBranch hu hω hv r').2.1 f
  rw [hbranch, ← mulVec_mulVec, mulVec_mulVec, hanti', neg_mulVec, ← mulVec_mulVec, hwc]

/-- **Unified single-fault theorem for the full `T` double-check circuit** (Gidney–Shutty–Jones,
arXiv:2409.17595, §3, figure `cat-check-d3` with `S` replaced by `T`). For every single fault
`μ : FullTMech` — any single-qubit Pauli before `T_D†`, any single-qubit Pauli before any of the
37 steps of the core or after the last, any two-qubit Pauli after any of its 24 controlled-NOT
gates, or any single-qubit Pauli after `T_D` — and every code state `v` of `tri7` with the partners
in `|+⟩` (`IsGridCodeState v`), one of four cases holds uniformly over all measurement records `r`:
1. **Core detector triggered**: `fullTBranch ω μ` equals a core fault `tCheck ω m` whose core
   detector flips (`maskMatrix cc.numMeas coreDetMask *ᵥ s ≠ 0`);
2. **`Z`-face check triggered**: there is a face `f` of `tri7` such that `Z(f)` acts as `-1` on
   `fullTBranch ω μ r *ᵥ v` for every record `r` (this covers mixed-`X` core faults, `X`/`Y` data
   faults before `T_D†` despite their superposition into two core faults, and `X`/`Y` data faults
   after `T_D`);
3. **`X`-face check triggered**: there is a face `f` of `tri7` such that `X(f)` acts as `-1` on
   `fullTBranch ω μ r *ᵥ v` for every record `r`;
4. **Harmless stabilizer on the code space**: on every record `r`, `fullTBranch ω μ r *ᵥ v` equals
   `± Q *ᵥ (tBranch ω (r + s) *ᵥ v)` where `s` flips no core detector, `Q` has no `X` part on the
   data, and `Q`'s data `Z` part lies in the span of the faces of `tri7` (hence fixes the code
   space). -/
theorem tCheck_full_single_fault (hu : conj ω * ω = 1) (hω : ω ^ 4 = -1)
    {v : (Fin 13 → F2) → ℂ} (hv : IsGridCodeState v) (μ : FullTMech) :
    (∃ m : CoreMech,
        (∀ r, fullTBranch ω μ r = tCheck ω m (coreBranchIdx m r)) ∧
        maskMatrix cc.numMeas coreDetMask *ᵥ
          cc.recordShift (cc.singleFault m.step m.pauli) 0 ≠ 0) ∨
      (∃ f : Fin 3, ∀ r, Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ (fullTBranch ω μ r *ᵥ v) =
        -(fullTBranch ω μ r *ᵥ v)) ∨
      (∃ f : Fin 3, ∀ r, Pauli.toMatrix (GenPauli.ofX (faceVec f)) *ᵥ (fullTBranch ω μ r *ᵥ v) =
        -(fullTBranch ω μ r *ᵥ v)) ∨
      (∃ (s : Fin cc.numMeas → F2),
        maskMatrix cc.numMeas coreDetMask *ᵥ s = 0 ∧
        ∀ r, ∃ (Q : Pauli (Fin 13)) (σ : ℂ),
          (∀ q ∈ dataSet, Q.x q = 0) ∧
          (∃ m ∈ faceSpanMasks, ∀ q ∈ dataSet, Q.z q = vecOfMask 13 m q) ∧
          σ ^ 2 = 1 ∧
          fullTBranch ω μ r *ᵥ v = σ • (Pauli.toMatrix Q *ᵥ (tBranch ω (r + s) *ᵥ v))) := by
  have handleCore : ∀ m : CoreMech, (∀ r, fullTBranch ω μ r = tCheck ω m (coreBranchIdx m r)) →
      (∃ m' : CoreMech,
          (∀ r, fullTBranch ω μ r = tCheck ω m' (coreBranchIdx m' r)) ∧
          maskMatrix cc.numMeas coreDetMask *ᵥ
            cc.recordShift (cc.singleFault m'.step m'.pauli) 0 ≠ 0) ∨
        (∃ f : Fin 3, ∀ r, Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ (fullTBranch ω μ r *ᵥ v) =
          -(fullTBranch ω μ r *ᵥ v)) ∨
        (∃ f : Fin 3, ∀ r, Pauli.toMatrix (GenPauli.ofX (faceVec f)) *ᵥ (fullTBranch ω μ r *ᵥ v) =
          -(fullTBranch ω μ r *ᵥ v)) ∨
        (∃ (s : Fin cc.numMeas → F2),
          maskMatrix cc.numMeas coreDetMask *ᵥ s = 0 ∧
          ∀ r, ∃ (Q : Pauli (Fin 13)) (σ : ℂ),
            (∀ q ∈ dataSet, Q.x q = 0) ∧
            (∃ k ∈ faceSpanMasks, ∀ q ∈ dataSet, Q.z q = vecOfMask 13 k q) ∧
            σ ^ 2 = 1 ∧
            fullTBranch ω μ r *ᵥ v = σ • (Pauli.toMatrix Q *ᵥ (tBranch ω (r + s) *ᵥ v))) := by
    intro m heq
    have hsf := (tCheck_single_fault ω hu m).2
    by_cases hdet : maskMatrix cc.numMeas coreDetMask *ᵥ
        cc.recordShift (cc.singleFault m.step m.pauli) 0 ≠ 0
    · exact Or.inl ⟨m, heq, hdet⟩
    push Not at hdet
    rcases hsf with hdet' | ⟨f, hf⟩ | ⟨hx, ⟨f, hf⟩ | ⟨k, hk, hkz⟩⟩
    · exact absurd hdet hdet'
    · exact Or.inr (Or.inl ⟨f, fun r => by
        rw [heq r]; exact tCheck_mulVec_ofZ_neg hu hω m f hf hv r⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨f, fun r => ?_⟩))
      rw [heq r, (tCheck_mulVec_faces hu hω m hx hv (coreBranchIdx m r) f).2, hf]
      simp [show (1 : F2).val = 1 from rfl]
    · refine Or.inr (Or.inr (Or.inr ⟨cc.recordShift (cc.singleFault m.step m.pauli) 0, hdet,
        fun r => ?_⟩))
      obtain ⟨Q, hQx, hQz, σ, hσ, hw⟩ :=
        tCheck_mulVec_of_x_const hu m hx v hv.1 (coreBranchIdx m r)
      have hraw : FlatCircuit.rawFaultedReadout cc (cc.singleFault m.step m.pauli)
          (coreBranchIdx m r) = r := by
        rw [coreBranchIdx, ← FlatCircuit.rawFaultedReadoutEquiv_apply]
        exact (FlatCircuit.rawFaultedReadoutEquiv cc _).apply_symm_apply r
      rw [hraw] at hw
      refine ⟨Q, σ, hQx, ⟨k, hk, fun q hq => (hQz q hq).trans (hkz q hq)⟩, hσ, ?_⟩
      rw [heq r, hw]
  cases μ with
  | core m => exact handleCore m fun _ => rfl
  | beforeT q τ =>
    by_cases hq : q ∈ dataSet
    · cases τ with
      | Z =>
        exact handleCore (.one 0 q .Z) fun r =>
          tBranch_mul_of_x_zero_eq_tCheck hu q .Z (fun _ _ => rfl) r
      | X =>
        obtain ⟨f, -, hfX, hfY⟩ := exists_face_step0_anticomm hq
        have hPX : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .X).step
            (CoreMech.one 0 q .X).pauli) (Fin.last cc.length)).x ⬝ᵥ faceVec f = 1 := by
          have hx := congrArg Symp.x (toSymp_cumErr (.one 0 q .X))
          have hx' : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .X).step
              (CoreMech.one 0 q .X).pauli) (Fin.last cc.length)).x =
              vecOfMask 13 (propMask core 0 (CoreMech.one 0 q .X).masks).1 := hx
          rw [hx']
          have hd := dotNat_eq_dotProduct 13
            (propMask core 0 (CoreMech.one 0 q .X).masks).1 (faceMask f)
          simp only [hfX, ↓reduceIte] at hd
          exact hd.symm
        have hPY : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .Y).step
            (CoreMech.one 0 q .Y).pauli) (Fin.last cc.length)).x ⬝ᵥ faceVec f = 1 := by
          have hx := congrArg Symp.x (toSymp_cumErr (.one 0 q .Y))
          have hx' : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .Y).step
              (CoreMech.one 0 q .Y).pauli) (Fin.last cc.length)).x =
              vecOfMask 13 (propMask core 0 (CoreMech.one 0 q .Y).masks).1 := hx
          rw [hx']
          have hd := dotNat_eq_dotProduct 13
            (propMask core 0 (CoreMech.one 0 q .Y).masks).1 (faceMask f)
          simp only [hfY, ↓reduceIte] at hd
          exact hd.symm
        refine Or.inr (Or.inl ⟨f, fun r => ?_⟩)
        change Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ
            ((tBranch ω r * Pauli.toMatrix (Pauli.X q)) *ᵥ v) =
          -((tBranch ω r * Pauli.toMatrix (Pauli.X q)) *ᵥ v)
        rw [tBranch_mul_X_eq_tCheck hu hq r, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          tCheck_mulVec_ofZ_neg hu hω (.one 0 q .X) f hPX hv r,
          tCheck_mulVec_ofZ_neg hu hω (.one 0 q .Y) f hPY hv r]
        simp [smul_neg, neg_add_rev, add_comm]
      | Y =>
        obtain ⟨f, -, hfX, hfY⟩ := exists_face_step0_anticomm hq
        have hPX : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .X).step
            (CoreMech.one 0 q .X).pauli) (Fin.last cc.length)).x ⬝ᵥ faceVec f = 1 := by
          have hx := congrArg Symp.x (toSymp_cumErr (.one 0 q .X))
          have hx' : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .X).step
              (CoreMech.one 0 q .X).pauli) (Fin.last cc.length)).x =
              vecOfMask 13 (propMask core 0 (CoreMech.one 0 q .X).masks).1 := hx
          rw [hx']
          have hd := dotNat_eq_dotProduct 13
            (propMask core 0 (CoreMech.one 0 q .X).masks).1 (faceMask f)
          simp only [hfX, ↓reduceIte] at hd
          exact hd.symm
        have hPY : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .Y).step
            (CoreMech.one 0 q .Y).pauli) (Fin.last cc.length)).x ⬝ᵥ faceVec f = 1 := by
          have hx := congrArg Symp.x (toSymp_cumErr (.one 0 q .Y))
          have hx' : (cc.cumErr (cc.singleFault (CoreMech.one 0 q .Y).step
              (CoreMech.one 0 q .Y).pauli) (Fin.last cc.length)).x =
              vecOfMask 13 (propMask core 0 (CoreMech.one 0 q .Y).masks).1 := hx
          rw [hx']
          have hd := dotNat_eq_dotProduct 13
            (propMask core 0 (CoreMech.one 0 q .Y).masks).1 (faceMask f)
          simp only [hfY, ↓reduceIte] at hd
          exact hd.symm
        refine Or.inr (Or.inl ⟨f, fun r => ?_⟩)
        change Pauli.toMatrix (GenPauli.ofZ (faceVec f)) *ᵥ
            ((tBranch ω r * Pauli.toMatrix (Pauli.Y q)) *ᵥ v) =
          -((tBranch ω r * Pauli.toMatrix (Pauli.Y q)) *ᵥ v)
        rw [tBranch_mul_Y_eq_tCheck hu hq r, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          tCheck_mulVec_ofZ_neg hu hω (.one 0 q .Y) f hPY hv r,
          tCheck_mulVec_ofZ_neg hu hω (.one 0 q .X) f hPX hv r]
        simp [smul_neg, neg_add_rev, add_comm]
    · have hx : ∀ d ∈ dataSet, (τ.toPauli q).x d = 0 := by
        intro d hd
        have hne : d ≠ q := fun h => hq (h ▸ hd)
        cases τ <;> simp [SinglePauliType.toPauli, Pauli.X, Pauli.Y, Pauli.Z, hne]
      exact handleCore (.one 0 q τ) fun r => tBranch_mul_of_x_zero_eq_tCheck hu q τ hx r
  | afterT q τ =>
    by_cases hq : q ∈ dataSet
    · cases τ with
      | Z =>
        exact handleCore (.one ⟨37, by omega⟩ q .Z) fun r =>
          toMatrix_mul_tBranch_of_x_zero_eq_tCheck hu q .Z (fun _ _ => rfl) r
      | X =>
        obtain ⟨f, hfq, -, -⟩ := exists_face_step0_anticomm hq
        refine Or.inr (Or.inl ⟨f, fun r => ?_⟩)
        simp only [fullTBranch, SinglePauliType.toPauli]
        have hform : Symp.form (GenPauli.ofZ (faceVec f) : Pauli (Fin 13)).toSymp
            (Pauli.X q : Pauli (Fin 13)).toSymp = 1 := by
          have hall : ∀ (f' : Fin 3) (q' : Fin 13),
              Symp.form (GenPauli.ofZ (faceVec f') : Pauli (Fin 13)).toSymp
                (Pauli.X q' : Pauli (Fin 13)).toSymp = faceVec f' q' := by decide +kernel
          rw [hall f q, hfq]
        rw [← mulVec_mulVec, mulVec_mulVec, toMatrix_mul_eq_sign, hform,
          show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul, neg_mulVec, ← mulVec_mulVec,
          (isGridCodeState_tBranch hu hω hv r).2.1 f]
      | Y =>
        obtain ⟨f, hfq, -, -⟩ := exists_face_step0_anticomm hq
        refine Or.inr (Or.inl ⟨f, fun r => ?_⟩)
        simp only [fullTBranch, SinglePauliType.toPauli]
        have hform : Symp.form (GenPauli.ofZ (faceVec f) : Pauli (Fin 13)).toSymp
            (Pauli.Y q : Pauli (Fin 13)).toSymp = 1 := by
          have hall : ∀ (f' : Fin 3) (q' : Fin 13),
              Symp.form (GenPauli.ofZ (faceVec f') : Pauli (Fin 13)).toSymp
                (Pauli.Y q' : Pauli (Fin 13)).toSymp = faceVec f' q' := by decide +kernel
          rw [hall f q, hfq]
        rw [← mulVec_mulVec, mulVec_mulVec, toMatrix_mul_eq_sign, hform,
          show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul, neg_mulVec, ← mulVec_mulVec,
          (isGridCodeState_tBranch hu hω hv r).2.1 f]
    · have hx : ∀ d ∈ dataSet, (τ.toPauli q).x d = 0 := by
        intro d hd
        have hne : d ≠ q := fun h => hq (h ▸ hd)
        cases τ <;> simp [SinglePauliType.toPauli, Pauli.X, Pauli.Y, Pauli.Z, hne]
      exact handleCore (.one ⟨37, by omega⟩ q τ) fun r =>
        toMatrix_mul_tBranch_of_x_zero_eq_tCheck hu q τ hx r

end FullTCircuit

end GHZDoubleCheckT
