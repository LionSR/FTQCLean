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

end GHZDoubleCheckT
