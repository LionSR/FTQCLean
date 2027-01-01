/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.StarDotProduct
import FTQCLean.FT.Postselection.MagicCheck.GSJ
import Mathlib.Algebra.Order.Chebyshev

/-!
# The GSJ `d = 3` check circuit with any set of faults

`full S`: the circuit of `CheckGSJ` with the fault terms `S ⊆ faults` (606 terms) inserted;
`out S`: its normalized accepted data output. Coherent faults of size `≤ q` at every location
expand as `∑ S, c S • out S` with `‖c S‖ ≤ q ^ #S`.
* `out_empty`: with no fault the output is exactly the magic state.
* `out_single`: one fault gives no component orthogonal to the magic state.

* `gsj_bound`: the code component orthogonal to `m̄` is `≤ e (606 q)² ‖φ‖ ‖m̄‖`, normalized
  against `‖m̄‖` (not the accepted norm). The exponent 2 is tight (Chan, Strikis, Sun, Cai,
  arXiv:2609.17706; not proved here). Not vacuous: numerically, the two faults `X₃` at
  `(true, 9)` and `Y₇` at `(false, 12)` give a wrong component `‖m̄‖/2`
  (`CheckGSJWitness.wrong_pair`, proved; also `gsj_lean_model_check.py`).

Faults on the `T` gates are covered only as faults just after `T†` or just before `T`.
Departures from GSJ: the last layer is the first reversed gate by gate (the same operator);
`MX 5`, `RX 5` are one postselected reset `(1 + X₅)/2`.
-/

open Matrix Finset Pauli Cultivation ColorCode2D GSJCertificate CheckCircuit CheckGSJ

namespace CheckGSJBound

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A gate list with an insertion before the first gate and after every gate. -/
noncomputable def run :
    CliffordCircuit ι → (ℕ → Matrix (ι → F2) (ι → F2) ℂ) → Matrix (ι → F2) (ι → F2) ℂ
  | [], ins => ins 0
  | g :: L, ins => run L (fun n => ins (n + 1)) * g.toMatrix * ins 0

theorem run_one (L : CliffordCircuit ι) :
    run L (fun _ => 1) = CliffordCircuit.toMatrix L := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [run, ih, CliffordCircuit.toMatrix]

theorem run_single (L : CliffordCircuit ι) (E : Matrix (ι → F2) (ι → F2) ℂ) :
    ∀ i ≤ L.length, run L (fun n => if n = i then E else 1) =
      CliffordCircuit.toMatrix (L.drop i) * E * CliffordCircuit.toMatrix (L.take i) := by
  induction L with
  | nil => intro i hi; obtain rfl : i = 0 := by simpa using hi
           simp [run, CliffordCircuit.toMatrix]
  | cons g L ih =>
    rintro (_ | i) hi
    · simp [run, run_one, CliffordCircuit.toMatrix]
    · simp only [run, Nat.add_right_cancel_iff, ih i (by simpa using hi), List.drop_succ_cons,
        List.take_succ_cons, CliffordCircuit.toMatrix]
      simp [Matrix.mul_assoc]

theorem run_mem (L : CliffordCircuit ι) (ins : ℕ → Matrix (ι → F2) (ι → F2) ℂ)
    (h : ∀ n, ins n ∈ unitaryGroup (ι → F2) ℂ) : run L ins ∈ unitaryGroup _ ℂ := by
  induction L generalizing ins with
  | nil => rw [run]; exact h 0
  | cons g L ih =>
    rw [run]
    have h1 := ih (fun n => ins (n + 1)) fun n => h (n + 1)
    have h2 := g.toMatrix_mem_unitaryGroup
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) (h 0)

end General

theorem faults_length : faults.length = 606 := by decide +kernel

/-- The number of fault terms. -/
abbrev N : ℕ := 606

/-- The fault term `k`. -/
def fault (k : Fin N) : (Bool × ℕ) × Pauli (Fin 13) := faults.get (Fin.cast faults_length.symm k)

theorem fault_mem (k : Fin N) : fault k ∈ faults := List.get_mem _ _

/-- The faults of `S` at the position `(b, n)`, multiplied. -/
noncomputable def ins (S : Finset (Fin N)) (b : Bool) (n : ℕ) :
    Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  (((List.finRange N).filter fun k => k ∈ S ∧ (fault k).1 = (b, n)).map
    fun k => toMatrix (fault k).2).prod

/-- **The check circuit with the faults `S`.** -/
noncomputable def full (S : Finset (Fin N)) : Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  run gB (ins S false) * p5 1 * run gA (ins S true)

/-- **The accepted data output**, normalized by the partner postselection. -/
noncomputable def out (S : Finset (Fin N)) : (Fin 7 → F2) → ℂ :=
  (1 / 64 : ℂ) • (tN *ᵥ readout (full S *ᵥ lift (tNᴴ *ᵥ mag)))

theorem ins_single (k : Fin N) (b : Bool) (n : ℕ) :
    ins {k} b n = if n = (fault k).1.2 ∧ b = (fault k).1.1 then toMatrix (fault k).2 else 1 := by
  have : ∀ j : Fin N, (j ∈ ({k} : Finset (Fin N)) ∧ (fault j).1 = (b, n)) ↔
      (j = k ∧ (n = (fault k).1.2 ∧ b = (fault k).1.1)) := fun j => by
    constructor
    · rintro ⟨h1, h2⟩; rw [mem_singleton] at h1; subst h1; rw [h2]; simp
    · rintro ⟨rfl, h1, h2⟩; exact ⟨mem_singleton_self _, by rw [h1, h2]⟩
  simp only [ins, this]
  split_ifs with h
  · simp only [h, and_self, and_true]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange k)]
    simp
  · simp [h]

theorem full_single (k : Fin N) : full {k} = kOp (fault k).1 (fault k).2 := by
  have hl : (fault k).1.2 ≤ 12 := by
    have : ∀ f ∈ faults, f.1.2 ≤ 12 := by decide +kernel
    exact this _ (fault_mem k)
  have hi := fun b n => ins_single k b n
  rcases hk : fault k with ⟨⟨b, i⟩, E⟩
  rw [hk] at hl hi
  simp only [full, show ins {k} = fun b' n => if n = i ∧ b' = b then toMatrix E else 1 from
    funext₂ hi]
  cases b
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte, and_true, run_one]
    rw [run_single gB _ i (by rw [gB, List.length_reverse, show gA.length = 12 from rfl]; exact hl)]
    simp [kOp, Matrix.mul_assoc]
  · simp only [Bool.false_eq_true, and_false, ↓reduceIte, and_true, run_one]
    rw [run_single gA _ i (by rw [show gA.length = 12 from rfl]; exact hl)]
    simp [kOp, Matrix.mul_assoc]

theorem tN_mul_conjTranspose : tN * tNᴴ = 1 := by
  rw [tN, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x
  simp only [Pi.star_apply, star_prod, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [mul_comm]; exact star_tb_mul _

/-- **No fault: the output is the magic state.** -/
theorem out_empty : out ∅ = mag := by
  have h0 : ins ∅ = fun _ _ => 1 := by funext b n; simp [ins]
  have h1 := ideal_lift 1
  norm_num at h1
  rw [out, full, h0, run_one, run_one, h1, readout_lift, mulVec_smul, smul_smul, mulVec_mulVec,
    tN_mul_conjTranspose, one_mulVec]
  norm_num

/-- **One fault: no wrong magic component.** -/
theorem out_single (k : Fin N) {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace)
    (hφm : star φ ⬝ᵥ mag = 0) : star φ ⬝ᵥ out {k} = 0 := by
  rw [out, dotProduct_smul, full_single, single_fault (fault_mem k) hφ hφm, smul_zero]

/-! ### Norms -/

/-- **A postselected `+1` outcome of a Pauli measurement, between two unitaries, does not
increase the norm.** -/
theorem sq_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι] {U W : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hW : W ∈ unitaryGroup _ ℂ) {x : Pauli ι} (hx : x * x = 1)
    (w : (ι → F2) → ℂ) :
    vecNormSq ((U * ((1 / 2 : ℂ) • (1 + (1 : ℂ) • toMatrix x)) * W) *ᵥ w) ≤ vecNormSq w := by
  have hxx : toMatrix x * toMatrix x = 1 := by rw [← map_mul, hx, map_one]
  have hh : (toMatrix x)ᴴ = toMatrix x := by
    rw [conjTranspose_toMatrix, inv_eq_of_mul_eq_one_right hx]
  set p := (1 / 2 : ℂ) • (1 + (1 : ℂ) • toMatrix x)
  have hp : p * p = p := by
    simp only [p, one_smul, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, one_mul,
      mul_one, hxx]
    rw [show (1 : Matrix (ι → F2) (ι → F2) ℂ) + toMatrix x + (toMatrix x + 1) =
      (2 : ℂ) • (1 + toMatrix x) by rw [two_smul]; abel, smul_smul]; norm_num
  rw [← mulVec_mulVec, ← mulVec_mulVec, vecNormSq_mulVec_of_mem_unitaryGroup hU,
    ← vecNormSq_mulVec_of_mem_unitaryGroup hW w, vecNormSq_eq_sum_norm_sq,
    vecNormSq_eq_sum_norm_sq]
  exact CheckRound.sum_norm_sq_mulVec_le hp (by simp [p, conjTranspose_smul, hh]) _

theorem ins_mem (S : Finset (Fin N)) (b : Bool) (n : ℕ) : ins S b n ∈ unitaryGroup _ ℂ :=
  Submonoid.list_prod_mem _ fun _ hM => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hM; exact toMatrix_mem_unitaryGroup _

theorem sq_full_le (S : Finset (Fin N)) (w : V13) : vecNormSq (full S *ᵥ w) ≤ vecNormSq w :=
  sq_proj_le (run_mem _ _ (ins_mem S false)) (run_mem _ _ (ins_mem S true))
    (by ext i <;> simp [x5, CharTwo.add_self_eq_zero]) w

theorem sum13 (f : (Fin 13 → F2) → ℝ) : ∑ y, f y = ∑ x, ∑ p, f (join x p) := by
  rw [← Fintype.sum_prod_type', ← split.symm.sum_comp]; rfl

theorem sq_lift (w : (Fin 7 → F2) → ℂ) : vecNormSq (lift w) = 64 * vecNormSq w := by
  simp only [vecNormSq_eq_sum_norm_sq, sum13, lift, join_dq, sum_const, card_univ,
      Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_sum]; norm_num

theorem sq_readout_le (u : V13) : vecNormSq (readout u) ≤ 64 * vecNormSq u := by
  rw [vecNormSq_eq_sum_norm_sq, vecNormSq_eq_sum_norm_sq, sum13, mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p => ‖u (join x p)‖)
  simpa using this

theorem sq_out_le (S : Finset (Fin N)) : vecNormSq (out S) ≤ vecNormSq mag := by
  have hT : tN ∈ unitaryGroup _ ℂ := (mem_unitaryGroup_iff').2 tN_unitary
  have hT' : tNᴴ ∈ unitaryGroup _ ℂ := (mem_unitaryGroup_iff').2 (by
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]; exact tN_mul_conjTranspose)
  have h1 := sq_readout_le (full S *ᵥ lift (tNᴴ *ᵥ mag))
  have h2 := sq_full_le S (lift (tNᴴ *ᵥ mag))
  rw [sq_lift, vecNormSq_mulVec_of_mem_unitaryGroup hT'] at h2
  have : vecNormSq (out S) = (1 / 4096) * vecNormSq (readout (full S *ᵥ lift (tNᴴ *ᵥ mag))) := by
    rw [out, ← vecNormSq_mulVec_of_mem_unitaryGroup hT (readout _), vecNormSq_eq_sum_norm_sq,
      vecNormSq_eq_sum_norm_sq, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp [Pi.smul_apply, mul_pow]; norm_num
  rw [this]; nlinarith

theorem norm_dot_le {n : Type*} [Fintype n] (φ w : n → ℂ) :
    ‖star φ ⬝ᵥ w‖ ≤ Real.sqrt (vecNormSq φ * vecNormSq w) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 φ : EuclideanSpace ℂ n) (WithLp.toLp 2 w)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  rw [vecNormSq_eq_sum_norm_sq, vecNormSq_eq_sum_norm_sq,
    Real.sqrt_mul (show (0 : ℝ) ≤ ∑ i, ‖φ i‖ ^ 2 from sum_nonneg fun _ _ => by positivity)]
  convert h using 2 <;> rw [EuclideanSpace.norm_eq]

/-- **The tail of the fault sets with at least `k` faults**, out of `M` fault terms. -/
theorem tail_sum {M : ℕ} (k : ℕ) (hM : 0 < M) {q : ℝ} (hq0 : 0 ≤ q) (hq : M * q ≤ 1) :
    ∑ S : Finset (Fin M), (if k ≤ S.card then q ^ S.card else 0) ≤
      Real.exp 1 * (M * q) ^ k := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have hs := Finset.sum_pow_mul_eq_add_pow (1 / M : ℝ) 1 (univ : Finset (Fin M))
  simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at hs
  have he : (1 / M + 1 : ℝ) ^ M ≤ Real.exp 1 := by
    calc (1 / M + 1 : ℝ) ^ M ≤ Real.exp (1 / M) ^ M :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; field_simp
  calc _ ≤ ∑ S : Finset (Fin M), (M * q) ^ k * (1 / M) ^ S.card :=
        sum_le_sum fun S _ => by
          split_ifs with h
          · rw [show q ^ S.card = (M * q) ^ S.card * (1 / M) ^ S.card by
              rw [← mul_pow, show M * q * (1 / M) = q by field_simp]]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hq h)
              (by positivity)
          · positivity
    _ ≤ _ := by rw [← mul_sum, hs, mul_comm]; gcongr

/-- **The GSJ `d = 3` check circuit with coherent faults: wrong magic is `O(q²)`.** One round,
`d = 3`, exact magic input, coherent faults of size `≤ q` at every location, expanded as
`∑ S, c S • out S` with `‖c S‖ ≤ q ^ #S` over the 606 fault terms. For every code vector `φ`
orthogonal to the magic state `m̄`, the accepted output has `|⟨φ, out⟩| ≤ e (606 q)² ‖φ‖ ‖m̄‖`.
The normalization is against `‖m̄‖` (the ideal accepted output, `out_empty`), not against the
accepted norm. -/
theorem gsj_bound (c : Finset (Fin N) → ℂ) {q : ℝ} (hc : ∀ S, ‖c S‖ ≤ q ^ S.card) (hq0 : 0 ≤ q)
    (hq : 606 * q ≤ 1) {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace)
    (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ ∑ S, c S • out S‖ ≤ Real.exp 1 * (606 * q) ^ 2 * Real.sqrt (vecNormSq φ * vecNormSq
        mag) := by
  have ht := tail_sum (M := N) 2 (by norm_num) hq0 (by simpa [N] using hq)
  simp only [N, Nat.cast_ofNat] at ht
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun S _ => ?_).trans
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _)))
  rw [norm_mul]
  split_ifs with h
  · exact mul_le_mul (hc S) ((norm_dot_le _ _).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (sq_out_le S) (vecNormSq_nonneg _))))
      (norm_nonneg _) (pow_nonneg hq0 _)
  · have h0 : star φ ⬝ᵥ out S = 0 := by
      rcases Nat.lt_or_ge S.card 1 with h1 | h1
      · rw [card_eq_zero.1 (show S.card = 0 by omega), out_empty, hφm]
      · obtain ⟨k, rfl⟩ := card_eq_one.1 (show S.card = 1 by omega)
        exact out_single k hφ hφm
    simp [h0]

end CheckGSJBound
