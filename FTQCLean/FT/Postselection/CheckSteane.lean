/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckInstance
import FTQCLean.Codes.Quantum.CultivationColor

/-!
# The `[[7,1,3]]` color code with the `H_XY` check

`steane_check_bound` is `CheckInstance.check_rounds_bound` for `ColorCode2D.tri7` with
`U = H_XY^{⊗ 7}` (`Cultivation.hxyN`): `T = 4·7 + 6 = 34`. The column `i₀` of `W` spans the
range of the code block: the decoded magic state (`Cultivation.proj_mulVec_eq_smul_magic`; that
identification is not restated here). The check is the ideal `(1 + U)/2`: hook errors of a
check circuit are not modelled, and with real `T` gates they lower the fault distance of the
Gidney–Shutty–Jones check (arXiv:2409.17595; Chan, Strikis, Sun, Cai, arXiv:2609.17706).

**The bounded quantity is identically zero.** In each round the ideal check is the last
operation on the data before the syndrome factor, which is a scalar. On the code sector the check
acts as the code block (`CheckMagic.csec_zero`), and the statement makes the code block the
projector `W diag(1_{i₀}) Wᴴ` onto the column `i₀`. So after every round the code sector lies in
the slice `i₀`, and the left side of `steane_check_bound` is `0`, whatever `q`. The bound carries
no information about logical errors, which cannot occur in the accepted code sector of this
model; the error weight sits in the junk sectors, which are not bounded. A nontrivial statement
needs faults after, or inside, the check. The killed slices are exactly `0`, as in
`RepetitionCheck`.
-/

open Matrix Finset Pauli Cultivation StabilizerSectors

namespace CheckSteane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The conjugation by `H_XY^{⊗ n}`**: `X ↦ Y` and `Z ↦ -Z` on every qubit. -/
def hxyConj (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.x + P.z, P.phase + (hammingNorm P.x : ZMod 4) + 2 * (hammingNorm P.z : ZMod 4)⟩

omit [DecidableEq ι] in
theorem I_pow_hammingNorm (v : ι → F2) :
    Complex.I ^ hammingNorm v = ∏ i, (if v i = 0 then 1 else Complex.I) := by
  classical
  rw [prod_ite, prod_const_one, one_mul, prod_const, hammingNorm]

omit [DecidableEq ι] in
theorem neg_one_pow_dot (u v : ι → F2) :
    (-1 : ℂ) ^ (u ⬝ᵥ v).val = ∏ i, (-1 : ℂ) ^ (u i * v i).val := by
  classical
  simp_rw [← phaseChar_toPhase]
  rw [dotProduct, map_sum]
  generalize (univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem I_pow_natCast_val (m : ℕ) : Complex.I ^ ((m : ZMod 4).val) = Complex.I ^ m := by
  rw [← phaseChar_apply, ← nsmul_one, AddChar.map_nsmul_eq_pow, phaseChar_one]

/-- The entries of `H_XY^{⊗ n}`. -/
theorem hxyN_apply (r s : ι → F2) :
    hxyN ι r s = omega⁻¹ ^ Fintype.card ι * Complex.I ^ hammingNorm r *
      (if r + 1 = s then 1 else 0) := by
  have := hxyN_mulVec_apply (Pi.single s 1) r
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte] at this
  rw [this]
  split_ifs <;> simp

/-- The site identity behind the conjugation. -/
theorem site (t x z : F2) :
    (if t = 0 then 1 else Complex.I) * (-1 : ℂ) ^ (z * (t + x + 1)).val =
      (if x = 0 then 1 else Complex.I) * ((if z = 0 then 1 else Complex.I) ^ 2 *
        ((-1 : ℂ) ^ ((x + z) * (t + x)).val * (if t + x = 0 then 1 else Complex.I))) := by
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- **`H_XY^{⊗ n}` conjugates Pauli operators to Pauli operators.** -/
theorem hxyN_mul_toMatrix (P : Pauli ι) :
    hxyN ι * toMatrix P = toMatrix (hxyConj P) * hxyN ι := by
  ext t s
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single (t + 1), sum_eq_single (t + P.x)]
  · simp only [hxyN_apply, toMatrix_apply, hxyConj, add_add_cancel, ↓reduceIte]
    by_cases hs : t + P.x + 1 = s
    · subst hs
      have hp : ∀ a b c : ZMod 4, Complex.I ^ (a + b + c).val =
          Complex.I ^ a.val * Complex.I ^ b.val * Complex.I ^ c.val := fun a b c => by
        simp only [← phaseChar_apply, AddChar.map_add_eq_mul]
      have h2 : ∀ m : ℕ, Complex.I ^ (2 * (m : ZMod 4)).val = (Complex.I ^ m) ^ 2 := fun m => by
        rw [show (2 * (m : ZMod 4)) = ((m * 2 : ℕ) : ZMod 4) by push_cast; ring,
          I_pow_natCast_val, pow_mul]
      have hc : t + 1 = t + P.x + 1 + P.x := by
        rw [add_right_comm t P.x 1, add_add_cancel]
      simp only [hc, ↓reduceIte, hp, h2, I_pow_natCast_val, mul_one]
      rw [I_pow_hammingNorm, I_pow_hammingNorm, I_pow_hammingNorm, I_pow_hammingNorm,
        neg_one_pow_dot, neg_one_pow_dot, ← prod_pow]
      have := prod_congr rfl fun i (_ : i ∈ univ) => site (t i) (P.x i) (P.z i)
      simp only [prod_mul_distrib, Pi.add_apply, Pi.one_apply] at this ⊢
      linear_combination (omega⁻¹ ^ Fintype.card ι * Complex.I ^ P.phase.val) * this
    · have h1 : ¬ t + 1 = s + P.x := fun h =>
        hs ((add_right_comm t P.x 1).trans (by rw [h, add_add_cancel]))
      simp [h1, hs]
  · intro r _ hr
    rw [toMatrix_apply]
    split_ifs with h
    · exact absurd (by rw [h]; exact (add_add_cancel r P.x).symm) hr
    · rw [zero_mul]
  · simp
  · intro r _ hr
    rw [hxyN_apply]
    split_ifs with h
    · exact absurd h.symm hr
    · rw [mul_zero, zero_mul]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem weight_hxyConj [Fintype ι] (P : Pauli ι) : (hxyConj P).weight = P.weight := by
  refine congrArg card (filter_congr fun i _ => ?_)
  change (P.x i ≠ 0 ∨ P.x i + P.z i ≠ 0) ↔ (P.x i ≠ 0 ∨ P.z i ≠ 0)
  rcases F2.eq_zero_or_eq_one (P.x i) with h | h <;> simp [h]

open ColorCode2D CheckFrame
/-- **`H_XY^{⊗ 7}` is a weight-preserving Clifford check of the `[[7,1,3]]` code.** -/
noncomputable def steaneCheck : CliffordCheck tri7.toStabCode (hxyN (Fin 7)) where
  σ := hxyConj
  conj := hxyN_mul_toMatrix
  weight := weight_hxyConj
  sq := isTransversalCheck_hxyN.sq
  herm := isTransversalCheck_hxyN.herm
  code _ hψ := hxyN_mulVec_mem tri7.toCSSCode tri7.isSelfDual tri7_isDoublyEven ⟨3, rfl⟩
    tri7_numLogical hψ

/-- A Hermitian idempotent on a two-dimensional space that is not a scalar is a rank-one
projector in some unitary basis. -/
theorem exists_rankOne {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = 2)
    {A : Matrix n n ℂ} (hAA : A * A = A) (hH : Aᴴ = A) (hA1 : ∀ c : ℂ, A ≠ c • 1) :
    ∃ W : Matrix n n ℂ, ∃ i₀, Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      A = W * diagonal (fun i => if i = i₀ then 1 else 0) * Wᴴ := by
  have hA : A.IsHermitian := hH
  set W : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hW1 : Wᴴ * W = 1 := Unitary.coe_star_mul_self _
  have hW2 : W * Wᴴ = 1 := Unitary.coe_mul_star_self _
  set d : n → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hs : A = W * diagonal d * Wᴴ := hA.spectral_theorem
  have hD : diagonal d * diagonal d = diagonal d := by
    have h1 : diagonal d = Wᴴ * A * W := by
      rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1, Matrix.one_mul, Matrix.mul_assoc, hW1,
        Matrix.mul_one]
    rw [h1]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul, ← Matrix.mul_assoc A A, hAA]
  have hd : ∀ i, d i = 0 ∨ d i = 1 := fun i => IsIdempotentElem.iff_eq_zero_or_one.1 (by
    have := congrFun (congrFun hD i) i
    rwa [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this)
  obtain ⟨i₀, hi₀⟩ : ∃ i, d i ≠ 0 := not_forall.1 fun h =>
    hA1 0 (by rw [hs, show d = fun _ => 0 from funext h, diagonal_zero]; simp)
  obtain ⟨j, hj⟩ : ∃ i, d i ≠ 1 := not_forall.1 fun h => hA1 1 (by
    rw [hs, show d = fun _ => 1 from funext h, diagonal_one, Matrix.mul_one, hW2, one_smul])
  have hij : j ≠ i₀ := fun h => by rcases hd j with h' | h' <;> simp_all
  have hall : ∀ i, i = i₀ ∨ i = j := fun i => by
    by_contra h
    push Not at h
    have := card_le_univ ({i, i₀, j} : Finset n)
    rw [card_insert_of_notMem (by simp [h.1, h.2]), card_pair hij.symm, hn] at this
    omega
  have hdf : d = fun i => if i = i₀ then 1 else 0 := funext fun i => by
    rcases hall i with rfl | rfl
    · simpa using (hd i).resolve_left hi₀
    · simpa [hij] using (hd i).resolve_right hj
  exact ⟨W, i₀, hW1, hW2, hdf ▸ hs⟩

/-! ### The code block of the Steane code -/
open StabCode MemorylessPostselection CheckInstance
variable {lam κ : Type*} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
  {F : tri7.toStabCode.Frame lam κ} (z : F.toLogicalFrame.ZeroState)

omit [Fintype κ] [DecidableEq κ] in
/-- A code vector expands in the code columns of `embed`. -/
theorem eq_sum_col [Finite κ] {v : (Fin 7 → F2) → ℂ} (hv : v ∈ tri7.toStabCode.codeSpace) :
    v = ∑ x, (star (CheckFrame.col F z (x, 0)) ⬝ᵥ v) • CheckFrame.col F z (x, 0) := by
  classical
  have := Fintype.ofFinite κ
  have h0 : v ∈ syndromeSpace F.gen 0 := by rwa [F.isBasis.isGeneratedBy.syndromeSpace_zero]
  conv_lhs => rw [← one_mulVec v, ← F.embed_mul_conjTranspose z, ← mulVec_mulVec]
  funext c
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single 0]
  · simp [CheckFrame.col, conjTranspose_apply, mul_comm]
  · intro s _ hs
    have := star_dotProduct_eq_zero_of_mem_syndromeSpace (gen_isHermitian F) hs
      (col_mem F z x s) h0
    simp only [dotProduct, CheckFrame.col, Pi.star_apply] at this
    simp only [conjTranspose_apply]
    rw [show (∑ c', star (F.embed z c' (x, s)) * v c') = 0 from this, mul_zero]
  · simp

omit [Fintype κ] [DecidableEq κ] in
/-- **The code block of the `H_XY` check is not a scalar.** -/
theorem codeBlock_ne_smul_one [Finite κ] (c : ℂ) : codeBlock F z (hxyN (Fin 7)) ≠ c • 1 := by
  intro hA
  have hcol : ∀ x, CheckFrame.col F z (x, 0) ∈ tri7.toStabCode.codeSpace := fun x => by
    have := col_mem F z x 0; rwa [F.isBasis.isGeneratedBy.syndromeSpace_zero] at this
  have hC : ∀ v ∈ tri7.toStabCode.codeSpace,
      ((1 / 2 : ℂ) • (1 + hxyN (Fin 7))) *ᵥ v ∈ tri7.toStabCode.codeSpace := fun v hv => by
    rw [smul_mulVec, add_mulVec, one_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv (steaneCheck.code v hv))
  have hx : ∀ x, ((1 / 2 : ℂ) • (1 + hxyN (Fin 7))) *ᵥ CheckFrame.col F z (x, 0) =
      c • CheckFrame.col F z (x, 0) := fun x => by
      rw [eq_sum_col z (hC _ (hcol x))]
      have h1 : ∀ x', star (CheckFrame.col F z (x', 0)) ⬝ᵥ (((1 / 2 : ℂ) • (1 + hxyN (Fin 7))) *ᵥ
          CheckFrame.col F z (x, 0)) = if x' = x then c else 0 := fun x' => by
        rw [← checkDec_apply]
        exact (congrFun (congrFun hA x') x).trans (by simp [Matrix.one_apply])
      simp only [h1, ite_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte]
  have hv := CSSCode.cosetState_mem_codeSpace (C := tri7.toCSSCode) (u := 0) (zero_mem _)
  have hCv := congrFun (show ((1 / 2 : ℂ) • (1 + hxyN (Fin 7))) *ᵥ tri7.toCSSCode.cosetState 0 =
      c • tri7.toCSSCode.cosetState 0 by
    conv_lhs => rw [eq_sum_col z hv]
    rw [mulVec_sum]
    simp only [mulVec_smul, hx, smul_comm _ c]
    rw [← smul_sum, ← eq_sum_col z hv]) 1
  have h1' : (1 : Fin 7 → F2) ∉ LinearCode.ofGenerator tri7.checkMatrix := by
    simpa using one_notMem_C_X tri7.toCSSCode tri7_isDoublyEven ⟨3, rfl⟩
  rw [smul_mulVec, add_mulVec, one_mulVec, hxyN_mulVec_cosetState_zero _ tri7_isDoublyEven] at hCv
  simp [CSSCode.cosetState, h1', omega_ne_zero] at hCv

/-- **The `[[7,1,3]]` color code with the `H_XY^{⊗ 7}` check.** For a least-weight frame and a
unitary eigenbasis `W` of the code block, with every round-dependent choice of coherent
single-qubit data faults and misreports of modulus `≤ q ≤ 1/4352`, after any number `M` of
accepted rounds the code-sector part orthogonal to column `i₀` is at most `(256/5) (2176 q)^3`
times the code-sector norm.

This holds trivially: the left side is `0` for every `q` and `M`, because the ideal check, applied
after the data faults, projects the code sector onto the column `i₀` (module docstring). It says
nothing about logical errors in this model. -/
theorem steane_check_bound :
    ∃ (F : tri7.toStabCode.Frame (Fin tri7.toStabCode.numLogical) (Fin tri7.toStabCode.rank))
      (z : F.toLogicalFrame.ZeroState) (W : Matrix _ _ ℂ) (i₀ : _), F.IsMinWeight ∧
      Wᴴ * W = 1 ∧ codeBlock F z (hxyN (Fin 7)) =
        W * diagonal (fun i => if i = i₀ then 1 else 0) * Wᴴ ∧
      ∀ (Ps : ℕ → CheckRound.Params (Fin 7) (Fin tri7.toStabCode.rank)) (q : ℝ),
        (∀ r, (Ps r).Bounded q) → 0 ≤ q → q ≤ 1 / 4352 → ∀ M,
        ‖qv i₀ (msect (F := F) W (rounds z (hxyN (Fin 7)) Ps M (CheckInstance.magic W i₀))) 0‖ ≤
          256 / 5 * (2176 * q) ^ 3 *
            ‖sect F (rounds z (hxyN (Fin 7)) Ps M (CheckInstance.magic W i₀)) 0‖ := by
  obtain ⟨Mg, hM⟩ := tri7.toStabCode.exists_isBasis
  obtain ⟨L⟩ := tri7.toStabCode.exists_logicalFrame
  obtain ⟨F, -, -, hF⟩ := exists_frame hM L
  obtain ⟨z⟩ := F.toLogicalFrame.nonempty_zeroState
  have hcard : Fintype.card (Fin tri7.toStabCode.numLogical → F2) = 2 := by simp [tri7_numLogical]
  obtain ⟨W, i₀, hW, hW', hP⟩ := exists_rankOne hcard (codeBlock_mul_self F steaneCheck z hF).1
    (codeBlock_mul_self F steaneCheck z hF).2 (codeBlock_ne_smul_one z)
  have hd : tri7.toStabCode.DistGE 3 := le_distance_iff.1 (by rw [tri7_distance]; rfl)
  have hr : tri7.toStabCode.rank = 6 := by
    have := tri7_numLogical; rw [numLogical, Fintype.card_fin] at this; omega
  have hT : locs (Fin 7) (Fin tri7.toStabCode.rank) = 34 := by simp [locs, hr]; norm_num
  refine ⟨F, z, W, i₀, hF, hW, hP, fun Ps q hPs hq0 hq M => ?_⟩
  have := check_rounds_bound hF hd hW hP steaneCheck hW' Ps hPs hq0 (by rw [hT]; linarith) M
  rw [hT] at this
  exact this.trans (le_of_eq (by ring))

end CheckSteane
