/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.LongRangeFailure
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.LongRange
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# The measurement-free 4D memory fails for slowly decaying interactions

`power_law_threshold` allows pair interactions with a power law in the distance, for exponents
`α > 4` and a small strength `lam`. **For this scheme the condition on `α` is sharp:**
`power_law_no_threshold` gives, for `α ≤ 4` and every `lam > 0`, noise that destroys the memory.

The argument is that of `FT/LocalDecoder/SweepingMachine/Environment/LongRangeFailure.lean` in two
dimensions. New ancillas are in the state `|+⟩`, so `X_u = 1` for all of them. The couplings
`θ f u X_u X_f` of one data qubit `f` with all ancillas add up. The sum of `(1 + d)^(-α)` over the
ancillas has no bound if `α ≤ 4`, so for large `L` the field can apply a logical `X`, controlled by
an environment qubit in the state `|+⟩`.

*Is the condition `z > D` of Aharonov, Kitaev and Preskill, arXiv:quant-ph/0510231, necessary for
every scheme?* We found no proof, in a short search. They state it as sufficient. J. Preskill,
arXiv:1207.6131, says that his more general condition is sufficient and not necessary. For the
surface code and stochastic errors of pairs of qubits with probability `A p / r²`, A. Fowler and J.
Martinis, arXiv:1401.2466, argue by counting that the errors have no bound for large sizes; their
abstract calls this "a provable lack of a threshold error rate".
-/

open Finset Matrix PersistentEnv NonMarkovianModel
open LocalDecoder.Sweep.Circuit (plusState proj flipSet controlledFlip onSystem stepExp_flipSet
  stepExp_mul_of_intertwines sum_controlledFlip flipSet_mul_self traceDistance_triangle
  traceDistance_of_orthogonal isHermitian_vecMulVec isHermitian_proj proj_mul_proj)
open scoped Kronecker

namespace SweepRule.Unitary

variable {L T : ℕ} [NeZero L]

/-! ### Two orthogonal code states -/

/-- The faces with the directions `0, 1` for which the coordinates in `I` are zero. -/
def plane (I : Finset (Fin 4)) (c : Cell 4 L) : F2 :=
  if c.2 = {0, 1} ∧ ∀ i ∈ I, c.1 i = 0 then 1 else 0

theorem res_dotProduct_plane (F : Cell 4 L → F2) (I : Finset (Fin 4)) :
    res F ⬝ᵥ res (plane I) = ∑ v : Vertex 4 L, if ∀ i ∈ I, v i = 0 then F (v, {0, 1}) else 0 := by
  symm
  refine sum_of_injOn (fun v => (⟨(v, {0, 1}), rfl⟩ : Dat L)) (fun a _ b _ h => ?_)
    (fun _ _ => mem_coe.2 (mem_univ _)) (fun f _ hf => ?_) fun v _ => ?_
  · exact congrArg (fun f : Dat L => f.val.1) h
  · have h : f.val.2 ≠ {0, 1} := fun h => hf ⟨f.val.1, mem_coe.2 (mem_univ _),
      Subtype.ext (Prod.ext rfl h.symm)⟩
    simp only [res, plane, h, false_and, ite_false, mul_zero]
  · simp only [res, plane, true_and, mul_ite, mul_one, mul_zero]

/-- A sum over a plane does not change if the plane is moved along itself. -/
theorem sum_shift {I J : Finset (Fin 4)} (hJ : ∀ j ∈ J, j ∉ I) (g : Fin 4 → Vertex 4 L → F2) :
    ∑ v : Vertex 4 L, (if ∀ i ∈ I, v i = 0 then ∑ j ∈ J, (g j v + g j (v + e j)) else 0) = 0 := by
  have h : ∀ j ∈ J, ∑ v : Vertex 4 L, (if ∀ i ∈ I, v i = 0 then g j (v + e j) else 0) =
      ∑ v : Vertex 4 L, if ∀ i ∈ I, v i = 0 then g j v else 0 := fun j hj => by
    refine Fintype.sum_equiv (Equiv.addRight (e j)) _ _ fun v => if_congr ?_ rfl rfl
    refine forall₂_congr fun i hi => ?_
    have h1 : (e j : Vertex 4 L) i = 0 := 
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi (hJ j hj)) _
    change _ ↔ v i + (e j : Vertex 4 L) i = 0
    rw [h1, add_zero]
  have h' : ∀ v : Vertex 4 L, (if ∀ i ∈ I, v i = 0 then ∑ j ∈ J, (g j v + g j (v + e j)) else 0) =
      ∑ j ∈ J, ((if ∀ i ∈ I, v i = 0 then g j v else 0) +
        if ∀ i ∈ I, v i = 0 then g j (v + e j) else 0) := fun v => by split_ifs <;> simp
  rw [sum_congr rfl fun v _ => h' v, sum_comm]
  exact sum_eq_zero fun j hj => by rw [sum_add_distrib, h j hj]; exact CharTwo.add_self_eq_zero _

/-- The plane `{0, 1}ᶜ` of the dual lattice has no `Z` syndrome, the plane `{0, 1}` no `X` syndrome,
and they meet in one face. -/
theorem plane_facts : (∀ C : Cell 4 L → F2, res (boundary C) ⬝ᵥ res (plane {0, 1}) = 0) ∧
    (∀ C : Cell 4 L → F2, res (Dim.coboundary C) ⬝ᵥ res (plane {2, 3}) = 0) ∧
      res (plane (L := L) {2, 3}) ⬝ᵥ res (plane {0, 1}) = 1 := by
  refine ⟨fun C => ?_, fun C => ?_, ?_⟩
  · rw [res_dotProduct_plane]
    refine (sum_congr rfl fun v _ => if_congr Iff.rfl (sum_congr rfl fun j _ => ?_) rfl).trans
      (sum_shift (J := {0, 1}ᶜ) (by decide) fun j v => C (v - e j, insert j {0, 1}))
    rw [add_sub_cancel_right, add_comm]
  · rw [res_dotProduct_plane]
    exact sum_shift (J := {0, 1}) (by decide) fun j v => C (v, ({0, 1} : Finset (Fin 4)).erase j)
  · rw [res_dotProduct_plane, sum_eq_single_of_mem 0 (mem_univ _) fun v _ hv => ?_]
    · simp [plane]
    · refine ite_eq_right_iff.2 fun h => ite_eq_right fun h' => hv (funext fun i => ?_)
      fin_cases i
      exacts [h 0 (by simp), h 1 (by simp), h'.2 2 (by simp), h'.2 3 (by simp)]

theorem ofX_mulVec {D : Type} [Fintype D] [DecidableEq D] (a : D → F2) (ψ : Vec D) :
    Pauli.toMatrix (Pauli.ofX a) *ᵥ ψ = fun y => ψ (y + a) := by
  funext y
  have h : ∀ z, y = z + a ↔ z = y + a := fun z =>
    ⟨fun h => by rw [h, F2.vec_add_add_cancel], fun h => by rw [h, F2.vec_add_add_cancel]⟩
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofX_x, h, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp

theorem flipSet_mulVec {D : Type} [Fintype D] [DecidableEq D] (S : Finset D) (ψ : Vec D) :
    flipSet S *ᵥ ψ = fun y => ψ (y + ∑ d ∈ S, Pi.single d 1) := ofX_mulVec _ ψ

/-- **A logical flip**: `X` at the faces in `S` maps an encoded state to an orthogonal one. -/
theorem exists_flip (L : ℕ) [NeZero L] : ∃ (S : Finset (Dat L)) (ψ : Vec (Dat L)), IsCode ψ ∧
    IsCode (flipSet S *ᵥ ψ) ∧ star ψ ⬝ᵥ ψ = 1 ∧
      star (flipSet S *ᵥ ψ) ⬝ᵥ (flipSet S *ᵥ ψ) = 1 ∧ star ψ ⬝ᵥ (flipSet S *ᵥ ψ) = 0 := by
  obtain ⟨h1, h2, h3⟩ := plane_facts (L := L)
  set x := res (plane (L := L) {0, 1})
  set z := res (plane (L := L) {2, 3})
  have hS : ∑ d ∈ univ.filter (fun d => x d = 1), Pi.single d (1 : F2) = x := by
    conv_rhs => rw [← univ_sum_single x]
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    rcases F2.eq_zero_or_eq_one (x d) with h | h <;> simp [h]
  obtain ⟨χ, hχ, hχ0⟩ := exists_isCode L
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hχ0
  -- the part of `χ` with one value of the logical `Z`
  let ξ : Vec (Dat L) := fun y => if z ⬝ᵥ y = z ⬝ᵥ y₀ then χ y else 0
  have hξ : IsCode ξ := by
    refine ⟨fun C hC y => ?_, fun C hC y hy => hχ.2 C hC y fun h => hy ?_⟩
    · change (if _ then _ else _) = if _ then _ else _
      rw [dotProduct_add, dotProduct_comm z (res _), h2 C, add_zero, hχ.1 C hC]
    · change (if _ then _ else _) = _
      rw [h, ite_self]
  obtain ⟨χ', -, hc, t, ht, -⟩ := QCode.exists_unit_smul_eq (Q := codeSp L) hξ fun h =>
    hy₀ (by simpa [ξ] using congrFun h y₀)
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, χ' = c • ξ := ⟨t⁻¹, by
    rw [ht, inv_smul_smul₀ fun h => hy₀ (by simpa [ξ, h] using congrFun ht y₀)]⟩
  have hψ := (codeSp L).smul_mem c hξ
  refine ⟨univ.filter fun d => x d = 1, c • ξ, hψ, ?_, hc, ?_, ?_⟩ <;>
    rw [flipSet_mulVec, hS]
  · refine ⟨fun C hC y => ?_, fun C hC y hy => ?_⟩
    · exact (congrArg (c • ξ) (add_right_comm _ _ _)).trans (hψ.1 C hC _)
    · simpa only [dotProduct_add, h1, add_zero] using hψ.2 C hC _ hy
  · exact (Fintype.sum_equiv (Equiv.addRight x) _ (fun y => star ((c • ξ) y) * (c • ξ) y)
      fun _ => rfl).trans hc
  · refine sum_eq_zero fun y _ => ?_
    have h4 : (c • ξ) y = 0 ∨ (c • ξ) (y + x) = 0 := by
      by_cases h : z ⬝ᵥ y = z ⬝ᵥ y₀
      · refine .inr (smul_eq_zero_of_right c (ite_eq_right ?_))
        rw [dotProduct_add, h3, h]
        exact fun h => one_ne_zero (add_eq_left.1 h)
      · exact .inl (smul_eq_zero_of_right c (ite_eq_right h))
    rcases h4 with h4 | h4
    · rw [Pi.star_apply, h4, star_zero, zero_mul]
    · exact mul_eq_zero_of_right _ h4

/-! ### The strength of the field -/

/-- **The sum over the ancillas has no bound**, for every exponent `α ≤ 4`. -/
theorem exists_field_ge {α lam : ℝ} (hα : α ≤ 4) (hlam : 0 < lam) : ∃ L₀ : ℕ, ∀ L [NeZero L],
    L₀ ≤ L → ∀ f : Dat L, Real.pi / 2 ≤
      ∑ u : Anc L, lam * (1 + (qdist (.inr f) (.inl u) : ℝ)) ^ (-α) := by
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (8 * Real.pi / lam)).exists
  refine ⟨2 * N + 1, fun L _ hL f => ?_⟩
  let w : (Σ _ : ℕ, Fin 3 → ℕ) → Fin 4 → ℕ := fun p => Fin.cons (p.1 + 1) p.2
  let φ : (Σ _ : ℕ, Fin 3 → ℕ) → Anc L := fun p =>
    ⟨(f.val.1 + fun j => (w p j : ZMod L), {0}), rfl⟩
  let I := (range N).sigma fun r => Fintype.piFinset fun _ : Fin 3 => range (r + 1)
  have hI : ∀ p ∈ I, p.1 < N ∧ ∀ j, w p j ≤ p.1 + 1 := fun p hp => by
    simp only [I, mem_sigma, mem_range, Fintype.mem_piFinset] at hp
    exact ⟨hp.1, Fin.cases le_rfl fun j => (hp.2 j).le⟩
  have hinj : Set.InjOn φ I := fun p hp p' hp' h => by
    have h1 : w p = w p' := funext fun j => by
      have h2 : (w p j : ZMod L) = w p' j :=
        congrFun (add_left_cancel (congrArg (fun u : Anc L => u.val.1) h)) j
      have h3 := hI p hp
      have h4 := hI p' hp'
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((h3.2 j).trans_lt (by omega)),
        Nat.mod_eq_of_lt ((h4.2 j).trans_lt (by omega))] at h2
    obtain ⟨h2, h3⟩ := Fin.cons_inj.1 h1
    exact Sigma.ext (by omega) (heq_of_eq h3)
  have hterm : ∀ p ∈ I, lam * (((p.1 : ℝ) + 2) ^ 4)⁻¹ ≤
      lam * (1 + (qdist (.inr f) (.inl (φ p)) : ℝ)) ^ (-α) := fun p hp => by
    have h2 := hI p hp
    have h1 : (qdist (.inr f) (.inl (φ p)) : ℝ) ≤ p.1 + 1 := by
      have h3 : qdist (.inr f) (.inl (φ p)) ≤ p.1 + 1 := circ'_le.2 fun j => by
        have h5 : (f.val.1 + fun j => (w p j : ZMod L)) - f.val.1 = fun j => (w p j : ZMod L) :=
          add_sub_cancel_left _ _
        change (((f.val.1 + fun j => (w p j : ZMod L)) - f.val.1) j).valMinAbs.natAbs ≤ _
        rw [h5, ZMod.valMinAbs_natCast_of_le_half (by have := h2.2 j; omega)]
        exact h2.2 j
      exact_mod_cast h3
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    calc (((p.1 : ℝ) + 2) ^ 4)⁻¹ ≤ ((1 + (qdist (.inr f) (.inl (φ p)) : ℝ)) ^ 4)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
      _ = (1 + (qdist (.inr f) (.inl (φ p)) : ℝ)) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
          (by linarith)
  calc Real.pi / 2 = lam / 16 * (8 * Real.pi / lam) := by field_simp; ring
    _ ≤ lam / 16 * ∑ r ∈ range N, 1 / ((r : ℝ) + 1) := by gcongr
    _ ≤ ∑ r ∈ range N, ∑ _j ∈ Fintype.piFinset fun _ : Fin 3 => range (r + 1),
          lam * (((r : ℝ) + 2) ^ 4)⁻¹ := by
        rw [mul_sum]
        refine sum_le_sum fun r _ => ?_
        rw [sum_const, Fintype.card_piFinset_const, card_range, nsmul_eq_mul]
        have h1 : ((r : ℝ) + 2) ^ 4 ≤ (2 * (r + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r]) 4
        push_cast
        calc _ = (r + 1 : ℝ) ^ 3 * (lam * ((2 * ((r : ℝ) + 1)) ^ 4)⁻¹) := by field_simp; ring
          _ ≤ _ := by gcongr
    _ = ∑ p ∈ I, lam * (((p.1 : ℝ) + 2) ^ 4)⁻¹ :=
        (sum_sigma (range N) _ fun p : (Σ _ : ℕ, Fin 3 → ℕ) => lam * (((p.1 : ℝ) + 2) ^ 4)⁻¹).symm
    _ ≤ ∑ p ∈ I, lam * (1 + (qdist (.inr f) (.inl (φ p)) : ℝ)) ^ (-α) := sum_le_sum hterm
    _ = ∑ u ∈ I.image φ, lam * (1 + (qdist (.inr f) (.inl u) : ℝ)) ^ (-α) :=
        (sum_image (f := fun u : Anc L =>
          lam * (1 + (qdist (.inr f) (.inl u) : ℝ)) ^ (-α)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by positivity

/-! ### The noise -/

/-- The term `X_u X_f ⊗ |1⟩⟨1|` of an ancilla and a data qubit. -/
noncomputable def fieldTerm (f : Dat L) (u : Anc L) :
    Matrix ((Anc L ⊕ Dat L → F2) × Bool) ((Anc L ⊕ Dat L → F2) × Bool) ℂ :=
  Pauli.toMatrix (Pauli.ofX (Pi.single (.inl u) 1 + Pi.single (.inr f) 1)) ⊗ₖ proj

/-- The couplings `θ f u X_u X_f ⊗ |1⟩⟨1|`, after the first step of the circuit only. -/
noncomputable def field (θ : Dat L → Anc L → ℝ) (i : ℕ) (S : Finset (Anc L ⊕ Dat L)) (_t : ℝ) :
    Matrix ((Anc L ⊕ Dat L → F2) × Bool) ((Anc L ⊕ Dat L → F2) × Bool) ℂ :=
  if i = 0 then ∑ f, ∑ u, if S = {.inl u, .inr f} then (θ f u : ℂ) • fieldTerm f u else 0 else 0

theorem field_cases (θ : Dat L → Anc L → ℝ) (i : ℕ) (S : Finset (Anc L ⊕ Dat L)) :
    (∃ f u, S = {.inl u, .inr f} ∧ field θ i S = fun _ => (θ f u : ℂ) • fieldTerm f u) ∨
      field θ i S = 0 := by
  by_cases h : i = 0 ∧ ∃ f u, S = {.inl u, .inr f}
  · obtain ⟨rfl, f, u, rfl⟩ := h
    have h1 : ∀ f' u', ({.inl u, .inr f} : Finset (Anc L ⊕ Dat L)) = {.inl u', .inr f'} →
        f' = f ∧ u' = u := fun f' u' h => by
      have h2 : (.inl u' : Anc L ⊕ Dat L) ∈ ({.inl u, .inr f} : Finset _) := by simp [h]
      have h3 : (.inr f' : Anc L ⊕ Dat L) ∈ ({.inl u, .inr f} : Finset _) := by simp [h]
      simpa using And.intro h3 h2
    refine .inl ⟨f, u, rfl, funext fun _ => ?_⟩
    rw [field, ite_eq_left rfl, sum_eq_single_of_mem f (mem_univ _) fun f' _ hf => sum_eq_zero
      fun u' _ => ite_eq_right fun h => hf (h1 f' u' h).1, sum_eq_single_of_mem u (mem_univ _)
      fun u' _ hu => ite_eq_right fun h => hu (h1 f u' h).2, ite_eq_left rfl]
  · refine .inr (funext fun _ => ?_)
    rw [field]
    split_ifs with hi
    · exact sum_eq_zero fun f _ => sum_eq_zero fun u _ => ite_eq_right fun hS => h ⟨hi, f, u, hS⟩
    · rfl

theorem isCoupling_field (θ : Dat L → Anc L → ℝ) :
    IsCoupling (fun _ _ => (0 : Matrix Bool Bool ℂ)) (field θ) where
  isHermitian_bath _ _ := conjTranspose_zero
  continuous_bath _ := continuous_const
  mem i S t := by
    obtain ⟨f, u, rfl, h⟩ | h := field_cases θ i S <;> rw [h]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, proj, ?_, rfl⟩)
      refine (Pauli.isSupportedOn_toMatrix _).mono fun q hq => ?_
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      simp [GenPauli.mem_support, Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2] at hq
    · exact Submodule.zero_mem _
  isHermitian i S t := by
    obtain ⟨f, u, rfl, h⟩ | h := field_cases θ i S <;> rw [h]
    · have h1 : (fieldTerm f u).IsHermitian := by
        rw [fieldTerm, IsHermitian, conjTranspose_kronecker, isHermitian_proj]
        refine congrArg (· ⊗ₖ _) (Pauli.isHermitian_toMatrix_iff.2 ?_)
        simp [Pauli.isHermitian_iff_phase]
      rw [IsHermitian, conjTranspose_smul, h1.eq]
      exact congrArg (· • _) (Complex.conj_ofReal _)
    · exact conjTranspose_zero
  continuous i S := by
    obtain ⟨f, u, rfl, h⟩ | h := field_cases θ i S <;> rw [h] <;> exact continuous_const

open scoped Matrix.Norms.L2Operator in
theorem norm_fieldTerm_le (f : Dat L) (u : Anc L) : ‖fieldTerm f u‖ ≤ 1 := by
  have h : ‖proj‖ ≤ 1 := by
    rw [proj, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro (_ | _) <;> simp
  rw [fieldTerm, l2_opNorm_kronecker]
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans
    (CStarRing.norm_of_mem_unitary (Pauli.toMatrix_mem_unitaryGroup _)).le

/-- After the preparations, `X_u X_f` is `X_f`. -/
theorem fieldTerm_mul (f : Dat L) (u : Anc L) : fieldTerm f u * onSystem Bool injLin.toMatrix' =
    onSystem Bool injLin.toMatrix' * (flipSet {f} ⊗ₖ proj) := by
  rw [fieldTerm, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  refine congrArg (· ⊗ₖ _) (Matrix.ext_iff_mulVec.2 fun φ => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    ofX_mulVec, flipSet_mulVec, sum_singleton]
  refine funext fun s => congrArg (_ * φ ·) (funext fun d => ?_)
  simp [Pi.single_apply]

open scoped Matrix.Norms.L2Operator in
/-- **The field of all ancillas** flips the qubits in `S`, if the environment is in `|1⟩`. The other
steps have no noise. -/
theorem evolution_field (hT : 0 < T) {θ : Dat L → Anc L → ℝ} {S : Finset (Dat L)}
    (hS : ∀ f, ∑ u, θ f u = if f ∈ S then Real.pi / 2 else 0) :
    (∀ i ≠ 0, manyBodyEvolution T 2 (fun _ _ => 0) (field θ) i = 1) ∧
      manyBodyEvolution T 2 (fun _ _ => 0) (field θ) 0 * onSystem Bool injLin.toMatrix' =
        onSystem Bool injLin.toMatrix' * controlledFlip S := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [manyBodyEvolution, field, ite_eq_right hi, sum_const_zero, kronecker_zero, add_zero]
    rw [timeOrderedExp_const _ zero_le_one]
    simp [stepExp]
  have h1 : ∀ t, ∑ S with 0 < 22 * T ∧ #S ≤ 2, field θ 0 S t =
      ∑ f, ∑ u, (θ f u : ℂ) • fieldTerm f u := fun t => by
    simp only [field, ite_true]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    exact (sum_eq_single_of_mem _ (mem_filter.2 ⟨mem_univ _, by omega, card_le_two⟩)
      fun S _ h => ite_eq_right h).trans (ite_eq_left rfl)
  simp only [manyBodyEvolution, h1, kronecker_zero, zero_add]
  rw [timeOrderedExp_const _ zero_le_one, ← stepExp_flipSet]
  refine stepExp_mul_of_intertwines ?_ 1
  simp only [Matrix.sum_mul, Matrix.smul_mul, fieldTerm_mul, ← sum_smul, ← Complex.ofReal_sum, hS,
    Matrix.mul_sum, Matrix.mul_smul]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter,
    sum_eq_zero (s := univ.filter _) fun f hf => by simp [(mem_filter.1 hf).2], add_zero]
  exact sum_congr rfl fun f hf => by rw [ite_eq_left hf]

/-! ### The circuit after the noise -/

theorem halfOp_eq {N : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × Bool) ((Anc L ⊕ Dat L → F2) × Bool) ℂ}
    {C : Matrix ((Dat L → F2) × Bool) ((Dat L → F2) × Bool) ℂ} (hN : ∀ m ≠ 0, N m = 1)
    (h0 : N 0 * onSystem Bool injLin.toMatrix' = onSystem Bool injLin.toMatrix' * C) (m : ℕ) :
    ∃ B, halfOp (onSystem Bool injLin.toMatrix') (fun m => onSystem Bool (gateMat m)) N (m + 1) =
      onSystem Bool B * C := by
  induction m with
  | zero => exact ⟨injLin.toMatrix', by
      rw [halfOp, halfOp, gateMat_zero, onSystem, one_kronecker_one, Matrix.one_mul, h0]⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    exact ⟨gateMat (m + 1) * B, by rw [halfOp, hB, hN _ m.succ_ne_zero, Matrix.one_mul,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]⟩

/-- If only the first step has noise, the circuit is a flip and then an operator on the data. -/
theorem envFull_eq {U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × Bool) ((Anc L ⊕ Dat L → F2) × Bool) ℂ}
    {C : Matrix ((Dat L → F2) × Bool) ((Dat L → F2) × Bool) ℂ} (hU : ∀ i ≠ 0, U i = 1)
    (h0 : U 0 * onSystem Bool injLin.toMatrix' = onSystem Bool injLin.toMatrix' * C)
    (ks : ℕ → Anc L → F2) (h : ℕ) : ∃ A, envFull U ks (h + 1) = onSystem Bool A * C := by
  induction h with
  | zero =>
    obtain ⟨B, hB⟩ := halfOp_eq (N := fun m => U (11 * 0 + m)) (fun m hm => hU _ (by omega)) h0 10
    exact ⟨(outLin (ks 0)).toMatrix' * B, by rw [envFull, fullOp, fullOp, hB, Matrix.mul_one,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]⟩
  | succ h ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := halfOp_eq (N := fun m => U (11 * (h + 1) + m)) (C := 1)
      (fun m _ => hU _ (by omega)) (by rw [hU _ (by omega), Matrix.one_mul, Matrix.mul_one]) 10
    rw [envFull] at hA
    exact ⟨(outLin (ks (h + 1))).toMatrix' * B * A, by rw [envFull, fullOp, hA, hB, Matrix.mul_one,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]⟩

/-- **The output does not distinguish `ψ` and the flipped state.** -/
theorem output_flip {U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × Bool) ((Anc L ⊕ Dat L → F2) × Bool) ℂ}
    {S : Finset (Dat L)} (hU : ∀ ks h, ∃ A, envFull U ks (h + 1) = onSystem Bool A *
      controlledFlip S) (ψ : Vec (Dat L)) :
    output (R := Unit) (∅ : Finset (CLoc T L)) (fun _ => U)
      (start (fun p => (flipSet S *ᵥ ψ) p.1) plusState) =
        output (∅ : Finset (CLoc T L)) (fun _ => U) (start (fun p => ψ p.1) plusState) := by
  rw [output_eq_sum, output_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨A, hA⟩ := hU (ext k) (2 * (T + L) + 1)
  have h1 : ∀ χ : Vec (Dat L), ∑ i, vecMulVec
      (outVec (n := 2 * (T + L) + 1 + 1) (R := Unit) U (start (fun p => χ p.1) plusState) (k, i))
      (star (outVec (R := Unit) U (start (fun p => χ p.1) plusState) (k, i))) =
        ((2 : ℂ)⁻¹ • (vecMulVec (A *ᵥ χ) (star (A *ᵥ χ)) + vecMulVec (A *ᵥ flipSet S *ᵥ χ)
          (star (A *ᵥ flipSet S *ᵥ χ)))).submatrix Prod.fst Prod.fst := fun χ => by
    rw [← sum_controlledFlip, ← hA]
    ext p p'
    simp only [Matrix.sum_apply, submatrix_apply]
    rfl
  rw [h1, h1, mulVec_mulVec ψ (flipSet S) (flipSet S), flipSet_mul_self, one_mulVec, add_comm]

/-! ### No memory -/

open scoped Matrix.Norms.L2Operator in
/-- **For `α ≤ 4` the circuit of `power_law_threshold` has no threshold.** For every `lam > 0` and
all large `L` there are couplings `H` with one environment qubit, which satisfy all conditions on
the noise in `power_law_threshold` except those on `α` and `lam`, and two orthogonal encoded states
`ψ`, `φ`, such that for every number `T > 0` of rounds the output is the same for both. So for one
of them it has trace distance at least `1 / 2` from the input, and no later recovery can help.

*This is a statement about this scheme only*, not a no-go theorem for all schemes with `α ≤ 4`. The
couplings are the worst case: they are chosen for the code and all have the same sign. Natural
interactions are not treated. The noise acts after the first step only. For `α = 4` the size
`L₀` of the proof is exponential in `1 / lam`. There are no terms on one qubit: every coupling is a
product of `X` on an ancilla, `X` on a data qubit and an operator on the environment. -/
theorem power_law_no_threshold {α lam : ℝ} (hα : α ≤ 4) (hlam : 0 < lam) : ∃ L₀ : ℕ,
    ∀ L [NeZero L], L₀ ≤ L → ∃ H : ℕ → Finset (Anc L ⊕ Dat L) → ℝ →
        Matrix ((Anc L ⊕ Dat L → F2) × Bool) ((Anc L ⊕ Dat L → F2) × Bool) ℂ,
      IsCoupling (fun _ _ => 0) H ∧
      (∀ i q q', ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖H i {q, q'} t‖ ≤ lam * (1 + (qdist q q' : ℝ)) ^ (-α)) ∧
      ∃ ψ φ : (Dat L → F2) × Unit → ℂ,
        (∀ r, IsCode fun y => ψ (y, r)) ∧ (∀ r, IsCode fun y => φ (y, r)) ∧
        star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0 ∧ ∀ T, 0 < T →
          let out := fun χ : (Dat L → F2) × Unit → ℂ => output (∅ : Finset (CLoc T L))
            (fun _ => manyBodyEvolution T 2 (fun _ _ => 0) H) (start χ plusState)
          out φ = out ψ ∧ (1 / 2 ≤ traceDistance (vecMulVec ψ (star ψ)) (out ψ) ∨
            1 / 2 ≤ traceDistance (vecMulVec φ (star φ)) (out φ)) := by
  obtain ⟨L₀, hL₀⟩ := exists_field_ge hα hlam
  refine ⟨L₀, fun L _ hL => ?_⟩
  obtain ⟨S, ψ, hψ, hφ, hψ1, hφ1, horth⟩ := exists_flip L
  let g : Dat L → Anc L → ℝ := fun f u => lam * (1 + (qdist (.inr f) (.inl u) : ℝ)) ^ (-α)
  have hg : ∀ f u, 0 ≤ g f u := fun f u => by positivity
  have hW0 : ∀ f, 0 < ∑ u, g f u := fun f => Real.pi_div_two_pos.trans_le (hL₀ L hL f)
  let θ : Dat L → Anc L → ℝ := fun f u =>
    if f ∈ S then Real.pi / 2 / (∑ u, g f u) * g f u else 0
  have hθ : ∀ f u, |θ f u| ≤ g f u := fun f u => by
    have := hW0 f
    simp only [θ]
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (hg f u))]
      exact mul_le_of_le_one_left (hg f u) ((div_le_one this).2 (hL₀ L hL f))
    · rw [abs_zero]; exact hg f u
  have hθS : ∀ f, ∑ u, θ f u = if f ∈ S then Real.pi / 2 else 0 := fun f => by
    simp only [θ]
    split_ifs
    · rw [← mul_sum]; exact div_mul_cancel₀ _ (hW0 f).ne'
    · exact sum_const_zero
  have h1 : ∀ χ χ' : Vec (Dat L), star (fun p : (Dat L → F2) × Unit => χ p.1) ⬝ᵥ
      (fun p => χ' p.1) = star χ ⬝ᵥ χ' := fun χ χ' => by simp [dotProduct, Fintype.sum_prod_type]
  refine ⟨field θ, isCoupling_field θ, fun i q q' t _ => ?_, fun p => ψ p.1,
    fun p => (flipSet S *ᵥ ψ) p.1, fun _ => hψ, fun _ => hφ, by rw [h1, hψ1], by rw [h1, hφ1],
    by rw [h1, horth], fun T hT => ?_⟩
  · obtain ⟨f, u, h, h'⟩ | h := field_cases θ i {q, q'} <;> rw [‹field θ i _ = _›]
    · have h2 : g f u = lam * (1 + (qdist q q' : ℝ)) ^ (-α) := by
        have h3 := congrArg (fun S : Finset (Anc L ⊕ Dat L) => (S : Set (Anc L ⊕ Dat L))) h
        simp only [coe_insert, coe_singleton, Set.pair_eq_pair_iff] at h3
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [g, qdist, circ'_sub_comm (cellOf (.inl u)).1]
        · rfl
      rw [norm_smul, Complex.norm_real, ← h2]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_fieldTerm_le f u)).trans (hθ f u)
    · exact norm_zero.trans_le (by positivity)
  obtain ⟨h2, h3⟩ := evolution_field hT hθS
  have h4 := output_flip (T := T) (envFull_eq h2 h3) ψ
  have hρ : (output (∅ : Finset (CLoc T L))
      (fun _ => manyBodyEvolution T 2 (fun _ _ => 0) (field θ))
      (start (fun p : (Dat L → F2) × Unit => ψ p.1) plusState)).IsHermitian := by
    rw [output_eq_sum]
    exact isSelfAdjoint_sum _ fun q _ => isHermitian_vecMulVec _
  have h5 := traceDistance_triangle (isHermitian_vecMulVec fun p : (Dat L → F2) × Unit => ψ p.1)
    (isHermitian_vecMulVec fun p : (Dat L → F2) × Unit => (flipSet S *ᵥ ψ) p.1) hρ
  rw [traceDistance_of_orthogonal (by rw [h1, hψ1]) (by rw [h1, hφ1]) (by rw [h1, horth]),
    traceDistance_comm (output _ _ _)] at h5
  refine ⟨h4, by_contra fun hno => ?_⟩
  dsimp only at hno
  rw [h4, not_or, not_le, not_le] at hno
  linarith [hno.1, hno.2]

end SweepRule.Unitary
