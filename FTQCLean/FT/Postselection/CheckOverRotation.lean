/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckFlaggedWitness

/-!
# Over-rotated `T` gates in the `Z`-flagged `d = 3` check: wrong magic is `O(sin³ ε)`

The circuit of `CheckFlagged` (Chan, Strikis, Sun, Cai, arXiv:2609.17706 v3, Section 6,
Figure 8), with every `T` gate over-rotated: `T ↦ T e^{i ε Z}` (equivalently `T† ↦ e^{-iεZ} T†`;
`Z` commutes with `T`). The rotations after the first `T` layer are `rot εA`, those before the
last `T` layer are `rot εB` (one angle per data qubit), and the Clifford part is ideal.

* `rot_eq`: `rot ε = ∑_T (∏_{j ∈ T} i sin ε_j)(∏_{j ∉ T} cos ε_j) • Z_T`.
* `outR_eq`: the accepted output is `∑_{TA, TB} c • out (sof TA TB)`, where `sof TA TB` is the
  set of fault terms `Z` at `(true, 0)` on `TA` and `Z` at `(false, 16)` on `TB`.
* `rot_bound`: for `|sin ε_j| ≤ s` and `14 s ≤ 1`, the component along any code vector
  `φ ⊥ m̄` is at most `e (14 s)³ ‖φ‖ ‖m̄‖`.
* `wrong_Z`: the three `Z` terms on data labels `3`, `1` (after the first layer) and `5` (before
  the last) give the component `16 = ‖m̄‖²` along `mperp`, so the order `sin³ ε` is attained.
  Numerically 28 of the 364 triples of these 14 terms are harmful: 21 with two rotations after
  the first layer and one before the last, and the 7 weight-3 `Z` logicals before the last
  layer (which no check can see); no single term or pair is harmful.

Literature (checked Dec. 2026, `docs/research/cultivation_coherent_circuit.md`, §12): Chan et al.
and Gidney, Shutty, Jones simulate uniform depolarizing Pauli noise; Balada Gaggioli and Mareček
(arXiv:2611.24852, App. B.2) state a harmlessness criterion for coherent Kraus operators but say
their fault distances do not cover coherent errors. We found no earlier `sin³ ε` bound.

`T` convention: the model uses uniform `T^{⊗7}` layers (see `FlaggedCertificate`). In the
pattern of Figure 8 (`T` on `{3, 10, 12}`, `T†` elsewhere) an over-rotation is still `e^{±iεZ}`
next to the layer, and `S` commutes with `Z`, so it gives the same 14 `Z` terms; the bound then
carries over by the referee's argument for `flagged_bound` (not proved in Lean).

Limits: only the `T` gates are noisy (the CNOTs, the measurements, the resets are ideal); one
round; exact magic input; the bound is normalized against `‖m̄‖`.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFlagged
  CheckFlaggedBound

namespace CheckOverRotation

/-- `Z` on the data qubits of `T` (labels of `tri7`). -/
def zP (T : Finset (Fin 7)) : Pauli (Fin 15) := ⟨0, ∑ j ∈ T, Pi.single (dq j) 1, 0⟩

/-- **`e^{i ε_j Z}` on every data qubit** (a diagonal matrix). -/
noncomputable def rot (ε : Fin 7 → ℝ) : CheckFlagged.Op :=
  diagonal fun y => ∏ j, (Complex.I * Real.sin (ε j) * (-1) ^ (y (dq j)).val + Real.cos (ε j))

/-- The coefficient of `Z_T` in `rot ε`. -/
noncomputable def coefT (ε : Fin 7 → ℝ) (T : Finset (Fin 7)) : ℂ :=
  (∏ j ∈ T, Complex.I * Real.sin (ε j)) * ∏ j ∈ univ \ T, (Real.cos (ε j) : ℂ)

theorem sign_sum (T : Finset (Fin 7)) (y : Fin 15 → F2) :
    ((-1 : ℂ) ^ ((∑ j ∈ T, Pi.single (dq j) (1 : F2)) ⬝ᵥ y).val) =
      ∏ j ∈ T, (-1) ^ (y (dq j)).val := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [sum_insert ha, add_dotProduct, CheckFine.neg_one_pow_val_add, ih, prod_insert ha,
      single_dotProduct, one_mul]

theorem rot_eq (ε : Fin 7 → ℝ) : rot ε = ∑ T : Finset (Fin 7), coefT ε T • toMatrix (zP T) := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [rot, diagonal_apply, Matrix.smul_apply, toMatrix_apply, zP, add_zero, smul_eq_mul]
  split_ifs with h
  · subst h
    simp only [ZMod.val_zero, pow_zero, one_mul, sign_sum, coefT]
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib]; ring
  · simp

/-- **The over-rotated check.** -/
noncomputable def noisy (εA εB : Fin 7 → ℝ) : CheckFlagged.Op :=
  rot εB * CliffordCircuit.toMatrix gB * p6 1 * (CliffordCircuit.toMatrix gA * rot εA)

/-- Its accepted data output, normalized by the partner postselection. -/
noncomputable def outR (εA εB : Fin 7 → ℝ) : (Fin 7 → F2) → ℂ :=
  (1 / 64 : ℂ) • (tN *ᵥ readout (noisy εA εB *ᵥ lift (tNᴴ *ᵥ mag)))

/-- The fault terms `Z` at `(true, 0)` and at `(false, 16)`, by data label. -/
def ztA : Fin 7 → Fin N := ![17, 11, 26, 2, 32, 23, 35]
def ztB : Fin 7 → Fin N := ![833, 824, 845, 815, 851, 839, 854]

theorem zt_props : (∀ j, fault (ztA j) = ((true, 0), ⟨0, Pi.single (dq j) 1, 0⟩)) ∧
    (∀ j, fault (ztB j) = ((false, 16), ⟨0, Pi.single (dq j) 1, 0⟩)) := by decide +kernel

/-- The fault terms of the rotations `TA` and `TB`. -/
def sof (TA TB : Finset (Fin 7)) : Finset (Fin N) := TA.image ztA ∪ TB.image ztB

theorem prod_z (l : List (Pauli (Fin 15))) (h : ∀ P ∈ l, P.x = 0 ∧ P.phase = 0) :
    l.prod = ⟨0, (l.map fun P => P.z).sum, 0⟩ := by
  induction l with
  | nil => rfl
  | cons P l ih =>
    rw [List.prod_cons, ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)]
    obtain ⟨h1, h2⟩ := h P List.mem_cons_self
    ext i <;> simp [h1, h2]

theorem insP_sof (TA TB : Finset (Fin 7)) (b : Bool) (n : ℕ) :
    insP (sof TA TB) b n = if (b, n) = (true, 0) then zP TA else
      if (b, n) = (false, 16) then zP TB else 1 := by
  obtain ⟨hA, hB⟩ := zt_props
  have hx : ∀ k ∈ sof TA TB, (fault k).2.x = 0 ∧ (fault k).2.phase = 0 := fun k hk => by
    rcases mem_union.1 hk with h | h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h <;> simp [hA, hB]
  rw [insP, prod_z _ (fun P hP => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hP
    split_ifs with h; exacts [hx k h.1, ⟨rfl, rfl⟩])]
  simp only [List.map_map, Function.comp_def, apply_ite (fun P : Pauli (Fin 15) => P.z),
    ← Fin.sum_univ_def]
  have injA : Function.Injective ztA := by decide
  have injB : Function.Injective ztB := by decide
  have hd : Disjoint (TA.image ztA) (TB.image ztB) := by
    rw [disjoint_left]; intro k h1 h2
    obtain ⟨j, -, rfl⟩ := mem_image.1 h1; obtain ⟨j', -, e⟩ := mem_image.1 h2
    have := congrArg (fun k => (fault k).1) e; simp [hA, hB] at this
  have hs : ∀ (f : Fin N → Fin 15 → F2), (∑ k, if k ∈ sof TA TB ∧ (fault k).1 = (b, n) then f k
      else 0) = ∑ j ∈ TA, (if (true, 0) = (b, n) then f (ztA j) else 0) +
        ∑ j ∈ TB, (if (false, 16) = (b, n) then f (ztB j) else 0) := fun f => by
    simp only [ite_and]
    rw [sum_ite_mem, univ_inter, sof, sum_union hd, sum_image fun x _ y _ h => injA h,
      sum_image fun x _ y _ h => injB h]
    simp only [hA, hB]
  simp only [show GenPauli.z (1 : Pauli (Fin 15)) = 0 from rfl]
  rw [hs]
  by_cases h1 : (b, n) = (true, 0)
  · rw [h1]; simp only [↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, false_and, sum_const_zero,
      add_zero, zP, hA]
  by_cases h2 : (b, n) = (false, 16)
  · rw [h2]; simp only [↓reduceIte, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, sum_const_zero, zero_add, zP, hB]
  simp only [Ne.symm h1, Ne.symm h2, h1, h2, ↓reduceIte, sum_const_zero, add_zero]; rfl

theorem full_sof (TA TB : Finset (Fin 7)) : full (sof TA TB) = toMatrix (zP TB) *
    CliffordCircuit.toMatrix gB * p6 1 * (CliffordCircuit.toMatrix gA * toMatrix (zP TA)) := by
  have hA' : (fun n => toMatrix (insP (sof TA TB) true n)) =
      fun n => if n = 0 then toMatrix (zP TA) else 1 := by
    funext n; rw [insP_sof]; by_cases h : n = 0 <;> simp [h]
  have hB' : (fun n => toMatrix (insP (sof TA TB) false n)) =
      fun n => if n = 16 then toMatrix (zP TB) else 1 := by
    funext n; rw [insP_sof]; by_cases h : n = 16 <;> simp [h]
  rw [full, hA', hB', CheckGSJBound.run_single gA _ 0 (by simp), CheckGSJBound.run_single gB _ 16
    (by rw [gB_length])]
  simp [Matrix.mul_assoc, show gB.drop 16 = [] from rfl, show gB.take 16 = gB from rfl,
    CliffordCircuit.toMatrix]

theorem noisy_eq (εA εB : Fin 7 → ℝ) : noisy εA εB =
    ∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
      (coefT εA TA * coefT εB TB) • full (sof TA TB) := by
  simp only [full_sof, noisy, rot_eq, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.smul_sum, smul_smul]

/-- The accepted data output of a 15-qubit operator, as a linear map. -/
noncomputable def outL : CheckFlagged.Op →ₗ[ℂ] (Fin 7 → F2) → ℂ where
  toFun M := (1 / 64 : ℂ) • (tN *ᵥ readout (M *ᵥ lift (tNᴴ *ᵥ mag)))
  map_add' M M' := by
    rw [add_mulVec, show readout (M *ᵥ lift (tNᴴ *ᵥ mag) + M' *ᵥ lift (tNᴴ *ᵥ mag)) =
      readout (M *ᵥ lift (tNᴴ *ᵥ mag)) + readout (M' *ᵥ lift (tNᴴ *ᵥ mag)) from
      funext fun x => by simp [readout, sum_add_distrib], mulVec_add, smul_add]
  map_smul' c M := by
    rw [smul_mulVec, show readout (c • (M *ᵥ lift (tNᴴ *ᵥ mag))) =
      c • readout (M *ᵥ lift (tNᴴ *ᵥ mag)) from funext fun x => by simp [readout, mul_sum],
      mulVec_smul, smul_comm]; rfl

/-- **The over-rotated check as a sum over the rotated qubits.** -/
theorem outR_eq (εA εB : Fin 7 → ℝ) : outR εA εB =
    ∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
      (coefT εA TA * coefT εB TB) • out (sof TA TB) := by
  rw [show outR εA εB = outL (noisy εA εB) from rfl, noisy_eq]
  simp only [map_sum, map_smul]; rfl

/-! ### The bound -/

theorem norm_coefT {ε : Fin 7 → ℝ} {s : ℝ} (hs : ∀ j, |Real.sin (ε j)| ≤ s) (T : Finset (Fin 7)) :
    ‖coefT ε T‖ ≤ s ^ T.card := by
  rw [coefT, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ j ∈ T, ‖Complex.I * Real.sin (ε j)‖ ≤ ∏ _j ∈ T, s :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs j
  have h2 : ∏ j ∈ univ \ T, ‖(Real.cos (ε j) : ℂ)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  rw [prod_const] at h1
  calc _ ≤ s ^ T.card * 1 := mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _)
          ((prod_nonneg fun _ _ => norm_nonneg _).trans h1)
    _ = _ := mul_one _

/-- The tail over the pairs of rotated sets with at least three rotations. -/
theorem tail_rot {s : ℝ} (hs0 : 0 ≤ s) (hs : 14 * s ≤ 1) :
    ∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
      (if 3 ≤ TA.card + TB.card then s ^ TA.card * s ^ TB.card else 0) ≤
        Real.exp 1 * (14 * s) ^ 3 := by
  have hp := Finset.sum_pow_mul_eq_add_pow (1 / 14 : ℝ) 1 (univ : Finset (Fin 7))
  simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at hp
  have he : ((1 / 14 + 1 : ℝ) ^ 7) * (1 / 14 + 1) ^ 7 ≤ Real.exp 1 := by
    rw [← pow_add]
    calc (1 / 14 + 1 : ℝ) ^ (7 + 7) ≤ Real.exp (1 / 14) ^ 14 :=
          pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  calc _ ≤ ∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
        (14 * s) ^ 3 * ((1 / 14) ^ TA.card * (1 / 14) ^ TB.card) :=
        sum_le_sum fun TA _ => sum_le_sum fun TB _ => by
          split_ifs with h
          · rw [← pow_add, ← pow_add, show s ^ (TA.card + TB.card) = (14 * s) ^ (TA.card + TB.card)
              * (1 / 14) ^ (TA.card + TB.card) by rw [← mul_pow]; ring_nf]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hs h)
              (by positivity)
          · positivity
    _ = (14 * s) ^ 3 * ((1 / 14 + 1) ^ 7 * (1 / 14 + 1) ^ 7) := by
        rw [← hp, sum_mul_sum, mul_sum]; simp only [mul_sum]
    _ ≤ _ := by rw [mul_comm]; gcongr

/-- **Over-rotated `T` gates: the wrong magic component is `O(sin³ ε)`.** In the `Z`-flagged
`d = 3` check (Chan, Strikis, Sun, Cai, arXiv:2609.17706 v3, Section 6, Figure 8) with every `T`
gate over-rotated by `e^{i ε Z}` (`|sin ε| ≤ s`, 14 gates) and ideal Clifford gates and
measurements, the accepted output has, along any code vector `φ ⊥ m̄`, a component at most
`e (14 s)³ ‖φ‖ ‖m̄‖`. -/
theorem rot_bound {εA εB : Fin 7 → ℝ} {s : ℝ} (hA : ∀ j, |Real.sin (εA j)| ≤ s)
    (hB : ∀ j, |Real.sin (εB j)| ≤ s) (hs : 14 * s ≤ 1) {φ : (Fin 7 → F2) → ℂ}
    (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ outR εA εB‖ ≤
      Real.exp 1 * (14 * s) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hA 0)
  rw [outR_eq, dotProduct_sum]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  set R := Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag)
  calc _ ≤ ∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
        ‖coefT εA TA * coefT εB TB * (star φ ⬝ᵥ out (sof TA TB))‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun TA _ => norm_sum_le _ _)
    _ ≤ ∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
        (if 3 ≤ TA.card + TB.card then s ^ TA.card * s ^ TB.card else 0) * R :=
        sum_le_sum fun TA _ => sum_le_sum fun TB _ => by
          rw [norm_mul, norm_mul]
          split_ifs with h
          · exact mul_le_mul (mul_le_mul (norm_coefT hA TA) (norm_coefT hB TB) (norm_nonneg _)
              (pow_nonneg hs0 _)) ((CheckGSJBound.norm_dot_le _ _).trans (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left (sq_out_le _) (sum_nonneg fun _ _ => by positivity))))
              (norm_nonneg _) (by positivity)
          · have hc : (sof TA TB).card ≤ 2 := (card_union_le _ _).trans (by
              have := card_image_le (s := TA) (f := ztA)
              have := card_image_le (s := TB) (f := ztB)
              omega)
            simp [out_le_two hc hφ hφm]
    _ = (∑ TA : Finset (Fin 7), ∑ TB : Finset (Fin 7),
        (if 3 ≤ TA.card + TB.card then s ^ TA.card * s ^ TB.card else 0)) * R := by
        simp only [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (tail_rot hs0 hs) (Real.sqrt_nonneg _)

/-! ### Three over-rotations give a wrong component -/

/-- The rotations of data labels `3`, `1` after the first layer and `5` before the last. -/
def SZ : Finset (Fin N) := sof {3, 1} {5}

theorem fin_SZ : (frun gA (insP SZ true)).z 6 = 0 ∧ (fin SZ).x = maskVec 0 ∧
    (fin SZ).z = maskVec 265 := by
  have h1 : fm ((2 : Fin N) : ℕ) = (true, 0, 97) ∧ fm ((11 : Fin N) : ℕ) = (true, 0, 104) ∧
      fm ((839 : Fin N) : ℕ) = (false, 0, 256) := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := h1
  have e := fun k => frame_fault k
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Fin N → M),
      (∑ k, if k ∈ SZ then f k else 0) = f 2 + f 11 + f 839 := fun f => by
    rw [sum_ite_mem, univ_inter, show SZ = {2, 11, 839} by decide, sum_insert (by decide),
      sum_pair (by decide), add_assoc]
  have hs := symp_fin SZ
  rw [hsum, (e 2).2, (e 11).2, (e 839).2, h1, h2, h3] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [syn_eq, hsum, (e 2).1, (e 11).1, (e 839).1, h1, h2, h3]; decide
  · have := congrArg Symp.x hs; simp only [Symp.x_mk, map_add] at this
    rw [show (fin SZ).x = Symp.x (fin SZ).toSymp from rfl, this, ← vec_xor, ← vec_xor]; rfl
  · have := congrArg Symp.z hs; simp only [Symp.z_mk, map_add] at this
    rw [show (fin SZ).z = Symp.z (fin SZ).toSymp from rfl, this, ← vec_xor, ← vec_xor]; rfl

/-- **Three over-rotations give a wrong magic component**: the term of `SZ` in `outR_eq` (with
coefficient `(i sin ε)³ cos¹¹ ε` for equal angles) has the component of modulus `16 = ‖m̄‖²`
along `mperp ⊥ m̄`. So the order `sin³ ε` of `rot_bound` is attained. -/
theorem wrong_Z : ‖star CheckGSJWitness.mperp ⬝ᵥ out SZ‖ = 16 := by
  obtain ⟨h1, h2, h3⟩ := fin_SZ
  rw [CheckFlaggedWitness.out_eq h1 (by rw [h3]; decide) (by rw [h2]; decide)]
  have hr : restr (fin SZ) = ⟨0, ![0, 1, 0, 1, 0, 1, 0], (fin SZ).phase⟩ := by
    simp only [restr, h2, h3]; congr 1 <;> decide
  rw [hr, CheckFlaggedWitness.toMatrix_phase, smul_mulVec, mulVec_smul, dotProduct_smul,
    CheckGSJWitness.inner_eq, show CheckGSJWitness.coef 0 ![0, 1, 0, 1, 0, 1, 0] =
      ![16, 0, 0, 0, 0, 0, 0, 0] from funext (by decide +kernel)]
  simp [Fin.sum_univ_eight, norm_pow, Complex.norm_I]

end CheckOverRotation
