/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoder

/-!
# The sequential decoder for an arbitrary pair of check types, and phase flips

The decoder of `QuantumTanner.decoder_correct` reads bit-flip syndromes at the vertices of types
`10` and `01`. Nothing in its analysis depends on that choice: the decomposition, the stalled
decoder (Theorem 12) and the decoder step are uniform in the vertex type. This file runs the
decoder with check vertices of any type `τ₀` and its diagonal partner `diag τ₀`.

* For `τ₀ = 10` it is the bit-flip decoder.
* For `τ₀ = 00`, with the dual local codes `C_A^⊥` and `C_B^⊥`, it is the **phase-flip
  decoder**: a `Z`-error is seen by the `X`-checks at the vertices of types `00` and `11`, through
  its local views modulo `C_A^⊥ ⊞ C_B^⊥` (`QuantumTanner.mem_dual_C_X_iff`).

## Main results

* `QuantumTanner.mismatchU`, `QuantumTanner.exists_decomp_mismatchU`.
* `QuantumTanner.outputU_views`: at `Ẑ = 0` the output has the local syndromes of `e`.
* `QuantumTanner.decoderU_correct`: Theorem 13 for check types `τ₀`, `diag τ₀`.
* `QuantumTanner.decoder_correct_Z`: **the phase-flip decoder** corrects `e` up to
  `e + ê ∈ C_Z`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-! ### Local syndromes at check vertices of types `τ₀` and `diag τ₀` -/

/-- The type of the check vertex `(b, h)`: `τ₀` for `false`, `diag τ₀` for `true`. -/
def ckT (τ₀ : Bool × Bool) (b : Bool) : Bool × Bool := bif b then diag τ₀ else τ₀

/-- The local view at a check vertex. -/
def ckVw (τ₀ : Bool × Bool) (x : Sq A B → F2) (v : Bool × G) : A × B → F2 :=
  vw (ckT τ₀ v.1) v.2 x

variable (CA CB) in
/-- The local syndromes of an error at the check vertices. -/
def locSynU (τ₀ : Bool × Bool) (e : Sq A B → F2) (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (ckVw τ₀ e v)

variable (CA CB) in
/-- The mismatch: the placed minimum-weight local corrections. -/
noncomputable def mismatchU (τ₀ : Bool × Bool) (σ : Bool × G → LocSyn CA CB) : Sq A B → F2 :=
  ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (minRep CA CB (σ v))

theorem sum_plc_ckVw (τ₀ : Bool × Bool) (x : Sq A B → F2) :
    ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (ckVw τ₀ x v) = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ckVw, ckT, Bool.cond_true, Bool.cond_false]
  rw [sum_plc_vw, sum_plc_vw, add_self_F2]

omit [DecidableEq G] in
theorem sum_hammingNorm_ckVw (τ₀ : Bool × Bool) (x : Sq A B → F2) :
    ∑ v : Bool × G, hammingNorm (ckVw τ₀ x v) = 2 * hammingNorm x := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ckVw, ckT, Bool.cond_true, Bool.cond_false, vw]
  rw [sum_univ_hammingNorm_view (isChart_chart _), sum_univ_hammingNorm_view (isChart_chart _)]
  ring

/-- `Z = ∑_v (ε_v - e_v)` placed. -/
theorem mismatchU_eq_sum (τ₀ : Bool × Bool) (e : Sq A B → F2) :
    mismatchU CA CB τ₀ (locSynU CA CB τ₀ e) = ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2
      (minRep CA CB (locSynU CA CB τ₀ e v) - ckVw τ₀ e v) := by
  simp only [mismatchU, map_sub, Finset.sum_sub_distrib, sum_plc_ckVw, sub_zero]

variable {ρ : ℝ} {Δ : ℕ}

/-- **The mismatch has a decomposition of norm `O(|e|)`**: `ρ Δ ‖Z‖ ≤ 4 |e|`. -/
theorem exists_decomp_mismatchU (τ₀ : Bool × Bool) (hρ : 0 ≤ ρ)
    (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ) (e : Sq A B → F2) :
    ∃ D : Decomp CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)),
      ρ * Δ * D.norm ≤ 4 * hammingNorm e := by
  set x : Bool × G → A × B → F2 := fun v =>
    minRep CA CB (locSynU CA CB τ₀ e v) - ckVw τ₀ e v with hxdef
  have hxm : ∀ v, x v ∈ dualTensor CA CB := fun v => minRep_sub_mem CA CB _
  choose c hc r hr hx hle using fun v => hpe _ (hxm v)
  have key : ∀ s : Finset (Bool × G), ∃ D : Decomp CA CB
      (∑ v ∈ s, plc (ckT τ₀ v.1) v.2 (x v)),
      D.norm ≤ ∑ v ∈ s, (#(colSupp (c v)) + #(rowSupp (r v))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨(Decomp.zero CA CB).cast (by simp), by simp [Decomp.norm_zero]⟩
    | insert v s hv ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨((Decomp.single (ckT τ₀ v.1).1 (ckT τ₀ v.1).2 v.2 (hc v) (hr v)).add D).cast ?_,
        ?_⟩
      · rw [Finset.sum_insert hv, hx v]
      · rw [Decomp.norm_cast, Finset.sum_insert hv]
        refine (Decomp.norm_add_le _ _).trans ?_
        rw [Decomp.norm_single]
        omega
  obtain ⟨D, hD⟩ := key Finset.univ
  refine ⟨D.cast (mismatchU_eq_sum τ₀ e).symm, ?_⟩
  rw [Decomp.norm_cast]
  have hle' : ∀ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) ≤ hammingNorm (x v) :=
    fun v => by
      have := hle v
      simp only [Fintype.card_coe, hA, hB] at this
      push_cast
      linarith
  have hsum : ∑ v, hammingNorm (x v) ≤ 4 * hammingNorm e := by
    calc ∑ v, hammingNorm (x v) ≤ ∑ v, 2 * hammingNorm (ckVw τ₀ e v) :=
          Finset.sum_le_sum fun v _ => hammingNorm_minRep_sub_le CA CB _
      _ = 2 * ∑ v, hammingNorm (ckVw τ₀ e v) := by rw [Finset.mul_sum]
      _ = 4 * hammingNorm e := by rw [sum_hammingNorm_ckVw]; ring
  calc ρ * Δ * D.norm ≤ ρ * Δ * (∑ v, (#(colSupp (c v)) + #(rowSupp (r v))) : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
    _ = ∑ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ v, (hammingNorm (x v) : ℝ) := Finset.sum_le_sum fun v _ => hle' v
    _ ≤ 4 * hammingNorm e := by exact_mod_cast hsum

/-- `|Z| ≤ 4 |e|`. -/
theorem hammingNorm_mismatchU_le (τ₀ : Bool × Bool) (e : Sq A B → F2) :
    hammingNorm (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ≤ 4 * hammingNorm e := by
  rw [mismatchU_eq_sum]
  refine (hammingNorm_sum_le _ _).trans ?_
  calc ∑ v : Bool × G, hammingNorm (plc (ckT τ₀ v.1) v.2
        (minRep CA CB (locSynU CA CB τ₀ e v) - ckVw τ₀ e v))
      = ∑ v : Bool × G, hammingNorm (minRep CA CB (locSynU CA CB τ₀ e v) - ckVw τ₀ e v) := by
        simp only [hammingNorm_plc]
    _ ≤ ∑ v : Bool × G, 2 * hammingNorm (ckVw τ₀ e v) :=
        Finset.sum_le_sum fun v _ => hammingNorm_minRep_sub_le CA CB _
    _ = 4 * hammingNorm e := by rw [← Finset.mul_sum, sum_hammingNorm_ckVw]; ring

/-! ### The output -/

variable (CA CB) in
/-- The decoder output: the placed minimum-weight local corrections at the `τ₀` vertices and the
recorded lines through the `τ₀` vertices. -/
noncomputable def outputU (τ₀ : Bool × Bool) (σ : Bool × G → LocSyn CA CB) (L : Lines CA CB) :
    Sq A B → F2 :=
  ∑ h, plc τ₀ h (minRep CA CB (σ (false, h))) + L.C τ₀.1 + L.R τ₀.2

theorem vw_sum_plc (τ : Bool × Bool) (u : G → A × B → F2) (g : G) :
    vw τ g (∑ h, plc τ h (u h)) = u g := by
  have := view_sum_place (isChart_chart τ) u g
  exact this

/-- **At `Ẑ = 0` the output has the local syndromes of `e`**: every local view of `e + ê` at a
check vertex lies in the dual tensor code. -/
theorem outputU_views (τ₀ : Bool × Bool) (e : Sq A B → F2) (L : Lines CA CB)
    (h0 : mismatchU CA CB τ₀ (locSynU CA CB τ₀ e) + L.sum = 0) (g : G) :
    vw τ₀ g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB ∧
      vw (diag τ₀) g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB := by
  set σ := locSynU CA CB τ₀ e
  obtain ⟨i, j⟩ := τ₀
  have hmem : ∀ v : Bool × G, ckVw (i, j) e v + minRep CA CB (σ v) ∈ dualTensor CA CB :=
    fun v => by
      rw [add_comm, ← sub_eq_add_F2]
      exact minRep_sub_mem CA CB (ckVw (i, j) e v)
  have hZ : mismatchU CA CB (i, j) σ = ∑ h, plc (i, j) h (minRep CA CB (σ (false, h))) +
      ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) := by
    rw [mismatchU, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl
  have hout : outputU CA CB (i, j) σ L = ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) +
      L.C (!i) + L.R (!j) := by
    apply eq_of_add_eq_zero_F2
    calc outputU CA CB (i, j) σ L + (∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) +
          L.C (!i) + L.R (!j)) = mismatchU CA CB (i, j) σ + L.sum := by
            rw [hZ]
            cases i <;> cases j <;>
              (simp only [outputU, Lines.sum, Bool.not_false, Bool.not_true]; abel)
      _ = 0 := h0
  constructor
  · have hv : vw (i, j) g (e + outputU CA CB (i, j) σ L) = (ckVw (i, j) e (false, g) +
        minRep CA CB (σ (false, g))) + vw (i, j) g (L.C i) + vw (i, j) g (L.R j) := by
      simp only [outputU, vw_add, vw_sum_plc, ckVw, ckT, Bool.cond_false]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hmem _)
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp (L.hC i) j g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp (L.hR j) i g))
  · have hv : vw (diag (i, j)) g (e + outputU CA CB (i, j) σ L) = (ckVw (i, j) e (true, g) +
        minRep CA CB (σ (true, g))) + vw (!i, !j) g (L.C (!i)) + vw (!i, !j) g (L.R (!j)) := by
      rw [hout]
      simp only [vw_add, vw_sum_plc, ckVw, ckT, Bool.cond_true]
      simp only [diag]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hmem _)
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp (L.hC (!i)) (!j) g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp (L.hR (!j)) (!i) g))

/-- `|ê| ≤ |e| + (|A| + |B|) ‖L‖`. -/
theorem hammingNorm_outputU_le (τ₀ : Bool × Bool) (e : Sq A B → F2) (L : Lines CA CB) :
    hammingNorm (outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ≤
      hammingNorm e + A.card * L.norm + B.card * L.norm := by
  have h1 : hammingNorm (∑ h, plc τ₀ h (minRep CA CB (locSynU CA CB τ₀ e (false, h)))) ≤
      hammingNorm e := by
    classical
    refine (hammingNorm_sum_le _ _).trans ?_
    calc ∑ h, hammingNorm (plc τ₀ h (minRep CA CB (locSynU CA CB τ₀ e (false, h))))
        ≤ ∑ h, hammingNorm (vw τ₀ h e) := Finset.sum_le_sum fun h _ => by
          rw [hammingNorm_plc]
          exact hammingNorm_minRep_le CA CB _ rfl
      _ = hammingNorm e := sum_univ_hammingNorm_view (isChart_chart τ₀) e
  have h2 := (hammingNorm_le_colCnt τ₀.1 (L.C τ₀.1)).trans
    (Nat.mul_le_mul_left _ (colCnt_le_norm L τ₀.1))
  have h3 := (hammingNorm_le_rowCnt τ₀.2 (L.R τ₀.2)).trans
    (Nat.mul_le_mul_left _ (rowCnt_le_norm L τ₀.2))
  have h4 := _root_.hammingNorm_add_le
    (∑ h, plc τ₀ h (minRep CA CB (locSynU CA CB τ₀ e (false, h)))) (L.C τ₀.1)
  have h5 := _root_.hammingNorm_add_le
    (∑ h, plc τ₀ h (minRep CA CB (locSynU CA CB τ₀ e (false, h))) + L.C τ₀.1) (L.R τ₀.2)
  simp only [outputU]
  omega

/-! ### Correctness for any pair of check types -/

variable {ε : ℝ}

/-- **Theorem 13 for check types `τ₀`, `diag τ₀`.** The decoder stops, and at every state where
it stops, `e + ê` has all its check-vertex views in the dual tensor code and weight at most
`(2 + 8 / ((1 - ε) ρ)) |e|`. -/
theorem decoderU_correct (τ₀ : Bool × Bool) {α lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ)
    (hK : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2)
    (e : Sq A B → F2)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Δ ^ 2 / 2)
    (hNm : 2 * (Δ / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤ m) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ L L') →
      (∀ g, vw τ₀ g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB ∧
        vw (diag τ₀) g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB) ∧
      (hammingNorm (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) : ℝ) ≤
        2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) := by
  refine ⟨exists_final hε1 _, fun L hreach hfinal => ?_⟩
  set Z := mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  have hpot := potential_le_of_reach hε1.le hρ.le hA hB hreach
  rw [Lines.norm_zero, Lines.sum_zero, add_zero, Nat.cast_zero, mul_zero, zero_add] at hpot
  have hZe : (hammingNorm Z : ℝ) ≤ 4 * hammingNorm e := by
    exact_mod_cast hammingNorm_mismatchU_le τ₀ e
  have hLn : (L.norm : ℝ) ≤ 4 * hammingNorm e / ((1 - ε) * ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hammingNorm (Z + L.sum) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨DZ, hDZ⟩ := exists_decomp_mismatchU τ₀ hρ.le hpe hA hB e
  have hDZn : (DZ.norm : ℝ) ≤ 4 * hammingNorm e / (ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨D, hDmin, hDle⟩ := (DZ.add L.toDecomp).exists_isMin
  have hDn : (D.norm : ℝ) ≤
      4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ) := by
    have : D.norm ≤ DZ.norm + L.norm := hDle.trans (Decomp.norm_add_le _ _)
    have : (D.norm : ℝ) ≤ DZ.norm + L.norm := by exact_mod_cast this
    linarith
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have h0 := D.eq_zero_of_stalled hDmin.isLocMin (stalled_of_final hpe hfinal)
      hε hρ hα hpe hA hB hΔ hdA
    hdB hlamA hlamB hspA hspB hm0 hm
    ((mul_le_mul_of_nonneg_left hDn (by positivity)).trans hNw)
    ((mul_le_mul_of_nonneg_left hDn (by positivity)).trans hNm) hK
  refine ⟨outputU_views τ₀ e L h0, ?_⟩
  have hw1 := _root_.hammingNorm_add_le e (outputU CA CB τ₀ (locSynU CA CB τ₀ e) L)
  have hw2 := hammingNorm_outputU_le τ₀ e L
  rw [hA, hB] at hw2
  have hw : (hammingNorm (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) : ℝ) ≤
      2 * hammingNorm e + 2 * Δ * L.norm := by
    have : hammingNorm (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ≤
        2 * hammingNorm e + 2 * Δ * L.norm := by
      have := hw1.trans (Nat.add_le_add_left hw2 _)
      linarith
    exact_mod_cast this
  have heq : 2 * (Δ : ℝ) * (4 * hammingNorm e / ((1 - ε) * ρ * Δ)) =
      8 * hammingNorm e / ((1 - ε) * ρ) := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ 2 * Δ)]

/-! ### The phase-flip decoder -/

/-- **The phase-flip decoder.** Run with check vertices of types `00` and `11` and the dual local
codes, the sequential decoder corrects a `Z`-error `e`: the decoder stops, and at every state
where it stops, `e + ê ∈ C_Z` (the residual error is a product of `Z`-stabilizers), provided
`(2 + 8 / ((1 - ε) ρ)) |e|` is below the weight `d_Z` from which low-weight words of `C_X^⊥`
lie in `C_Z`. The remaining hypotheses are those of Theorem 13 for `C_A^⊥` and `C_B^⊥`. -/
theorem decoder_correct_Z {α lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ)
    (hK : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (e : Sq A B → F2)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Δ ^ 2 / 2)
    (hNm : 2 * (Δ / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤ m)
    (hX : 2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) < dZ) :
    (∃ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ) (Lines.zero CA.dual CB.dual) L ∧
      ∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ) (Lines.zero CA.dual CB.dual) L →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ L L') →
      e + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) e) L ∈ (code CA CB).C_Z := by
  obtain ⟨hex, hall⟩ := decoderU_correct (false, false) hε hε1 hρ hα hpe hA hB hΔ hdA hdB hlamA
    hlamB hspA hspB hm0 hm hK e hNw hNm
  refine ⟨hex, fun L hreach hfinal => ?_⟩
  obtain ⟨hviews, hwt⟩ := hall L hreach hfinal
  refine hdist _ ((mem_dual_C_X_iff _).2 fun g => hviews g) (lt_of_le_of_lt hwt hX)

end QuantumTanner
