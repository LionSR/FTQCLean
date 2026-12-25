/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoderZ
import FTQCLean.Stabilizer.QuantumTannerSingleShotRounds

/-!
# Single-shot decoding of phase flips

Single-shot decoding for check vertices of any types `τ₀` and `diag τ₀`, as in
`QuantumTanner.decoderU_correct`, and its specialization to phase flips: check vertices of types
`00` and `11` with the dual local codes. One round leaves a residual phase-flip error that is a
product of `Z`-stabilizers up to a word of weight `(1 + Δ K) |η|`, and over repeated rounds with
fresh errors and syndrome noise the accumulated phase-flip error stays equivalent modulo `C_Z`
to a word of weight at most `b`.

## Main results

* `QuantumTanner.residualU_views`: the uniform residual identity.
* `QuantumTanner.singleShotU_round`: one round for check types `τ₀`, `diag τ₀`.
* `QuantumTanner.singleShot_round_Z`, `QuantumTanner.singleShot_rounds_Z`: phase flips.
-/

open Finset LinearCode
open F2 (vec_add_self)

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-! ### Noisy syndromes at check vertices of types `τ₀` and `diag τ₀` -/

variable (CA CB) in
/-- The noisy local syndromes at the check vertices of types `τ₀` and `diag τ₀`. -/
def noisySynU (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (ckVw τ₀ e v + η v)

/-- The placed noise. -/
def noiseWordU (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) : Sq A B → F2 :=
  ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (η v)

/-- The placed noise at the vertices of type `τ₀`. -/
def noiseWordU0 (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) : Sq A B → F2 :=
  ∑ h, plc τ₀ h (η (false, h))

theorem hammingNorm_noiseWordU_le (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) :
    hammingNorm (noiseWordU τ₀ η) ≤ noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans_eq ?_
  simp only [hammingNorm_plc, noiseWt]

theorem hammingNorm_noiseWordU0_le (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) :
    hammingNorm (noiseWordU0 τ₀ η) ≤ noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans ?_
  simp only [hammingNorm_plc]
  exact sum_false_le_noiseWt η

variable (CA CB) in
/-- The local dual-tensor words of the noisy mismatch. -/
noncomputable def noisyPartU (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) : A × B → F2 :=
  minRep CA CB (noisySynU CA CB τ₀ e η v) - (ckVw τ₀ e v + η v)

omit [Fintype G] [DecidableEq G] in
theorem noisyPartU_mem (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) : noisyPartU CA CB τ₀ e η v ∈ dualTensor CA CB :=
  minRep_sub_mem CA CB _

omit [Fintype G] [DecidableEq G] in
theorem ckVw_add_minRep_memU (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) (v : Bool × G) :
    ckVw τ₀ e v + (minRep CA CB (noisySynU CA CB τ₀ e η v) + η v) ∈ dualTensor CA CB := by
  have := noisyPartU_mem (CA := CA) (CB := CB) τ₀ e η v
  unfold noisyPartU at this
  rw [F2.module_sub_eq_add] at this
  convert this using 1
  abel

theorem mismatchU_noisySynU_eq (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) :
    mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η) =
      ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e η v) + noiseWordU τ₀ η := by
  simp only [mismatchU, noisyPartU, noiseWordU, map_sub, map_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_plc_ckVw, zero_add, sub_add_cancel]

omit [Fintype G] [DecidableEq G] in
theorem hammingNorm_minRep_noisySynU_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) (v : Bool × G) :
    hammingNorm (minRep CA CB (noisySynU CA CB τ₀ e η v)) ≤
      hammingNorm (ckVw τ₀ e v) + hammingNorm (η v) :=
  (hammingNorm_minRep_le CA CB _ rfl).trans (_root_.hammingNorm_add_le _ _)

theorem hammingNorm_mismatchU_noisySynU_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) :
    hammingNorm (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ≤
      2 * hammingNorm e + noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans ?_
  simp only [hammingNorm_plc]
  calc ∑ v : Bool × G, hammingNorm (minRep CA CB (noisySynU CA CB τ₀ e η v))
      ≤ ∑ v : Bool × G, (hammingNorm (ckVw τ₀ e v) + hammingNorm (η v)) :=
        Finset.sum_le_sum fun v _ => hammingNorm_minRep_noisySynU_le τ₀ e η v
    _ = 2 * hammingNorm e + noiseWt η := by
        rw [Finset.sum_add_distrib, sum_hammingNorm_ckVw]; rfl

omit [DecidableEq G] in
theorem sum_hammingNorm_noisyPartU_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) :
    ∑ v, hammingNorm (noisyPartU CA CB τ₀ e η v) ≤ 4 * hammingNorm e + 2 * noiseWt η := by
  calc ∑ v, hammingNorm (noisyPartU CA CB τ₀ e η v)
      ≤ ∑ v, 2 * (hammingNorm (ckVw τ₀ e v) + hammingNorm (η v)) :=
        Finset.sum_le_sum fun v _ => (hammingNorm_minRep_sub_le CA CB _).trans
          (Nat.mul_le_mul_left _ (_root_.hammingNorm_add_le _ _))
    _ = 4 * hammingNorm e + 2 * noiseWt η := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hammingNorm_ckVw, noiseWt]; ring

/-- Typed placed local dual-tensor words have a decomposition with `ρ Δ ‖D‖ ≤ ∑ |x_v|`. -/
theorem exists_decomp_sum_plcU (τ₀ : Bool × Bool) (hρ : 0 ≤ ρ)
    (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    (x : Bool × G → A × B → F2) (hx : ∀ v, x v ∈ dualTensor CA CB) :
    ∃ D : Decomp CA CB (∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (x v)),
      ρ * Δ * D.norm ≤ ∑ v, (hammingNorm (x v) : ℝ) := by
  choose c hc r hr hxe hle using fun v => hpe _ (hx v)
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
      · rw [Finset.sum_insert hv, hxe v]
      · rw [Decomp.norm_cast, Finset.sum_insert hv]
        refine (Decomp.norm_add_le _ _).trans ?_
        rw [Decomp.norm_single]
        omega
  obtain ⟨D, hD⟩ := key Finset.univ
  refine ⟨D, ?_⟩
  have hle' : ∀ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) ≤
      hammingNorm (x v) := fun v => by
    have := hle v
    simp only [Fintype.card_coe, hA, hB] at this
    push_cast
    linarith
  calc ρ * Δ * D.norm ≤ ρ * Δ * (∑ v, (#(colSupp (c v)) + #(rowSupp (r v))) : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
    _ = ∑ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun v _ => hle' v

theorem exists_decomp_noisyU (τ₀ : Bool × Bool) (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    ∃ D : Decomp CA CB (∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e η v)),
      ρ * Δ * D.norm ≤ 4 * hammingNorm e + 2 * noiseWt η := by
  obtain ⟨D, hD⟩ := exists_decomp_sum_plcU τ₀ hρ hpe hA hB _ (noisyPartU_mem τ₀ e η)
  refine ⟨D, hD.trans ?_⟩
  exact_mod_cast sum_hammingNorm_noisyPartU_le τ₀ e η

omit [DecidableEq G] in
/-- A decomposition has at most `Δ ‖D‖` squares in its columns of family `i` and rows of family
`j`. -/
theorem Decomp.hammingNorm_C_add_R_le {W : Sq A B → F2} (D : Decomp CA CB W)
    (hA : A.card = Δ) (hB : B.card = Δ) (i j : Bool) :
    hammingNorm (D.C i + D.R j) ≤ Δ * D.norm := by
  have h1 := hammingNorm_le_colCnt i (D.C i)
  have h2 := hammingNorm_le_rowCnt j (D.R j)
  have h3 := _root_.hammingNorm_add_le (D.C i) (D.R j)
  have h4 : colCnt i (D.C i) + rowCnt j (D.R j) ≤ D.norm := by
    cases i <;> cases j <;> (simp only [Decomp.norm]; omega)
  calc hammingNorm (D.C i + D.R j)
      ≤ A.card * colCnt i (D.C i) + B.card * rowCnt j (D.R j) := h3.trans (add_le_add h1 h2)
    _ = Δ * (colCnt i (D.C i) + rowCnt j (D.R j)) := by rw [hA, hB, mul_add]
    _ ≤ Δ * D.norm := Nat.mul_le_mul_left _ h4

/-! ### The residual error -/

/-- **The uniform residual identity.** If the running mismatch is `W + N` with `N` the placed
noise, then for any decomposition `D` of `W` every local view at a check vertex of
`e + ê + (D.C τ₀.1 + D.R τ₀.2) + N₀` lies in the dual tensor code, where `N₀` is the placed noise
at the vertices of type `τ₀`. -/
theorem residualU_views (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (L : Lines CA CB) {W : Sq A B → F2} (D : Decomp CA CB W)
    (hW : mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η) + L.sum = W + noiseWordU τ₀ η) (g : G) :
    vw τ₀ g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + (D.C τ₀.1 + D.R τ₀.2) +
        noiseWordU0 τ₀ η) ∈ dualTensor CA CB ∧
      vw (diag τ₀) g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L +
        (D.C τ₀.1 + D.R τ₀.2) + noiseWordU0 τ₀ η) ∈ dualTensor CA CB := by
  set σ := noisySynU CA CB τ₀ e η
  obtain ⟨i, j⟩ := τ₀
  have hZ : mismatchU CA CB (i, j) σ = ∑ h, plc (i, j) h (minRep CA CB (σ (false, h))) +
      ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) := by
    rw [mismatchU, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl
  have hN : noiseWordU (i, j) η = ∑ h, plc (i, j) h (η (false, h)) +
      ∑ h, plc (diag (i, j)) h (η (true, h)) := by
    rw [noiseWordU, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl
  have hr2 : e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) + noiseWordU0 (i, j) η =
      e + ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h)) + η (true, h)) +
        (L.C (!i) + D.C (!i)) + (L.R (!j) + D.R (!j)) := by
    apply eq_of_add_eq_zero_F2
    calc e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) + noiseWordU0 (i, j) η +
          (e + ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h)) + η (true, h)) +
            (L.C (!i) + D.C (!i)) + (L.R (!j) + D.R (!j)))
        = (e + e) + ((∑ h, plc (i, j) h (minRep CA CB (σ (false, h))) +
            ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) + L.sum) +
            ((D.C false + D.C true + (D.R false + D.R true)) +
              (∑ h, plc (i, j) h (η (false, h)) + ∑ h, plc (diag (i, j)) h (η (true, h))))) := by
          cases i <;> cases j <;>
            (simp only [outputU, noiseWordU0, Lines.sum, map_add, Finset.sum_add_distrib,
              Bool.not_false, Bool.not_true]; abel)
      _ = 0 := by
          rw [← D.sum, ← hZ, ← hN, hW, vec_add_self, vec_add_self, add_zero]
  constructor
  · have hv : vw (i, j) g (e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) +
        noiseWordU0 (i, j) η) = (ckVw (i, j) e (false, g) + (minRep CA CB (σ (false, g)) +
          η (false, g))) + vw (i, j) g (L.C i + D.C i) + vw (i, j) g (L.R j + D.R j) := by
      simp only [outputU, noiseWordU0, vw_add, vw_sum_plc, ckVw, ckT, Bool.cond_false]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (ckVw_add_minRep_memU (i, j) e η (false, g))
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp (Submodule.add_mem _ (L.hC i) (D.hC i)) j g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp (Submodule.add_mem _ (L.hR j) (D.hR j)) i g))
  · have hv : vw (diag (i, j)) g (e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) +
        noiseWordU0 (i, j) η) = (ckVw (i, j) e (true, g) + (minRep CA CB (σ (true, g)) +
          η (true, g))) + vw (!i, !j) g (L.C (!i) + D.C (!i)) +
            vw (!i, !j) g (L.R (!j) + D.R (!j)) := by
      rw [hr2]
      simp only [vw_add, vw_sum_plc, ckVw, ckT, Bool.cond_true]
      simp only [diag]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (ckVw_add_minRep_memU (i, j) e η (true, g))
      (Submodule.mem_sup_left
        (vw_mem_of_mem_ColSp (Submodule.add_mem _ (L.hC (!i)) (D.hC (!i))) (!j) g)))
      (Submodule.mem_sup_right
        (vw_mem_of_mem_RowSp (Submodule.add_mem _ (L.hR (!j)) (D.hR (!j))) (!i) g))

/-- `|ê| ≤ |e| + |η| + (|A| + |B|) ‖L‖` for the noisy syndromes. -/
theorem hammingNorm_outputU_noisy_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) (L : Lines CA CB) :
    hammingNorm (outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L) ≤
      hammingNorm e + noiseWt η + A.card * L.norm + B.card * L.norm := by
  have h1 : hammingNorm (∑ h, plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h)))) ≤
      hammingNorm e + noiseWt η := by
    classical
    refine (hammingNorm_sum_le _ _).trans ?_
    calc ∑ h, hammingNorm (plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h))))
        ≤ ∑ h, (hammingNorm (vw τ₀ h e) + hammingNorm (η (false, h))) :=
          Finset.sum_le_sum fun h _ => by
            rw [hammingNorm_plc]
            exact hammingNorm_minRep_noisySynU_le τ₀ e η (false, h)
      _ = hammingNorm e + ∑ h, hammingNorm (η (false, h)) := by
          rw [Finset.sum_add_distrib, show ∑ h, hammingNorm (vw τ₀ h e) = hammingNorm e from
            sum_univ_hammingNorm_view (isChart_chart τ₀) e]
      _ ≤ hammingNorm e + noiseWt η := Nat.add_le_add_left (sum_false_le_noiseWt η) _
  have h2 := (hammingNorm_le_colCnt τ₀.1 (L.C τ₀.1)).trans
    (Nat.mul_le_mul_left _ (colCnt_le_norm L τ₀.1))
  have h3 := (hammingNorm_le_rowCnt τ₀.2 (L.R τ₀.2)).trans
    (Nat.mul_le_mul_left _ (rowCnt_le_norm L τ₀.2))
  have h4 := _root_.hammingNorm_add_le
    (∑ h, plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h)))) (L.C τ₀.1)
  have h5 := _root_.hammingNorm_add_le
    (∑ h, plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h))) + L.C τ₀.1) (L.R τ₀.2)
  simp only [outputU]
  omega

/-! ### One round for check types `τ₀`, `diag τ₀` -/

/-- **One round of single-shot decoding for check types `τ₀`, `diag τ₀`.** The decoder stops, and
at any stop there is a word `s` of weight at most `(1 + Δ K) |η|` such that every local view of
`e + ê + s` at a check vertex lies in the dual tensor code, and `e + ê + s` has weight at most
`2 |e| + |η| + 2 (2 |e| + |η|) / ((1 - ε) ρ) + (1 + Δ K) |η|`. -/
theorem singleShotU_round (τ₀ : Bool × Bool) {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G) :
    (∃ L, Relation.ReflTransGen
        (Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ) (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen
        (Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ) (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        (∀ g, vw τ₀ g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + s) ∈ dualTensor CA CB ∧
          vw (diag τ₀) g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + s) ∈
            dualTensor CA CB) ∧
        (hammingNorm (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + s) : ℝ) ≤
          2 * hammingNorm e + noiseWt η + 2 * (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ) +
            (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η := by
  refine ⟨exists_final hε1 _, fun Lf hreach hfinal => ?_⟩
  set Z := mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)
  set K := 96 / (ε * ρ * α) + 128 / (ε * δ)
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  have hn0 : 0 ≤ (noiseWt η : ℝ) := Nat.cast_nonneg _
  have hE0 : 0 ≤ (hammingNorm e : ℝ) := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := by positivity
  -- the recorded lines are few
  have hpot := potential_le_of_reach hε1.le hρ.le hA hB hreach
  rw [Lines.norm_zero, Lines.sum_zero, add_zero, Nat.cast_zero, mul_zero, zero_add] at hpot
  have hZe : (hammingNorm Z : ℝ) ≤ 2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_mismatchU_noisySynU_le (CA := CA) (CB := CB) τ₀ e η
  have hLn : (Lf.norm : ℝ) ≤
      (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hammingNorm (Z + Lf.sum) := Nat.cast_nonneg _
    nlinarith
  -- a small decomposition of the running mismatch, without the noise
  obtain ⟨DP, hDP⟩ := exists_decomp_noisyU τ₀ hρ.le hpe hA hB e η
  have hDPn : (DP.norm : ℝ) ≤ (4 * (hammingNorm e : ℝ) + 2 * (noiseWt η : ℝ)) / (ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨D, hDmin, hDle⟩ := (DP.add Lf.toDecomp).exists_isMin
  have hDn : (D.norm : ℝ) ≤ (4 * (hammingNorm e : ℝ) + 2 * (noiseWt η : ℝ)) / (ρ * Δ) +
      (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ) := by
    have : D.norm ≤ DP.norm + Lf.norm := hDle.trans (Decomp.norm_add_le _ _)
    have : (D.norm : ℝ) ≤ DP.norm + Lf.norm := by exact_mod_cast this
    linarith
  -- the stall, with the noise split off
  have hW : Z + Lf.sum = (∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e η v) +
      Lf.sum) + noiseWordU τ₀ η := by
    simp only [Z, mismatchU_noisySynU_eq]
    abel
  have hs := stalled_of_final hpe hfinal
  rw [hW] at hs
  have hDK := D.norm_le_of_stalled_noisy_large_degree hDmin hs hε hρ hα hδ hpe hA hB hΔ hδd hdA
    hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig
    ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans hn1)
    ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans hn2)
  have hNn : (hammingNorm (noiseWordU τ₀ η) : ℝ) ≤ (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_noiseWordU_le τ₀ η
  have hDK' : (D.norm : ℝ) ≤ K * (noiseWt η : ℝ) :=
    hDK.trans (mul_le_mul_of_nonneg_left hNn hK0)
  have h1 : (hammingNorm (D.C τ₀.1 + D.R τ₀.2) : ℝ) ≤ Δ * D.norm := by
    exact_mod_cast D.hammingNorm_C_add_R_le hA hB τ₀.1 τ₀.2
  have h2 : (hammingNorm (noiseWordU0 τ₀ η) : ℝ) ≤ (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_noiseWordU0_le τ₀ η
  have h4 := mul_le_mul_of_nonneg_left hDK' hΔr.le
  have hsw : (hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) : ℝ) ≤
      (1 + Δ * K) * (noiseWt η : ℝ) := by
    have h3 : (hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) : ℝ) ≤
        hammingNorm (D.C τ₀.1 + D.R τ₀.2) + hammingNorm (noiseWordU0 τ₀ η) := by
      exact_mod_cast _root_.hammingNorm_add_le _ _
    nlinarith
  -- the correction word
  refine ⟨D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η, hsw, fun g => ?_, ?_⟩
  · rw [← add_assoc]
    exact residualU_views τ₀ e η Lf D hW g
  · set o := outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) Lf
    have h3 := hammingNorm_outputU_noisy_le τ₀ e η Lf
    rw [hA, hB] at h3
    have h3' : (hammingNorm o : ℝ) ≤
        (hammingNorm e : ℝ) + (noiseWt η : ℝ) + 2 * Δ * Lf.norm := by
      have : (hammingNorm o : ℝ) ≤
          (hammingNorm e : ℝ) + (noiseWt η : ℝ) + Δ * Lf.norm + Δ * Lf.norm := by
        exact_mod_cast h3
      linarith
    have h5 : (hammingNorm (e + o + (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η)) : ℝ) ≤
        (hammingNorm e : ℝ) + hammingNorm o +
          hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) := by
      have a1 := _root_.hammingNorm_add_le e o
      have a2 := _root_.hammingNorm_add_le (e + o) (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η)
      have : hammingNorm (e + o + (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η)) ≤
          hammingNorm e + hammingNorm o +
            hammingNorm (D.C τ₀.1 + D.R τ₀.2 + noiseWordU0 τ₀ η) := by omega
      exact_mod_cast this
    have heq : 2 * (Δ : ℝ) * ((2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) /
        ((1 - ε) * ρ * Δ)) = 2 * (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ 2 * Δ)
    rw [heq] at h6
    linarith

/-! ### Phase flips -/

/-- The noisy phase-flip syndromes depend on the error only modulo `C_X^⊥`. -/
theorem noisySynU_add_of_mem_dual_C_X (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    {z : Sq A B → F2} (hz : z ∈ (code CA CB).C_X.dual) :
    noisySynU CA.dual CB.dual (false, false) (e + z) η =
      noisySynU CA.dual CB.dual (false, false) e η := by
  funext v
  simp only [noisySynU]
  rw [Submodule.Quotient.eq]
  have : ckVw (false, false) (e + z) v + η v - (ckVw (false, false) e v + η v) =
      ckVw (false, false) z v := by
    simp only [ckVw, vw_add]
    abel
  rw [this]
  rcases v with ⟨_ | _, h⟩
  · exact ((mem_dual_C_X_iff z).1 hz h).1
  · exact ((mem_dual_C_X_iff z).1 hz h).2

/-- **One round of single-shot decoding of phase flips.** The decoder, run with check vertices of
types `00` and `11` and the dual local codes on noisy syndromes, stops; at any stop there is a
word `s` of weight at most `(1 + Δ K) |η|` with `e + ê + s ∈ C_Z`. -/
theorem singleShot_round_Z {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : 2 * hammingNorm e + noiseWt η + 2 * (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η < dZ) :
    (∃ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ) (Lines.zero CA.dual CB.dual) L ∧
      ∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ) (Lines.zero CA.dual CB.dual) L →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (noisySynU CA.dual CB.dual (false, false) e η))
        ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        e + outputU CA.dual CB.dual (false, false)
          (noisySynU CA.dual CB.dual (false, false) e η) L + s ∈ (code CA CB).C_Z := by
  obtain ⟨hex, hall⟩ := singleShotU_round (false, false) hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB
    hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig e η hn1 hn2
  refine ⟨hex, fun Lf hreach hfinal => ?_⟩
  obtain ⟨s, hs, hviews, hwt⟩ := hall Lf hreach hfinal
  exact ⟨s, hs, hdist _ ((mem_dual_C_X_iff _).2 fun g => hviews g) (lt_of_le_of_lt hwt hX)⟩

/-- **Repeated rounds of single-shot decoding of phase flips.** In round `t` the accumulated
phase-flip error `x t` is decoded from its noisy syndromes, the decoder stops at `Lf t`, and a
fresh error `f t` occurs. Under the hypotheses of `singleShot_round_Z` at error weight `b` in
every round, and `(1 + Δ K) |η t| + |f t| ≤ b`, the accumulated error is in every round
equivalent modulo `C_Z` to a word of weight at most `b`. -/
theorem singleShot_rounds_Z {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA.dual CB.dual ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB.dual, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dZ : ℝ} (hdist : ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < dZ →
      z ∈ (code CA CB).C_Z)
    (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA.dual CB.dual)
    (hreach : ∀ t, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t)
    {b : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hb : ∀ t, (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) +
      hammingNorm (f t) ≤ b)
    (hn1 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : ∀ t, 2 * b + noiseWt (η t) + 2 * (2 * b + noiseWt (η t)) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt (η t) < dZ) :
    ∀ t, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_Z ∧ (hammingNorm y : ℝ) ≤ b := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  intro t
  induction t with
  | zero => exact ⟨x 0, by rw [vec_add_self]; exact Submodule.zero_mem _, hx0⟩
  | succ t ih =>
    obtain ⟨y, hxy, hy⟩ := ih
    have hd1 : (0 : ℝ) < ρ * Δ := by positivity
    have hd2 : (0 : ℝ) < (1 - ε) * ρ * Δ := by positivity
    have hd3 : (0 : ℝ) < (1 - ε) * ρ := by positivity
    have hmono : (4 * hammingNorm y + 2 * noiseWt (η t)) / (ρ * Δ) +
        (2 * hammingNorm y + noiseWt (η t)) / ((1 - ε) * ρ * Δ) ≤
        (4 * b + 2 * noiseWt (η t)) / (ρ * Δ) + (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * Δ) := by
      gcongr
    have hmonoX : 2 * hammingNorm y + noiseWt (η t) +
        2 * (2 * hammingNorm y + noiseWt (η t)) / ((1 - ε) * ρ) ≤
        2 * b + noiseWt (η t) + 2 * (2 * b + noiseWt (η t)) / ((1 - ε) * ρ) := by
      gcongr
    -- the syndromes of `x t` are those of `y`
    have hsyn : noisySynU CA.dual CB.dual (false, false) (x t) (η t) =
        noisySynU CA.dual CB.dual (false, false) y (η t) := by
      have hx' : x t = y + (x t + y) := by
        rw [add_comm (x t) y, ← add_assoc, vec_add_self, zero_add]
      rw [hx', noisySynU_add_of_mem_dual_C_X y (η t) ((code CA CB).C_Z_le_C_X_dual hxy)]
    obtain ⟨-, h2⟩ := singleShot_round_Z hε hε1 hρ hα hδ hpe hA hB hΔ hδd hdA hdB hL hlamA hlamB
      hlA hlB hspA hspB hαL hαδ hbig hdist y (η t)
      ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans (hn1 t))
      ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans (hn2 t))
      (lt_of_le_of_lt (by linarith) (hX t))
    have hr := hreach t
    have hf := hfinal t
    rw [hsyn] at hr hf
    obtain ⟨s, hs, hmem⟩ := h2 (Lf t) hr hf
    refine ⟨s + f t, ?_, ?_⟩
    · rw [hx t, hsyn]
      set o := outputU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) y (η t)) (Lf t)
      rw [show x t + o + f t + (s + f t) = (x t + y) + (y + o + s) + (f t + f t) by
        rw [show (x t + y) + (y + o + s) + (f t + f t) = x t + (y + y) + o + s + (f t + f t) by
          abel, vec_add_self, add_zero]; abel, vec_add_self, add_zero]
      exact Submodule.add_mem _ hxy hmem
    · have h1 : (hammingNorm (s + f t) : ℝ) ≤ hammingNorm s + hammingNorm (f t) := by
        exact_mod_cast _root_.hammingNorm_add_le _ _
      linarith [hb t]

end QuantumTanner
