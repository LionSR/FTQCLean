/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoder
import FTQCLean.Stabilizer.QuantumTannerStallNoisy

/-!
# Single-shot decoding of quantum Tanner codes

One round of the sequential decoder with noisy syndromes. The decoder receives, at each check
vertex `v`, the local syndrome of `e` shifted by a noise array `η v`, so the local syndrome of
`chkView e v + η v`. It runs as before on the mismatch of these syndromes. At any state where it
stops, the residual error `e + ê` is a word of `C_Z^⊥` plus a word of weight at most
`(1 + Δ K) |η|`, where `K = 96 / (ε ρ α) + 128 / (ε δ)` is the single-shot constant of the
noisy Theorem 12. With a distance bound this places `e + ê + s` in `C_X` for a word `s` of weight
`O(Δ |η|)`: the residual error is equivalent to an error of weight linear in the syndrome noise,
whatever the weight of `e` within the decoding radius.

## Main results

* `QuantumTanner.mismatch_noisySyn_eq`: the noisy mismatch is a sum of placed local dual-tensor
  words plus the placed noise.
* `QuantumTanner.residual_mem`: at any state, the residual error, corrected by the column and row
  parts of a decomposition and by the placed noise, lies in `C_Z^⊥`.
* `QuantumTanner.singleShot_round`: one round of single-shot decoding.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {ρ : ℝ} {Δ : ℕ}

/-! ### Decompositions of placed local words -/

/-- Placed local dual-tensor words have a decomposition with `ρ Δ ‖D‖ ≤ ∑ |x_v|`. -/
theorem exists_decomp_sum_placeC (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (x : Bool × G → A × B → F2)
    (hx : ∀ v, x v ∈ dualTensor CA CB) :
    ∃ D : Decomp CA CB (∑ v, placeC v (x v)),
      ρ * Δ * D.norm ≤ ∑ v, (hammingNorm (x v) : ℝ) := by
  choose c hc r hr hxe hle using fun v => hpe _ (hx v)
  have key : ∀ s : Finset (Bool × G), ∃ D : Decomp CA CB (∑ v ∈ s, placeC v (x v)),
      D.norm ≤ ∑ v ∈ s, (#(colSupp (c v)) + #(rowSupp (r v))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨(Decomp.zero CA CB).cast (by simp), by simp [Decomp.norm_zero]⟩
    | insert v s hv ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨((Decomp.single (chkType v).1 (chkType v).2 v.2 (hc v) (hr v)).add D).cast ?_,
        ?_⟩
      · rw [Finset.sum_insert hv, placeC_eq_plc, hxe v]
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

omit [DecidableEq G] in
/-- A decomposition has at most `Δ ‖D‖` squares in its columns of family `true` and its rows of
family `false`. -/
theorem Decomp.hammingNorm_C_true_add_R_false_le {W : Sq A B → F2} (D : Decomp CA CB W)
    (hA : A.card = Δ) (hB : B.card = Δ) :
    hammingNorm (D.C true + D.R false) ≤ Δ * D.norm := by
  have h1 := hammingNorm_le_colCnt true (D.C true)
  have h2 := hammingNorm_le_rowCnt false (D.R false)
  have h3 := _root_.hammingNorm_add_le (D.C true) (D.R false)
  have h4 : colCnt true (D.C true) + rowCnt false (D.R false) ≤ D.norm := by
    simp only [Decomp.norm]; omega
  calc hammingNorm (D.C true + D.R false)
      ≤ A.card * colCnt true (D.C true) + B.card * rowCnt false (D.R false) :=
        h3.trans (add_le_add h1 h2)
    _ = Δ * (colCnt true (D.C true) + rowCnt false (D.R false)) := by rw [hA, hB, mul_add]
    _ ≤ Δ * D.norm := Nat.mul_le_mul_left _ h4

/-! ### Membership from two forms -/

omit [DecidableEq G] in
/-- A word that is, at the `10` vertices, `e` plus placed arrays completing the local views of `e`
to dual-tensor words, plus lines through the `10` vertices, and similarly at the `01` vertices,
lies in `C_Z^⊥`. -/
theorem mem_dual_C_Z_of_forms [DecidableEq G] (e r : Sq A B → F2) (a b : G → A × B → F2)
    (ha : ∀ g, chkView e (false, g) + a g ∈ dualTensor CA CB)
    (hb : ∀ g, chkView e (true, g) + b g ∈ dualTensor CA CB)
    {C₁ R₁ C₂ R₂ : Sq A B → F2} (hC₁ : C₁ ∈ ColSp CA true) (hR₁ : R₁ ∈ RowSp CB false)
    (hC₂ : C₂ ∈ ColSp CA false) (hR₂ : R₂ ∈ RowSp CB true)
    (h1 : r = e + ∑ h, placeC (false, h) (a h) + C₁ + R₁)
    (h2 : r = e + ∑ h, placeC (true, h) (b h) + C₂ + R₂) :
    r ∈ (code CA CB).C_Z.dual := by
  rw [mem_dual_C_Z_iff]
  intro g
  constructor
  · have hv : view sq10 g r = (chkView e (false, g) + a g) + vw (true, false) g C₁ +
        vw (true, false) g R₁ := by
      have := view_sum_placeC false a g
      simp only [Bool.cond_false] at this
      rw [h1]
      funext p
      simp only [view, Pi.add_apply, vw_apply, chkView, Bool.cond_false] at this ⊢
      rw [← congrFun this p]
      simp only [view]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (ha g)
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp hC₁ false g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp hR₁ true g))
  · have hv : view sq01 g r = (chkView e (true, g) + b g) + vw (false, true) g C₂ +
        vw (false, true) g R₂ := by
      have := view_sum_placeC true b g
      simp only [Bool.cond_true] at this
      rw [h2]
      funext p
      simp only [view, Pi.add_apply, vw_apply, chkView, Bool.cond_true] at this ⊢
      rw [← congrFun this p]
      simp only [view]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hb g)
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp hC₂ true g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp hR₂ false g))

/-! ### Noisy syndromes -/

variable (CA CB) in
/-- **The noisy local syndromes**: at each check vertex, the local syndrome of `e` shifted by the
noise array `η v`. -/
def noisySyn (e : Sq A B → F2) (η : Bool × G → A × B → F2) (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (chkView e v + η v)

/-- The weight of the syndrome noise. -/
def noiseWt (η : Bool × G → A × B → F2) : ℕ := ∑ v, hammingNorm (η v)

/-- The placed noise. -/
def noiseWord (η : Bool × G → A × B → F2) : Sq A B → F2 := ∑ v, placeC v (η v)

/-- The placed noise at the `10` vertices. -/
def noiseWord10 (η : Bool × G → A × B → F2) : Sq A B → F2 :=
  ∑ h, placeC (false, h) (η (false, h))

omit [Group G] [DecidableEq G] in
theorem sum_false_le_noiseWt (η : Bool × G → A × B → F2) :
    ∑ h, hammingNorm (η (false, h)) ≤ noiseWt η := by
  unfold noiseWt
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  omega

theorem hammingNorm_noiseWord_le (η : Bool × G → A × B → F2) :
    hammingNorm (noiseWord η) ≤ noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans_eq ?_
  simp only [hammingNorm_placeC, noiseWt]

theorem hammingNorm_noiseWord10_le (η : Bool × G → A × B → F2) :
    hammingNorm (noiseWord10 η) ≤ noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans ?_
  simp only [hammingNorm_placeC]
  exact sum_false_le_noiseWt η

variable (CA CB) in
/-- The local dual-tensor words `x̂_v = ε̂_v - (e_v + η_v)` of the noisy mismatch. -/
noncomputable def noisyPart (e : Sq A B → F2) (η : Bool × G → A × B → F2) (v : Bool × G) :
    A × B → F2 :=
  minRep CA CB (noisySyn CA CB e η v) - (chkView e v + η v)

omit [Fintype G] [DecidableEq G] in
theorem noisyPart_mem (e : Sq A B → F2) (η : Bool × G → A × B → F2) (v : Bool × G) :
    noisyPart CA CB e η v ∈ dualTensor CA CB :=
  minRep_sub_mem CA CB _

omit [Fintype G] [DecidableEq G] in
theorem chkView_add_minRep_mem (e : Sq A B → F2) (η : Bool × G → A × B → F2) (v : Bool × G) :
    chkView e v + (minRep CA CB (noisySyn CA CB e η v) + η v) ∈ dualTensor CA CB := by
  have := noisyPart_mem (CA := CA) (CB := CB) e η v
  unfold noisyPart at this
  rw [F2.module_sub_eq_add] at this
  convert this using 1
  abel

/-- **The noisy mismatch**: placed local dual-tensor words plus the placed noise. -/
theorem mismatch_noisySyn_eq (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    mismatch CA CB (noisySyn CA CB e η) =
      ∑ v, placeC v (noisyPart CA CB e η v) + noiseWord η := by
  simp only [mismatch, noisyPart, noiseWord, map_sub, map_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_placeC_chkView, zero_add, sub_add_cancel]

omit [Fintype G] [DecidableEq G] in
theorem hammingNorm_minRep_noisySyn_le (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) :
    hammingNorm (minRep CA CB (noisySyn CA CB e η v)) ≤
      hammingNorm (chkView e v) + hammingNorm (η v) :=
  (hammingNorm_minRep_le CA CB _ rfl).trans (_root_.hammingNorm_add_le _ _)

/-- `|Ẑ| ≤ 2 |e| + |η|`. -/
theorem hammingNorm_mismatch_noisySyn_le (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    hammingNorm (mismatch CA CB (noisySyn CA CB e η)) ≤ 2 * hammingNorm e + noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans ?_
  simp only [hammingNorm_placeC]
  calc ∑ v, hammingNorm (minRep CA CB (noisySyn CA CB e η v))
      ≤ ∑ v, (hammingNorm (chkView e v) + hammingNorm (η v)) :=
        Finset.sum_le_sum fun v _ => hammingNorm_minRep_noisySyn_le e η v
    _ = 2 * hammingNorm e + noiseWt η := by
        rw [Finset.sum_add_distrib, sum_hammingNorm_chkView]; rfl

omit [DecidableEq G] in
theorem sum_hammingNorm_noisyPart_le (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    ∑ v, hammingNorm (noisyPart CA CB e η v) ≤ 4 * hammingNorm e + 2 * noiseWt η := by
  calc ∑ v, hammingNorm (noisyPart CA CB e η v)
      ≤ ∑ v, 2 * (hammingNorm (chkView e v) + hammingNorm (η v)) :=
        Finset.sum_le_sum fun v _ => (hammingNorm_minRep_sub_le CA CB _).trans
          (Nat.mul_le_mul_left _ (_root_.hammingNorm_add_le _ _))
    _ = 4 * hammingNorm e + 2 * noiseWt η := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hammingNorm_chkView, noiseWt]; ring

/-- The placed local dual-tensor words of the noisy mismatch have a decomposition with
`ρ Δ ‖D‖ ≤ 4 |e| + 2 |η|`. -/
theorem exists_decomp_noisy (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    ∃ D : Decomp CA CB (∑ v, placeC v (noisyPart CA CB e η v)),
      ρ * Δ * D.norm ≤ 4 * hammingNorm e + 2 * noiseWt η := by
  obtain ⟨D, hD⟩ := exists_decomp_sum_placeC hρ hpe hA hB _ (noisyPart_mem e η)
  refine ⟨D, hD.trans ?_⟩
  exact_mod_cast sum_hammingNorm_noisyPart_le e η

/-! ### The residual error -/

/-- **The residual error.** If the running mismatch is `W + N` with `N` the placed noise, then for
any decomposition `D` of `W` the residual error `e + ê`, corrected by the columns of family `true`
and the rows of family `false` of `D` and by the placed noise at the `10` vertices, lies in
`C_Z^⊥`. -/
theorem residual_mem (e : Sq A B → F2) (η : Bool × G → A × B → F2) (L : Lines CA CB)
    {W : Sq A B → F2} (D : Decomp CA CB W)
    (hW : mismatch CA CB (noisySyn CA CB e η) + L.sum = W + noiseWord η) :
    e + output CA CB (noisySyn CA CB e η) L + (D.C true + D.R false) + noiseWord10 η ∈
      (code CA CB).C_Z.dual := by
  set σ := noisySyn CA CB e η
  have hZ : mismatch CA CB σ = ∑ h, placeC (false, h) (minRep CA CB (σ (false, h))) +
      ∑ h, placeC (true, h) (minRep CA CB (σ (true, h))) := by
    rw [mismatch, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have hN : noiseWord η = ∑ h, placeC (false, h) (η (false, h)) +
      ∑ h, placeC (true, h) (η (true, h)) := by
    rw [noiseWord, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  refine mem_dual_C_Z_of_forms e _ (fun h => minRep CA CB (σ (false, h)) + η (false, h))
    (fun h => minRep CA CB (σ (true, h)) + η (true, h))
    (fun g => chkView_add_minRep_mem e η (false, g))
    (fun g => chkView_add_minRep_mem e η (true, g))
    (Submodule.add_mem _ (L.hC true) (D.hC true)) (Submodule.add_mem _ (L.hR false) (D.hR false))
    (Submodule.add_mem _ (L.hC false) (D.hC false)) (Submodule.add_mem _ (L.hR true) (D.hR true))
    ?_ ?_
  · simp only [output, noiseWord10, map_add, Finset.sum_add_distrib]
    abel
  · apply eq_of_add_eq_zero_F2
    calc e + output CA CB σ L + (D.C true + D.R false) + noiseWord10 η +
          (e + ∑ h, placeC (true, h) (minRep CA CB (σ (true, h)) + η (true, h)) +
            (L.C false + D.C false) + (L.R true + D.R true))
        = (e + e) + ((∑ h, placeC (false, h) (minRep CA CB (σ (false, h))) +
            ∑ h, placeC (true, h) (minRep CA CB (σ (true, h))) + L.sum) +
            ((D.C false + D.C true + (D.R false + D.R true)) +
              (∑ h, placeC (false, h) (η (false, h)) +
                ∑ h, placeC (true, h) (η (true, h))))) := by
          simp only [output, noiseWord10, Lines.sum, map_add, Finset.sum_add_distrib]
          abel
      _ = 0 := by
          rw [← D.sum, ← hZ, ← hN, hW, F2.vec_add_self, F2.vec_add_self, add_zero]

/-- `|ê| ≤ |e| + |η| + (|A| + |B|) ‖L‖` for the noisy syndromes. -/
theorem hammingNorm_output_noisy_le (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (L : Lines CA CB) :
    hammingNorm (output CA CB (noisySyn CA CB e η) L) ≤
      hammingNorm e + noiseWt η + A.card * L.norm + B.card * L.norm := by
  have h1 : hammingNorm (∑ h, placeC (false, h) (minRep CA CB (noisySyn CA CB e η (false, h)))) ≤
      hammingNorm e + noiseWt η := by
    refine (hammingNorm_sum_le _ _).trans ?_
    calc ∑ h, hammingNorm (placeC (false, h) (minRep CA CB (noisySyn CA CB e η (false, h))))
        ≤ ∑ h, (hammingNorm (view sq10 h e) + hammingNorm (η (false, h))) :=
          Finset.sum_le_sum fun h _ => by
            rw [hammingNorm_placeC]
            exact hammingNorm_minRep_noisySyn_le e η (false, h)
      _ = hammingNorm e + ∑ h, hammingNorm (η (false, h)) := by
          rw [Finset.sum_add_distrib, sum_univ_hammingNorm_view isChart_10 e]
      _ ≤ hammingNorm e + noiseWt η := Nat.add_le_add_left (sum_false_le_noiseWt η) _
  have h2 := (hammingNorm_le_colCnt true (L.C true)).trans
    (Nat.mul_le_mul_left _ (colCnt_le_norm L true))
  have h3 := (hammingNorm_le_rowCnt false (L.R false)).trans
    (Nat.mul_le_mul_left _ (rowCnt_le_norm L false))
  have h4 := _root_.hammingNorm_add_le
    (∑ h, placeC (false, h) (minRep CA CB (noisySyn CA CB e η (false, h)))) (L.C true)
  have h5 := _root_.hammingNorm_add_le
    (∑ h, placeC (false, h) (minRep CA CB (noisySyn CA CB e η (false, h))) + L.C true) (L.R false)
  simp only [output]
  omega

/-! ### One round of single-shot decoding -/

/-- **One round of single-shot decoding.** Under the hypotheses of the large-degree noisy
Theorem 12, the decoder run on noisy syndromes stops, and at any state where it stops there is a
word `s` of weight at most `(1 + Δ K) |η|`, `K = 96 / (ε ρ α) + 128 / (ε δ)`, with
`e + ê + s ∈ C_X`. The smallness conditions are on
`N₀ = (4 |e| + 2 |η|) / (ρ Δ) + (2 |e| + |η|) / ((1 - ε) ρ Δ)`, a bound on the norm of the
running decomposition; `hX` bounds the weight of `e + ê + s` below the weight from which
low-weight words of `C_Z^⊥` lie in `C_X`. -/
theorem singleShot_round {ε α δ L lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (hn1 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * ((4 * hammingNorm e + 2 * noiseWt η) / (ρ * Δ) +
        (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ * Δ)) ≤ ε * δ * Fintype.card G)
    (hX : 2 * hammingNorm e + noiseWt η + 2 * (2 * hammingNorm e + noiseWt η) / ((1 - ε) * ρ) +
        (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η < dX) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB e η)) ε ρ L L') →
      ∃ s : Sq A B → F2,
        (hammingNorm s : ℝ) ≤ (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * δ))) * noiseWt η ∧
        e + output CA CB (noisySyn CA CB e η) L + s ∈ (code CA CB).C_X := by
  refine ⟨exists_final hε1 _, fun Lf hreach hfinal => ?_⟩
  set Z := mismatch CA CB (noisySyn CA CB e η)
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
    exact_mod_cast hammingNorm_mismatch_noisySyn_le (CA := CA) (CB := CB) e η
  have hLn : (Lf.norm : ℝ) ≤ (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hammingNorm (Z + Lf.sum) := Nat.cast_nonneg _
    nlinarith
  -- a small decomposition of the running mismatch, without the noise
  obtain ⟨DP, hDP⟩ := exists_decomp_noisy hρ.le hpe hA hB e η
  have hDPn : (DP.norm : ℝ) ≤ (4 * (hammingNorm e : ℝ) + 2 * (noiseWt η : ℝ)) / (ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨D, hDmin, hDle⟩ := (DP.add Lf.toDecomp).exists_isMin
  have hDn : (D.norm : ℝ) ≤ (4 * (hammingNorm e : ℝ) + 2 * (noiseWt η : ℝ)) / (ρ * Δ) +
      (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ) := by
    have : D.norm ≤ DP.norm + Lf.norm := hDle.trans (Decomp.norm_add_le _ _)
    have : (D.norm : ℝ) ≤ DP.norm + Lf.norm := by exact_mod_cast this
    linarith
  -- the stall, with the noise split off
  have hW : Z + Lf.sum = (∑ v, placeC v (noisyPart CA CB e η v) + Lf.sum) + noiseWord η := by
    simp only [Z, mismatch_noisySyn_eq]
    abel
  have hs := stalled_of_final hpe hfinal
  rw [hW] at hs
  have hDK := D.norm_le_of_stalled_noisy_large_degree hDmin hs hε hρ hα hδ hpe hA hB hΔ hδd hdA
    hdB hL hlamA hlamB hlA hlB hspA hspB hαL hαδ hbig
    ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans hn1)
    ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans hn2)
  have hNn : (hammingNorm (noiseWord η) : ℝ) ≤ (noiseWt η : ℝ) := by
    exact_mod_cast hammingNorm_noiseWord_le η
  have hDK' : (D.norm : ℝ) ≤ K * (noiseWt η : ℝ) := hDK.trans (mul_le_mul_of_nonneg_left hNn hK0)
  -- the correction word
  refine ⟨D.C true + D.R false + noiseWord10 η, ?_, ?_⟩
  · have h1 : (hammingNorm (D.C true + D.R false) : ℝ) ≤ Δ * D.norm := by
      exact_mod_cast D.hammingNorm_C_true_add_R_false_le hA hB
    have h2 : (hammingNorm (noiseWord10 η) : ℝ) ≤ (noiseWt η : ℝ) := by
      exact_mod_cast hammingNorm_noiseWord10_le η
    have h3 : (hammingNorm (D.C true + D.R false + noiseWord10 η) : ℝ) ≤
        hammingNorm (D.C true + D.R false) + hammingNorm (noiseWord10 η) := by
      exact_mod_cast _root_.hammingNorm_add_le _ _
    have h4 := mul_le_mul_of_nonneg_left hDK' hΔr.le
    nlinarith
  · have hres := residual_mem e η Lf D hW
    rw [← add_assoc]
    refine hdist _ hres (lt_of_le_of_lt ?_ hX)
    have h1 : (hammingNorm (D.C true + D.R false) : ℝ) ≤ Δ * D.norm := by
      exact_mod_cast D.hammingNorm_C_true_add_R_false_le hA hB
    have h2 : (hammingNorm (noiseWord10 η) : ℝ) ≤ (noiseWt η : ℝ) := by
      exact_mod_cast hammingNorm_noiseWord10_le η
    have h3 := hammingNorm_output_noisy_le e η Lf
    rw [hA, hB] at h3
    have h3' : (hammingNorm (output CA CB (noisySyn CA CB e η) Lf) : ℝ) ≤
        (hammingNorm e : ℝ) + (noiseWt η : ℝ) + 2 * Δ * Lf.norm := by
      have : (hammingNorm (output CA CB (noisySyn CA CB e η) Lf) : ℝ) ≤
          (hammingNorm e : ℝ) + (noiseWt η : ℝ) + Δ * Lf.norm + Δ * Lf.norm := by exact_mod_cast h3
      linarith
    have h5 : (hammingNorm (e + output CA CB (noisySyn CA CB e η) Lf + (D.C true + D.R false) +
        noiseWord10 η) : ℝ) ≤ (hammingNorm e : ℝ) +
          hammingNorm (output CA CB (noisySyn CA CB e η) Lf) +
          hammingNorm (D.C true + D.R false) + hammingNorm (noiseWord10 η) := by
      have a1 := _root_.hammingNorm_add_le e (output CA CB (noisySyn CA CB e η) Lf)
      have a2 := _root_.hammingNorm_add_le (e + output CA CB (noisySyn CA CB e η) Lf)
        (D.C true + D.R false)
      have a3 := _root_.hammingNorm_add_le
        (e + output CA CB (noisySyn CA CB e η) Lf + (D.C true + D.R false)) (noiseWord10 η)
      have : hammingNorm (e + output CA CB (noisySyn CA CB e η) Lf + (D.C true + D.R false) +
          noiseWord10 η) ≤ hammingNorm e + hammingNorm (output CA CB (noisySyn CA CB e η) Lf) +
            hammingNorm (D.C true + D.R false) + hammingNorm (noiseWord10 η) := by omega
      exact_mod_cast this
    have heq : 2 * (Δ : ℝ) * ((2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ * Δ)) =
        2 * (2 * (hammingNorm e : ℝ) + (noiseWt η : ℝ)) / ((1 - ε) * ρ) := by
      field_simp
    have h6 := mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ 2 * Δ)
    rw [heq] at h6
    have h4 := mul_le_mul_of_nonneg_left hDK' hΔr.le
    linarith

end QuantumTanner
