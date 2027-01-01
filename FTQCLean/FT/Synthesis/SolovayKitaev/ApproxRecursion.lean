/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.SpecialUnitary

/-!
# The Solovay–Kitaev recursion with approximate commutator decompositions

`FTQCLean.FT.Synthesis.SolovayKitaev.SpecialUnitary` runs the Dawson–Nielsen recursion (Gottesman,
2026 draft, Section 15.1.2, Theorem 15.1) with exact decompositions: every `Δ ∈ SU(n)` near `1` is a
product of `m` balanced group commutators (`HasCommProducts`). Dawson and Nielsen (*The
Solovay–Kitaev algorithm*, Section 4) observe that an approximate decomposition suffices: if
`[V₁, W₁] ⋯ [V_m, W_m]` is within `K ‖Δ - 1‖^{3/2}` of `Δ`, the extra error is of the same order
`ε^{3/2}` as the error of one step, and the recursion `ε ↦ c ε^{3/2}` survives with
`c = max 1 (m (4C² + 4C + 2) + K)` (`norm_prod_skApproxM_sub_le_approx`). With `m = 1` this gives
the exponent `log 5 / log (3/2)` in every dimension once a single approximate balanced
commutator is available (`hasApproxCommProducts_specialUnitary`).

## Main definitions

* `SolovayKitaev.HasApproxCommProducts n m C K r`: every `U` with `‖U - 1‖ ≤ r` is, up to
  `K ‖U - 1‖^{3/2}`, a product of `m` group commutators with factors `C √‖U - 1‖`-close to `1`.
* `SolovayKitaev.IsApproxCommProductsDecomp`: a routine returning such products.
* `SolovayKitaev.skConstAM m C K`: the recursion constant `max 1 (m (4C² + 4C + 2) + K)`.

## Main statements

* `SolovayKitaev.HasCommProducts.hasApproxCommProducts`: exact products are approximate with
  `K = 0`.
* `SolovayKitaev.norm_prod_skCombineM_sub_le_approx`: one step.
* `SolovayKitaev.norm_prod_skApproxM_sub_le_approx`, `SolovayKitaev.IsNet.sk_iterateAM`.
* `SolovayKitaev.IsNet.solovayKitaevAM`, `SolovayKitaev.IsNet.solovayKitaevAM_polylog`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

section Approx

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Approximate balanced commutator products**: every `U ∈ SU(n)` with `‖U - 1‖ ≤ r` is within
`K ‖U - 1‖^{3/2}` of a product of `m` group commutators `V_i W_i V_i⁻¹ W_i⁻¹` with
`‖V_i - 1‖, ‖W_i - 1‖ ≤ C √‖U - 1‖`. -/
def HasApproxCommProducts (n : Type*) [Fintype n] [DecidableEq n] (m : ℕ) (C K r : ℝ) :
    Prop :=
  ∀ U : SU[n], ‖(U : Matrix n n ℂ) - 1‖ ≤ r →
    ∃ V W : Fin m → SU[n],
      ‖(((List.ofFn fun i => V i * W i * (V i)⁻¹ * (W i)⁻¹).prod : SU[n]) : Matrix n n ℂ) -
          U‖ ≤ K * ‖(U : Matrix n n ℂ) - 1‖ * √‖(U : Matrix n n ℂ) - 1‖ ∧
      ∀ i, ‖(V i : Matrix n n ℂ) - 1‖ ≤ C * √‖(U : Matrix n n ℂ) - 1‖ ∧
        ‖(W i : Matrix n n ℂ) - 1‖ ≤ C * √‖(U : Matrix n n ℂ) - 1‖

/-- Exact products of balanced commutators are approximate ones with `K = 0`. -/
theorem HasCommProducts.hasApproxCommProducts {m : ℕ} {C r : ℝ}
    (h : HasCommProducts n m C r) : HasApproxCommProducts n m C 0 r := by
  intro U hU
  obtain ⟨V, W, hVW, hn⟩ := h U hU
  exact ⟨V, W, by rw [← hVW]; simp, hn⟩

/-- A single exact balanced commutator is an approximate product of one. -/
theorem HasBalancedCommutators.hasApproxCommProducts {C r : ℝ}
    (h : HasBalancedCommutators n C r) : HasApproxCommProducts n 1 C 0 r :=
  h.hasCommProducts.hasApproxCommProducts

/-- A routine `decomp` returning approximate products of `m` balanced commutators with constants
`C`, `K` on the `r`-ball. -/
def IsApproxCommProductsDecomp {m : ℕ} (decomp : SU[n] → Fin m → SU[n] × SU[n]) (C K r : ℝ) :
    Prop :=
  ∀ Δ : SU[n], ‖(Δ : Matrix n n ℂ) - 1‖ ≤ r →
    ‖(((List.ofFn fun i => (decomp Δ i).1 * (decomp Δ i).2 * (decomp Δ i).1⁻¹ *
        (decomp Δ i).2⁻¹).prod : SU[n]) : Matrix n n ℂ) - Δ‖ ≤
      K * ‖(Δ : Matrix n n ℂ) - 1‖ * √‖(Δ : Matrix n n ℂ) - 1‖ ∧
    ∀ i, ‖((decomp Δ i).1 : Matrix n n ℂ) - 1‖ ≤ C * √‖(Δ : Matrix n n ℂ) - 1‖ ∧
      ‖((decomp Δ i).2 : Matrix n n ℂ) - 1‖ ≤ C * √‖(Δ : Matrix n n ℂ) - 1‖

/-- An approximate decomposition property can be realized by a (noncomputable) routine. -/
theorem HasApproxCommProducts.exists_decomp {m : ℕ} {C K r : ℝ}
    (h : HasApproxCommProducts n m C K r) :
    ∃ decomp : SU[n] → Fin m → SU[n] × SU[n], IsApproxCommProductsDecomp decomp C K r := by
  classical
  refine ⟨fun Δ => if hΔ : ‖(Δ : Matrix n n ℂ) - 1‖ ≤ r then
      fun i => ((h Δ hΔ).choose i, (h Δ hΔ).choose_spec.choose i) else fun _ => (1, 1), ?_⟩
  intro Δ hΔ
  simp only [hΔ, dite_true]
  exact (h Δ hΔ).choose_spec.choose_spec

/-- The recursion constant `max 1 (m (4C² + 4C + 2) + K)` of the approximate recursion. -/
noncomputable def skConstAM (m : ℕ) (C K : ℝ) : ℝ :=
  max 1 (m * skConst C + K)

theorem one_le_skConstAM (m : ℕ) (C K : ℝ) : 1 ≤ skConstAM m C K := le_max_left _ _

theorem le_skConstAM (m : ℕ) (C K : ℝ) : (m : ℝ) * skConst C + K ≤ skConstAM m C K :=
  le_max_right _ _

/-- **One step with an approximate decomposition**: if `∏ [V_i, W_i]` is within `K ε^{3/2}` of
`Δ = U (∏ l₀)⁻¹`, `‖V_i - 1‖, ‖W_i - 1‖ ≤ C √ε`, `ε ≤ 1`, and `l_{V_i}, l_{W_i}` approximate
`V_i, W_i` within `ε`, then `skCombineM` approximates `U` within
`(m (4C² + 4C + 2) + K) ε^{3/2}`. -/
theorem norm_prod_skCombineM_sub_le_approx {m : ℕ} {U : SU[n]} {V W : Fin m → SU[n]}
    {l₀ : List SU[n]} {lV lW : Fin m → List SU[n]} {C K ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hVW : ‖(((List.ofFn fun i => V i * W i * (V i)⁻¹ * (W i)⁻¹).prod : SU[n]) :
        Matrix n n ℂ) - ((U * l₀.prod⁻¹ : SU[n]) : Matrix n n ℂ)‖ ≤ K * ε * √ε)
    (hV : ∀ i, ‖(V i : Matrix n n ℂ) - 1‖ ≤ C * √ε)
    (hW : ∀ i, ‖(W i : Matrix n n ℂ) - 1‖ ≤ C * √ε)
    (hlV : ∀ i, ‖(((lV i).prod : SU[n]) : Matrix n n ℂ) - V i‖ ≤ ε)
    (hlW : ∀ i, ‖(((lW i).prod : SU[n]) : Matrix n n ℂ) - W i‖ ≤ ε) :
    ‖(((skCombineM lV lW l₀).prod : SU[n]) : Matrix n n ℂ) - U‖ ≤
      (m * skConst C + K) * ε * √ε := by
  set P : SU[n] := (List.ofFn fun i => V i * W i * (V i)⁻¹ * (W i)⁻¹).prod
  have h1 := norm_prod_skCombineM_sub_le (U := P * l₀.prod) hC hε0 hε1
    (by rw [mul_inv_cancel_right]) hV hW hlV hlW
  have h2 : ‖((P * l₀.prod : SU[n]) : Matrix n n ℂ) - U‖ ≤ K * ε * √ε := by
    have h := coe_mul_sub_coe_mul P (U * l₀.prod⁻¹) l₀.prod
    rw [inv_mul_cancel_right] at h
    rw [h, CStarRing.norm_mul_mem_unitary _ (coe_mem_unitary _)]
    exact hVW
  calc _ ≤ ‖(((skCombineM lV lW l₀).prod : SU[n]) : Matrix n n ℂ) -
          ((P * l₀.prod : SU[n]) : Matrix n n ℂ)‖ +
        ‖((P * l₀.prod : SU[n]) : Matrix n n ℂ) - U‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ m * skConst C * ε * √ε + K * ε * √ε := add_le_add h1 h2
    _ = (m * skConst C + K) * ε * √ε := by ring

/-- **Correctness of the recursion with approximate decompositions**: if `base` has accuracy
`ε₀ ≤ r`, `decomp` returns approximate products of `m` balanced commutators with constants
`C, K ≥ 0` on the `r`-ball, and `c² ε₀ ≤ 1` for `c = skConstAM m C K`, then the level-`k` word
approximates `U` within `ε_k = skEps c ε₀ k`. -/
theorem norm_prod_skApproxM_sub_le_approx {m : ℕ} {base : SU[n] → List SU[n]} {ε₀ : ℝ}
    (hbase : ∀ U : SU[n], ‖(((base U).prod : SU[n]) : Matrix n n ℂ) - U‖ ≤ ε₀)
    {decomp : SU[n] → Fin m → SU[n] × SU[n]} {C K r : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hdecomp : IsApproxCommProductsDecomp decomp C K r) (hε₀ : 0 ≤ ε₀) (hε₀r : ε₀ ≤ r)
    (hsmall : skConstAM m C K ^ 2 * ε₀ ≤ 1) (k : ℕ) (U : SU[n]) :
    ‖(((skApproxM base decomp k U).prod : SU[n]) : Matrix n n ℂ) - U‖ ≤
      skEps (skConstAM m C K) ε₀ k := by
  have hc1 := one_le_skConstAM m C K
  have hc2 : 1 ≤ skConstAM m C K ^ 2 := by nlinarith
  have hε₀1 : ε₀ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hc2 hε₀]
  induction k generalizing U with
  | zero => exact hbase U
  | succ k ih =>
    obtain ⟨h0, h1⟩ := skEps_nonneg_le (by linarith) hε₀ hsmall k
    set ε := skEps (skConstAM m C K) ε₀ k
    set l₀ := skApproxM base decomp k U
    set Δ : SU[n] := U * l₀.prod⁻¹
    have hΔ : ‖(Δ : Matrix n n ℂ) - 1‖ ≤ ε := by
      have h : (Δ : Matrix n n ℂ) - 1 =
          ((U : Matrix n n ℂ) - (l₀.prod : SU[n])) * star ((l₀.prod : SU[n]) : Matrix n n ℂ) := by
        change (U : Matrix n n ℂ) * star ((l₀.prod : SU[n]) : Matrix n n ℂ) - 1 = _
        rw [sub_mul, Unitary.mul_star_self_of_mem (coe_mem_unitary _)]
      rw [h, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (coe_mem_unitary _)),
        norm_sub_rev]
      exact ih U
    obtain ⟨hVW, hVWn⟩ := hdecomp Δ (hΔ.trans (h1.trans hε₀r))
    have hsq : √‖(Δ : Matrix n n ℂ) - 1‖ ≤ √ε := Real.sqrt_le_sqrt hΔ
    have hKΔ : K * ‖(Δ : Matrix n n ℂ) - 1‖ * √‖(Δ : Matrix n n ℂ) - 1‖ ≤ K * ε * √ε := by
      have := norm_nonneg ((Δ : Matrix n n ℂ) - 1)
      gcongr
    rw [skApproxM_succ, skEps_succ]
    refine (norm_prod_skCombineM_sub_le_approx hC h0 (h1.trans hε₀1) (hVW.trans hKΔ)
      (fun i => (hVWn i).1.trans (mul_le_mul_of_nonneg_left hsq hC))
      (fun i => (hVWn i).2.trans (mul_le_mul_of_nonneg_left hsq hC))
      (fun i => ih _) (fun i => ih _)).trans ?_
    have : 0 ≤ ε * √ε := by positivity
    calc ((m : ℝ) * skConst C + K) * ε * √ε = ((m : ℝ) * skConst C + K) * (ε * √ε) := by ring
      _ ≤ skConstAM m C K * (ε * √ε) := mul_le_mul_of_nonneg_right (le_skConstAM m C K) this
      _ = skConstAM m C K * ε * √ε := by ring

/-- **Level-`k` approximation with approximate commutator products**: an `(L₀, ε₀)`-net gives a
`((4m + 1)^k L₀, ε_k)`-net. -/
theorem IsNet.sk_iterateAM {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ} {C K r : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hdec : HasApproxCommProducts n m C K r) {L₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε₀r : ε₀ ≤ r) (hsmall : skConstAM m C K ^ 2 * ε₀ ≤ 1)
    (hnet : IsNet S L₀ ε₀) (k : ℕ) :
    IsNet S ((4 * m + 1) ^ k * L₀) (skEps (skConstAM m C K) ε₀ k) := by
  choose base hbaseS hbaseL hbaseε using hnet
  obtain ⟨decomp, hdecomp⟩ := hdec.exists_decomp
  intro U
  exact ⟨skApproxM base decomp k U, isWord_skApproxM hS hbaseS decomp k U,
    length_skApproxM_le hbaseL decomp k U,
    norm_prod_skApproxM_sub_le_approx hbaseε hC hK hdecomp hε₀ hε₀r hsmall k U⟩

/-- **The Solovay–Kitaev theorem with approximate commutator products.** Let `S ⊆ SU(n)` be
inverse-closed with an `(L₀, ε₀)`-net, and suppose every `U` with `‖U - 1‖ ≤ r` is, up to
`K ‖U - 1‖^{3/2}`, a product of `m` balanced commutators with constant `C`, where `C, K ≥ 0`,
`0 < ε₀ ≤ r` and `c² ε₀ < 1` for `c = skConstAM m C K`. Then every `U ∈ SU(n)` is
`ε`-approximated (`0 < ε ≤ 1`) by a word over `S` of length at most
`L₀ (1 + (4m + 1) (log (1/ε) / log (1/(c² ε₀)))^{κ_m})`, `κ_m = log (4m + 1) / log (3/2)`. -/
theorem IsNet.solovayKitaevAM {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ} {C K r : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hdec : HasApproxCommProducts n m C K r) {L₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀r : ε₀ ≤ r) (hsmall : skConstAM m C K ^ 2 * ε₀ < 1)
    (hnet : IsNet S L₀ ε₀) (U : SU[n]) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
      (l.length : ℝ) ≤ L₀ * (1 + (4 * m + 1) * (Real.log (1 / ε) /
        Real.log (1 / (skConstAM m C K ^ 2 * ε₀))) ^ skExponentM m) := by
  obtain ⟨k, hkε, hkb⟩ := exists_skDepth (one_le_skConstAM m C K) hε₀ hsmall hε hε1
  obtain ⟨l, hl, hlen, hdist⟩ := hnet.sk_iterateAM hS hC hK hdec hε₀.le hε₀r hsmall.le k U
  refine ⟨l, hl, hdist.trans_lt hkε, ?_⟩
  have hb : (1 : ℝ) ≤ 4 * m + 1 := by have := m.cast_nonneg (α := ℝ); linarith
  have hlen' : (l.length : ℝ) ≤ (4 * m + 1 : ℝ) ^ k * L₀ := by exact_mod_cast hlen
  have := hkb _ hb
  rw [mul_comm (L₀ : ℝ)]
  calc (l.length : ℝ) ≤ (4 * m + 1 : ℝ) ^ k * L₀ := hlen'
    _ ≤ _ := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)

/-- `O(log^{κ_m} (1/ε))` form of `IsNet.solovayKitaevAM`. -/
theorem IsNet.solovayKitaevAM_polylog {S : Set SU[n]} (hS : IsInvClosed S) {m : ℕ}
    {C K r : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hdec : HasApproxCommProducts n m C K r) {L₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀r : ε₀ ≤ r) (hsmall : skConstAM m C K ^ 2 * ε₀ < 1)
    (hnet : IsNet S L₀ ε₀) :
    ∃ K' : ℝ, ∀ (U : SU[n]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        (l.length : ℝ) ≤ K' * Real.log (1 / ε) ^ skExponentM m := by
  have hx₀ : 0 < skConstAM m C K ^ 2 * ε₀ := by
    have := one_le_skConstAM m C K; positivity
  set a := Real.log (1 / (skConstAM m C K ^ 2 * ε₀))
  have ha : 0 < a := Real.log_pos (by rw [lt_one_div (by norm_num) hx₀]; simpa using hsmall)
  refine ⟨L₀ * (1 / Real.log 2 ^ skExponentM m + (4 * m + 1) / a ^ skExponentM m), ?_⟩
  intro U ε hε hε2
  obtain ⟨l, hl, hdist, hlen⟩ := hnet.solovayKitaevAM hS hC hK hdec hε₀ hε₀r hsmall U hε
    (by linarith)
  refine ⟨l, hl, hdist, hlen.trans ?_⟩
  have hℓ2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hε]; linarith)
  have hb : (0 : ℝ) ≤ 4 * m + 1 := by positivity
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_add_mul_div_rpow_le ha hb (skExponentM_nonneg m) hℓ2)
    (Nat.cast_nonneg _)

end Approx

end SolovayKitaev
