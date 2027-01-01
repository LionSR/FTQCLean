/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Random
import FTQCLean.Stabilizer.ProductCodes.HGP.SingleShotFGL

/-!
# Fawzi–Grospellier–Leverrier Theorem 13: conditional form and `δ < 1/16` expansion

This file closes two gaps noted in `docs/coverage/quantum_expander_codes.md` and
`docs/coverage/fidelity_audit.md` for Theorem 13 of Fawzi–Grospellier–Leverrier
(arXiv:1808.03821):

1. **Conditional probability bound**: `SingleShotPerc.exists_residual_localStochastic` and
   `HGPSSF.hgp_residual_localStochastic` bound the joint probability `P[NoFrac ∧ T ⊆ supp rep]`.
   Whenever the failure bound `ε` satisfies `ε < 1`, dividing by `P[NoFrac] ≥ 1 - ε` yields the
   conditional local-stochastic bound `P[T ⊆ supp rep | NoFrac] ≤ (1 - ε)⁻¹ · …`—and in
   particular `≤ 2 · …` whenever `ε ≤ 1/2`, matching the corrected factor of at most `2` in the
   proof of FGL Theorem 13 (`SingleShotPerc.exists_residual_localStochastic_cond`,
   `HGPSSF.hgp_residual_localStochastic_cond`).
2. **Exact FGL constants (`δ < 1/16`, `0 < β < 1 - 16 δ`, Algorithm 2)**: `HGPSSF.FGL.Step`
   (`FTQCLean/Stabilizer/ProductCodes/HGP/SingleShotFGL.lean`) proves Algorithm 2 and Corollary 16
   with `c₀ = 4 / (d_A (1 - 16 δ - β))` under `(γ, δ)`-expansion with `δ < 1/16`. Here we prove
   locality (`FGLRun.restrict`, `terminal_res`), cluster fault-fraction bounds
   (`card_le_of_sep`), cluster covers (`witnessed_of_terminal`, `witnessed_of_noFracCluster`),
   and both the joint and conditional forms of **FGL Theorem 13 directly for Algorithm 2 at
   `δ < 1/16`** (`HGPSSF.FGL.theorem13_of_expansion`, `HGPSSF.FGL.theorem13_of_expansion_cond`).

## Main statements

* `SingleShotPerc.exists_residual_localStochastic_cond`: conditional-probability form of
  `SingleShotPerc.exists_residual_localStochastic`.
* `HGPSSF.hgp_residual_localStochastic_cond`: conditional-probability form of
  `HGPSSF.hgp_residual_localStochastic`.
* `HGPSSF.FGL.theorem13_of_expansion`: FGL Theorem 13 for Algorithm 2 (`HGPSSF.FGL.Step`) under
  `(γ, δ)`-expansion with `δ < 1/16`, `0 < β < 1 - 16 δ`, and `c₀ = 4 / (d_A (1 - 16 δ - β))`.
* `HGPSSF.FGL.theorem13_of_expansion_cond`: conditional-probability form of
  `HGPSSF.FGL.theorem13_of_expansion` (with factor `≤ (1 - ε)⁻¹`, and `≤ 2` when `ε ≤ 1/2`).

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821v1, Section 3.3, Theorem 13, Lemmas 19, 21, 25–26.
-/

open Finset Matrix Relation SingleShot SingleShotPerc
open SimpleGraph (componentOf componentOf_subset self_mem_componentOf isConnectedFinset_componentOf)

/-! ### Part 1: Conditional probability from joint bounds -/

namespace SingleShotPerc

section Conditional

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `w` is a probability distribution on `Finset V` (`IsLocalStochastic w p`) and `¬ E` has
probability at most `ε < 1`, then `E` has probability at least `1 - ε > 0`, and the conditional
probability of any event `B` given `E` is at most `(1 - ε)⁻¹` times the joint probability
`P[E ∧ B]`. -/
theorem cond_prob_le {w : Finset V → ℝ} {p : V → ℝ} (h : IsLocalStochastic w p)
    {E B : Finset V → Prop} [DecidablePred E] [DecidablePred B]
    {ε b : ℝ} (hε : ε < 1) (hfail : ∑ Φ with ¬ E Φ, w Φ ≤ ε)
    (hjoint : ∑ Φ with E Φ ∧ B Φ, w Φ ≤ b) :
    0 < ∑ Φ with E Φ, w Φ ∧
      (∑ Φ with E Φ ∧ B Φ, w Φ) / (∑ Φ with E Φ, w Φ) ≤ (1 - ε)⁻¹ * b := by
  have hsum : (∑ Φ with E Φ, w Φ) + (∑ Φ with ¬ E Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h.sum_eq_one]
  have hEge : 1 - ε ≤ ∑ Φ with E Φ, w Φ := by linarith
  have h1ε : 0 < 1 - ε := sub_pos.2 hε
  have hEpos : 0 < ∑ Φ with E Φ, w Φ := lt_of_lt_of_le h1ε hEge
  refine ⟨hEpos, ?_⟩
  have hnum0 : 0 ≤ ∑ Φ with E Φ ∧ B Φ, w Φ := sum_nonneg fun _ _ => h.nonneg _
  rw [div_eq_inv_mul]
  calc (∑ Φ with E Φ, w Φ)⁻¹ * (∑ Φ with E Φ ∧ B Φ, w Φ)
      ≤ (1 - ε)⁻¹ * (∑ Φ with E Φ ∧ B Φ, w Φ) :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ hEpos h1ε).2 hEge) hnum0
    _ ≤ (1 - ε)⁻¹ * b := mul_le_mul_of_nonneg_left hjoint (inv_nonneg.2 h1ε.le)

/-- When the failure probability bound is at most `1 / 2`, the conditional probability is at most
twice the joint probability (the corrected bound in the proof of FGL Theorem 13). -/
theorem cond_prob_le_two_mul {w : Finset V → ℝ} {p : V → ℝ} (h : IsLocalStochastic w p)
    {E B : Finset V → Prop} [DecidablePred E] [DecidablePred B]
    {b : ℝ} (hfail : ∑ Φ with ¬ E Φ, w Φ ≤ 1 / 2)
    (hjoint : ∑ Φ with E Φ ∧ B Φ, w Φ ≤ b) :
    0 < ∑ Φ with E Φ, w Φ ∧
      (∑ Φ with E Φ ∧ B Φ, w Φ) / (∑ Φ with E Φ, w Φ) ≤ 2 * b := by
  obtain ⟨hpos, hle⟩ := cond_prob_le h (ε := 1 / 2) (by norm_num) hfail hjoint
  refine ⟨hpos, hle.trans_eq ?_⟩
  norm_num

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ}

/-- **Conditional-probability form of `SingleShotPerc.exists_residual_localStochastic`**
(Fawzi–Grospellier–Leverrier, Theorem 13). Whenever the failure bound
`ε = (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)` is at most `1 / 2`, the event `NoFrac`
has probability at least `1 / 2` and the conditional probability `P[T ⊆ supp rep | NoFrac]` is at
most `2 e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e Δ_G q)`. -/
theorem exists_residual_localStochastic_cond [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    {w : Finset (Q ⊕ κ) → ℝ} {p : Q ⊕ κ → ℝ} (h : IsLocalStochastic w p) {q₀ q : ℝ}
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hp₀ : ∀ l, p l ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hhalf : (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀) ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ (20 * K + 1))
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (dec : Finset (Q ⊕ κ) → (κ → F2) × (Q → F2))
    (hdec : ∀ Φ, ReflTransGen (Step HX G K) (HX *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      Terminal HX G K (dec Φ)) :
    0 < ∑ Φ with NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ ∧
    ∃ rep : Finset (Q ⊕ κ) → Q → F2, (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ S) ∧
      ∀ T : Finset Q, T.Nonempty →
        (∑ Φ with NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ) /
          (∑ Φ with NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ) ≤
          2 * (Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q)) := by
  classical
  obtain ⟨hfail, rep, hrepS, hjoint⟩ := exists_residual_localStochastic hS0 hdist hkey hcol ht ht1
    hΔG hΔG1 h hq₀0 hq₀1 hp₀ hr₀ hq0 hq1 hpq hr dec hdec
  have hfail' : ∑ Φ with ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ ≤ 1 / 2 :=
    hfail.trans hhalf
  have hsum : (∑ Φ with NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ) +
      (∑ Φ with ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h.sum_eq_one]
  refine ⟨by linarith, rep, hrepS, fun T hT => ?_⟩
  exact (cond_prob_le_two_mul h hfail' (hjoint T hT)).2

end Conditional

end SingleShotPerc

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- **Conditional-probability form of `HGPSSF.hgp_residual_localStochastic`**
(Fawzi–Grospellier–Leverrier, Theorem 13, for `39/40`-unique-neighbour expansion). -/
theorem hgp_residual_localStochastic_cond {W D t : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (hD : 1 ≤ D) (ht : (11 + 10 * D) * t ≤ W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ} (h : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hp₀ : ∀ l, p l ≤ q₀ ^ (11 * (1 + D)))
    (hr₀ : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀ < 1)
    (hhalf : (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀) ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ 101)
    (hr : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q < 1)
    (dec : Finset (Qb κ ι ⊕ (κ × ι)) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdec : ∀ Φ, ReflTransGen (SingleShot.Step (hgpHX H H) (gen H) 5)
      (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      SingleShot.Terminal (hgpHX H H) (gen H) 5 (dec Φ)) :
    0 < ∑ Φ with NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ, w Φ ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        (∑ Φ with NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ) /
          (∑ Φ with NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ, w Φ) ≤
          2 * (Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
            (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q)) := by
  classical
  obtain ⟨hfail, rep, hrepS, hjoint⟩ := hgp_residual_localStochastic hA hB hcn hrn hD ht ht1 h
    hq₀0 hq₀1 hp₀ hr₀ hq0 hq1 hpq hr dec hdec
  have hfail' : ∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ, w Φ ≤ 1 / 2 :=
    hfail.trans hhalf
  have hsum : (∑ Φ with NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ, w Φ) +
      (∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h.sum_eq_one]
  refine ⟨by linarith, rep, hrepS, fun T hT => ?_⟩
  exact (cond_prob_le_two_mul h hfail' (hjoint T hT)).2

/-! ### Part 2: FGL Theorem 13 for Algorithm 2 at exact `δ < 1/16`, `0 < β < 1 - 16 δ` -/

namespace FGL

variable {cA cB : ℕ} {δ β : ℝ}

/-- Every flip valid for FGL Algorithm 2 is small (`SmallSetFlip.Small (gen H) F`). -/
theorem Valid.small {s : κ × ι → F2} {F : Qb κ ι → F2} (hF : Valid H cA β s F) :
    SmallSetFlip.Small (gen H) F := by
  obtain ⟨a, b, P, Q, hP, hQ, hne, rfl, -, -⟩ := hF
  refine ⟨fun h => ?_, (a, b), flipVec_mem_gen H hP hQ⟩
  have := hammingNorm_flipVec (κ := κ) a b P Q
  rw [h, hammingNorm_zero] at this
  omega

/-- Every flip valid for FGL Algorithm 2 satisfies `cA |F| ≤ 2 |σ_X(F)|`. -/
theorem Valid.mul_hammingNorm_le {s : κ × ι → F2} {F : Qb κ ι → F2} (hF : Valid H cA β s F) :
    cA * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) := by
  obtain ⟨a, b, P, Q, -, -, -, rfl, h1, -⟩ := hF
  rwa [hammingNorm_flipVec]

/-- Overlap characterization of the syndrome-drop condition in `Valid`. -/
theorem valid_iff_ov {s : κ × ι → F2} {F : Qb κ ι → F2} :
    Valid H cA β s F ↔
      ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧ F = flipVec a b P Q ∧
        cA * (#P + #Q) ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) ∧
        (1 + β) * hammingNorm (hgpHX H H *ᵥ F) ≤ 2 * ov s (hgpHX H H *ᵥ F) := by
  unfold Valid
  refine exists_congr fun a => exists_congr fun b => exists_congr fun P => exists_congr fun Q =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
  have hid := hammingNorm_add_add_two_mul_ov s (hgpHX H H *ᵥ F)
  have hid' : (hammingNorm (s + hgpHX H H *ᵥ F) : ℝ) + 2 * ov s (hgpHX H H *ᵥ F) =
      hammingNorm s + hammingNorm (hgpHX H H *ᵥ F) := by exact_mod_cast hid
  constructor <;> intro h <;> linarith

/-- Restricting the syndrome to `N` preserves validity of flips whose syndrome lies in `N`. -/
theorem valid_res_iff {N : Finset (κ × ι)} {s : κ × ι → F2} {F : Qb κ ι → F2}
    (hFN : ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → k ∈ N) :
    Valid H cA β (F2.restrict N s) F ↔ Valid H cA β s F := by
  rw [valid_iff_ov, valid_iff_ov, ov_res_eq s hFN]

/-- Restricting the syndrome cannot make an invalid flip valid (`ov(F2.restrict N s, t) ≤ ov(s,
t)`). -/
theorem valid_of_valid_res {N : Finset (κ × ι)} {s : κ × ι → F2} {F : Qb κ ι → F2}
    (hF : Valid H cA β (F2.restrict N s) F) : Valid H cA β s F := by
  rw [valid_iff_ov] at hF ⊢
  obtain ⟨a, b, P, Q, hP, hQ, hne, hFeq, h1, h2⟩ := hF
  have hov : (ov (F2.restrict N s) (hgpHX H H *ᵥ F) : ℝ) ≤ ov s (hgpHX H H *ᵥ F) := by
    exact_mod_cast ov_res_le N s (hgpHX H H *ᵥ F)
  exact ⟨a, b, P, Q, hP, hQ, hne, hFeq, h1, by linarith⟩

/-- A stopped state of FGL Algorithm 2 stays stopped on any restriction of the observed syndrome
(FGL, Lemma 19). -/
theorem terminal_res {N : Finset (κ × ι)} {st : (κ × ι → F2) × (Qb κ ι → F2)}
    (h : Terminal H cA β st) (C : Qb κ ι → F2) : Terminal H cA β (F2.restrict N st.1, C) :=
  fun F hF => h F (valid_of_valid_res hF)

variable (H cA β) in
/-- A list of flips forming a run of FGL Algorithm 2 from syndrome `s`. -/
inductive FGLRun : (κ × ι → F2) → List (Qb κ ι → F2) → Prop
  | nil (s : κ × ι → F2) : FGLRun s []
  | cons {s : κ × ι → F2} {F : Qb κ ι → F2} {L : List (Qb κ ι → F2)}
      (hF : Valid H cA β s F) (hL : FGLRun (s + hgpHX H H *ᵥ F) L) : FGLRun s (F :: L)

theorem FGLRun.small {s : κ × ι → F2} {L : List (Qb κ ι → F2)} (h : FGLRun H cA β s L) :
    ∀ F ∈ L, SmallSetFlip.Small (gen H) F := by
  induction h with
  | nil => intro _ h; cases h
  | cons hF _ ih =>
    intro F' h'
    rcases List.mem_cons.1 h' with rfl | h'
    · exact hF.small
    · exact ih F' h'

theorem exists_fglRun_of_reflTransGen {s₀ : κ × ι → F2} {C₀ : Qb κ ι → F2}
    {st : (κ × ι → F2) × (Qb κ ι → F2)}
    (h : ReflTransGen (Step H cA β) (s₀, C₀) st) :
    ∃ L : List (Qb κ ι → F2), FGLRun H cA β s₀ L ∧ st = (s₀ + hgpHX H H *ᵥ L.sum, C₀ + L.sum) := by
  have aux : ∀ p q, ReflTransGen (Step H cA β) p q →
      ∃ L : List (Qb κ ι → F2), FGLRun H cA β p.1 L ∧
        q = (p.1 + hgpHX H H *ᵥ L.sum, p.2 + L.sum) := by
    intro p q hpq
    induction hpq using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], .nil _, by simp⟩
    | head hstep _ ih =>
      cases hstep with
      | flip s C F hF =>
        obtain ⟨L, hL, hq⟩ := ih
        refine ⟨F :: L, .cons hF hL, ?_⟩
        rw [hq, List.sum_cons, mulVec_add]
        simp only [Prod.mk.injEq]
        exact ⟨by abel, by abel⟩
  exact aux (s₀, C₀) st h

/-- **Locality of runs of FGL Algorithm 2** (FGL, Lemma 19). -/
theorem FGLRun.restrict {N : Finset (κ × ι)} (P : (Qb κ ι → F2) → Prop) [DecidablePred P]
    {s : κ × ι → F2} {L : List (Qb κ ι → F2)} (h : FGLRun H cA β s L)
    (hP : ∀ F ∈ L, P F → ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → k ∈ N)
    (hnP : ∀ F ∈ L, ¬ P F → ∀ k ∈ N, (hgpHX H H *ᵥ F) k = 0) :
    FGLRun H cA β (F2.restrict N s) (L.filter P) := by
  induction h with
  | nil s => exact .nil _
  | @cons s F L hF _ ih =>
    have hP' := fun F' h' => hP F' (List.mem_cons_of_mem _ h')
    have hnP' := fun F' h' => hnP F' (List.mem_cons_of_mem _ h')
    by_cases hPF : P F
    · rw [List.filter_cons_of_pos (by simp [hPF])]
      have hFN := hP F List.mem_cons_self hPF
      have hres : F2.restrict N (s + hgpHX H H *ᵥ F) = F2.restrict N s + hgpHX H H *ᵥ F := by
        rw [res_add, res_eq_self hFN]
      exact .cons ((valid_res_iff hFN).2 hF) (hres ▸ ih hP' hnP')
    · rw [List.filter_cons_of_neg (by simp [hPF])]
      have hres : F2.restrict N (s + hgpHX H H *ᵥ F) = F2.restrict N s := by
        rw [res_add, res_eq_zero (hnP F List.mem_cons_self hPF), add_zero]
      exact hres ▸ ih hP' hnP'

/-- **Total flip weight along a run of FGL Algorithm 2**:
`cA β ∑_{F ∈ L} |F| ≤ 2 |s₀|`. -/
theorem FGLRun.sum_le (hβ0 : 0 < β) {s : κ × ι → F2} {L : List (Qb κ ι → F2)}
    (h : FGLRun H cA β s L) :
    ((cA : ℝ) * β) * ((L.map hammingNorm).sum : ℕ) ≤ 2 * (hammingNorm s : ℝ) := by
  induction h with
  | nil s => simp
  | @cons s F L hF _ ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have h1 : (cA : ℝ) * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) := by
      exact_mod_cast hF.mul_hammingNorm_le
    obtain ⟨_, _, _, _, _, _, _, _, _, hdrop⟩ := hF
    have h2 : ((cA : ℝ) * β) * hammingNorm F ≤
        2 * ((hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ F)) := by
      calc ((cA : ℝ) * β) * hammingNorm F
          = β * ((cA : ℝ) * hammingNorm F) := by ring
        _ ≤ β * (2 * hammingNorm (hgpHX H H *ᵥ F)) := mul_le_mul_of_nonneg_left h1 hβ0.le
        _ = 2 * (β * hammingNorm (hgpHX H H *ᵥ F)) := by ring
        _ ≤ 2 * ((hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ F)) :=
            mul_le_mul_of_nonneg_left hdrop (by norm_num)
    linarith

/-- Integer flip-weight multiplier `M_flip = ⌈2 / (cA β)⌉`. -/
noncomputable def mFlip (cA : ℕ) (β : ℝ) : ℕ := Nat.ceil (2 / ((cA : ℝ) * β))

theorem FGLRun.sum_le_mFlip (hcA : 0 < cA) (hβ0 : 0 < β) {s : κ × ι → F2}
    {L : List (Qb κ ι → F2)} (h : FGLRun H cA β s L) :
    (L.map hammingNorm).sum ≤ mFlip cA β * hammingNorm s := by
  have hcA' : (0 : ℝ) < cA := by exact_mod_cast hcA
  have hden : 0 < (cA : ℝ) * β := mul_pos hcA' hβ0
  have h1 := h.sum_le hβ0
  have h2 : (((L.map hammingNorm).sum : ℕ) : ℝ) ≤ (2 / ((cA : ℝ) * β)) * hammingNorm s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  have h3 : 2 / ((cA : ℝ) * β) ≤ (mFlip cA β : ℝ) := Nat.le_ceil _
  have h4 : (((L.map hammingNorm).sum : ℕ) : ℝ) ≤ (mFlip cA β : ℝ) * hammingNorm s :=
    h2.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
  exact_mod_cast h4

/-- Restricted run on a separated cluster `Y` of `supp Φ L`. -/
theorem fglRun_res {Φ Y : Finset (Qb κ ι ⊕ (κ × ι))} {L : List (Qb κ ι → F2)}
    (hY : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) Y)
    (hrun : FGLRun H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ) L) :
    FGLRun H cA β (hgpHX H H *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC Φ))
      (L.filter (PY Y)) := by
  have h0 : F2.restrict (nbhd (hgpHX H H) Y) (hgpHX H H *ᵥ errQ Φ + errC Φ) =
      hgpHX H H *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC Φ) := by
    conv_lhs => rw [← res_add_res_compl Y.toLeft (errQ Φ)]
    rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hY), add_zero,
      res_nbhd_errC hY]
  have := hrun.restrict (PY Y) (hP hY hrun.small) (hnP hY)
  rwa [h0] at this

/-- **Every cluster of a run of FGL Algorithm 2 contains a constant fraction of faults**
(FGL, Lemma 21 / Proposition 22): `#Y ≤ (1 + mFlip cA β * cB) * #(Y ∩ Φ)` when `1 ≤ cB`. -/
theorem card_le_of_sep (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ cB) (hrn : ∀ i, #(rn H i) ≤ cB)
    (hcA : 0 < cA) (hcB : 1 ≤ cB) (hβ0 : 0 < β)
    {Φ Y : Finset (Qb κ ι ⊕ (κ × ι))} {L : List (Qb κ ι → F2)}
    (hY : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) Y)
    (hrun : FGLRun H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ) L) :
    #Y ≤ (1 + mFlip cA β * cB) * #(Y ∩ Φ) := by
  have hsum := (fglRun_res hY hrun).sum_le_mFlip hcA hβ0
  set a := #(Y ∩ Φ).toLeft
  set b := #(Y ∩ Φ).toRight
  have hcol := card_nbr_hgpHX_le hcn hrn
  have hs : hammingNorm (hgpHX H H *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC
    Φ)) ≤
      cB * a + b := by
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ (hammingNorm_res_errC Y).le)
    exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans
      (Nat.mul_le_mul_left cB (hammingNorm_res_errQ Y).le)
  have hR : #Y.toLeft ≤ a + ((L.filter (PY Y)).map hammingNorm).sum := by
    have : Y.toLeft ⊆ (Y ∩ Φ).toLeft ∪ flips (L.filter (PY Y)) := by
      intro q hq
      rw [mem_toLeft] at hq
      rcases inl_mem_supp.1 (hY.1 hq) with h | ⟨F, hFL, hFq⟩
      · exact mem_union_left _ (mem_toLeft.2 (mem_inter.2 ⟨hq, h⟩))
      · refine mem_union_right _ ?_
        simp only [flips, mem_filter, mem_univ, true_and, List.mem_filter]
        exact ⟨F, ⟨hFL, by simpa using ⟨q, mem_toLeft.2 hq, hFq⟩⟩, hFq⟩
    exact (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_flips_le _) _))
  have hT : #Y.toRight = b := by
    congr 1
    ext k
    simp only [mem_toRight, toRight_inter, mem_inter]
    exact ⟨fun h => ⟨h, inr_mem_supp.1 (hY.1 h)⟩, fun h => h.1⟩
  have hab : #(Y ∩ Φ) = a + b := card_toLeft_add_card_toRight.symm
  have hY' : #Y = #Y.toLeft + #Y.toRight := card_toLeft_add_card_toRight.symm
  have hmb : mFlip cA β * b ≤ mFlip cA β * cB * b := by
    calc mFlip cA β * b = mFlip cA β * (1 * b) := by ring
      _ ≤ mFlip cA β * (cB * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcB)
      _ = mFlip cA β * cB * b := by ring
  have h3 : #Y.toLeft ≤ a + mFlip cA β * (cB * a + b) :=
    hR.trans (Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_left _ hs)) _)
  rw [hab, hY', hT]
  nlinarith

/-- Integer ceiling `C₀ = ⌈4 / (cA * (1 - 16 δ - β))⌉` of FGL's residual constant `c₀`. -/
noncomputable def cZero (cA : ℕ) (δ β : ℝ) : ℕ := Nat.ceil (4 / ((cA : ℝ) * (1 - 16 * δ - β)))

/-- **Cluster witnesses for FGL Algorithm 2** (FGL, Lemma 25) using `HGPSSF.FGL.corollary16`
directly at `δ < 1/16` and `0 < β < 1 - 16 δ`. -/
theorem witnessed_of_terminal {W : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b,
    #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) {Φ C : Finset (Qb κ ι ⊕ (κ × ι))} {x : Qb κ ι → F2}
    (hred : Red (stab H) x) (hsize : cB * hammingNorm x < cA * W)
    (hterm : Terminal H cA β (hgpHX H H *ᵥ x + F2.restrict C.toRight (errC Φ), 0)) :
    Witnessed (hgpHX H H) (gen H) (cZero cA δ β + 1) Φ C x := by
  classical
  intro T hT
  set Γ := clusterGraph (hgpHX H H) (gen H)
  set X : Finset (Qb κ ι ⊕ (κ × ι)) := qfs x with hXdef
  have hXs : supp X [] = X := supp_qfs x
  have hx : errQ X = x := errQ_qfs x
  have hTX : ∀ t ∈ T, (.inl t : Qb κ ι ⊕ (κ × ι)) ∈ X := fun t ht => by
    simp [hXdef, qfs, hT t ht]
  have hXr : ∀ k, (.inr k : Qb κ ι ⊕ (κ × ι)) ∉ X := fun k => by simp [hXdef, qfs]
  set A := X.filter fun v => ∃ t ∈ T, v ∈ componentOf Γ X (.inl t) with hAdef
  have hAX : A ⊆ X := filter_subset _ _
  have hsep : Sep Γ (supp X []) A := by
    rw [hXs]
    refine ⟨hAX, fun u hu v hv hvA hadj => hvA ?_⟩
    obtain ⟨-, t, ht, hut⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨hv, t, ht, (sep_componentOf X (.inl t)).mem hut hv hadj⟩
  set N := nbhd (hgpHX H H) A
  set Ry : Finset (Qb κ ι ⊕ (κ × ι)) := (∅ : Finset (Qb κ ι)).disjSum (N ∩ C.toRight)
  set B := Ry ∩ Φ
  have heR' := heR (HX := hgpHX H H) (Φ := X) (Y := A)
  have heRc' := heRc hsep
  rw [hx] at heR' heRc'
  have h0 : F2.restrict N (hgpHX H H *ᵥ x + F2.restrict C.toRight (errC Φ)) =
      hgpHX H H *ᵥ F2.restrict A.toLeft x + F2.restrict Ry.toRight (errC Φ) := by
    have hsplit : hgpHX H H *ᵥ x =
        hgpHX H H *ᵥ F2.restrict A.toLeft x + hgpHX H H *ᵥ F2.restrict A.toLeftᶜ x := by
      rw [← mulVec_add, res_add_res_compl]
    rw [res_add, hsplit, res_add, res_eq_self heR', res_eq_zero heRc', add_zero, res_res_toRight]
  have hterm' : Terminal H cA β (hgpHX H H *ᵥ F2.restrict A.toLeft x + F2.restrict Ry.toRight (errC
    Φ), 0) := by
    rw [← h0]
    exact terminal_res hterm 0
  have hsizeA : cB * hammingNorm (F2.restrict A.toLeft x) < cA * W :=
    lt_of_le_of_lt (Nat.mul_le_mul_left cB (hammingNorm_res_le _ _)) hsize
  have hcor := corollary16 hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB (red_res hred _) hsizeA
    (F2.restrict Ry.toRight (errC Φ)) fun a b P Q hP hQ hne hF => by
      by_contra hlt
      push Not at hlt
      exact hterm' _ ⟨a, b, P, Q, hP, hQ, hne, rfl, hF, hlt⟩
  have hov : ov (F2.restrict Ry.toRight (errC Φ)) (hgpHX H H *ᵥ F2.restrict A.toLeft x) ≤
      hammingNorm (F2.restrict Ry.toRight (errC Φ)) := by
    unfold ov hammingNorm
    exact card_le_card fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact hk.1
  have hAr : A.toRight = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => hXr k (hAX (mem_toRight.1 hk))
  have hcardA : hammingNorm (F2.restrict A.toLeft x) = #A := by
    have h1 := hammingNorm_res_errQ (Φ := X) A
    rw [hx] at h1
    rw [h1, inter_eq_left.2 hAX, ← card_toLeft_add_card_toRight (u := A), hAr, card_empty, add_zero]
  have hcardB : hammingNorm (F2.restrict Ry.toRight (errC Φ)) = #B.toRight := hammingNorm_res_errC
    Ry
  have hPr : (A ∪ B).toRight = B.toRight := by rw [toRight_union, hAr, empty_union]
  have hBl : B.toLeft = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have := (mem_inter.1 (mem_toLeft.1 hq)).1
    simp [Ry] at this
  have hcardB' : #B = #B.toRight := by
    rw [← card_toLeft_add_card_toRight (u := B), hBl, card_empty, zero_add]
  have hAle : #A ≤ cZero cA δ β * #B.toRight := by
    have hcoef : 4 / ((cA : ℝ) * (1 - 16 * δ - β)) ≤ (cZero cA δ β : ℝ) := Nat.le_ceil _
    have hcpos : 0 ≤ 4 / ((cA : ℝ) * (1 - 16 * δ - β)) := by
      have : (0 : ℝ) < cA := by exact_mod_cast hcA
      have : 0 < 1 - 16 * δ - β := by linarith
      positivity
    have hRle : (#A : ℝ) ≤ (cZero cA δ β : ℝ) * #B.toRight := by
      rw [← hcardA, ← hcardB]
      calc (hammingNorm (F2.restrict A.toLeft x) : ℝ)
          ≤ 4 / ((cA : ℝ) * (1 - 16 * δ - β)) *
              ov (F2.restrict Ry.toRight (errC Φ)) (hgpHX H H *ᵥ F2.restrict A.toLeft x) := hcor
        _ ≤ 4 / ((cA : ℝ) * (1 - 16 * δ - β)) * hammingNorm (F2.restrict Ry.toRight (errC Φ)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hov) hcpos
        _ ≤ (cZero cA δ β : ℝ) * hammingNorm (F2.restrict Ry.toRight (errC Φ)) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    exact_mod_cast hRle
  have hTP : ∀ t ∈ T, (.inl t : Qb κ ι ⊕ (κ × ι)) ∈ A ∪ B := fun t ht =>
    mem_union_left _ (mem_filter.2 ⟨hTX t ht, t, ht, self_mem_componentOf (hTX t ht)⟩)
  have hreachA : ∀ v (hv : v ∈ A ∪ B), v ∈ A → ∃ t, ∃ ht : t ∈ T,
      (Γ.induce ((A ∪ B : Finset (Qb κ ι ⊕ (κ × ι))) : Set (Qb κ ι ⊕ (κ × ι)))).Reachable
        ⟨.inl t, hTP t ht⟩ ⟨v, hv⟩ := by
    intro v hv hvA
    obtain ⟨-, t, ht, hvt⟩ := mem_filter.1 hvA
    have hcomp : componentOf Γ X (.inl t) ⊆ A ∪ B := fun u hu =>
      mem_union_left _ (mem_filter.2 ⟨componentOf_subset Γ X _ hu, t, ht, hu⟩)
    have hconn := isConnectedFinset_componentOf (G := Γ) (hTX t ht)
    exact ⟨t, ht, SimpleGraph.Reachable.induce_mono (coe_subset.2 hcomp)
      (hconn.preconnected ⟨.inl t, self_mem_componentOf (hTX t ht)⟩ ⟨v, hvt⟩)⟩
  refine ⟨A ∪ B, ⟨fun v hv => ?_, fun v hv => ?_⟩, ?_, ?_⟩
  · rcases v with t | k
    · exact hTP t (inl_mem_disjSum.1 hv)
    · simp at hv
  · by_cases hvA : v ∈ A
    · obtain ⟨t, ht, hr⟩ := hreachA v hv hvA
      exact ⟨.inl t, inl_mem_disjSum.2 ht, hr⟩
    · have hvB : v ∈ B := (mem_union.1 hv).resolve_left hvA
      have hvRy := (mem_inter.1 hvB).1
      rcases v with q | k
      · simp [Ry] at hvRy
      · have hkN : k ∈ N := (mem_inter.1 (inr_mem_disjSum.1 hvRy)).1
        rcases mem_nbhd.1 hkN with hk | ⟨q, hqA, hkq⟩
        · exact absurd (hAX hk) (hXr k)
        · obtain ⟨t, ht, hr⟩ := hreachA (.inl q) (mem_union_left _ hqA) hqA
          have hadj :
              (Γ.induce ((A ∪ B : Finset (Qb κ ι ⊕ (κ × ι))) : Set (Qb κ ι ⊕ (κ × ι)))).Adj
                ⟨.inl q, mem_union_left _ hqA⟩ ⟨.inr k, hv⟩ := adj_inl_inr (G := gen H) hkq
          exact ⟨.inl t, inl_mem_disjSum.2 ht, hr.trans hadj.reachable⟩
  · rw [hPr]
    intro k hk
    rw [mem_toRight, mem_inter] at hk
    have h1 := mem_inter.1 (inr_mem_disjSum.1 hk.1)
    exact mem_inter.2 ⟨h1.2, mem_toRight.2 hk.2⟩
  · rw [hPr]
    have := card_union_le A B
    nlinarith

/-- Induction over connected components for `FGLRun`. -/
theorem exists_mem_of_components_fgl {Φ : Finset (Qb κ ι ⊕ (κ × ι))}
    {L : List (Qb κ ι → F2)} {s : κ × ι → F2}
    {R : Finset (Qb κ ι ⊕ (κ × ι)) → (Qb κ ι → F2) → Prop}
    (hrun : FGLRun H cA β s L) (h0 : R ∅ 0)
    (hadd : ∀ A B x y, Disjoint A B → R A x → R B y → R (A ∪ B) (x + y))
    (hcomp : ∀ v ∈ supp Φ L, ∃ y ∈ stab H,
      R (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v)
        (F2.restrict (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v).toLeft (errQ Φ) +
          (L.filter (PY (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v))).sum + y))
    (Y : Finset (Qb κ ι ⊕ (κ × ι)))
    (hY : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) Y) :
    ∃ y ∈ stab H, R Y (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  rcases Y.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · refine ⟨0, (stab H).zero_mem, ?_⟩
    have h1 : F2.restrict (∅ : Finset (Qb κ ι ⊕ (κ × ι))).toLeft (errQ Φ) = 0 := res_eq_zero (by
      simp)
    have h2 : L.filter (PY (∅ : Finset (Qb κ ι ⊕ (κ × ι)))) = [] :=
      List.filter_eq_nil_iff.2 fun F _ => by simp [PY]
    rw [h1, h2]
    simpa using h0
  set C := componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v
  have hCY : C ⊆ Y := hY.componentOf_subset hv
  have hC : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) C := sep_componentOf _ _
  have hvC : v ∈ C := self_mem_componentOf (hY.1 hv)
  have hY' := hY.sdiff hC
  obtain ⟨y₁, hy₁, h₁⟩ := hcomp v (hY.1 hv)
  obtain ⟨y₂, hy₂, h₂⟩ := ih (Y \ C) (sdiff_ssubset hCY ⟨v, hvC⟩) hY'
  have hdisj : Disjoint C (Y \ C) := disjoint_sdiff
  have hYeq : Y = C ∪ (Y \ C) := (union_sdiff_of_subset hCY).symm
  have hL : Disjoint C.toLeft (Y \ C).toLeft := by
    rw [Finset.disjoint_left]; intro q h1 h2
    exact Finset.disjoint_left.1 hdisj (mem_toLeft.1 h1) (mem_toLeft.1 h2)
  have hYL : Y.toLeft = C.toLeft ∪ (Y \ C).toLeft := by rw [← toLeft_union, ← hYeq]
  have hsplit : (L.filter (PY Y)).sum = (L.filter (PY C)).sum + (L.filter (PY (Y \ C))).sum := by
    refine sum_filter_split L _ _ _ (fun F _ => ?_) (fun F hFL => ?_)
    · simp only [PY, hYL, mem_union]
      constructor
      · rintro ⟨q, hq | hq, hFq⟩
        · exact Or.inl ⟨q, hq, hFq⟩
        · exact Or.inr ⟨q, hq, hFq⟩
      · rintro (⟨q, hq, hFq⟩ | ⟨q, hq, hFq⟩)
        · exact ⟨q, Or.inl hq, hFq⟩
        · exact ⟨q, Or.inr hq, hFq⟩
    · rintro ⟨⟨q, hq, hFq⟩, ⟨q', hq', hFq'⟩⟩
      have := mem_of_flip hC hFL (hrun.small F hFL) (mem_toLeft.1 hq) hFq hFq'
      exact Finset.disjoint_left.1 hdisj this (mem_toLeft.1 hq')
  refine ⟨y₁ + y₂, (stab H).add_mem hy₁ hy₂, ?_⟩
  have heq : F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (y₁ + y₂) =
      (F2.restrict C.toLeft (errQ Φ) + (L.filter (PY C)).sum + y₁) +
        (F2.restrict (Y \ C).toLeft (errQ Φ) + (L.filter (PY (Y \ C))).sum + y₂) := by
    rw [hsplit, hYL, res_union hL]
    abel
  rw [heq]
  have := hadd _ _ _ _ hdisj h₁ h₂
  rwa [← hYeq] at this

/-- **Witnesses for the whole residual of FGL Algorithm 2** (FGL, Lemma 26) at `δ < 1/16`. -/
theorem witnessed_of_noFracCluster {W t : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β)
    (hβ : β < 1 - 16 * δ) (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W)
    {Φ : Finset (Qb κ ι ⊕ (κ × ι))}
    (hΦ : NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ)
    (st : ((κ × ι) → F2) × (Qb κ ι → F2))
    (hrun : ReflTransGen (Step H cA β) (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) st)
    (hterm : Terminal H cA β st) :
    ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι), (∀ q ∈ T, (errQ Φ + st.2 + y) q ≠ 0) →
      SingleShotPerc.Good (hgpHX H H) (gen H) (cZero cA δ β + 1) Φ T := by
  have hcB1 : 1 ≤ cB := by omega
  have hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ cB := fun j => (hdegA j).le.trans hcAB
  have hrn : ∀ i, #(rn H i) ≤ cB := fun i => (hdegB i).le
  have hcol := card_nbr_hgpHX_le hcn hrn
  obtain ⟨L, hL, rfl⟩ := exists_fglRun_of_reflTransGen hrun
  have hterm' : Terminal H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ + hgpHX H H *ᵥ L.sum, 0) :=
    fun F hF => hterm F hF
  have hcomp : ∀ v ∈ supp Φ L,
      ∃ y ∈ stab H, Witnessed (hgpHX H H) (gen H) (cZero cA δ β + 1) Φ
        (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v)
        (F2.restrict (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v).toLeft (errQ Φ) +
          (L.filter (PY (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v))).sum +
          y) := by
    intro v hv
    set Y := componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v
    have hY : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) Y := sep_componentOf _ _
    have hle := card_le_of_sep hcn hrn hcA hcB1 hβ0 hY hL
    have hlt : #Y < t := by
      by_contra h
      push Not at h
      have := hΦ Y h (isConnectedFinset_componentOf hv)
      omega
    set e := F2.restrict Y.toLeft (errQ Φ)
    set D := F2.restrict Y.toRight (errC Φ)
    set C := (L.filter (PY Y)).sum
    obtain ⟨y, hy, hred, hyle⟩ := exists_red (stab H) (e + C)
    have hrunY := fglRun_res hY hL
    have hsumY := hrunY.sum_le_mFlip hcA hβ0
    have ha := hammingNorm_res_errQ (Φ := Φ) Y
    have hb := hammingNorm_res_errC (Φ := Φ) Y
    have hab : #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight ≤ #Y :=
      card_toLeft_add_card_toRight.trans_le (card_le_card inter_subset_left)
    have hs : hammingNorm (hgpHX H H *ᵥ e + D) ≤ cB * #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight := by
      refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ hb.le)
      exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans (Nat.mul_le_mul_left cB ha.le)
    have hCle : hammingNorm C ≤ ((L.filter (PY Y)).map hammingNorm).sum := by
      have aux : ∀ M : List (Qb κ ι → F2), hammingNorm M.sum ≤ (M.map hammingNorm).sum := by
        intro M
        induction M with
        | nil => simp
        | cons F M ih =>
          rw [List.sum_cons, List.map_cons, List.sum_cons]
          exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
      exact aux _
    have hmb : mFlip cA β * #(Y ∩ Φ).toRight ≤ mFlip cA β * cB * #(Y ∩ Φ).toRight := by
      calc mFlip cA β * #(Y ∩ Φ).toRight = mFlip cA β * (1 * #(Y ∩ Φ).toRight) := by ring
        _ ≤ mFlip cA β * (cB * #(Y ∩ Φ).toRight) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcB1)
        _ = mFlip cA β * cB * #(Y ∩ Φ).toRight := by ring
    have heC : hammingNorm (e + C) ≤ (1 + mFlip cA β * cB) * #Y := by
      have h1 := hammingNorm_add_le e C
      have h2 := hCle.trans (hsumY.trans (Nat.mul_le_mul_left _ hs))
      have ha' : hammingNorm e = #(Y ∩ Φ).toLeft := ha
      have hhab : (1 + mFlip cA β * cB) * (#(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight) ≤
          (1 + mFlip cA β * cB) * #Y := Nat.mul_le_mul_left _ hab
      have hexp :
          (1 + mFlip cA β * cB) * (#(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight) =
            #(Y ∩ Φ).toLeft + mFlip cA β * (cB * #(Y ∩ Φ).toLeft) +
              #(Y ∩ Φ).toRight + mFlip cA β * cB * #(Y ∩ Φ).toRight := by ring
      have h2' : hammingNorm C ≤
          mFlip cA β * (cB * #(Y ∩ Φ).toLeft) + mFlip cA β * #(Y ∩ Φ).toRight := by
        simpa [mul_add] using h2
      omega
    have hsize : cB * hammingNorm (e + C + y) < cA * W := by
      have h1 : hammingNorm (e + C + y) ≤ (1 + mFlip cA β * cB) * #Y := hyle.trans heC
      have h2 : cB * hammingNorm (e + C + y) ≤ cB * (1 + mFlip cA β * cB) * #Y := by
        calc cB * hammingNorm (e + C + y) ≤ cB * ((1 + mFlip cA β * cB) * #Y) :=
              Nat.mul_le_mul_left _ h1
          _ = cB * (1 + mFlip cA β * cB) * #Y := by ring
      have hpos : 0 < cB * (1 + mFlip cA β * cB) := Nat.mul_pos hcB1 (by omega)
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hpos) ht)
    have h0 : F2.restrict (nbhd (hgpHX H H) Y) (hgpHX H H *ᵥ errQ Φ + errC Φ) = hgpHX H H *ᵥ e + D
      := by
      conv_lhs => rw [← res_add_res_compl Y.toLeft (errQ Φ)]
      rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hY), add_zero,
        res_nbhd_errC hY]
    have hfin := res_add_mulVec_sum (PY Y) (hgpHX H H *ᵥ errQ Φ + errC Φ) L
      (hP hY hL.small) (hnP hY)
    rw [h0] at hfin
    have hσ : hgpHX H H *ᵥ (e + C + y) + D = hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ C := by
      rw [mulVec_add, mulVec_add, hgpHX_mulVec_of_mem_stab hy, add_zero]
      abel
    have htermY : Terminal H cA β (hgpHX H H *ᵥ (e + C + y) + D, 0) := by
      rw [hσ, ← hfin]
      exact terminal_res hterm' 0
    exact ⟨y, hy, witnessed_of_terminal hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hred hsize htermY⟩
  obtain ⟨y, hy, hw⟩ := exists_mem_of_components_fgl (R := fun Y x =>
      Witnessed (hgpHX H H) (gen H) (cZero cA δ β + 1) Φ Y x) hL (witnessed_zero Φ ∅)
    (fun A B x y hAB hx hy => hx.add hy hAB) hcomp (supp Φ L) (sep_self _)
  have h1 : F2.restrict (supp Φ L).toLeft (errQ Φ) = errQ Φ :=
    res_eq_self fun q hq => mem_toLeft.2 ((subset_supp Φ L) (errQ_ne_zero.1 hq))
  have h3 : L.filter (PY (supp Φ L)) = L := by
    refine List.filter_eq_self.2 fun F hFL => ?_
    obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
      by_contra h
      push Not at h
      exact (hL.small F hFL).1 (funext h)
    simpa using ⟨q, mem_toLeft.2 (inl_mem_supp.2 (Or.inr ⟨F, hFL, hq⟩)), hq⟩
  rw [h1, h3] at hw
  refine ⟨y, hy, fun T hT => ?_⟩
  obtain ⟨P, hc, hr, hn⟩ := hw T fun q hq => by simpa using hT q hq
  exact ⟨P, hc, fun k hk => (mem_inter.1 (hr hk)).2, hn⟩

/-- **Theorem 13 of Fawzi–Grospellier–Leverrier for Algorithm 2 at `δ < 1/16`** (joint form).
Under `(γ, δ)`-expansion of `H` and `Hᵀ` below `W` with bit degree `cA`, check degree `cB`
(`0 < cA ≤ cB`), `0 ≤ δ`, and `0 < β < 1 - 16 δ`, let `M = 1 + ⌈2 / (cA β)⌉ cB`,
`C₀ = ⌈4 / (cA (1 - 16 δ - β))⌉`, and `Δ_G = 4 cB² + 3 cB`. For any local stochastic fault
distribution with all rates `≤ q₀^M` and syndrome-error rates `≤ q^{C₀ + 1}` (`2 e Δ_G q₀ < 1`,
`2 e Δ_G q < 1`), and any choice `dec` of stopped runs of Algorithm 2 (`HGPSSF.FGL.Step H cA β`):

* the event `NoFrac M t` fails with probability at most
  `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`;
* there is a representative `rep` of the residual (up to `stab H`) such that for every nonempty
  set `T` of qubits, `P[NoFrac M t ∧ T ⊆ supp rep] ≤ e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e Δ_G q)`. -/
theorem theorem13_of_expansion {W t : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β)
    (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ} (h : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB))
    (hr₀ : 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
      q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ (cZero cA δ β + 1))
    (hr : 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
      q < 1)
    (dec : Finset (Qb κ ι ⊕ (κ × ι)) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdec : ∀ Φ, ReflTransGen (Step H cA β) (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      Terminal H cA β (dec Φ)) :
    (∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
          q₀)) ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        ∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0,
            w Φ ≤
          Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
            (1 - 2 * Real.exp 1 *
              ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q) := by
  classical
  have hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ cB := fun j => (hdegA j).le.trans hcAB
  have hrn : ∀ i, #(rn H i) ≤ cB := fun i => (hdegB i).le
  have hG1 : 1 ≤ cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) := by omega
  have hΔG := card_neighborFinset_hgp_le hcn hrn
  refine ⟨prob_not_noFrac_le (by omega) hΔG hG1 ht1 (h.mono hp₀) hq₀0 hq₀1 hr₀, ?_⟩
  have hA := uniqAδ_of_expansion hdegA hexpA
  have hB := uniqBδ_of_uniqAδ_transpose (uniqAδ_of_expansion (H := Hᵀ) hdegB hexpB)
  have hW : ∀ Φ, NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ →
      ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι), (∀ x ∈ T, (errQ Φ + (dec Φ).2 + y) x ≠ 0) →
        SingleShotPerc.Good (hgpHX H H) (gen H) (cZero cA δ β + 1) Φ T :=
    fun Φ hΦ => FGL.witnessed_of_noFracCluster hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB ht hΦ
      (dec Φ) (hdec Φ).1 (hdec Φ).2
  choose! y hyS hyW using hW
  set y' : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2 :=
    fun Φ => if NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ then y Φ else 0
  refine ⟨fun Φ => errQ Φ + (dec Φ).2 + y' Φ, fun Φ => ?_, fun T hT => ?_⟩
  · have : errQ Φ + (dec Φ).2 + y' Φ + (errQ Φ + (dec Φ).2) = y' Φ := by
      rw [add_comm (errQ Φ + (dec Φ).2) (y' Φ), add_assoc, F2.vec_add_self, add_zero]
    rw [this]
    by_cases hΦ : NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ
    · simpa [y', hΦ] using hyS Φ hΦ
    · simp [y', hΦ]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _)
    (prob_good_le hΔG hG1 (by omega) h hq0 hq1 hpq hr T hT)
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨hΦ, hT'⟩ := hΦ
  exact hyW Φ hΦ T fun x hx => by simpa [y', hΦ] using hT' x hx

/-- **Theorem 13 of Fawzi–Grospellier–Leverrier for Algorithm 2 at `δ < 1/16`, conditional form.**
Under the hypotheses of `theorem13_of_expansion`, whenever the failure bound on `NoFrac` is at
most `1 / 2`, the conditional probability `P[T ⊆ supp rep | NoFrac]` is at most
`2 e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e Δ_G q)`. -/
theorem theorem13_of_expansion_cond {W t : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β)
    (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ} (h : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB))
    (hr₀ : 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
      q₀ < 1)
    (hhalf : (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
          q₀) ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ (cZero cA δ β + 1))
    (hr : 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
      q < 1)
    (dec : Finset (Qb κ ι ⊕ (κ × ι)) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdec : ∀ Φ, ReflTransGen (Step H cA β) (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      Terminal H cA β (dec Φ)) :
    0 < ∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        (∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0,
            w Φ) /
          (∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ) ≤
          2 * (Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
            (1 - 2 * Real.exp 1 *
              ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q)) := by
  classical
  obtain ⟨hfail, rep, hrepS, hjoint⟩ := theorem13_of_expansion hdegA hdegB hcA hcAB hδ0 hβ0 hβ
    hexpA hexpB ht ht1 h hq₀0 hq₀1 hp₀ hr₀ hq0 hq1 hpq hr dec hdec
  have hfail' : ∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ ≤ 1 / 2 :=
    hfail.trans hhalf
  have hsum : (∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ) +
      (∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h.sum_eq_one]
  refine ⟨by linarith, rep, hrepS, fun T hT => ?_⟩
  exact (cond_prob_le_two_mul h hfail' (hjoint T hT)).2

end FGL

end HGPSSF
