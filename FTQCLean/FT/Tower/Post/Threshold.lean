/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Threshold
import FTQCLean.FT.Tower.Post.Attempts

/-!
# The threshold theorem with postselected preparations

Level reduction, and the threshold theorem of a tower, when the extended rectangles contain
preparations made by repeat until success (Gottesman, Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §8.3). The model is the one of Gottesman: every postselected
preparation is made by `m + 1` ordered attempts inside its exRec; the first accepted attempt is
used, the last one if all are rejected. So the simulation itself never rejects, and the outcome
distribution of the tower is compared with the ideal one without conditioning. Postselection
enters through the malignant sets: a level reduction whose malignant sets lie in the family
`FTQCLean.Tower.Post.postFamily` of `FTQCLean.FT.Tower.Post.Attempts` (a malignant set of a
simplified exRec together with one fault in every rejected earlier attempt, or one fault in every
attempt of a preparation) reduces the rate `q` to `c(p) q ^ (t + 1)` with

`c(p) = C(a, t + 1) (1 − b p)^{-r} + r b ^ (m + 1)`

(`FTQCLean.Tower.Post.postConst`), for exRecs whose simplified forms have at most `a` locations,
attempts of at most `b` locations, `r` postselected preparations per exRec, and `m + 1 ≥ t + 1`
attempts. The factor `(1 − b p)^{-r}` is Gottesman's division by `1 − Q` for each postselected
ancilla (eq. (14.33)), and AGP's Bayes factor `P_accept^{-8}` (§8.3); the term `r b ^ (m + 1)` is
the exhaustion of a bounded number of attempts. The threshold theorem is
`FTQCLean.Tower.Post.toleratesRate_of_postFamily`, below `c(p) p ^ t < 1`.

With `r = 0` the family is the malignant family of the exRec (`postFamily_zero`) and the constant
is `C(a, t + 1)` (`postConst_zero`): the existing crude count of
`LevelReduction.levelReduces_choose`
is the special case without postselection (`levelReduces_choose_of_postFamily`).

The conditional form of Aliferis–Gottesman–Preskill (an outcome distribution conditioned on an
acceptance flag that the ideal circuit raises with probability one) is a consequence of any bound
without conditioning: `totalVariationDistance_cond_le` gives `ε / (1 − ε)` from `ε`.

**Scope restriction (selection semantics):** the theorems are stated for abstract noisy circuits
with level reductions whose malignant sets have this structure. The fragments of
`FTQCLean.Tower.Frag` have no classically controlled operations, so the selection of the first
accepted attempt is not a fragment, and no level reduction of the tower `pauliModel (G.compile C)`
with this family is constructed here. Documented in
`docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.5.2
(eq. (14.33)), Theorem 14.6 and Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§5, §7 and §8.3.
-/

open Finset

namespace FTQCLean.Tower.Post

/-! ### The shape of postselected exRecs -/

/-- **The shape of the extended rectangles of a level with postselected preparations**
(Gottesman, Section 14.5.2): for every location `L` of the simulated circuit, the locations
`A L (k, i)` of the attempt `i` of its postselected preparation `k`, the locations `E L σ` of the
simplified exRec that uses the attempts `σ`, and the malignant sets `M L σ` of that simplified
exRec, sets of `t + 1` of its locations. -/
structure PostShape (Loc₁ Loc₀ : Type*) [DecidableEq Loc₁] (r m t a b : ℕ) where
  /-- The locations of the attempt `i` of the postselected preparation `k` of the exRec of `L`. -/
  A : Loc₀ → Fin r × Fin (m + 1) → Finset Loc₁
  /-- The locations of the simplified exRec of `L` using the attempts `σ`. -/
  E : Loc₀ → (Fin r → Fin (m + 1)) → Finset Loc₁
  /-- The malignant sets of the simplified exRec of `L` using the attempts `σ`. -/
  M : Loc₀ → (Fin r → Fin (m + 1)) → Finset (Finset Loc₁)
  /-- Distinct attempts occupy disjoint locations. -/
  disjoint : ∀ L, (Set.univ : Set (Fin r × Fin (m + 1))).PairwiseDisjoint (A L)
  /-- A malignant set of the simplified exRec avoids the attempts before the selected ones. -/
  avoid : ∀ L σ, ∀ W ∈ M L σ, ∀ x ∈ earlier σ, Disjoint W (A L x)
  /-- The malignant sets are sets of `t + 1` locations of the simplified exRec. -/
  M_subset : ∀ L σ, M L σ ⊆ (E L σ).powersetCard (t + 1)
  /-- The simplified exRecs have at most `a` locations. -/
  card_E : ∀ L σ, #(E L σ) ≤ a
  /-- The attempts have at most `b` locations. -/
  card_A : ∀ L x, #(A L x) ≤ b

/-- **The constant of level reduction with postselected preparations** (Gottesman, eq. (14.33)):
`C(a, t + 1) (1 − b p)^{-r} + r b ^ (m + 1)`. -/
noncomputable def postConst (r m t a b : ℕ) (p : ℝ) : ℝ :=
  a.choose (t + 1) * ((1 - b * p)⁻¹) ^ r + r * (b : ℝ) ^ (m + 1)

/-- Without postselected preparations the constant is the crude count `C(a, t + 1)`. -/
@[simp] theorem postConst_zero (m t a b : ℕ) (p : ℝ) :
    postConst 0 m t a b p = a.choose (t + 1) := by
  simp [postConst]

theorem postConst_nonneg {r m t a b : ℕ} {p : ℝ} (hbp : b * p < 1) :
    0 ≤ postConst r m t a b p := by
  have : 0 ≤ (1 - b * p)⁻¹ := inv_nonneg.2 (by linarith)
  unfold postConst
  positivity

/-- The constant is monotone in the rate below `1 / b`. -/
theorem postConst_mono {r m t a b : ℕ} {q p : ℝ} (hqp : q ≤ p) (hbp : b * p < 1) :
    postConst r m t a b q ≤ postConst r m t a b p := by
  unfold postConst
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : 0 < 1 - b * p := by linarith
  have h2 : 1 - b * p ≤ 1 - b * q := by nlinarith
  have h3 : (1 - b * q)⁻¹ ≤ (1 - b * p)⁻¹ := inv_anti₀ h1 h2
  have h4 : 0 ≤ (1 - b * q)⁻¹ := inv_nonneg.2 (h1.le.trans h2)
  gcongr

variable {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] {r m t a b : ℕ}

/-- The enumerator of the malignant sets of a simplified exRec: at most
`C(a, t + 1) q ^ (t + 1)`. -/
theorem sum_pow_M_le (S : PostShape Loc₁ Loc₀ r m t a b) (L : Loc₀) (σ : Fin r → Fin (m + 1))
    {q : ℝ} (hq : 0 ≤ q) :
    ∑ W ∈ S.M L σ, ∏ _x ∈ W, q ≤ a.choose (t + 1) * q ^ (t + 1) := by
  have h : ∀ W ∈ S.M L σ, ∏ _x ∈ W, q = q ^ (t + 1) := fun W hW => by
    rw [prod_const, (mem_powersetCard.1 (S.M_subset L σ hW)).2]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
  have hc : #(S.M L σ) ≤ a.choose (t + 1) :=
    calc #(S.M L σ) ≤ #((S.E L σ).powersetCard (t + 1)) := card_le_card (S.M_subset L σ)
      _ = (#(S.E L σ)).choose (t + 1) := card_powersetCard _ _
      _ ≤ a.choose (t + 1) := Nat.choose_le_choose _ (S.card_E L σ)
  exact_mod_cast hc

/-- **The enumerator of a postselected exRec** (Gottesman, eq. (14.33) with `m + 1 ≥ t + 1`
attempts): at the rate `0 ≤ q ≤ 1` with `b q < 1`, the family of the exRec of `L` has enumerator
at most `c(q) q ^ (t + 1)`. -/
theorem sum_prod_postFamily_le_postConst (S : PostShape Loc₁ Loc₀ r m t a b) (L : Loc₀)
    (htm : t ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbq : b * q < 1) :
    ∑ W ∈ postFamily (S.A L) (S.M L), ∏ _x ∈ W, q ≤ postConst r m t a b q * q ^ (t + 1) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hQ0 : 0 ≤ (b : ℝ) * q := mul_nonneg hb hq0
  have hQ : ∀ x, ∑ _y ∈ S.A L x, q ≤ b * q := fun x => by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.card_A L x) hq0
  refine (sum_prod_postFamily_le (S.disjoint L) (S.avoid L) (fun _ => hq0)
    (fun σ => sum_pow_M_le S L σ hq0) hQ).trans ?_
  have hg := geom_sum_le_inv hQ0 hbq m
  have hg0 : 0 ≤ ∑ j ∈ range (m + 1), ((b : ℝ) * q) ^ j :=
    sum_nonneg fun j _ => pow_nonneg hQ0 j
  have h1 : (∑ j ∈ range (m + 1), ((b : ℝ) * q) ^ j) ^ r ≤ ((1 - b * q)⁻¹) ^ r :=
    pow_le_pow_left₀ hg0 hg r
  have h2 : ((b : ℝ) * q) ^ (m + 1) ≤ (b : ℝ) ^ (m + 1) * q ^ (t + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega))
      (pow_nonneg hb _)
  have hc : (0 : ℝ) ≤ a.choose (t + 1) * q ^ (t + 1) := by positivity
  calc (a.choose (t + 1) : ℝ) * q ^ (t + 1) * (∑ j ∈ range (m + 1), ((b : ℝ) * q) ^ j) ^ r +
        r * ((b : ℝ) * q) ^ (m + 1)
      ≤ a.choose (t + 1) * q ^ (t + 1) * ((1 - b * q)⁻¹) ^ r +
          r * ((b : ℝ) ^ (m + 1) * q ^ (t + 1)) := by gcongr
    _ = postConst r m t a b q * q ^ (t + 1) := by unfold postConst; ring

/-! ### Level reduction -/

variable {Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}

/-- The enumerator of a location whose malignant sets lie in the postselected family. -/
theorem enumerator_le_of_postFamily (R : LevelReduction N₁ N₀) (S : PostShape Loc₁ Loc₀ r m t a b)
    (hR : ∀ L, R.malignant L ⊆ postFamily (S.A L) (S.M L)) (htm : t ≤ m) (L : Loc₀) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbq : b * q < 1) :
    R.enumerator L q ≤ postConst r m t a b q * q ^ (t + 1) := by
  refine le_trans ?_ (sum_prod_postFamily_le_postConst S L htm hq0 hq1 hbq)
  unfold LevelReduction.enumerator
  simp_rw [← prod_const (s := (_ : Finset Loc₁)) q]
  exact sum_le_sum_of_subset_of_nonneg (hR L) fun W _ _ => prod_nonneg fun _ _ => hq0

variable [DecidableEq Loc₀] {I : Type*} [Fintype I] [Finite Loc₁]

/-- **Level reduction with postselected preparations** (Gottesman, Theorem 14.6 with
eq. (14.33)): if the malignant sets of every location lie in the postselected family of its exRec,
noise of rate `q ≤ p` on the simulation is simulated by noise of rate `c(p) q ^ (t + 1)`, for
`p ≤ 1` and `b p < 1`. -/
theorem levelReduces_of_postFamily (R : LevelReduction N₁ N₀)
    (S : PostShape Loc₁ Loc₀ r m t a b) (hR : ∀ L, R.malignant L ⊆ postFamily (S.A L) (S.M L))
    (htm : t ≤ m) {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hbp : b * p < 1) :
    LevelReduces I N₁ N₀ q (postConst r m t a b p * q ^ (t + 1)) := by
  have hbq : b * q < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqp (Nat.cast_nonneg b)) hbp
  refine R.levelReduces fun L => ?_
  exact (enumerator_le_of_postFamily R S hR htm L hq0 (hqp.trans hp1) hbq).trans
    (mul_le_mul_of_nonneg_right (postConst_mono hqp hbp) (pow_nonneg hq0 _))

/-- **The special case without postselection**: a level reduction whose malignant sets are sets of
`t + 1` locations of exRecs of at most `a` locations is a postselected level reduction with `r = 0`,
and its constant is the crude count `C(a, t + 1)` of `LevelReduction.levelReduces_choose`. -/
theorem levelReduces_choose_of_postFamily (R : LevelReduction N₁ N₀) (E : Loc₀ → Finset Loc₁)
    (hE : ∀ L, R.malignant L ⊆ (E L).powersetCard (t + 1)) (hA : ∀ L, #(E L) ≤ a) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    LevelReduces I N₁ N₀ q (a.choose (t + 1) * q ^ (t + 1)) := by
  let S : PostShape Loc₁ Loc₀ 0 t t a 0 :=
    { A := fun _ x => x.1.elim0
      E := fun L _ => E L
      M := fun L _ => R.malignant L
      disjoint := fun _ x _ => x.1.elim0
      avoid := fun _ _ _ _ x _ => x.1.elim0
      M_subset := fun L _ => hE L
      card_E := fun L _ => hA L
      card_A := fun _ x => x.1.elim0 }
  have h := levelReduces_of_postFamily (I := I) R S
    (fun L => by rw [postFamily_zero]) le_rfl hq0 le_rfl hq1 (by simp)
  rwa [postConst_zero] at h

/-! ### The threshold theorem -/

variable {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)] [∀ k, Finite (Loc k)]

/-- **The threshold theorem with postselected preparations** (Gottesman, Theorem 10.4 with
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, Theorem 1 with §8.3): a tower
whose every level has a level reduction with malignant sets in the postselected families of shapes
with uniform constants tolerates every rate `0 ≤ p ≤ 1` with `b p < 1` and `c(p) p ^ t < 1`,
`c(p) = C(a, t + 1) (1 − b p)^{-r} + r b ^ (m + 1)`, provided every preparation has
`m + 1 ≥ t + 1` attempts. -/
theorem toleratesRate_of_postFamily (N : ∀ k, NoisyCircuit (Loc k) Out)
    (R : ∀ k, LevelReduction (N (k + 1)) (N k))
    (S : ∀ k, PostShape (Loc (k + 1)) (Loc k) r m t a b)
    (hR : ∀ k L, (R k).malignant L ⊆ postFamily ((S k).A L) ((S k).M L)) (htm : t ≤ m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hbp : b * p < 1) (hθ : postConst r m t a b p * p ^ t < 1) :
    ToleratesRate I N p :=
  toleratesRate_of_levelReduces N (postConst_nonneg hbp) hp0 hθ fun k _ hq0 hqp =>
    levelReduces_of_postFamily (R k) (S k) (hR k) htm hq0 hqp hp1 hbp

/-- **The accuracy at level `l` with postselected preparations** (Gottesman, Theorem 10.4 and
eq. (14.57) with Section 14.5.2): under the hypotheses of `toleratesRate_of_postFamily` with
`c(p) p ^ t ≤ 1`, noise of rates at most `p` on the level `l` gives an outcome distribution within
`|N 0| p (c(p) p ^ t) ^ (∑ j < l, (t + 1) ^ j)` of the ideal one. -/
theorem totalVariationDistance_out_ideal_le_of_postFamily [Fintype (Loc 0)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (R : ∀ k, LevelReduction (N (k + 1)) (N k))
    (S : ∀ k, PostShape (Loc (k + 1)) (Loc k) r m t a b)
    (hR : ∀ k L, (R k).malignant L ⊆ postFamily ((S k).A L) ((S k).M L)) (htm : t ≤ m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hbp : b * p < 1) (hθ : postConst r m t a b p * p ^ t ≤ 1)
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ Fintype.card (Loc 0) *
      (p * (postConst r m t a b p * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j) :=
  totalVariationDistance_out_ideal_le_of_levelReduces N (postConst_nonneg hbp) hp0 hθ
    (fun k _ hq0 hqp => levelReduces_of_postFamily (R k) (S k) (hR k) htm hq0 hqp hp1 hbp) l ν hν

/-! ### Conditioning on an acceptance flag -/

section Conditional

variable {O : Type*} [Fintype O]

/-- The probability of acceptance of a distribution on outcomes with an acceptance flag. -/
def acceptMass (μ : O × Bool → ℝ) : ℝ := ∑ x, μ (x, true)

/-- **The outcome distribution conditioned on acceptance** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §8.3, Bayes' rule). -/
noncomputable def condAccept (μ : O × Bool → ℝ) (x : O) : ℝ := μ (x, true) / acceptMass μ

/-- A sum over outcomes with a flag splits into the accepted and the rejected part. -/
theorem sum_flag (f : O × Bool → ℝ) : ∑ y, f y = ∑ x, f (x, true) + ∑ x, f (x, false) := by
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => Fintype.sum_bool _

variable {μ e : O × Bool → ℝ}

/-- The accepted and the rejected mass add to one. -/
theorem acceptMass_add_reject (hμ : IsProbDist μ) : acceptMass μ + ∑ x, μ (x, false) = 1 := by
  rw [acceptMass, ← sum_flag, hμ.sum_eq_one]

/-- **The rejected mass is at most the total variation distance** to a distribution that always
accepts (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §8.3: the probability of rejection is
bounded by the probability of a fault). -/
theorem sum_reject_le (hμ : IsProbDist μ) (he : IsProbDist e) (hef : ∀ x, e (x, false) = 0) :
    ∑ x, μ (x, false) ≤ totalVariationDistance μ e := by
  have hrej : ∑ x, |μ (x, false) - e (x, false)| = ∑ x, μ (x, false) := by
    refine sum_congr rfl fun x _ => ?_
    rw [hef x, sub_zero, abs_of_nonneg (hμ.nonneg _)]
  have he1 : ∑ x, e (x, true) = 1 := by
    have := sum_flag e
    simp only [hef, sum_const_zero, add_zero] at this
    rw [← this, he.sum_eq_one]
  have hacc : ∑ x, μ (x, false) ≤ ∑ x, |μ (x, true) - e (x, true)| := by
    have h1 := acceptMass_add_reject hμ
    have h0 : 0 ≤ ∑ x, μ (x, false) := sum_nonneg fun x _ => hμ.nonneg _
    rw [acceptMass] at h1
    calc ∑ x, μ (x, false) = |∑ x, (μ (x, true) - e (x, true))| := by
          rw [sum_sub_distrib, he1]
          rw [abs_of_nonpos (by linarith)]
          linarith
      _ ≤ ∑ x, |μ (x, true) - e (x, true)| := abs_sum_le_sum_abs _ _
  rw [totalVariationDistance, sum_flag (fun y => |μ y - e y|), hrej]
  linarith

/-- **Conditioning on acceptance** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §8.3,
Bayes' rule): if the ideal distribution `e` always accepts, the distribution `μ` conditioned on
acceptance is within `d(μ, e) / P(accept)` of the accepted part of `e`. -/
theorem totalVariationDistance_condAccept_le (hμ : IsProbDist μ) (he : IsProbDist e)
    (hef : ∀ x, e (x, false) = 0) (hP : 0 < acceptMass μ) :
    totalVariationDistance (condAccept μ) (fun x => e (x, true)) ≤
      totalVariationDistance μ e / acceptMass μ := by
  set P := acceptMass μ
  have hP1 : P ≤ 1 := by
    have := acceptMass_add_reject hμ
    have : 0 ≤ ∑ x, μ (x, false) := sum_nonneg fun x _ => hμ.nonneg _
    linarith
  have he1 : ∑ x, e (x, true) = 1 := by
    have := sum_flag e
    simp only [hef, sum_const_zero, add_zero] at this
    rw [← this, he.sum_eq_one]
  have hpt : ∀ x, |condAccept μ x - e (x, true)| ≤
      (|μ (x, true) - e (x, true)| + (1 - P) * e (x, true)) / P := by
    intro x
    rw [le_div_iff₀ hP, condAccept]
    have : (μ (x, true) / P - e (x, true)) * P =
        (μ (x, true) - e (x, true)) + (1 - P) * e (x, true) := by
      field_simp
      ring
    calc |μ (x, true) / P - e (x, true)| * P = |(μ (x, true) / P - e (x, true)) * P| := by
          rw [abs_mul, abs_of_pos hP]
      _ = |(μ (x, true) - e (x, true)) + (1 - P) * e (x, true)| := by rw [this]
      _ ≤ |μ (x, true) - e (x, true)| + |(1 - P) * e (x, true)| := abs_add_le _ _
      _ = |μ (x, true) - e (x, true)| + (1 - P) * e (x, true) := by
          rw [abs_of_nonneg (mul_nonneg (by linarith) (he.nonneg _))]
  have hrej : ∑ x, |μ (x, false) - e (x, false)| = 1 - P := by
    have h1 := acceptMass_add_reject hμ
    rw [← show ∑ x, μ (x, false) = 1 - P by linarith]
    refine sum_congr rfl fun x _ => ?_
    rw [hef x, sub_zero, abs_of_nonneg (hμ.nonneg _)]
  have hsum : ∑ x, |condAccept μ x - e (x, true)| ≤ (∑ y, |μ y - e y|) / P := by
    refine (sum_le_sum fun x _ => hpt x).trans ?_
    rw [← sum_div, sum_add_distrib, ← mul_sum, he1, mul_one,
      sum_flag (fun y => |μ y - e y|), hrej]
  have h2 := div_le_div_of_nonneg_right hsum (zero_le_two (α := ℝ))
  unfold totalVariationDistance
  refine h2.trans_eq ?_
  ring

/-- **The conditional accuracy from the unconditional one**: if `μ` is within `ε < 1` of a
distribution that always accepts, it accepts with probability at least `1 − ε`, and conditioned on
acceptance it is within `ε / (1 − ε)` of the accepted part of that distribution
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §8.3). -/
theorem totalVariationDistance_condAccept_le_div (hμ : IsProbDist μ) (he : IsProbDist e)
    (hef : ∀ x, e (x, false) = 0) {ε : ℝ} (hε : totalVariationDistance μ e ≤ ε) (hε1 : ε < 1) :
    1 - ε ≤ acceptMass μ ∧
      totalVariationDistance (condAccept μ) (fun x => e (x, true)) ≤ ε / (1 - ε) := by
  have hrej := sum_reject_le hμ he hef
  have h1 := acceptMass_add_reject hμ
  have hacc : 1 - ε ≤ acceptMass μ := by linarith
  have hP : 0 < acceptMass μ := by linarith
  refine ⟨hacc, (totalVariationDistance_condAccept_le hμ he hef hP).trans ?_⟩
  exact div_le_div₀ (by linarith [totalVariationDistance_nonneg μ e]) hε (by linarith) hacc

end Conditional

end FTQCLean.Tower.Post
