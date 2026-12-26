/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivTower

/-!
# Lemma 15.7 for the amplitudes of the scheduled tower with injected magic states

The fault-path operators of a level of the tower `QHam.jlevelW` are grouped by their bad set at
the level below: a fault at a wait is attributed to the last location before it on its qubit,
and the attributed faults are reduced by `QHam.jbad`. Local boundedness passes from a level to
the level below with two rates: the rate of the ordinary locations is squared, up to a constant,
and the rate of the first locations on the register qubits grows by a multiple of the rate of
the ordinary locations. At the level `0` the waits of the circuit are attributed to its
locations; every location then has at most `N` attributed locations, `N` the size of the level
`0` with its waits, which costs a factor `N` on the doubly exponentially small rate.

The constants are not made explicit: the statements assert that constants exist for which the
bounds hold in every tower.

## Main statements

* `QHam.isLocallyBounded_image_rate`: local boundedness of the images of the fault paths under a
  map of the locations, with a rate for every location.
* `QHam.exists_rates_nextW`: one level.
* `QHam.exists_rates_jpushW`: all the levels, down to the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.6 (p. 309) and Lemma 15.7 (p. 312), with the counting of Section 14.3.
-/

open Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

section Mono

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {E : Type*} [SeminormedAddCommGroup E]

/-- **Local boundedness is monotone in nonnegative rates.** -/
theorem _root_.IsLocallyBounded.mono_rate {W : Finset Loc → E} {p p' : Loc → ℝ}
    (h : IsLocallyBounded W p) (hp : ∀ l, 0 ≤ p l) (hle : ∀ l, p l ≤ p' l) :
    IsLocallyBounded W p' := fun S =>
  (h S).trans (prod_le_prod₀ (fun l _ => hp l) fun l _ => hle l)

end Mono

section Image

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {E : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of `∏ a ∈ T, ρ a` over the nonempty subsets `T` of `X` is `∏ a ∈ X, (1 + ρ a) - 1`. -/
theorem sum_powerset_nonempty_prod {α : Type*} (X : Finset α) (ρ : α → ℝ) :
    ∑ T ∈ X.powerset with T.Nonempty, ∏ a ∈ T, ρ a = ∏ a ∈ X, (1 + ρ a) - 1 := by
  have h := sum_filter_add_sum_filter_not X.powerset (fun T : Finset α => T.Nonempty)
    fun T => ∏ a ∈ T, ρ a
  rw [filter_not_nonempty_powerset, sum_singleton, prod_empty] at h
  rw [prod_one_add, ← h]
  ring

omit [Fintype Y] in
/-- The induction behind `QHam.isLocallyBounded_image_rate`: the fault paths containing `S₀`
whose image contains `S`, for `S₀` outside the fibres of `S`. -/
theorem norm_sum_subset_image_le_rate (f : X → Y) {W : Finset X → E} {ρ : X → ℝ}
    (hW : IsLocallyBounded W ρ) :
    ∀ (S : Finset Y) (S₀ : Finset X), (∀ a ∈ S₀, f a ∉ S) →
      ‖∑ Φ with S₀ ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤
        (∏ a ∈ S₀, ρ a) * ∏ b ∈ S, ((∏ a with f a = b, (1 + ρ a)) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro S₀ _
    simpa using hW S₀
  | @insert b S hb ih =>
    intro S₀ hS₀
    set F : Finset X := {a | f a = b} with hF
    have hid : ∑ Φ with S₀ ⊆ Φ ∧ insert b S ⊆ Φ.image f, W Φ =
        ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ := by
      have hR : ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ =
          ∑ Φ, ∑ T ∈ F.powerset with T.Nonempty, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [sum_filter, smul_sum]
      rw [hR, sum_filter]
      refine sum_congr rfl fun Φ _ => ?_
      have hb' : b ∈ Φ.image f ↔ (F ∩ Φ).Nonempty := by
        simp only [mem_image, hF]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, by simp [ha]⟩
        · rintro ⟨a, ha⟩
          simp only [mem_inter, mem_filter, mem_univ, true_and] at ha
          exact ⟨a, ha.2, ha.1⟩
      by_cases h12 : S₀ ⊆ Φ ∧ S ⊆ Φ.image f
      · have hc : ∀ T : Finset X, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) =
            (if T ⊆ Φ then (-1 : ℝ) ^ (#T + 1) else 0) • W Φ := by
          intro T
          by_cases h3 : T ⊆ Φ <;> simp [union_subset_iff, h12, h3]
        simp_rw [hc]
        rw [← sum_smul, ← sum_filter, filter_filter]
        have hfil : (F.powerset.filter fun T => T.Nonempty ∧ T ⊆ Φ) =
            (F ∩ Φ).powerset.filter fun T => T.Nonempty := by
          ext T
          simp only [mem_filter, mem_powerset, subset_inter_iff]
          tauto
        rw [hfil, sum_powerset_nonempty_neg_one_pow]
        by_cases hn : (F ∩ Φ).Nonempty
        · simp [hn, h12, insert_subset_iff, hb'.mpr hn]
        · simp [hn, insert_subset_iff, hb', h12]
      · have hc : ∀ T : Finset X, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) = 0 := by
          intro T
          simp only [smul_eq_zero]
          right
          exact ite_eq_right_iff.mpr fun h => absurd ⟨(union_subset_iff.mp h.1).1, h.2⟩ h12
        simp_rw [hc, sum_const_zero]
        exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, (insert_subset_iff.mp h.2).2⟩ h12
    rw [hid]
    set g : Y → ℝ := fun b => (∏ a with f a = b, (1 + ρ a)) - 1 with hg
    have hT : ∀ T ∈ F.powerset.filter (fun T : Finset X => T.Nonempty),
        ‖(-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤
          (∏ a ∈ S₀, ρ a) * (∏ b ∈ S, g b) * ∏ a ∈ T, ρ a := by
      intro T hT
      have hTF : T ⊆ F := mem_powerset.mp (mem_filter.mp hT).1
      have hfT : ∀ a ∈ T, f a = b := fun a ha => by simpa [hF] using hTF ha
      have hdisj : Disjoint S₀ T := by
        rw [disjoint_left]
        intro a ha haT
        exact hS₀ a ha (by rw [hfT a haT]; exact mem_insert_self b S)
      have h := ih (S₀ ∪ T) fun a ha => by
        rcases mem_union.mp ha with ha | ha
        · exact fun h => hS₀ a ha (mem_insert_of_mem h)
        · rw [hfT a ha]; exact hb
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine h.trans (le_of_eq ?_)
      rw [prod_union hdisj]
      ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hT).trans (le_of_eq ?_))
    rw [← mul_sum, sum_powerset_nonempty_prod, prod_insert hb]
    ring

/-- **Images of locally bounded fault paths, with a rate for every location.** If a weight on
the fault paths of `X` is locally bounded with the rates `ρ ≥ 0`, the weight of the images of the
fault paths under `f : X → Y` is locally bounded with the rate `∏ (1 + ρ a) - 1` over the fibre
of every location. -/
theorem isLocallyBounded_image_rate (f : X → Y) {W : Finset X → E} {ρ : X → ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (fun Ω : Finset Y => ∑ Φ with Φ.image f = Ω, W Φ)
      fun b => (∏ a with f a = b, (1 + ρ a)) - 1 := by
  have _ := hρ
  exact NonMarkovianLevel.isLocallyBounded_levelWeight (bad := fun Φ : Finset X => Φ.image f)
      (AddMonoidHom.id E) (fun _ => le_rfl) fun S => by
        simpa using norm_sum_subset_image_le_rate f hW S ∅ (by simp)

/-- **Images along a map with a section.** Let `f : X → Y` have a section `i`, let the rate of
every location `a ≠ i (f a)` be at most `c`, the rate of `i y` at most `σ y`, and let every fibre
of `f` have at most `K` elements. The images of locally bounded fault paths are then locally
bounded with the rate `(1 + c) ^ K (1 + σ y) - 1` at `y`. -/
theorem isLocallyBounded_image_section (f : X → Y) (i : Y → X) (hi : ∀ y, f (i y) = y)
    {W : Finset X → E} {ρ : X → ℝ} {σ : Y → ℝ} {c : ℝ} {K : ℕ} (hc : 0 ≤ c)
    (hρ : ∀ a, 0 ≤ ρ a) (hρi : ∀ y, ρ (i y) ≤ σ y) (hρc : ∀ a, a ≠ i (f a) → ρ a ≤ c)
    (hK : ∀ y (F : Finset X), (∀ a ∈ F, f a = y) → #F ≤ K) (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (fun Ω : Finset Y => ∑ Φ with Φ.image f = Ω, W Φ)
      fun y => (1 + c) ^ K * (1 + σ y) - 1 := by
  refine IsLocallyBounded.mono_rate (isLocallyBounded_image_rate f hρ hW) (fun y => ?_)
    fun y => ?_
  · have : ∏ a with f a = y, (1 : ℝ) ≤ ∏ a with f a = y, (1 + ρ a) :=
      prod_le_prod₀ (fun _ _ => zero_le_one) fun a _ => le_add_of_nonneg_right (hρ a)
    rw [prod_const_one] at this
    linarith
  · have hσ : 0 ≤ σ y := (hρ _).trans (hρi y)
    have hx : ∀ a ∈ ({a | f a = y} : Finset X),
        1 + ρ a ≤ (1 + c) * (if a = i y then 1 + σ y else 1) := by
      intro a ha
      have hfa : f a = y := (mem_filter.mp ha).2
      split_ifs with hai
      · rw [hai]
        nlinarith [hρi y]
      · rw [mul_one]
        have := hρc a (by rw [hfa]; exact hai)
        linarith
    have hprod := prod_le_prod₀ (fun a _ => by linarith [hρ a]) hx
    rw [prod_mul_distrib, prod_const, prod_ite_eq' _ (i y), ite_eq_left (by simp [hi])] at hprod
    have hpow : (1 + c) ^ #({a | f a = y} : Finset X) ≤ (1 + c) ^ K :=
      pow_le_pow_right₀ (by linarith) (hK y _ fun a ha => (mem_filter.mp ha).2)
    nlinarith

end Image

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
/-- The two rates of a level are monotone in both rates. -/
theorem rate2_le_rate2 (lv : JLevel A R) {c c' ω ω' : ℝ} (hc : c ≤ c') (hω : ω ≤ ω')
    (l : lv.B.L) : rate2 lv c ω l ≤ rate2 lv c' ω' l := by
  unfold rate2
  split_ifs
  exacts [hω, hc]

section Fill

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq R] in
/-- **Attributing the waits of a filled level**: if at most `K` locations of the level `lv`
filled with waits along `τ` are attributed to one location of `lv`, fault-path operators that
are locally bounded with the rates `(c, ω)` give images locally bounded with the rates
`(1 + c) ^ (K + 1) - 1` and `(1 + ω) (1 + c) ^ K - 1`. -/
theorem isLocallyBounded_wattr_fillW (lv : JLevel A R) (τ : lv.B.L → ℕ) {K : ℕ}
    (hK : ∀ s (F : Finset (lv.fillW τ).B.L), (∀ x ∈ F, wattr lv.B.prog τ x = s) → #F ≤ K)
    {Wt : Finset (lv.fillW τ).B.L → E} {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hW : IsLocallyBounded Wt (rate2 (lv.fillW τ) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset lv.B.L => ∑ Φ with Φ.image (wattr lv.B.prog τ) = Ω, Wt Φ)
      (rate2 lv ((1 + c) ^ (K + 1) - 1) ((1 + ω) * (1 + c) ^ K - 1)) := by
  have h := isLocallyBounded_image_section (X := (lv.fillW τ).B.L) (wattr lv.B.prog τ)
    Sum.inl (fun _ => rfl) (σ := rate2 lv c ω) hc (rate2_nonneg _ hc hω) (fun y => by
      unfold rate2
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨r, hr⟩ := h1
        exact absurd ⟨r, Sum.inl_injective hr⟩ h2
      · obtain ⟨r, hr⟩ := h2
        exact absurd ⟨r, congrArg Sum.inl hr⟩ h1
      · exact le_rfl) (fun x hx => by
      unfold rate2
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        exact absurd (by rw [← hr]; rfl) hx
      · exact le_rfl) hK hW
  have h1 : 1 ≤ (1 + c) ^ K := one_le_pow₀ (by linarith)
  refine h.mono_rate (fun s => ?_) fun s => ?_
  · have := rate2_nonneg lv hc hω s
    nlinarith
  · unfold rate2
    split_ifs
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

end Fill

universe u

/-- The constant `a` of one level of the scheduled tower: `10484640 · 7202²`. -/
noncomputable def rateA : ℝ := cohS * 7202 ^ 2

/-- The value of the constant of one level. -/
theorem rateA_eq : rateA = 543825737170560 := by
  rw [rateA, cohS_eq]
  norm_num

/-- The arithmetic of one level, with the powers of `1 + c` as variables. -/
theorem nextW_arith_aux {c ω p0 p : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : 543825737170560 * c ≤ 1) (h2 : 1 ≤ p0) (h20 : p0 ≤ p)
    (hc1 : p - 1 ≤ 2 * (3601 : ℕ) * c) :
    0 ≤ p - 1 ∧ 0 ≤ (1 + ω) * p0 - 1 ∧ p - 1 ≤ 1 / 10484640 ∧
      10484640 * (p - 1) ^ 2 ≤ 543825737170560 * c ^ 2 ∧
      0 ≤ (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + 10484640 * (p - 1) ^ 2) - 1 ∧
      (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + 10484640 * (p - 1) ^ 2) - 1 ≤
        (1 + ω) * (1 + 259274 * c) - 1 := by
  push_cast at hc1
  have h1 : 1 ≤ p := h2.trans h20
  have hp : p - 1 ≤ 7202 * c := by linarith
  have hcc : 10484640 * (p - 1) ^ 2 ≤ 543825737170560 * c ^ 2 := by
    have : (p - 1) ^ 2 ≤ (7202 * c) ^ 2 := pow_le_pow_left₀ (by linarith) hp 2
    nlinarith
  have hq : 10484640 * (p - 1) ^ 2 ≤ c := by nlinarith
  have hq0 : 0 ≤ 10484640 * (p - 1) ^ 2 := by positivity
  have h18 := one_add_pow_sub_one_le 18 (q := p - 1) (by linarith) (by push_cast; linarith)
  rw [add_sub_cancel] at h18
  push_cast at h18
  have hp17 : 1 ≤ p ^ 17 := one_le_pow₀ h1
  have hQ : p0 * p ^ 17 ≤ p ^ 18 := by
    rw [pow_succ p 17, mul_comm (p ^ 17) p]
    exact mul_le_mul_of_nonneg_right h20 (by linarith)
  have hQ1 : 1 ≤ p0 * p ^ 17 := one_le_mul_of_one_le_of_one_le h2 hp17
  have hPP : p0 * p ^ 17 * (1 + 10484640 * (p - 1) ^ 2) ≤ 1 + 259274 * c := by nlinarith
  have hQ2 : 1 ≤ p0 * p ^ 17 * (1 + 10484640 * (p - 1) ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ1 (by linarith)
  have he : (1 + ((1 + ω) * p0 - 1)) * (1 + (p - 1)) ^ 17 * (1 + 10484640 * (p - 1) ^ 2) - 1
      = (1 + ω) * (p0 * p ^ 17 * (1 + 10484640 * (p - 1) ^ 2)) - 1 := by
    ring
  refine ⟨by linarith, by nlinarith, by linarith, hcc, ?_, ?_⟩
  · rw [he]
    nlinarith
  · rw [he]
    nlinarith

/-- The arithmetic of one level: with `c₁ = (1 + c) ^ (fillJ + 1) - 1` and `rateA c ≤ 1`,
the rates of `QHam.isLocallyBounded_jbad` are below `rateA c²` and `(1 + ω) (1 + 259274 c) - 1`.
-/
theorem nextW_arith {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (hac : rateA * c ≤ 1) :
    0 ≤ (1 + c) ^ (fillJ + 1) - 1 ∧ 0 ≤ (1 + ω) * (1 + c) ^ fillJ - 1 ∧
      (1 + c) ^ (fillJ + 1) - 1 ≤ 1 / 10484640 ∧
      cohS * ((1 + c) ^ (fillJ + 1) - 1) ^ 2 ≤ rateA * c ^ 2 ∧
      0 ≤ (1 + ((1 + ω) * (1 + c) ^ fillJ - 1)) * (1 + ((1 + c) ^ (fillJ + 1) - 1)) ^ 17 *
          (1 + cohS * ((1 + c) ^ (fillJ + 1) - 1) ^ 2) - 1 ∧
      (1 + ((1 + ω) * (1 + c) ^ fillJ - 1)) * (1 + ((1 + c) ^ (fillJ + 1) - 1)) ^ 17 *
          (1 + cohS * ((1 + c) ^ (fillJ + 1) - 1) ^ 2) - 1 ≤
        (1 + ω) * (1 + 259274 * c) - 1 := by
  rw [rateA_eq] at hac ⊢
  rw [cohS_eq]
  have hc1 := one_add_pow_sub_one_le (fillJ + 1) hc (by
    rw [show fillJ = 3600 from rfl]
    push_cast
    nlinarith)
  exact nextW_arith_aux hc hω hac (one_le_pow₀ (by linarith))
    (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) hc1

/-- **Lemma 15.7 for one level with its waits, explicit constants**: along a schedule `τ` of the
next level for which at most `fillJ` locations of the filled level are attributed to one location,
the rates `(c, ω)` of the filled next level give the rates `(a c², (1 + ω) (1 + 259274 c) - 1)` of
the level, with `a = QHam.rateA`, if `a c ≤ 1`. -/
theorem isLocallyBounded_jbad_fillW {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (lv : JLevel A R)
    (hg : LateMagic.JGood A lv) (τ : lv.next.B.L → ℕ)
    (hτ : ∀ s, ∀ F : Finset (lv.next.fillW τ).B.L, (∀ x ∈ F, wattr lv.next.B.prog τ x = s) →
      F.card ≤ fillJ)
    (Wt : Finset (lv.next.fillW τ).B.L → E) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : rateA * c ≤ 1) (hW : IsLocallyBounded Wt (rate2 (lv.next.fillW τ) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset lv.B.L =>
        ∑ Φ with jbad lv (Φ.image (wattr lv.next.B.prog τ)) = Ω, Wt Φ)
      (rate2 lv (rateA * c ^ 2) ((1 + ω) * (1 + 259274 * c) - 1)) := by
  have h1 := isLocallyBounded_wattr_fillW lv.next τ (K := fillJ) (Wt := Wt) hτ hc hω hW
  obtain ⟨hc₁0, hω₁, hsm, hcc, hω0, hωω⟩ := nextW_arith hc hω hac
  have h2 := isLocallyBounded_jbad lv hg hc₁0 hω₁ (small_cohS hc₁0 hsm) h1
  have he : (fun Ω : Finset lv.B.L =>
      ∑ Φ with jbad lv (Φ.image (wattr lv.next.B.prog τ)) = Ω, Wt Φ) =
      fun Ω => ∑ Ψ with jbad lv Ψ = Ω, ∑ Φ with Φ.image (wattr lv.next.B.prog τ) = Ψ, Wt Φ :=
    funext fun Ω =>
      BitTower.sum_filter_comp_eq (fun Φ => Φ.image (wattr lv.next.B.prog τ)) (jbad lv) Wt Ω
  rw [he]
  exact h2.mono_rate (rate2_nonneg _ (mul_nonneg cohS_pos.le (sq_nonneg _)) hω0)
    (rate2_le_rate2 _ hcc hωω)

/-- **Lemma 15.7 for one level of the scheduled tower with magic states, explicit constants**:
the rates `(c, ω)` at the level `n + 1` give the rates `(a c², (1 + ω) (1 + 259274 c) - 1)` at
the level `n`, with `a = QHam.rateA`, if `a c ≤ 1`. -/
theorem isLocallyBounded_jbadW {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) (hac : rateA * c ≤ 1)
    (hW : IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset (jlevelW M n).B.L =>
        ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
      (rate2 (jlevelW M n) (rateA * c ^ 2) ((1 + ω) * (1 + 259274 * c) - 1)) :=
  isLocallyBounded_jbad_fillW (jlevelW M n) (SMagic.jgood_levelW M n)
    ((jlevelW M n).injTime (jtimeW M n)) (fun s F hF => by
      classical
      refine (card_le_card fun x hx => ?_).trans (card_fibre_nextW_le M n s)
      exact mem_filter.mpr ⟨mem_univ _, hF x hx⟩) Wt hc hω hac hW

/-- **Lemma 15.7 for one level of the scheduled tower with magic states.** There are constants
`a, b ≥ 1` such that, in every tower, if the fault-path operators of the level `n + 1` are
locally bounded with the rate `c` at the ordinary locations and `ω` at the first locations on
the register qubits, with `a c ≤ 1`, the operators grouped at the level `n` are locally bounded
with the rates `a c²` and `(1 + ω) (1 + b c) - 1`. -/
theorem exists_rates_nextW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
      {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → a * c ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω) →
      IsLocallyBounded
        (fun Ω : Finset (jlevelW M n).B.L =>
          ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
        (rate2 (jlevelW M n) (a * c ^ 2) ((1 + ω) * (1 + b * c) - 1)) :=
  ⟨rateA, 259274, by rw [rateA_eq]; norm_num, by norm_num,
    fun M _ _ _ n Wt _ _ hc hω hac hW => isLocallyBounded_jbadW M n Wt hc hω hac hW⟩

/-- The arithmetic of the level `0`: for `r ≥ 1`, `r c ≤ 1 / 4` and `N r c ≤ 1 / 4` with `N ≥ 1`,
`(1 + c) ^ (N + 1) - 1 ≤ 4 N r c` and `(1 + ω) (1 + c) ^ N ≤ (1 + ω) (1 + u) (1 + 4 N r c)`
for every `u ≥ 0`. -/
theorem jpushW_base_arith {c ω r u : ℝ} {N : ℕ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (hu : 0 ≤ u)
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hrc : r * c ≤ 1 / 4) (hNrc : N * (r * c) ≤ 1 / 4) :
    (1 + c) ^ (N + 1) - 1 ≤ 4 * N * (r * c) ∧
      (1 + ω) * (1 + c) ^ N - 1 ≤ (1 + ω) * (1 + u) * (1 + 4 * N * (r * c)) - 1 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcr : c ≤ r * c := le_mul_of_one_le_left hc hr
  have h1 := one_add_pow_sub_one_le (N + 1) hc (by push_cast; nlinarith)
  push_cast at h1
  have h2 : (1 + c) ^ N ≤ (1 + c) ^ (N + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ N)
  have h3 : (1 + c) ^ (N + 1) - 1 ≤ 4 * N * (r * c) := by nlinarith
  refine ⟨h3, ?_⟩
  have h4 : 0 ≤ 4 * N * (r * c) := by positivity
  have h5 : (1 + c) ^ N ≤ (1 + u) * (1 + 4 * N * (r * c)) := by nlinarith
  nlinarith

/-- The arithmetic of one step of the induction: for `r c ≤ 1 / 4` and `b c ≤ 1`,
`(1 + b c) (1 + 2 b r c²) ≤ 1 + 2 b c`, so the register rate `(1 + ω) (1 + b c) - 1` of one level
followed by the bound `2 b (r c²)` of the levels below stays below `(1 + ω) (1 + 2 b c) - 1`. -/
theorem jpushW_step_arith {c ω r b Y : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (hb : 0 ≤ b)
    (hY : 0 ≤ Y) (hrc : r * c ≤ 1 / 4) (hbc : b * c ≤ 1) :
    (1 + ((1 + ω) * (1 + b * c) - 1)) * (1 + 2 * b * (r * c ^ 2)) * (1 + Y) - 1 ≤
      (1 + ω) * (1 + 2 * b * c) * (1 + Y) - 1 := by
  have hbc0 : 0 ≤ b * c := mul_nonneg hb hc
  have h : (1 + b * c) * (1 + 2 * b * (r * c ^ 2)) ≤ 1 + 2 * b * c := by
    have e : 2 * b * (r * c ^ 2) = 2 * (r * c) * (b * c) := by ring
    rw [e]
    nlinarith [mul_nonneg hbc0 hbc0]
  have e2 : (1 + ((1 + ω) * (1 + b * c) - 1)) * (1 + 2 * b * (r * c ^ 2)) * (1 + Y) =
      (1 + ω) * (1 + Y) * ((1 + b * c) * (1 + 2 * b * (r * c ^ 2))) := by ring
  have e3 : (1 + ω) * (1 + 2 * b * c) * (1 + Y) = (1 + ω) * (1 + Y) * (1 + 2 * b * c) := by ring
  rw [e2, e3]
  have : 0 ≤ (1 + ω) * (1 + Y) := by positivity
  nlinarith

/-- **The induction behind `QHam.exists_rates_jpushW`**, with the constants `a = QHam.rateA`
and `b = 259274` of one level: the rates `(c, ω)` at the level `n` give the rates
`4 N (a c) ^ (2 ^ n)` and `(1 + ω) (1 + 2 b c) (1 + 4 N (a c) ^ (2 ^ n)) - 1` in the circuit. -/
theorem isLocallyBounded_jpushW_rateA {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
      rateA * c ≤ 1 / 4 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n ≤ 1 / 4 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlev0 M) (4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n)
          ((1 + ω) * (1 + 2 * 259274 * c) *
            (1 + 4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n) - 1)) := by
  have hA : rateA = 543825737170560 := rateA_eq
  intro n
  induction n with
  | zero =>
    intro Wt c ω hc hω hrc hN hW
    rw [pow_zero, pow_one] at hN ⊢
    have h := isLocallyBounded_wattr_fillW (jlev0 M) (jtime0 M)
      (K := Fintype.card (jlevelW M 0).B.L) (Wt := Wt) (fun _ F _ => card_le_univ F) hc hω hW
    have h0 : 1 ≤ (1 + c) ^ Fintype.card (jlevelW M 0).B.L := one_le_pow₀ (by linarith)
    have h0' : 1 ≤ (1 + c) ^ (Fintype.card (jlevelW M 0).B.L + 1) := one_le_pow₀ (by linarith)
    refine h.mono_rate (rate2_nonneg _ (by linarith) (by nlinarith)) fun l => ?_
    have hN1 : 1 ≤ Fintype.card (jlevelW M 0).B.L :=
      Fintype.card_pos_iff.mpr ⟨(Sum.inl l : (jlevelW M 0).B.L)⟩
    obtain ⟨h1, h2⟩ := jpushW_base_arith hc hω (u := 2 * 259274 * c) (by positivity)
      (by rw [hA]; norm_num) hN1 hrc hN
    exact rate2_le_rate2 _ h1 h2 l
  | succ n ih =>
    intro Wt c ω hc hω hrc hN hW
    have hac : rateA * c ≤ 1 := by linarith
    have hstep := isLocallyBounded_jbadW M n Wt hc hω hac hW
    have hX : (rateA * (rateA * c ^ 2)) ^ 2 ^ n = (rateA * c) ^ 2 ^ (n + 1) := by
      rw [show rateA * (rateA * c ^ 2) = (rateA * c) ^ 2 by ring, ← pow_mul, pow_succ']
    have hrc0 : 0 ≤ rateA * c := by rw [hA]; positivity
    have hω' : 0 ≤ (1 + ω) * (1 + 259274 * c) - 1 := by nlinarith
    have h := ih _ (c := rateA * c ^ 2) (by rw [hA]; positivity) hω'
      (by rw [show rateA * (rateA * c ^ 2) = (rateA * c) ^ 2 by ring]; nlinarith)
      (by rw [hX]; exact hN) hstep
    have he : jpushW M (n + 1) Wt = jpushW M n
        (fun Ω => ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ) := by
      funext Ω
      exact BitTower.sum_filter_comp_eq (jbadW (jlevelW M n) (jtimeW M n)) (jbadToW M n) Wt Ω
    rw [he]
    rw [hX] at h
    have hY : 0 ≤ 4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ (n + 1) := by
      positivity
    refine h.mono_rate (rate2_nonneg _ hY (by
      have : 0 ≤ (1 + 2 * 259274 * (rateA * c ^ 2)) := by rw [hA]; positivity
      have : 0 ≤ (1 + ((1 + ω) * (1 + 259274 * c) - 1)) := by linarith
      have : 1 ≤ (1 + ((1 + ω) * (1 + 259274 * c) - 1)) *
          (1 + 2 * 259274 * (rateA * c ^ 2)) := by
        refine one_le_mul_of_one_le_of_one_le (by linarith) ?_
        have : 0 ≤ rateA * c ^ 2 := by rw [hA]; positivity
        linarith
      nlinarith)) (rate2_le_rate2 _ le_rfl ?_)
    exact jpushW_step_arith hc hω (by norm_num) hY (by linarith)
      (by rw [hA] at hrc; nlinarith)

/-- **Lemma 15.7 for the scheduled tower with magic states, concatenated.** There are constants
`a, b ≥ 1` such that, in every tower with `N` locations at the level `0` with its waits, if the
fault-path operators of the level `n` are locally bounded with the rates `c` and `ω ≤ 1`,
`a c ≤ 1` and `N (a c) ^ (2 ^ n) ≤ 1`, the operators grouped by their bad set in the circuit
are locally bounded with the rate `N (a c) ^ (2 ^ n)` at the ordinary locations and
`b (ω + c + N (a c) ^ (2 ^ n))` at the first locations on the register qubits. -/
theorem exists_rates_jpushW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
      {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → ω ≤ 1 → a * c ≤ 1 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlev0 M) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n)
          (b * (ω + c + (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n))) := by
  have hA : rateA = 543825737170560 := rateA_eq
  refine ⟨16 * rateA, 1037096, by rw [hA]; norm_num, by norm_num, ?_⟩
  intro Out A R _ _ 𝓜 _ M E _ _ n Wt c ω hc hω hω1 hac hN hW
  set N : ℝ := (Fintype.card (jlevelW M 0).B.L : ℝ) with hNdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hx0 : 0 ≤ rateA * c := by rw [hA]; positivity
  have h16 : (16 : ℝ) ≤ 16 ^ 2 ^ n := le_self_pow₀ (by norm_num) (by positivity)
  have hkey : 16 * (N * (rateA * c) ^ 2 ^ n) ≤ N * (16 * rateA * c) ^ 2 ^ n := by
    have e : (16 * rateA * c) ^ 2 ^ n = 16 ^ 2 ^ n * (rateA * c) ^ 2 ^ n := by
      rw [mul_assoc, mul_pow]
    rw [e]
    have : 0 ≤ N * (rateA * c) ^ 2 ^ n := by positivity
    nlinarith
  have hy : N * (rateA * c) ^ 2 ^ n ≤ 1 / 16 := by linarith
  have h := isLocallyBounded_jpushW_rateA M n Wt hc hω (by linarith) (by linarith) hW
  have hy0 : 0 ≤ 4 * N * (rateA * c) ^ 2 ^ n := by positivity
  have hu0 : 0 ≤ 2 * 259274 * c := by positivity
  have hu1 : 2 * 259274 * c ≤ 1 := by rw [hA] at hac; linarith
  refine h.mono_rate (rate2_nonneg _ hy0 (by
    have : 1 ≤ (1 + ω) * (1 + 2 * 259274 * c) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith)) (rate2_le_rate2 _ (by linarith) ?_)
  set u := 2 * 259274 * c with hu
  set y := 4 * N * (rateA * c) ^ 2 ^ n with hydef
  have e : (1 + ω) * (1 + u) * (1 + y) - 1 = ω + u + y + ω * u + ω * y + u * y + ω * u * y := by
    ring
  have hy1 : y ≤ 1 := by rw [hydef]; linarith
  have h1 : ω * u ≤ u := mul_le_of_le_one_left hu0 hω1
  have h2 : ω * y ≤ y := mul_le_of_le_one_left hy0 hω1
  have h3 : u * y ≤ y := mul_le_of_le_one_left hy0 hu1
  have h4 : ω * u * y ≤ y := by
    have : ω * u ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hy0 this
  rw [e]
  linarith

end QHam
