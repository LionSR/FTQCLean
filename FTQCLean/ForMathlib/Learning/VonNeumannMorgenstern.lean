/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The von Neumann–Morgenstern expected utility theorem

A *lottery* over a finite set `X` of outcomes is a probability vector `L : X → ℝ`; the mixture
`mix a L M = a L + (1 - a) M` is again a lottery. A preference `R L M` ("`M` is weakly preferred
to `L`") on lotteries is a *vNM preference* (`VonNeumannMorgenstern.IsVNM`) when it is

* **complete** and **transitive**,
* **independent**: for `0 < a ≤ 1`, `L ≼ M ↔ mix a L N ≼ mix a M N`,
* **continuous** (Archimedean): if `L ≺ M ≺ N`, some nontrivial mixtures of `L` and `N` are
  strictly worse and strictly better than `M`.

**Theorem** (`VonNeumannMorgenstern.exists_utility`; von Neumann–Morgenstern 1944). A vNM
preference is represented by expected utility: there is `u : X → ℝ` with
`L ≼ M ↔ ∑ₓ L x u x ≤ ∑ₓ M x u x`.

**Proof.** Take a best and a worst sure outcome `B`, `W`; every lottery lies between them
(`VonNeumannMorgenstern.between`, by `VonNeumannMorgenstern.convex_induction`: every lottery is
built from sure outcomes by binary mixtures). If `W ≺ B`, the mixtures `mix t B W` strictly
improve with `t` (`VonNeumannMorgenstern.mono`), and each lottery `L` is indifferent to exactly
one of them, `mix (U L) B W` (`VonNeumannMorgenstern.solve`, by a supremum argument using
continuity). Independence makes `U` affine under mixtures (`VonNeumannMorgenstern.U_mix`), hence
`U L = ∑ₓ L x U (δ x)`.

## References

* J. von Neumann, O. Morgenstern, *Theory of Games and Economic Behavior*, 1944.
* D. M. Kreps, *Notes on the Theory of Choice*, Westview Press (1988), Ch. 5.
-/

open Finset

namespace VonNeumannMorgenstern

variable {X : Type*}

/-- The mixture `a L + (1 - a) M`. -/
def mix (a : ℝ) (L M : X → ℝ) : X → ℝ := fun x => a * L x + (1 - a) * M x

theorem mix_one (L M : X → ℝ) : mix 1 L M = L := by funext x; simp [mix]

theorem mix_zero (L M : X → ℝ) : mix 0 L M = M := by funext x; simp [mix]

theorem mix_self (a : ℝ) (L : X → ℝ) : mix a L L = L := by funext x; simp only [mix]; ring

theorem mix_comm (a : ℝ) (L M : X → ℝ) : mix a L M = mix (1 - a) M L := by
  funext x; simp only [mix]; ring

theorem mix_mix (c a b : ℝ) (B W : X → ℝ) :
    mix c (mix a B W) (mix b B W) = mix (c * a + (1 - c) * b) B W := by
  funext x; simp only [mix]; ring

variable [Fintype X]

/-- A probability vector on `X`. -/
def IsLot (L : X → ℝ) : Prop := (∀ x, 0 ≤ L x) ∧ ∑ x, L x = 1

theorem isLot_mix {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {L M : X → ℝ} (hL : IsLot L)
    (hM : IsLot M) : IsLot (mix a L M) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold mix; have := hL.1 x; have := hM.1 x; nlinarith
  · simp only [mix, sum_add_distrib, ← mul_sum, hL.2, hM.2]; ring

variable [DecidableEq X]

/-- The sure outcome `x`. -/
def δ (x : X) : X → ℝ := fun y => if y = x then 1 else 0

theorem isLot_δ (x : X) : IsLot (δ x) :=
  ⟨fun y => by unfold δ; split_ifs <;> norm_num, by simp [δ]⟩

/-- **Convex induction**: a property of lotteries holding for sure outcomes and preserved by
binary mixtures holds for all lotteries. -/
theorem convex_induction (P : (X → ℝ) → Prop) (hδ : ∀ x, P (δ x))
    (hmix : ∀ a L M, IsLot L → IsLot M → 0 ≤ a → a ≤ 1 → P L → P M → P (mix a L M)) :
    ∀ L, IsLot L → P L := by
  intro L hL
  induction h : (univ.filter fun x => L x ≠ 0).card using Nat.strong_induction_on
    generalizing L with
  | _ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, L x ≠ 0 := by
      by_contra hcon
      simp only [ne_eq, not_exists, not_not] at hcon
      have := hL.2; simp [hcon] at this
    have hle : L x ≤ 1 := hL.2 ▸ single_le_sum (fun y _ => hL.1 y) (mem_univ x)
    have hrest : ∑ y ∈ univ.erase x, L y = 1 - L x := by
      rw [← hL.2, ← add_sum_erase univ L (mem_univ x)]; ring
    rcases hle.lt_or_eq with hlt | heq
    · -- split off the outcome `x`
      set L' : X → ℝ := fun y => if y = x then 0 else L y / (1 - L x)
      have hpos : 0 < 1 - L x := by linarith
      have hL' : IsLot L' := by
        refine ⟨fun y => ?_, ?_⟩
        · simp only [L']; split_ifs
          · exact le_rfl
          · exact div_nonneg (hL.1 y) hpos.le
        · rw [← add_sum_erase univ L' (mem_univ x)]
          simp only [L', ite_true, zero_add]
          rw [sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy), ← sum_div, hrest,
            div_self hpos.ne']
      have hsplit : L = mix (L x) (δ x) L' := by
        funext y
        simp only [mix, δ, L']
        split_ifs with hy
        · subst hy; ring
        · field_simp; ring
      have hcard : (univ.filter fun y => L' y ≠ 0).card < k := by
        rw [← h]
        refine card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
        · simp only [mem_filter, mem_univ, true_and, L'] at hy ⊢
          split_ifs at hy with hyx
          · exact absurd rfl hy
          · intro h0; rw [h0, zero_div] at hy; exact hy rfl
        · have := hsub (by simp [hx] : x ∈ univ.filter fun y => L y ≠ 0)
          simp [L'] at this
      rw [hsplit]
      exact hmix _ _ _ (isLot_δ x) hL' (hL.1 x) hle (hδ x) (ih _ hcard L' hL' rfl)
    · -- a sure outcome
      have hzero : ∀ y ∈ univ.erase x, L y = 0 := by
        rw [heq, sub_self] at hrest
        exact (sum_eq_zero_iff_of_nonneg fun y _ => hL.1 y).1 hrest
      have : L = δ x := by
        funext y
        simp only [δ]
        split_ifs with hy
        · rw [hy, heq]
        · exact hzero y (mem_erase.2 ⟨hy, mem_univ y⟩)
      rw [this]; exact hδ x

/-! ### Preferences -/

/-- Strict preference. -/
def Lt (R : (X → ℝ) → (X → ℝ) → Prop) (L M : X → ℝ) : Prop := R L M ∧ ¬R M L

/-- A *von Neumann–Morgenstern preference* on lotteries; `R L M` reads "`M` is weakly
preferred to `L`". -/
structure IsVNM (R : (X → ℝ) → (X → ℝ) → Prop) : Prop where
  total : ∀ L M, IsLot L → IsLot M → R L M ∨ R M L
  trans : ∀ L M N, R L M → R M N → R L N
  indep : ∀ a L M N, IsLot L → IsLot M → IsLot N → 0 < a → a ≤ 1 →
    (R L M ↔ R (mix a L N) (mix a M N))
  cont : ∀ L M N, IsLot L → IsLot M → IsLot N → Lt R L M → Lt R M N →
    ∃ a b, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ Lt R (mix a N L) M ∧ Lt R M (mix b N L)

variable {R : (X → ℝ) → (X → ℝ) → Prop}

namespace IsVNM

omit [DecidableEq X] in
theorem refl (hR : IsVNM R) {L : X → ℝ} (hL : IsLot L) : R L L :=
  (hR.total L L hL hL).elim id id

omit [DecidableEq X] in
theorem lt_of_not (hR : IsVNM R) {L M : X → ℝ} (hL : IsLot L) (hM : IsLot M)
    (h : ¬R M L) : Lt R L M :=
  ⟨(hR.total L M hL hM).resolve_right h, h⟩

omit [DecidableEq X] in
theorem mix_left (hR : IsVNM R) {L L' M : X → ℝ} (hL : IsLot L) (hL' : IsLot L')
    (hM : IsLot M) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : R L L') :
    R (mix a L M) (mix a L' M) := by
  rcases h0.lt_or_eq with ha | rfl
  · exact (hR.indep a L L' M hL hL' hM ha h1).1 h
  · rw [mix_zero, mix_zero]; exact hR.refl hM

omit [DecidableEq X] in
/-- Mixing preserves weak preference in both arguments. -/
theorem mix_le (hR : IsVNM R) {L L' M M' : X → ℝ} (hL : IsLot L) (hL' : IsLot L')
    (hM : IsLot M) (hM' : IsLot M') {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (h : R L L')
    (h' : R M M') : R (mix a L M) (mix a L' M') := by
  refine hR.trans _ _ _ (hR.mix_left hL hL' hM h0 h1 h) ?_
  rw [mix_comm a L' M, mix_comm a L' M']
  exact hR.mix_left hM hM' hL' (by linarith) (by linarith) h'

omit [DecidableEq X] in
theorem lt_mix_left (hR : IsVNM R) {L L' M : X → ℝ} (hL : IsLot L) (hL' : IsLot L')
    (hM : IsLot M) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (h : Lt R L L') :
    Lt R (mix a L M) (mix a L' M) :=
  ⟨(hR.indep a L L' M hL hL' hM h0 h1).1 h.1,
    fun h' => h.2 ((hR.indep a L' L M hL' hL hM h0 h1).2 h')⟩

/-- Every lottery lies between the best and the worst sure outcome. -/
theorem between (hR : IsVNM R) {B W : X → ℝ} (hB : IsLot B) (hW : IsLot W)
    (hb : ∀ x, R (δ x) B) (hw : ∀ x, R W (δ x)) : ∀ L, IsLot L → R W L ∧ R L B := by
  refine convex_induction _ (fun x => ⟨hw x, hb x⟩)
    fun a L M hL hM h0 h1 hPL hPM => ⟨?_, ?_⟩
  · have := hR.mix_le hW hL hW hM h0 h1 hPL.1 hPM.1
    rwa [mix_self] at this
  · have := hR.mix_le hL hB hM hB h0 h1 hPL.2 hPM.2
    rwa [mix_self] at this

omit [DecidableEq X] in
/-- The mixtures `mix t B W` strictly improve with `t`. -/
theorem lt_mix (hR : IsVNM R) {B W : X → ℝ} (hB : IsLot B) (hW : IsLot W)
    (hWB : Lt R W B) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Lt R (mix s B W) (mix t B W) := by
  have hs1 : s < 1 := by linarith
  have hPs : IsLot (mix s B W) := isLot_mix hs hs1.le hB hW
  have h1 : Lt R (mix s B W) B := by
    have := hR.lt_mix_left hW hB hB (a := 1 - s) (by linarith) (by linarith) hWB
    rwa [mix_self, ← mix_comm] at this
  set γ := (t - s) / (1 - s) with hγ
  have hγ0 : 0 < γ := div_pos (by linarith) (by linarith)
  have hγ1 : γ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have := hR.lt_mix_left hPs hB hPs hγ0 hγ1 h1
  rw [mix_self] at this
  have e : mix γ B (mix s B W) = mix t B W := by
    funext x
    simp only [mix, hγ]
    field_simp
    ring
  rwa [e] at this

omit [DecidableEq X] in
theorem mix_le_iff (hR : IsVNM R) {B W : X → ℝ} (hB : IsLot B) (hW : IsLot W)
    (hWB : Lt R W B) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    R (mix s B W) (mix t B W) ↔ s ≤ t := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    exact (hR.lt_mix hB hW hWB ht0 hlt hs1).2 h
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (hR.lt_mix hB hW hWB hs0 h ht1).1
    · exact hR.refl (isLot_mix hs0 hs1 hB hW)

omit [DecidableEq X] in
/-- Every lottery is indifferent to some mixture of the best and the worst outcome. -/
theorem solve (hR : IsVNM R) {B W : X → ℝ} (hB : IsLot B) (hW : IsLot W)
    (hWB : Lt R W B) (hbet : ∀ L, IsLot L → R W L ∧ R L B) (L : X → ℝ) (hL : IsLot L) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ R L (mix t B W) ∧ R (mix t B W) L := by
  by_cases hLW : R L W
  · exact ⟨0, le_rfl, zero_le_one, by rwa [mix_zero], by rw [mix_zero]; exact (hbet L hL).1⟩
  by_cases hBL : R B L
  · exact ⟨1, zero_le_one, le_rfl, by rw [mix_one]; exact (hbet L hL).2, by rwa [mix_one]⟩
  have hWL : Lt R W L := ⟨(hbet L hL).1, hLW⟩
  have hLB : Lt R L B := ⟨(hbet L hL).2, hBL⟩
  let S : Set ℝ := {t | 0 ≤ t ∧ t ≤ 1 ∧ R (mix t B W) L}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one, by rw [mix_zero]; exact hWL.1⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.2.1⟩
  have hα0 : 0 ≤ sSup S := le_csSup hbdd h0S
  have hα1 : sSup S ≤ 1 := csSup_le hne fun t ht => ht.2.1
  have hPα := isLot_mix hα0 hα1 hB hW
  refine ⟨sSup S, hα0, hα1, ?_, ?_⟩
  · by_contra hcon
    have hlt : Lt R (mix (sSup S) B W) L := hR.lt_of_not hPα hL hcon
    have hα1' : sSup S < 1 := by
      rcases hα1.lt_or_eq with h | h
      · exact h
      · rw [h, mix_one] at hlt; exact absurd hLB.1 hlt.2
    obtain ⟨a, b, ha0, ha1, -, -, hlt', -⟩ := hR.cont _ _ _ hPα hL hB hlt hLB
    have e : mix a B (mix (sSup S) B W) = mix (a + (1 - a) * sSup S) B W := by
      funext x; simp only [mix]; ring
    rw [e] at hlt'
    have hmem : a + (1 - a) * sSup S ∈ S :=
      ⟨by nlinarith, by nlinarith, hlt'.1⟩
    have := le_csSup hbdd hmem
    nlinarith
  · by_contra hcon
    have hlt : Lt R L (mix (sSup S) B W) := hR.lt_of_not hL hPα hcon
    have hα0' : 0 < sSup S := by
      rcases hα0.lt_or_eq with h | h
      · exact h
      · rw [← h, mix_zero] at hlt; exact absurd hWL.1 hlt.2
    obtain ⟨a, b, -, -, hb0, hb1, -, hlt'⟩ := hR.cont _ _ _ hW hL hPα hWL hlt
    have e : mix b (mix (sSup S) B W) W = mix (b * sSup S) B W := by
      funext x; simp only [mix]; ring
    rw [e] at hlt'
    obtain ⟨s, hs, hbs⟩ := exists_lt_of_lt_csSup hne (show b * sSup S < sSup S by nlinarith)
    have hmono := hR.lt_mix hB hW hWB (mul_nonneg hb0.le hα0) hbs hs.2.1
    exact hlt'.2 (hR.trans _ _ _ hmono.1 hs.2.2)

omit [DecidableEq X] in
/-- The representation theorem once a strictly better outcome `B` than `W` bounds all
lotteries. -/
theorem utility_of_lt (hR : IsVNM R) {B W : X → ℝ} (hB : IsLot B) (hW : IsLot W)
    (hWB : Lt R W B) (hbet : ∀ L, IsLot L → R W L ∧ R L B) :
    ∃ u : X → ℝ, ∀ L M, IsLot L → IsLot M →
      (R L M ↔ ∑ x, L x * u x ≤ ∑ x, M x * u x) := by
  classical
  choose! U hU0 hU1 hUl hUr using hR.solve hB hW hWB hbet
  have huniq : ∀ L t, IsLot L → 0 ≤ t → t ≤ 1 → R L (mix t B W) → R (mix t B W) L →
      U L = t := by
    intro L t hL ht0 ht1 h1 h2
    have hiff := hR.mix_le_iff hB hW hWB (hU0 L hL) (hU1 L hL) ht0 ht1
    have hiff' := hR.mix_le_iff hB hW hWB ht0 ht1 (hU0 L hL) (hU1 L hL)
    exact le_antisymm (hiff.1 (hR.trans _ _ _ (hUr L hL) h1))
      (hiff'.1 (hR.trans _ _ _ h2 (hUl L hL)))
  have hlin : ∀ a L M, IsLot L → IsLot M → 0 ≤ a → a ≤ 1 →
      U (mix a L M) = a * U L + (1 - a) * U M := by
    intro a L M hL hM h0 h1
    have e := mix_mix a (U L) (U M) B W
    have hPL := isLot_mix (hU0 L hL) (hU1 L hL) hB hW
    have hPM := isLot_mix (hU0 M hM) (hU1 M hM) hB hW
    have := hU0 L hL; have := hU1 L hL; have := hU0 M hM; have := hU1 M hM
    apply huniq _ _ (isLot_mix h0 h1 hL hM) (by nlinarith) (by nlinarith)
    · rw [← e]; exact hR.mix_le hL hPL hM hPM h0 h1 (hUl L hL) (hUl M hM)
    · rw [← e]; exact hR.mix_le hPL hL hPM hM h0 h1 (hUr L hL) (hUr M hM)
  have hsum : ∀ L, IsLot L → U L = ∑ x, L x * U (δ x) := by
    refine convex_induction _ (fun x => ?_) fun a L M hL hM h0 h1 hPL hPM => ?_
    · simp [δ]
    · rw [hlin a L M hL hM h0 h1, hPL, hPM, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [mix]
      ring
  refine ⟨fun x => U (δ x), fun L M hL hM => ?_⟩
  rw [← hsum L hL, ← hsum M hM,
    ← hR.mix_le_iff hB hW hWB (hU0 L hL) (hU1 L hL) (hU0 M hM) (hU1 M hM)]
  exact ⟨fun h => hR.trans _ _ _ (hUr L hL) (hR.trans _ _ _ h (hUl M hM)),
    fun h => hR.trans _ _ _ (hUl L hL) (hR.trans _ _ _ h (hUr M hM))⟩

end IsVNM

omit [Fintype X] [DecidableEq X] in
/-- A total transitive relation on a finite nonempty type has a greatest element. -/
theorem exists_best [Finite X] [Nonempty X] (T : X → X → Prop)
    (htot : ∀ x y, T x y ∨ T y x) (htr : ∀ x y z, T x y → T y z → T x z) :
    ∃ b, ∀ x, T x b := by
  have := Fintype.ofFinite X
  classical
  suffices ∀ s : Finset X, s.Nonempty → ∃ b, ∀ x ∈ s, T x b by
    obtain ⟨b, hb⟩ := this univ univ_nonempty
    exact ⟨b, fun x => hb x (mem_univ x)⟩
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, fun x hx => ?_⟩
      rw [insert_empty_eq, mem_singleton] at hx
      rw [hx]
      exact (htot a a).elim id id
    obtain ⟨b, hb⟩ := ih hne
    rcases htot a b with h | h
    · refine ⟨b, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact h
      · exact hb x hx
    · refine ⟨a, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact (htot x x).elim id id
      · exact htr _ _ _ (hb x hx) h

omit [DecidableEq X] in
/-- **The von Neumann–Morgenstern expected utility theorem.** A complete, transitive,
independent and continuous preference on lotteries over a finite set is represented by
expected utility. -/
theorem exists_utility (hR : IsVNM R) :
    ∃ u : X → ℝ, ∀ L M, IsLot L → IsLot M →
      (R L M ↔ ∑ x, L x * u x ≤ ∑ x, M x * u x) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨0, fun L M hL _ => ?_⟩
    have := hL.2
    simp at this
  obtain ⟨b, hb⟩ := exists_best (fun x y => R (δ x) (δ y))
    (fun x y => hR.total _ _ (isLot_δ x) (isLot_δ y)) fun x y z => hR.trans _ _ _
  obtain ⟨w, hw⟩ := exists_best (fun x y => R (δ y) (δ x))
    (fun x y => hR.total _ _ (isLot_δ y) (isLot_δ x)) fun x y z h1 h2 => hR.trans _ _ _ h2 h1
  have hbet := hR.between (isLot_δ b) (isLot_δ w) hb hw
  by_cases hBW : R (δ b) (δ w)
  · refine ⟨0, fun L M hL hM => ?_⟩
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, le_refl, iff_true]
    exact hR.trans _ _ _ (hbet L hL).2 (hR.trans _ _ _ hBW (hbet M hM).1)
  · exact hR.utility_of_lt (isLot_δ b) (isLot_δ w) ⟨(hbet _ (isLot_δ b)).1, hBW⟩ hbet

end VonNeumannMorgenstern
