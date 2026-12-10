/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCodeCertificate

/-!
# Flag distinguishability for three faults from codes of the error parts

The three-fault analogue of `FTQCLean.FT.FlagCodeCertificate`. On a CSS-split code, the `X`
parts and the `Z` parts are handled separately with a *code* `ε` that turns sums into exclusive
or, such that a part with trivial syndrome lies in the stabilizer unless its code is `T`.

For three faults only two facts about the flagged errors are used: the code of the sum of the
parts of two flagged errors of the same flag event lies in a list `F` (for instance the codes of
all patterns on one face), and for two flagged errors of one fault each it lies in a shorter
list `U`. The conditions then compare these lists with the codes of the parts of low weight,
stated as `LowW ε m c`: no part of weight at most `m` has code `c`.

## Main statements

* `PauliFrame.flagErr_three_cases`: the errors compatible with flag events for three faults.
* `PauliFrame.code_ne_of_flagErr_three`: the code of the part of the sum of two such errors is
  not `T`, under the finite conditions.
* `PauliFrame.flagDistinguishable_three_of_codes`: flag distinguishability for three faults.
* `PauliFrame.lowW_two`, `PauliFrame.lowW_three`, `PauliFrame.lowW_four`, `PauliFrame.lowW_six`:
  the low-weight conditions from the codes of the parts of weight at most one and two, the
  latter looked up in a search tree (`PauliFrame.NatTree`).
-/

open Finset

namespace PauliFrame

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- **The errors compatible with flag events for three faults**: without events, of weight at
most three; with one event, a flagged error of `v` faults times an error of weight at most
`3 - v`; with two events, flagged errors of `v` and `w` faults times an error of weight at most
`3 - v - w`; with three events, three flagged errors of one fault each. -/
theorem flagErr_three_cases {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {L : List (ℕ × Λ)}
    {x : Symp ι F2} (hx : x ∈ FlagErr H L 3) :
    (L = [] ∧ Symp.weight x ≤ 3) ∨
    (∃ p, L = [p] ∧ ∃ v h r, 1 ≤ v ∧ v ≤ 3 ∧ h ∈ H p.1 p.2 v ∧ Symp.weight r ≤ 3 - v ∧
      x = h + r) ∨
    (∃ p q, L = [p, q] ∧ ∃ v w h g r, 1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ 3 ∧ h ∈ H p.1 p.2 v ∧
      g ∈ H q.1 q.2 w ∧ Symp.weight r ≤ 3 - v - w ∧ x = h + g + r) ∨
    (∃ p q s, L = [p, q, s] ∧ ∃ h g k, h ∈ H p.1 p.2 1 ∧ g ∈ H q.1 q.2 1 ∧
      k ∈ H s.1 s.2 1 ∧ x = h + g + k) := by
  rcases L with _ | ⟨p, L⟩
  · exact Or.inl ⟨rfl, hx⟩
  obtain ⟨v, h, y, hv, hvb, hh, hy, rfl⟩ := hx
  rcases L with _ | ⟨q, L⟩
  · exact Or.inr (Or.inl ⟨p, rfl, v, h, y, hv, hvb, hh, hy, rfl⟩)
  obtain ⟨w, g, y', hw, hwb, hg, hy', rfl⟩ := hy
  rcases L with _ | ⟨s, L⟩
  · refine Or.inr (Or.inr (Or.inl ⟨p, q, rfl, v, w, h, g, y', hv, hw, by omega, hh, hg, ?_, ?_⟩))
    · have : Symp.weight y' ≤ 3 - v - w := hy'
      exact this
    · rw [add_assoc]
  obtain ⟨u, k, y'', hu, hub, hk, hy'', rfl⟩ := hy'
  have hv1 : v = 1 := by omega
  have hw1 : w = 1 := by omega
  have hu1 : u = 1 := by omega
  subst hv1 hw1 hu1
  rcases L with _ | ⟨z, L⟩
  · have : y'' = 0 := Symp.weight_eq_zero.1 (Nat.le_zero.1 hy'')
    refine Or.inr (Or.inr (Or.inr ⟨p, q, s, rfl, h, g, k, hh, hg, hk, ?_⟩))
    rw [this, add_zero, add_assoc]
  · obtain ⟨v'', -, -, hv'', hvb'', -⟩ := hy''
    omega

section Codes

variable {H : ℕ → Λ → ℕ → Set (Symp ι F2)} (π : Symp ι F2 →ₗ[F2] (ι → F2))
  (ε : (ι → F2) → ℕ) (T : ℕ) (F U : List ℕ)

/-- No part of weight at most `m` has code `c`. -/
def LowW (m c : ℕ) : Prop := ∀ u : ι → F2, hammingNorm u ≤ m → ε u ≠ c

/-- The finite conditions on the codes for three faults. -/
structure CodeConditionsThree : Prop where
  /-- No events. -/
  nil : LowW ε 6 T
  /-- One event, one fault on each side. -/
  one_one : ∀ d ∈ U, LowW ε 4 (d ^^^ T)
  /-- One event, three or more faults in all. -/
  one : ∀ d ∈ F, LowW ε 3 (d ^^^ T)
  /-- Two events, one fault on each side of each. -/
  two_one_one : ∀ a ∈ U, ∀ b ∈ U, LowW ε 2 (a ^^^ b ^^^ T)
  /-- Two events, one fault on each side of the first and three or more faults in the
  second. -/
  two_one : ∀ a ∈ U, ∀ b ∈ F, LowW ε 1 (a ^^^ b ^^^ T)
  /-- Two events, three or more faults in each. -/
  two : ∀ a ∈ F, ∀ b ∈ F, a ^^^ b ≠ T
  /-- Three events. -/
  three : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a ^^^ b ^^^ c ≠ T

variable {π ε T F U}

omit [Fintype ι] in
theorem eq_xor_of_xor_eq {a c T : ℕ} (h : a ^^^ c = T) : c = a ^^^ T := by
  subst h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- **The code of the part of the sum of two errors compatible with the same flag events is not
`T`**, for three faults. -/
theorem code_ne_of_flagErr_three (hπ : ∀ v, hammingNorm (π v) ≤ Symp.weight v)
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hF : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' → ε (π h) ^^^ ε (π h') ∈ F)
    (hU : ∀ j c h h', h ∈ H j c 1 → h' ∈ H j c 1 → ε (π h) ^^^ ε (π h') ∈ U)
    (hC : CodeConditionsThree ε T F U)
    {L : List (ℕ × Λ)} {x y : Symp ι F2} (hx : x ∈ FlagErr H L 3) (hy : y ∈ FlagErr H L 3) :
    ε (π (x + y)) ≠ T := by
  have hε0 : ε 0 = 0 := by
    have h := hε 0 0
    rw [add_zero] at h
    have : ε 0 ^^^ ε 0 = 0 := Nat.xor_self _
    omega
  have hres : ∀ r r' : Symp ι F2, ∀ m, Symp.weight r + Symp.weight r' ≤ m →
      hammingNorm (π (r + r')) ≤ m := fun r r' m h =>
    (hπ _).trans ((Symp.weight_add_le r r').trans h)
  rcases flagErr_three_cases hx with ⟨rfl, hxw⟩ | ⟨p, rfl, hxp⟩ | ⟨p, q, rfl, hxpq⟩ |
      ⟨p, q, s, rfl, hxpqs⟩ <;>
    rcases flagErr_three_cases hy with ⟨hL, hyw⟩ | ⟨p', hL, hyp⟩ | ⟨p', q', hL, hypq⟩ |
      ⟨p', q', s', hL, hypqs⟩ <;>
    simp only [List.cons.injEq, List.cons_ne_nil, List.nil_eq, and_false, and_true,
      List.ne_cons_self] at hL
  · exact hC.nil _ (hres x y 6 (by omega))
  · subst hL
    obtain ⟨v, h, r, hv, hv3, hh, hr, rfl⟩ := hxp
    obtain ⟨v', h', r', hv', hv3', hh', hr', rfl⟩ := hyp
    intro heq
    rw [show h + r + (h' + r') = (h + h') + (r + r') by abel, map_add, hε, map_add, hε]
      at heq
    by_cases h11 : v = 1 ∧ v' = 1
    · obtain ⟨rfl, rfl⟩ := h11
      exact hC.one_one _ (hU _ _ _ _ hh hh') _ (hres r r' 4 (by omega))
        (eq_xor_of_xor_eq heq)
    · exact hC.one _ (hF _ _ _ _ _ _ hh hh') _ (hres r r' 3 (by omega))
        (eq_xor_of_xor_eq heq)
  · obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨v, w, h, g, r, hv, hw, hvw, hh, hg, hr, rfl⟩ := hxpq
    obtain ⟨v', w', h', g', r', hv', hw', hvw', hh', hg', hr', rfl⟩ := hypq
    intro heq
    rw [show h + g + r + (h' + g' + r') = (h + h') + (g + g') + (r + r') by abel, map_add,
      hε, map_add, hε, map_add, hε, map_add, hε] at heq
    have dh := hF _ _ _ _ _ _ hh hh'
    have dg := hF _ _ _ _ _ _ hg hg'
    by_cases h11 : v = 1 ∧ v' = 1 <;> by_cases g11 : w = 1 ∧ w' = 1
    · obtain ⟨rfl, rfl⟩ := h11
      obtain ⟨rfl, rfl⟩ := g11
      exact hC.two_one_one _ (hU _ _ _ _ hh hh') _ (hU _ _ _ _ hg hg') _
        (hres r r' 2 (by omega)) (eq_xor_of_xor_eq heq)
    · obtain ⟨rfl, rfl⟩ := h11
      exact hC.two_one _ (hU _ _ _ _ hh hh') _ dg _ (hres r r' 1 (by omega))
        (eq_xor_of_xor_eq heq)
    · obtain ⟨rfl, rfl⟩ := g11
      refine hC.two_one _ (hU _ _ _ _ hg hg') _ dh _ (hres r r' 1 (by omega)) ?_
      rw [Nat.xor_comm (ε (π g) ^^^ ε (π g'))]
      exact eq_xor_of_xor_eq heq
    · have h0 : π (r + r') = 0 := by
        have := hres r r' 0 (by omega)
        exact hammingNorm_eq_zero.1 (Nat.le_zero.1 this)
      rw [h0, hε0, Nat.xor_zero] at heq
      exact hC.two _ dh _ dg heq
  · obtain ⟨rfl, rfl, rfl⟩ := hL
    obtain ⟨h, g, k, hh, hg, hk, rfl⟩ := hxpqs
    obtain ⟨h', g', k', hh', hg', hk', rfl⟩ := hypqs
    intro heq
    rw [show h + g + k + (h' + g' + k') = (h + h') + (g + g') + (k + k') by abel, map_add,
      hε, map_add, hε, map_add, hε, map_add, hε, map_add, hε] at heq
    exact hC.three _ (hU _ _ _ _ hh hh') _ (hU _ _ _ _ hg hg') _ (hU _ _ _ _ hk hk') heq

end Codes

/-! ### Parts of low weight -/

/-- A part of weight at most `a + b` is a sum of parts of weight at most `a` and `b`. -/
theorem exists_add_of_hammingNorm_le {u : ι → F2} {a b : ℕ}
    (hu : hammingNorm u ≤ a + b) :
    ∃ u₁ u₂ : ι → F2, u = u₁ + u₂ ∧ hammingNorm u₁ ≤ a ∧ hammingNorm u₂ ≤ b := by
  classical
  set s := univ.filter fun i => u i ≠ 0 with hs
  have hcard : s.card = hammingNorm u := rfl
  by_cases ha : s.card ≤ a
  · exact ⟨u, 0, by rw [add_zero], by omega, by simp⟩
  obtain ⟨s₁, hs₁, hc₁⟩ := Finset.exists_subset_card_eq (show a ≤ s.card by omega)
  refine ⟨fun i => if i ∈ s₁ then u i else 0, fun i => if i ∈ s₁ then 0 else u i, ?_, ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ s₁ <;> simp [hi]
  · refine (Finset.card_le_card fun i hi => ?_).trans hc₁.le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra h
    simp [h] at hi
  · have hsub : (univ.filter fun i => (if i ∈ s₁ then 0 else u i) ≠ 0) ⊆ s \ s₁ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases h : i ∈ s₁
      · simp [h] at hi
      · simp only [h, ↓reduceIte] at hi
        exact Finset.mem_sdiff.2 ⟨by simp [hs, hi], h⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sdiff_of_subset hs₁]
    omega

/-- A binary search tree of natural numbers. -/
inductive NatTree where
  /-- The empty tree. -/
  | leaf : NatTree
  /-- A node with a left subtree, a key and a right subtree. -/
  | node : NatTree → ℕ → NatTree → NatTree

/-- Lookup in a binary search tree. -/
def NatTree.mem : NatTree → ℕ → Bool
  | .leaf, _ => false
  | .node l k r, n => if n < k then l.mem n else if k < n then r.mem n else true

section Low

variable {ε : (ι → F2) → ℕ} {Y₁ Y₂ : List ℕ} {t : NatTree}

theorem lowW_mono {m m' c : ℕ} (h : LowW ε m' c) (hm : m ≤ m') : LowW ε m c :=
  fun u hu => h u (hu.trans hm)

/-- Weight at most two: the code is not in the tree of the codes of weight at most two. -/
theorem lowW_two (ht : ∀ u : ι → F2, hammingNorm u ≤ 2 → t.mem (ε u) = true) {c : ℕ}
    (h : t.mem c = false) : LowW ε 2 c := by
  intro u hu heq
  have := ht u hu
  rw [heq, h] at this
  exact Bool.false_ne_true this

/-- Weight at most three, split as one plus two. -/
theorem lowW_three (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hY₁ : ∀ u : ι → F2, hammingNorm u ≤ 1 → ε u ∈ Y₁)
    (ht : ∀ u : ι → F2, hammingNorm u ≤ 2 → t.mem (ε u) = true) {c : ℕ}
    (h : ∀ a ∈ Y₁, t.mem (a ^^^ c) = false) : LowW ε 3 c := by
  intro u hu heq
  obtain ⟨u₁, u₂, rfl, h₁, h₂⟩ := exists_add_of_hammingNorm_le (a := 1) (b := 2) hu
  rw [hε] at heq
  have := ht u₂ h₂
  rw [eq_xor_of_xor_eq heq, h _ (hY₁ u₁ h₁)] at this
  exact Bool.false_ne_true this

/-- Weight at most four, split as two plus two. -/
theorem lowW_four (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hY₂ : ∀ u : ι → F2, hammingNorm u ≤ 2 → ε u ∈ Y₂)
    (ht : ∀ u : ι → F2, hammingNorm u ≤ 2 → t.mem (ε u) = true) {c : ℕ}
    (h : ∀ a ∈ Y₂, t.mem (a ^^^ c) = false) : LowW ε 4 c := by
  intro u hu heq
  obtain ⟨u₁, u₂, rfl, h₁, h₂⟩ := exists_add_of_hammingNorm_le (a := 2) (b := 2) hu
  rw [hε] at heq
  have := ht u₂ h₂
  rw [eq_xor_of_xor_eq heq, h _ (hY₂ u₁ h₁)] at this
  exact Bool.false_ne_true this

/-- Weight at most six, split as two plus two plus two. -/
theorem lowW_six (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hY₂ : ∀ u : ι → F2, hammingNorm u ≤ 2 → ε u ∈ Y₂)
    (ht : ∀ u : ι → F2, hammingNorm u ≤ 2 → t.mem (ε u) = true) {c : ℕ}
    (h : ∀ a ∈ Y₂, ∀ b ∈ Y₂, t.mem (a ^^^ b ^^^ c) = false) : LowW ε 6 c := by
  intro u hu heq
  obtain ⟨u₁, u', rfl, h₁, h'⟩ := exists_add_of_hammingNorm_le (a := 2) (b := 4) hu
  obtain ⟨u₂, u₃, rfl, h₂, h₃⟩ := exists_add_of_hammingNorm_le (a := 2) (b := 2) h'
  rw [hε, hε, ← Nat.xor_assoc] at heq
  have := ht u₃ h₃
  rw [eq_xor_of_xor_eq heq, h _ (hY₂ u₁ h₁) _ (hY₂ u₂ h₂)] at this
  exact Bool.false_ne_true this

end Low

/-- **Flag distinguishability for three faults from codes.** On a CSS-split code, if the codes
of the `X` parts and of the `Z` parts satisfy the finite conditions for three faults, and a part
with trivial syndrome whose code is not `T` lies in the stabilizer, then two errors compatible
with the same flag events and the same syndrome differ by a stabilizer. -/
theorem flagDistinguishable_three_of_codes {V : Submodule F2 (Symp ι F2)} (hS : IsCSSSplit V)
    {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {εx εz : (ι → F2) → ℕ} {Tx Tz : ℕ}
    {Fx Ux Fz Uz : List ℕ}
    (hεx : ∀ u v, εx (u + v) = εx u ^^^ εx v) (hεz : ∀ u v, εz (u + v) = εz u ^^^ εz v)
    (hFx : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      εx (Symp.x h) ^^^ εx (Symp.x h') ∈ Fx)
    (hUx : ∀ j c h h', h ∈ H j c 1 → h' ∈ H j c 1 → εx (Symp.x h) ^^^ εx (Symp.x h') ∈ Ux)
    (hFz : ∀ j c v v' h h', h ∈ H j c v → h' ∈ H j c v' →
      εz (Symp.z h) ^^^ εz (Symp.z h') ∈ Fz)
    (hUz : ∀ j c h h', h ∈ H j c 1 → h' ∈ H j c 1 → εz (Symp.z h) ^^^ εz (Symp.z h') ∈ Uz)
    (hCx : CodeConditionsThree εx Tx Fx Ux) (hCz : CodeConditionsThree εz Tz Fz Uz)
    (hlogx : ∀ u, Symp.mk u 0 ∈ Symp.dual V → εx u ≠ Tx → Symp.mk u 0 ∈ V)
    (hlogz : ∀ u, Symp.mk 0 u ∈ Symp.dual V → εz u ≠ Tz → Symp.mk 0 u ∈ V) :
    FlagDistinguishable V H 3 := by
  intro L x y hx hy hxy
  obtain ⟨hdx, hdz⟩ := hS.mem_dual _ hxy
  refine (hS.mem _).2 ⟨hlogx _ hdx ?_, hlogz _ hdz ?_⟩
  · exact code_ne_of_flagErr_three (π := Symp.x) hammingNorm_x_le_weight hεx hFx hUx hCx hx hy
  · exact code_ne_of_flagErr_three (π := Symp.z) hammingNorm_z_le_weight' hεz hFz hUz hCz hx hy

end PauliFrame
