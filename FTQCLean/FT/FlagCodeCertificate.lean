/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCSS
import FTQCLean.FT.FlagShorEC

/-!
# Flag distinguishability for two faults from codes of the error parts

`FlagDistinguishable V H 2` asks that two errors compatible with the same flag events and with
the same syndrome differ by a stabilizer. On a CSS-split code this splits into the `X` parts and
the `Z` parts. For each part we use a *code*: a map `ε` from the part to natural numbers that
turns sums into exclusive or (for instance the syndrome and a parity, packed in binary), such
that a part with trivial syndrome lies in the stabilizer unless its code is a fixed value `T`.
Then distinguishability follows from finite conditions on lists of codes: the codes of the parts
of the errors of weight at most one and two (`Y₁`, `Y₂`) and of the flagged errors
(`P j c v`). These conditions are checked by evaluation for a concrete code.

## Main statements

* `PauliFrame.flagErr_two_cases`: the errors compatible with flag events for two faults.
* `PauliFrame.code_ne_of_flagErr_two`: the code of the part of the sum of two such errors is not
  `T`, under the finite conditions.
* `PauliFrame.flagDistinguishable_two_of_codes`: flag distinguishability for two faults.
-/

open Finset

namespace PauliFrame

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- **The errors compatible with flag events for two faults**: without events, of weight at most
two; with one event, a flagged error of one fault times an error of weight at most one, or a
flagged error of two faults; with two events, two flagged errors of one fault each. -/
theorem flagErr_two_cases {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {L : List (ℕ × Λ)}
    {x : Symp ι F2} (hx : x ∈ FlagErr H L 2) :
    (L = [] ∧ Symp.weight x ≤ 2) ∨
    (∃ p, L = [p] ∧ ((∃ h ∈ H p.1 p.2 1, ∃ y, Symp.weight y ≤ 1 ∧ x = h + y) ∨
      x ∈ H p.1 p.2 2)) ∨
    (∃ p q, L = [p, q] ∧ ∃ h ∈ H p.1 p.2 1, ∃ h' ∈ H q.1 q.2 1, x = h + h') := by
  rcases L with _ | ⟨p, L⟩
  · exact Or.inl ⟨rfl, hx⟩
  obtain ⟨v, h, y, hv, hvb, hh, hy, rfl⟩ := hx
  rcases L with _ | ⟨q, L⟩
  · refine Or.inr (Or.inl ⟨p, rfl, ?_⟩)
    have hy' : Symp.weight y ≤ 2 - v := hy
    rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
    · exact Or.inl ⟨h, hh, y, hy', rfl⟩
    · have : y = 0 := Symp.weight_eq_zero.1 (by omega)
      rw [this, add_zero]
      exact Or.inr hh
  · obtain ⟨v', h', y', hv', hvb', hh', hy', rfl⟩ := hy
    have hv1 : v = 1 := by omega
    have hv'1 : v' = 1 := by omega
    subst hv1 hv'1
    rcases L with _ | ⟨r, L⟩
    · have : y' = 0 := Symp.weight_eq_zero.1 (Nat.le_zero.1 hy')
      refine Or.inr (Or.inr ⟨p, q, rfl, h, hh, h', hh', ?_⟩)
      rw [this, add_zero]
    · obtain ⟨v'', -, -, hv'', hvb'', -⟩ := hy'
      omega

section Codes

variable {H : ℕ → Λ → ℕ → Set (Symp ι F2)} (π : Symp ι F2 →ₗ[F2] (ι → F2))
  (ε : (ι → F2) → ℕ) (T : ℕ) (Y₁ Y₂ : List ℕ) (P : ℕ → Λ → ℕ → List ℕ)

/-- The finite conditions on the codes: two errors compatible with the same flag events never
differ by a part with code `T`. -/
structure CodeConditions : Prop where
  /-- No events. -/
  nil : ∀ a ∈ Y₂, ∀ b ∈ Y₂, a ^^^ b ≠ T
  /-- One event, one fault on each side. -/
  one_one : ∀ j c, ∀ a ∈ P j c 1, ∀ b ∈ P j c 1, a ^^^ b ^^^ T ∉ Y₂
  /-- One event, one fault on one side and two on the other. -/
  one_two : ∀ j c, ∀ a ∈ P j c 1, ∀ b ∈ P j c 2, a ^^^ b ^^^ T ∉ Y₁
  /-- One event, two faults on each side. -/
  two_two : ∀ j c, ∀ a ∈ P j c 2, ∀ b ∈ P j c 2, a ^^^ b ≠ T
  /-- Two events. -/
  pair : ∀ j c j' c', ∀ a ∈ P j c 1, ∀ b ∈ P j c 1, ∀ a' ∈ P j' c' 1,
    a ^^^ b ^^^ a' ^^^ T ∉ P j' c' 1

variable {π ε T Y₁ Y₂ P}

omit [Fintype ι] in
theorem xor_eq_of_one_one {a b c d T : ℕ} (h : a ^^^ c ^^^ (b ^^^ d) = T) :
    a ^^^ b ^^^ T = c ^^^ d := by
  subst h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

omit [Fintype ι] in
theorem xor_eq_of_one_two {a b c T : ℕ} (h : a ^^^ c ^^^ b = T) : a ^^^ b ^^^ T = c := by
  subst h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

omit [Fintype ι] in
theorem xor_eq_of_two_one {a b c T : ℕ} (h : b ^^^ (a ^^^ c) = T) : a ^^^ b ^^^ T = c := by
  subst h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

omit [Fintype ι] in
theorem xor_eq_of_pair {a b c d T : ℕ} (h : a ^^^ c ^^^ (b ^^^ d) = T) :
    a ^^^ b ^^^ c ^^^ T = d := by
  subst h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

/-- **The code of the part of the sum of two errors compatible with the same flag events is not
`T`.** -/
theorem code_ne_of_flagErr_two (hπ : ∀ v, hammingNorm (π v) ≤ Symp.weight v)
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v) (hY₁ : ∀ u, hammingNorm u ≤ 1 → ε u ∈ Y₁)
    (hY₂ : ∀ u, hammingNorm u ≤ 2 → ε u ∈ Y₂)
    (hP : ∀ j c v h, h ∈ H j c v → ε (π h) ∈ P j c v) (hC : CodeConditions T Y₁ Y₂ P)
    {L : List (ℕ × Λ)} {x y : Symp ι F2} (hx : x ∈ FlagErr H L 2) (hy : y ∈ FlagErr H L 2) :
    ε (π (x + y)) ≠ T := by
  have hY₂' : ∀ u v : Symp ι F2, Symp.weight u ≤ 1 → Symp.weight v ≤ 1 →
      ε (π u + π v) ∈ Y₂ := fun u v hu hv => by
    rw [← map_add]
    exact hY₂ _ ((hπ _).trans ((Symp.weight_add_le u v).trans (by omega)))
  rcases flagErr_two_cases hx with ⟨rfl, hxw⟩ | ⟨p, rfl, hxp⟩ | ⟨p, q, rfl, hxpq⟩ <;>
    rcases flagErr_two_cases hy with ⟨hL, hyw⟩ | ⟨p', hL, hyp⟩ | ⟨p', q', hL, hypq⟩ <;>
    simp only [List.cons.injEq, List.cons_ne_nil, List.nil_eq, and_false, and_true,
      List.ne_cons_self] at hL
  · rw [map_add, hε]
    exact hC.nil _ (hY₂ _ ((hπ _).trans hxw)) _ (hY₂ _ ((hπ _).trans hyw))
  · subst hL
    intro heq
    rcases hxp with ⟨h, hh, u, hu, rfl⟩ | hx2 <;> rcases hyp with ⟨h', hh', u', hu', rfl⟩ | hy2
    · rw [map_add, map_add, map_add, hε, hε, hε] at heq
      refine hC.one_one _ _ _ (hP _ _ _ _ hh) _ (hP _ _ _ _ hh') ?_
      rw [xor_eq_of_one_one heq, ← hε]
      exact hY₂' u u' hu hu'
    · rw [map_add, map_add, hε, hε] at heq
      refine hC.one_two _ _ _ (hP _ _ _ _ hh) _ (hP _ _ _ _ hy2) ?_
      rw [xor_eq_of_one_two heq]
      exact hY₁ _ ((hπ _).trans hu)
    · rw [map_add, map_add, hε, hε] at heq
      refine hC.one_two _ _ _ (hP _ _ _ _ hh') _ (hP _ _ _ _ hx2) ?_
      rw [xor_eq_of_two_one heq]
      exact hY₁ _ ((hπ _).trans hu')
    · rw [map_add, hε] at heq
      exact hC.two_two _ _ _ (hP _ _ _ _ hx2) _ (hP _ _ _ _ hy2) heq
  · obtain ⟨rfl, rfl⟩ := hL
    intro heq
    obtain ⟨h₁, hh₁, h₁', hh₁', rfl⟩ := hxpq
    obtain ⟨h₂, hh₂, h₂', hh₂', rfl⟩ := hypq
    rw [map_add, map_add, map_add, hε, hε, hε] at heq
    exact hC.pair _ _ _ _ _ (hP _ _ _ _ hh₁) _ (hP _ _ _ _ hh₂) _ (hP _ _ _ _ hh₁')
      (xor_eq_of_pair heq ▸ hP _ _ _ _ hh₂')

end Codes

theorem hammingNorm_z_le_weight' (v : Symp ι F2) : hammingNorm (Symp.z v) ≤ Symp.weight v := by
  classical
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Symp.mem_support.2 (Or.inr hi)

/-- **Flag distinguishability for two faults from codes.** On a CSS-split code, if the codes of
the `X` parts and of the `Z` parts satisfy the finite conditions, and a part with trivial
syndrome whose code is not `T` lies in the stabilizer, then two errors compatible with the same
flag events and the same syndrome differ by a stabilizer. -/
theorem flagDistinguishable_two_of_codes {V : Submodule F2 (Symp ι F2)} (hS : IsCSSSplit V)
    {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {εx εz : (ι → F2) → ℕ} {Tx Tz : ℕ}
    {Y₁x Y₂x Y₁z Y₂z : List ℕ} {PX PZ : ℕ → Λ → ℕ → List ℕ}
    (hεx : ∀ u v, εx (u + v) = εx u ^^^ εx v) (hεz : ∀ u v, εz (u + v) = εz u ^^^ εz v)
    (hY₁x : ∀ u, hammingNorm u ≤ 1 → εx u ∈ Y₁x) (hY₂x : ∀ u, hammingNorm u ≤ 2 → εx u ∈ Y₂x)
    (hY₁z : ∀ u, hammingNorm u ≤ 1 → εz u ∈ Y₁z) (hY₂z : ∀ u, hammingNorm u ≤ 2 → εz u ∈ Y₂z)
    (hPX : ∀ j c v h, h ∈ H j c v → εx (Symp.x h) ∈ PX j c v)
    (hPZ : ∀ j c v h, h ∈ H j c v → εz (Symp.z h) ∈ PZ j c v)
    (hCx : CodeConditions Tx Y₁x Y₂x PX) (hCz : CodeConditions Tz Y₁z Y₂z PZ)
    (hlogx : ∀ u, Symp.mk u 0 ∈ Symp.dual V → εx u ≠ Tx → Symp.mk u 0 ∈ V)
    (hlogz : ∀ u, Symp.mk 0 u ∈ Symp.dual V → εz u ≠ Tz → Symp.mk 0 u ∈ V) :
    FlagDistinguishable V H 2 := by
  intro L x y hx hy hxy
  obtain ⟨hdx, hdz⟩ := hS.mem_dual _ hxy
  refine (hS.mem _).2 ⟨hlogx _ hdx ?_, hlogz _ hdz ?_⟩
  · exact code_ne_of_flagErr_two (π := Symp.x) hammingNorm_x_le_weight hεx hY₁x hY₂x hPX hCx hx hy
  · exact code_ne_of_flagErr_two (π := Symp.z) hammingNorm_z_le_weight' hεz hY₁z hY₂z hPZ hCz hx hy

end PauliFrame
