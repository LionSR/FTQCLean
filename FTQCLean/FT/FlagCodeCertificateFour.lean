/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCodeCertificateThree

/-!
# Flag distinguishability for four faults from codes of the error parts

The four-fault analogue of `FTQCLean.FT.FlagCodeCertificateThree`. On a CSS code, the `X`
parts and the `Z` parts are handled separately with a *code* `ε` that turns sums into exclusive
or, such that a part with trivial syndrome lies in the stabilizer unless its code is `T`.

Two errors compatible with the same flag events contain, for every event, a flagged error of
`v ≥ 1` faults and one of `v' ≥ 1` faults. The code of the sum of their parts is sorted into a
*class* `k ∈ {2, 3, 4, 5}` with `k ≤ v + v'`, through lists `cl k` of codes: for instance the
codes of the sums of two flagged patterns of `v + v' = k` faults for `k ≤ 4`, and the codes of
all patterns on the face for `k = 5`. The finite conditions (`CodeConditionsFour`) then say: for
events of classes `k₁, …, k_m` with `k₁ + ⋯ + k_m ≤ 8`, no part of weight at most
`8 - k₁ - ⋯ - k_m` has the code of the sum of the events' codes and `T`. Indexing the conditions
by the classes, rather than listing each combination, keeps the proof uniform.

## Main statements

* `PauliFrame.flagErr_four_cases`: the errors compatible with flag events for four faults.
* `PauliFrame.code_ne_of_flagErr_four`: the code of the part of the sum of two such errors is
  not `T`, under the finite conditions.
* `PauliFrame.flagDistinguishable_four_of_codes`: flag distinguishability for four faults.
-/

open Finset

namespace PauliFrame

variable {ι : Type*} [Fintype ι] {Λ : Type*}

/-- **The errors compatible with flag events for four faults**: without events, of weight at
most four; with `m ≤ 3` events, flagged errors of `v₁, …, v_m ≥ 1` faults times an error of
weight at most `4 - v₁ - ⋯ - v_m`; with four events, four flagged errors of one fault each. -/
theorem flagErr_four_cases {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {L : List (ℕ × Λ)}
    {x : Symp ι F2} (hx : x ∈ FlagErr H L 4) :
    (L = [] ∧ Symp.weight x ≤ 4) ∨
    (∃ p, L = [p] ∧ ∃ v h r, 1 ≤ v ∧ v ≤ 4 ∧ h ∈ H p.1 p.2 v ∧ Symp.weight r ≤ 4 - v ∧
      x = h + r) ∨
    (∃ p q, L = [p, q] ∧ ∃ v w h g r, 1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ 4 ∧ h ∈ H p.1 p.2 v ∧
      g ∈ H q.1 q.2 w ∧ Symp.weight r ≤ 4 - v - w ∧ x = h + g + r) ∨
    (∃ p q s, L = [p, q, s] ∧ ∃ v w u h g k r, 1 ≤ v ∧ 1 ≤ w ∧ 1 ≤ u ∧ v + w + u ≤ 4 ∧
      h ∈ H p.1 p.2 v ∧ g ∈ H q.1 q.2 w ∧ k ∈ H s.1 s.2 u ∧
      Symp.weight r ≤ 4 - v - w - u ∧ x = h + g + k + r) ∨
    (∃ p q s z, L = [p, q, s, z] ∧ ∃ h g k l, h ∈ H p.1 p.2 1 ∧ g ∈ H q.1 q.2 1 ∧
      k ∈ H s.1 s.2 1 ∧ l ∈ H z.1 z.2 1 ∧ x = h + g + k + l) := by
  rcases L with _ | ⟨p, L⟩
  · exact Or.inl ⟨rfl, hx⟩
  obtain ⟨v, h, y, hv, hvb, hh, hy, rfl⟩ := hx
  rcases L with _ | ⟨q, L⟩
  · exact Or.inr (Or.inl ⟨p, rfl, v, h, y, hv, hvb, hh, hy, rfl⟩)
  obtain ⟨w, g, y', hw, hwb, hg, hy', rfl⟩ := hy
  rcases L with _ | ⟨s, L⟩
  · refine Or.inr (Or.inr (Or.inl ⟨p, q, rfl, v, w, h, g, y', hv, hw, by omega, hh, hg, ?_, ?_⟩))
    · have : Symp.weight y' ≤ 4 - v - w := hy'
      exact this
    · rw [add_assoc]
  obtain ⟨u, k, y'', hu, hub, hk, hy'', rfl⟩ := hy'
  rcases L with _ | ⟨z, L⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, s, rfl, v, w, u, h, g, k, y'', hv, hw, hu,
      by omega, hh, hg, hk, ?_, ?_⟩)))
    · have : Symp.weight y'' ≤ 4 - v - w - u := hy''
      exact this
    · simp only [add_assoc]
  obtain ⟨u', l, y''', hu', hub', hl, hy''', rfl⟩ := hy''
  have hv1 : v = 1 := by omega
  have hw1 : w = 1 := by omega
  have hu1 : u = 1 := by omega
  have hu1' : u' = 1 := by omega
  subst hv1 hw1 hu1 hu1'
  rcases L with _ | ⟨z', L⟩
  · have : y''' = 0 := Symp.weight_eq_zero.1 (Nat.le_zero.1 hy''')
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, q, s, z, rfl, h, g, k, l, hh, hg, hk, hl, ?_⟩)))
    simp only [this, add_zero, add_assoc]
  · obtain ⟨v'', -, -, hv'', hvb'', -⟩ := hy'''
    omega

section Codes

variable {H : ℕ → Λ → ℕ → Set (Symp ι F2)} (π : Symp ι F2 →ₗ[F2] (ι → F2))
  (ε : (ι → F2) → ℕ) (T : ℕ) (cl : ℕ → List ℕ)

/-- The finite conditions on the codes for four faults, indexed by the classes `k ∈ {2, …, 5}`
of the events: for events of classes `k₁, …, k_m` with sum at most `8`, no part of weight at
most `8 - k₁ - ⋯ - k_m` has the code of the sum of the codes of the events and `T`. -/
structure CodeConditionsFour : Prop where
  /-- No events. -/
  nil : LowW ε 8 T
  /-- One event. -/
  one : ∀ k₁, 2 ≤ k₁ → k₁ ≤ 5 → ∀ a ∈ cl k₁, LowW ε (8 - k₁) (a ^^^ T)
  /-- Two events. -/
  two : ∀ k₁ k₂, 2 ≤ k₁ → k₁ ≤ 5 → 2 ≤ k₂ → k₂ ≤ 5 → k₁ + k₂ ≤ 8 →
    ∀ a ∈ cl k₁, ∀ b ∈ cl k₂, LowW ε (8 - k₁ - k₂) (a ^^^ b ^^^ T)
  /-- Three events. -/
  three : ∀ k₁ k₂ k₃, 2 ≤ k₁ → k₁ ≤ 5 → 2 ≤ k₂ → k₂ ≤ 5 → 2 ≤ k₃ → k₃ ≤ 5 →
    k₁ + k₂ + k₃ ≤ 8 → ∀ a ∈ cl k₁, ∀ b ∈ cl k₂, ∀ c ∈ cl k₃,
      LowW ε (8 - k₁ - k₂ - k₃) (a ^^^ b ^^^ c ^^^ T)
  /-- Four events, all of class `2`. -/
  four : ∀ a ∈ cl 2, ∀ b ∈ cl 2, ∀ c ∈ cl 2, ∀ d ∈ cl 2, a ^^^ b ^^^ c ^^^ d ≠ T

variable {π ε T cl}

/-- **The code of the part of the sum of two errors compatible with the same flag events is not
`T`**, for four faults. -/
theorem code_ne_of_flagErr_four (hπ : ∀ v, hammingNorm (π v) ≤ Symp.weight v)
    (hε : ∀ u v, ε (u + v) = ε u ^^^ ε v)
    (hcl : ∀ j c v v' h h', 1 ≤ v → 1 ≤ v' → h ∈ H j c v → h' ∈ H j c v' →
      ∃ k, 2 ≤ k ∧ k ≤ 5 ∧ k ≤ v + v' ∧ ε (π h) ^^^ ε (π h') ∈ cl k)
    (hC : CodeConditionsFour ε T cl)
    {L : List (ℕ × Λ)} {x y : Symp ι F2} (hx : x ∈ FlagErr H L 4) (hy : y ∈ FlagErr H L 4) :
    ε (π (x + y)) ≠ T := by
  have hres : ∀ r r' : Symp ι F2, ∀ m, Symp.weight r + Symp.weight r' ≤ m →
      hammingNorm (π (r + r')) ≤ m := fun r r' m h =>
    (hπ _).trans ((Symp.weight_add_le r r').trans h)
  rcases flagErr_four_cases hx with ⟨rfl, hxw⟩ | ⟨p, rfl, hxp⟩ | ⟨p, q, rfl, hxpq⟩ |
      ⟨p, q, s, rfl, hxpqs⟩ | ⟨p, q, s, z, rfl, hx4⟩ <;>
    rcases flagErr_four_cases hy with ⟨hL, hyw⟩ | ⟨p', hL, hyp⟩ | ⟨p', q', hL, hypq⟩ |
      ⟨p', q', s', hL, hypqs⟩ | ⟨p', q', s', z', hL, hy4⟩ <;>
    simp only [List.cons.injEq, List.cons_ne_nil, List.nil_eq, and_false, and_true,
      List.ne_cons_self] at hL
  · exact hC.nil _ (hres x y 8 (by omega))
  · subst hL
    obtain ⟨v, h, r, hv, hv4, hh, hr, rfl⟩ := hxp
    obtain ⟨v', h', r', hv', hv4', hh', hr', rfl⟩ := hyp
    intro heq
    rw [show h + r + (h' + r') = (h + h') + (r + r') by abel, map_add, hε, map_add, hε]
      at heq
    obtain ⟨k₁, hk₁, hk₁', hk₁v, d₁⟩ := hcl _ _ _ _ _ _ hv hv' hh hh'
    exact hC.one k₁ hk₁ hk₁' _ d₁ _ (hres r r' _ (by omega)) (eq_xor_of_xor_eq heq)
  · obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨v, w, h, g, r, hv, hw, hvw, hh, hg, hr, rfl⟩ := hxpq
    obtain ⟨v', w', h', g', r', hv', hw', hvw', hh', hg', hr', rfl⟩ := hypq
    intro heq
    rw [show h + g + r + (h' + g' + r') = (h + h') + (g + g') + (r + r') by abel, map_add,
      hε, map_add, hε, map_add, hε, map_add, hε] at heq
    obtain ⟨k₁, hk₁, hk₁', hk₁v, d₁⟩ := hcl _ _ _ _ _ _ hv hv' hh hh'
    obtain ⟨k₂, hk₂, hk₂', hk₂v, d₂⟩ := hcl _ _ _ _ _ _ hw hw' hg hg'
    exact hC.two k₁ k₂ hk₁ hk₁' hk₂ hk₂' (by omega) _ d₁ _ d₂ _ (hres r r' _ (by omega))
      (eq_xor_of_xor_eq heq)
  · obtain ⟨rfl, rfl, rfl⟩ := hL
    obtain ⟨v, w, u, h, g, k, r, hv, hw, hu, hvwu, hh, hg, hk, hr, rfl⟩ := hxpqs
    obtain ⟨v', w', u', h', g', k', r', hv', hw', hu', hvwu', hh', hg', hk', hr', rfl⟩ := hypqs
    intro heq
    rw [show h + g + k + r + (h' + g' + k' + r') = (h + h') + (g + g') + (k + k') + (r + r') by
      abel, map_add, hε, map_add, hε, map_add, hε, map_add, hε, map_add, hε, map_add, hε]
      at heq
    obtain ⟨k₁, hk₁, hk₁', hk₁v, d₁⟩ := hcl _ _ _ _ _ _ hv hv' hh hh'
    obtain ⟨k₂, hk₂, hk₂', hk₂v, d₂⟩ := hcl _ _ _ _ _ _ hw hw' hg hg'
    obtain ⟨k₃, hk₃, hk₃', hk₃v, d₃⟩ := hcl _ _ _ _ _ _ hu hu' hk hk'
    exact hC.three k₁ k₂ k₃ hk₁ hk₁' hk₂ hk₂' hk₃ hk₃' (by omega) _ d₁ _ d₂ _ d₃ _
      (hres r r' _ (by omega)) (eq_xor_of_xor_eq heq)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
    obtain ⟨h, g, k, l, hh, hg, hk, hl, rfl⟩ := hx4
    obtain ⟨h', g', k', l', hh', hg', hk', hl', rfl⟩ := hy4
    intro heq
    rw [show h + g + k + l + (h' + g' + k' + l') = (h + h') + (g + g') + (k + k') + (l + l') by
      abel, map_add, hε, map_add, hε, map_add, hε, map_add, hε, map_add, hε, map_add, hε,
      map_add, hε] at heq
    have hc : ∀ {j c a b}, a ∈ H j c 1 → b ∈ H j c 1 → ε (π a) ^^^ ε (π b) ∈ cl 2 :=
      fun ha hb => by
        obtain ⟨k₀, hk₀, -, hk₀v, d₀⟩ := hcl _ _ _ _ _ _ le_rfl le_rfl ha hb
        obtain rfl : k₀ = 2 := by omega
        exact d₀
    exact hC.four _ (hc hh hh') _ (hc hg hg') _ (hc hk hk') _ (hc hl hl') heq

end Codes

/-- No part of weight zero has a nonzero code. -/
theorem lowW_zero {ε : (ι → F2) → ℕ} (hε0 : ε 0 = 0) {c : ℕ} (hc : c ≠ 0) : LowW ε 0 c := by
  intro u hu heq
  rw [hammingNorm_eq_zero.1 (Nat.le_zero.1 hu), hε0] at heq
  exact hc heq.symm

/-- **Flag distinguishability for four faults from codes.** On a CSS code, if the codes of
the sums of the `X` parts and of the `Z` parts of two flagged errors of the same event are
sorted into classes satisfying the finite conditions for four faults, and a part with trivial
syndrome whose code is not `T` lies in the stabilizer, then two errors compatible with the
same flag events and the same syndrome differ by a stabilizer. -/
theorem flagDistinguishable_four_of_codes {V : Submodule F2 (Symp ι F2)} (hS : Symp.IsCSS V)
    {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {εx εz : (ι → F2) → ℕ} {Tx Tz : ℕ}
    {clx clz : ℕ → List ℕ}
    (hεx : ∀ u v, εx (u + v) = εx u ^^^ εx v) (hεz : ∀ u v, εz (u + v) = εz u ^^^ εz v)
    (hclx : ∀ j c v v' h h', 1 ≤ v → 1 ≤ v' → h ∈ H j c v → h' ∈ H j c v' →
      ∃ k, 2 ≤ k ∧ k ≤ 5 ∧ k ≤ v + v' ∧ εx (Symp.x h) ^^^ εx (Symp.x h') ∈ clx k)
    (hclz : ∀ j c v v' h h', 1 ≤ v → 1 ≤ v' → h ∈ H j c v → h' ∈ H j c v' →
      ∃ k, 2 ≤ k ∧ k ≤ 5 ∧ k ≤ v + v' ∧ εz (Symp.z h) ^^^ εz (Symp.z h') ∈ clz k)
    (hCx : CodeConditionsFour εx Tx clx) (hCz : CodeConditionsFour εz Tz clz)
    (hlogx : ∀ u, Symp.mk u 0 ∈ Symp.dual V → εx u ≠ Tx → Symp.mk u 0 ∈ V)
    (hlogz : ∀ u, Symp.mk 0 u ∈ Symp.dual V → εz u ≠ Tz → Symp.mk 0 u ∈ V) :
    FlagDistinguishable V H 4 := by
  intro L x y hx hy hxy
  obtain ⟨hdx, hdz⟩ := (hS.dual.mem_iff _).1 hxy
  refine (hS.mem_iff _).2 ⟨hlogx _ hdx ?_, hlogz _ hdz ?_⟩
  · exact code_ne_of_flagErr_four (π := Symp.x) Symp.hammingNorm_x_le_weight hεx hclx hCx hx hy
  · exact code_ne_of_flagErr_four (π := Symp.z) Symp.hammingNorm_z_le_weight hεz hclz hCz hx hy

end PauliFrame
