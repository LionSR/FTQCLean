/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# McGarvey's and Debord's theorems

A voter is an injective rank function `r : α → ℤ` (smaller rank = more preferred), i.e. a
linear order on the alternatives. A profile is a multiset of voters. The **majority margin**
`margin P u v` is the number of voters preferring `u` to `v` minus the number preferring `v`
to `u`.

* `McGarvey.margin_pair`: the two voters `x y z₁ … zₖ` and `zₖ … z₁ x y` have margin `±2` on
  `(x, y)` and margin `0` on every other pair.
* `McGarvey.debord` (Debord 1987): every skew-symmetric integer matrix with even entries is the
  margin matrix of a profile of linear orders.
* `McGarvey.mcgarvey` (McGarvey 1953): every asymmetric relation on a finite set of alternatives
  is the strict majority relation of some profile of linear orders.

## References

* D. C. McGarvey, *A theorem on the construction of voting paradoxes*, Econometrica 21 (1953).
* B. Debord, *Caractérisation des matrices des préférences nettes et méthodes d'agrégation
  associées*, Math. Sci. Humaines 97 (1987).
-/

namespace McGarvey

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `+1` if `r` ranks `u` above `v`, `-1` if below, `0` if tied. -/
def pref (r : α → ℤ) (u v : α) : ℤ := if r u < r v then 1 else if r v < r u then -1 else 0

/-- The majority margin of `u` over `v`. -/
def margin (P : Multiset (α → ℤ)) (u v : α) : ℤ := (P.map fun r => pref r u v).sum

omit [Fintype α] [DecidableEq α] in
theorem margin_add (P Q : Multiset (α → ℤ)) (u v : α) :
    margin (P + Q) u v = margin P u v + margin Q u v := by
  simp [margin]

omit [Fintype α] [DecidableEq α] in
theorem margin_nsmul (k : ℕ) (P : Multiset (α → ℤ)) (u v : α) :
    margin (k • P) u v = k * margin P u v := by
  simp [margin, Multiset.map_nsmul, Multiset.sum_nsmul]

omit [Fintype α] [DecidableEq α] in
theorem margin_bind {ι : Type*} (s : Multiset ι) (F : ι → Multiset (α → ℤ)) (u v : α) :
    margin (s.bind F) u v = (s.map fun i => margin (F i) u v).sum := by
  simp [margin, Multiset.map_bind, Multiset.sum_bind]

/-- An enumeration of the alternatives. -/
noncomputable def e (z : α) : ℕ := Fintype.equivFin α z

omit [DecidableEq α] in
theorem e_lt (z : α) : e z < Fintype.card α := (Fintype.equivFin α z).isLt

omit [DecidableEq α] in
theorem e_inj {z z' : α} (h : e z = e z') : z = z' :=
  (Fintype.equivFin α).injective (Fin.ext h)

/-- The voter `x y z₁ … zₖ`. -/
noncomputable def r₁ (x y : α) (z : α) : ℤ := if z = x then 0 else if z = y then 1 else e z + 2

/-- The voter `zₖ … z₁ x y`. -/
noncomputable def r₂ (x y : α) (z : α) : ℤ :=
  if z = x then 2 * Fintype.card α + 2 else if z = y then 2 * Fintype.card α + 3
  else Fintype.card α - e z

theorem r₁_injective {x y : α} (hxy : x ≠ y) : Function.Injective (r₁ x y) := by
  intro z z' h
  unfold r₁ at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> subst_vars <;> first
    | rfl | omega | exact e_inj (by omega)

theorem r₂_injective {x y : α} (hxy : x ≠ y) : Function.Injective (r₂ x y) := by
  intro z z' h
  have := e_lt z; have := e_lt z'
  unfold r₂ at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> subst_vars <;> first
    | rfl | omega | exact e_inj (by omega)

/-- The pair of voters attached to the ordered pair `(x, y)`. -/
noncomputable def pairVoters (x y : α) : Multiset (α → ℤ) := {r₁ x y, r₂ x y}

/-- The pair of voters has margin `2` on `(x, y)`, `-2` on `(y, x)` and `0` elsewhere. -/
theorem margin_pair {x y u v : α} (hxy : x ≠ y) (huv : u ≠ v) :
    margin (pairVoters x y) u v =
      if u = x ∧ v = y then 2 else if u = y ∧ v = x then -2 else 0 := by
  have hu := e_lt u; have hv := e_lt v
  have he : e u ≠ e v := fun h => huv (e_inj h)
  simp only [pairVoters, margin, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, pref, r₁, r₂]
  by_cases h1 : u = x <;> by_cases h2 : v = y <;> by_cases h3 : u = y <;>
    by_cases h4 : v = x <;> subst_vars <;> simp_all <;> split_ifs <;> omega

omit [Fintype α] [DecidableEq α] in
/-- **Debord's theorem.** Every skew-symmetric integer matrix with even entries is the
majority-margin matrix of a profile of linear orders. -/
theorem debord [Finite α] (g : α → α → ℤ) (hskew : ∀ u v, g u v = -g v u)
    (heven : ∀ u v, Even (g u v)) :
    ∃ P : Multiset (α → ℤ), (∀ r ∈ P, Function.Injective r) ∧ ∀ u v, margin P u v = g u v := by
  classical
  have := Fintype.ofFinite α
  have hdiag : ∀ u, g u u = 0 := fun u => by have := hskew u u; omega
  let F : α × α → Multiset (α → ℤ) := fun p =>
    if 0 < g p.1 p.2 then (g p.1 p.2 / 2).toNat • pairVoters p.1 p.2 else 0
  refine ⟨(univ : Finset (α × α)).val.bind F, ?_, ?_⟩
  · intro r hr
    obtain ⟨p, -, hp⟩ := Multiset.mem_bind.1 hr
    simp only [F] at hp
    split_ifs at hp with hg
    · have hne : p.1 ≠ p.2 := fun h => by rw [h, hdiag] at hg; exact lt_irrefl _ hg
      have := Multiset.mem_of_mem_nsmul hp
      simp only [pairVoters, Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact r₁_injective hne
      · exact r₂_injective hne
    · exact absurd hp (Multiset.notMem_zero _)
  · intro u v
    rw [margin_bind, ← Finset.sum_eq_multiset_sum]
    by_cases huv : u = v
    · subst huv
      rw [hdiag]
      refine sum_eq_zero fun p _ => ?_
      simp only [F]
      split_ifs
      · rw [margin_nsmul]
        have : margin (pairVoters p.1 p.2) u u = 0 := by
          simp [margin, pref]
        rw [this, mul_zero]
      · simp [margin]
    have hterm : ∀ p : α × α, margin (F p) u v =
        if p = (u, v) then (if 0 < g u v then g u v else 0)
        else if p = (v, u) then (if 0 < g v u then -g v u else 0) else 0 := by
      intro p
      by_cases h1 : p = (u, v)
      · subst h1
        simp only [F, ↓reduceIte]
        split_ifs with hg
        · obtain ⟨k, hk⟩ := heven u v
          rw [margin_nsmul, margin_pair huv huv]
          simp only [and_self, ↓reduceIte]
          omega
        · simp [margin]
      by_cases h2 : p = (v, u)
      · subst h2
        have hne : (v, u) ≠ (u, v) := fun h => huv (congrArg Prod.fst h).symm
        simp only [F, hne, ↓reduceIte]
        split_ifs with hg
        · obtain ⟨k, hk⟩ := heven v u
          rw [margin_nsmul, margin_pair (Ne.symm huv) huv]
          simp only [huv, false_and, and_self, ↓reduceIte]
          omega
        · simp [margin]
      · simp only [F, h1, h2, ↓reduceIte]
        split_ifs with hg
        · have hne : p.1 ≠ p.2 := fun h => by rw [h, hdiag] at hg; exact lt_irrefl _ hg
          rw [margin_nsmul, margin_pair hne huv]
          have h3 : ¬ (u = p.1 ∧ v = p.2) := fun ⟨a, b⟩ => h1 (by rw [a, b])
          have h4 : ¬ (u = p.2 ∧ v = p.1) := fun ⟨a, b⟩ => h2 (by rw [a, b])
          simp only [h3, h4, ↓reduceIte, mul_zero]
        · simp [margin]
    simp_rw [hterm]
    rw [sum_eq_add (u, v) (v, u) (fun h => huv (congrArg Prod.fst h))
      (fun p _ hp => by simp [hp.1, hp.2]) (fun h => absurd (mem_univ _) h)
      (fun h => absurd (mem_univ _) h)]
    have hne : (v, u) ≠ (u, v) := fun h => huv (congrArg Prod.fst h).symm
    simp only [↓reduceIte, hne]
    have := hskew u v
    split_ifs <;> omega

omit [Fintype α] [DecidableEq α] in
/-- **McGarvey's theorem.** Every asymmetric relation is the strict majority relation of a
profile of linear orders. -/
theorem mcgarvey [Finite α] (R : α → α → Prop) (hR : ∀ u v, R u v → ¬ R v u) :
    ∃ P : Multiset (α → ℤ), (∀ r ∈ P, Function.Injective r) ∧
      ∀ u v, 0 < margin P u v ↔ R u v := by
  classical
  let g : α → α → ℤ := fun u v => 2 * ((if R u v then 1 else 0) - (if R v u then 1 else 0))
  obtain ⟨P, hinj, hm⟩ := debord g (fun u v => by simp only [g]; ring)
    (fun u v => ⟨(if R u v then 1 else 0) - (if R v u then 1 else 0), by simp only [g]; ring⟩)
  refine ⟨P, hinj, fun u v => ?_⟩
  rw [hm]
  simp only [g]
  by_cases h1 : R u v
  · simp [h1, hR u v h1]
  · split_ifs <;> simp_all

end McGarvey
