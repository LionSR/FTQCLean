/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfGerry

/-!
# Lake's decoder in two dimensions, with instantaneous messages

E. Lake, arXiv:2506.03266v4, Definition 3.4, eqs. (23)–(28), for `D = 2`, in the limit of
instantaneous messages (`v = ∞`, Fig. 3c). The code is the surface code on `ℤ²`: qubits on the
links `⟨r, r + â⟩`, `a ∈ {0, 1}`, `X` errors, anyons on the sites with an odd number of error links.

* **Messages** (eq. (25) at `v = ∞`). The field `m^{s a}_r` is the distance to the nearest anyon in
  the closed cone of direction `-s â`: axial offset `d ≥ 1`, normal offset at most `d`. The sourcing
  region `C^{(a)}` of eq. (23) widens by one normal site per substep. Here the cone on side `σ` of
  axis `a` is `σ (z_a - r_a) = d ≥ 1`, `|z_b - r_b| ≤ d` (`LakeTwoD.InCone`).
* **Decision** (eqs. (26)–(27)). The active axis is the minimum over all four fields. Ties between
  equal values are broken by `m + s a/(D + 1)`, which on the cones means the rank `-σ (a + 1)`
  (`LakeTwoD.rank`). On the active axis the anyon moves towards the strictly nearer side and does
  not move if the two sides of that axis are at equal distance. This is the verbal rule ("towards
  the nearest anyon"), as in `LakeInf`. The printed `sgn(-m^{+a} + m^{-a})` points the other way
  when both fields are nonzero (see `LakeFin` and `docs/research/lake/lake_conjecture2.md`).
* **Feedback** (eq. (28)): the link `⟨r, r + â⟩` is flipped if the anyon at `r` moves along `+â`
  or the anyon at `r + â` moves along `-â` (OR).

## Main results

* `LakeTwoD.step_row`, **a single row evolves as the line**: errors on the horizontal links of one
  row evolve exactly as `LakeInf.step`. So every one-dimensional result on isolated configurations
  holds in two dimensions.
* `LakeTwoD.pattern_slow`: Lake's Gerrymandered pattern on a row needs time at least `n^l / 4`.

## Not done

Background noise in two dimensions. That needs the clearing of a two-dimensional i.i.d. background
at `v = ∞`, and a decoupling lemma for the cones above.
-/

open Finset

namespace LakeTwoD

/-- Sites of the square lattice. -/
abbrev Site := ℤ × ℤ

/-- Links `⟨r, r + â⟩`, written `(r, a)`. -/
abbrev Link := Site × Fin 2

/-- The unit vector `â`. -/
def e : Fin 2 → Site
  | 0 => (1, 0)
  | 1 => (0, 1)

/-- The `a`-th coordinate. -/
def co (r : Site) : Fin 2 → ℤ
  | 0 => r.1
  | 1 => r.2

/-- The site `r` is an anyon of the error set `E`: an odd number of its four links are errors. -/
def IsAnyon (E : Finset Link) (r : Site) : Prop :=
  (decide ((r, 0) ∈ E) ^^ decide ((r - e 0, 0) ∈ E) ^^ decide ((r, 1) ∈ E) ^^
    decide ((r - e 1, 1) ∈ E)) = true

instance (E : Finset Link) (r : Site) : Decidable (IsAnyon E r) := by
  unfold IsAnyon; infer_instance

/-- The anyons of `E`. -/
def anyons (E : Finset Link) : Finset Site :=
  (E.image (·.1) ∪ E.image fun l => l.1 + e l.2).filter (IsAnyon E)

theorem mem_anyons {E : Finset Link} {r : Site} : r ∈ anyons E ↔ IsAnyon E r := by
  unfold anyons
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  simp only [mem_union, mem_image]
  by_contra hc
  push Not at hc
  apply Bool.false_ne_true
  rw [← h]
  have h1 : (r, (0 : Fin 2)) ∉ E := fun hm => hc.1 _ hm rfl
  have h2 : (r, (1 : Fin 2)) ∉ E := fun hm => hc.1 _ hm rfl
  have h3 : (r - e 0, (0 : Fin 2)) ∉ E := fun hm => hc.2 _ hm (by simp)
  have h4 : (r - e 1, (1 : Fin 2)) ∉ E := fun hm => hc.2 _ hm (by simp)
  simp [h1, h2, h3, h4]

/-- `z` lies in the closed cone of `r` on side `σ` of axis `a` (`σ = ±1`): axial offset `d ≥ 1`
and normal offset at most `d`. -/
def InCone (r : Site) (σ : ℤ) (a : Fin 2) (z : Site) : Prop :=
  1 ≤ σ * (co z a - co r a) ∧ |co z (1 - a) - co r (1 - a)| ≤ σ * (co z a - co r a)

/-- The distance from `r` to `z` along the axis of the cone. -/
def ax (r : Site) (σ : ℤ) (a : Fin 2) (z : Site) : ℤ := σ * (co z a - co r a)

/-- The tie-break of eq. (27): among cones at equal distance the smallest rank wins. -/
def rank (σ : ℤ) (a : Fin 2) : ℤ := -σ * ((a : ℤ) + 1)

/-- **The anyon at `r` moves one site along `σ â`.** Some anyon `y` of the cone on side `σ` of axis
`a` is at least as near, with the tie-break, as every anyon of every cone; and every anyon of the
opposite cone of the same axis is strictly farther. -/
def Move (A : Finset Site) (r : Site) (σ : ℤ) (a : Fin 2) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ ∃ y ∈ A, InCone r σ a y ∧
    (∀ z ∈ A, ∀ σ' : ℤ, σ' = 1 ∨ σ' = -1 → ∀ a' : Fin 2, InCone r σ' a' z →
      ax r σ a y < ax r σ' a' z ∨ (ax r σ a y = ax r σ' a' z ∧ rank σ a ≤ rank σ' a')) ∧
    (∀ z ∈ A, InCone r (-σ) a z → ax r σ a y < ax r (-σ) a z)

open Classical in
/-- The links flipped by the feedback (eq. (28)). -/
noncomputable def flips (E : Finset Link) : Finset Link :=
  ((anyons E).filter (fun r => Move (anyons E) r 1 0)).image (fun r => (r, (0 : Fin 2))) ∪
  ((anyons E).filter (fun r => Move (anyons E) r 1 1)).image (fun r => (r, (1 : Fin 2))) ∪
  ((anyons E).filter (fun r => Move (anyons E) r (-1) 0)).image (fun r => (r - e 0, (0 : Fin 2))) ∪
  ((anyons E).filter (fun r => Move (anyons E) r (-1) 1)).image (fun r => (r - e 1, (1 : Fin 2)))

/-- One step of the decoder. -/
noncomputable def step (E : Finset Link) : Finset Link := (E \ flips E) ∪ (flips E \ E)


/-! ### A single row -/

/-- The error set `F ⊆ ℤ` placed on the horizontal links of row `y₀`. -/
def rowE (y₀ : ℤ) (F : Finset ℤ) : Finset Link :=
  F.map ⟨fun x => ((x, y₀), 0), fun x x' h => by simpa using h⟩

theorem mem_rowE {y₀ : ℤ} {F : Finset ℤ} {l : Link} :
    l ∈ rowE y₀ F ↔ l.2 = 0 ∧ l.1.2 = y₀ ∧ l.1.1 ∈ F := by
  obtain ⟨⟨x, y⟩, a⟩ := l
  simp only [rowE, mem_map]
  constructor
  · rintro ⟨x', hx', h⟩
    change ((x', y₀), (0 : Fin 2)) = ((x, y), a) at h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, hx'⟩
  · rintro ⟨h1, h2, hx⟩
    subst h1 h2
    exact ⟨x, hx, rfl⟩

theorem mem_anyons_rowE {y₀ : ℤ} {F : Finset ℤ} {r : Site} :
    r ∈ anyons (rowE y₀ F) ↔ r.2 = y₀ ∧ r.1 ∈ LakeInf.anyons F := by
  obtain ⟨x, y⟩ := r
  rw [mem_anyons, LakeInf.mem_anyons, IsAnyon]
  simp only [mem_rowE, e]
  by_cases hy : y = y₀
  · subst hy
    by_cases h1 : x ∈ F <;> by_cases h2 : x - 1 ∈ F <;> simp [h1, h2]
  · simp [hy]

/-- The anyons of a row configuration lie on the row. -/
theorem snd_of_mem_anyons_rowE {y₀ : ℤ} {F : Finset ℤ} {z : Site}
    (hz : z ∈ anyons (rowE y₀ F)) : z.2 = y₀ := (mem_anyons_rowE.1 hz).1

theorem not_inCone_one {y₀ : ℤ} {F : Finset ℤ} {x : ℤ} {σ : ℤ} {z : Site}
    (hz : z ∈ anyons (rowE y₀ F)) : ¬ InCone (x, y₀) σ 1 z := by
  rintro ⟨h1, -⟩
  have := snd_of_mem_anyons_rowE hz
  simp only [co] at h1
  rw [this, sub_self, mul_zero] at h1
  omega

theorem inCone_zero_iff {y₀ : ℤ} {F : Finset ℤ} {x : ℤ} {σ : ℤ} {z : Site}
    (hz : z ∈ anyons (rowE y₀ F)) : InCone (x, y₀) σ 0 z ↔ 1 ≤ σ * (z.1 - x) := by
  have := snd_of_mem_anyons_rowE hz
  simp only [InCone, co, show (1 : Fin 2) - 0 = 1 from rfl, this, sub_self, abs_zero]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by omega⟩

/-- **On a row, the clockwise move is the line's `MoveR`.** -/
theorem move_right_iff {y₀ : ℤ} {F : Finset ℤ} {x : ℤ} :
    Move (anyons (rowE y₀ F)) (x, y₀) 1 0 ↔ LakeInf.MoveR F x := by
  classical
  constructor
  · rintro ⟨-, y, hy, hyc, -, hopp⟩
    rw [inCone_zero_iff hy] at hyc
    refine ⟨y.1, (mem_anyons_rowE.1 hy).2, by omega, fun z hz hzx => ?_⟩
    have hzA : (z, y₀) ∈ anyons (rowE y₀ F) := mem_anyons_rowE.2 ⟨rfl, hz⟩
    have := hopp _ hzA ((inCone_zero_iff hzA).2 (by simp; omega))
    simp only [ax, co] at this
    linarith
  · rintro ⟨y, hy, hxy, hall⟩
    set S := (LakeInf.anyons F).filter (fun w => x < w)
    have hS : S.Nonempty := ⟨y, mem_filter.2 ⟨hy, hxy⟩⟩
    obtain ⟨w, hwS, hmin⟩ := S.exists_min_image id hS
    obtain ⟨hw, hxw⟩ := mem_filter.1 hwS
    have hwA : (w, y₀) ∈ anyons (rowE y₀ F) := mem_anyons_rowE.2 ⟨rfl, hw⟩
    have hwy : w ≤ y := hmin y (mem_filter.2 ⟨hy, hxy⟩)
    refine ⟨Or.inl rfl, (w, y₀), hwA, (inCone_zero_iff hwA).2 (by simp; omega), ?_, ?_⟩
    · intro z hz σ' hσ' a' hc
      have hz2 := snd_of_mem_anyons_rowE hz
      have hz1 := (mem_anyons_rowE.1 hz).2
      rcases (show a' = 0 ∨ a' = 1 by fin_cases a' <;> simp) with rfl | rfl
      · rw [inCone_zero_iff hz] at hc
        simp only [ax, co]
        rcases hσ' with rfl | rfl
        · have := hmin z.1 (mem_filter.2 ⟨hz1, by omega⟩)
          simp only [id] at this
          rcases this.lt_or_eq with h | h
          · left; simp; omega
          · right; simp [rank]; omega
        · left
          have := hall z.1 hz1 (by omega)
          simp; omega
      · exact absurd hc (not_inCone_one hz)
    · intro z hz hc
      rw [inCone_zero_iff hz] at hc
      have := hall z.1 (mem_anyons_rowE.1 hz).2 (by omega)
      simp only [ax, co]
      simp; omega

/-- **On a row, the anticlockwise move is the line's `MoveL`.** -/
theorem move_left_iff {y₀ : ℤ} {F : Finset ℤ} {x : ℤ} :
    Move (anyons (rowE y₀ F)) (x, y₀) (-1) 0 ↔ LakeInf.MoveL F x := by
  classical
  constructor
  · rintro ⟨-, y, hy, hyc, -, hopp⟩
    rw [inCone_zero_iff hy] at hyc
    refine ⟨y.1, (mem_anyons_rowE.1 hy).2, by omega, fun z hz hzx => ?_⟩
    have hzA : (z, y₀) ∈ anyons (rowE y₀ F) := mem_anyons_rowE.2 ⟨rfl, hz⟩
    have := hopp _ hzA ((inCone_zero_iff hzA).2 (by simp; omega))
    simp only [ax, co] at this
    linarith
  · rintro ⟨y, hy, hxy, hall⟩
    set S := (LakeInf.anyons F).filter (fun w => w < x)
    have hS : S.Nonempty := ⟨y, mem_filter.2 ⟨hy, hxy⟩⟩
    obtain ⟨w, hwS, hmax⟩ := S.exists_max_image id hS
    obtain ⟨hw, hxw⟩ := mem_filter.1 hwS
    have hwA : (w, y₀) ∈ anyons (rowE y₀ F) := mem_anyons_rowE.2 ⟨rfl, hw⟩
    have hwy : y ≤ w := hmax y (mem_filter.2 ⟨hy, hxy⟩)
    refine ⟨Or.inr rfl, (w, y₀), hwA, (inCone_zero_iff hwA).2 (by simp; omega), ?_, ?_⟩
    · intro z hz σ' hσ' a' hc
      have hz2 := snd_of_mem_anyons_rowE hz
      have hz1 := (mem_anyons_rowE.1 hz).2
      rcases (show a' = 0 ∨ a' = 1 by fin_cases a' <;> simp) with rfl | rfl
      · rw [inCone_zero_iff hz] at hc
        simp only [ax, co]
        rcases hσ' with rfl | rfl
        · left
          have := hall z.1 hz1 (by omega)
          simp; omega
        · have := hmax z.1 (mem_filter.2 ⟨hz1, by omega⟩)
          simp only [id] at this
          rcases this.lt_or_eq with h | h
          · left; simp; omega
          · right; simp [rank]; omega
      · exact absurd hc (not_inCone_one hz)
    · intro z hz hc
      rw [inCone_zero_iff hz] at hc
      have := hall z.1 (mem_anyons_rowE.1 hz).2 (by simp at hc; omega)
      simp only [ax, co]
      simp; omega

theorem not_move_one {y₀ : ℤ} {F : Finset ℤ} {x σ : ℤ} :
    ¬ Move (anyons (rowE y₀ F)) (x, y₀) σ 1 := by
  rintro ⟨-, y, hy, hyc, -⟩
  exact not_inCone_one hy hyc


theorem eq_of_mem_anyons_rowE {y₀ : ℤ} {F : Finset ℤ} {r : Site}
    (hr : r ∈ anyons (rowE y₀ F)) : r = (r.1, y₀) := by
  rw [← snd_of_mem_anyons_rowE hr]

theorem mem_flips_rowE {y₀ : ℤ} {F : Finset ℤ} {l : Link} :
    l ∈ flips (rowE y₀ F) ↔ l.2 = 0 ∧ l.1.2 = y₀ ∧ l.1.1 ∈ LakeInf.flips F := by
  classical
  simp only [flips, mem_union, mem_image, mem_filter]
  rw [LakeInf.mem_flips]
  constructor
  · rintro (((⟨⟨x, y⟩, ⟨hr, hm⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hr, hm⟩, rfl⟩) | ⟨⟨x, y⟩, ⟨hr, hm⟩, rfl⟩) |
      ⟨⟨x, y⟩, ⟨hr, hm⟩, rfl⟩) <;>
    · have hy : y = y₀ := snd_of_mem_anyons_rowE hr
      subst y
      first
        | exact ⟨rfl, rfl, Or.inl ⟨(mem_anyons_rowE.1 hr).2, move_right_iff.1 hm⟩⟩
        | exact absurd hm not_move_one
        | refine ⟨rfl, by simp [e], Or.inr ⟨?_, ?_⟩⟩
          · simp only [e, Prod.fst_sub]; rw [sub_add_cancel]; exact (mem_anyons_rowE.1 hr).2
          · simp only [e, Prod.fst_sub]; rw [sub_add_cancel]; exact move_left_iff.1 hm
  · obtain ⟨⟨x, y⟩, a⟩ := l
    rintro ⟨ha, hy, (⟨hx, hm⟩ | ⟨hx, hm⟩)⟩
    · simp only at ha hy hx hm
      subst a y
      exact Or.inl (Or.inl (Or.inl ⟨(x, y₀), ⟨mem_anyons_rowE.2 ⟨rfl, hx⟩,
        move_right_iff.2 hm⟩, rfl⟩))
    · simp only at ha hy hx hm
      subst a y
      refine Or.inl (Or.inr ⟨(x + 1, y₀), ⟨mem_anyons_rowE.2 ⟨rfl, hx⟩,
        move_left_iff.2 hm⟩, ?_⟩)
      simp [e]

/-- **A single row evolves as the line.** -/
theorem step_row (y₀ : ℤ) (F : Finset ℤ) : step (rowE y₀ F) = rowE y₀ (LakeInf.step F) := by
  ext ⟨⟨x, y⟩, a⟩
  simp only [step, mem_union, mem_sdiff, mem_rowE, mem_flips_rowE, LakeInf.step]
  tauto

theorem iterate_step_row (y₀ : ℤ) (F : Finset ℤ) :
    ∀ t, step^[t] (rowE y₀ F) = rowE y₀ (LakeInf.step^[t] F)
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', iterate_step_row y₀ F t, step_row,
      Function.iterate_succ_apply']

theorem anyons_rowE_eq_empty {y₀ : ℤ} {F : Finset ℤ} :
    anyons (rowE y₀ F) = ∅ ↔ LakeInf.anyons F = ∅ := by
  constructor
  · intro h; ext x; simp only [notMem_empty, iff_false]
    intro hx
    have : (x, y₀) ∈ anyons (rowE y₀ F) := mem_anyons_rowE.2 ⟨rfl, hx⟩
    rw [h] at this; simp at this
  · intro h; ext r; simp only [notMem_empty, iff_false]
    intro hr
    have := (mem_anyons_rowE.1 hr).2
    rw [h] at this; simp at this


/-- **Lake's Gerrymandered pattern on a row of the plane needs time at least `n^l / 4`** under the
two-dimensional decoder with instantaneous messages (`n ≥ 5`, `l ≥ 1`). -/
theorem pattern_slow {n l : ℕ} (hn : 5 ≤ n) (hl : 1 ≤ l) (y₀ : ℤ) {t : ℕ} (ht : 4 * t < n ^ l) :
    anyons (step^[t] (rowE y₀ (LakeInf.pat n l))) ≠ ∅ := by
  rw [iterate_step_row, Ne, anyons_rowE_eq_empty]
  exact LakeInf.anyons_ne_empty_of_four_mul_lt hn hl ht

end LakeTwoD
