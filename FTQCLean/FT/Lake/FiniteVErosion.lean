/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteV

/-!
# Linear erosion of an isolated island at finite speed

E. Lake, arXiv:2506.03266 (v4), eq. (40) in one dimension, for the decoder of Definition 3.1 at
speed `v` (`LakeFin.stepF`) with trivial initial messages: an error set inside `[c, d)` of width
`w = d - c` is eroded linearly once the messages have crossed it. If `w ≤ t₀ v`, then at every
time `t₀ + s` all anyons lie in `[c + s, d - s]` (`erosion`). This holds for every `v ≥ 2`.

## The argument

* **Holes** (`hole_mm`, `hole_mp`). Call a site `r` between the leftmost and the rightmost anyon a
  hole of `m⁻` if, after the substeps of step `t`, its left-travelling message is `0`. Then no anyon
  is in `(r, r + v]`, so `m⁻_r` is the old `m⁻_{r+v}`, and `r + v` was a hole one step earlier,
  again between two anyons: the anyon to the right of `r` comes from an anyon right of `r + v`, or
  from `r + v` itself moving right, which needed a message. Following holes back to time `0`
  gives `r + t v < d`; with `r ≥ c` no hole is left once `t v ≥ d - c` (`mm_ne_zero`,
  `mp_ne_zero`). So after `t₀` every anyon hears from the inside on both sides. This is the step
  the outward motion of an anyon (crossing a backward light ray at a step boundary) does not break:
  the crossing anyon itself carries a message.
* **The front** (`erosion_left`). No `m⁺` message reaches the sites `≤ c + s` (they are left of
  every anyon since `t₀`, and the old messages there are `0` by confinement), so the anyon at the
  front `c + s`, if any, has `m⁺ = 0` and `m⁻ ≠ 0` and moves right; no anyon moves onto the front.
-/

open Finset LakeInf

namespace LakeFin

variable (v : ℕ) (E : Finset ℤ)

/-- The anyons after `t` steps. -/
abbrev An (t : ℕ) : Finset ℤ := anyons (run v E t).E

/-- The `m⁺` field after the substeps of step `t`. -/
def Mp (t : ℕ) : ℤ → ℕ := (substepP (An v E t))^[v] (run v E t).mp

/-- The `m⁻` field after the substeps of step `t`. -/
def Mm (t : ℕ) : ℤ → ℕ := (substepM (An v E t))^[v] (run v E t).mm

/-- The edges flipped at step `t`. -/
abbrev Fl (t : ℕ) : Finset ℤ := flipsF (An v E t) (Mp v E t) (Mm v E t)

variable {v E}

theorem run_succ (t : ℕ) : run v E (t + 1) = stepF v (run v E t) := by
  simp only [run]
  rw [Function.iterate_succ_apply']

theorem run_succ_E (t : ℕ) :
    (run v E (t + 1)).E = ((run v E t).E \ Fl v E t) ∪ (Fl v E t \ (run v E t).E) := by
  rw [run_succ]; rfl

theorem run_succ_mp (t : ℕ) : (run v E (t + 1)).mp = Mp v E t := by
  rw [run_succ]; rfl

theorem run_succ_mm (t : ℕ) : (run v E (t + 1)).mm = Mm v E t := by
  rw [run_succ]; rfl

/-- **Toggling**: the anyon at `x` changes iff exactly one of the edges `x - 1`, `x` flips. -/
theorem mem_anyons_symmDiff {E F : Finset ℤ} {x : ℤ} :
    x ∈ anyons ((E \ F) ∪ (F \ E)) ↔ (x ∈ anyons E ↔ ((x - 1 ∈ F) ↔ (x ∈ F))) := by
  simp only [mem_anyons, mem_union, mem_sdiff]
  by_cases h1 : x - 1 ∈ E <;> by_cases h2 : x ∈ E <;> by_cases h3 : x - 1 ∈ F <;>
    by_cases h4 : x ∈ F <;> simp [h1, h2, h3, h4]

theorem mem_flipsF {A : Finset ℤ} {mp mm : ℤ → ℕ} {e : ℤ} :
    e ∈ flipsF A mp mm ↔ (e ∈ A ∧ MoveRF mp mm e) ∨ (e + 1 ∈ A ∧ MoveLF mp mm (e + 1)) := by
  unfold flipsF
  rw [mem_union, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · rw [mem_filter] at hx
      exact Or.inr ⟨by simpa using hx.1, by simpa using hx.2⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨e + 1, mem_filter.2 h, by ring⟩

theorem not_moveRF_and_moveLF {mp mm : ℤ → ℕ} {x : ℤ} :
    ¬ (MoveRF mp mm x ∧ MoveLF mp mm x) := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  omega

theorem mem_An_succ {t : ℕ} {x : ℤ} :
    x ∈ An v E (t + 1) ↔ (x ∈ An v E t ↔ ((x - 1 ∈ Fl v E t) ↔ (x ∈ Fl v E t))) := by
  simp only [An]
  rw [run_succ_E]
  exact mem_anyons_symmDiff

/-- **Where an anyon comes from**: it was there, or it moved in from a neighbour. -/
theorem prov {t : ℕ} {y : ℤ} (hy : y ∈ An v E (t + 1)) :
    y ∈ An v E t ∨ (y + 1 ∈ An v E t ∧ MoveLF (Mp v E t) (Mm v E t) (y + 1)) ∨
      (y - 1 ∈ An v E t ∧ MoveRF (Mp v E t) (Mm v E t) (y - 1)) := by
  by_cases h : y ∈ An v E t
  · exact Or.inl h
  rw [mem_An_succ] at hy
  have hxor : ¬ ((y - 1 ∈ Fl v E t) ↔ (y ∈ Fl v E t)) := fun h' => h (hy.2 h')
  by_cases h1 : y - 1 ∈ Fl v E t
  · rw [mem_flipsF] at h1
    rcases h1 with h1 | h1
    · exact Or.inr (Or.inr h1)
    · simp only [sub_add_cancel] at h1
      exact absurd h1.1 h
  · have h2 : y ∈ Fl v E t := by tauto
    rw [mem_flipsF] at h2
    rcases h2 with h2 | h2
    · exact absurd h2.1 h
    · exact Or.inr (Or.inl h2)

/-! ### Confinement and the ends of an error set -/

theorem confined_run {c d : ℤ} (hE : E ⊆ Ico c d) (t : ℕ) : Confined (run v E t) c d :=
  Confined.iterate (s := ⟨E, fun _ => 0, fun _ => 0⟩) ⟨hE, fun _ _ => rfl, fun _ _ => rfl⟩ t

theorem An_mem_Icc {c d : ℤ} (hE : E ⊆ Ico c d) {t : ℕ} {x : ℤ} (hx : x ∈ An v E t) :
    c ≤ x ∧ x ≤ d :=
  anyons_subset_Icc' (confined_run hE t).sub hx

/-- The leftmost anyon has another anyon on its right. -/
theorem exists_right {F : Finset ℤ} {f : ℤ} (hf : f ∈ anyons F)
    (hmin : ∀ x ∈ anyons F, f ≤ x) : ∃ y ∈ anyons F, f < y := by
  rw [mem_anyons] at hf
  by_cases h : f ∈ F
  · have hne : F.Nonempty := ⟨f, h⟩
    refine ⟨F.max' hne + 1, ?_, ?_⟩
    · rw [mem_anyons]
      have h1 : F.max' hne ∈ F := F.max'_mem hne
      have h2 : F.max' hne + 1 ∉ F := fun h2 => by
        have := F.le_max' _ h2; omega
      simp [h1, h2]
    · have := F.le_max' f h; omega
  · have h' : f - 1 ∈ F := by by_contra h'; simp [h, h'] at hf
    have hne : F.Nonempty := ⟨f - 1, h'⟩
    exfalso
    have hm : F.min' hne ∈ anyons F := by
      rw [mem_anyons]
      have h1 : F.min' hne ∈ F := F.min'_mem hne
      have h2 : F.min' hne - 1 ∉ F := fun h2 => by
        have := F.min'_le _ h2; omega
      simp [h1, h2]
    have := hmin _ hm
    have := F.min'_le _ h'
    omega

/-- The rightmost anyon has another anyon on its left. -/
theorem exists_left {F : Finset ℤ} {g : ℤ} (hg : g ∈ anyons F)
    (hmax : ∀ x ∈ anyons F, x ≤ g) : ∃ y ∈ anyons F, y < g := by
  rw [mem_anyons] at hg
  by_cases h : g - 1 ∈ F
  · have hne : F.Nonempty := ⟨g - 1, h⟩
    refine ⟨F.min' hne, ?_, ?_⟩
    · rw [mem_anyons]
      have h1 : F.min' hne ∈ F := F.min'_mem hne
      have h2 : F.min' hne - 1 ∉ F := fun h2 => by
        have := F.min'_le _ h2; omega
      simp [h1, h2]
    · have := F.min'_le (g - 1) h; omega
  · have h' : g ∈ F := by by_contra h'; simp [h, h'] at hg
    have hne : F.Nonempty := ⟨g, h'⟩
    exfalso
    have hm : F.max' hne + 1 ∈ anyons F := by
      rw [mem_anyons]
      have h1 : F.max' hne ∈ F := F.max'_mem hne
      have h2 : F.max' hne + 1 ∉ F := fun h2 => by
        have := F.le_max' _ h2; omega
      simp [h1, h2]
    have := hmax _ hm
    have := F.le_max' _ h'
    omega

/-! ### Holes of the messages -/

/-- **A hole of `m⁻` between two anyons traces back to the initial island.** -/
theorem hole_mm (hv : 1 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) :
    ∀ t : ℕ, ∀ r : ℤ, (∃ a ∈ An v E t, a ≤ r) → (∃ b ∈ An v E t, r < b) →
      Mm v E t r = 0 → r + ((t * v : ℕ) : ℤ) < d := by
  intro t
  induction t with
  | zero =>
    intro r _ ⟨b, hb, hrb⟩ _
    have := (An_mem_Icc hE hb).2
    simp only [Nat.zero_mul, Nat.cast_zero, add_zero]
    omega
  | succ t ih =>
    intro r ⟨a, ha, har⟩ ⟨b, hb, hrb⟩ h0
    by_cases hnear : ∃ i : ℕ, 1 ≤ i ∧ i ≤ v ∧ r + i ∈ An v E (t + 1)
    · exfalso
      classical
      let i := Nat.find hnear
      have hi := Nat.find_spec hnear
      have := iterate_substepM_of_mem (A := An v E (t + 1)) (run v E (t + 1)).mm (j := v)
        (i := i) (r := r) hi.1 hi.2.1 hi.2.2 (fun i' h1 h2 hA => Nat.find_min hnear h2
          ⟨h1, by have := hi.2.1; omega, hA⟩)
      rw [Mm] at h0
      rw [h0] at this
      have := hi.1
      omega
    push Not at hnear
    have hno : ∀ i : ℕ, 1 ≤ i → i ≤ v → r + i ∉ An v E (t + 1) := fun i h1 h2 hA =>
      hnear i h1 h2 hA
    have h1 := iterate_substepM_of_none (A := An v E (t + 1)) (run v E (t + 1)).mm v hno
    rw [← Mm, h0, run_succ_mm] at h1
    have hMt : Mm v E t (r + v) = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      omega
    have hb' : r + v < b := by
      by_contra hle
      exact hno (b - r).toNat (by omega) (by omega) (by
        rw [show r + ((b - r).toNat : ℤ) = b by omega]; exact hb)
    have hA' : ∃ a' ∈ An v E t, a' ≤ r + v := by
      rcases prov ha with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨a, h, by omega⟩
      · exact ⟨a + 1, h, by omega⟩
      · exact ⟨a - 1, h, by omega⟩
    have hB' : ∃ b' ∈ An v E t, r + v < b' := by
      rcases prov hb with h | ⟨h, -⟩ | ⟨h, hm⟩
      · exact ⟨b, h, hb'⟩
      · exact ⟨b + 1, h, by omega⟩
      · by_cases hbe : b - 1 = r + v
        · exact absurd (hbe ▸ hm.1) (by rw [hMt]; exact fun h => h rfl)
        · exact ⟨b - 1, h, by omega⟩
    have := ih (r + v) hA' hB' hMt
    have e : ((t + 1) * v : ℕ) = t * v + v := by ring
    rw [e]
    push_cast at this ⊢
    omega

/-- **A hole of `m⁺` between two anyons traces back to the initial island.** -/
theorem hole_mp (hv : 1 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) :
    ∀ t : ℕ, ∀ r : ℤ, (∃ a ∈ An v E t, a < r) → (∃ b ∈ An v E t, r ≤ b) →
      Mp v E t r = 0 → c + ((t * v : ℕ) : ℤ) < r := by
  intro t
  induction t with
  | zero =>
    intro r ⟨a, ha, har⟩ _ _
    have := (An_mem_Icc hE ha).1
    simp only [Nat.zero_mul, Nat.cast_zero, add_zero]
    omega
  | succ t ih =>
    intro r ⟨a, ha, har⟩ ⟨b, hb, hrb⟩ h0
    by_cases hnear : ∃ i : ℕ, 1 ≤ i ∧ i ≤ v ∧ r - i ∈ An v E (t + 1)
    · exfalso
      classical
      let i := Nat.find hnear
      have hi := Nat.find_spec hnear
      have := iterate_substepP_of_mem (A := An v E (t + 1)) (run v E (t + 1)).mp (j := v)
        (i := i) (r := r) hi.1 hi.2.1 hi.2.2 (fun i' h1 h2 hA => Nat.find_min hnear h2
          ⟨h1, by have := hi.2.1; omega, hA⟩)
      rw [Mp] at h0
      rw [h0] at this
      have := hi.1
      omega
    push Not at hnear
    have hno : ∀ i : ℕ, 1 ≤ i → i ≤ v → r - i ∉ An v E (t + 1) := fun i h1 h2 hA =>
      hnear i h1 h2 hA
    have h1 := iterate_substepP_of_none (A := An v E (t + 1)) (run v E (t + 1)).mp v hno
    rw [← Mp, h0, run_succ_mp] at h1
    have hMt : Mp v E t (r - v) = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      omega
    have ha' : a < r - v := by
      by_contra hle
      exact hno (r - a).toNat (by omega) (by omega) (by
        rw [show r - ((r - a).toNat : ℤ) = a by omega]; exact ha)
    have hA' : ∃ a' ∈ An v E t, a' < r - v := by
      rcases prov ha with h | ⟨h, hm⟩ | ⟨h, -⟩
      · exact ⟨a, h, ha'⟩
      · by_cases hae : a + 1 = r - v
        · exact absurd (hae ▸ hm.1) (by rw [hMt]; exact fun h => h rfl)
        · exact ⟨a + 1, h, by omega⟩
      · exact ⟨a - 1, h, by omega⟩
    have hB' : ∃ b' ∈ An v E t, r - v ≤ b' := by
      rcases prov hb with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨b, h, by omega⟩
      · exact ⟨b + 1, h, by omega⟩
      · exact ⟨b - 1, h, by omega⟩
    have := ih (r - v) hA' hB' hMt
    have e : ((t + 1) * v : ℕ) = t * v + v := by ring
    rw [e]
    push_cast at this ⊢
    omega

/-- **After `t₀`, every site between two anyons has a message from the right.** -/
theorem mm_ne_zero (hv : 1 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t : ℕ}
    (ht : d - c ≤ ((t * v : ℕ) : ℤ)) {r : ℤ} {a b : ℤ} (ha : a ∈ An v E t) (har : a ≤ r)
    (hb : b ∈ An v E t) (hrb : r < b) : Mm v E t r ≠ 0 := fun h0 => by
  have := hole_mm hv hE t r ⟨a, ha, har⟩ ⟨b, hb, hrb⟩ h0
  have := (An_mem_Icc hE ha).1
  omega

/-- **After `t₀`, every site between two anyons has a message from the left.** -/
theorem mp_ne_zero (hv : 1 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t : ℕ}
    (ht : d - c ≤ ((t * v : ℕ) : ℤ)) {r : ℤ} {a b : ℤ} (ha : a ∈ An v E t) (har : a < r)
    (hb : b ∈ An v E t) (hrb : r ≤ b) : Mp v E t r ≠ 0 := fun h0 => by
  have := hole_mp hv hE t r ⟨a, ha, har⟩ ⟨b, hb, hrb⟩ h0
  have := (An_mem_Icc hE hb).2
  omega

/-! ### The fronts -/

theorem An_shift {t₀ s : ℕ} : An v E (t₀ + (s + 1)) = An v E (t₀ + s + 1) := rfl

/-- **The left front.** If `d - c ≤ t₀ v`, then at time `t₀ + s` every anyon is at `c + s` or
right of it, and no `m⁺` message is stored at the sites `r` with `r + v ≤ c + s + 1`. -/
theorem erosion_left (hv : 2 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t₀ : ℕ}
    (ht₀ : d - c ≤ ((t₀ * v : ℕ) : ℤ)) : ∀ s : ℕ,
    (∀ x ∈ An v E (t₀ + s), c + s ≤ x) ∧
      (∀ r : ℤ, r + v ≤ c + s + 1 → (run v E (t₀ + s)).mp r = 0) := by
  intro s
  induction s with
  | zero =>
    refine ⟨fun x hx => by simpa using (An_mem_Icc hE hx).1, fun r hr => ?_⟩
    exact (confined_run hE t₀).mp_zero r (by push_cast at hr; omega)
  | succ s ih =>
    obtain ⟨hL, hP⟩ := ih
    set t := t₀ + s with htdef
    have ht : d - c ≤ ((t * v : ℕ) : ℤ) :=
      le_trans ht₀ (by exact_mod_cast Nat.mul_le_mul_right v (by omega))
    have hMp : ∀ r : ℤ, (r ≤ c + s ∨ (r = c + s + 1 ∧ c + s ∉ An v E t)) → Mp v E t r = 0 := by
      intro r hr
      have hno : ∀ i : ℕ, 1 ≤ i → i ≤ v → r - i ∉ An v E t := by
        intro i h1 h2 hA
        have := hL _ hA
        rcases hr with hr | ⟨rfl, hf⟩
        · omega
        · by_cases hi : (i : ℤ) = 1
          · rw [show c + s + 1 - (i : ℤ) = c + s by omega] at hA
            exact hf hA
          · omega
      have h := iterate_substepP_of_none (A := An v E t) (run v E t).mp v hno
      rw [Mp, h, hP (r - v) (by rcases hr with hr | ⟨rfl, _⟩ <;> omega)]
      simp
    refine ⟨fun x hx => ?_, fun r hr => ?_⟩
    · by_contra hlt
      have hxle : x ≤ c + s := by push_cast at hlt; omega
      rw [show t₀ + (s + 1) = t + 1 by omega, mem_An_succ] at hx
      have hF1 : x - 1 ∉ Fl v E t := by
        rw [mem_flipsF]
        rintro (⟨hA, -⟩ | ⟨hA, hm⟩)
        · have := hL _ hA; omega
        · rw [sub_add_cancel] at hA hm
          exact hm.1 (hMp x (Or.inl hxle))
      have hF2 : x ∈ Fl v E t ↔ (x ∈ An v E t ∧ x = c + s) := by
        rw [mem_flipsF]
        constructor
        · rintro (⟨hA, -⟩ | ⟨hA, hm⟩)
          · exact ⟨hA, by have := hL _ hA; omega⟩
          · have := hL _ hA
            by_cases hxe : x + 1 = c + s + 1
            · by_contra hn
              have hfA : c + s ∉ An v E t := fun h =>
                hn ⟨by rwa [show x = c + s by omega], by omega⟩
              exact hm.1 (hMp (x + 1) (Or.inr ⟨hxe, hfA⟩))
            · exact absurd (hMp (x + 1) (Or.inl (by omega))) hm.1
        · rintro ⟨hA, hxe⟩
          left
          refine ⟨hA, ?_, Or.inl (hMp x (Or.inl hxle))⟩
          obtain ⟨b, hb, hxb⟩ := exists_right hA (fun y hy => by have := hL y hy; omega)
          exact mm_ne_zero (by omega) hE ht hA le_rfl hb hxb
      by_cases hA : x ∈ An v E t
      · have hxe : x = c + s := by have := hL _ hA; omega
        have := hx.1 hA
        exact hF1 (this.2 (hF2.2 ⟨hA, hxe⟩))
      · have : ¬ ((x - 1 ∈ Fl v E t) ↔ (x ∈ Fl v E t)) := fun h => hA (hx.2 h)
        exact this ⟨fun h => absurd h hF1, fun h => absurd (hF2.1 h).1 hA⟩
    · rw [show t₀ + (s + 1) = t + 1 by omega, run_succ_mp]
      exact hMp r (Or.inl (by push_cast at hr; omega))

/-- **The right front.** If `d - c ≤ t₀ v`, then at time `t₀ + s` every anyon is at `d - s` or
left of it, and no `m⁻` message is stored at the sites `r` with `d - s - 1 ≤ r - v`. -/
theorem erosion_right (hv : 2 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t₀ : ℕ}
    (ht₀ : d - c ≤ ((t₀ * v : ℕ) : ℤ)) : ∀ s : ℕ,
    (∀ x ∈ An v E (t₀ + s), x ≤ d - s) ∧
      (∀ r : ℤ, d - s - 1 ≤ r - v → (run v E (t₀ + s)).mm r = 0) := by
  intro s
  induction s with
  | zero =>
    refine ⟨fun x hx => by simpa using (An_mem_Icc hE hx).2, fun r hr => ?_⟩
    exact (confined_run hE t₀).mm_zero r (by push_cast at hr; omega)
  | succ s ih =>
    obtain ⟨hL, hQ⟩ := ih
    set t := t₀ + s with htdef
    have ht : d - c ≤ ((t * v : ℕ) : ℤ) :=
      le_trans ht₀ (by exact_mod_cast Nat.mul_le_mul_right v (by omega))
    have hMm : ∀ r : ℤ, (d - s ≤ r ∨ (r = d - s - 1 ∧ d - s ∉ An v E t)) → Mm v E t r = 0 := by
      intro r hr
      have hno : ∀ i : ℕ, 1 ≤ i → i ≤ v → r + i ∉ An v E t := by
        intro i h1 h2 hA
        have := hL _ hA
        rcases hr with hr | ⟨rfl, hf⟩
        · omega
        · by_cases hi : (i : ℤ) = 1
          · rw [show d - s - 1 + (i : ℤ) = d - s by omega] at hA
            exact hf hA
          · omega
      have h := iterate_substepM_of_none (A := An v E t) (run v E t).mm v hno
      rw [Mm, h, hQ (r + v) (by rcases hr with hr | ⟨rfl, _⟩ <;> omega)]
      simp
    refine ⟨fun x hx => ?_, fun r hr => ?_⟩
    · by_contra hlt
      have hxge : d - s ≤ x := by push_cast at hlt; omega
      rw [show t₀ + (s + 1) = t + 1 by omega, mem_An_succ] at hx
      have hF1 : x ∉ Fl v E t := by
        rw [mem_flipsF]
        rintro (⟨hA, hm⟩ | ⟨hA, -⟩)
        · exact hm.1 (hMm x (Or.inl hxge))
        · have := hL _ hA; omega
      have hF2 : x - 1 ∈ Fl v E t ↔ (x ∈ An v E t ∧ x = d - s) := by
        rw [mem_flipsF, sub_add_cancel]
        constructor
        · rintro (⟨hA, hm⟩ | ⟨hA, -⟩)
          · have := hL _ hA
            by_cases hxe : x - 1 = d - s - 1
            · by_contra hn
              have hgA : d - s ∉ An v E t := fun h =>
                hn ⟨by rwa [show x = d - s by omega], by omega⟩
              exact hm.1 (hMm (x - 1) (Or.inr ⟨hxe, hgA⟩))
            · exact absurd (hMm (x - 1) (Or.inl (by omega))) hm.1
          · exact ⟨hA, by have := hL _ hA; omega⟩
        · rintro ⟨hA, hxe⟩
          right
          refine ⟨hA, ?_, Or.inl (hMm x (Or.inl hxge))⟩
          obtain ⟨a, ha, hax⟩ := exists_left hA (fun y hy => by have := hL y hy; omega)
          exact mp_ne_zero (by omega) hE ht ha hax hA le_rfl
      by_cases hA : x ∈ An v E t
      · have hxe : x = d - s := by have := hL _ hA; omega
        have := hx.1 hA
        exact hF1 (this.1 (hF2.2 ⟨hA, hxe⟩))
      · have : ¬ ((x - 1 ∈ Fl v E t) ↔ (x ∈ Fl v E t)) := fun h => hA (hx.2 h)
        exact this ⟨fun h => absurd (hF2.1 h).1 hA, fun h => absurd h hF1⟩
    · rw [show t₀ + (s + 1) = t + 1 by omega, run_succ_mm]
      exact hMm r (Or.inl (by push_cast at hr; omega))

/-- **Linear erosion of an isolated island at finite speed** (Lake, arXiv:2506.03266, eq. (40)
in one dimension, for the decoder of Definition 3.1 with trivial initial messages): for an error
set in `[c, d)`, a speed `v ≥ 2` and `d - c ≤ t₀ v`, every anyon at a time `t ≥ t₀` lies in
`[c + (t - t₀), d - (t - t₀)]`. -/
theorem erosion (hv : 2 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t₀ : ℕ}
    (ht₀ : d - c ≤ ((t₀ * v : ℕ) : ℤ)) {t : ℕ} (ht : t₀ ≤ t) {x : ℤ}
    (hx : x ∈ anyons (run v E t).E) :
    c + ((t - t₀ : ℕ) : ℤ) ≤ x ∧ x ≤ d - ((t - t₀ : ℕ) : ℤ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  exact ⟨(erosion_left hv hE ht₀ s).1 x hx, (erosion_right hv hE ht₀ s).1 x hx⟩

/-- **An isolated island is decoded in time `t₀ + ⌈w/2⌉`**: if `d - c ≤ t₀ v` and `d - c < 2 s`,
no anyon is left at time `t₀ + s`. -/
theorem erosion_decoded (hv : 2 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t₀ : ℕ}
    (ht₀ : d - c ≤ ((t₀ * v : ℕ) : ℤ)) {s : ℕ} (hs : d - c < 2 * (s : ℤ)) :
    anyons (run v E (t₀ + s)).E = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have := erosion hv hE ht₀ (Nat.le_add_right t₀ s) hx
  rw [Nat.add_sub_cancel_left] at this
  omega

/-- **After `t₀`, every anyon has a message** (the hypothesis `hni` of the zone lemma, for
`t ≥ t₀`): if `d - c ≤ t v`, every anyon at time `t` has a nonzero `m⁺` or `m⁻` after the substeps
of step `t`, that is, in `run v E (t + 1)`. -/
theorem has_msg (hv : 1 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t : ℕ}
    (ht : d - c ≤ ((t * v : ℕ) : ℤ)) {x : ℤ} (hx : x ∈ anyons (run v E t).E) :
    (run v E (t + 1)).mp x ≠ 0 ∨ (run v E (t + 1)).mm x ≠ 0 := by
  rw [run_succ_mp, run_succ_mm]
  by_cases hr : ∃ b ∈ An v E t, x < b
  · obtain ⟨b, hb, hxb⟩ := hr
    exact Or.inr (mm_ne_zero hv hE ht hx le_rfl hb hxb)
  · push Not at hr
    obtain ⟨a, ha, hax⟩ := exists_left hx hr
    exact Or.inl (mp_ne_zero hv hE ht ha hax hx le_rfl)

/-- A finite error set without anyons is empty. -/
theorem eq_empty_of_anyons_eq_empty {F : Finset ℤ} (h : anyons F = ∅) : F = ∅ := by
  by_contra hne
  have hne' : F.Nonempty := Finset.ne_empty_iff_nonempty.1 hne
  have hm : F.min' hne' ∈ anyons F := by
    rw [mem_anyons]
    have h1 : F.min' hne' ∈ F := F.min'_mem hne'
    have h2 : F.min' hne' - 1 ∉ F := fun h2 => by
      have := F.min'_le _ h2; omega
    simp [h1, h2]
  rw [h] at hm
  exact notMem_empty _ hm

/-- **Clearing**: if `d - c ≤ t₀ v` and `d - c < 2 s`, the error set is empty at every time
`t ≥ t₀ + s`. -/
theorem erosion_clear (hv : 2 ≤ v) {c d : ℤ} (hE : E ⊆ Ico c d) {t₀ : ℕ}
    (ht₀ : d - c ≤ ((t₀ * v : ℕ) : ℤ)) {s : ℕ} (hs : d - c < 2 * (s : ℤ)) {t : ℕ}
    (ht : t₀ + s ≤ t) : (run v E t).E = ∅ := by
  refine eq_empty_of_anyons_eq_empty (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
  have := erosion hv hE ht₀ (show t₀ ≤ t by omega) hx
  have h2 : (s : ℤ) ≤ ((t - t₀ : ℕ) : ℤ) := by exact_mod_cast (by omega : s ≤ t - t₀)
  omega

end LakeFin
