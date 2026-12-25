/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteV

/-!
# The zone lemma at finite speed

Lake's decoder at speed `v` (`FTQCLean.FT.Lake.FiniteV`), run from trivial messages. A small error
set `S ⊆ [c, d)` inside a larger configuration `E` evolves as if alone, as long as two things hold.
The empty margins around `S` exceed its width plus the elapsed time. And every anyon of the isolated
run of `S` receives some message from the inside.

## Main results

* `LakeFin.msgP_spec`, `LakeFin.msgP_compare`: a message is `0` or the first hit of the backward
  ray. If two anyon histories agree along the first `K` sites of a ray and the second has no hit
  beyond, the messages agree, or the second is `0` and the first is `0` or larger than `K`.
* `LakeFin.move_eq_of_dom`, **domination**: on each side the full message equals the isolated one,
  or the isolated one is `0` and the full one exceeds `K`. If the isolated messages are at most `K`
  and not both `0`, the moves agree.
* `LakeFin.zone_iterate`, **zone lemma at speed `v`**: `S ⊆ [c, d)` of width `W`, `E` agrees with
  `S` on `[l, h)`, both margins at least `W + T + 1`, and every anyon of the isolated run of `S`
  gets a message during the first `T + 1` steps. Then for `t ≤ T + 1` the run of `E` agrees with the
  isolated run of `S` on `[l + t, h - t)`.

## Scope

The hypothesis that every anyon of the isolated run receives some message is where the finite-`v`
erosion lemma enters (Lake, Sec. 4, eq. (40)). It is not proved here. The margin is in terms of the
width `W`, because inside messages are at most `W`. Messages from outside, including stale ones,
exceed `W`. For a large set with small internal gaps, a per-anyon version with `K` the anyon's own
inside message would allow smaller margins. `msgP_compare` and `move_eq_of_dom` are stated for any
`K`.
-/

open Finset

namespace LakeFin

open LakeInf

/-! ### First hits -/

/-- The message is `0` with no hit, or the first hit. -/
theorem msgP_spec (A : ℕ → Finset ℤ) (τ : ℕ) (r : ℤ) :
    (msgP A τ r = 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ τ → r - k ∉ A (τ - k)) ∨
    (1 ≤ msgP A τ r ∧ msgP A τ r ≤ τ ∧ r - msgP A τ r ∈ A (τ - msgP A τ r) ∧
      ∀ k : ℕ, 1 ≤ k → k < msgP A τ r → r - k ∉ A (τ - k)) := by
  classical
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ τ ∧ r - k ∈ A (τ - k)
  · right
    let k := Nat.find h
    have hk := Nat.find_spec h
    have hmin : ∀ k' : ℕ, 1 ≤ k' → k' < k → r - k' ∉ A (τ - k') := fun k' h1 h2 hk' =>
      Nat.find_min h h2 ⟨h1, by omega, hk'⟩
    have := msgP_of_hit (A := A) hk.1 hk.2.1 hk.2.2 hmin
    rw [this]
    exact ⟨hk.1, hk.2.1, hk.2.2, hmin⟩
  · left
    push Not at h
    have hno : ∀ k : ℕ, 1 ≤ k → k ≤ τ → r - k ∉ A (τ - k) := fun k h1 h2 => h k h1 h2
    exact ⟨msgP_of_no_hit hno, hno⟩

theorem msgM_spec (A : ℕ → Finset ℤ) (τ : ℕ) (r : ℤ) :
    (msgM A τ r = 0 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ τ → r + k ∉ A (τ - k)) ∨
    (1 ≤ msgM A τ r ∧ msgM A τ r ≤ τ ∧ r + msgM A τ r ∈ A (τ - msgM A τ r) ∧
      ∀ k : ℕ, 1 ≤ k → k < msgM A τ r → r + k ∉ A (τ - k)) := by
  classical
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ τ ∧ r + k ∈ A (τ - k)
  · right
    let k := Nat.find h
    have hk := Nat.find_spec h
    have hmin : ∀ k' : ℕ, 1 ≤ k' → k' < k → r + k' ∉ A (τ - k') := fun k' h1 h2 hk' =>
      Nat.find_min h h2 ⟨h1, by omega, hk'⟩
    have := msgM_of_hit (A := A) hk.1 hk.2.1 hk.2.2 hmin
    rw [this]
    exact ⟨hk.1, hk.2.1, hk.2.2, hmin⟩
  · left
    push Not at h
    have hno : ∀ k : ℕ, 1 ≤ k → k ≤ τ → r + k ∉ A (τ - k) := fun k h1 h2 => h k h1 h2
    exact ⟨msgM_of_no_hit hno, hno⟩

/-- **Comparison of two histories.** If two anyon histories agree along the first `K` sites of the
backward ray from `r`, and the second has no hit beyond, then the messages agree, or the second is
`0` and the first is `0` or larger than `K`. -/
theorem msgP_compare {A B : ℕ → Finset ℤ} {τ K : ℕ} {r : ℤ}
    (hag : ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ K → (r - k ∈ A (τ - k) ↔ r - k ∈ B (τ - k)))
    (hB : ∀ k : ℕ, 1 ≤ k → k ≤ τ → K < k → r - k ∉ B (τ - k)) :
    msgP A τ r = msgP B τ r ∨ (msgP B τ r = 0 ∧ (msgP A τ r = 0 ∨ K < msgP A τ r)) := by
  rcases msgP_spec B τ r with ⟨hB0, hBno⟩ | ⟨b1, b2, b3, b4⟩
  · right
    refine ⟨hB0, ?_⟩
    rcases msgP_spec A τ r with ⟨hA0, -⟩ | ⟨a1, a2, a3, -⟩
    · exact Or.inl hA0
    · right
      by_contra hle
      push Not at hle
      exact hBno _ a1 a2 ((hag _ a1 a2 hle).1 a3)
  · left
    have hbK : msgP B τ r ≤ K := by
      by_contra h; exact hB _ b1 b2 (by omega) b3
    rcases msgP_spec A τ r with ⟨hA0, hAno⟩ | ⟨a1, a2, a3, a4⟩
    · exact absurd ((hag _ b1 b2 hbK).2 b3) (hAno _ b1 b2)
    · rcases lt_trichotomy (msgP A τ r) (msgP B τ r) with h | h | h
      · exact absurd ((hag _ a1 a2 (by omega)).1 a3) (b4 _ a1 h)
      · exact h
      · exact absurd ((hag _ b1 b2 hbK).2 b3) (a4 _ b1 h)

theorem msgM_compare {A B : ℕ → Finset ℤ} {τ K : ℕ} {r : ℤ}
    (hag : ∀ k : ℕ, 1 ≤ k → k ≤ τ → k ≤ K → (r + k ∈ A (τ - k) ↔ r + k ∈ B (τ - k)))
    (hB : ∀ k : ℕ, 1 ≤ k → k ≤ τ → K < k → r + k ∉ B (τ - k)) :
    msgM A τ r = msgM B τ r ∨ (msgM B τ r = 0 ∧ (msgM A τ r = 0 ∨ K < msgM A τ r)) := by
  rcases msgM_spec B τ r with ⟨hB0, hBno⟩ | ⟨b1, b2, b3, b4⟩
  · right
    refine ⟨hB0, ?_⟩
    rcases msgM_spec A τ r with ⟨hA0, -⟩ | ⟨a1, a2, a3, -⟩
    · exact Or.inl hA0
    · right
      by_contra hle
      push Not at hle
      exact hBno _ a1 a2 ((hag _ a1 a2 hle).1 a3)
  · left
    have hbK : msgM B τ r ≤ K := by
      by_contra h; exact hB _ b1 b2 (by omega) b3
    rcases msgM_spec A τ r with ⟨hA0, hAno⟩ | ⟨a1, a2, a3, a4⟩
    · exact absurd ((hag _ b1 b2 hbK).2 b3) (hAno _ b1 b2)
    · rcases lt_trichotomy (msgM A τ r) (msgM B τ r) with h | h | h
      · exact absurd ((hag _ a1 a2 (by omega)).1 a3) (b4 _ a1 h)
      · exact h
      · exact absurd ((hag _ b1 b2 hbK).2 b3) (a4 _ b1 h)

/-! ### Decisions under domination -/

/-- **Domination.** On each side the full message equals the alone message, or the alone message
is `0` and the full one exceeds `K`. The alone messages are at most `K`, and not both `0`. Then
the anyon makes the same move. -/
theorem move_eq_of_dom {fp fm ap am K : ℕ}
    (hp : fp = ap ∨ (ap = 0 ∧ (fp = 0 ∨ K < fp))) (hm : fm = am ∨ (am = 0 ∧ (fm = 0 ∨ K < fm)))
    (hap : ap ≤ K) (ham : am ≤ K) (hne : ap ≠ 0 ∨ am ≠ 0) :
    (MoveRF (fun _ => fp) (fun _ => fm) 0 ↔ MoveRF (fun _ => ap) (fun _ => am) 0) ∧
      (MoveLF (fun _ => fp) (fun _ => fm) 0 ↔ MoveLF (fun _ => ap) (fun _ => am) 0) := by
  simp only [MoveRF, MoveLF]
  omega

theorem mem_flipsF_iff {A : Finset ℤ} {mp mm : ℤ → ℕ} {e : ℤ} :
    e ∈ flipsF A mp mm ↔ (e ∈ A ∧ MoveRF mp mm e) ∨ (e + 1 ∈ A ∧ MoveLF mp mm (e + 1)) := by
  unfold flipsF
  rw [mem_union, mem_filter, mem_image]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · rw [mem_filter] at hx; exact Or.inr (by simpa using hx)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨e + 1, mem_filter.2 h, by ring⟩

theorem run_succ_eq (v : ℕ) (E : Finset ℤ) (t : ℕ) : run v E (t + 1) = stepF v (run v E t) := by
  simp only [run]; rw [Function.iterate_succ_apply']

/-! ### The zone lemma at finite speed -/

/-- **Zone lemma at speed `v`, from trivial messages.** Let `S ⊆ [c, d)` (width `W = d - c`) and
let `E` agree with `S` on `[l, h)`, with both margins at least `W + T + 1`. Suppose that during the
first `T + 1` steps every anyon of the isolated run of `S` receives some message (from the inside).
Then for `t ≤ T + 1` the full run of `E` agrees with the isolated run of `S` on `[l + t, h - t)`:
messages from outside reach the island anyons only with values larger than any inside message,
and so never change a move. -/
theorem zone_iterate {v : ℕ} {E S : Finset ℤ} {c d l h : ℤ} {T : ℕ}
    (hS : S ⊆ Ico c d) (hcd : c ≤ d) (hag : ∀ e, l ≤ e → e < h → (e ∈ E ↔ e ∈ S))
    (hl : d - c + T + 1 ≤ c - l) (hh : d - c + T + 1 ≤ h - d)
    (hni : ∀ t ≤ T, ∀ x ∈ anyons (run v S t).E,
      (run v S (t + 1)).mp x ≠ 0 ∨ (run v S (t + 1)).mm x ≠ 0) :
    ∀ t ≤ T + 1, ∀ e, l + t ≤ e → e < h - t → (e ∈ (run v E t).E ↔ e ∈ (run v S t).E) := by
  -- the isolated run stays in `[c, d]`
  have hconf : ∀ t, (run v S t).E ⊆ Ico c d := fun t =>
    (Confined.iterate (v := v) (s := ⟨S, fun _ => 0, fun _ => 0⟩) (c := c) (d := d)
      ⟨hS, fun _ _ => rfl, fun _ _ => rfl⟩ t).sub
  have hA : ∀ t, ∀ x ∈ anyons (run v S t).E, c ≤ x ∧ x ≤ d := fun t x hx =>
    anyons_subset_Icc' (hconf t) hx
  set W : ℤ := d - c with hW
  -- strengthened statement: agreement at all earlier times
  have main : ∀ t ≤ T + 1, ∀ s ≤ t, ∀ e, l + s ≤ e → e < h - s →
      (e ∈ (run v E s).E ↔ e ∈ (run v S s).E) := by
    intro t ht
    induction t with
    | zero =>
      intro s hs e h1 h2
      have : s = 0 := by omega
      subst this
      simpa [run] using hag e (by simpa using h1) (by simpa using h2)
    | succ t ih =>
      have ih' := ih (by omega)
      intro s hs
      rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
      · exact ih' s (by omega)
      have hst : s = t + 1 := by omega
      subst hst
      intro e h1 h2
      -- anyon status agrees near `e`
      have hanyon : ∀ s' ≤ t, ∀ x, l + s' + 1 ≤ x → x ≤ h - s' - 1 →
          (x ∈ anyons (run v E s').E ↔ x ∈ anyons (run v S s').E) := by
        intro s' hs'' x hx1 hx2
        have a1 := ih' s' hs'' x (by omega) (by omega)
        have a2 := ih' s' hs'' (x - 1) (by omega) (by omega)
        simp only [mem_anyons, ne_eq, decide_eq_decide, a1, a2]
      -- messages: compare the two histories along the rays
      have hτ : ∀ σ, σ < (t + 1) * v → σ / v ≤ t := fun σ hσ => by
        have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hσ)
        omega
      have hmsg : ∀ x ∈ anyons (run v S t).E,
          (MoveRF (run v E (t + 1)).mp (run v E (t + 1)).mm x ↔
            MoveRF (run v S (t + 1)).mp (run v S (t + 1)).mm x) ∧
          (MoveLF (run v E (t + 1)).mp (run v E (t + 1)).mm x ↔
            MoveLF (run v S (t + 1)).mp (run v S (t + 1)).mm x) := by
        intro x hx
        have hxc := hA t x hx
        have hWn : 0 ≤ W := by omega
        obtain ⟨hEp, hEm⟩ := run_msg v E (t + 1)
        obtain ⟨hSp, hSm⟩ := run_msg v S (t + 1)
        set τ := (t + 1) * v
        have cp := msgP_compare (A := hist v E) (B := hist v S) (τ := τ) (K := W.toNat) (r := x)
          (fun k h1 h2 h3 => by
            unfold hist
            have hs := hτ (τ - k) (by omega)
            have hk : (k : ℤ) ≤ W := by have := Int.toNat_of_nonneg hWn; omega
            have hs' : (((τ - k) / v : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast hs
            exact hanyon _ hs _ (by omega) (by omega))
          (fun k h1 h2 h3 hk => by
            unfold hist at hk
            have h4 := hA _ _ hk
            have := Int.toNat_of_nonneg hWn
            omega)
        have cm := msgM_compare (A := hist v E) (B := hist v S) (τ := τ) (K := W.toNat) (r := x)
          (fun k h1 h2 h3 => by
            unfold hist
            have hs := hτ (τ - k) (by omega)
            have hk : (k : ℤ) ≤ W := by have := Int.toNat_of_nonneg hWn; omega
            have hs' : (((τ - k) / v : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast hs
            exact hanyon _ hs _ (by omega) (by omega))
          (fun k h1 h2 h3 hk => by
            unfold hist at hk
            have h4 := hA _ _ hk
            have := Int.toNat_of_nonneg hWn
            omega)
        -- inside messages are at most `W`
        have bp : msgP (hist v S) τ x ≤ W.toNat := by
          rcases msgP_spec (hist v S) τ x with ⟨h0, -⟩ | ⟨-, -, h3, -⟩
          · rw [h0]; exact Nat.zero_le _
          · have h3' : x - (msgP (hist v S) τ x : ℤ) ∈
                anyons (run v S ((τ - msgP (hist v S) τ x) / v)).E := h3
            have h4 := hA _ _ h3'
            have := Int.toNat_of_nonneg hWn
            omega
        have bm : msgM (hist v S) τ x ≤ W.toNat := by
          rcases msgM_spec (hist v S) τ x with ⟨h0, -⟩ | ⟨-, -, h3, -⟩
          · rw [h0]; exact Nat.zero_le _
          · have h3' : x + (msgM (hist v S) τ x : ℤ) ∈
                anyons (run v S ((τ - msgM (hist v S) τ x) / v)).E := h3
            have h4 := hA _ _ h3'
            have := Int.toNat_of_nonneg hWn
            omega
        have hne := hni t (by omega) x hx
        rw [hSp, hSm] at hne
        have := move_eq_of_dom cp cm bp bm hne
        rw [hEp, hEm, hSp, hSm]
        exact this
      -- one step
      have hE1 := ih' t le_rfl e (by omega) (by omega)
      rw [run_succ_eq, run_succ_eq]
      simp only [stepF, mem_union, mem_sdiff]
      have hf : e ∈ flipsF (anyons (run v E t).E)
            ((substepP (anyons (run v E t).E))^[v] (run v E t).mp)
            ((substepM (anyons (run v E t).E))^[v] (run v E t).mm) ↔
          e ∈ flipsF (anyons (run v S t).E)
            ((substepP (anyons (run v S t).E))^[v] (run v S t).mp)
            ((substepM (anyons (run v S t).E))^[v] (run v S t).mm) := by
        have q1 := hanyon t le_rfl e (by omega) (by omega)
        have q2 := hanyon t le_rfl (e + 1) (by omega) (by omega)
        have eE : (substepP (anyons (run v E t).E))^[v] (run v E t).mp = (run v E (t + 1)).mp := by
          rw [run_succ_eq]; rfl
        have eE' : (substepM (anyons (run v E t).E))^[v] (run v E t).mm = (run v E (t + 1)).mm := by
          rw [run_succ_eq]; rfl
        have eS : (substepP (anyons (run v S t).E))^[v] (run v S t).mp = (run v S (t + 1)).mp := by
          rw [run_succ_eq]; rfl
        have eS' : (substepM (anyons (run v S t).E))^[v] (run v S t).mm = (run v S (t + 1)).mm := by
          rw [run_succ_eq]; rfl
        rw [eE, eE', eS, eS', mem_flipsF_iff, mem_flipsF_iff, q1, q2]
        constructor
        · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
          · exact Or.inl ⟨hx, ((hmsg e hx).1).1 hm⟩
          · exact Or.inr ⟨hx, ((hmsg (e + 1) hx).2).1 hm⟩
        · rintro (⟨hx, hm⟩ | ⟨hx, hm⟩)
          · exact Or.inl ⟨hx, ((hmsg e hx).1).2 hm⟩
          · exact Or.inr ⟨hx, ((hmsg (e + 1) hx).2).2 hm⟩
      rw [hf, hE1]
  intro t ht
  exact main t ht t le_rfl

end LakeFin
