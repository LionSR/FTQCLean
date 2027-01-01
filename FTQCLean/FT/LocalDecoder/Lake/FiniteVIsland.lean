/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteVZone
import FTQCLean.FT.LocalDecoder.Lake.FiniteVErosion

/-!
# An isolated island clears at finite speed

Lake's decoder at speed `v` (arXiv:2506.03266 v4, Definition 3.1), run from no messages on an
error set `E`. Let `S ⊆ [c, d)` be an island of width `W = d - c` that `E` agrees with on a window
`[l, h)` around it.

* `LakeFin.zone_iterate'`: the zone lemma of `FTQCLean.FT.LocalDecoder.Lake.FiniteVZone`, with its
  hypothesis `hni` (every anyon of the isolated run has a message) needed only from a time `t₀` on.
  Before `t₀` the margins, at least `t₀ (v + 1)`, keep every outside anyon off the backward light
  rays.
* `LakeFin.island_clear`: **unconditional**. With `v ≥ 2`, `W ≤ t₀ v`, `W < 2 s` and margins at
  least `max (W + t₀ + s + 1) (t₀ (v + 1))` on both sides, `E` has no error in
  `[l + t₀ + s, h - t₀ - s)` at time `t₀ + s`. The hypothesis `hni` from `t₀` on is
  `LakeFin.has_msg`, and the clearing of the isolated run is `LakeFin.erosion_clear`, both in
  `FTQCLean.FT.LocalDecoder.Lake.FiniteVErosion`. With `t₀ = ⌈W/v⌉` and `s = ⌊W/2⌋ + 1`, the island
  clears in `⌈W/v⌉ + ⌊W/2⌋ + 1` steps.

Not proved here: clearing of the multi-scale hierarchy of islands from time `0`. The phase
argument of `FTQCLean.FT.LocalDecoder.Lake.FiniteVBackground` restarts each phase from the messages
left by the earlier phases, so it needs erosion from arbitrary messages (Lake, Cor. 4.6), which
`FiniteVErosion` does not provide; there it is the hypothesis `LakeFin.ErosionV`.
-/

open Finset

namespace LakeFin

open LakeInf

theorem msgP_le (A : ℕ → Finset ℤ) (τ : ℕ) (r : ℤ) : msgP A τ r ≤ τ := by
  rcases msgP_spec A τ r with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

theorem msgM_le (A : ℕ → Finset ℤ) (τ : ℕ) (r : ℤ) : msgM A τ r ≤ τ := by
  rcases msgM_spec A τ r with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

/-- **Zone lemma at speed `v`, with messages needed only from `t₀` on.** As
`LakeFin.zone_iterate`, with the extra margins `t₀ (v + 1)` on both sides, and the hypothesis `hni`
only for `t₀ ≤ t ≤ T`. -/
theorem zone_iterate' {v : ℕ} {E S : Finset ℤ} {c d l h : ℤ} {T : ℕ}
    (hS : S ⊆ Ico c d) (hcd : c ≤ d) (hag : ∀ e, l ≤ e → e < h → (e ∈ E ↔ e ∈ S))
    (hl : d - c + T + 1 ≤ c - l) (hh : d - c + T + 1 ≤ h - d)
    {t₀ : ℕ} (hl₀ : ((t₀ * (v + 1) : ℕ) : ℤ) ≤ c - l) (hh₀ : ((t₀ * (v + 1) : ℕ) : ℤ) ≤ h - d)
    (hni : ∀ t, t₀ ≤ t → t ≤ T → ∀ x ∈ anyons (run v S t).E,
      (run v S (t + 1)).mp x ≠ 0 ∨ (run v S (t + 1)).mm x ≠ 0) :
    ∀ t ≤ T + 1, ∀ e, l + t ≤ e → e < h - t → (e ∈ (run v E t).E ↔ e ∈ (run v S t).E) := by
  -- the isolated run stays in `[c, d]`
  have hconf : ∀ t, (run v S t).E ⊆ Ico c d := fun t =>
    (Confined.iterate (v := v) (s := ⟨S, fun _ => 0, fun _ => 0⟩) (c := c) (d := d)
      ⟨hS, fun _ _ => rfl, fun _ _ => rfl⟩ t).sub
  have hA : ∀ t, ∀ x ∈ anyons (run v S t).E, c ≤ x ∧ x ≤ d := fun t x hx =>
    anyons_subset_Icc (hconf t) hx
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
        rw [hEp, hEm, hSp, hSm]
        rcases Nat.lt_or_ge t t₀ with ht₀ | ht₀
        · -- before `t₀`: the whole ray lies in the agreement zone
          have hτ0 : ((τ : ℕ) : ℤ) + t + 1 ≤ ((t₀ * (v + 1) : ℕ) : ℤ) := by
            have : (t + 1) * v + t + 1 ≤ t₀ * (v + 1) := by nlinarith
            exact_mod_cast this
          have ep := msgP_compare (A := hist v E) (B := hist v S) (τ := τ) (K := τ) (r := x)
            (fun k h1 h2 h3 => by
              unfold hist
              have hs := hτ (τ - k) (by omega)
              have hs' : (((τ - k) / v : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast hs
              have hk : (k : ℤ) ≤ τ := by exact_mod_cast h2
              exact hanyon _ hs _ (by omega) (by omega))
            (fun k h1 h2 h3 => absurd h2 (by omega))
          have em := msgM_compare (A := hist v E) (B := hist v S) (τ := τ) (K := τ) (r := x)
            (fun k h1 h2 h3 => by
              unfold hist
              have hs := hτ (τ - k) (by omega)
              have hs' : (((τ - k) / v : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast hs
              have hk : (k : ℤ) ≤ τ := by exact_mod_cast h2
              exact hanyon _ hs _ (by omega) (by omega))
            (fun k h1 h2 h3 => absurd h2 (by omega))
          have lp := msgP_le (hist v E) τ x
          have lm := msgM_le (hist v E) τ x
          have e1 : msgP (hist v E) τ x = msgP (hist v S) τ x := by omega
          have e2 : msgM (hist v E) τ x = msgM (hist v S) τ x := by omega
          simp only [MoveRF, MoveLF, e1, e2, and_self]
        · have hne := hni t ht₀ (by omega) x hx
          rw [hSp, hSm] at hne
          exact move_eq_of_dom cp cm bp bm hne
      -- one step
      have hE1 := ih' t le_rfl e (by omega) (by omega)
      rw [run_succ, run_succ]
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
          rw [run_succ]; rfl
        have eE' : (substepM (anyons (run v E t).E))^[v] (run v E t).mm = (run v E (t + 1)).mm := by
          rw [run_succ]; rfl
        have eS : (substepP (anyons (run v S t).E))^[v] (run v S t).mp = (run v S (t + 1)).mp := by
          rw [run_succ]; rfl
        have eS' : (substepM (anyons (run v S t).E))^[v] (run v S t).mm = (run v S (t + 1)).mm := by
          rw [run_succ]; rfl
        rw [eE, eE', eS, eS', mem_flipsF, mem_flipsF, q1, q2]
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

/-- **An isolated island clears at speed `v ≥ 2`, unconditionally.** Let `S ⊆ [c, d)`, with
`d - c ≤ t₀ v` and `d - c < 2 s`, and let `E` agree with `S` on `[l, h)`, with margins
`c - l` and `h - d` at least `d - c + t₀ + s + 1` and at least `t₀ (v + 1)`. Then at time `t₀ + s`
the decoder run from `E` has no error in `[l + t₀ + s, h - t₀ - s)`. With `t₀ = ⌈W/v⌉` and
`s = ⌊W/2⌋ + 1` this is the clearing time `⌈W/v⌉ + ⌊W/2⌋ + 1` of an island of width `W`. Uses
Lake's eq. (40) in 1D, proved in `LakeFin.erosion` (arXiv:2506.03266 v4, Sec. 4). -/
theorem island_clear {v : ℕ} (hv : 2 ≤ v) {E S : Finset ℤ} {c d l h : ℤ} {t₀ s : ℕ}
    (hS : S ⊆ Ico c d) (hcd : c ≤ d) (hag : ∀ e, l ≤ e → e < h → (e ∈ E ↔ e ∈ S))
    (ht₀ : d - c ≤ ((t₀ * v : ℕ) : ℤ)) (hs : d - c < 2 * (s : ℤ))
    (hl : d - c + t₀ + s + 1 ≤ c - l) (hh : d - c + t₀ + s + 1 ≤ h - d)
    (hl₀ : ((t₀ * (v + 1) : ℕ) : ℤ) ≤ c - l) (hh₀ : ((t₀ * (v + 1) : ℕ) : ℤ) ≤ h - d) :
    ∀ e, l + (t₀ + s : ℕ) ≤ e → e < h - (t₀ + s : ℕ) → e ∉ (run v E (t₀ + s)).E := by
  intro e h1 h2 he
  rcases Nat.eq_zero_or_pos (t₀ + s) with h0 | hpos
  · -- `s = 0` forces `d - c < 0`
    omega
  have hz := zone_iterate' (T := t₀ + s - 1) hS hcd hag (by omega)
    (by omega) hl₀ hh₀
    (fun t ht _ x hx => has_msg (by omega) hS
      (ht₀.trans (by exact_mod_cast Nat.mul_le_mul_right v ht)) hx)
    (t₀ + s) (by omega) e (by omega) (by omega)
  rw [erosion_clear hv hS ht₀ hs le_rfl] at hz
  exact notMem_empty e (hz.1 he)

end LakeFin
