/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.ToricCode

/-!
# Errors on `Lt ^ (2/3)` sites that defeat the decoder of Bravyi and Haah

The decoder of Bravyi and Haah acts on the syndrome alone: at the scale `ρ` it removes the defects
of the neutral connected components (`RGCode.next`, `RGCode.Steps.synd_eq`).

On the toric code of size `L = 3 · 2 ^ (3 m + 3)`, with `Lt = L / 3 = 2 ^ (3 m + 3)`, we place on
one row a Cantor-like set of `2 ^ (2 m + 2) = Lt ^ (2/3)` horizontal errors: strings of two edges,
joined in pairs by gaps that are powers of two (`gap`), at each level a little shorter than the
strings they join (`len`). At the scale of a gap the decoder joins the strings next to it, the
wrong way round; the two ends of the whole pattern are never joined, as their distance exceeds the
largest scale `Lt / 2`.

* `toric_exists_error_forall_fail`: the decoder fails on an error on `Lt ^ (2/3)` sites.
* `toric_prob_fail_ge`: so for independent noise of rate `p` it fails with probability at least
  `p ^ (Lt ^ (2/3))`.

Together with `toric_rpow_lt_card_of_fail` (no failure below `((Lt - 2) / 6) ^ log_6 3` sites), the
exponent of the least weight of a failing error lies between `log_6 3 ≈ 0.613` and `2/3`. The
pattern is the one of Hutter, Loss and Wootton, arXiv:1410.4478, Section 4.1, for this decoder.
-/

open Finset

namespace RGDecoder

namespace RGCode

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

variable (C : RGCode ι κ X)

open Classical in
/-- The defects after the error correction at the scale `ρ`: those of charged components. -/
noncomputable def next (ρ : ℕ) (σ : Finset κ) : Finset κ :=
  σ.filter fun c => ¬ C.Neutral (comp C.dist ρ σ c)

/-- The defects after the first `p` levels of the decoder. -/
noncomputable def stage : ℕ → Finset κ → Finset κ
  | 0, σ => σ
  | p + 1, σ => C.next (2 ^ p) (stage p σ)

variable {C}

theorem mem_next {ρ : ℕ} {σ : Finset κ} {c : κ} :
    c ∈ C.next ρ σ ↔ c ∈ σ ∧ ¬ C.Neutral (comp C.dist ρ σ c) := by
  simp only [next, mem_filter]

/-- **The decoder acts on the syndrome alone.** -/
theorem Steps.synd_eq {e y : ι → F2} {p : ℕ} (h : C.Steps e p y) :
    C.synd y = C.stage p (C.synd e) := by
  induction h with
  | zero => rfl
  | @succ p y c _ hc ih =>
    obtain ⟨z, h1, h2, rfl⟩ := hc
    ext a
    rw [stage, mem_next, ← ih]
    exact mem_synd_correct (g := (⟨∅, y, 0, 0⟩ : Group ι X)) h1 h2

/-- The decoder fails if a defect is left after the last level. -/
theorem not_mem_of_stage {e y : ι → F2} (h : C.Decodes e y)
    (hne : (C.stage (Nat.clog 2 C.Lt) (C.synd e)).Nonempty) : y ∉ C.S := by
  intro hy
  rw [← Steps.synd_eq h] at hne
  obtain ⟨c, hc⟩ := hne
  exact mem_synd.1 hc (by rw [C.H_eq_zero y hy]; rfl)

theorem comp_singleton {ρ : ℕ} {σ : Finset κ} {v : κ} (hv : v ∈ σ)
    (hfar : ∀ y ∈ σ, y ≠ v → ρ < C.dist v y) : comp C.dist ρ σ v = {v} := by
  rw [comp_of_separated (τ := {v}) (singleton_subset_iff.2 hv)
    (fun x hx y hy hyv => by
      rw [mem_singleton] at hx hyv
      subst hx
      exact hfar y hy hyv) (mem_singleton_self v)]
  ext x
  rw [mem_comp, mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, .refl⟩

theorem comp_pair [DecidableEq κ] {ρ : ℕ} {σ : Finset κ} {u v : κ} (hu : u ∈ σ) (hv : v ∈ σ)
    (huv : C.dist u v ≤ ρ)
    (hfar : ∀ x ∈ ({u, v} : Finset κ), ∀ y ∈ σ, y ∉ ({u, v} : Finset κ) → ρ < C.dist x y)
    {a : κ} (ha : a ∈ ({u, v} : Finset κ)) : comp C.dist ρ σ a = {u, v} := by
  have hsub : ({u, v} : Finset κ) ⊆ σ := insert_subset hu (singleton_subset_iff.2 hv)
  rw [comp_of_separated hsub hfar ha]
  have huv' : Conn C.dist ρ {u, v} u v := Relation.ReflTransGen.single ⟨by simp, huv⟩
  have hfrom : ∀ x ∈ ({u, v} : Finset κ), Conn C.dist ρ {u, v} u x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact .refl
    · rw [mem_singleton.1 hx]; exact huv'
  ext x
  rw [mem_comp]
  constructor
  · exact fun h => h.1
  · intro hx
    exact ⟨hx, ((hfrom a ha).symm C.dist_comm (by simp)).trans (hfrom x hx)⟩

/-- At a scale below all distances of charged defects nothing happens. -/
theorem next_of_far {ρ : ℕ} {σ : Finset κ} (hfar : ∀ a ∈ σ, ∀ b ∈ σ, a ≠ b → ρ < C.dist a b)
    (hs : ∀ a ∈ σ, ¬ C.Neutral {a}) : C.next ρ σ = σ := by
  ext a
  rw [mem_next]
  constructor
  · exact fun h => h.1
  · intro ha
    rw [comp_singleton ha fun y hy hya => hfar a ha y hy (Ne.symm hya)]
    exact ⟨ha, hs a ha⟩

/-- Defects far apart are corrected independently. -/
theorem next_union [DecidableEq κ] {ρ : ℕ} {σ τ : Finset κ}
    (hsep : ∀ a ∈ σ, ∀ b ∈ τ, ρ < C.dist a b) :
    C.next ρ (σ ∪ τ) = C.next ρ σ ∪ C.next ρ τ := by
  ext c
  simp only [mem_union, mem_next]
  by_cases hcσ : c ∈ σ
  · have hcτ : c ∉ τ := fun h => by
      have := hsep c hcσ c h
      rw [C.dist_self] at this
      omega
    rw [comp_of_separated (τ := σ) subset_union_left (fun x hx y hy hyσ =>
      hsep x hx y ((mem_union.1 hy).resolve_left hyσ)) hcσ]
    tauto
  · by_cases hcτ : c ∈ τ
    · rw [comp_of_separated (τ := τ) subset_union_right (fun x hx y hy hyτ => by
        rw [C.dist_comm]
        exact hsep y ((mem_union.1 hy).resolve_right hyτ) x hx) hcτ]
      tauto
    · tauto

end RGCode

namespace Toric

variable {L : ℕ} [NeZero L]

/-- The code of the toric code as an `RGCode`. -/
noncomputable abbrev TC (hL : 6 ≤ L) := torusCode (toricData L hL)

/-- A vertex of the row `0`. -/
def pt (x : ℕ) : Vert L := ((x : ZMod L), 0)

variable {hL : 6 ≤ L}

theorem dist_pt {x y : ℕ} (hxy : x ≤ y) (hy : 2 * y ≤ L) :
    (TC hL).dist (pt x) (pt y) = y - x := by
  have h1 : ((x : ZMod L) - 1 - ((y : ZMod L) - 1)) = -(((y - x : ℕ) : ZMod L)) := by
    push_cast [Nat.cast_sub hxy]
    ring
  have h2 : cyc (((y - x : ℕ) : ZMod L)) = y - x := cyc_natCast (by omega)
  change cubeDist (cube (pt x)) (cube (pt y)) = y - x
  refine le_antisymm (cubeDist_le.2 fun i => ?_) ?_
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [cube_zero, pt]
      rw [h1, cyc_neg, h2]
    · simp [cube_one, pt, cyc_zero]
  · have := Finset.le_sup
      (f := fun i : Fin 2 => cyc (cube (pt x : Vert L) i - cube (pt y : Vert L) i))
      (mem_univ (0 : Fin 2))
    simp only [cube_zero, pt] at this
    rw [h1, cyc_neg, h2] at this
    exact this

theorem dist_pt' {x y : ℕ} (hxy : x ≤ y) (hy : 2 * y ≤ L) :
    (TC hL).dist (pt y) (pt x) = y - x := by
  rw [(TC hL).dist_comm]
  exact dist_pt hxy hy

theorem synd_eq (z : Edge L → F2) : (TC hL).synd z = univ.filter (H z · ≠ 0) := rfl

/-- A single defect is never neutral. -/
theorem not_neutral_single (v : Vert L) : ¬ (TC hL).Neutral {v} := by
  rintro ⟨-, z, hz, -⟩
  have h := card_defects_eq_zero z
  rw [← synd_eq (hL := hL), hz, card_singleton, Nat.cast_one] at h
  exact one_ne_zero h

omit [NeZero L] in
theorem pt_ne {x y : ℕ} (hxy : x < y) (hy : y < L) : (pt x : Vert L) ≠ pt y := by
  intro h
  have := congrArg (fun v : Vert L => v.1.val) h
  simp only [pt, ZMod.val_cast_of_lt (hxy.trans hy), ZMod.val_cast_of_lt hy] at this
  omega

theorem synd_hpath {x y : ℕ} (hxy : x < y) (hy : y < L) :
    (TC hL).synd (hpath (pt x) (y - x)) = {pt x, pt y} := by
  rw [synd_eq]
  have hH : H (hpath (pt x : Vert L) (y - x)) =
      Pi.single (pt x : Vert L) (1 : F2) + Pi.single (pt y : Vert L) 1 := by
    rw [H_hpath]
    congr 2
    simp only [pt]
    push_cast [Nat.cast_sub hxy.le]
    ring_nf
  have hne := pt_ne (L := L) hxy hy
  ext v
  rw [hH, mem_filter, mem_insert, mem_singleton]
  by_cases h1 : v = pt x
  · subst h1
    simp [hne]
  · by_cases h2 : v = pt y
    · subst h2
      simp [Ne.symm hne]
    · simp [h1, h2]

/-- Two defects of the row at distance at most `Lt` are neutral. -/
theorem neutral_pair {x y : ℕ} (hxy : x < y) (hlt : y - x ≤ L / 3) (hy : 2 * y ≤ L) :
    (TC hL).Neutral {pt x, pt y} := by
  have hL2 : 2 * (L / 3) + 1 < L := by omega
  refine ⟨fun c hc c' hc' => ?_, hpath (pt x) (y - x), ?_, fun i hi => ?_⟩
  · change (TC hL).dist c c' ≤ L / 3
    rcases mem_insert.1 hc with rfl | hc <;> rcases mem_insert.1 hc' with rfl | hc'
    · rw [(TC hL).dist_self]; omega
    · rw [mem_singleton.1 hc', dist_pt hxy.le hy]; exact hlt
    · rw [mem_singleton.1 hc, dist_pt' hxy.le hy]; exact hlt
    · rw [mem_singleton.1 hc, mem_singleton.1 hc', (TC hL).dist_self]; omega
  · exact synd_hpath hxy (by omega)
  · obtain ⟨k, hk, rfl⟩ := hpath_ne hi
    intro b ℓ hℓ hbox j
    have hb : ∀ w ∈ ({pt x, pt y} : Finset (Vert L)), ∀ i, ∃ n ≤ ℓ i, cube w i = b i + n :=
      fun w hw i => hbox (cube w) ⟨w, by simpa using hw, rfl⟩ i
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change ∃ n ≤ ℓ 0 + 1, (pt x : Vert L).1 + (k : ZMod L) = b 0 + n
      refine arc hL2 (hℓ 0) (a := (x : ZMod L)) (w := (x : ZMod L)) (v := (y : ZMod L)) ?_ ?_ ?_
        (by simpa [pt] using hb (pt x) (by simp) 0) (by simpa [pt] using hb (pt y) (by simp) 0)
      · rw [val_eq_of_eq_add (n := y - x) (by push_cast [Nat.cast_sub hxy.le]; ring) (by omega)]
        omega
      · simp
      · simp only [pt, add_sub_cancel_left]
        rw [ZMod.val_cast_of_lt (by omega),
          val_eq_of_eq_add (n := y - x) (by push_cast [Nat.cast_sub hxy.le]; ring) (by omega)]
        omega
    · change ∃ n ≤ ℓ 1 + 1, (0 : ZMod L) = b 1 + n
      refine arc hL2 (hℓ 1) (a := 0) (w := 0) (v := 0) (by simp) le_rfl (by simp)
        (by simpa [pt] using hb (pt x) (by simp) 1) (by simpa [pt] using hb (pt x) (by simp) 1)

/-- Four defects on the row, the middle two close: only these are removed. -/
theorem next_four {a b c d ρ : ℕ} (hab : a + ρ < b) (hbc : b < c) (hcb : c ≤ b + ρ)
    (hcd : c + ρ < d) (hd : 2 * d ≤ L) (hρ : c - b ≤ L / 3) :
    (TC hL).next ρ {pt a, pt b, pt c, pt d} = {pt a, pt d} := by
  set σ : Finset (Vert L) := {pt a, pt b, pt c, pt d}
  have dd : ∀ {x y : ℕ}, x ≤ y → y ≤ d → (TC hL).dist (pt x) (pt y) = y - x ∧
      (TC hL).dist (pt y) (pt x) = y - x := fun hxy hy =>
    ⟨dist_pt hxy (by omega), dist_pt' hxy (by omega)⟩
  have hab' := dd (x := a) (y := b) (by omega) (by omega)
  have hac' := dd (x := a) (y := c) (by omega) (by omega)
  have had' := dd (x := a) (y := d) (by omega) le_rfl
  have hbc' := dd (x := b) (y := c) (by omega) (by omega)
  have hbd' := dd (x := b) (y := d) (by omega) le_rfl
  have hcd' := dd (x := c) (y := d) (by omega) le_rfl
  have ne : ∀ {x y : ℕ}, x < y → y ≤ d → (pt x : Vert L) ≠ pt y := fun hxy hy =>
    pt_ne hxy (by omega)
  have hA : comp (TC hL).dist ρ σ (pt a) = {pt a} := by
    refine RGCode.comp_singleton (by simp [σ]) fun y hy hya => ?_
    simp only [σ, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hya
    · rw [hab'.1]; omega
    · rw [hac'.1]; omega
    · rw [had'.1]; omega
  have hD : comp (TC hL).dist ρ σ (pt d) = {pt d} := by
    refine RGCode.comp_singleton (by simp [σ]) fun y hy hyd => ?_
    simp only [σ, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [had'.2]; omega
    · rw [hbd'.2]; omega
    · rw [hcd'.2]; omega
    · exact absurd rfl hyd
  have hfar : ∀ x ∈ ({pt b, pt c} : Finset (Vert L)), ∀ y ∈ σ,
      y ∉ ({pt b, pt c} : Finset (Vert L)) → ρ < (TC hL).dist x y := by
    intro x hx y hy hyn
    simp only [σ, mem_insert, mem_singleton] at hx hy hyn
    push Not at hyn
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hyn.1
      | exact absurd rfl hyn.2
      | (rw [hab'.2]; omega)
      | (rw [hbd'.1]; omega)
      | (rw [hac'.2]; omega)
      | (rw [hcd'.1]; omega)
  have hBC : ∀ v ∈ ({pt b, pt c} : Finset (Vert L)),
      comp (TC hL).dist ρ σ v = {pt b, pt c} := fun v hv =>
    RGCode.comp_pair (by simp [σ]) (by simp [σ]) (by rw [hbc'.1]; omega) hfar hv
  have hN := neutral_pair (hL := hL) hbc hρ (by omega)
  ext v
  rw [RGCode.mem_next]
  constructor
  · rintro ⟨hv, hn⟩
    simp only [σ, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp
    · rw [hBC (pt b) (by simp)] at hn; exact absurd hN hn
    · rw [hBC (pt c) (by simp)] at hn; exact absurd hN hn
    · simp
  · intro hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨by simp [σ], by rw [hA]; exact not_neutral_single _⟩
    · exact ⟨by simp [σ], by rw [hD]; exact not_neutral_single _⟩

/-! ### The Cantor pattern -/

/-- The exponent of the gap of level `n + 1`: `3 m` for `n = 2 m` and `3 m + 2` for `n = 2 m + 1`.
-/
def gexp (n : ℕ) : ℕ := if n % 2 = 0 then 3 * (n / 2) else 3 * (n / 2) + 2

/-- The gap that joins the two halves of a bundle of level `n`. -/
def gap : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ gexp n

/-- The length of a bundle of level `n`. -/
def len : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 * len n + gap (n + 1)

theorem gap_even (m : ℕ) : gap (2 * m + 1) = 8 ^ m := by
  have h : 2 * m % 2 = 0 := by omega
  simp only [gap, gexp, h, ↓reduceIte]
  rw [show 2 * m / 2 = m by omega, pow_mul]
  norm_num

theorem gap_odd (m : ℕ) : gap (2 * m + 2) = 4 * 8 ^ m := by
  have h : (2 * m + 1) % 2 = 1 := by omega
  simp only [gap, gexp, h, one_ne_zero, ↓reduceIte]
  rw [show (2 * m + 1) / 2 = m by omega, pow_add, pow_mul]
  norm_num
  ring

theorem len_closed (m : ℕ) : 2 * len (2 * m) = 3 * 8 ^ m + 4 ^ m ∧
    len (2 * m + 1) = 4 * 8 ^ m + 4 ^ m := by
  induction m with
  | zero => simp [len, gap, gexp]
  | succ m ih =>
    have h1 : len (2 * (m + 1)) = 2 * len (2 * m + 1) + gap (2 * m + 2) := rfl
    have h2 : len (2 * (m + 1) + 1) = 2 * len (2 * (m + 1)) + gap (2 * (m + 1) + 1) := rfl
    rw [gap_odd] at h1
    rw [gap_even] at h2
    constructor
    · rw [h1, ih.2, pow_succ, pow_succ]; ring
    · rw [h2, h1, ih.2, pow_succ, pow_succ]; ring

theorem gap_lt_len (n : ℕ) : gap (n + 1) < len n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := (len_closed m).1
    rw [gap_even]
    have : 0 < 4 ^ m := by positivity
    omega
  · have h := (len_closed m).2
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, gap_odd, h]
    have : 0 < 4 ^ m := by positivity
    omega

theorem two_mul_gap_le (n : ℕ) (hn : 1 ≤ n) : 2 * gap n ≤ gap (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [gap_even, show 2 * m + 1 + 1 = 2 * m + 2 by ring, gap_odd]; omega
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, gap_odd,
      show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, gap_even, pow_succ]
    omega

theorem one_le_gap (n : ℕ) : 1 ≤ gap (n + 1) := Nat.one_le_two_pow

/-- The left ends of the strings of a bundle of level `n` that starts at `o`, and their right
ends. -/
def pos : ℕ → ℕ → Finset ℕ
  | 0, o => {o, o + 2}
  | n + 1, o => pos n o ∪ pos n (o + len n + gap (n + 1))

/-- The error of a bundle of level `n` at `o`: strings of two horizontal edges on the row `0`. -/
def err : ℕ → ℕ → Edge L → F2
  | 0, o => hpath (pt o) 2
  | n + 1, o => err n o + err n (o + len n + gap (n + 1))

theorem len_succ (n : ℕ) : len (n + 1) = 2 * len n + gap (n + 1) := rfl

theorem pos_spec (n : ℕ) : ∀ o, (∀ x ∈ pos n o, o ≤ x ∧ x ≤ o + len n) ∧ o ∈ pos n o ∧
    o + len n ∈ pos n o := by
  induction n with
  | zero => intro o; simp [pos, len]
  | succ n ih =>
    intro o
    obtain ⟨h1, h2, h3⟩ := ih o
    obtain ⟨h1', h2', h3'⟩ := ih (o + len n + gap (n + 1))
    refine ⟨fun x hx => ?_, mem_union_left _ h2, ?_⟩
    · rcases mem_union.1 hx with hx | hx
      · have := h1 x hx; rw [len_succ]; omega
      · have := h1' x hx; rw [len_succ]; omega
    · rw [len_succ, show o + (2 * len n + gap (n + 1)) = o + len n + gap (n + 1) + len n by ring]
      exact mem_union_right _ h3'

theorem synd_err (n : ℕ) : ∀ o, 2 * (o + len n) ≤ L →
    (TC hL).synd (err n o) = (pos n o).image pt := by
  induction n with
  | zero =>
    intro o ho
    have := synd_hpath (hL := hL) (x := o) (y := o + 2) (by omega) (by simp [len] at ho; omega)
    rw [show o + 2 - o = 2 by omega] at this
    simp [err, pos, this]
  | succ n ih =>
    intro o ho
    rw [len_succ] at ho
    have e1 := ih o (by omega)
    have e2 := ih (o + len n + gap (n + 1)) (by omega)
    rw [err, RGCode.synd_add_of_disjoint, e1, e2, pos, image_union]
    rw [e1, e2]
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨x', hx', he⟩ := mem_image.1 hv'
    have h1 := ((pos_spec n o).1 x hx)
    have h2 := ((pos_spec n _).1 x' hx')
    have := one_le_gap n
    exact pt_ne (L := L) (x := x) (y := x') (by omega) (by omega) he.symm

theorem card_err_le (n : ℕ) : ∀ o, #(univ.filter (err (L := L) n o · ≠ 0)) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero =>
    intro o
    refine (card_le_card (t := {((0 : Fin 2), ((pt o : Vert L).1 + ((0 : ℕ) : ZMod L), (pt o).2)),
      ((0 : Fin 2), ((pt o : Vert L).1 + ((1 : ℕ) : ZMod L), (pt o).2))}) fun e he => ?_).trans
      (card_le_two)
    obtain ⟨k, hk, rfl⟩ := hpath_ne (mem_filter.1 he).2
    interval_cases k <;> simp
  | succ n ih =>
    intro o
    refine (card_le_card (t := univ.filter (err n o · ≠ 0) ∪
      univ.filter (err n (o + len n + gap (n + 1)) · ≠ 0)) fun e he => ?_).trans
      ((card_union_le _ _).trans (by
        have := ih o
        have := ih (o + len n + gap (n + 1))
        rw [pow_succ]
        omega))
    have h := (mem_filter.1 he).2
    rw [err, Pi.add_apply] at h
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra hno
    push Not at hno
    exact h (by rw [hno.1, hno.2, add_zero])

/-! ### The decoder on the pattern -/

theorem stage_base {o : ℕ} (ho : 2 * (o + 2) ≤ L) :
    ∀ p, (∀ j < p, 2 ^ j < 2) → (TC hL).stage p ((pos 0 o).image pt) = {pt o, pt (o + 2)} := by
  intro p
  induction p with
  | zero => intro _; simp [RGCode.stage, pos]
  | succ p ih =>
    intro hp
    change (TC hL).next (2 ^ p) ((TC hL).stage p _) = _
    rw [ih fun j hj => hp j (by omega)]
    have h2 := hp p (by omega)
    refine RGCode.next_of_far (fun a ha b hb hab => ?_) fun a _ => not_neutral_single a
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [dist_pt (by omega) (by omega)]; omega
    · rw [dist_pt' (by omega) (by omega)]; omega
    · exact absurd rfl hab

/-- **The decoder on a bundle of level `n`.** While the scales stay below the length of the bundle,
the defects stay inside it and its two ends remain; once the gaps of all levels up to `n` have been
reached, only the two ends remain. -/
theorem stage_bundle (n : ℕ) : ∀ o, 2 * (o + len n) ≤ L → ∀ p,
    (∀ j < p, 2 ^ j < len n ∧ 2 ^ j ≤ L / 3) →
    (∀ v ∈ (TC hL).stage p ((pos n o).image pt), ∃ x, o ≤ x ∧ x ≤ o + len n ∧ v = pt x) ∧
    pt o ∈ (TC hL).stage p ((pos n o).image pt) ∧
    pt (o + len n) ∈ (TC hL).stage p ((pos n o).image pt) ∧
    ((n = 0 ∨ ∃ j < p, gap n ≤ 2 ^ j) →
      (TC hL).stage p ((pos n o).image pt) = {pt o, pt (o + len n)}) := by
  induction n with
  | zero =>
    intro o ho p hp
    have h := stage_base (hL := hL) (o := o) (by simpa [len] using ho) p
      fun j hj => by simpa [len] using (hp j hj).1
    simp only [len] at h ⊢
    rw [h]
    refine ⟨fun v hv => ?_, by simp, by simp, fun _ => rfl⟩
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨o, le_rfl, by omega, rfl⟩
    · exact ⟨o + 2, by omega, le_rfl, rfl⟩
  | succ n ih =>
    intro o ho p hp
    set o' := o + len n + gap (n + 1) with ho'
    have hlen := len_succ n
    have hglt := gap_lt_len n
    have hg1 := one_le_gap n
    set Q := gexp n with hQ
    have hgap : gap (n + 1) = 2 ^ Q := rfl
    have hend : o' + len n = o + len (n + 1) := by rw [hlen]; ring
    have hfitA : 2 * (o + len n) ≤ L := by omega
    have hfitB : 2 * (o' + len n) ≤ L := by omega
    have hB : (pos (n + 1) o).image pt =
        ((pos n o).image pt ∪ (pos n o').image pt : Finset (Vert L)) := by
      rw [pos, image_union]
    have hjQ : ∀ j < Q, 2 ^ j < len n := fun j hj =>
      (Nat.pow_lt_pow_right one_lt_two hj).trans (hgap ▸ hglt)
    have IHA : ∀ p' ≤ Q, p' ≤ p → _ := fun p' h1 h2 =>
      ih o hfitA p' fun j hj => ⟨hjQ j (by omega), (hp j (by omega)).2⟩
    have IHB : ∀ p' ≤ Q, p' ≤ p → _ := fun p' h1 h2 =>
      ih o' hfitB p' fun j hj => ⟨hjQ j (by omega), (hp j (by omega)).2⟩
    have U : ∀ p' ≤ Q, p' ≤ p → (TC hL).stage p'
        ((pos n o).image pt ∪ (pos n o').image pt) =
        (TC hL).stage p' ((pos n o).image pt) ∪ (TC hL).stage p' ((pos n o').image pt) := by
      intro p'
      induction p' with
      | zero => intro _ _; rfl
      | succ p' ih' =>
        intro h1 h2
        change (TC hL).next (2 ^ p') ((TC hL).stage p' _) =
          (TC hL).next (2 ^ p') ((TC hL).stage p' _) ∪ (TC hL).next (2 ^ p') ((TC hL).stage p' _)
        rw [ih' (by omega) (by omega)]
        refine RGCode.next_union fun a ha b hb => ?_
        obtain ⟨x, hx1, hx2, rfl⟩ := (IHA p' (by omega) (by omega)).1 a ha
        obtain ⟨x', hx1', hx2', rfl⟩ := (IHB p' (by omega) (by omega)).1 b hb
        rw [dist_pt (by omega) (by omega)]
        have : 2 ^ p' < 2 ^ Q := Nat.pow_lt_pow_right one_lt_two (by omega)
        omega
    rw [hB]
    by_cases hpQ : p ≤ Q
    · rw [U p hpQ le_rfl]
      obtain ⟨a1, a2, a3, -⟩ := IHA p hpQ le_rfl
      obtain ⟨b1, b2, b3, -⟩ := IHB p hpQ le_rfl
      refine ⟨fun v hv => ?_, mem_union_left _ a2, by rw [← hend]; exact mem_union_right _ b3,
        fun h => ?_⟩
      · rcases mem_union.1 hv with hv | hv
        · obtain ⟨x, h1, h2, rfl⟩ := a1 v hv
          exact ⟨x, h1, by omega, rfl⟩
        · obtain ⟨x, h1, h2, rfl⟩ := b1 v hv
          exact ⟨x, by omega, by omega, rfl⟩
      · rcases h with h | ⟨j, hj, hgj⟩
        · exact absurd h (Nat.succ_ne_zero n)
        · have : 2 ^ j < 2 ^ Q := Nat.pow_lt_pow_right one_lt_two (by omega)
          omega
    · push Not at hpQ
      have hcond : n = 0 ∨ ∃ j < Q, gap n ≤ 2 ^ j := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · exact Or.inl hn
        · right
          have h2 := two_mul_gap_le n hn
          have h3 : 1 ≤ gap n := by
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            exact one_le_gap k
          have hQ1 : 1 ≤ Q := by
            by_contra h
            have : Q = 0 := by omega
            rw [this] at hgap
            omega
          refine ⟨Q - 1, by omega, ?_⟩
          have : 2 ^ Q = 2 * 2 ^ (Q - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          omega
      have hcA := (IHA Q le_rfl hpQ.le).2.2.2 hcond
      have hcB := (IHB Q le_rfl hpQ.le).2.2.2 hcond
      have hC : (TC hL).stage (Q + 1) ((pos n o).image pt ∪ (pos n o').image pt) =
          {pt o, pt (o + len (n + 1))} := by
        change (TC hL).next (2 ^ Q) ((TC hL).stage Q _) = _
        rw [U Q le_rfl hpQ.le, hcA, hcB]
        have e : ({pt o, pt (o + len n)} ∪ {pt o', pt (o' + len n)} : Finset (Vert L)) =
            {pt o, pt (o + len n), pt o', pt (o' + len n)} := by
          ext v
          simp only [mem_union, mem_insert, mem_singleton]
          tauto
        have hQLt := (hp Q hpQ).2
        rw [e, next_four (by omega) (by omega) (by omega) (by omega) hfitB (by omega), hend]
      have hD : ∀ p', Q + 1 ≤ p' → p' ≤ p → (TC hL).stage p'
          ((pos n o).image pt ∪ (pos n o').image pt) = {pt o, pt (o + len (n + 1))} := by
        intro p' h1
        induction p', h1 using Nat.le_induction with
        | base => intro _; exact hC
        | succ p' h1 ih' =>
          intro h2
          change (TC hL).next (2 ^ p') ((TC hL).stage p' _) = _
          rw [ih' (by omega)]
          have hl := (hp p' (by omega)).1
          refine RGCode.next_of_far (fun a ha b hb hab => ?_) fun a _ => not_neutral_single a
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rw [dist_pt (by omega) (by omega)]; omega
          · rw [dist_pt' (by omega) (by omega)]; omega
          · exact absurd rfl hab
      rw [hD p hpQ le_rfl]
      refine ⟨fun v hv => ?_, by simp, by simp, fun _ => rfl⟩
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨o, le_rfl, by omega, rfl⟩
      · exact ⟨_, by omega, le_rfl, rfl⟩

/-! ### The theorems -/

theorem pow_le_len (m : ℕ) : 4 ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m

/-- **The decoder of Bravyi and Haah fails on an error on `Lt ^ (2/3)` sites.** On the toric code
of size `L = 3 · 2 ^ (3 m + 3)`, with `Lt = L / 3 = 2 ^ (3 m + 3)`, there is a `Z` error on at most
`2 ^ (2 m + 2) = Lt ^ (2/3)` sites on which every run of the decoder fails. -/
theorem toric_exists_error_forall_fail {m : ℕ} (hLm : L = 3 * 2 ^ (3 * m + 3)) :
    ∃ e : Edge L → F2, #((TC hL).sites e) ≤ 2 ^ (2 * m + 2) ∧
      ∀ y, (TC hL).Decodes e y → y ∉ LinearMap.range face := by
  have hlen := (len_closed m).2
  have h8 : 2 ^ (3 * m + 3) = 8 * 8 ^ m := by rw [pow_add, pow_mul]; norm_num; ring
  have h4 := pow_le_len m
  have h8' : 2 ^ (3 * m + 2) = 4 * 8 ^ m := by rw [pow_add, pow_mul]; norm_num; ring
  have h4pos : 0 < 4 ^ m := by positivity
  have hfit : 2 * (0 + len (2 * m + 1)) ≤ L := by rw [hLm, h8]; omega
  have hLt : (TC hL).Lt = 2 ^ (3 * m + 3) := by
    change L / 3 = _
    rw [hLm]
    omega
  refine ⟨err (2 * m + 1) 0, (card_image_le).trans ((card_err_le _ 0).trans le_rfl),
    fun y hy => ?_⟩
  refine RGCode.not_mem_of_stage hy ?_
  rw [hLt, Nat.clog_pow 2 _ one_lt_two, synd_err (2 * m + 1) 0 hfit]
  refine ⟨_, (stage_bundle (2 * m + 1) 0 hfit (3 * m + 3) fun j hj => ⟨?_, ?_⟩).2.1⟩
  · have : 2 ^ j ≤ 2 ^ (3 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ j ≤ 2 ^ (3 * m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hLm]
    omega

/-- The same in terms of `Lt`: at most `Lt ^ (2/3)` sites. -/
theorem toric_exists_error_forall_fail_rpow {m : ℕ} (hLm : L = 3 * 2 ^ (3 * m + 3)) :
    ∃ e : Edge L → F2, (#((TC hL).sites e) : ℝ) ≤ ((L / 3 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ∧
      ∀ y, (TC hL).Decodes e y → y ∉ LinearMap.range face := by
  obtain ⟨e, h1, h2⟩ := toric_exists_error_forall_fail (hL := hL) hLm
  refine ⟨e, ?_, h2⟩
  have hLt : L / 3 = 2 ^ (3 * m + 3) := by rw [hLm]; omega
  rw [hLt]
  have : ((2 ^ (3 * m + 3) : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 2 ^ (2 * m + 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [this]
  exact_mod_cast h1

open Classical in
/-- **The exponent of the decoder of Bravyi and Haah is at most `2/3`**: for independent noise of
rate `p` on the sites of the toric code of size `L = 3 · 2 ^ (3 m + 3)`, the decoder fails with
probability at least `p ^ (Lt ^ (2/3))`, where `Lt ^ (2/3) = 2 ^ (2 m + 2)`. -/
theorem toric_prob_fail_ge {m : ℕ} (hLm : L = 3 * 2 ^ (3 * m + 3)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p ^ (2 ^ (2 * m + 2)) ≤
      ∑ Φ with (TC hL).Fails Φ, faultWeight (fun _ => p) Φ := by
  obtain ⟨e, h1, h2⟩ := toric_exists_error_forall_fail (hL := hL) hLm
  obtain ⟨y, hy⟩ := (TC hL).exists_decodes e
  have hF : ∀ Φ, (TC hL).sites e ⊆ Φ → (TC hL).Fails Φ := fun Φ hΦ => ⟨e, y, hΦ, hy, h2 y hy⟩
  calc p ^ (2 ^ (2 * m + 2)) ≤ p ^ #((TC hL).sites e) := pow_le_pow_of_le_one hp0 hp1 h1
    _ = ∑ Φ with (TC hL).sites e ⊆ Φ, faultWeight (fun _ => p) Φ := by
        rw [sum_faultWeight_superset, prod_const]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        hF Φ (mem_filter.1 hΦ).2⟩) fun Φ _ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ

end Toric

end RGDecoder
