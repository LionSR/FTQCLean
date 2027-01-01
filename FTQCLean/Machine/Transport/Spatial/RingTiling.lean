/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Rings
import FTQCLean.Codes.Quantum.ExtractionLimits.SeparatedPieces

/-!
# Two families of small separated regions inside large tiles

Group all even rings across every tile into a single family, and do the same
for all odd rings. The odd family is separated from the outside of the union,
so one quantitative collar estimate suffices regardless of the tile size.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {pos : ι → Point}
  {p w d : ℕ} {s : ℕ × ℕ} {A : Finset ι}

/-- The ring containing a site, numbered within its own tile. -/
def level (p w : ℕ) (s : ℕ × ℕ) (x : Point) :=
  ringIndex (corner p s (tile p s x)) (p - w) w x

omit [DecidableEq ι] in
theorem trim_site (hp : 0 < p) {i : ι} (hi : i ∈ trim pos p w s) :
    pos i ∈ square (corner p s (tile p s (pos i))) (p - w) :=
  (mem_trimmed_square hp _ _ _ _).mpr ⟨rfl, (mem_trim.mp hi).symm⟩

/-- Every ring of a fixed parity is isolated inside the whole family. -/
theorem level_pieces (hinj : Function.Injective pos) (hp : 0 < p) (hw : 0 < w) (hwp : w ≤ p)
    (hdw : 4 * w ^ 2 < d) (hL : 4 * w * (p - w - w) < d)
    (ha : A ⊆ trim pos p w s) {b : ℕ} (hb : ∀ i ∈ A, level p w s (pos i) % 2 = b) :
    Pieces (spacing pos) (w + 1) d A := by
  intro i hi
  let t := tile p s (pos i)
  let j := level p w s (pos i)
  let U := A.filter fun a => tile p s (pos a) = t ∧ level p w s (pos a) = j
  have hu {a : ι} (h : a ∈ U) :
      pos a ∈ square (corner p s t) (p - w) ∧
        ringIndex (corner p s t) (p - w) w (pos a) = j := by
    obtain ⟨ha', ht, hj⟩ := mem_filter.mp h
    rw [← ht]
    exact ⟨trim_site hp (ha ha'), hj⟩
  refine ⟨U, filter_subset _ _, mem_filter.mpr ⟨hi, rfl, rfl⟩, ?_, ?_⟩
  · have hs : U ⊆ sites pos (shell (corner p s t) (p - w) w j) := by
      intro a ha'
      rw [mem_sites, ← (hu ha').2]
      exact mem_shell hw (hu ha').1
    exact ((card_le_card hs).trans (card_sites_le hinj _)).trans_lt (card_shell hdw hL _ j)
  · intro a ha' a' ha''
    obtain ⟨ha'', hn⟩ := mem_sdiff.mp ha''
    have hx := (hu ha').1
    have hy := trim_site hp (ha ha'')
    by_cases ht : tile p s (pos a') = t
    · have hne : level p w s (pos a') ≠ j :=
        fun he => hn (mem_filter.mpr ⟨ha'', ht, he⟩)
      have he := (hb i hi).trans (hb a' ha'').symm
      change j % 2 = level p w s (pos a') % 2 at he
      unfold level at he hne
      rw [ht] at he hne hy
      exact ring_separated hw hx hy (by rw [(hu ha').2]; exact he)
        (by rw [(hu ha').2]; exact hne.symm)
    · exact interiors_separated pos hp hwp s (Ne.symm ht)
        a (mem_sites.mpr hx) a' (mem_sites.mpr hy)

/-- All odd rings from every trimmed tile. -/
def oddRings (pos : ι → Point) (p w : ℕ) (s : ℕ × ℕ) :=
  (trim pos p w s).filter fun i => level p w s (pos i) % 2 = 1

theorem oddRings_separated (pos : ι → Point) (hp : 0 < p) (hw : 0 < w) (s : ℕ × ℕ) :
    IsSeparated (spacing pos) (w + 1) (oddRings pos p w s) (trim pos p w s)ᶜ := by
  intro i hi j hj
  obtain ⟨hi, ho⟩ := mem_filter.mp hi
  apply odd_separated hw (trim_site hp hi) _ ho
  intro h
  obtain ⟨h₁, h₂⟩ := (mem_trimmed_square hp _ _ _ _).mp h
  exact mem_compl.mp hj (mem_trim.mpr (h₁.trans h₂.symm))

end AtomArray.Transport
