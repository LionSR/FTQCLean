/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.CriticalSites
import FTQCLean.FT.Readout.Bounds.PackedPeak

/-!
# Exact readout prices at the onset of feasibility

Let the final doubling tick have `a` available ports per check,
followed by `D+2` full ticks. One service on that partial tick
and one on each of the last two full ticks reduce the degree
to `D`. Thus even `D=r-3` is possible. A single data site of
degree `r` then has no additional slack at all.
-/

open Finset StabCode Symp.Checks F2.WeightFloor

namespace PauliReadout

variable {n r w c D h s t u v z d : ℕ}

/-- Above the number of checks the tail is empty regardless
of the chosen numerical threshold. -/
def LoadBound (n r w d s z : ℕ) : Prop := r < d ∨ TailCap n r w d s z

theorem LoadBound.bound {M : Fin r → Pauli (Fin n)}
    (h : LoadBound n r w d s z) (hm : Separate (fun j => (M j).toSymp))
    (hw : ∀ j, (M j).weight = w) : #(crowded M d) ≤ z := by
  rcases h with ht | ht
  · have he : crowded M d = ∅ := by
      refine filter_eq_empty_iff.mpr fun i _ hi => ?_
      have hl := card_le_univ (rows M i)
      rw [Fintype.card_fin] at hl
      omega
    simp [he]
  exact ht.bound hm hw

/-- Common numerical conditions. The maximum data load and the
number of sites at that load may be supplied by the construction. -/
def PeakWindow (n r w c D h s t u : ℕ) : Prop :=
  let a := slots c h
  0 < D ∧ r ≤ c ∧ c ≤ 2 ^ (h + 1) ∧ w ≤ (D + 2) * c + a ∧
    2 * r ^ 2 ≤ w ∧ 2 * n + 2 * r ^ 2 ≤ 3 * w ∧
    Broad n r w c (2 * r + a + c + 2 * r ^ 2) s ∧
    LoadBound n r w (D + 1) t ((D + 1) * (c - r)) ∧
    LoadBound n r w (D + 2) u (min ((D + 2) * (c - r)) (w - 2 * r ^ 2))

def lastCapacity (n r w c D h : ℕ) : ℕ :=
  min ((D + 3) * slots c h) (3 * w - (2 * n + 2 * r ^ 2))

/-- **Three critical ticks suffice.** Both the width and the
gate count are at the independent row prices. -/
theorem PeakWindow.direct {M : Fin r → Pauli (Fin n)} {S : StabCode (Fin n)}
    (hx : PeakWindow n r w c D h s t u)
    (hp : PackedWeight n r w) (hm : S.IsBasis M) (hd : S.DistGE 3)
    (hk : n - r ≤ S.numLogical) (he : ∀ j, (M j).weight = w)
    (hr : ∀ i, #(rows M i) ≤ D + 3)
    (h₃ : #(crowded M (D + 3)) ≤ lastCapacity n r w c D h) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) (D + (h + 1) + 2) := by
  obtain ⟨hD, hc, hh, hw, hu, hv, hb, h₁, h₂⟩ := hx
  have hs := hm.isGeneratedBy.separate hd (hp.pure hd hk)
  have ha := h₁.bound hs he
  obtain ⟨ha₂, ha₂'⟩ := le_min_iff.mp (h₂.bound hs he)
  obtain ⟨ha₃, ha₃'⟩ := le_min_iff.mp h₃
  obtain ⟨p, hres⟩ := SwitchSites.critical hp hm hd hk hr (by omega) (by omega)
  have hc' : 0 < c := by have := hp.rank_ge; omega
  obtain ⟨τ, ht, hz⟩ := p.critical_schedule hres hs he hD hc' hc hh le_rfl hw hb ha₃ ha₂ ha
  have hn := Direct.of_even_during hm.isGeneratedBy hd hk (fun _ => hc') (fun _ => hh)
    (by omega) ht hz
  have hf : r * c - r = r * (c - 1) := by rw [Nat.mul_sub, mul_one]
  have hg : r * w + r * c - r = r * (w + (c - 1)) := by
    rw [mul_add r w, ← hf]
    have := Nat.mul_le_mul_left r hc'
    omega
  simpa only [he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hg] using hn

/-- A test using only the length, rank, check weight, fanout,
clock and four thresholds on the binary cube. The thresholds
`s,t,u,v` control expansion and the three successive tail bounds. -/
def CriticalWindow (n r w c D h s t u v : ℕ) : Prop :=
  PeakWindow n r w c D h s t u ∧ r ≤ D + 3 ∧
    LoadBound n r w (D + 3) v (lastCapacity n r w c D h)

theorem CriticalWindow.direct (hx : CriticalWindow n r w c D h s t u v)
    (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) (D + (h + 1) + 2) := by
  obtain ⟨S, M, hm, hd, hk, he⟩ := hp.exists_basis
  obtain ⟨hw, hr, h₃⟩ := hx
  exact hw.direct hp hm hd hk he (fun i => (card_le_univ _).trans (by rwa [Fintype.card_fin]))
    (h₃.bound (hm.isGeneratedBy.separate hd (hp.pure hd hk)) he)

/-- **The complete two-budget test** even at the final doubling
layer, with no assumption on the purity of competitors. -/
theorem CriticalWindow.iff {A G : ℕ} (hx : CriticalWindow n r w c D h s t u v)
    (hp : PackedWeight n r w) (hc : Requires w c (D + (h + 1) + 2)) :
    Direct n (n - r) A G (D + (h + 1) + 2) ↔ r * c ≤ A ∧ r * (w + (c - 1)) ≤ G :=
  ⟨fun he => he.packed_price hp hc, fun hh => (hx.direct hp).mono le_rfl hh.1 hh.2 le_rfl⟩

/-- At a perfect length this numerical test certifies a global
minimum with no upper bound on extra controls. -/
theorem CriticalWindow.fastest {A : ℕ} (hx : CriticalWindow n r w c D h s t u v)
    (hp : PackedWeight n r w) (he : 2 ^ r = 3 * n + 1) (hr : r = D + 3)
    (hw : (r - 1) * 2 ^ h < w) (ha : r * c ≤ A) :
    leastDepth n (n - r) A = h + r := by
  have hl : 2 ^ r < 3 * n + 1 + r.choose r := by rw [Nat.choose_self, he]; omega
  have ht : D + (h + 1) + 2 = h + r := by omega
  have hu := (hx.direct hp).mono le_rfl ha le_rfl ht.le
  obtain ⟨⟨_, hg⟩, hh⟩ := leastDepth_spec hu
  exact hh.antisymm (hg.packed_delay hp (by omega) hl hw)

end PauliReadout
