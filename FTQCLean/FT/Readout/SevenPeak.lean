/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PivotCode
import FTQCLean.FT.Readout.CriticalTest

/-!
# The exact site peak, and a faster clock at odd rank

Seven spare syndromes permit a full unit of improvement in the
site bottleneck, for every size of the family. The construction
also gives a stronger numerical test for the first clock.
-/

open Finset StabCode

namespace PauliReadout

variable {n r w c D T h : ℕ}

theorem seven_layer (he : 2 ^ r = 3 * n + 8) (hr : 8 ≤ r) :
    2 ^ r < 3 * n + 1 + r.choose (r - 1) := by
  rw [Nat.choose_symm (by omega : 1 ≤ r), Nat.choose_one_right]
  omega

/-- **Both peak minima and their simultaneous attainment.**
The site lower bound follows from the layer of weight `r-1`,
or from total work for the two smallest ranks. -/
theorem seven_peaks (hp : PackedWeight n r w) (he : 2 ^ r = 3 * n + 8) :
    leastWeight n (n - r) = w ∧ leastDegree n (n - r) = r - 1 ∧ Caps n (n - r) (r - 1) w := by
  obtain ⟨S, M, hm, hd, hk, hw, hi, _⟩ := hp.seven_basis he
  have hu : Caps n (n - r) (r - 1) w :=
    ⟨_, S, M, hm.isGeneratedBy, hd, hk, hi, fun j => (hw j).le⟩
  have hr := hp.seven_rank he
  have hl : 2 ^ r < 3 * n + 1 + r.choose 2 := by
    have : 10 ≤ r.choose 2 := Nat.choose_le_choose 2 (show 5 ≤ r by omega)
    omega
  refine ⟨(packed_peaks hp (by decide : 0 < 2) hl).1, hu.degree.2.antisymm ?_, hu⟩
  by_cases ht : 8 ≤ r
  · exact (packed_peaks hp (by omega) (seven_layer he ht)).2.1
  obtain ⟨_, _, S', N, hm', hd', hk', hi', _⟩ := hu.degree.1
  have ha : r * w ≤ n * leastDegree n (n - r) := by
    refine (hp.work hd' hk' hm').trans ?_
    rw [sum_rows]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun i => #(rows N i)) _ (fun i _ => hi' i)
  have := hp.weight
  rcases (show r = 5 ∨ r = 7 by omega) with h | h <;> subst r <;> norm_num at he
  · have hn : n = 8 := by omega
    subst n
    omega
  have hn : n = 40 := by omega
  subst n
  omega

/-- Test for the first possible clock with a seven-hole table.
The full-load layer of the pivot construction needs only
`PackedWeight.peakCount r` early slots. -/
def SevenTest (n r w c T : ℕ) : Prop :=
  let h := Nat.clog 2 c - 1
  let D := T - (h + 3)
  2 ^ r = 3 * n + 8 ∧ T = D + (h + 1) + 2 ∧ r = D + 4 ∧
    PackedWeight.peakCount r ≤ lastCapacity n r w c D h ∧
    PeakWindow n r w c D h (r / 2 - 2) (tailLevel (D + 1)) (tailLevel (D + 2))

instance : Decidable (SevenTest n r w c T) := by unfold SevenTest; infer_instance

theorem SevenTest.direct (ht : SevenTest n r w c T) (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) T := by
  let h := Nat.clog 2 c - 1
  let D := T - (h + 3)
  obtain ⟨he, hT, hr, hz, hb⟩ := ht
  obtain ⟨S, M, hm, hd, hk, hw, hi, hl⟩ := hp.seven_basis he
  have hh : r - 1 = D + 3 := by change r = D + 4 at hr; omega
  rw [hh] at hi hl
  exact (hb.direct hp hm hd hk hw hi (hl.trans hz)).mono le_rfl le_rfl le_rfl hT.ge

/-- Numerical test for a critical scheduling window of either kind. -/
def EarlyTest (n r w c T : ℕ) : Prop := CriticalTest n r w c T ∨ SevenTest n r w c T

instance : Decidable (EarlyTest n r w c T) := by unfold EarlyTest; infer_instance

theorem EarlyTest.direct (ht : EarlyTest n r w c T) (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) T :=
  Or.elim ht (fun h => h.direct hp) (fun h => h.direct hp)

end PauliReadout
