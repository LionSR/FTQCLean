/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PivotPerfect
import FTQCLean.FT.Readout.Clocks.CriticalTest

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

/-- Optimal site load at the longest block of each rank. -/
def packedDegree (r : ℕ) := 2 * (r / 2)

/-- Bound on the number of sites hitting the peak in the
prescribed measurement bases. -/
def packedTail (r : ℕ) :=
  if r % 2 = 0 then 2 ^ ((r - 2) / 2) else PackedWeight.peakCount r

theorem packed_degree (hp : PackedWeight n r w) :
    leastDegree n (n - r) = packedDegree r := by
  unfold packedDegree
  rcases hp.size with he | he
  · obtain ⟨_, hl, hu⟩ := packed_peaks hp (d := r)
      (by have := hp.rank_ge; omega) (by rw [Nat.choose_self, he]; omega)
    have := hp.full_rank he
    omega
  rw [(seven_peaks hp he).2.1]
  have := hp.seven_rank he
  omega

/-- One basis satisfying all three estimates. -/
theorem packed_basis (hp : PackedWeight n r w) :
    ∃ (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n)), S.IsBasis M ∧ S.DistGE 3 ∧
      n - r ≤ S.numLogical ∧ (∀ j, (M j).weight = w) ∧
      (∀ i, #(rows M i) ≤ packedDegree r) ∧
      #(crowded M (packedDegree r)) ≤ packedTail r := by
  unfold packedDegree packedTail
  rcases hp.size with he | he
  · have := hp.full_rank he
    rw [ite_eq_left (by omega : r % 2 = 0), show 2 * (r / 2) = r by omega]
    obtain ⟨S, M, hm, hd, hk, hw, ht⟩ := hp.full_basis he
    exact ⟨S, M, hm, hd, hk, hw, fun i => (card_le_univ _).trans_eq (Fintype.card_fin _), ht⟩
  have := hp.seven_rank he
  rw [ite_eq_right (by omega : ¬ r % 2 = 0), show 2 * (r / 2) = r - 1 by omega]
  exact hp.seven_basis he

/-- Only when the first possible deadline leaves no slack on
a busiest site do we need the exact construction's tail bound. -/
def PivotWindow (n r w c D h s t u : ℕ) : Prop :=
  packedDegree r ≤ D + 3 ∧
    (packedDegree r < D + 3 ∨ packedTail r ≤ lastCapacity n r w c D h) ∧
    PeakWindow n r w c D h s t u

instance {s t u : ℕ} : Decidable (PivotWindow n r w c D h s t u) := by
  unfold PivotWindow
  infer_instance

theorem PivotWindow.direct {s t u : ℕ} (ht : PivotWindow n r w c D h s t u)
    (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) (D + (h + 1) + 2) := by
  obtain ⟨S, M, hm, hd, hk, hw, hi, hl⟩ := packed_basis hp
  obtain ⟨hr, hz, hb⟩ := ht
  refine hb.direct hp hm hd hk hw (fun i => (hi i).trans hr) ?_
  rcases hz with hz | hz
  · have hh : crowded M (D + 3) = ∅ :=
      filter_eq_empty_iff.mpr fun i _ he => hz.not_ge (he.trans (hi i))
    simp [hh]
  exact (card_le_card (show crowded M (D + 3) ⊆ crowded M (packedDegree r) from fun i he =>
    mem_filter.mpr ⟨mem_univ _, hr.trans (mem_filter.mp he).2⟩)).trans (hl.trans hz)

/-- Test the chosen basis by the same binary thresholds as
`CriticalTest`. The peak estimate uses the projective construction. -/
def PivotTest (n r w c T : ℕ) : Prop :=
  let h := Nat.clog 2 c - 1
  let D := T - (h + 3)
  T = D + (h + 1) + 2 ∧
    PivotWindow n r w c D h (r / 2 - 2) (tailLevel (D + 1)) (tailLevel (D + 2))

instance : Decidable (PivotTest n r w c T) := by unfold PivotTest; infer_instance

theorem PivotTest.direct (ht : PivotTest n r w c T) (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) T :=
  (ht.2.direct hp).mono le_rfl le_rfl le_rfl ht.1.ge

/-- Numerical test for a critical scheduling window of either kind. -/
def EarlyTest (n r w c T : ℕ) : Prop := PivotTest n r w c T ∨ CriticalTest n r w c T

instance : Decidable (EarlyTest n r w c T) := by unfold EarlyTest; infer_instance

theorem EarlyTest.direct (ht : EarlyTest n r w c T) (hp : PackedWeight n r w) :
    Direct n (n - r) (r * c) (r * (w + (c - 1))) T :=
  Or.elim ht (fun h => h.direct hp) (fun h => h.direct hp)

end PauliReadout
