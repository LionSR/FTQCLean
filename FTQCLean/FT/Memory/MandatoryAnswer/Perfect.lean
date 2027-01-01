/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Supports
import FTQCLean.FT.Noise.Risk.PairRisk
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairObstruction
import FTQCLean.Codes.Quantum.Hamming.Family

/-!
# Exact minimax risk of every perfect one-error stabilizer code

For every local-stochastic rate between zero and one, the worst
risk of correcting all single-site errors is optimal. The answer
for `m` disjoint stages is `min(1,m min(C(n,2)p²,np/2))`, even when
an arbitrary recovery can inspect the full record and only the
final result is tested. This theorem does not assume a fixed
decoder, independent errors or a canonical Hamming matrix.
-/

open Finset IsLocalStochastic Symp.Checks

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ} {block : J → B}
  {P : Finset ι → Prop}

/-- The price of accepting pairs. Relative to any jointly
correctable family, one may accept at most as many two-site
supports on good sites as there are pairs of sacrificed sites. -/
theorem ObstructionCover.pairs [DecidablePred P] (h : ObstructionCover S P)
    (hs : S.PerfectOne) :
    let D := univ.filter fun i => P {i}
    #((Dᶜ).powersetCard 2 |>.filter fun U => ¬P U) * 2 ≤ D.card * D.card - D.card := by
  let D := univ.filter fun i => P {i}
  let G := (Dᶜ).powersetCard 2 |>.filter fun U => ¬P U
  obtain ⟨N, hn⟩ := S.exists_isBasis
  apply (hn.isGeneratedBy.separate hs.distance hs.pure).pair_trade (B := D) (G := G)
  · exact fun _ hu => (mem_powersetCard.mp (mem_filter.mp hu).1).2
  · intro U hu
    apply disjoint_left.mpr
    intro i hi
    exact mem_compl.mp ((mem_powersetCard.mp (mem_filter.mp hu).1).1 hi)
  intro i j hij hne a b
  obtain ⟨u, c, he, hu⟩ := hs.triple hn hne a b
  refine ⟨u, mem_filter.mpr ⟨mem_univ _, ?_⟩, c, he⟩
  by_contra hv
  exact hu (h _ _ (mem_filter.mp hij).2 hv)

theorem SingleStage.perfect_lower (hr : SingleStage S M p δ)
    (hm : S.IsGeneratedBy M) (hs : S.PerfectOne) (hp : 0 ≤ p) (he : δ < 1) :
    pairPrice (Fintype.card ι) p ≤ δ := by
  classical
  obtain ⟨P, hP, hh⟩ := (singleStage_iff_cover hm).mp hr
  exact hh.trade he hp (by have := hs.length; omega) (fun _ hi => (mem_filter.mp hi).2)
    (hP.pairs hs)

/-- **Exact perfect-code risk for every noise rate.** -/
theorem reliable_iff_perfect [Nonempty J] (hm : S.IsGeneratedBy M) (hs : S.PerfectOne)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Reliable S M block p ε ↔
      min 1 (Fintype.card J * pairPrice (Fintype.card ι) p) ≤ ε := by
  have ht : 2 ≤ Fintype.card ι := by have := hs.length; omega
  constructor
  · intro hr
    rcases le_or_gt 1 ε with he | he
    · exact (min_le_left _ _).trans he
    have ha : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
    have hd := (hr.singleStage he).perfect_lower hm hs hp
      ((div_lt_one (by positivity)).mpr (he.trans_le ha))
    exact (min_le_right _ _).trans (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hd)
  rw [min_le_iff]
  rintro (hh | hh)
  · refine ⟨fun _ _ => 0, fun w hw _ _ => ?_⟩
    exact (sum_le_univ_sum_of_nonneg hw.nonneg).trans (hw.sum_eq_one.le.trans hh)
  obtain ⟨Q, hQ⟩ := reliable_of_distance hm block hp hp' ht hs.distance
  exact ⟨Q, fun w hw E hE => (hQ w hw E hE).trans ((mul_le_mul_of_nonneg_left
    (Count.sharp_two_le ht hp hp') (Nat.cast_nonneg _)).trans hh)⟩

/-- The exact run budget is attainable by the quantum Hamming
family at every level. Overcomplete syndrome measurements are allowed. -/
theorem perfect_family {r n : ℕ} (hr : 2 ≤ r) (hn : 3 * n + 1 = 4 ^ r) :
    ∃ S : StabCode (Fin n), S.numLogical + 2 * r = n ∧ S.PerfectOne := by
  obtain ⟨S, hk, hd⟩ := QuantumHamming.exists_stabCode hr hn
  have hs := S.rank_add_numLogical
  rw [Fintype.card_fin] at hs
  refine ⟨S, hk, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]
    have := Nat.pow_le_pow_right (by decide : 0 < 4) hr
    omega
  · rw [← le_distance_iff, hd]
    norm_num
  rw [Fintype.card_fin, hn, show S.rank = 2 * r by omega, pow_mul]
  rfl

end StabCode.Memory
