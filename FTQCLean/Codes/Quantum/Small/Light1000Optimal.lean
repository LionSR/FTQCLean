/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Light1000
import FTQCLean.Stabilizer.Bounds.DegenerateHamming
import FTQCLean.Stabilizer.Bounds.PurePuncture

/-!
# Optimal check support for one thousand qubits and one correctable error

Maximizing the number of logical qubits gives 988. At this payload,
12 independent checks, 7,864 total incidences, maximum check weight
656 and site loads of seven or eight are jointly attainable. The
converse allows redundant checks, degeneracy and higher distance.
These new results concern the support
of a generating family, with no specified circuit or ancilla model.
-/

open StabCode Finset F2.WeightFloor FTQCLean.Cert.SyndromeColumns

namespace Light1000

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι}

/-- A thousand sites cannot hold more than 988 logical qubits at
distance at least three, even for a degenerate stabilizer. -/
theorem rank_lower (hn : Fintype.card ι = 1000) (hd : S.DistGE 3) : 12 ≤ S.rank := by
  by_contra! h
  have hk : 1 ≤ S.numLogical := by have := S.rank_add_numLogical; omega
  have hh := hamming_bound_rank (t := 1) hk hd
  rw [hn] at hh
  exact (show 2 ^ 11 < QCode.volume 1 1000 by norm_num [QCode.volume, sum_range_succ]).not_ge
    (hh.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The shortest block at this payload has at least 1,000 sites. -/
theorem only_length {n : ℕ} {T : StabCode (Fin n)} (hn : n ≤ 1000)
    (hk : 988 ≤ T.numLogical) (hd : T.DistGE 3) : n = 1000 := by
  have hnk := T.rank_add_numLogical
  rw [Fintype.card_fin] at hnk
  by_contra h
  have hv := StabCode.hamming_bound_rank (S := T) (t := 1) (by omega) hd
  rw [Fintype.card_fin] at hv
  have hp12 : 2 ^ T.rank ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (show 2 ^ 11 < QCode.volume 1 988 by
    norm_num [QCode.volume, sum_range_succ]).not_ge
    ((QCode.volume_mono 1 (show 988 ≤ n by omega)).trans (hv.trans hp12))

private theorem rank_eq (hn : Fintype.card ι = 1000) (hk : 988 ≤ S.numLogical)
    (hd : S.DistGE 3) : S.rank = 12 :=
  le_antisymm (by have := S.rank_add_numLogical; omega) (rank_lower hn hd)

/-- Low-weight dual words cannot exist. The distance test would put
them in the stabilizer, making the remaining packing impossible. -/
theorem pure_of_distGE (hn : Fintype.card ι = 1000) (hk : 988 ≤ S.numLogical)
    (hd : S.DistGE 3) : ¬ S.IsDegenerateFor 1 := by
  intro h
  have hh := degenerate_hamming_rank hd h
  rw [hn, rank_eq hn hk hd] at hh
  norm_num [QCode.volume, sum_range_succ] at hh

/-- The distance of every optimal-payload code is exactly three. -/
theorem distance_eq (hn : Fintype.card ι = 1000) (hk : 988 ≤ S.numLogical)
    (hd : S.DistGE 3) : S.distance = 3 := by
  refine le_antisymm ?_ (le_distance_iff.mpr hd)
  by_contra! h
  have hd4 : S.DistGE 4 := le_distance_iff.mp
    ((ENat.add_one_le_iff (by simp : (3 : ℕ∞) ≠ ⊤)).mpr h)
  have hp : ∀ v ∈ Symp.dual S.hat, Symp.weight v < 4 → v = 0 := by
    intro v hv hw
    by_contra h0
    have hb := Symp.local_hamming_bound_of_le (t := 1) (distGE_iff_symp.mp hd)
      (show #(Symp.support v) ≤ 3 from Nat.le_of_lt_succ hw)
      (Symp.one_le_localRank (distGE_iff_symp.mp hd4 v hv hw) h0) (by omega)
    change 2 ^ 1 * QCode.volume 1 (Fintype.card ι - 3) ≤ 2 ^ S.rank at hb
    rw [hn, rank_eq hn hk hd] at hb
    norm_num [QCode.volume, sum_range_succ] at hb
  have hh := hybrid_packing (t := 1) (s := 1) (S := S) (by omega) hp
  rw [hn, rank_eq hn hk hd] at hh
  norm_num [QCode.volume, sum_range_succ] at hh

/-- **Lower bounds on generator support**, even with redundant
checks. The binary layer count gives 7,863. The Gram constraint
excludes that integer. -/
theorem lower [Fintype κ] {M : κ → Pauli ι} (hn : Fintype.card ι = 1000)
    (hk : 988 ≤ S.numLogical) (hd : S.DistGE 3) (hM : S.IsGeneratedBy M) :
    12 ≤ Fintype.card κ ∧ 7864 ≤ ∑ j, (M j).weight ∧ ∃ j, 656 ≤ (M j).weight := by
  have hr := rank_eq hn hk hd
  obtain ⟨e, hb, he⟩ := hM.exists_basis_embedding
  let g := fun j => (M (e j)).toSymp
  have hsep : Symp.Checks.Separate g := hb.isGeneratedBy.separate hd (pure_of_distGE hn hk hd)
  have ho : ∀ i j, Symp.form (g i) (g j) = 0 :=
    fun i j => Symp.mem_dual.mp (S.hat_le_dual (toSymp_mem_hat (hM.mem (e j)))) _
      (toSymp_mem_hat (hM.mem (e i)))
  have h1 := hsep.incidence_lower 7
  have h2 := hsep.incidence_ne_succ ho (show 7 + 1 < Fintype.card (Fin S.rank) by
    rw [Fintype.card_fin, hr]; decide)
  have hcalc : saving S.rank 7 = 5282 := by rw [hr]; decide
  rw [hn, Fintype.card_fin, hcalc] at h1 h2
  have hc : 7864 ≤ ∑ j, (M (e j)).weight := by
    change 7864 ≤ ∑ j, Symp.weight (g j)
    omega
  refine ⟨hr ▸ hM.rank_le_card, hc.trans he, ?_⟩
  by_contra! hsmall
  have hh := sum_le_card_nsmul univ (fun i => (M (e i)).weight) 655
    (fun i _ => Nat.le_of_lt_succ (hsmall _))
  rw [card_univ, Fintype.card_fin, smul_eq_mul] at hh
  omega

/-- **Attainment by the certified table.** One row has weight
648 and eleven have weight 656. No redundant generators are used. -/
theorem achieved :
    ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000)),
      S.IsBasis M ∧ S.numLogical = 988 ∧ S.distance = 3 ∧ S.DistGE 3 ∧
      (∀ j, (M j).weight = if j.val = 0 then 648 else 656) ∧
      ∑ j, (M j).weight = 7864 ∧
      ∀ i, let d := #(univ.filter fun j => i ∈ (M j).support); 7 ≤ d ∧ d ≤ 8 := by
  have he : ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000)),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧
      (∀ j, (M j).weight = if j.val = 0 then 648 else 656) ∧
      ∀ i, let d := #(univ.filter fun j => i ∈ (M j).support); 7 ≤ d ∧ d ≤ 8 := by
    have he' : ∃ (S : StabCode (Fin data.length)) (M : Fin 12 → Pauli (Fin data.length)),
        S.IsGeneratedBy M ∧ S.DistGE 3 ∧
        (∀ j, (M j).weight = if j.val = 0 then 648 else 656) ∧
        ∀ i, let d := #(univ.filter fun j => i ∈ (M j).support); 7 ≤ d ∧ d ≤ 8 := by
      obtain ⟨S, M, hM, hd, _, hm⟩ := exists_matrix_code verified
      refine ⟨S, M, hM, hd, fun j => ?_, fun i => ?_⟩
      · rw [GenPauli.weight_def, hm, ← touches_eq, row_weights]
      dsimp only
      rw [site_degree hm]
      exact of_decide_eq_true (List.all_eq_true.mp site_cap _ (List.get_mem _ _))
    rwa [length_data] at he'
  obtain ⟨S, M, hM, hd, hw, hi⟩ := he
  have hn := Fintype.card_fin 1000
  have hr := rank_lower hn hd
  have hb := hM.rank_le_card
  rw [Fintype.card_fin] at hb
  have hk : S.numLogical = 988 := by have := S.rank_add_numLogical; omega
  refine ⟨S, M, hM.isBasis_of_card_eq (by rw [Fintype.card_fin]; omega), hk,
    distance_eq hn hk.ge hd, hd, hw, ?_, hi⟩
  simp_rw [hw]
  decide

/-- A budget for measuring checks once, in units of rows, total
data-qubit incidences and maximum row weight. -/
def Feasible (r c w : ℕ) : Prop :=
  ∃ (m : ℕ) (S : StabCode (Fin 1000)) (M : Fin m → Pauli (Fin 1000)),
    988 ≤ S.numLogical ∧ S.DistGE 3 ∧ S.IsGeneratedBy M ∧ m ≤ r ∧
      ∑ j, (M j).weight ≤ c ∧ ∀ j, (M j).weight ≤ w

/-- **Exact joint optimum.** There is no trade between the three
objectives at this length. One code meets all three minima. -/
theorem feasible_iff (r c w : ℕ) :
    Feasible r c w ↔ 12 ≤ r ∧ 7864 ≤ c ∧ 656 ≤ w := by
  constructor
  · rintro ⟨m, S, M, hk, hd, hM, hr, hc, hw⟩
    obtain ⟨hr', hc', j, hj⟩ := lower (Fintype.card_fin _) hk hd hM
    rw [Fintype.card_fin] at hr'
    exact ⟨hr'.trans hr, hc'.trans hc, hj.trans (hw j)⟩
  rintro ⟨hr, hc, hw⟩
  obtain ⟨S, M, hM, hk, _, hd, hj, he, -⟩ := achieved
  refine ⟨12, S, M, hk.ge, hd, hM.isGeneratedBy, hr, he.le.trans hc, ?_⟩
  intro i
  rw [hj]
  split <;> omega

end Light1000
