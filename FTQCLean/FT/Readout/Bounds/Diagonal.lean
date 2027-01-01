/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.EvenPlan
import FTQCLean.FT.Readout.Bounds.DepthOptimum

/-!
# Exact minimum gate count without a time limit

Sweep the data sites in order and the checks in reverse order.
The resulting diagonal timetable has no sign corrections. It uses
one control per row. Consequently minimizing over circuits with
no deadline is exactly the minimum incidence problem over bases,
even with arbitrary extra controls available.
-/

open Finset

namespace PauliReadout

variable {n r k A G T : ℕ} {M : Fin r → Pauli (Fin n)}
  {S : StabCode (Fin n)}

/-- The assignment is total even at empty registers. -/
def diagonal (M : Fin r → Pauli (Fin n)) : Schedule M (fun _ => 1) (n + r - 1) where
  link j i := (0, ⟨i.val + (r - 1 - j.val), by omega⟩)
  control j := by
    intro i _ k _ h
    have := congrArg Fin.val (Prod.mk.inj h).2
    simp only at this
    omega
  data i := by
    intro j _ k _ h
    have := congrArg Fin.val h
    simp only at this
    omega

theorem diagonal_even (M : Fin r → Pauli (Fin n)) : (diagonal M).Even := by
  intro j k hj
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  change ¬i.val + (r - 1 - j.val) < i.val + (r - 1 - k.val)
  omega

/-- Any presentation realizes its exact work as a gate budget. -/
theorem Direct.diagonal (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical) :
    Direct n k r (∑ j, (M j).weight) (n + r - 1) := by
  have h := Direct.of_even (h := 0) hm hd hk (fun _ => by decide) (fun _ => by decide)
    (diagonal_even M)
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Nat.add_sub_cancel, zero_add] using h

/-- An unrestricted deadline cannot reduce gate cost below
incidence work. Conversely the exact incidence cost suffices,
even at deadline `n + A - 1`. -/
theorem no_deadline_iff :
    (∃ T, Direct n k A G T) ↔
    ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
      S.IsBasis M ∧ S.DistGE 3 ∧ k ≤ S.numLogical ∧ S.rank ≤ A ∧ ∑ j, (M j).weight ≤ G := by
  constructor
  · rintro ⟨T, P, hk, ha, hg, _⟩
    obtain ⟨e, he, hw⟩ := P.generates.exists_basis_embedding
    have hl : P.r ≤ P.controls := by
      have hh := sum_le_sum (s := univ) fun j _ => show 1 ≤ P.a j from P.positive j
      simpa only [Plan.controls, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] using hh
    have hr := P.generates.rank_le_card
    rw [Fintype.card_fin] at hr
    refine ⟨P.S, P.M ∘ e, he, P.distance, hk, hr.trans (hl.trans ha), hw.trans ?_⟩
    change P.work ≤ G
    unfold Plan.gates at hg
    omega
  rintro ⟨S, M, hm, hd, hk, ha, hg⟩
  exact ⟨_, (Direct.diagonal hm.isGeneratedBy hd hk).mono le_rfl ha hg le_rfl⟩

/-- Every gate budget achievable in the model can be met by
the diagonal sweep of a basis. -/
theorem Direct.sweep (h : Direct n k A G T) : Direct n k A G (n + min A (n - k) - 1) := by
  obtain ⟨S, M, hm, hd, hk, ha, hg⟩ := no_deadline_iff.mp ⟨T, h⟩
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  exact (Direct.diagonal hm.isGeneratedBy hd hk).mono le_rfl ha hg (by omega)

/-- Extra controls beyond the redundancy can help depth but
cannot lower the absolute minimum gate count. -/
theorem leastGates_cap (n k A : ℕ) :
    leastGates n k A = leastGates n k (min A (n - k)) := by
  unfold leastGates
  congr 1
  ext G
  simp only [Set.mem_ofPred_eq, no_deadline_iff]
  refine exists_congr fun S => exists_congr fun M => ?_
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hk =>
    and_congr_left fun _ => ?_
  omega

end PauliReadout
