/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.MainTheorem
import FTQCLean.FT.ConstantOverhead.HGP.OfLTZ

/-!
# Constant-overhead fault tolerance with hypergraph products of random lifts

`HGPSSF.exists_lift_family_key` gives lifts `H i` of the complete bipartite graph `K_{400,200}`,
of size `b_i = K (i + 1)`, whose hypergraph products have rate at least `1/5`, both distances
greater than `i + 1` and the single-shot key `SingleShot.Key` below `i + 2`. This file makes them
a `SingleShotCSSFamily` and states the constant-overhead theorem
`SingleShotCSSFamily.constant_overhead_main` for them.

**Parameters.** Bits have degree `200` and checks degree `400`, so the degree bound is `D = 400`
and the threshold is `p_comp(400, 2, 2, S, s, K')`. The family interface asks for the key at a
width at least `(11 + 10 D) (m + 1) = 4011 (m + 1)`, so member `m` is the lift with index
`i = 4011 m + 4009` (`HGPSSF.liftIdx`), whose width is `i + 2 = 4011 (m + 1)`. With
`b = K (i + 1)` a block has `(400 b)² + (200 b)² = 200000 b²` data qubits, at least `40000 b²`
logical qubits (rate `R = 1/5`), and `2 · 200 b · 400 b = 160000 b²` syndrome ancillas, so
`360000 b² = 9 · 40000 b²` qubits in all (overhead constant `Ω = 9`). The lift size is
`K = HGPSSF.liftK400`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1;
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1;
* A. Leverrier, J.-P. Tillich, G. Zémor, *Quantum expander codes*, arXiv:1504.00822, §2.

## Main statements

* `HGPSSF.liftIdx`: the lift used as member `m`.
* `SingleShotCSS.liftSSFamily`: the random lifts as a `SingleShotCSSFamily` with `D = 400`,
  `R = 1/5` and `Ω = 9`.
* `SingleShotCSS.lift_constant_overhead_main`: constant-overhead fault tolerance with them.
-/

open Finset Matrix SingleShot SingleShotPerc SingleShotCirc SmallSetFlip HGPSSF

namespace HGPSSF

/-- The lift used as member `m` of the family: index `4011 m + 4009`, width `4011 (m + 1)`. -/
def liftIdx (m : ℕ) : ℕ := 4011 * m + 4009

theorem liftK400_pos : 0 < liftK400 := by
  unfold liftK400
  positivity

end HGPSSF

namespace SingleShotCSS

/-- A block of the hypergraph product of a lift of `K_{400,200}` of size `b` has
`(400 b)² + (200 b)² = 200000 b²` data qubits. -/
theorem card_qb_lift (b : ℕ) :
    Fintype.card (Qb (Fin 200 × Fin b) (Fin 400 × Fin b)) = 200000 * b ^ 2 := by
  simp only [Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- A block of the hypergraph product of a lift of `K_{400,200}` of size `b` has `360000 b²`
qubits, data and syndrome ancillas. -/
theorem card_total_lift (b : ℕ) :
    Fintype.card (Qb (Fin 200 × Fin b) (Fin 400 × Fin b)) +
        Fintype.card ((Fin 200 × Fin b) × (Fin 400 × Fin b)) +
        Fintype.card ((Fin 400 × Fin b) × (Fin 200 × Fin b)) = 360000 * b ^ 2 := by
  simp only [Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The random lifts as a `SingleShotCSSFamily`** (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Lemma 18 and Theorem 1, with the lifts of LTZ, arXiv:1504.00822). Member `m` is
the lift `H (liftIdx m)` of `K_{400,200}`, with degree bound `D = 400`, width `4011 (m + 1)`,
`k_m = 40000 b_m²` for `b_m = K (liftIdx m + 1)`, rate `R = 1/5`, overhead constant `Ω = 9` and
block-size constant `200000 · 4011² · K²`. The inputs are the facts of
`HGPSSF.exists_lift_family_key`. -/
noncomputable def liftSSFamily {K : ℕ} (hK : 0 < K)
    (H : ∀ i : ℕ, Matrix (Fin 200 × Fin (K * (i + 1))) (Fin 400 × Fin (K * (i + 1))) F2)
    (hH : ∀ i, IsLTZExpanding (H i) (H i) 200 400 (i + 1) (i + 1) (1 / 100) (1 / 100))
    (hk : ∀ i, 40000 * (K * (i + 1)) ^ 2 ≤ (CSSCode.hgp (H i) (H i)).toStabCode.numLogical)
    (hd : ∀ i, (CSSCode.hgp (H i) (H i)).ZDistGE (i + 2))
    (hkey : ∀ i, Key (hgpHX (H i) (H i)) (gen (H i)) (stab (H i)) 5 (i + 2)) :
    SingleShotCSSFamily (fun m => Fin 200 × Fin (K * (liftIdx m + 1)))
      (fun m => Fin 400 × Fin (K * (liftIdx m + 1))) 400 (1 / 5) where
  H m := H (liftIdx m)
  one_le_deg := by norm_num
  card_cn_le m j := ((hH (liftIdx m)).col_weight₁ j).le.trans (by norm_num)
  card_rn_le m i := ((hH (liftIdx m)).row_weight₂ i).le
  width m := liftIdx m + 2
  width_ge m := by unfold liftIdx; omega
  key m := hkey (liftIdx m)
  zDistGE m := hd (liftIdx m)
  k m := 40000 * (K * (liftIdx m + 1)) ^ 2
  k_pos m := by
    have : 0 < liftIdx m + 1 := Nat.succ_pos _
    positivity
  k_le_numLogical m := hk (liftIdx m)
  rate_pos := by norm_num
  rate_le m := by
    rw [card_qb_lift]
    push_cast
    linarith
  sizeConst := 200000 * 4011 ^ 2 * K ^ 2
  card_le m := by
    rw [card_qb_lift]
    have h : liftIdx m + 1 ≤ 4011 * (m + 1) := by unfold liftIdx; omega
    calc 200000 * (K * (liftIdx m + 1)) ^ 2 ≤ 200000 * (K * (4011 * (m + 1))) ^ 2 := by gcongr
      _ = 200000 * 4011 ^ 2 * K ^ 2 * (m + 1) ^ 2 := by ring
  overhead := 9
  card_total_le m := by
    rw [card_total_lift]
    push_cast
    linarith

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Constant-overhead fault-tolerant quantum computation with hypergraph products of random
lifts** (Gottesman, arXiv:1310.2984, Theorem 1, in the form of Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 1, with the codes of `HGPSSF.exists_lift_family_key`).

There are lifts `H m` of `K_{400,200}` of size `b_m = K (4011 m + 4010)`, `K = liftK400`, with
`IsLTZExpanding (H m) (H m) 200 400 (4011 m + 4010) (4011 m + 4010) (1/100) (1/100)`, at least
`40000 b_m²` logical qubits out of `200000 b_m²` data qubits, and `X`- and `Z`-distances at least
`4011 (m + 1)`, such that the following holds. The threshold `p_comp(400, 2, 2, S, s, K')` is
positive whenever `K' ≥ 1`. Fix a schedule depth `S`, a structure `(s, K')` of composite faults
with `s, K' ≥ 1`, a local stochastic fault rate `0 ≤ p ≤ p_comp(400, 2, 2, S, s, K')`, a polynomial
`A W^β` with `A ≥ 0` and a slack `η > 0`. Then there is `K₀`, which does not depend on the target
`ε`, such that for every `ε > 0` there is `W₀` such that every number `W ≥ W₀` of logical qubits
is stored in `B` blocks of one `hgp (H m) (H m)` with
`W ≤ B k_m`, at most `5 (1 + η) W` data qubits, at most `9 (1 + η) W` qubits in all (data and the
syndrome ancillas of both check types), at most `K₀ (⌊log₂ W⌋ + 1)²` data qubits per block, and
for every number of rounds `T ≤ A W^β` every circuit whose gate steps are layers of transversal
CNOTs and resets, with single-shot decoding and noisy transversal measurements, fails with
probability at most `ε` (`TeleMeasBound`). When no measurement error occurs every logical
read-out is correct (`hgp_logical_readout_of_not_measError`). -/
theorem lift_constant_overhead_main :
    ∃ H : ∀ m, Matrix (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
        (Fin 400 × Fin (liftK400 * (liftIdx m + 1))) F2,
      (∀ m, IsLTZExpanding (H m) (H m) 200 400 (liftIdx m + 1) (liftIdx m + 1) (1 / 100)
        (1 / 100)) ∧
      (∀ m, 40000 * (liftK400 * (liftIdx m + 1)) ^ 2 ≤
        (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (4011 * (m + 1)) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (4011 * (m + 1))) ∧
      (∀ S s K' : ℕ, 1 ≤ K' → 0 < pcompGate 400 2 2 S s K') ∧
      ∀ (S s K' : ℕ) {p A β η : ℝ}, 1 ≤ s → 1 ≤ K' → 0 ≤ p → p ≤ pcompGate 400 2 2 S s K' →
        0 ≤ A → 0 < η →
      ∃ K₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
            (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) : ℕ) : ℝ) ≤ 5 * (1 + η) * W ∧
        ((B * (Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
              (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) +
            Fintype.card ((Fin 200 × Fin (liftK400 * (liftIdx m + 1))) ×
              (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) +
            Fintype.card ((Fin 400 × Fin (liftK400 * (liftIdx m + 1))) ×
              (Fin 200 × Fin (liftK400 * (liftIdx m + 1))))) : ℕ) : ℝ) ≤ 9 * (1 + η) * W ∧
        Fintype.card (Qb (Fin 200 × Fin (liftK400 * (liftIdx m + 1)))
          (Fin 400 × Fin (liftK400 * (liftIdx m + 1)))) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → TeleMeasBound (H m) S T B s K' p ε := by
  obtain ⟨H, hH, hk, hd, -, hkey⟩ := exists_lift_family_key liftK400
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hw : ∀ m, liftIdx m + 2 = 4011 * (m + 1) := fun m => by unfold liftIdx; ring
  obtain ⟨hpos, hmain⟩ :=
    (liftSSFamily liftK400_pos H hH hk (fun i => (hd i).2) hkey).constant_overhead_main
  refine ⟨fun m => H (liftIdx m), fun m => hH (liftIdx m), fun m => hk (liftIdx m),
    fun m => hw m ▸ hd (liftIdx m), hpos,
    fun S s K' p A β η hs hK hp0 hp hA hη => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hmain S s K' (β := β) hs hK hp0 hp hA hη
  refine ⟨K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, hW⟩ := hK₀ ε hε
  refine ⟨W₀, fun W hW' => (hW W hW').imp fun m => Exists.imp fun B h =>
    ⟨h.1, h.2.1.trans_eq ?_, h.2.2.1.trans_eq ?_, h.2.2.2.1, h.2.2.2.2⟩⟩
  · ring
  · exact congrArg (· * (W : ℝ)) (mul_comm (1 + η) 9)

end SingleShotCSS
