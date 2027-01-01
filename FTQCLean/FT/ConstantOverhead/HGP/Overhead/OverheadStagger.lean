/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Scale
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Space
import FTQCLean.FT.ConstantOverhead.SingleShot.Family

/-!
# Overhead `η / R` for every `η > 1` with staggered extraction

Gottesman's constant-overhead theorem (`arXiv:1310.2984v3`, Theorem 1) achieves a space overhead
`η / R` for every `η > 1`, `R` the rate of the code family: the syndromes are extracted on a
fraction `1 / s` of the blocks at a time, so that the ancillas add only `O(1 / s)` to the data
(Section 7, eq. (39)), and the threshold `p_T` depends on `η` through `s`. The capstone
`SingleShotCSSFamily.constant_overhead_main` of `FTQCLean.FT.ConstantOverhead.HGP.MainTheorem`
counts the syndrome ancillas of all blocks at once, giving the larger constant `(1 + η) Ω`.

This file proves the memory part of the source statement for any `SingleShotCSSFamily`
(`SingleShotCSSFamily.staggered_overhead`): for every `η > 1` there is a stagger period `s`
such that, below the positive threshold `p_comp(D, 2, 2, s S₀, s', K')`, there are constants
`K₀, c₀, e₀` (the block size is at most `K₀ (⌊log₂ V⌋ + 1)²`), which do not depend on the target
`ε`, and for every `ε > 0` and every scale `V` of a count `W` (`SingleShotCSS.Scale c₀ e₀ ε V W`)
the `W` logical qubits fit in `B` blocks of a member of the family with

* `W ≤ B k_m`;
* the data qubits and the syndrome ancillas of the largest slot of blocks number at most
  `η / R · W`;
* the protocol's timeline, with data qubits always alive, the syndrome ancillas of block `i`
  alive only in slot `i mod s` of each round (`SingleShotSpace.protocolTimeline`), and any tower
  pieces with pairwise disjoint windows, has width at most `η / R · W + max_k |P k|`;
* every teleportation circuit of `T ≤ A V^β` rounds on these blocks with the schedules of depth
  `s S₀`, in particular the staggered ones (`TeleMeasBound` quantifies over every schedule of
  that depth), fails with probability at most `ε`.

The count `W` is the number of logical qubits and measures the space; the scale `V` fixes the
block size and the number of rounds (`FTQCLean.FT.ConstantOverhead.HGP.Overhead.Scale`).

**What `R` is.** `R` is the rate lower bound carried by the family, `R N_m ≤ k_m` for every
member (`SingleShotCSSFamily.rate_le`), not the limit `lim k_i / n_i` of the source; for the
Gallager instance it is `(r - c)² / (r² + c²)`. The overhead is `η / R` against this bound.

**Scope restriction (bare ancillas; tower term explicit):** the ancillas are those of the
engine, one bare ancilla per check with hook errors, not the cat states counted in eq. (37), and
`⌈B / s⌉ (|κ × ι| + |ι × κ|) ≤ (B / s + 1) · 2 N` uses `|κ × ι| ≤ N`. The tower pieces are a
parameter; that their largest size is `o(W)` (Section 6) is not proved here, so the theorem leaves
the term `max_k |P k|` explicit.

## Main statements

* `SingleShotCSSFamily.rate_le_one`: `R ≤ 1`.
* `SingleShotCSSFamily.staggered_overhead`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Section 7,
eqs. (37)–(39).
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule SingleShotSpace

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- The rate bound of a family is at most `1`: `R N_m ≤ k_m ≤ N_m`. -/
theorem rate_le_one (F : SingleShotCSSFamily κ ι D R) : R ≤ 1 := by
  have h1 := F.rate_le 0
  have h2 : (F.k 0 : ℝ) ≤ Fintype.card (Qb (κ 0) (ι 0)) := by exact_mod_cast F.k_le_card 0
  have h3 : (0 : ℝ) < Fintype.card (Qb (κ 0) (ι 0)) := by exact_mod_cast F.card_pos 0
  nlinarith

/-- The arithmetic of eq. (39): if `R X ≤ (1 + θ/4) W` (data), `Y s ≤ 2 X + 2 N s` (ancillas of
one slot in `s`), `2 N ≤ θ/4 · W` and `4 + θ ≤ θ s`, then `X + Y ≤ (1 + θ) / R · W`. -/
theorem stagger_arith {R θ W X Y N s : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hθ : 0 < θ) (hs : 0 < s)
    (hW : 0 ≤ W) (hX : R * X ≤ (1 + θ / 4) * W) (hY : Y * s ≤ 2 * X + 2 * N * s)
    (hN : 2 * N ≤ θ / 4 * W) (hθs : 4 + θ ≤ θ * s) : X + Y ≤ (1 + θ) / R * W := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  have h1 : R * Y * s ≤ 2 * (R * X) + R * (2 * N) * s := by nlinarith
  have h2 : R * (2 * N) ≤ θ / 4 * W := by
    have hN0 : 2 * N ≤ θ / 4 * W := hN
    have hθW : 0 ≤ θ / 4 * W := by positivity
    nlinarith
  have h3 : (X + Y) * R * s ≤ (1 + θ) * W * s := by
    have e : (X + Y) * R * s = R * X * s + R * Y * s := by ring
    rw [e]
    nlinarith
  exact le_of_mul_le_mul_right h3 hs

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Space overhead `η / R` for every `η > 1`, with staggered syndrome extraction** (Gottesman,
arXiv:1310.2984, Theorem 1 and Section 7, eq. (39); the code family in the single-shot form of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1).

Let `F` be a `SingleShotCSSFamily` with degree bound `D` and rate bound `R` (`R N_m ≤ k_m`), and
let `η > 1`. There is a stagger period `s ≥ 1` such that the following holds. For a per-block
schedule depth `S₀ ≥ 1` and a composite-fault structure `(sc, K')` with `K' ≥ 1`, the threshold
`p_comp(D, 2, 2, s S₀, sc, K')` is positive. Fix a rate `0 ≤ p` below it and a polynomial
`A V^β`. Then there are `K₀, c₀, e₀`, which do not depend on the target `ε`, such that for every
`ε > 0`, every scale `V` and every count `W` with `Scale c₀ e₀ ε V W` (`W ≤ V`,
`c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`) the `W` logical qubits fit in
`B` blocks of a member `hgp (H m) (H m)` with

* `W ≤ B k_m`, and at most `K₀ (⌊log₂ V⌋ + 1)²` data qubits per block;
* the `B N` data qubits and the syndrome ancillas of both types of the largest slot of blocks
  number at most `η / R · W` (eq. (totalqubits), line 627 of the source);
* for any horizon, any number `T` of rounds and any tower pieces `P k` with timelines inside
  pairwise disjoint windows, the protocol's timeline (data qubits always alive, the syndrome
  ancillas of both types of block `i` alive only in slot `i mod s` of each round) has width at
  most `η / R · W + max_k |P k|`;
* every teleportation circuit of `T ≤ A V^β` rounds with extraction schedules of depth `s S₀`, in
  particular the staggered schedules, fails with probability at most `ε` (`TeleMeasBound`).

The count `W` measures the logical qubits and the space, the scale `V` the block size and the
rounds. As in the source, the block size does not depend on `ε`, which enters only through the
threshold computation size (arXiv:1310.2984, Section 7, lines 597–602 and eq. (choosei)). -/
theorem staggered_overhead (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 1 ≤ K' → 0 < pcompGate D 2 2 (s * S₀) sc K') ∧
      ∀ (S₀ sc K' : ℕ) {p A β : ℝ}, 0 < S₀ → 1 ≤ sc → 1 ≤ K' → 0 ≤ p →
        p ≤ pcompGate D 2 2 (s * S₀) sc K' → 0 ≤ A →
      ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) +
            (univ.sup fun σ => #(univ.filter fun i => modSlot hs B i = σ)) *
              Fintype.card ((κ m × ι m) ⊕ (ι m × κ m)) : ℕ) : ℝ) ≤ η / R * W ∧
        (∀ (Dh T D' : ℕ) {ιT : Type} [Fintype ιT] {P : ιT → Type} [∀ k, Fintype (P k)]
          (τT : ∀ k, Timeline (P k)) {a b : ιT → ℕ},
          (∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k) →
          (Pairwise fun k l => b k < a l ∨ b l < a k) →
          (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T S₀ s
              (modSlot hs B) τT).width D' : ℕ) : ℝ) ≤
            η / R * W + ((univ.sup fun k => Fintype.card (P k) : ℕ) : ℝ)) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → TeleMeasBound (F.H m) (s * S₀) T B sc K' p ε := by
  set θ := η - 1 with hθdef
  have hθ : 0 < θ := by linarith
  refine ⟨⌈4 / θ⌉₊ + 1, Nat.succ_pos _, fun S₀ sc K' hK' =>
    pcompGate_two_two_pos F.one_le_deg _ _ hK', ?_⟩
  intro S₀ sc K' p A β hS₀ hsc hK' hp0 hp hA
  set s := ⌈4 / θ⌉₊ + 1 with hsdef
  have hθs : 4 + θ ≤ θ * s := by
    have h := Nat.le_ceil (4 / θ)
    have e : θ * (4 / θ) = 4 := by field_simp
    rw [hsdef]
    push_cast
    nlinarith
  have hs0 : (0 : ℝ) < s := by positivity
  obtain ⟨K₀, c₁, e₁, hK₀⟩ := F.polylog_blocks_teleport (β := β) (s * S₀) sc K' hsc hK' hp0 hp
    hA (η := θ / 4) (by positivity)
  have hθ4 : 0 < θ / 4 := by positivity
  refine ⟨K₀, c₁ + ⌈2 * (K₀ : ℝ) / (θ / 4)⌉₊, max e₁ 2, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hdata, -, hblock, hfail⟩ := hK₀ ε hε V W
    (hVW.mono (Nat.le_add_right _ _) (le_max_left _ _) le_rfl)
  set N := Fintype.card (Qb (κ m) (ι m))
  set q := (B + s - 1) / s
  -- The counts in `ℕ`.
  have hKX : Fintype.card (κ m × ι m) ≤ N := card_prod_le_card (κ m) (ι m)
  have hKZ : Fintype.card (ι m × κ m) ≤ N := by
    rw [Fintype.card_prod, mul_comm, ← Fintype.card_prod]
    exact hKX
  have hq : q * s ≤ B + s := (Nat.div_mul_le_self (B + s - 1) s).trans (by omega)
  have hY : q * (Fintype.card (κ m × ι m) + Fintype.card (ι m × κ m)) * s ≤
      2 * (B * N) + 2 * N * s := by
    calc q * (Fintype.card (κ m × ι m) + Fintype.card (ι m × κ m)) * s
        ≤ q * (N + N) * s := by gcongr
      _ = (q * s) * (2 * N) := by ring
      _ ≤ (B + s) * (2 * N) := Nat.mul_le_mul_right _ hq
      _ = 2 * (B * N) + 2 * N * s := by ring
  have hYr : ((q * (Fintype.card (κ m × ι m) + Fintype.card (ι m × κ m)) : ℕ) : ℝ) * s ≤
      2 * ((B * N : ℕ) : ℝ) + 2 * (N : ℝ) * s := by exact_mod_cast hY
  -- The block size is small.
  have hNW : 2 * (N : ℝ) ≤ θ / 4 * W := by
    have h1 := hVW.le_count (C := 2 * (K₀ : ℝ)) (a := 2) (le_max_right _ _) hθ4.le
      (Nat.le_add_left _ _) (le_mul_ceil_div _ hθ4)
    have h2 : (N : ℝ) ≤ K₀ * ((Nat.log 2 V : ℝ) + 1) ^ 2 := by
      have : N ≤ K₀ * (Nat.log 2 V + 1) ^ 2 := hblock
      exact_mod_cast this
    linarith
  have hR := F.rate_pos
  have hX : R * ((B * N : ℕ) : ℝ) ≤ (1 + θ / 4) * W := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hR] at hdata
    linarith
  have hmain := stagger_arith hR F.rate_le_one hθ hs0 (Nat.cast_nonneg W) hX hYr hNW hθs
  rw [hθdef, add_sub_cancel] at hmain
  -- The data qubits and the ancillas of the largest slot.
  have hanc : B * N + (univ.sup fun σ => #(univ.filter fun i =>
      modSlot (Nat.succ_pos ⌈4 / θ⌉₊) B i = σ)) * Fintype.card ((κ m × ι m) ⊕ (ι m × κ m)) ≤
      B * N + q * (Fintype.card (κ m × ι m) + Fintype.card (ι m × κ m)) := by
    rw [Fintype.card_sum]
    gcongr
    exact Finset.sup_le fun σ _ => card_filter_modSlot_le _ B σ
  refine ⟨m, B, hk, hblock, (Nat.cast_le.2 hanc).trans (by rw [Nat.cast_add]; exact hmain),
    fun Dh T D' ιT _ P _ τT a b hwin hdisj => ?_, hfail⟩
  have hwidth := hgp_width_protocolTimeline_le (κ := κ m) (ι := ι m) (B := B) (D := Dh) (T := T) hS₀
    (Nat.succ_pos ⌈4 / θ⌉₊) τT hwin hdisj D'
  have hwidth' : (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T
      S₀ s (modSlot (Nat.succ_pos ⌈4 / θ⌉₊) B) τT).width D' : ℕ) : ℝ) ≤
      ((B * N : ℕ) : ℝ) + ((q * (Fintype.card (κ m × ι m) + Fintype.card (ι m × κ m)) : ℕ) : ℝ) +
        ((univ.sup fun k => Fintype.card (P k) : ℕ) : ℝ) := by
    exact_mod_cast hwidth
  linarith

end SingleShotCSSFamily
