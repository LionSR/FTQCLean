/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Circuit
import FTQCLean.FT.ConstantOverhead.Protocol.Theorem

/-!
# Constant-overhead quantum memory with single-shot decoding under circuit noise

This file packages the circuit-level threshold of `FTQCLean.FT.ConstantOverhead.HGP.Circuit` into a
family of codes, one for each `m : ℕ`. Fix degrees `121 ≤ c < r` and let `L = 11 + 10 r`. Block
`m` is the hypergraph product of a Gallager code with `b_m = 4 · 36^r · r² · L (m + 1)` bits
(degree `c`) per check family (degree `r`). It has

* `N_m = (b_m r)² + (c b_m)²` physical qubits and at least `R · N_m` logical qubits,
  `R = (r - c)² / (r² + c²) > 0` (**constant rate**, hence constant spatial overhead `1 / R`);
* both distances greater than `A_m = L (m + 1) - 1`.

`exists_single_shot_memory_family` is the main result. Below `p_circ(r, S) > 0`, take any
polynomial number of rounds `T ≤ A · N_m^β` of noisy circuit-level extraction (schedule depth
`S`, arbitrary faults on a local stochastic set of locations). These rounds are decoded
single-shot by the small-set-flip decoder with a Pauli frame, and followed by a final perfect
round. The logical-error probability then tends to `0` as `m → ∞`. The decoder is the efficient
local small-set-flip decoder: no spacetime decoding, no final transversal readout.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 (with the constant-overhead discussion of
Section 1).
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit
  SingleShotCirc ConstantOverhead

namespace HGPSSF

/-- The length `b_m = 4 · 36^r · r² · (11 + 10 r)(m + 1)` of block `m`. -/
def famB (r m : ℕ) : ℕ := 4 * 36 ^ r * r ^ 2 * ((11 + 10 * r) * (m + 1))

/-- The distance parameter `A_m = (11 + 10 r)(m + 1) - 1` of block `m`. -/
def famA (r m : ℕ) : ℕ := (11 + 10 * r) * (m + 1) - 1

/-- The number of physical qubits `N_m = (b_m r)² + (c b_m)²` of block `m`. -/
def famN (c r m : ℕ) : ℕ := (famB r m * r) ^ 2 + (c * famB r m) ^ 2

theorem famA_add_one (r m : ℕ) : famA r m + 1 = (11 + 10 * r) * (m + 1) := by
  have : 1 ≤ (11 + 10 * r) * (m + 1) := Nat.mul_pos (by omega) (by omega)
  unfold famA
  omega

theorem famA_le (r m : ℕ) (hr : 1 ≤ r) : 4 * 36 ^ r * r ^ 2 * famA r m ≤ famB r m * r := by
  unfold famB
  calc 4 * 36 ^ r * r ^ 2 * famA r m ≤ 4 * 36 ^ r * r ^ 2 * ((11 + 10 * r) * (m + 1)) :=
        Nat.mul_le_mul_left _ (by have := famA_add_one r m; omega)
    _ ≤ 4 * 36 ^ r * r ^ 2 * ((11 + 10 * r) * (m + 1)) * r := Nat.le_mul_of_pos_right _ hr

theorem famB_pos {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : 0 < famB r m := by
  unfold famB
  have : 0 < r := hr
  positivity

theorem famN_pos {c r : ℕ} (hr : 1 ≤ r) (m : ℕ) : 0 < famN c r m := by
  unfold famN
  have := famB_pos hr m
  have : 0 < r := hr
  positivity

theorem card_qubits (c b r : ℕ) :
    Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r)) = (b * r) ^ 2 + (c * b) ^ 2 := by
  simp only [Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_noise (c b r : ℕ) :
    Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕ ((Fin c × Fin b) × (Fin b × Fin r))) =
      (b * r) ^ 2 + (c * b) ^ 2 + (c * b) * (b * r) := by
  simp only [Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem famN_tendsto {c r : ℕ} (hr : 1 ≤ r) : Tendsto (famN c r) atTop atTop := by
  refine tendsto_atTop_mono (fun m => ?_) tendsto_id
  have h1 : m + 1 ≤ famB r m := by
    unfold famB
    have : 0 < 4 * 36 ^ r * r ^ 2 * (11 + 10 * r) := by
      have : 0 < r := hr
      positivity
    calc m + 1 ≤ 4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (m + 1) := Nat.le_mul_of_pos_left _ this
      _ = _ := by ring
  have h2 : famB r m ≤ famB r m * r := Nat.le_mul_of_pos_right _ hr
  have h3 : famB r m * r ≤ (famB r m * r) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (famB_pos hr m) hr)
  unfold famN
  simp only [id]
  omega

/-- The distance grows like the square root of the length: `c_d √N_m ≤ m + 1`. -/
theorem famN_rpow_le {c r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    1 / ((4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (r + c) : ℕ) : ℝ) *
      (famN c r m : ℝ) ^ ((1 : ℝ) / 2) ≤ ((m + 1 : ℕ) : ℝ) := by
  set K : ℕ := 4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (r + c)
  have hK : (0 : ℝ) < K := by
    have : 0 < r := hr
    have : 0 < K := by positivity
    exact_mod_cast this
  have hN : (famN c r m : ℝ) ≤ ((K * (m + 1) : ℕ) : ℝ) ^ 2 := by
    have : famN c r m ≤ (K * (m + 1)) ^ 2 := by
      unfold famN famB
      have e : K * (m + 1) = 4 * 36 ^ r * r ^ 2 * ((11 + 10 * r) * (m + 1)) * (r + c) := by
        simp only [K]
        ring
      rw [e]
      nlinarith [Nat.zero_le (4 * 36 ^ r * r ^ 2 * ((11 + 10 * r) * (m + 1))),
        Nat.zero_le r, Nat.zero_le c,
        Nat.zero_le ((4 * 36 ^ r * r ^ 2 * ((11 + 10 * r) * (m + 1))) ^ 2 * (r * c))]
    exact_mod_cast this
  have hsq : (famN c r m : ℝ) ^ ((1 : ℝ) / 2) ≤ ((K * (m + 1) : ℕ) : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hN⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
  calc (famN c r m : ℝ) ^ ((1 : ℝ) / 2) ≤ ((K * (m + 1) : ℕ) : ℝ) := hsq
    _ = ((m + 1 : ℕ) : ℝ) * K := by push_cast; ring

/-- The number of data qubits and checks of one block, with the constant of the failure bounds. -/
theorem card_noise_div_le (c : ℕ) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    2 * (Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) ⊕
        ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r))) : ℝ) /
      (Real.exp 1 * (degG r : ℝ)) ≤ 4 * famN c r m := by
  have hdeg : (1 : ℝ) ≤ Real.exp 1 * (degG r : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (by exact_mod_cast degG_pos hr)
  refine (div_le_self (by positivity) hdeg).trans ?_
  rw [card_noise]
  simp only [famN]
  push_cast
  nlinarith [sq_nonneg ((famB r m : ℝ) * r - c * famB r m)]

/-- `card_noise_div_le` for `B` blocks. -/
theorem card_noise_blocks_div_le (B c : ℕ) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    2 * (Fintype.card (Fin B × Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) ⊕
        Fin B × ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r))) : ℝ) /
      (Real.exp 1 * (degG r : ℝ)) ≤ B * (4 * famN c r m) := by
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (card_noise_div_le c hr m) B.cast_nonneg)
  simp only [Fintype.card_sum, Fintype.card_prod (Fin B), Fintype.card_fin B]
  push_cast
  ring

/-- The failure bound tends to `0` along the family, for polynomially many rounds. -/
theorem tendsto_fam_bound {c r : ℕ} (hr : 1 ≤ r) {A β : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun m : ℕ => 4 * (A + 1) * (famN c r m : ℝ) ^ (β + 1) * (1 / 2 : ℝ) ^ (m + 1))
      atTop (nhds 0) := by
  have hK : 0 < 4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (r + c) := by
    have : 0 < r := hr
    positivity
  have hsl := tendsto_div_log_of_rpow_le (n := famN c r) (d := fun m => m + 1)
    (by positivity) (by norm_num) (famN_tendsto hr) (famN_rpow_le hr)
  exact tendsto_rpow_mul_pow_zero_of_superlog (famN_pos hr) hsl (by positivity) (by norm_num)
    (by norm_num)

-- The location space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 1024 in
/-- **A constant-overhead quantum memory with single-shot decoding under circuit noise**
(a step toward Fawzi–Grospellier–Leverrier, Theorem 1). Let `121 ≤ c < r`. There are Gallager codes
`H m` (bit degree `c`, check degree `r`, length `b_m r`) whose hypergraph products have the
following properties. Block `m` has `N_m` qubits, a number of logical qubits at least `R N_m` with
`R = (r - c)² / (r² + c²) > 0`, and both distances greater than `A_m`; and `N_m → ∞`. Fix a
schedule depth `S`, a rate `0 ≤ p ≤ p_circ(r, S)`, a polynomial `A N^β` and a target `ε > 0`. Then
for all large `m`, every number `T ≤ A N_m^β` of rounds, every extraction schedule `τ`, every
stopped small-set-flip decoder `decS`, every local stochastic law `w` of rate `p` of the faulty
locations and every adversary `ad`, the circuit with Pauli-frame single-shot decoding and a final
perfect round has logical-error probability at most `ε`. -/
theorem exists_single_shot_memory_family {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, ((r - c : ℝ) ^ 2 / (r ^ 2 + c ^ 2)) * (famN c r m : ℝ) ≤
        ((CSSCode.hgp (H m) (H m)).toStabCode.numLogical : ℝ)) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      Tendsto (famN c r) atTop atTop ∧
      ∀ (S : ℕ) {p A β ε : ℝ}, 0 ≤ p → p ≤ pcirc r S → 0 ≤ A → 0 ≤ β → 0 < ε →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ T : ℕ, (T : ℝ) ≤ A * (famN c r m : ℝ) ^ β →
      ∀ (τ : (Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r) →
          Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) → Fin S)
        (decS : ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r) → F2) →
          ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r) → F2) ×
            (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX (H m) (H m)) (gen (H m)) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX (H m) (H m)) (gen (H m)) 5 (decS σ)) →
      ∀ (w : Finset (ExtLoc (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r))
          ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r)) S T) → ℝ),
        IsLocalStochastic w (fun _ => p) →
      ∀ (ad : Finset (ExtLoc (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r))
          ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r)) S T) →
          (ExtLoc (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r))
            ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r)) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalError (hgpHX (H m) (H m)) τ (stab (H m)) decS (restrictTo ω x)
            then w ω * ad ω x else 0) ≤ ε := by
  have hr : 1 ≤ r := by omega
  have hex := fun m => exists_hgp_circuit_memory_threshold (b := famB r m) (A := famA r m)
    hc121 hcr.le (famA_le r m hr)
  choose H hcn hrn hrate hdX hdZ hmem using hex
  refine ⟨H, fun m => ⟨hcn m, hrn m⟩, fun m => ?_, fun m => ⟨hdX m, hdZ m⟩, famN_tendsto hr,
    fun S p A β ε hp0 hp hA hβ hε => ?_⟩
  · -- The rate.
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (hrate m))
    have hsub : famB r m * r - c * famB r m = famB r m * (r - c) := by
      rw [Nat.mul_sub, mul_comm c]
    have hrc : (0 : ℝ) < (r : ℝ) ^ 2 + (c : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      positivity
    rw [hsub]
    unfold famN
    push_cast [Nat.cast_sub hcr.le]
    field_simp
  · -- The failure probability.
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((tendsto_fam_bound (c := c) (β := β) hr hA)
      (Iic_mem_nhds hε))
    refine ⟨m₀, fun m hm T hT τ decS hdecS w hw ad had0 had1 => ?_⟩
    have hb := hmem m S (m + 1) T (by omega) (famA_add_one r m).ge τ decS hdecS w p hw hp0 hp ad
      had0 had1
    refine hb.trans (le_trans ?_ (hm₀ m hm))
    -- Bound the constant.
    set N : ℝ := (famN c r m : ℝ)
    have hN1 : (1 : ℝ) ≤ N := by
      have := famN_pos (c := c) hr m
      simp only [N]
      exact_mod_cast this
    have hN0 : (0 : ℝ) < N := by linarith
    have hT1 : (T : ℝ) + 1 ≤ (A + 1) * N ^ β := by
      have hNβ : (1 : ℝ) ≤ N ^ β := Real.one_le_rpow hN1 hβ
      -- `hb`, `hm₀` and `hp` involve `pcirc`, which `nlinarith` would unfold.
      clear hb hm₀ hp
      nlinarith
    have hC : 2 * (Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) ⊕
        ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) ≤ 4 * N := card_noise_div_le c hr m
    have hh : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
    calc ((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin (famB r m))
            (Fin (famB r m) × Fin r) ⊕ ((Fin c × Fin (famB r m)) × (Fin (famB r m) × Fin r))) : ℝ) /
            (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ (m + 1))
        ≤ ((A + 1) * N ^ β) * (4 * N * (1 / 2) ^ (m + 1)) :=
          mul_le_mul hT1 (mul_le_mul_of_nonneg_right hC hh) (by positivity) (by positivity)
      _ = 4 * (A + 1) * N ^ (β + 1) * (1 / 2) ^ (m + 1) := by
          rw [Real.rpow_add_one hN0.ne']
          ring

end HGPSSF
