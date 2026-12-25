/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPolylogBlocks

/-!
# Total qubit count and asymptotic form of the polylogarithmic block architecture

`FTQCLean.FT.HGPSingleShotPolylogBlocks` stores `W` logical qubits in `B` blocks of
`hgp (H m) (H m)` with at most `(1 + η) (r² + c²) / (r - c)² · W` data qubits. This file adds
two corollaries.

* **Syndrome ancillas included.** A block of `hgp H H`, with
  `H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2`, has `(b r)² + (c b)²` data qubits and
  `(c b)(b r)` ancillas for each of the two check types, so `b² (r + c)²` qubits in all. Hence
  the total number of qubits, data and ancillas, is at most
  `(1 + η) (r + c)² / (r - c)² · W`.
* **Asymptotic form.** A diagonal argument over `ε = η = 1 / (j + 1)` gives one choice of block
  index `m(W)` and block count `B(W)` for every `W` such that, as `W → ∞`: the blocks
  eventually hold `W` logical qubits; for every `η > 0` the total number of qubits is
  eventually at most `(1 + η) (r + c)² / (r - c)² · W`; the block size is `o(W)`; and for
  every `ε > 0` every circuit of depth `T ≤ A W^β` eventually fails with probability at most
  `ε`.

## Main statements

* `SingleShotCSS.card_total`: the qubits of one block, data and ancillas.
* `SingleShotCSS.tendsto_log_sq_div_atTop`: `(⌊log₂ W⌋ + 1)² / W → 0`.
* `SingleShotCSS.exists_css_polylog_blocks_gates_meas_total`.
* `SingleShotCSS.tendsto_polylog_blocks`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5;
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCSS

/-- A block of `hgp H H` with `H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2` has
`b² (r + c)²` qubits: data qubits and the ancillas of both check types. -/
theorem card_total (c b r : ℕ) :
    Fintype.card (QG c b r) + Fintype.card (KX c b r) + Fintype.card (KZ c b r) =
      b ^ 2 * (r + c) ^ 2 := by
  simp only [QG, KX, KZ, Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The qubits of block `m`, data and ancillas, are `(r + c)² / (r² + c²)` times its data
qubits. -/
theorem card_total_mul (c r m : ℕ) :
    ((Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
        Fintype.card (KZ c (famB r m) r) : ℕ) : ℝ) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) =
      (famN c r m : ℝ) * ((r : ℝ) + c) ^ 2 := by
  rw [card_total]
  unfold famN
  push_cast
  ring

/-- `(⌊log₂ W⌋ + 1)² / W` tends to zero. -/
theorem tendsto_log_sq_div_atTop :
    Tendsto (fun W : ℕ => ((Nat.log 2 W : ℝ) + 1) ^ 2 / W) atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun W => ha.trans_le (by positivity),
    fun a ha => ?_⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).eventually
      (Iio_mem_nhds (half_pos ha)))
  filter_upwards [eventually_ge_atTop (2 ^ L₀)] with W hW
  have hW0 : W ≠ 0 := by have := Nat.one_le_two_pow (n := L₀); omega
  have hLL₀ : L₀ ≤ Nat.log 2 W := Nat.le_log_of_pow_le (by norm_num) hW
  have h2L : (2 : ℝ) ^ Nat.log 2 W ≤ W := by exact_mod_cast Nat.pow_log_le_self 2 hW0
  have h : ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (Nat.log 2 W + 1) < a / 2 :=
    hL₀ (Nat.log 2 W + 1) (by omega)
  push_cast at h
  rw [div_lt_iff₀ (by positivity), pow_succ] at h
  have hW0' : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero hW0
  rw [div_lt_iff₀ hW0']
  calc ((Nat.log 2 W : ℝ) + 1) ^ 2 < a / 2 * (2 ^ Nat.log 2 W * 2) := h
    _ = a * 2 ^ Nat.log 2 W := by ring
    _ ≤ a * W := by gcongr

/-- For every constant `K` and every `δ > 0`, eventually `K (⌊log₂ W⌋ + 1)² ≤ δ W`. -/
theorem eventually_mul_log_sq_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, (K : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ 2 ≤ δ * W := by
  have hK : (0 : ℝ) < K + 1 := by positivity
  filter_upwards [tendsto_log_sq_div_atTop.eventually (Iio_mem_nhds (div_pos hδ hK)),
    eventually_ge_atTop 1] with W hW hW1
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have hW' : ((Nat.log 2 W : ℝ) + 1) ^ 2 / W < δ / (K + 1) := hW
  rw [div_lt_iff₀ hW0, div_mul_eq_mul_div, lt_div_iff₀ hK] at hW'
  have : (0 : ℝ) ≤ ((Nat.log 2 W : ℝ) + 1) ^ 2 := by positivity
  nlinarith

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- The failure bound `GatesMeasBound` is monotone in the target `ε`. -/
theorem GatesMeasBound.mono {c b r : ℕ} {H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2}
    {S T B a d s K' : ℕ} {p ε ε' : ℝ} (h : GatesMeasBound H S T B a d s K' p ε)
    (hε : ε ≤ ε') : GatesMeasBound H S T B a d s K' p ε' := by
  intro Ms h1 h2 Meas τX τZ decS hd decS₁ hd₁ Λ _ _ effX effZ h3 h4 h5 h6 w hw ad h7 h8
  exact (h Ms h1 h2 Meas τX τZ decS hd decS₁ hd₁ Λ effX effZ h3 h4 h5 h6 w hw ad h7 h8).trans hε

/-- Turn `∀ W ≥ W₀, ∃ m B, X W m B` into a choice of `m, B` for every `W`. -/
theorem forall_ge_exists₂ {W₀ : ℕ} {X : ℕ → ℕ → ℕ → Prop} (h : ∀ W ≥ W₀, ∃ m B, X W m B) :
    ∀ W, ∃ m B, W₀ ≤ W → X W m B := by
  intro W
  by_cases hW : W₀ ≤ W
  · obtain ⟨m, B, hX⟩ := h W hW
    exact ⟨m, B, fun _ => hX⟩
  · exact ⟨0, 0, fun h' => absurd h' hW⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture, counting syndrome ancillas.** In the setting of
`exists_css_polylog_blocks_gates_meas`, every large number `W` of logical qubits fits in `B`
blocks of some `hgp (H m) (H m)`, `W ≤ B k_m`, with at most `(1 + η) (r² + c²) / (r - c)² · W`
data qubits and at most `(1 + η) (r + c)² / (r - c)² · W` qubits in all (data qubits and the
ancillas of both check types), at most `K₀ (⌊log₂ W⌋ + 1)²` data qubits per block, and every
circuit with block-linear gates and noisy transversal measurements of depth `T ≤ A W^β` fails
with probability at most `ε` (`GatesMeasBound`). -/
theorem exists_css_polylog_blocks_gates_meas_total {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' a d : ℕ) {p A β ε η : ℝ}, 1 ≤ s → 1 ≤ K' → 1 ≤ a → 1 ≤ d → 0 ≤ p →
        p ≤ pcompGate r a d S s K' → p ≤ pcompGate r d a S s K' → 0 ≤ A → 0 ≤ β → 0 < ε → 0 < η →
      ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        ((B * (Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
            Fintype.card (KZ c (famB r m) r)) : ℕ) : ℝ) ≤
          (1 + η) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W ∧
        famN c r m ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → GatesMeasBound (H m) S T B a d s K' p ε := by
  obtain ⟨H, hH1, hH2, hH3, hmain⟩ := exists_css_polylog_blocks_gates_meas hc121 hcr
  refine ⟨H, hH1, hH2, hH3, fun S s K' a d p A β ε η hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ hε hη =>
    ?_⟩
  obtain ⟨K₀, W₀, hW⟩ := hmain S s K' a d hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ hε hη
  refine ⟨K₀, W₀, fun W hW' => ?_⟩
  obtain ⟨m, B, hk, hN, hpoly, hfail⟩ := hW W hW'
  refine ⟨m, B, hk, hN, ?_, hpoly, hfail⟩
  have hpos : (0 : ℝ) < (r : ℝ) ^ 2 + (c : ℝ) ^ 2 := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [Nat.cast_mul, mul_assoc, card_total_mul]
  rw [Nat.cast_mul] at hN
  calc (B : ℝ) * ((famN c r m : ℝ) * ((r : ℝ) + c) ^ 2)
      = ((B : ℝ) * famN c r m) * ((r : ℝ) + c) ^ 2 := by ring
    _ ≤ ((1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W) *
        ((r : ℝ) + c) ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ = (1 + η) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W *
        ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by ring

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Asymptotic form of Gottesman's block architecture with single-shot decoding.** Let
`121 ≤ c < r`. There are Gallager codes `H m` whose hypergraph products have at least `k_m`
logical qubits and both distances greater than `A_m` such that, for gate degrees `a, d ≥ 1`, a
schedule depth `S`, a composite-fault structure `(s, K')`, a rate
`0 ≤ p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and a polynomial `A W^β`,
there is one choice of a block index `m(W)` and a block count `B(W)` for every number `W` of
logical qubits such that, as `W → ∞`:

* eventually `W ≤ B(W) k_{m(W)}`;
* for every `η > 0`, eventually the data qubits number at most `(1 + η) (r² + c²) / (r - c)² · W`
  and all qubits, data and syndrome ancillas, at most `(1 + η) (r + c)² / (r - c)² · W`;
* the block size is `o(W)`: `famN c r m(W) / W → 0`;
* for every `ε > 0`, eventually every circuit of depth `T ≤ A W^β` with block-linear gates and
  noisy transversal measurements fails with probability at most `ε` (`GatesMeasBound`). -/
theorem tendsto_polylog_blocks {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' a d : ℕ) {p A β : ℝ}, 1 ≤ s → 1 ≤ K' → 1 ≤ a → 1 ≤ d → 0 ≤ p →
        p ≤ pcompGate r a d S s K' → p ≤ pcompGate r d a S s K' → 0 ≤ A → 0 ≤ β →
      ∃ mW Bw : ℕ → ℕ,
        (∀ᶠ W in atTop,
          W ≤ Bw W * (CSSCode.hgp (H (mW W)) (H (mW W))).toStabCode.numLogical) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ W in atTop,
          ((Bw W * famN c r (mW W) : ℕ) : ℝ) ≤
            (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ W in atTop,
          ((Bw W * (Fintype.card (QG c (famB r (mW W)) r) +
              Fintype.card (KX c (famB r (mW W)) r) +
              Fintype.card (KZ c (famB r (mW W)) r)) : ℕ) : ℝ) ≤
            (1 + η) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W) ∧
        Tendsto (fun W : ℕ => (famN c r (mW W) : ℝ) / W) atTop (nhds 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ W : ℕ in atTop, ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β →
          GatesMeasBound (H (mW W)) S T (Bw W) a d s K' p ε := by
  classical
  obtain ⟨H, hH1, hH2, hH3, hmain⟩ := exists_css_polylog_blocks_gates_meas_total hc121 hcr
  refine ⟨H, hH1, hH2, hH3, fun S s K' a d p A β hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ => ?_⟩
  -- Apply the finite statement with `ε = η = 1 / (j + 1)` for every `j`.
  have hj := fun j : ℕ => hmain S s K' a d (ε := 1 / ((j : ℝ) + 1)) (η := 1 / ((j : ℝ) + 1))
    hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ (by positivity) (by positivity)
  choose K₀ W₀ hW using hj
  choose mf Bf hf using fun j => forall_ge_exists₂ (hW j)
  -- `P j W`: the statements for all `i ≤ j` apply at `W`, with block size at most `W / (i + 1)`.
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → ℕ → Prop, P = fun j W => ∀ i ∈ range (j + 1), W₀ i ≤ W ∧
      (K₀ i : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ 2 ≤ 1 / ((i : ℝ) + 1) * W := ⟨_, rfl⟩
  have hPev : ∀ j, ∀ᶠ W in atTop, P j W := fun j => by
    subst hPdef
    exact (eventually_all_finset _).2 fun i _ =>
      (eventually_ge_atTop (W₀ i)).and (eventually_mul_log_sq_le (K₀ i) (by positivity))
  -- The diagonal index `J W`: the largest `j ≤ W` with `P j W`.
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ → ℕ, J = fun W => Nat.findGreatest (fun j => P j W) W :=
    ⟨_, rfl⟩
  have hJev : ∀ j₀, ∀ᶠ W in atTop, j₀ ≤ J W ∧ P (J W) W := fun j₀ =>
    ((hPev j₀).and (eventually_ge_atTop j₀)).mono fun W hW' => by
      subst hJdef
      exact ⟨Nat.le_findGreatest hW'.2 hW'.1,
        Nat.findGreatest_spec (P := fun j => P j W) hW'.2 hW'.1⟩
  have hPJ : ∀ W, P (J W) W → W₀ (J W) ≤ W ∧
      (K₀ (J W) : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ 2 ≤ 1 / ((J W : ℝ) + 1) * W := fun W hP => by
    subst hPdef
    exact hP (J W) (self_mem_range_succ _)
  have hgood := fun W (hP : P (J W) W) => hf (J W) W (hPJ W hP).1
  -- `1 / (J W + 1)` is eventually below any positive constant.
  have hsmall : ∀ x : ℝ, 0 < x → ∀ᶠ W in atTop, P (J W) W ∧ 1 / ((J W : ℝ) + 1) < x :=
    fun x hx => by
      obtain ⟨j₀, hj₀⟩ := exists_nat_one_div_lt hx
      filter_upwards [hJev j₀] with W hW'
      refine ⟨hW'.2, lt_of_le_of_lt ?_ hj₀⟩
      have : (j₀ : ℝ) ≤ J W := by exact_mod_cast hW'.1
      gcongr
  have hC0 : ∀ x : ℝ, 0 ≤ x / ((r : ℝ) - c) ^ 2 → ∀ W : ℕ, 0 ≤ x / ((r : ℝ) - c) ^ 2 * W :=
    fun x hx W => mul_nonneg hx (Nat.cast_nonneg _)
  refine ⟨fun W => mf (J W) W, fun W => Bf (J W) W, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hJev 0).mono fun W hW' => (hgood W hW'.2).1
  · intro η hη
    filter_upwards [hsmall η hη] with W hW'
    refine (hgood W hW'.1).2.1.trans ?_
    have h0 := hC0 ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) (by positivity) W
    have e : ∀ y : ℝ, (1 + y) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W =
        (1 + y) * (((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W) := fun y => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (by linarith only [hW'.2]) h0
  · intro η hη
    filter_upwards [hsmall η hη] with W hW'
    refine (hgood W hW'.1).2.2.1.trans ?_
    have h0 := hC0 (((r : ℝ) + c) ^ 2) (by positivity) W
    have e : ∀ y : ℝ, (1 + y) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W =
        (1 + y) * (((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W) := fun y => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (by linarith only [hW'.2]) h0
  · rw [tendsto_order]
    refine ⟨fun x hx => Eventually.of_forall fun W => hx.trans_le (by positivity),
      fun x hx => ?_⟩
    filter_upwards [hsmall x hx, eventually_ge_atTop 1] with W hW' hW1
    have hN : (famN c r (mf (J W) W) : ℝ) ≤ K₀ (J W) * ((Nat.log 2 W : ℝ) + 1) ^ 2 := by
      exact_mod_cast (hgood W hW'.1).2.2.2.1
    have hK := (hPJ W hW'.1).2
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
    rw [div_lt_iff₀ hW0]
    calc (famN c r (mf (J W) W) : ℝ) ≤ 1 / ((J W : ℝ) + 1) * W := hN.trans hK
      _ < x * W := mul_lt_mul_of_pos_right hW'.2 hW0
  · intro ε hε
    filter_upwards [hsmall ε hε] with W hW' T hT
    exact ((hgood W hW'.1).2.2.2.2 T hT).mono hW'.2.le

end SingleShotCSS
