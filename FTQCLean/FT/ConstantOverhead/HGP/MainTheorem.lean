/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Asymptotic
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Teleport
import FTQCLean.FT.ConstantOverhead.SingleShot.LogicalReadout

/-!
# Constant-overhead fault tolerance with hypergraph-product codes: the main statement

This file collects the constant-overhead chain of the `FTQCLean.FT.HGPSingleShot*` files into
one statement, in the form of Gottesman's theorem on fault-tolerant quantum computation with
constant overhead, instantiated with the quantum expander codes of Fawzi, Grospellier and
Leverrier.

* **Codes.** For `121 ≤ c < r` there are Gallager codes `H m` (row weight `r`, column weight
  `c`) whose hypergraph products `hgp (H m) (H m)` (Tillich–Zémor; the expander decoder of
  Leverrier–Tillich–Zémor) have at least `famK c r m` logical qubits, a constant fraction
  `(r - c)² / (r² + c²)` of their `famN c r m` data qubits, and `X` and `Z` distances greater than
  `famA r m`, which grows linearly in the block index `m`.
* **Architecture.** `W` logical qubits are stored in `B` blocks of one such code, with
  `W ≤ B k_m`. All qubits, data and syndrome ancillas of both check types, number at most
  `(1 + η) (r + c)² / (r - c)² · W`: the overhead is a constant independent of `W`. One block
  holds `O((log W)²)` qubits.
* **Fault tolerance.** Below the threshold `p_comp(r, 2, 2, S, s, K')`, which is positive, every
  circuit of polynomially many rounds whose gate steps are layers of transversal CNOTs and resets
  (the steps of gate teleportation), with single-shot syndrome extraction and noisy transversal
  measurements, fails with probability at most `ε` (`TeleMeasBound`).
* **Read-out.** A measurement that is not a `CircNoisyMeasError` has every logical outcome
  correct, so `TeleMeasBound` bounds the probability of a wrong logical read-out.

## Main statements

* `SingleShotCSS.hgp_constant_overhead_main`: the capstone theorem.
* `SingleShotCSS.pcompGate_two_two_pos`: the threshold is positive, so the statement is not
  vacuous.
* `SingleShotCSS.hgp_logical_readout_of_not_measError`: no measurement error gives correct
  logical read-out.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`;
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1;
* A. Leverrier, J.-P. Tillich, G. Zémor, *Quantum expander codes*, arXiv:1504.00822;
* R. G. Gallager, *Low-Density Parity-Check Codes*, MIT Press (1963).
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCSS

/-- **The threshold is positive.** For check weight `r ≥ 1` and composite-fault multiplicity
`K' ≥ 1`, the composite threshold `p_comp(r, 2, 2, S, s, K')` for gates of row and column degree
`2` is positive, for every schedule depth `S` and every composite-fault size `s`. -/
theorem pcompGate_two_two_pos {r : ℕ} (hr : 1 ≤ r) (S s : ℕ) {K' : ℕ} (hK' : 1 ≤ K') :
    0 < pcompGate r 2 2 S s K' :=
  pcompGate_pos hr (by norm_num) S s hK'

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Constant-overhead fault-tolerant quantum computation with any family of single-shot
hypergraph-product codes** (Gottesman, arXiv:1310.2984, Theorem 1, in the form of
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1).

Let `F` be a `SingleShotCSSFamily` with degree bound `D`, rate `R > 0` and overhead constant `Ω`.
The threshold `p_comp = p_comp(D, 2, 2, S, s, K')` is positive whenever `K' ≥ 1`. Fix a schedule
depth `S`, a structure of composite faults (every elementary fault affects at most `s ≥ 1`
locations and every location is affected by at most `K' ≥ 1` faults), a local stochastic fault
rate `0 ≤ p ≤ p_comp`, a polynomial `A W^β` with `A ≥ 0` and an overhead slack `η > 0`. Then
there is a constant `K₀`, which does not depend on the target failure probability `ε`, such that
for every `ε > 0` there is `W₀` such that every number `W ≥ W₀` of logical qubits can be stored in
`B` blocks of one member `hgp (H m) (H m)` with

* `W ≤ B k_m` (the blocks hold all `W` logical qubits);
* at most `(1 + η) / R · W` data qubits;
* at most `(1 + η) Ω W` qubits in all, data qubits and the syndrome ancillas of both check
  types: the space overhead is a constant independent of `W`;
* at most `K₀ (⌊log₂ W⌋ + 1)²` data qubits per block;

and for every number of rounds `T ≤ A W^β`, every circuit on these blocks whose gate steps are
layers of transversal CNOTs and resets of blocks, with single-shot decoding of the syndrome in
every round and noisy transversal measurements decoded by the single-shot decoder, fails with
probability at most `ε` (`TeleMeasBound`). When no measurement error occurs, every logical
read-out is correct (`SingleShotCSS.hgp_logical_readout_of_not_measError`, for any code). -/
theorem constant_overhead_main (F : SingleShotCSSFamily κ ι D R) :
    (∀ S s K' : ℕ, 1 ≤ K' → 0 < pcompGate D 2 2 S s K') ∧
    ∀ (S s K' : ℕ) {p A β η : ℝ}, 1 ≤ s → 1 ≤ K' → 0 ≤ p → p ≤ pcompGate D 2 2 S s K' →
      0 ≤ A → 0 < η →
    ∃ K₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
      W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
      ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ (1 + η) / R * W ∧
      ((B * (Fintype.card (Qb (κ m) (ι m)) + Fintype.card (κ m × ι m) +
          Fintype.card (ι m × κ m)) : ℕ) : ℝ) ≤ (1 + η) * F.overhead * W ∧
      Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
      ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → TeleMeasBound (F.H m) S T B s K' p ε :=
  ⟨fun S s _ hK' => pcompGate_two_two_pos F.one_le_deg S s hK',
    fun S s K' _ _ β _ hs hK hp0 hp hA hη =>
      have ⟨K₀, _, _, h⟩ := F.polylog_blocks_teleport (β := β) S s K' hs hK hp0 hp hA hη
      ⟨K₀, exists_threshold_of_scale h⟩⟩

end SingleShotCSSFamily

namespace SingleShotCSS

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Constant-overhead fault-tolerant quantum computation with quantum expander codes.**

Let `121 ≤ c < r`. There is a family of Gallager parity-check matrices `H m`, every row of
weight `r` and every column of weight `c`, such that the hypergraph product codes
`hgp (H m) (H m)` have at least `k_m = famK c r m` logical qubits and `X` and `Z` distances
greater than `famA r m`, and such that the following holds.

The threshold `p_comp = p_comp(r, 2, 2, S, s, K')` is positive whenever `K' ≥ 1`. Fix a schedule
depth `S` (syndrome-extraction rounds are scheduled in `S` time steps), a structure of composite
faults (every elementary fault affects at most `s ≥ 1` locations and every location is affected
by at most `K' ≥ 1` faults), a local stochastic fault rate `0 ≤ p ≤ p_comp`, a polynomial
`A W^β` with `A, β ≥ 0` and an overhead slack `η > 0`. Then there is a constant `K₀`, which does
not depend on the target failure probability `ε`, such that for every `ε > 0` there is `W₀` such
that every number `W ≥ W₀` of logical qubits can be stored in `B` blocks of one code
`hgp (H m) (H m)` with

* `W ≤ B k_m` (the blocks hold all `W` logical qubits);
* at most `(1 + η) (r² + c²) / (r - c)² · W` data qubits;
* at most `(1 + η) (r + c)² / (r - c)² · W` qubits in all, data qubits and the syndrome ancillas
  of both check types: the space overhead is a constant independent of `W`;
* at most `K₀ (⌊log₂ W⌋ + 1)²` data qubits per block;

and for every number of rounds `T ≤ A W^β`, every circuit on these blocks whose gate steps are
layers of transversal CNOTs and resets of blocks (the steps of gate teleportation), with
single-shot decoding of the syndrome in every round and noisy transversal measurements decoded
by the single-shot decoder, fails with probability at most `ε` (`TeleMeasBound`): neither a
logical error in either sector nor a wrong measured outcome occurs, except with probability
at most `ε`. -/
theorem hgp_constant_overhead_main {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      (∀ S s K' : ℕ, 1 ≤ K' → 0 < pcompGate r 2 2 S s K') ∧
      ∀ (S s K' : ℕ) {p A β η : ℝ}, 1 ≤ s → 1 ≤ K' → 0 ≤ p → p ≤ pcompGate r 2 2 S s K' →
        0 ≤ A → 0 ≤ β → 0 < η →
      ∃ K₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        ((B * (Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
            Fintype.card (KZ c (famB r m) r)) : ℕ) : ℝ) ≤
          (1 + η) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W ∧
        famN c r m ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → TeleMeasBound (H m) S T B s K' p ε := by
  obtain ⟨H, hdeg, hk, hd, hu⟩ := exists_gallager_ss hc121 hcr
  obtain ⟨hpos, hmain⟩ :=
    (gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2) hu).constant_overhead_main
  refine ⟨H, hdeg, hk, hd, hpos, fun S s K' p A β η hs hK hp0 hp hA _ hη => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hmain S s K' (β := β) hs hK hp0 hp hA hη
  refine ⟨K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, hW⟩ := hK₀ ε hε
  exact ⟨W₀, fun W hW' => (hW W hW').imp fun m => Exists.imp fun B h =>
    ⟨h.1, gallager_data_le h.2.1, gallager_total_le h.2.2.1, gallager_block_le h.2.2.2.1,
      h.2.2.2.2⟩⟩

/-- **No measurement error gives correct logical read-out.** In the circuits of
`hgp_constant_overhead_main`, if the transversal measurement of block `m.2` after `m.1` rounds
is not a `CircNoisyMeasError` (the event whose probability `TeleMeasBound` bounds), then for
every codeword `c` of `hgp H H` and every logical operator `ℓ` orthogonal to the stabilizers,
the decoded read-out (the ideal outcome `c` plus the frame-corrected data error plus the
read-out flips, corrected by the decoder `decS₁`) has logical outcome `ℓ ⬝ᵥ c`. This is
`SingleShotBlocks.logical_readout_eq` for the code `hgp H H`, for any `H : Matrix κ ι F2`. -/
theorem hgp_logical_readout_of_not_measError {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {B S T : ℕ} {H : Matrix κ ι F2}
    {τ : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {L : ℕ → (Fin B × Qb κ ι → F2) → Fin B × Qb κ ι → F2}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)} {m : Fin (T + 1) × Fin B}
    {x : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2}
    {y : RLoc (Fin B) (Qb κ ι) T → F2}
    (h : ¬ CircNoisyMeasError (hgpHX H H) τ L (stab H) decS decS₁ m x y)
    {cw : Qb κ ι → F2} (hc : hgpHX H H *ᵥ cw = 0) {ℓ : Qb κ ι → F2}
    (hℓ : ∀ v ∈ stab H, ℓ ⬝ᵥ v = 0) :
    ℓ ⬝ᵥ (cw + (blk (dataG L x m.1 + frameG (bdiag (hgpHX H H)) τ L decS x m.1) m.2 +
        fun q => y (m.1, (m.2, q))) +
      (decS₁ (hgpHX H H *ᵥ (cw + (blk (dataG L x m.1 +
        frameG (bdiag (hgpHX H H)) τ L decS x m.1) m.2 +
        fun q => y (m.1, (m.2, q)))))).2) = ℓ ⬝ᵥ cw :=
  logical_readout_eq (hgpHX H H) (stab H) hc decS₁ hℓ (not_not.1 h)

end SingleShotCSS
