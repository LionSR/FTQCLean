/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCSSCircuitGates
import FTQCLean.FT.HGPSingleShotOverhead

/-!
# Constant-overhead transversal CNOT circuits with single-shot decoding

The blocks of the code family of `FTQCLean.FT.HGPSingleShotFamily` have a constant ratio of data
qubits to logical qubits: block `m` has `N_m` data qubits and at least `k_m` logical qubits, with
`N_m (r - c)² = k_m (r² + c²)` (`SingleShotCSS.famN_mul`). This file runs circuits of transversal
CNOTs on `B` such blocks under circuit noise
(`SingleShotCSS.exists_hgp_css_circuit_blocks_gates_threshold`). Both the number of blocks and the
number of rounds may grow polynomially in the block size. Below threshold the failure probability
then tends to zero along the family.

## Main statements

* `SingleShotCSS.GatesBound`: every circuit with block-linear gates on `B` blocks of `hgp H H`
  fails with probability at most `ε`.
* `SingleShotCSS.exists_css_constant_overhead_gates`: for fixed gate degrees `a, d`, schedule
  depth `S`, composite-fault structure `(s, K')` and rate
  `p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))`, and for every polynomial
  `A N^β` and `ε > 0`, all large blocks `m` satisfy `GatesBound` for every number of blocks
  `B ≤ A N_m^β` and of rounds `T ≤ A N_m^β`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCSS

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Every circuit with block-linear gates on `B` blocks of `hgp H H` fails with probability at
most `ε`.** Here "every circuit" means: every sequence of gates `Ms s` with at most `a` nonzero
entries per row and `d` per column, every pair of extraction schedules of depth `S`, every stopped
small-set-flip decoder of the blocks, every physical circuit with locations `Λ` (at most `s`
elementary locations per physical location, at most `K'` physical locations per elementary
location), every local stochastic law of rate `p` of the faulty locations, and every joint
adversary. Failure means a logical error in either sector after `T` rounds with gates and a final
perfect round. -/
def GatesBound {c b r : ℕ} (H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2)
    (S T B a d s K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (Ms : ℕ → Matrix (Fin B) (Fin B) F2), (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
    (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
  ∀ (τX : BX (Fin B) c b r → BQ (Fin B) c b r → Fin S)
    (τZ : BZ (Fin B) c b r → BQ (Fin B) c b r → Fin S)
    (decS : (BX (Fin B) c b r → F2) → (BX (Fin B) c b r → F2) × (BQ (Fin B) c b r → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (BQ (Fin B) c b r) (BX (Fin B) c b r) S T))
    (effZ : Λ → Finset (ExtLoc (BQ (Fin B) c b r) (BZ (Fin B) c b r) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (w : Finset Λ → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (ad : Finset Λ → (ExtLoc (BQ (Fin B) c b r) (BX (Fin B) c b r) S T → F2) ×
      (ExtLoc (BQ (Fin B) c b r) (BZ (Fin B) c b r) S T → F2) → ℝ),
    (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
    ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
          (bstab (stab H)) decS (restrictTo (ω.biUnion effX) x.1) ∨
        CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl (Fin B)) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl (Fin B)) (hgpSwapEquiv _ _ _ _)) decS)
          (restrictTo (ω.biUnion effZ) x.2)
        then w ω * ad ω x else 0) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Constant-overhead transversal CNOT circuits with single-shot decoding under circuit noise**
(Fawzi–Grospellier–Leverrier, Theorem 1). Let `121 ≤ c < r`. There are Gallager codes `H m` whose
hypergraph products have `N_m` data qubits and at least `k_m` logical qubits, with
`N_m (r - c)² = k_m (r² + c²)`, and both distances greater than `A_m`, such that the following
holds. Fix gate degrees `a, d ≥ 1`, a schedule depth `S`, a composite-fault structure `(s, K')`, a
rate `0 ≤ p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))`, a polynomial `A N^β` and
a target `ε > 0`. Then for all large `m`, every number of blocks `B ≤ A N_m^β` and every number of
rounds `T ≤ A N_m^β`, every circuit with block-linear gates on `B` blocks of `hgp (H m) (H m)`
fails with probability at most `ε` (`GatesBound`). -/
theorem exists_css_constant_overhead_gates {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (famN c r m : ℝ) * ((r : ℝ) - c) ^ 2 = (famK c r m : ℝ) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' a d : ℕ) {p A β ε : ℝ}, 1 ≤ s → 1 ≤ K' → 1 ≤ a → 1 ≤ d → 0 ≤ p →
        p ≤ pcompGate r a d S s K' → p ≤ pcompGate r d a S s K' → 0 ≤ A → 0 ≤ β → 0 < ε →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ B T : ℕ, (B : ℝ) ≤ A * (famN c r m : ℝ) ^ β →
        (T : ℝ) ≤ A * (famN c r m : ℝ) ^ β → GatesBound (H m) S T B a d s K' p ε := by
  have hr : 1 ≤ r := by omega
  have hex := fun m => exists_hgp_css_circuit_blocks_gates_threshold (b := famB r m)
    (A := famA r m) hc121 hcr.le (famA_le r m hr)
  choose H hcn hrn hrate hdX hdZ hmem using hex
  have hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical := fun m => by
    refine le_trans (le_of_eq ?_) (hrate m)
    unfold famK
    rw [Nat.mul_sub, mul_comm c]
  refine ⟨H, fun m => ⟨hcn m, hrn m⟩, hk, fun m => famN_mul c r m hcr.le,
    fun m => ⟨hdX m, hdZ m⟩, fun S s K' a d p A β ε hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ hε => ?_⟩
  -- The failure bound along the family.
  have hA' : (0 : ℝ) ≤ A * (A + 2) := by positivity
  have hlim := (tendsto_fam_bound (c := c) (β := 2 * β) hr hA').const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hlim (Iic_mem_nhds hε))
  refine ⟨m₀, fun m hm B T hB hT => ?_⟩
  intro Ms hrowM hcolM τX τZ decS hdecS Λ _ _ effX effZ hsX hsZ hKX hKZ w hw ad had0 had1
  refine (hmem m S (m + 1) T s K' (by omega) (famA_add_one r m).ge hs1 hK1 (Fin B) Ms a d ha1 hd1
    hrowM hcolM τX τZ decS hdecS Λ effX effZ hsX hsZ hKX hKZ w p hw hp0 hpX hpZ ad had0
    had1).trans ?_
  -- Bound the constant.
  set N : ℝ := (famN c r m : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by
    have := famN_pos (c := c) hr m
    simp only [N]
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by linarith
  have hNβ : (1 : ℝ) ≤ N ^ β := Real.one_le_rpow hN1 hβ
  have hT1 : (T : ℝ) + 1 ≤ (A + 1) * N ^ β := by nlinarith
  have hB1 : (B : ℝ) ≤ (A + 1) * N ^ β := by nlinarith
  have hcard : (Fintype.card (BQ (Fin B) c (famB r m) r ⊕ BX (Fin B) c (famB r m) r) : ℝ) ≤
      B * (2 * N) := by
    have h := card_noise c (famB r m) r
    rw [Fintype.card_sum] at h
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← mul_add, h]
    simp only [N, famN]
    push_cast
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have : ((famB r m : ℝ) * r) ^ 2 + ((c : ℝ) * famB r m) ^ 2 + (c * famB r m) * (famB r m * r)
        ≤ 2 * (((famB r m : ℝ) * r) ^ 2 + ((c : ℝ) * famB r m) ^ 2) := by
      nlinarith [sq_nonneg ((famB r m : ℝ) * r - c * famB r m)]
    exact mul_le_mul_of_nonneg_left this hB0
  have hdeg : (1 : ℝ) ≤ Real.exp 1 * (degG r : ℝ) := by
    have h1 : (1 : ℝ) ≤ degG r := by exact_mod_cast degG_pos hr
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hC : 2 * (Fintype.card (BQ (Fin B) c (famB r m) r ⊕ BX (Fin B) c (famB r m) r) : ℝ) /
      (Real.exp 1 * (degG r : ℝ)) ≤ (A + 1) * N ^ β * (4 * N) := by
    refine (div_le_self (by positivity) hdeg).trans ?_
    calc 2 * (Fintype.card (BQ (Fin B) c (famB r m) r ⊕ BX (Fin B) c (famB r m) r) : ℝ)
        ≤ 2 * (B * (2 * N)) := by linarith
      _ = B * (4 * N) := by ring
      _ ≤ (A + 1) * N ^ β * (4 * N) := by gcongr
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
  calc 2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ (Fin B) c (famB r m) r ⊕
          BX (Fin B) c (famB r m) r) : ℝ) / (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ (m + 1)))
      ≤ 2 * (((A + 1) * N ^ β) * ((A + 1) * N ^ β * (4 * N) * (1 / 2) ^ (m + 1))) := by
        gcongr
    _ = 2 * (4 * (A * (A + 2) + 1) * N ^ (2 * β + 1) * (1 / 2) ^ (m + 1)) := by
        rw [Real.rpow_add_one hN0.ne', show (2 : ℝ) * β = β + β by ring, Real.rpow_add hN0]
        ring
    _ ≤ ε := hm₀ m hm

end SingleShotCSS
