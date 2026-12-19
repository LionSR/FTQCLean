/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.TwoReal

/-!
# The outcome distribution of the compiled circuit with two codes is that of `FT(C)`

For a realization of the compiled circuit `WSpec.ft` with block-local faults and coherently
ideal locations (Gottesman, Section 15.3.1), the realization `WSpec.simRealW` of the noisy
`FT(C)` passes through the same states, grouped by block, and has the same outcome
distribution: decoding the final state and reading the logical wires is reading the wires of
the next level and decoding every block classically (`WCode.reads`).

## Main statements

* `FTIx.start_last`.
* `WSpec.initState_simPW`, `WSpec.ftState_simRealW`.
* `WSpec.sum_fDec_codeE_conj_apply`: the logical readout of a decoded state.
* `WSpec.out_simRealW`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.5, 10.6, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-- The locations of the compiled circuit for all locations of the circuit are all of them. -/
theorem FTIx.start_last {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (blk : Fin (n + 2) → Finset B) (N M : ℕ) :
    FTIx.start blk N M (n + 2) = FTIx.n1 blk N M + 2 := by
  rw [← FTIx.total_eq blk N M, FTIx.total, FTIx.start, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [FTIx.lenN, v.isLt]

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : WCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ft G Wc hG hdom).circuit.CohLocalRealization (Ws.ft G Wc hG hdom).supp Eb F')
  {t : ℕ}

-- SKEL unit=g15.mt_out size=L route=as initState_simPG: fDec of envExt codes, entrywise by grp
/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**,
grouped by block: the encoded input with trivial syndromes, the environments as in the
realization. -/
theorem initState_simPW (e : W × X → Eb) (t : ℕ) :
    (simPW r e t).initState =
      r.toCohRealization.toShadow.initState.submatrix (CompiledEC.grp W X Eb).symm
        (CompiledEC.grp W X Eb).symm := by
  sorry

-- SKEL unit=g15.mt_out size=L route=as ftState_simRealG: induction on v, chan_listK, app_chain_add
/-- **The state of `FT(C)` after the first `v` locations of the circuit is the state of the
compiled circuit after its locations for them**, grouped by block. -/
theorem ftState_simRealW (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) :
    ∀ v ≤ n + 2, (simRealW r hC e).ftState v =
      (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm := by
  sorry

variable (Ws Wc) in
/-- **The decoder of the blocks with environments** is the decoder of the blocks without
environments times the identity on the environments of all blocks. -/
theorem fDec_codeE (e : W × X → Eb) :
    BlockCode.fDec (Wc.codeE Ws.bit e) =
      (BlockCode.fDec (Ws.codes Wc) ⊗ₖ (1 : Matrix (W → X → Eb) (W → X → Eb) ℂ)).submatrix
        (EnvCode.eD W (X → Eb) F2 Rb) (EnvCode.eP W (X → F2) (X → Eb)) := by
  ext ⟨x, q⟩ f
  change ∏ w, ((Wc.code (Ws.bit w)).D ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ))
    ((x w, (q w).1), (q w).2) (f w) = _
  simp only [submatrix_apply, kroneckerMap_apply, EnvCode.one_apply_pi, Finset.prod_mul_distrib]
  rfl

variable (Ws Wc) in
/-- A basis state of the blocks with a nonzero entry of the decoder at the logical basis state
`x` reads `x`: every block decodes classically to its logical bit. -/
theorem rd_eq_of_fDec_codeE_ne_zero (e : W × X → Eb) {x : W → F2} {q : W → Rb × (X → Eb)}
    {y : W → (X → F2) × (X → Eb)} (h : BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y ≠ 0) :
    (fun w => Wc.rd (Ws.bit w) (y w).1) = x := by
  funext w
  have hw : (Wc.code (Ws.bit w)).D (x w, (q w).1) (y w).1 *
      (1 : Matrix (X → Eb) (X → Eb) ℂ) (q w).2 (y w).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.1 h w (mem_univ w)
  exact Wc.reads _ _ _ _ (left_ne_zero_of_mul hw)

variable (Ws Wc) in
/-- **The decoder against itself at one logical basis state**: summed over the syndromes and
environments, the entries of the decoder at `x` pair two basis states to `1` if they are equal
and read `x`, and to `0` otherwise. -/
theorem sum_fDec_codeE_mul_star (e : W × X → Eb) (x : W → F2)
    (y y' : W → (X → F2) × (X → Eb)) :
    ∑ q, BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y *
        star (BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y') =
      if (fun w => Wc.rd (Ws.bit w) (y w).1) = x ∧ y = y' then 1 else 0 := by
  by_cases hx : (fun w => Wc.rd (Ws.bit w) (y w).1) = x
  · have h := congrFun (congrFun (BlockCode.fDec_isometry (Wc.codeE Ws.bit e)) y') y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x] at h
    · simp only [conjTranspose_apply, Matrix.one_apply] at h
      simp only [hx, true_and]
      refine (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (h.trans ?_)
      by_cases hy : y = y'
      · simp [hy]
      · simp [hy, Ne.symm hy]
    · intro x'' _ hne
      refine Finset.sum_eq_zero fun q _ => ?_
      have h0 : BlockCode.fDec (Wc.codeE Ws.bit e) (x'', q) y = 0 := by
        by_contra h0
        exact hne ((rd_eq_of_fDec_codeE_ne_zero Ws Wc e h0).symm.trans hx)
      rw [h0, mul_zero]
    · simp
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y = 0 := by
      by_contra h0
      exact hx (rd_eq_of_fDec_codeE_ne_zero Ws Wc e h0)
    rw [h0, zero_mul]

variable (Ws Wc) in
/-- **The logical readout of a decoded state**: the diagonal of a decoded operator at the
logical basis state `x`, summed over the syndromes and environments, is the diagonal of the
operator summed over the basis states whose blocks decode classically to `x`. -/
theorem sum_fDec_codeE_conj_apply (e : W × X → Eb)
    (N : Matrix (W → (X → F2) × (X → Eb)) (W → (X → F2) × (X → Eb)) ℂ) (x : W → F2) :
    ∑ q, (BlockCode.fDec (Wc.codeE Ws.bit e) * N * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ)
        (x, q) (x, q) =
      ∑ y with (fun w => Wc.rd (Ws.bit w) (y w).1) = x, N y y := by
  have h1 : ∀ q, (BlockCode.fDec (Wc.codeE Ws.bit e) * N *
      (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q) (x, q) =
      ∑ y, ∑ y', BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y *
        star (BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y') * N y y' := by
    intro q
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  calc ∑ q, (BlockCode.fDec (Wc.codeE Ws.bit e) * N * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ)
        (x, q) (x, q)
      = ∑ y, ∑ y', (∑ q, BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y *
          star (BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y')) * N y y' := by
        simp only [h1, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, if (fun w => Wc.rd (Ws.bit w) (y w).1) = x then N y y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [sum_fDec_codeE_mul_star, ite_mul, one_mul, zero_mul]
        by_cases hy : (fun w => Wc.rd (Ws.bit w) (y w).1) = x
        · simp [hy]
        · simp [hy]
    _ = _ := (Finset.sum_filter _ _).symm

-- SKEL unit=g15.mt_out size=M route=as out_simRealG: ftState at n + 2, start_last, the readout sum
/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**:
decoding the final state of `FT(C)` and reading out the logical wires is reading out the wires
of the next level and decoding every block classically. -/
theorem out_simRealW [DecidableEq Out] (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) :
    (simRealW r hC e).out = r.toCohRealization.out := by
  sorry

end WSpec

end HilbertMB
