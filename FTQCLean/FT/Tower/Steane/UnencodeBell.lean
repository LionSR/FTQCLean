/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.UnencodeTower
import FTQCLean.FT.Tower.UnencodeBell

/-!
# The encoded Bell pair of the Steane code in the unencoding tower

The preparation of the encoded Bell pair of the Steane code, `|0̄0̄⟩ + |1̄1̄⟩`, on two blocks of
seven qubits (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449): `|+̄⟩` on the first block
and `|0̄⟩` on the second by the non-fault-tolerant encoders of the Steane gadgets
(`Steane.encPlus`, `Steane.encZero`), then a transversal `CNOT` from the first block to the
second (a logical `CNOT` of the Steane code). It has no measurement.

Its single-qubit `Z` errors propagate to elements of the stabilizer group of the encoded Bell pair
(`CSSCode.bellStab`), a finite check of `14` bit-mask simulations decided by the kernel. So the
hypothesis `h0` of the unencoding tower holds for the `Z` sector and the graph subspace
`graphStab H C_Z id` of the Steane code (`H` the check matrix of the Hamming code, `C_Z` its dual),
and the unencoding tower of the Steane gadgets prepares Bell pairs of the Steane code satisfying
`CircuitMemory.AncillaQuality` and `CircuitMemory.IsPairStab` with only the probabilistic
hypotheses left (`Steane.steaneBell_ancillaQuality_lev`).

## Main definitions

* `FTQCLean.Tower.Steane.bellOps`, `FTQCLean.Tower.Steane.bellFrag`,
  `FTQCLean.Tower.Steane.steaneBell`: the preparation of the encoded Bell pair, with the two
  blocks as designated outputs.

## Main statements

* `FTQCLean.Tower.Steane.steaneBell_mem_bellStab`: every single-qubit `Z` error at the input
  propagates to the stabilizer group of the encoded Bell pair.
* `FTQCLean.Tower.Steane.steaneBell_h0`: the hypothesis at level `0` for the graph subspace of
  the identity correction.
* `FTQCLean.Tower.Steane.steaneBell_wellFormed`, `FTQCLean.Tower.Steane.steaneBell_out_mem`,
  `FTQCLean.Tower.Steane.bellFrag_not_isMeas`: the circuit hypotheses of the tower.
* `FTQCLean.Tower.Steane.steaneBell_ancillaQuality_lev`: the encoded Bell pair of the Steane code
  prepared and unencoded in the Steane tower satisfies `AncillaQuality` and `IsPairStab`.

**Scope restriction (Steane outer code):** the outer code of this instance is the Steane code;
the hypergraph product codes of the constant-overhead chain need an encoding circuit of the
hypergraph product code in the types of the tower, which is not constructed
(`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset PauliFrame Matrix CircuitMemory

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The preparation -/

/-- The numbering of the qubits of two blocks: the first block, then the second. -/
def numBell : Num (Fin 7 ⊕ Fin 7) where
  ι q := match q with
    | .inl b => b.val
    | .inr b => 7 + b.val
  dq n := if h : n < 7 then .inl ⟨n, h⟩ else .inr ⟨(n - 7) % 7, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := by
    rcases q with b | b
    · simp [b.isLt]
    · simp [Nat.mod_eq_of_lt b.isLt]

/-- **The preparation of the encoded Bell pair of the Steane code** (39 instructions): `|+̄⟩` on
the first block, `|0̄⟩` on the second, and a transversal `CNOT` from the first to the second. -/
def bellOps : List RawOp := encPlus 0 ++ encZero 7 ++ transv 0 7

theorem valid_bellOps : ∀ o ∈ bellOps, numBell.Valid o := by
  have : bellOps.all (fun o => decide (numBell.Valid o)) = true := by decide +kernel
  simpa using this

/-- The fragment of the preparation of the encoded Bell pair. -/
def bellFrag : Frag (Fin 7 ⊕ Fin 7) := numBell.frag bellOps valid_bellOps

/-- **The encoded Bell pair of the Steane code as a circuit with designated outputs**: the
fragment `bellFrag`, with both blocks as outputs. -/
def steaneBell : OutCirc Unit (Fin 7 ⊕ Fin 7) where
  circ := { Q := Fin 7 ⊕ Fin 7, frag := bellFrag, post := fun _ => () }
  out := Function.Embedding.refl _

/-! ### The circuit hypotheses of the tower -/

theorem bellFrag_qubitWF (q : Fin 7 ⊕ Fin 7) : bellFrag.QubitWF q := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; revert q; decide +kernel

/-- **The preparation is well formed.** -/
theorem steaneBell_wellFormed : steaneBell.circ.frag.WellFormed :=
  (Frag.wellFormed_iff bellFrag).2 bellFrag_qubitWF

/-- The preparation has no measurement. -/
theorem bellFrag_not_isMeas : ∀ l, ¬ (bellFrag.op l).kind.IsMeas := by
  decide +kernel

/-- Every output qubit is acted on. -/
theorem steaneBell_out_mem : ∀ o, ∃ L, steaneBell.out o ∈ (steaneBell.circ.frag.op L).support :=
  by decide +kernel

theorem steaneBell_not_isMeas :
    ∀ o L, steaneBell.out o ∈ (steaneBell.circ.frag.op L).support →
      ¬ (steaneBell.circ.frag.op L).kind.IsMeas :=
  fun _ L _ => bellFrag_not_isMeas L

/-! ### The single-qubit `Z` errors -/

theorem zAt_eq_numBell : ∀ q : Fin 7 ⊕ Fin 7,
    (zAt q : Symp (Fin 7 ⊕ Fin 7) F2) = numBell.dec (0, 2 ^ numBell.ι q) := by
  decide +kernel

/-- **The check of the single-qubit `Z` errors**, on the bit-mask simulation: the final error of
`Z_q` has its two blocks, in each part, in the normalizer of the Steane code (class `0` modulo
`8`) and with sum in the stabilizer (class `0`). -/
theorem bell_check : ∀ q : Fin 7 ⊕ Fin 7,
    (fun m : ℕ × ℕ =>
      cls (fstBlock (Symp.z (numBell.dec m))) % 8 = 0 ∧
      cls (sndBlock (Symp.z (numBell.dec m)) + fstBlock (Symp.z (numBell.dec m))) = 0 ∧
      cls (fstBlock (Symp.x (numBell.dec m))) % 8 = 0 ∧
      cls (sndBlock (Symp.x (numBell.dec m)) + fstBlock (Symp.x (numBell.dec m))) = 0)
      (run (pairs bellOps fun _ => (0, 0)) (0, 2 ^ numBell.ι q)).1 := by
  decide +kernel

theorem comap_steaneBell_out (w : Symp (Fin 7 ⊕ Fin 7) F2) :
    Symp.comap steaneBell.out w = w := by
  funext i
  rcases i with q | q <;> rfl

theorem mem_bellStab_steane_iff (e : Symp (Fin 7 ⊕ Fin 7) F2) :
    e ∈ Steane713.css.bellStab ↔
      cls (fstBlock (Symp.z e)) % 8 = 0 ∧ cls (sndBlock (Symp.z e) + fstBlock (Symp.z e)) = 0 ∧
      cls (fstBlock (Symp.x e)) % 8 = 0 ∧
      cls (sndBlock (Symp.x e) + fstBlock (Symp.x e)) = 0 := by
  simp only [CSSCode.mem_bellStab, Steane713.css, CSSCode.ofWeaklySelfDual_C_X,
    CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual, mem_H4_iff, mem_C3_iff]

/-- **Every single-qubit `Z` error at the input of the preparation propagates to the stabilizer
group of the encoded Bell pair** (Gottesman `1310.2984v3`, Section 6, lines 441–449). -/
theorem steaneBell_mem_bellStab (q : Fin 7 ⊕ Fin 7) :
    Symp.comap steaneBell.out (steaneBell.circ.frag.outFrame (zAt q) 0) ∈
      Steane713.css.bellStab := by
  have h0 : ∀ i : Fin bellOps.length, (0 : bellFrag.Loc → Symp (Fin 7 ⊕ Fin 7) F2) i =
      numBell.dec ((fun _ => ((0 : ℕ), (0 : ℕ))) i.val) := fun _ => numBell.dec_zero.symm
  have hf : bellFrag.outFrame (zAt q) 0 =
      numBell.dec (run (pairs bellOps fun _ => (0, 0)) (0, 2 ^ numBell.ι q)).1 := by
    rw [zAt_eq_numBell q]
    exact numBell.outFrame_frag bellOps valid_bellOps _ 0 h0 _
  change Symp.comap steaneBell.out (bellFrag.outFrame (zAt q) 0) ∈ _
  rw [hf, comap_steaneBell_out, mem_bellStab_steane_iff]
  exact bell_check q

/-- The check matrix of the Hamming code vanishes on `C_X^⊥` of the Steane code. -/
theorem steane_checkMatrix_mulVec_eq_zero :
    ∀ z ∈ Steane713.css.C_X.dual, Hamming743.checkMatrix *ᵥ z = 0 := by
  intro z hz
  rw [Steane713.css, CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual, Hamming743.code,
    LinearCode.mem_ofCheck] at hz
  exact hz

/-- **The hypothesis at level `0` for the encoded Bell pair of the Steane code** (link 7 of the
constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 441–502): the `Z` sector of
the final error on the outputs of every `Z`-type input error lies in the graph subspace of the
identity correction, `graphStab H C_Z id` with `H` the check matrix of the Hamming code and `C_Z`
the stabilizers of the Steane code. -/
theorem steaneBell_h0 : ∀ v : Symp steaneBell.circ.Q F2, Symp.x v = 0 →
    zSector (Symp.comap steaneBell.out (steaneBell.circ.frag.outFrame v 0)) ∈
      graphStab Hamming743.checkMatrix Steane713.css.C_Z LinearMap.id :=
  steaneBell.h0_bellStab_of_zAt Steane713.css steane_checkMatrix_mulVec_eq_zero
    steaneBell_mem_bellStab

/-! ### The tower -/

open Classical in
/-- **The encoded Bell pair of the Steane code, prepared and unencoded in the Steane tower,
satisfies `AncillaQuality` and `IsPairStab`** (link 7 of the constant-overhead chain; Gottesman
`1310.2984v3`, Section 6, lines 441–502; FGL `1808.03821`, Lemma 5):
`Steane.steane_ancillaQuality_lev` for the preparation `steaneBell`, the `Z` sector and the graph
subspace of the identity correction, with `h0` discharged (`steaneBell_h0`) and the circuit
hypotheses checked. Only the probabilistic hypotheses remain: faults admissible on their
locations, records of zero probability excluded, a local stochastic fault set of rate `p`, and
`levelRatio 1 p ≤ 1/2`. -/
theorem steaneBell_ancillaQuality_lev (n : ℕ) {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) {Φ : Ω → Finset (steaneUnenc.lev steaneBell n).circ.Loc}
    {F : Ω → (steaneUnenc.lev steaneBell n).circ.Loc →
      Symp (steaneUnenc.lev steaneBell n).circ.Q F2}
    {s : Ω → (steaneUnenc.lev steaneBell n).circ.Loc → F2}
    (hadm : ∀ ω, (steaneUnenc.lev steaneBell n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (steaneUnenc.lev steaneBell n).circ.frag.recLaw (s ω) = 0 → μ ω = 0) {p : ℝ}
    (hp : 0 ≤ p) (hΦ : SmallSetFlip.IsLocalStochasticSet μ Φ p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) :
    AncillaQuality μ (graphStab Hamming743.checkMatrix Steane713.css.C_Z LinearMap.id)
        (fun ω => zSector ((steaneUnenc.lev steaneBell n).residual
          (steaneUnenc.frLev steaneBell decTrX decTrZ n) (F ω) (s ω)))
        (fun ω => (steaneUnenc.unencodeGadget 1 steaneBell n).region (Φ ω))
        (2 * Fintype.card steaneUnenc.frag.Loc * p)
        (Fintype.card steaneBell.circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n - 1))) ∧
      IsPairStab Hamming743.checkMatrix Steane713.css.C_Z
        (graphStab Hamming743.checkMatrix Steane713.css.C_Z LinearMap.id)
        (LinearMap.id : (Fin 7 → F2) →ₗ[F2] (Fin 7 → F2)) :=
  ⟨steane_ancillaQuality_lev steaneBell_wellFormed steaneBell_out_mem steaneBell_not_isMeas n
      zSector_local steaneBell_h0 hμ0 hadm hs0 hp hΦ hc,
    isPairStab_graphStab (S := Steane713.css.C_Z)
      (L := (LinearMap.id : (Fin 7 → F2) →ₗ[F2] (Fin 7 → F2))) fun _ h => h⟩

end FTQCLean.Tower.Steane
