/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParAbsorb
import FTQCSkel.FT.LocalCP.Walk

/-!
# Noise on the circuit on two lines is noise on the original circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): the `SWAP`s that move a qubit next to its partner are locations
like any other, and a fault in them counts as a fault of the gate they serve. With
Definitions 10.2, 10.3 (faults are CP maps with an environment) and Lemma 14.5 (block-local
faults).

The conversion to two lines `QSpec.lconv` (`FTQCSkel.FT.LocalCP.Walk`) is a refinement of
block-local noise: a realization of the converted circuit with block-local faults seeing the
selected gate is a realization of the original circuit, the location `j` being the composite of
its block, with the same outcome distribution (`QSpec.exists_real_lconv`). The data qubit `q`
keeps its register; the lanes of `q`, their registers and environments, and the environment of
`(q, none)` together form the environment of the block `q` (`lregEquiv`). The ideal walk is the
`CNOT` on the data qubits times the preparation of the lane, which acts on the environment only.
The preparations of the prefix act on lane qubits only; their effect, faulty or not, is absorbed
into the initial state of the environment, which the class of noise leaves arbitrary.

**Scope restriction (class of noise):** every qubit, lane qubits included, has its own
environment, as in Definitions 10.2, 10.3 and Lemma 14.5; the lanes of a data qubit are its
own. A model in which the environment is attached to a site of the lines, and passes from one
qubit to the next one placed there, is not covered: it would let a fault carry quantum
information between blocks (compare `FTQCLean.FT.ExRec.HilbertSharedEnv`).

## Main definitions

* `LEb`, `lregEquiv`: the environment of a block of the original circuit, and the regrouping of
  the register and environments of the converted circuit.

## Main statements

* `isBlockLocal_lreg`: an operator local on qubits `(q, o)` with `q ∈ T` is block-local on `T`
  after the regrouping.
* `QSpec.exists_real_lconv`, `QSpec.exists_advNoise_lconv`: realizations and adversarial noise of
  the converted circuit are realizations and noise of the original circuit; the rate of a
  location is at most the sum of the rates of its block.
* `QSpec.profileReduces_lconv`: the two rates; a location stands for at most `7 R + 1`
  locations, an injection for itself.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip

/-- **The environment of a block of the original circuit**: the registers of the lane qubits of
a data qubit, and the environments of the data qubit and of its lane qubits. -/
abbrev LEb (R : ℕ) (Eb : Type) : Type := (Lane R → F2) × (Option (Lane R) → Eb)

/-- **The regrouping of the converted circuit by data qubit**: the register of `(q, none)` stays
in the register; the registers of the lanes of `q` and all the environments of `(q, o)` form the
environment of `q`. -/
def lregEquiv (Q : Type) (R : ℕ) (Eb : Type) :
    (LQ Q R → F2) × (LQ Q R → Eb) ≃ (Q → F2) × (Q → LEb R Eb) where
  toFun x := (fun q => x.1 (q, none), fun q => (fun l => x.1 (q, some l), fun o => x.2 (q, o)))
  invFun y := (fun p => p.2.elim (y.1 p.1) fun l => (y.2 p.1).1 l, fun p => (y.2 p.1).2 p.2)
  left_inv x := by
    obtain ⟨x1, x2⟩ := x
    ext ⟨q, o⟩ <;> cases o <;> rfl
  right_inv y := by
    obtain ⟨y1, y2⟩ := y
    rfl

variable {Q : Type} [Fintype Q] [DecidableEq Q] {R : ℕ}

omit [Fintype Q] [DecidableEq Q] in
/-- **Locality survives the regrouping**: an operator block-local on qubits `(q, o)` with
`q ∈ T` is, regrouped by data qubit, block-local on `T`. -/
theorem isBlockLocal_lreg {Eb : Type}
    {M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ}
    {S : Finset (LQ Q R)} {T : Finset Q} (hM : IsBlockLocal M S) (hST : ∀ x ∈ S, x.1 ∈ T) :
    IsBlockLocal (M.submatrix (lregEquiv Q R Eb).symm (lregEquiv Q R Eb).symm) T := by
  let φ : (Q → F2 × LEb R Eb) → LQ Q R → F2 × Eb := fun σ p =>
    (p.2.elim (σ p.1).1 fun l => (σ p.1).2.1 l, (σ p.1).2.2 p.2)
  have hreg : ∀ σ τ, regroupOp (M.submatrix (lregEquiv Q R Eb).symm (lregEquiv Q R Eb).symm)
      σ τ = regroupOp M (φ σ) (φ τ) := fun _ _ => rfl
  have hφ : ∀ σ τ : Q → F2 × LEb R Eb, ∀ p, σ p.1 = τ p.1 → φ σ p = φ τ p := by
    intro σ τ p h
    simp only [φ, h]
  have hdet : ∀ (σ τ : Q → F2 × LEb R Eb) v, (∀ o, φ σ (v, o) = φ τ (v, o)) → σ v = τ v := by
    intro σ τ v h
    have h1 := congrArg Prod.fst (h none)
    have h2 := funext fun l => congrArg Prod.fst (h (some l))
    have h3 := funext fun o => congrArg Prod.snd (h o)
    exact Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [hreg]
    obtain ⟨o, ho⟩ : ∃ o, φ σ (v, o) ≠ φ τ (v, o) := by
      by_contra hc
      push Not at hc
      exact hne (hdet σ τ v hc)
    exact hM.1 _ _ ⟨(v, o), fun h => hv (hST _ h), ho⟩
  · rw [hreg, hreg]
    refine hM.apply_eq (fun p hp => hφ _ _ p (h1 _ (hST p hp)))
      (fun p hp => hφ _ _ p (h2 _ (hST p hp))) fun p _ => ?_
    by_cases hp : p.1 ∈ T
    · rw [hφ σ σ' p (h1 _ hp), hφ τ τ' p (h2 _ hp)]
    · exact iff_of_true (hφ _ _ p (h3 _ hp)) (hφ _ _ p (h4 _ hp))

namespace QSpec

variable {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
-- SKEL unit=g15.lcp_real size=L route=env: prefix ∘ (lanes in |0⟩ ⊗ env); op j: block composite
/-- **A realization of the circuit on two lines is a realization of the original circuit**
(Section 15.2.2 as a refinement of block-local noise): the location `j` is the composite of its
block, regrouped by `lregEquiv`; the environment of a block is `LEb R Eb`; its initial state is
the effect of the prefix on the lanes in `|0⟩` and the initial environment. A location of the
original circuit is faulty only if a location of its block is (`lbad`); the faults of the prefix
are absorbed into the initial state.

**Scope restriction (class of noise):** as the module docstring. -/
theorem exists_real_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {F' : Finset (Fin (A.ln col R + 2))}
    (r : (A.lconv col R).circuit.AnyViewRealization (A.lconv col R).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (A.lbad col R F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out := by
  sorry

/-- **Adversarial noise on the circuit on two lines is adversarial noise on the original
circuit**: same outcome distribution, the rate of a location at most the sum of the rates of its
block. The preparations of the prefix cost nothing. -/
theorem exists_advNoise_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {I : Type}
    [Fintype I]
    (ν : AdvNoise ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk) I) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.lpar col R y = some L, ν.rate y := by
  let Rd : LevelReduction ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) :=
    { bad := fun Φ => A.lbad col R Φ
      malignant := fun L => (univ.filter fun y => A.lpar col R y = some L).map
        ⟨fun y => {y}, singleton_injective⟩
      sim := fun r => A.exists_real_lconv col R r
      exists_disjoint_witness := fun Φ => by
        refine ⟨fun L => if h : ∃ y ∈ Φ, A.lpar col R y = some L then {h.choose} else ∅,
          fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
        · have h : ∃ y ∈ Φ, A.lpar col R y = some L := (mem_filter.1 hL).2
          simp only [h, ↓reduceDIte]
          exact ⟨mem_map.2 ⟨h.choose, mem_filter.2 ⟨mem_univ _, h.choose_spec.2⟩, rfl⟩,
            singleton_subset_iff.2 h.choose_spec.1⟩
        · have h : ∃ y ∈ Φ, A.lpar col R y = some L := (mem_filter.1 hL).2
          have h' : ∃ y ∈ Φ, A.lpar col R y = some L' := (mem_filter.1 hL').2
          simp only [h, h', ↓reduceDIte, disjoint_singleton]
          intro he
          exact hne (Option.some_injective _
            (h.choose_spec.2.symm.trans ((congrArg _ he).trans h'.choose_spec.2))) }
  refine ⟨Rd.reduce ν, Rd.reduce_out ν, fun L => le_of_eq ?_⟩
  rw [LevelReduction.reduce_rate]
  change ∑ S ∈ (univ.filter fun y => A.lpar col R y = some L).map _, ∏ l ∈ S, ν.rate l = _
  rw [sum_map]
  simp

/-- **The two rates after the conversion to two lines**: noise with the rates `r` on the
converted circuit is noise on the original circuit with the rate `r true` at the injections and
`(7 R + 1) r false` at the other locations. -/
theorem profileReduces_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.lconv col R).injKind A.injKind r
      (fun b => if b then r true else (7 * R + 1 : ℕ) * r false) := by
  intro ν hν
  obtain ⟨ν₀, ho, hr0⟩ := A.exists_advNoise_lconv col R ν
  refine ⟨ν₀, ho, fun L => (hr0 L).trans ?_⟩
  have hk : ∀ y ∈ univ.filter fun y => A.lpar col R y = some L,
      (A.lconv col R).injKind y = A.injKind L := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    simp only [injKind, decide_eq_decide]
    refine ⟨fun h => ?_, A.isInj_of_lpar col R y hy'⟩
    obtain ⟨j, hj, hji, -⟩ := A.lpar_of_isInj col R y h
    rwa [Option.some_injective _ (hy'.symm.trans hj)]
  have h1 : ∑ y with A.lpar col R y = some L, ν.rate y ≤
      #(univ.filter fun y => A.lpar col R y = some L) * r (A.injKind L) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy => (hν y).trans_eq (by rw [hk y hy])
  refine h1.trans ?_
  cases hL : A.injKind L
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (A.card_lpar_le col R L))
      (hr false)
  · have hc : #(univ.filter fun y => A.lpar col R y = some L) ≤ 1 := by
      refine Finset.card_le_one.2 fun y hy y' hy' => ?_
      have hy1 := (mem_filter.1 hy).2
      have hL' : (A.kind L).IsInj := by simpa [injKind] using hL
      obtain ⟨j, hj, -, huniq⟩ := A.lpar_of_isInj col R y (A.isInj_of_lpar col R y hy1 hL')
      obtain rfl := Option.some_injective _ (hy1.symm.trans hj)
      exact (huniq y' (mem_filter.1 hy').2).symm
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (hr true)

end QSpec

end MemTower

end HilbertMB
