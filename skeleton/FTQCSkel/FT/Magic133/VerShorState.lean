/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Ancilla.ShorState
import FTQCLean.FT.VerifiedCatChain

/-!
# The Shor preparation of a stabilizer state with verified cat states

The Shor preparation circuit of `FTQCLean.FT.Ancilla.ShorState` uses ideal cat states followed by
a fault location on every cat qubit. This file replaces every cat state by a given state `γ i j`
(the cat state of the measurement of generator `j` in round `i`), and then by the accepted output
of a branch of the verified preparation of Section 12.1.3 (`VerifiedCatChain.VerCat`: the encoder
of Figure 12.3a and `t` rounds of the parity checks of Figure 12.4, arbitrary faults everywhere).
A cat state within `s` Pauli errors of the cat state is charged `s` faults.

## Main definitions

* `PauliFrame.Ancilla.verShorStateCircuit`, `verShorStatePrep`: the circuit and the preparation
  with given cat states; their locations `VecShorLoc` are those of the Shor circuit without the
  cat-preparation locations.
* `PauliFrame.Ancilla.VerShorRec`, `verShorPrep`: a branch of the verified preparation of every
  cat state and the resulting preparation.

## Main statements

* `verShorStatePrep_krausOp_isPrep`: Theorem 13.1 with given cat states, `γ i j` within
  `s i j` Pauli errors of the cat state, with `#Φ + ∑ s i j` faults.
* `verShorPrep_pauliBranch_mem_nearSpace`, `verShorPrep_krausOp_isPrep`: the same with verified
  cat states, the faults of each verification branch counted.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Corollary 10.2, Section 12.1.3 (eq. (12.6)), Theorem 13.1.
-/

open Finset Matrix

namespace PauliFrame.Ancilla

open QCode PauliFrame.ECCircuit PauliFrame.AncCircuit PauliFrame.CatMeasCircuit VerifiedCatChain

section VecPrep

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **A given state as a preparation circuit without locations**: its value is `γ`. -/
noncomputable def vecPrep (γ : (κ → F2) → ℂ) : LocGadget κ PEmpty ((κ → F2) → ℂ) where
  supp l := l.elim
  eval := MultilinearMap.constOfIsEmpty (RingHom.id ℂ) _ γ

end VecPrep

section Shor

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The locations of the Shor preparation circuit of the stabilizer `T` with given cat states:
`(t + 1)²` rounds, in each round one step per generator (a controlled layer and the cat
measurement, no cat preparation), and the final correction on each qubit. -/
abbrev VecShorLoc (T : StabCode Q) (t : ℕ) : Type :=
  SeqLoc (SeqLoc (StepLoc PEmpty Q) (shorGenCount T)) ((t + 1) * (t + 1)) ⊕ Q

/-- The circuit of `shorStateCircuit` with the cat state of the measurement of generator `j` in
round `i` replaced by the given state `γ i j`. -/
noncomputable def verShorCore (T : StabCode Q) (t : ℕ) (ρ : ℕ → ℕ → Q → F2)
    (γ : ℕ → ℕ → (Q → F2) → ℂ) :
    LocGadget (Q ⊕ Q) (VecShorLoc T t) (Matrix (Q → F2) (Q → F2) ℂ) :=
  thenGadget (seqGadget (fun i => seqGadget (fun j => stepGadget
      (fullLayer (shorGen T j).toSymp (shorCtrl T j)) (CatCircuit.full (shorGen T j).toSymp).pos
      (vecPrep (γ i j)) (ρ i j)) (shorGenCount T)) ((t + 1) * (t + 1)))
    (corrGadget ((minWeightSympDecoder fun j : Fin (shorGenCount T) => (shorGen T j).toSymp)
      (agreed ((t + 1) * (t + 1)) t (recSynd (shorGenCount T) ρ))))

/-- **The Shor preparation circuit of the stabilizer `T` with given cat states** (Theorem 13.1):
`(t + 1)²` rounds of cat-state measurement of the generators `shorGen T`, the cat state of the
measurement of generator `j` in round `i` being `γ i j`, with the cat records `ρ`, followed by
the correction of the agreed syndrome. The supports of the locations do not depend on `γ`. -/
noncomputable def verShorStateCircuit (T : StabCode Q) (t : ℕ) (ρ : ℕ → ℕ → Q → F2)
    (γ : ℕ → ℕ → (Q → F2) → ℂ) :
    LocGadget (Q ⊕ Q) (VecShorLoc T t) (Matrix (Q → F2) (Q → F2) ℂ) where
  supp := (verShorCore T t ρ fun _ _ => 0).supp
  eval := (verShorCore T t ρ γ).eval

/-- **The Shor preparation of the state `ζ` with given cat states**: the circuit
`verShorStateCircuit` of the stabilizer of `ζ` applied to an arbitrary initial state `ψ₀`. -/
noncomputable def verShorStatePrep (ζ : (Q → F2) → ℂ) (t : ℕ) (ρ : ℕ → ℕ → Q → F2)
    (γ : ℕ → ℕ → (Q → F2) → ℂ) (ψ₀ : (Q → F2) → ℂ) :
    LocGadget (Q ⊕ Q) (VecShorLoc (stateStab ζ) t) ((Q → F2) → ℂ) :=
  applyTo (verShorStateCircuit (stateStab ζ) t ρ γ) ψ₀

/-- The faults charged to the cat states of the Shor preparation circuit of `T`: `s i j` for the
cat state of the measurement of generator `j` in round `i`. -/
noncomputable def catBudget (T : StabCode Q) (t : ℕ) (s : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range ((t + 1) * (t + 1)), ∑ j ∈ range (shorGenCount T), s i j

/-- The ideal state of the repetition code is the cat state when there is a cat qubit. -/
theorem subState_catCode_eq_catVec [Nonempty Q] : subState (AncCircuit.catCode Q) = catVec Q := by
  funext x
  have h01 : (0 : Q → F2) ≠ 1 := fun h => by
    obtain ⟨q⟩ := ‹Nonempty Q›
    exact zero_ne_one (congrFun h q)
  have h1 : (1 : Q → F2) ∈ AncCircuit.catCode Q := Submodule.subset_span rfl
  by_cases hx0 : x = 0
  · subst hx0
    simp [subState, catVec, (AncCircuit.catCode Q).zero_mem, h01]
  by_cases hx1 : x = 1
  · subst hx1
    simp [subState, catVec, h1, h01.symm]
  have hx : x ∉ AncCircuit.catCode Q := fun hx =>
    (eq_zero_or_eq_one_of_mem_catCode hx).elim hx0 hx1
  simp [subState, catVec, hx, hx0, hx1]

/-- **The filter of the cat code is the span of the cat state with Pauli errors** (Definition 10.7
for the one-dimensional code of the cat state): a state passing the `s`-filter of the cat code is
within `s` Pauli errors of the cat state. -/
theorem filterSpace_catCode_le_nearSpace (s : ℕ) :
    filterSpace (X := fun _ : Q => F2) (CliffordCat.catCode Q) s ≤ nearSpace (catVec Q) s := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
  rw [Matrix.mulVec_smul]
  refine Submodule.smul_mem _ c ?_
  rw [← Pauli.span_toMatrix_weight_le] at hE
  induction hE using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨P, hP, rfl⟩ := hA
    exact toMatrix_mulVec_mem_nearSpace hP _
  | zero => simp
  | add A B _ _ hA hB =>
    rw [Matrix.add_mulVec]
    exact add_mem hA hB
  | smul a A _ hA =>
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ a hA

-- SKEL unit=g13.mag_shorcat size=M route=induction on seqGadget; eval multilinear in each γ i j
/-- **Linearity of a Pauli branch in the cat states.** If a subspace `V` contains the Pauli branch
on `Pf` for every family of cat states with `γ i j ∈ G i j`, it contains it for every family with
`γ i j` in the span of `G i j`. -/
theorem verShorStatePrep_pauliBranch_mem_of_span {ζ : (Q → F2) → ℂ} {t : ℕ}
    {ρ : ℕ → ℕ → Q → F2} {ψ₀ : (Q → F2) → ℂ} {Pf : VecShorLoc (stateStab ζ) t → Pauli (Q ⊕ Q)}
    {V : Submodule ℂ ((Q → F2) → ℂ)} {G : ℕ → ℕ → Set ((Q → F2) → ℂ)}
    (h : ∀ γ : ℕ → ℕ → (Q → F2) → ℂ, (∀ i j, γ i j ∈ G i j) →
      (verShorStatePrep ζ t ρ γ ψ₀).pauliBranch Pf ∈ V)
    {γ : ℕ → ℕ → (Q → F2) → ℂ} (hγ : ∀ i j, γ i j ∈ Submodule.span ℂ (G i j)) :
    (verShorStatePrep ζ t ρ γ ψ₀).pauliBranch Pf ∈ V := by
  sorry

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam]

-- SKEL unit=g13.mag_shorcat size=L route=Pauli cat E = idealPrep branch with E's 1-qubit factors
/-- **Theorem 13.1 with Pauli-damaged cat states.** Let `S` be a stabilizer code of distance at
least `2 t + 1` with a frame of least weight and `ζ = enc v` a nonzero stabilizer state. If the cat
state of step `(i, j)` is the cat state hit by a Pauli error `E i j` of weight at most `s i j`,
every Pauli branch on a fault path `Ψ` of the Shor preparation of `ζ` satisfies PPP and PCP for
`v` with `#Ψ + ∑ s i j` faults: it is a Pauli branch of the circuit with ideal cat states and the
single-qubit factors of `E i j` at the cat locations. -/
theorem verShorStatePrep_pauliBranch_isPrep_of_pauli [Nonempty Q] [Finite κ] {S : StabCode Q}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} {ζ : (Q → F2) → ℂ}
    (hvζ : F.encoderMatrix z *ᵥ v = ζ) (hv : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat)
    (ρ : ℕ → ℕ → Q → F2) (ψ₀ : (Q → F2) → ℂ) {E : ℕ → ℕ → Pauli Q} {s : ℕ → ℕ → ℕ}
    (hE : ∀ i j, (E i j).weight ≤ s i j) {Ψ : Finset (VecShorLoc (stateStab ζ) t)}
    {Pf : VecShorLoc (stateStab ζ) t → Pauli (Q ⊕ Q)}
    (hPf : (verShorStatePrep ζ t ρ (fun i j => Pauli.toMatrix (E i j) *ᵥ catVec Q)
      ψ₀).IsPauliFault Ψ Pf) :
    Gadget.IsPrep F z t v ((verShorStatePrep ζ t ρ (fun i j => Pauli.toMatrix (E i j) *ᵥ catVec Q)
      ψ₀).pauliBranch Pf) (Ψ.card + catBudget (stateStab ζ) t s) := by
  sorry

-- SKEL unit=g13.mag_shorcat size=S route=verShorStatePrep_pauliBranch_mem_of_span on prepSpace
/-- **Theorem 13.1 with given cat states, for Pauli branches.** With the cat state of step
`(i, j)` within `s i j` Pauli errors of the cat state, every Pauli branch on a fault path `Ψ`
satisfies PPP and PCP for `v` with `#Ψ + ∑ s i j` faults. -/
theorem verShorStatePrep_pauliBranch_isPrep [Nonempty Q] [Finite κ] {S : StabCode Q}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} {ζ : (Q → F2) → ℂ}
    (hvζ : F.encoderMatrix z *ᵥ v = ζ) (hv : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat)
    (ρ : ℕ → ℕ → Q → F2) (ψ₀ : (Q → F2) → ℂ) {γ : ℕ → ℕ → (Q → F2) → ℂ} {s : ℕ → ℕ → ℕ}
    (hγ : ∀ i j, γ i j ∈ nearSpace (catVec Q) (s i j)) {Ψ : Finset (VecShorLoc (stateStab ζ) t)}
    {Pf : VecShorLoc (stateStab ζ) t → Pauli (Q ⊕ Q)}
    (hPf : (verShorStatePrep ζ t ρ γ ψ₀).IsPauliFault Ψ Pf) :
    Gadget.IsPrep F z t v ((verShorStatePrep ζ t ρ γ ψ₀).pauliBranch Pf)
      (Ψ.card + catBudget (stateStab ζ) t s) := by
  sorry

/-- **Theorem 13.1 with given cat states** (Corollary 10.2): with the cat state of step `(i, j)`
within `s i j` Pauli errors of the cat state, every Kraus operator of the Shor preparation of
`enc v` with arbitrary CP faults on the fault path `Φ` satisfies PPP and PCP for `v` with
`#Φ + ∑ s i j` faults. -/
theorem verShorStatePrep_krausOp_isPrep [Nonempty Q] [Finite κ] {S : StabCode Q}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} {ζ : (Q → F2) → ℂ}
    (hvζ : F.encoderMatrix z *ᵥ v = ζ) (hv : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat)
    (ρ : ℕ → ℕ → Q → F2) (ψ₀ : (Q → F2) → ℂ) {γ : ℕ → ℕ → (Q → F2) → ℂ} {s : ℕ → ℕ → ℕ}
    (hγ : ∀ i j, γ i j ∈ nearSpace (catVec Q) (s i j)) {Φ : Finset (VecShorLoc (stateStab ζ) t)}
    {A : VecShorLoc (stateStab ζ) t → Type*} {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (verShorStatePrep ζ t ρ γ ψ₀).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsPrep F z t v ((verShorStatePrep ζ t ρ γ ψ₀).krausOp K a)
      (Φ.card + catBudget (stateStab ζ) t s) :=
  Gadget.mem_prepSpace.1 ((verShorStatePrep ζ t ρ γ ψ₀).krausOp_mem_of_forall_pauli
    (fun _ hPf => Gadget.mem_prepSpace.2
      (verShorStatePrep_pauliBranch_isPrep F z hMin hd hvζ hv hT ρ ψ₀ hγ hPf)) hK a)

/-- **Theorem 13.1 with given cat states, without a frame**: every Pauli branch on a fault path
`Ψ` with `#Ψ + ∑ s i j ≤ t` of the Shor preparation of a nonzero stabilizer state `ζ` is within
`#Ψ + ∑ s i j` Pauli errors of `ζ`. -/
theorem verShorStatePrep_pauliBranch_mem_nearSpace [Nonempty Q] {ζ : (Q → F2) → ℂ}
    (hζ : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat) (t : ℕ) (ρ : ℕ → ℕ → Q → F2)
    (ψ₀ : (Q → F2) → ℂ) {γ : ℕ → ℕ → (Q → F2) → ℂ} {s : ℕ → ℕ → ℕ}
    (hγ : ∀ i j, γ i j ∈ nearSpace (catVec Q) (s i j)) {Ψ : Finset (VecShorLoc (stateStab ζ) t)}
    {Pf : VecShorLoc (stateStab ζ) t → Pauli (Q ⊕ Q)}
    (hPf : (verShorStatePrep ζ t ρ γ ψ₀).IsPauliFault Ψ Pf)
    (hΨ : Ψ.card + catBudget (stateStab ζ) t s ≤ t) :
    (verShorStatePrep ζ t ρ γ ψ₀).pauliBranch Pf ∈
      nearSpace ζ (Ψ.card + catBudget (stateStab ζ) t s) := by
  obtain ⟨M, hM⟩ := (stateStab ζ).exists_isBasis
  obtain ⟨L⟩ := (stateStab ζ).exists_logicalFrame
  obtain ⟨F, rfl, -, hMin⟩ := StabCode.exists_frame hM L
  obtain ⟨z⟩ := F.toLogicalFrame.nonempty_zeroState
  have hζ' : ζ ∈ LinearMap.range (F.encoderMatrix z).mulVecLin := by
    rw [F.range_encoderMatrix z]
    exact mem_codeSpace_stateStab hζ
  obtain ⟨v, hvζ⟩ := hζ'
  have hd : (stateStab ζ).DistGE (2 * t + 1) := StabCode.distGE_iff_frame.2 (hT.distGE _)
  have h := Gadget.IsPrep.mem_nearSpace hMin
    (verShorStatePrep_pauliBranch_isPrep F z hMin hd hvζ hζ hT ρ ψ₀ hγ hPf) hΨ
  change F.encoderMatrix z *ᵥ v = ζ at hvζ
  rwa [hvζ] at h

/-! ### Verified cat states -/

/-- The number of qubits of a cat state on the whole register `Q`, minus one. -/
abbrev catDeg (Q : Type) [Fintype Q] : ℕ := Fintype.card Q - 1

/-- The cat qubits `0, …, catDeg Q` of the verified preparation placed on the register `Q`. -/
noncomputable def catEquiv (Q : Type) [Fintype Q] [Nonempty Q] : Fin (catDeg Q + 1) ≃ Q :=
  (Fintype.equivFinOfCardEq (α := Q) (Nat.sub_add_cancel (Fintype.card_pos (α := Q))).symm).symm

/-- **The data of a branch of the Shor preparation with verified cat states**: the cat records,
the initial state, and a Kraus branch `cb i j` of the verified preparation (Section 12.1.3) of the
cat state of the measurement of generator `j` in round `i`. -/
structure VerShorRec (Q : Type) [Fintype Q] where
  /-- The cat records. -/
  ρ : ℕ → ℕ → Q → F2
  /-- The initial state. -/
  ψ₀ : (Q → F2) → ℂ
  /-- The branches of the verified cat preparations. -/
  cb : ℕ → ℕ → VerCat (catDeg Q)

/-- The cat states of a branch: the accepted outputs of the verified preparations with `t`
rounds of checks, on the register `Q`. -/
noncomputable def VerShorRec.cats [Nonempty Q] (r : VerShorRec Q) (t : ℕ) :
    ℕ → ℕ → (Q → F2) → ℂ :=
  fun i j => reindexVec (catEquiv Q) ((r.cb i j).state t)

/-- The faults of the verified cat preparations of a branch of the Shor preparation circuit of
`T` (each verification branch counted with its faults, `VerCat.faults`). -/
noncomputable def VerShorRec.catFaults (r : VerShorRec Q) (T : StabCode Q) (t : ℕ) : ℕ :=
  catBudget T t fun i j => (r.cb i j).faults t

/-- **The Shor preparation of the state `ζ` with verified cat states** for the branch data `r`:
every cat state is the accepted output of a branch of the verified preparation with `t` rounds of
checks. -/
noncomputable abbrev verShorPrep [Nonempty Q] (ζ : (Q → F2) → ℂ) (t : ℕ) (r : VerShorRec Q) :
    LocGadget (Q ⊕ Q) (VecShorLoc (stateStab ζ) t) ((Q → F2) → ℂ) :=
  verShorStatePrep ζ t r.ρ (r.cats t) r.ψ₀

/-- A verified cat state is within as many Pauli errors of the cat state as its branch has
faults (eq. (12.6)). -/
theorem VerShorRec.cats_mem_nearSpace [Nonempty Q] (r : VerShorRec Q) (t i j : ℕ) :
    r.cats t i j ∈ nearSpace (catVec Q) ((r.cb i j).faults t) := by
  have h := reindexVec_mem_filterSpace (catEquiv Q) ((r.cb i j).mem_filterSpace t)
  exact filterSpace_catCode_le_nearSpace _ h

/-- **Theorem 13.1 with verified cat states**: every Kraus operator of the Shor preparation of
`enc v` with verified cat states and arbitrary CP faults on the fault path `Φ` satisfies PPP and
PCP for `v` with `#Φ` plus the faults of the verifications. -/
theorem verShorPrep_krausOp_isPrep [Nonempty Q] [Finite κ] {S : StabCode Q}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} {ζ : (Q → F2) → ℂ}
    (hvζ : F.encoderMatrix z *ᵥ v = ζ) (hv : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat)
    (r : VerShorRec Q) {Φ : Finset (VecShorLoc (stateStab ζ) t)}
    {A : VecShorLoc (stateStab ζ) t → Type*} {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (verShorPrep ζ t r).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsPrep F z t v ((verShorPrep ζ t r).krausOp K a)
      (Φ.card + r.catFaults (stateStab ζ) t) :=
  verShorStatePrep_krausOp_isPrep F z hMin hd hvζ hv hT r.ρ r.ψ₀ (r.cats_mem_nearSpace t) hK a

/-- **Theorem 13.1 with verified cat states, without a frame**: every Pauli branch on a fault
path `Ψ` of the Shor preparation of a nonzero stabilizer state `ζ` with verified cat states, with
`#Ψ` plus the faults of the verifications at most `t`, is within that many Pauli errors of `ζ`. -/
theorem verShorPrep_pauliBranch_mem_nearSpace [Nonempty Q] {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) (t : ℕ) (r : VerShorRec Q)
    {Ψ : Finset (VecShorLoc (stateStab ζ) t)} {Pf : VecShorLoc (stateStab ζ) t → Pauli (Q ⊕ Q)}
    (hPf : (verShorPrep ζ t r).IsPauliFault Ψ Pf)
    (hΨ : Ψ.card + r.catFaults (stateStab ζ) t ≤ t) :
    (verShorPrep ζ t r).pauliBranch Pf ∈ nearSpace ζ (Ψ.card + r.catFaults (stateStab ζ) t) :=
  verShorStatePrep_pauliBranch_mem_nearSpace hζ hT t r.ρ r.ψ₀ (r.cats_mem_nearSpace t) hPf hΨ

end Shor

end PauliFrame.Ancilla
