/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.AncillaStateStabilizer

/-!
# The Shor preparation circuit of a stabilizer state, and gadgets fed by a preparation circuit

Theorem 13.1 prepares a stabilizer state by repeated cat-state measurement of the generators of
its stabilizer. `FTQCLean.FT.Gadget.Hilbert.ShorEC` proves it for a circuit built from any
generators with full cat states. This file fixes the circuit for the stabilizer `stateStab ζ` of a
state `ζ` and gives the output of the noisy circuit without a frame: with at most `t` faults, the
output is within as many Pauli errors of `ζ` as there are faults.

It also gives the two ways a gadget on three blocks receives its two-block ancilla:
* `vecGadget Γ B eb K`: the ancilla is a given vector `Γ`;
* `ancGadget P ep B eb K`: the ancilla is the output of a preparation circuit `P`, whose locations
  are locations of the gadget.

Both are circuits with locations, and `ancGadget_krausOp_mem` reduces a property of the second,
with the faults of the preparation and of the body counted together, to a property of the first.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.1.2 (Theorem 13.1), Section 12.3 (Shor error correction), Corollary 10.2.
-/

open Matrix

namespace PauliFrame

namespace Ancilla

open PauliFrame.ECCircuit PauliFrame.AncCircuit

/-! ### Gadgets with a given ancilla and with a prepared ancilla -/

section Combinators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **A circuit applied to an initial state**, as a preparation circuit with the same locations:
its value is the output state `eval N ψ₀`. -/
noncomputable def applyTo {Q' L : Type*} [Fintype Q'] [DecidableEq Q']
    (G : LocGadget Q' L (Matrix (Q → F2) (Q → F2) ℂ)) (ψ₀ : (Q → F2) → ℂ) :
    LocGadget Q' L ((Q → F2) → ℂ) where
  supp := G.supp
  eval := (applyLin ψ₀).compMultilinearMap G.eval

/-- The bilinear map `(Γ, M) ↦ K M (· ⊗ Γ)`. -/
noncomputable def circBil (K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ) :
    ((Fin 2 × ι → F2) → ℂ) →ₗ[ℂ] Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun Γ M => K * M * embedLin Γ)
    (fun Γ Γ' M => by rw [map_add, Matrix.mul_add])
    (fun c Γ M => by rw [map_smul, Matrix.mul_smul])
    (fun Γ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
    (fun c Γ M => by rw [Matrix.mul_smul, Matrix.smul_mul])

/-- **A gadget on three blocks with a given two-block ancilla** `Γ`. The body `B` is a circuit on
the three blocks (the data on block `0`, the ancilla on the blocks `1` and `2`), placed in the
register `Q` by `eb`; `K` is the Kraus operator of the final measurements. The value is the Kraus
operator `K · B · (· ⊗ Γ)` from the data block to the output block. -/
noncomputable def vecGadget {Lb : Type*} (Γ : (Fin 2 × ι → F2) → ℂ)
    (B : LocGadget (Fin 3 × ι) Lb (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ))
    (eb : Fin 3 × ι → Q) (K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ) :
    LocGadget Q Lb (Matrix (ι → F2) (ι → F2) ℂ) where
  supp l := (B.supp l).image eb
  eval := (circBil K Γ).compMultilinearMap (B.eval.compLinearMap fun _ => restrictLin eb)

/-- **A gadget on three blocks whose two-block ancilla is produced by a preparation circuit**
`P`. The preparation acts on its own register `Qp`, placed in the register `Q` by `ep`; the body
`B` acts on the three blocks, placed in `Q` by `eb`. The locations are those of the preparation
and those of the body, so a fault path counts the faults of both. -/
noncomputable def ancGadget {Qp Lp Lb : Type*} [Fintype Qp] [DecidableEq Qp]
    (P : LocGadget Qp Lp ((Fin 2 × ι → F2) → ℂ)) (ep : Qp → Q)
    (B : LocGadget (Fin 3 × ι) Lb (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ))
    (eb : Fin 3 × ι → Q) (K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ) :
    LocGadget Q (Lp ⊕ Lb) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := Sum.elim (fun l => (P.supp l).image ep) (fun l => (B.supp l).image eb)
  eval := mlSumElim (circBil K) (P.eval.compLinearMap fun _ => restrictLin ep)
    (B.eval.compLinearMap fun _ => restrictLin eb)

/-- **Corollary 10.2 for a gadget with a given ancilla**: a property (a subspace `V` of
operators) that holds for every Pauli branch of the body on the fault path `Φ` holds for every
Kraus operator of the gadget with arbitrary CP faults on `Φ`. -/
theorem vecGadget_krausOp_mem {Lb : Type*} [Finite Lb] {Γ : (Fin 2 × ι → F2) → ℂ}
    {B : LocGadget (Fin 3 × ι) Lb (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)}
    {eb : Fin 3 × ι → Q} (heb : Function.Injective eb) {K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ}
    {V : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ)} {Φ : Finset Lb}
    (h : ∀ Pf : Lb → Pauli (Fin 3 × ι), B.IsPauliFault Φ Pf →
      K * B.pauliBranch Pf * embedLin Γ ∈ V)
    {A : Lb → Type*} {Kf : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ}
    (hK : (vecGadget Γ B eb K).IsKrausFault Φ Kf) (a : ∀ l, A l) :
    (vecGadget Γ B eb K).krausOp Kf a ∈ V := by
  refine (vecGadget Γ B eb K).krausOp_mem_of_forall_pauli (fun Pf hPf => ?_) hK a
  obtain ⟨h1, h2⟩ := restrict_pauli B heb hPf.1 hPf.2
  have h3 := h _ h1
  change K * B.eval (fun l => restrictLin eb (Pauli.toMatrix (Pf l))) * embedLin Γ ∈ V
  rw [h2]
  exact h3

/-- **A gadget with a prepared ancilla from a gadget with a given ancilla.** Let `N s` be
subspaces of two-block states and `V s` subspaces of operators. Suppose every Pauli branch of the
preparation `P` on a fault path `Ψ` gives a state of `N #Ψ`, and that for every state `Γ` of
`N s` every Pauli branch of the body on a fault path `Ψ` gives, with the ancilla `Γ`, an operator
of `V (s + #Ψ)`. Then every Kraus operator of the gadget with the prepared ancilla, with
arbitrary CP faults on a fault path `Φ` of preparation and body locations, lies in `V #Φ`: the
faults of the preparation and of the body are added. -/
theorem ancGadget_krausOp_mem {Qp Lp Lb : Type*} [Fintype Qp] [DecidableEq Qp] [Finite Lp]
    [Finite Lb] {P : LocGadget Qp Lp ((Fin 2 × ι → F2) → ℂ)} {ep : Qp → Q}
    (hep : Function.Injective ep)
    {B : LocGadget (Fin 3 × ι) Lb (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)}
    {eb : Fin 3 × ι → Q} (heb : Function.Injective eb) {K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ}
    {N : ℕ → Submodule ℂ ((Fin 2 × ι → F2) → ℂ)}
    {V : ℕ → Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ)}
    (hP : ∀ (Ψ : Finset Lp) (Pf : Lp → Pauli Qp), P.IsPauliFault Ψ Pf →
      P.pauliBranch Pf ∈ N Ψ.card)
    (hB : ∀ (s : ℕ) (Γ : (Fin 2 × ι → F2) → ℂ), Γ ∈ N s → ∀ (Ψ : Finset Lb)
      (Pf : Lb → Pauli (Fin 3 × ι)), B.IsPauliFault Ψ Pf →
        K * B.pauliBranch Pf * embedLin Γ ∈ V (s + Ψ.card))
    {Φ : Finset (Lp ⊕ Lb)} {A : Lp ⊕ Lb → Type*}
    {Kf : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ}
    (hK : (ancGadget P ep B eb K).IsKrausFault Φ Kf) (a : ∀ l, A l) :
    (ancGadget P ep B eb K).krausOp Kf a ∈ V Φ.card := by
  refine (ancGadget P ep B eb K).krausOp_mem_of_forall_pauli (fun Pf hPf => ?_) hK a
  obtain ⟨hP1, hP2⟩ := restrict_pauli P hep (Pf := fun l => Pf (Sum.inl l)) (Φ' := Φ.toLeft)
    (fun l hl => hPf.1 _ (Finset.mem_toLeft.1 hl))
    (fun l hl => hPf.2 _ fun h' => hl (Finset.mem_toLeft.2 h'))
  obtain ⟨hB1, hB2⟩ := restrict_pauli B heb (Pf := fun l => Pf (Sum.inr l)) (Φ' := Φ.toRight)
    (fun l hl => hPf.1 _ (Finset.mem_toRight.1 hl))
    (fun l hl => hPf.2 _ fun h' => hl (Finset.mem_toRight.2 h'))
  have h := hB _ _ (hP _ _ hP1) _ _ hB1
  rw [Finset.card_toLeft_add_card_toRight] at h
  change K * B.eval (fun l => restrictLin eb (Pauli.toMatrix (Pf (Sum.inr l)))) *
    embedLin (P.eval fun l => restrictLin ep (Pauli.toMatrix (Pf (Sum.inl l)))) ∈ _
  rw [hB2, hP2]
  exact h

end Combinators

/-! ### The Shor preparation circuit of a stabilizer state -/

section Shor

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The number of generators measured by the Shor preparation circuit of the stabilizer `T`. -/
noncomputable def shorGenCount (T : StabCode Q) : ℕ :=
  (exists_fullCat_generators T).choose

/-- The generators measured by the Shor preparation circuit of the stabilizer `T`; those of
index below `shorGenCount T` generate `T`. -/
noncomputable def shorGen (T : StabCode Q) : ℕ → Pauli Q :=
  (exists_fullCat_generators T).choose_spec.choose

/-- The control qubits of the layers of the Shor preparation circuit of the stabilizer `T`. -/
noncomputable def shorCtrl (T : StabCode Q) : ℕ → Option Q :=
  (exists_fullCat_generators T).choose_spec.choose_spec.choose

theorem shorGen_spec (T : StabCode Q) :
    Submodule.span F2 (Set.range fun j : Fin (shorGenCount T) => (shorGen T j).toSymp) = T.hat ∧
      (∀ j, shorGen T j ∈ T) ∧
      ∀ j, (fullLayer (shorGen T j).toSymp (shorCtrl T j)).word (fun _ => 1) = shorGen T j :=
  (exists_fullCat_generators T).choose_spec.choose_spec.choose_spec

/-- The locations of the Shor preparation circuit of the stabilizer `T` for `t` faults:
`(t + 1)²` rounds, in each round one step per generator (the locations of the cat state, the
controlled layer and the cat measurement), and the final correction on each qubit. -/
abbrev ShorLoc (T : StabCode Q) (t : ℕ) : Type _ :=
  SeqLoc (SeqLoc (StepLoc Q Q) (shorGenCount T)) ((t + 1) * (t + 1)) ⊕ Q

/-- **The Shor preparation circuit of the stabilizer `T`** (Theorem 13.1): `(t + 1)²` rounds of
cat-state measurement of the generators `shorGen T` with full cat states on the cat qubits `Q`
(each an ideal cat state followed by a fault location on every cat qubit), with the cat records
`ρ`, followed by the correction of the agreed syndrome by the decoder of least weight. The
register is the state register and the cat register; the value is the Kraus operator on the
state register for the records. -/
noncomputable def shorStateCircuit (T : StabCode Q) (t : ℕ) (ρ : ℕ → ℕ → Q → F2) :
    LocGadget (Q ⊕ Q) (ShorLoc T t) (Matrix (Q → F2) (Q → F2) ℂ) :=
  shorCircuit (fun j => fullLayer (shorGen T j).toSymp (shorCtrl T j))
    (fun j => CatCircuit.full (shorGen T j).toSymp) (idealPrep (subState (catCode Q)))
    (shorGenCount T) (minWeightSympDecoder fun j : Fin (shorGenCount T) => (shorGen T j).toSymp)
    t ((t + 1) * (t + 1)) ρ

/-- **The Shor preparation of the state `ζ`** (Theorem 13.1): the Shor preparation circuit of the
stabilizer of `ζ` applied to an arbitrary initial state `ψ₀` of the state register. -/
noncomputable def shorStatePrep (ζ : (Q → F2) → ℂ) (t : ℕ) (ρ : ℕ → ℕ → Q → F2)
    (ψ₀ : (Q → F2) → ℂ) : LocGadget (Q ⊕ Q) (ShorLoc (stateStab ζ) t) ((Q → F2) → ℂ) :=
  applyTo (shorStateCircuit (stateStab ζ) t ρ) ψ₀

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam]

/-- **Theorem 13.1 for the fixed circuit, for a state given with an encoding.** Let `S` be a
stabilizer code of distance at least `2 t + 1` with a frame of least weight, and `ζ` a nonzero
stabilizer state equal to the encoded state `enc v`. For every cat record, every initial state,
every fault path `Φ` and arbitrary Kraus operators at its locations, the output of the Shor
preparation of `ζ` satisfies the preparation properties PPP and PCP for `v` with `#Φ` faults. -/
theorem shorStatePrep_isPrep_of_eq [Finite κ] {S : StabCode Q} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} {ζ : (Q → F2) → ℂ}
    (hvζ : F.encoderMatrix z *ᵥ v = ζ) (hv : ζ ≠ 0) (hT : IsStateHat (stateStab ζ).hat)
    (ρ : ℕ → ℕ → Q → F2) (ψ₀ : (Q → F2) → ℂ) {Φ : Finset (ShorLoc (stateStab ζ) t)}
    {A : ShorLoc (stateStab ζ) t → Type*} {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (shorStatePrep ζ t ρ ψ₀).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsPrep F z t v ((shorStatePrep ζ t ρ ψ₀).krausOp K a) Φ.card := by
  have hST : S ≤ stateStab ζ := fun P hP => (mem_stateStab hv).2
    (hvζ ▸ StabCode.mem_codeSpace.1 (F.encoderMatrix_mulVec_mem_codeSpace z v) P hP)
  obtain ⟨hspan, hgS, hk₀⟩ := shorGen_spec (stateStab ζ)
  obtain ⟨hGc, hPc⟩ := idealCat_hyps (κ := Q) t
  exact shorCircuit_hilbert_isPrep hST hT (fun j k => fullLayer_toSymp _ _ k)
    (fun j => (hk₀ j).symm ▸ hgS j) (by simpa only [CatCircuit.full_pauli] using hspan) le_rfl
    (by simpa only [CatCircuit.full_pauli] using isSympDecoder_minWeightSympDecoder _ t)
    hGc hPc F z hMin hd (by rw [hvζ]; exact mem_codeSpace_stateStab hv) (by rwa [hvζ]) ρ hK a ψ₀

/-- **Theorem 13.1 for the fixed circuit.** Let `S` be a stabilizer code of distance at least
`2 t + 1` with a frame of least weight, and `v` a logical state whose encoded state `enc v` is a
nonzero stabilizer state. For every cat record, every initial state, every fault path `Φ` and
arbitrary Kraus operators at its locations, the output of the Shor preparation of `enc v`
satisfies the preparation properties PPP and PCP for `v` with `#Φ` faults. -/
theorem shorStatePrep_isPrep [Finite κ] {S : StabCode Q} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} (hv : F.encoderMatrix z *ᵥ v ≠ 0)
    (hT : IsStateHat (stateStab (F.encoderMatrix z *ᵥ v)).hat) (ρ : ℕ → ℕ → Q → F2)
    (ψ₀ : (Q → F2) → ℂ) {Φ : Finset (ShorLoc (stateStab (F.encoderMatrix z *ᵥ v)) t)}
    {A : ShorLoc (stateStab (F.encoderMatrix z *ᵥ v)) t → Type*}
    {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (shorStatePrep (F.encoderMatrix z *ᵥ v) t ρ ψ₀).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsPrep F z t v ((shorStatePrep (F.encoderMatrix z *ᵥ v) t ρ ψ₀).krausOp K a)
      Φ.card :=
  shorStatePrep_isPrep_of_eq F z hMin hd rfl hv hT ρ ψ₀ hK a

/-- **The Shor preparation of a stabilizer state, without a frame** (Theorem 13.1). Let `ζ` be a
nonzero state whose stabilizer is the stabilizer of a state. For every cat record, every initial
state, every fault path `Φ` of at most `t` locations and arbitrary Kraus operators at its
locations, the output of the Shor preparation of `ζ` is within `#Φ` Pauli errors of `ζ`. -/
theorem shorStatePrep_krausOp_mem_nearSpace {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) (t : ℕ) (ρ : ℕ → ℕ → Q → F2) (ψ₀ : (Q → F2) → ℂ)
    {Φ : Finset (ShorLoc (stateStab ζ) t)} {A : ShorLoc (stateStab ζ) t → Type*}
    {K : ∀ l, A l → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hK : (shorStatePrep ζ t ρ ψ₀).IsKrausFault Φ K) (a : ∀ l, A l) (hΦ : Φ.card ≤ t) :
    (shorStatePrep ζ t ρ ψ₀).krausOp K a ∈ nearSpace ζ Φ.card := by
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
    (shorStatePrep_isPrep_of_eq F z hMin hd hvζ hζ hT ρ ψ₀ hK a) hΦ
  change F.encoderMatrix z *ᵥ v = ζ at hvζ
  rwa [hvζ] at h

/-- The Pauli branches of the Shor preparation of a stabilizer state on a fault path of at most
`t` locations are within as many Pauli errors of the state as the path has locations. -/
theorem shorStatePrep_pauliBranch_mem_nearSpace {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) (t : ℕ) (ρ : ℕ → ℕ → Q → F2) (ψ₀ : (Q → F2) → ℂ)
    {Φ : Finset (ShorLoc (stateStab ζ) t)} {Pf : ShorLoc (stateStab ζ) t → Pauli (Q ⊕ Q)}
    (hPf : (shorStatePrep ζ t ρ ψ₀).IsPauliFault Φ Pf)
    (hΦ : Φ.card ≤ t) : (shorStatePrep ζ t ρ ψ₀).pauliBranch Pf ∈ nearSpace ζ Φ.card :=
  shorStatePrep_krausOp_mem_nearSpace hζ hT t ρ ψ₀ (A := fun _ => Unit)
    (K := fun l _ => Pauli.toMatrix (Pf l)) (fun _ => hPf.isFaultFamily) (fun _ => ()) hΦ

end Shor

end Ancilla

end PauliFrame
