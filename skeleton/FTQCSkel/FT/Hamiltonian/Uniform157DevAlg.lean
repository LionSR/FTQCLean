/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157PauliB

/-!
# Lemma 15.7: the algebra of the decoded deviation

A pattern of Pauli faults of `E` that is trivial at the locations outside a set `Ω` (it only
multiplies the ideal location by a constant, `QHam.IsTrivF`) and acts on the qubits of the
locations of `Ω` has a frame that commutes with every spacetime stabilizer of `E` avoiding
`Ω`: the phase of the stabilizer and the sign of the frame commute at every configuration
(Lemma 14.5 on frames). Hence, if the decoded configuration of a run of the simulation with
Pauli faults deviates from the ideal one by the frame of such a pattern, and the decoded frame
estimates deviate by its sign bits, the phase of the stabilizer at the decoded configuration
does not see the faults (`QHam.mono_dCfg_sh_of_dev`).

## Main definitions

* `QHam.IsTrivF`: a Pauli fault that is trivial at a location.
* `QHam.BFr.sBit`: the sign bit of a frame at a block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Lemma 14.5.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **A Pauli fault trivial at a location**: the location between the two Pauli operators,
with the cell flipped or not, is a nonzero multiple of the location. -/
def IsTrivF {Q : Type} [Fintype Q] [DecidableEq Q] (K : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (g : GFault Q) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ b, gSand K g b = c • K b

/-- The sign bit of a frame at a block: the sign bit of a live cell, the `Z` bit of a qubit. -/
def BFr.sBit {L Q : Type} {live : L → Prop} (W : BFr L Q) : {l : L // live l} ⊕ Q → Bool :=
  Sum.elim (fun l => W.a l.val) fun q => decide (W.z q = 1)

-- SKEL unit=g15.ls_devalg size=M route=a trivial fault changes no flip, no bit and no sign bit of the frame of a stabilizer step (uniqueness lemmas meas_unique, prep_unique, unit_unique); induction along the chain with the symplectic invariant between the stabilizer and gRun
/-- **The phase of a spacetime stabilizer commutes with the frame of the faults that it avoids
up to trivial faults** (Lemma 14.5). -/
theorem sgn_mul_mono_gfr_of_stab {D : STower.Circuit Out} {A : Finset D.L} {V : PFrame D.L D.Q}
    (hV : Stab D A V) {G : D.L → GFault D.Q}
    (hG : ∀ x ∈ D.prog, (x.1 ∉ A → IsTrivF (idealK D x) (G x.1)) ∧
      (x.1 ∈ A → (G x.1).xb ∈ supF (opSupp x.2) ∧ (G x.1).zb ∈ supF (opSupp x.2) ∧
        (G x.1).xa ∈ supF (opSupp x.2) ∧ (G x.1).za ∈ supF (opSupp x.2)))
    (t : Cfg D.L D.Q) :
    (gfr D G).sgn t * V.mono ((gfr D G).sh t) = V.mono t * (gfr D G).sgn (V.shiftE t) := by
  sorry

-- SKEL unit=g15.ls_devalg size=S route=split the product over the blocks into the live cells and the qubits; the sign of W at p + t over the sign at p is the product of the signs of the sign bits at the flipped positions
/-- **The signs of a frame at the blocks flipped by a shift**. -/
theorem prod_sBit_mul_sgn {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {live : L → Prop} [DecidablePred live] (W : BFr L Q) {t : Cfg L Q} (ht : t ∈ cfgT live)
    (p : Cfg L Q) :
    ((univ.filter fun i => cfgIdx live t i = true).toList.map
        fun i => if W.sBit i then (-1 : ℂ) else 1).prod * W.sgn p = W.sgn (p + t) := by
  sorry

-- SKEL unit=g15.ls_devalg size=M route=sgn_mul_mono_gfr_of_stab at the decoded configuration and prod_sBit_mul_sgn at the shift of V (stab_flip_mem_cfgT); sgE with the word f is sgE 0 times the signs of the sign bits by hs
/-- **The phase at the decoded configuration does not see the faults, from the decoded
deviation**: if the decoded configuration of `p` moved by the frame `W'` is the decoded
configuration of `p` moved by the frame of a pattern `G'` of faults of `E` that is trivial
outside `Ω`, and the decoded frame estimates move by the sign bits of that frame, then the
phase of a stabilizer avoiding `Ω` times the signs of the estimates is the same at both. -/
theorem mono_dCfg_sh_of_dev (E : STower.Circuit Out) (σ : E.L → ℕ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (W' : BFr (ftW E σ).L (ftW E σ).Q)
    (f : {l : E.L // IsLive E l} ⊕ E.Q → W7) (p : Cfg (ftW E σ).L (ftW E σ).Q)
    {G' : E.L → GFault E.Q}
    (hG' : ∀ x ∈ E.prog, (x.1 ∉ Ω → IsTrivF (idealK E x) (G' x.1)) ∧
      (x.1 ∈ Ω → (G' x.1).xb ∈ supF (opSupp x.2) ∧ (G' x.1).zb ∈ supF (opSupp x.2) ∧
        (G' x.1).xa ∈ supF (opSupp x.2) ∧ (G' x.1).za ∈ supF (opSupp x.2)))
    (hd : (starFam E σ).dCfg (IsLive E) (W'.sh p) =
      (gfr E G').sh ((starFam E σ).dCfg (IsLive E) p))
    (hs : ∀ i, dec ((starFam E σ).e i (W'.sh p) + f i) =
      xor (dec ((starFam E σ).e i p)) ((gfr E G').sBit i)) :
    V.mono ((starFam E σ).dCfg (IsLive E) p) *
        (starFam E σ).sgE 0 (flipped E (V.flip, V.pauli.x)) p =
      V.mono ((starFam E σ).dCfg (IsLive E) (W'.sh p)) *
        (starFam E σ).sgE f (flipped E (V.flip, V.pauli.x)) (W'.sh p) := by
  sorry

end QHam
