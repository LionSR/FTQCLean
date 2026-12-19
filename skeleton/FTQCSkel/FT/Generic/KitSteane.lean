/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitProtocol
import FTQCSkel.FT.Generic.KitSteaneEC
import FTQCSkel.FT.Generic.KitSteaneGate
import FTQCSkel.FT.Generic.KitSteanePrep
import FTQCSkel.FT.Generic.KitSteaneInj

/-!
# Theorem 14.7 for the Steane code, through the gadget kit

The Steane kit without the injection shape is fault tolerant for `t = 1`, so every tower of
circuits over its alphabet (preparations, Hadamards, `CNOT`s, measurements in the bases `Z` and
`X`, classically controlled Paulis and phases) compiled from it tolerates block-local CP noise
below the threshold of eq. (14.61) for `A = 2 * 2 * 226 + 106 = 1010`. With the injection
shape, the kit is fault tolerant with the injection fragile, and one level maps the rates of
the ordinary locations and of the injections by `fragStep`.

## Main statements

* `SteaneKit.steane_isFT`: **the Steane kit is fault tolerant**.
* `SteaneKit.steane_toleratesRate`: **Theorem 14.7 for the Steane kit**.
* `SteaneKit.steane_isFTF`, `steane_profileReducesF`: the Steane kit with injections.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 13.1, 13.3, 13.5, Theorems 14.6, 14.7,
Section 14.7.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit

variable {u : Prop}

/-- The gadgets of the shapes other than the injection are fault tolerant. -/
theorem steane_gad : ∀ (σ : SSh u), isInj σ = false → ∀ p : (alphabet u).P σ,
    (steaneKit u).GadFTAt 1 σ p
  | .prep, _, p => steane_prep p
  | .had, _, p => steane_had p
  | .cx, _, p => steane_cx p
  | .measZ, _, p => steane_measZ p
  | .measX, _, p => steane_measX p
  | .pauli, _, p => steane_pauli p
  | .phase, _, p => steane_phase p

/-- **The Steane kit with injections is fault tolerant with the injection fragile**
(Gottesman, Definition 10.5, Section 13.5, `t = 1`). -/
theorem steane_isFTF : (steaneKit u).IsFTF 1 (isInj (u := u)) where
  ec := steane_ecFT
  gad := steane_gad
  gad0
    | .inj h, _, p => steane_inj h p

/-- **The Steane kit without injections is fault tolerant** (Gottesman, Definition 10.5 with
Definitions 10.10–10.18, `t = 1`). -/
theorem steane_isFT (hu : ¬u) : (steaneKit u).IsFT 1 where
  ec := steane_ecFT
  gad
    | .inj h, _ => absurd h hu
    | .prep, p => steane_prep p
    | .had, p => steane_had p
    | .cx, p => steane_cx p
    | .measZ, p => steane_measZ p
    | .measX, p => steane_measX p
    | .pauli, p => steane_pauli p
    | .phase, p => steane_phase p

/-- The number of locations of an exRec of the Steane kit is at most `1010`. -/
theorem steane_exRec_bound :
    2 * (steaneKit u).amax * ((steaneKit u).ne + 2) + (steaneKit u).glen = 1010 := by
  norm_num [steaneKit]

/-- **Theorem 14.7 for the Steane code, through the gadget kit** (Gottesman, Theorem 14.7,
p. 274, with the gadgets of Chapters 12 and 13): every tower of circuits over the qubit
alphabet without injection, compiled from the Steane kit, tolerates block-local CP noise of
every rate below the threshold of eq. (14.61) for `A = 1010` and `t = 1`. -/
theorem steane_toleratesRate (hu : ¬u) {Out : Type} [Fintype Out] [DecidableEq Out]
    (s : KSpec (alphabet u) Out) (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => ((1010 : ℕ).choose r : ℝ)) 1 1010) :
    ToleratesRate I
      (fun k => (((steaneKit u).protocol (steane_isFT hu)).toConcatProtocol.circuit
          (((steaneKit u).protocol (steane_isFT hu)).toConcatProtocol.level s k)).noisyViewAny
        (((steaneKit u).protocol (steane_isFT hu)).toConcatProtocol.layout
          (((steaneKit u).protocol (steane_isFT hu)).toConcatProtocol.level s k)).blk) p :=
  (steaneKit u).toleratesRate (steane_isFT hu) le_rfl s I hp0 (by
    rw [steane_exRec_bound]
    exact hp)

/-- **One level of the Steane kit with injections maps the two rates by `fragStep`**
(Gottesman, Theorem 14.6 with two kinds of locations, Section 14.7.6): the ordinary locations
to `C r ^ 2`, the injections to `r' + 106 r + C r ^ 2`, `C` the number of pairs among `1010`
locations. -/
theorem steane_profileReducesF {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
    [Nonempty B] [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]
    (C : ACircuit (alphabet u) n B M Out) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I (((steaneKit u).compile C).cm.noisyViewAny ((steaneKit u).compile C).blk)
      (C.cm.noisyViewAny C.layout.blk) (fun x => isInj (((steaneKit u).compile C).prog.sh x))
      (fun j => isInj (C.prog.sh j)) r (fragStep ((1010 : ℕ).choose (1 + 1)) (106 : ℕ) 1 r) := by
  have h := (steaneKit u).profileReducesF C steane_isFTF isInj_ec isInj_gsh card_isInj_gsh I hr
  rw [steane_exRec_bound] at h
  exact h

end SteaneKit

end HilbertMB
