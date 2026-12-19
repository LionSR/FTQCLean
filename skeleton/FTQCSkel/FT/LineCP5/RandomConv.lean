/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSLine
import FTQCLean.FT.Tower.CoherentCliffordLiftKit

/-!
# Binary symplectic paths through the SWAP conversion of a CSS circuit

Gottesman, Section 15.2.2 (p. 284): on a single line the `CNOT`s of a circuit `D` are routed by
SWAP gates (`CSSLine.conv`), and a fault of a SWAP location is charged to its parents
(`CSSLine.parents`): the location of `D` whose block it belongs to and a location of `D` next
to its occupant. For Lemma 15.7 in Gram form (Section 15.8.3) a spacetime stabilizer of `D`
avoiding the parents of a fault path must be lifted to a spacetime stabilizer of the converted
circuit avoiding the fault path. In binary symplectic form (`QCoh.SPath`) the lift is the path
itself, carried along by the SWAP gates: on the two sites of a faulty SWAP location the path of
`D` is trivial, on the moved qubit because the `CNOT` is avoided, on the occupant because the
location charged with it is avoided, or else (an occupant that is next prepared, without a
charged location) by hypothesis.

## Main definitions

* `QCoh.SPathZ`: a binary symplectic path that, in addition, is trivial before every location
  `y` on a set `Z y` of further qubits.
* `CSSLine.noAtt`: the occupants of the walk of a `CNOT` with no charged location.

## Main statements

* `QCoh.SPathZ.spath`, `QCoh.spathZ_of_frame`, `QCoh.spathZ_append`, `QCoh.SPathZ.mono`: the
  calculus of these paths.
* `CSSLine.spath_conv` (**the lift through the SWAP conversion**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.1, Section 15.2.2 (p. 284), Section 16.3, Section 15.8.3 (Lemma 15.7).
-/

open Finset

namespace QCoh

open CSSTower HTower STower

section PathZ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **A binary symplectic path with further trivial qubits**: a path along a program avoiding
the locations of `A` (`QCoh.SPath`) whose bits vanish, before every location `y`, on the qubits
of `Z y`. -/
def SPathZ (β h p : L → Bool) (A : Finset L) (Z : L × Op Q → Finset Q) :
    List (L × Op Q) → (Q → F2) × (Q → F2) → (Q → F2) × (Q → F2) → (L → Bool) → Prop
  | [], w, w', _ => w' = w
  | y :: P, w, w', F => (∀ q ∈ Z y, w.1 q = 0 ∧ w.2 q = 0) ∧
    if y.1 ∈ A then F y.1 = false ∧ (∀ q ∈ opSupp y.2, w.1 q = 0 ∧ w.2 q = 0) ∧
      SPathZ β h p A Z P w w' F
    else ∃ w₁, SStep (β y.1) (h y.1) (p y.1) y.2 w w₁ (F y.1) ∧ SPathZ β h p A Z P w₁ w' F

/-- A path with further trivial qubits is a path. -/
theorem SPathZ.spath {β h p : L → Bool} {A : Finset L} {Z : L × Op Q → Finset Q} :
    ∀ {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)} {F : L → Bool},
      SPathZ β h p A Z P w w' F → SPath β h p A P w w' F
  | [], _, _, _, h1 => h1
  | y :: P, w, w', F, h1 => by
    unfold SPathZ at h1
    unfold SPath
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.spath⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, hP.spath⟩

/-- The further trivial qubits can be reduced. -/
theorem SPathZ.mono {β h p : L → Bool} {A : Finset L} {Z Z' : L × Op Q → Finset Q}
    (hZ : ∀ y, Z' y ⊆ Z y) :
    ∀ {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)} {F : L → Bool},
      SPathZ β h p A Z P w w' F → SPathZ β h p A Z' P w w' F
  | [], _, _, _, h1 => h1
  | y :: P, w, w', F, h1 => by
    unfold SPathZ at h1 ⊢
    refine ⟨fun q hq => h1.1 q (hZ y hq), ?_⟩
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.mono hZ⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, hP.mono hZ⟩

/-- **Paths with further trivial qubits compose** along concatenated programs. -/
theorem spathZ_append (β h p : L → Bool) (A : Finset L) (Z : L × Op Q → Finset Q)
    (F : L → Bool) :
    ∀ (P P' : List (L × Op Q)) (w w' w'' : (Q → F2) × (Q → F2)),
      SPathZ β h p A Z P w w' F → SPathZ β h p A Z P' w' w'' F →
        SPathZ β h p A Z (P ++ P') w w'' F
  | [], P', w, w', w'', h1, h2 => by
    change w' = w at h1
    subst h1
    exact h2
  | y :: P, P', w, w', w'', h1, h2 => by
    rw [List.cons_append]
    unfold SPathZ at h1 ⊢
    refine ⟨h1.1, ?_⟩
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.2.1, h1.2.2.1, spathZ_append β h p A Z F P P' w w' w'' h1.2.2.2 h2⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, spathZ_append β h p A Z F P P' w₁ w' w'' hP h2⟩

-- SKEL unit=g15.lr_conv size=S route=induction on P with spath_frame on the head location
/-- **A path is trivial on the qubits it does not touch, if it starts so**: a path along a
program whose further qubits are trivial at the start and are not acted on by the program is a
path with these further trivial qubits. -/
theorem spathZ_of_frame (β h p : L → Bool) (A : Finset L) (Z : L × Op Q → Finset Q)
    (F : L → Bool) (P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2))
    (hP : SPath β h p A P w w' F)
    (hZ : ∀ y ∈ P, ∀ q ∈ Z y, (w.1 q = 0 ∧ w.2 q = 0) ∧ ∀ z ∈ P, q ∉ opSupp z.2) :
    SPathZ β h p A Z P w w' F := by
  sorry

end PathZ

end QCoh

namespace CSSLine

open QCoh
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

section Conv

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The occupants without a charged location**: for a `CNOT` at `y`, the qubits of its walk
with no location of the program charged with their error (`CSSLine.att` is empty); they are
erased (next prepared, or never used again) when the attribution condition holds. -/
noncomputable def noAtt (path : Q → Q → List Q) (P : List (L × Op Q)) (ok : L → L → Prop)
    (y : L × Op Q) : Finset Q :=
  match y.2 with
  | .cnot a b _ => (path a b).toFinset.filter fun w => att P ok y.1 w = ∅
  | _ => ∅

end Conv

variable {Out : Type}

-- SKEL unit=g15.lr_conv size=L route=induction on D.prog; a routed block permutes the sites
/-- **The lift of a binary symplectic path through the SWAP conversion** (Gottesman,
Sections 15.2.2 and 15.8.3). Let `D` be a CSS circuit converted along walks avoiding their
control, `Φ` a set of locations of the converted circuit, and `A` a set of locations of `D`
containing the parents of `Φ`. A binary symplectic path of `D` avoiding `A`, trivial at every
`CNOT` on the occupants of its walk that have no charged location, is a binary symplectic path
of the converted circuit avoiding `Φ` between the same bits; its flips are those of the path of
`D` at the main locations and none at the locations of the SWAP gates. -/
theorem spath_conv (D : Circuit Out) {path : D.Q → D.Q → List D.Q} (ok : D.L → D.L → Prop)
    (hpath : PathOK path D.prog) (Φ : Finset (conv D path).L) (A : Finset D.L)
    (hA : ∀ y ∈ Φ, parents D.prog ok y.val ⊆ A) {w w' : (D.Q → F2) × (D.Q → F2)}
    {F : D.L → Bool}
    (hD : SPathZ D.basis (fun _ => false) (fun _ => false) A (noAtt path D.prog ok) D.prog
      w w' F) :
    ∃ F' : (conv D path).L → Bool,
      SPath (conv D path).basis (fun _ => false) (fun _ => false) Φ (conv D path).prog w w' F' ∧
        (∀ l, F' (main D path l) = F l) ∧ ∀ y : (conv D path).L, y.val.2.isSome → F' y = false := by
  sorry

end CSSLine
