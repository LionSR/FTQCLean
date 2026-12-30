/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.Machine.Transport.RailProgram
import FTQCLean.Machine.Transport.CatInstrument

/-!
# Selective memory instrument on the paired array

The first identity is on the full, untraced array for every primary
input. The second traces out both registers and applies the Pauli
frame associated with the recorded comparison and readout bits.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
open PermutationCat.Quantum (evolve evolve_succ)

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Contacts Cat.Cells
open Cat.Timeline (select select_iso select_entry select_projector)
open Cat.Instrument (Raw update syndrome sector)

section Registers

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem fresh_aux (y : B → F2) :
    initAncilla .inl (Sum.elim (0 : A → F2) y) = (select A y)ᴴ := by
  have he (d : A → F2) : fill .inl (Sum.elim 0 y) d = Sum.elim d y := by
    funext i
    rcases i with i | i
    · exact (Function.Embedding.inl (α := A) (β := B)).injective.extend_apply d _ i
    · rw [fill, Function.extend_apply' _ _ _ (by simp)]
      rfl
  ext x d
  simp [initAncilla, select, Matrix.one_apply, he, eq_comm]

theorem project (z y : B → F2) :
    select A z * (select A y)ᴴ = if z = y then 1 else 0 := by
  by_cases h : z = y
  · subst z
    rw [ite_eq_left rfl, select_iso]
  rw [ite_eq_right h]
  ext u v
  have hne : Sum.elim u z ≠ Sum.elim v y := fun e => h (funext fun i => congrFun e (.inr i))
  simpa [hne, Matrix.one_apply] using select_entry 1 z y u v

theorem restored {n : ℕ} {G : Fin n → FlatCircuit A}
    {L : Fin n → List (Quantum.Op (A ⊕ B))}
    {fresh : B → F2} (h : ∀ i, Carries (zeroOp (G i)) (L i) fresh) :
    evolve (fun i => total (L i)) * (select A fresh)ᴴ =
      (select A fresh)ᴴ * zeroOp (Cat.layers G) := by
  induction n with
  | zero =>
    change 1 * _ = _ * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    rw [evolve_succ, layers_succ, zeroOp_append, Matrix.mul_assoc, h 0,
      ← Matrix.mul_assoc, ih (G := fun i => G i.succ) (L := fun i => L i.succ)
        (fun i => h _), Matrix.mul_assoc]

end Registers

variable {J K Q V : Type} {s nx nz : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}

set_option synthInstance.maxSize 2048

local notation "A" => Register J K Q V s
variable {σ₀ : Supply Q (Tips J K V) s}

local notation "B" => σ₀.Atom

namespace Program

variable (L : Program D τ cx cz σ₀)

def evolution := evolve fun i => total (L.stage i)

theorem reset :
    total L.back * L.evolution * (select A σ₀.fresh)ᴴ =
      (select A σ₀.fresh)ᴴ * zeroOp (Cat.Array.unitaryPart D.p τ D.a D.b cx cz) := by
  rw [← gates_eq, ← restored L.ideal, evolution, Spectators.evolve_last,
    Spectators.evolve_last (fun i => total (L.stage i ++ ending s L.back i)),
    ← Matrix.mul_assoc (total L.back)]
  simp only [ending, Fin.snoc_last, Fin.snoc_castSucc, List.append_nil, total_append]

def branch (y : Raw J K V s) :=
  total L.back * detector Q B y * L.evolution * (select A σ₀.fresh)ᴴ

theorem returns (y : Raw J K V s) :
    L.branch y = (select A σ₀.fresh)ᴴ *
      (Cat.Array.program D.p τ D.a D.b cx cz).branchOp
        (Cat.Array.outcomes D.p τ D.a D.b cx cz y) := by
  let m := Cat.Array.unitaryPart D.p τ D.a D.b cx cz
  let r := readoutLayer (auxiliary Q (W (Tips J K V) s))
  change L.branch y = _ * (m ++ r).branchOp
    ((FlatCircuit.splitRecord m r).symm (0, bits _ (Sum.elim 0 y)))
  rw [branch, (L.commutes y).eq, Matrix.mul_assoc (detector Q B y),
    Matrix.mul_assoc (detector Q B y),
    L.reset, detector, ← Matrix.mul_assoc, select_lift, select_projector,
    FlatCircuit.branchOp_splitRecord_symm, Matrix.mul_assoc]
  rfl


/-- A row resolving the recorded bits and the two registers which
are traced out at the end. The only control using these bits in the
ideal instrument is the classical Pauli frame. -/
def data (y : Raw J K V s) (w : B → F2) (z : Raw J K V s) : Quantum.Op Q :=
  select Q z * (select A w * (L.branch y * initAncilla .inl 0))

theorem data_eq (hτ : ∀ j, τ j ≠ j) (y : Raw J K V s) (w : B → F2) (z : Raw J K V s) :
    L.data y w z = if w = σ₀.fresh ∧ z = y then Cat.Array.data D.p τ D.a D.b cx cz y else 0 := by
  rw [data, L.returns, Matrix.mul_assoc _ _ (initAncilla .inl 0),
    Cat.Array.branch_data _ _ _ _ _ _ hτ, fresh_aux, ← Matrix.mul_assoc (select A w), project]
  by_cases h : w = σ₀.fresh
  · rw [ite_eq_left h, Matrix.one_mul, ← Matrix.mul_assoc, project]
    by_cases hz : z = y <;> simp [h, hz]
  · simp [h]

/-- Every matrix, every syndrome, with both discarded registers summed
out. No return to a designated word is required by this map. -/
theorem projective (hτ : ∀ j, τ j ≠ j) (σ : J ⊕ K → F2) (ρ : Quantum.Op Q) :
    ∑ y ∈ univ.filter (fun y => syndrome D.p D.a D.B y = σ),
      ∑ w, ∑ z, update D.p D.a D.b y * L.data y w z * ρ *
        (update D.p D.a D.b y * L.data y w z)ᴴ = sector D.A D.B σ * ρ * sector D.A D.B σ := by
  have hAB : D.A * D.Bᵀ = 0 := by
    ext j k
    exact congrFun (D.z_safe k).1 j
  rw [← Instrument.selective _ _
    (Instrument.factor_corrected D.p τ D.a D.b cx cz D.hp hτ hAB)
    (Instrument.complete_corrected D.p τ D.a D.b cx cz hτ) σ ρ]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single σ₀.fresh]
  · rw [sum_eq_single y]
    · simp only [L.data_eq hτ, and_self, ite_true, Instrument.corrected]
    · intro z _ hz
      simp [L.data_eq hτ, hz]
    · simp
  · intro w _ hw
    simp [L.data_eq hτ, hw]
  · simp

end Program

end

end AtomArray.Transport.Rail
