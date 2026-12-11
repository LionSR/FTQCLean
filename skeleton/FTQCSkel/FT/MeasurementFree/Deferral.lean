/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MeasurementFree.UnitaryModel

/-!
# Deferring the measurements of a level of the universal tower

Gottesman, Section 15.3.1 (p. 286-289). A level of the universal tower (`MTower.ILevel`) is a
Clifford circuit with preparations, measurements and waits whose gate (`I`, `H`, `S`, `S†`) is
chosen by a classical controller from the record. Its measurement-free form `MFU.mfOf` has one
more qubit per location, its cell. A measurement becomes a `CNOT` onto its cell (between two
Hadamard gates in the `X` basis); a preparation moves the old content of the qubit to its cell by
two `CNOT`s; a controlled wait becomes one multiplexed gate whose controls are the cells and whose
choice is the decoder of the level applied to the record held by the cells. No qubit is measured
or reset before the end.

The measurement-free circuit is compared with the level through the operators
`MFU.cqOf Ψ r`: the state of the qubits of the level on the event that the cells hold the record
`r`, the cells traced out.

## Main definitions

* `MFU.recOf`: the record held by the cells (the cells of the measurements).
* `MFU.selOf`: the single-qubit gate chosen by the flags of the level.
* `MFU.block`: the gates replacing one location; `MFU.mfOf`: the measurement-free circuit.
* `MFU.liftVec`: a state of the qubits of the level with all cells in `|0⟩`.
* `MFU.cqOf`: the state of the qubits of the level for a record held by the cells.

## Main statements

* `MFU.selOf_dec_congr`: the gate chosen at a location depends only on the record of the
  locations of smaller rank.
* `MFU.cqOf_block`: the gates replacing one location act on `cqOf` as the Kraus operators of the
  location, with a Pauli fault of the location that vanishes if the faults of its gates do.
-/

open Matrix Finset

namespace MFU

open CSSTower HTower STower ATower MTower

variable {Out : Type} {A : FCircuit Out} (lv : ILevel A)

/-- Whether the location `l` of the level is a measurement. -/
def isMeasAt (l : lv.B.L) : Bool :=
  lv.B.prog.any fun x => decide (x.1 = l) && isMeas x.2

/-- **The record held by the cells**: the bit of the cell of every measurement; `0` at the other
locations, whose cells are not read. -/
def recOf (u : lv.B.Q ⊕ lv.B.L → F2) : lv.B.L → Bool :=
  fun l => isMeasAt lv l && decide (u (Sum.inr l) = 1)

/-- **The gate of a wait location** on the logical record `κ`: `S` or `S†` if the phase flag is
set, else `H` if the Hadamard flag is set, else the identity. -/
def selOf (κ : A.C.L → Bool) (l : lv.B.L) : G1 :=
  if lv.phK κ l then (if lv.B.dg l then .sdg else .s) else if lv.hadK κ l then .h else .id

/-- The cells, as a set of qubits of the measurement-free circuit. -/
def cells : Finset (lv.B.Q ⊕ lv.B.L) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

/-- The record held by the cells depends only on the cells. -/
theorem recOf_congr {u v : lv.B.Q ⊕ lv.B.L → F2} (h : ∀ q ∈ cells lv, u q = v q) :
    recOf lv u = recOf lv v := by
  funext l
  have := h (Sum.inr l) (by simp [cells])
  simp [recOf, this]

/-- **The controlled wait**: the gate chosen by the decoder of the level on the record held by
the cells, on the qubit `q`. -/
noncomputable def waitGate (l : lv.B.L) (q : lv.B.Q) : Gate (lv.B.Q ⊕ lv.B.L) :=
  .mux (cells lv) (fun u => selOf lv (lv.dec (recOf lv u)) l) (Sum.inl q)
    (fun _ _ h => by rw [recOf_congr lv h]) (by simp [cells])

/-- **The gates replacing the location `l`**, labelled `(l, 0)`, `(l, 1)`, `(l, 2)`:
a preparation moves the content of `q` to the cell of `l` (then `H` for `|+⟩`); a `CNOT` is a
`CNOT` (reversed in the `X` basis); a measurement copies `q` to the cell of `l` (between two
Hadamard gates in the `X` basis); a wait is the controlled wait. -/
noncomputable def block (l : lv.B.L) :
    Op lv.B.Q → List ((lv.B.L × Fin 3) × Gate (lv.B.Q ⊕ lv.B.L))
  | .prep q =>
    [((l, 0), .cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr),
      ((l, 1), .cx (Sum.inr l) (Sum.inl q) Sum.inr_ne_inl)] ++
      if lv.B.basis l then [((l, 2), .u1 .h (Sum.inl q))] else []
  | .cnot a c hac =>
    [((l, 0), if lv.B.basis l then .cx (Sum.inl c) (Sum.inl a) (by simpa using hac.symm)
      else .cx (Sum.inl a) (Sum.inl c) (by simpa using hac))]
  | .meas q =>
    if lv.B.basis l then
      [((l, 0), .u1 .h (Sum.inl q)), ((l, 1), .cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr),
        ((l, 2), .u1 .h (Sum.inl q))]
    else [((l, 0), .cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr)]
  | .wait q => [((l, 0), waitGate lv l q)]

/-- **The measurement-free form of a level**: the qubits of the level and one cell per location,
the blocks of the locations in order, the magic qubits `mg`, and as readout the logical readout
of the decoded record held by the cells. -/
noncomputable def mfOf (mg : Finset lv.B.Q) : Circuit Out where
  Q := lv.B.Q ⊕ lv.B.L
  L := lv.B.L × Fin 3
  prog := lv.B.prog.flatMap fun x => block lv x.1 x.2
  magic := mg.map ⟨Sum.inl, Sum.inl_injective⟩
  readout u := A.C.readout (lv.dec (recOf lv u))

/-- The state `ψ` of the qubits of the level, with all cells in `|0⟩`. -/
def liftVec (ψ : (lv.B.Q → F2) → ℂ) (u : lv.B.Q ⊕ lv.B.L → F2) : ℂ :=
  if ∀ l, u (Sum.inr l) = 0 then ψ fun q => u (Sum.inl q) else 0

/-- **The state of the qubits of the level on the record `r`**: the operator
`∑_c Ψ(·, c) Ψ(·, c)†` over the contents `c` of the cells that hold the record `r`. -/
noncomputable def cqOf (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ :=
  Matrix.of fun a b => ∑ c : lv.B.L → F2,
    if recOf lv (Sum.elim a c) = r then Ψ (Sum.elim a c) * star (Ψ (Sum.elim b c)) else 0

variable {lv}

/-- **The gate chosen at a location is causal**: it depends only on the record of the locations
whose owner has a smaller rank. -/
theorem selOf_dec_congr (hg : IGood A lv) (s : lv.B.L) {ρ ρ' : lv.B.L → Bool}
    (h : ∀ t, A.rk (lv.own t) < A.rk (lv.own s) → ρ t = ρ' t) :
    selOf lv (lv.dec ρ) s = selOf lv (lv.dec ρ') s := by
  have hf := hg.flags (lv.dec ρ) (lv.dec ρ') s fun i hi =>
    ILevel.dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi)
  simp [selOf, hf.1, hf.2]

variable (lv)

-- SKEL unit=g15.mfu_block size=L route=cases on op; push the faults of the gates to the end
/-- **One location, measurement-free**: let `op` be the location `l`, a measurement exactly when
its cell is read. There is a Pauli fault `f` of the location, zero unless one of the faults of the
gates of its block is nonzero, such that on every vector `Ψ` whose cell of `l` is `|0⟩` the block
acts on the states of the qubits of the level as the location with the fault `f`: the state on
the record `r` after the block is the sum over the outcomes `m` and the records `r₀` before it
(with `r₀ l = 0`) that give `r` of `K_m (cqOf Ψ r₀) K_m†`, `K_m` the Kraus operator of the
location with the flags chosen on the decoded record `r₀`. -/
theorem cqOf_block (l : lv.B.L) (op : Op lv.B.Q) (hop : isMeasAt lv l = isMeas op)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ f : Fault, (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l op) *ᵥ Ψ) r =
            ∑ m : Bool, ∑ r₀ : lv.B.L → Bool,
              if qupd l op (m + flipOf (lv.B.basis l) f) r₀ = r ∧ r₀ l = false then
                skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                    (lv.B.dg l) op f m * cqOf lv Ψ r₀ *
                  (skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                    (lv.B.dg l) op f m)ᴴ
              else 0 := by
  sorry

end MFU
