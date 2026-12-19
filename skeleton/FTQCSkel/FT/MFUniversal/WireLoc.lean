/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneFTECProj
import FTQCSkel.FT.MFUniversal.WireCoherent

/-!
# Locations of circuits with classical wires (Section 15.3.1)

Gottesman, Section 15.3.1: the classical processing of a fault-tolerant protocol becomes a
circuit without measurement acting on classical data. This file lists the locations of such
circuits on wires `W`, each a qubit or a bit, with their ideal channels on the register
`W → F2`:

* `idle S`, `cnot a b`, `had a`, `prep S ζ` on qubits (waiting, `CNOT`, Hadamard gate,
  preparation of the qubits `S` in the state `ζ`);
* `hold S`, `reset c`, `bgate S g` on bits (waiting, reset to `0`, a reversible gate);
* `copy q c` (the `CNOT` from the qubit `q` onto the bit `c`) and `cpauli S q a b` (the Pauli
  `X^{a s} Z^{b s}` on the qubit `q` for the value `s` of the bits `S`).

The ideal channel of a location has one Kraus operator for every value of the data it reads:
`U P_s` for the gates, `P_s` the projector on the value `s` of the bits of the location (and of
the copied qubit), and `|ζ⟩⟨x|` for the preparations and resets. A location that is coherently
ideal for this channel (`KFam.CohIdealOn`) is the gate `U` up to operators diagonal in these
values; nothing is dephased.

## Main definitions

* `Wire.Lab`, `Wire.projOn`, `Wire.labFam`, `Wire.eraseFam`: labels and labelled channels.
* `WLoc`, `WLoc.fam`, `WLoc.supp`, `WLoc.Ok`, `WLoc.map`.

## Main statements

* `WLoc.isProj_fam`, `WLoc.fam_local`: the ideal channels are projective instruments acting on
  the wires of their locations.
* `WLoc.spanLE_liftK_map`, `WLoc.supp_map`, `WLoc.ok_map`: locations placed on other wires.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh

namespace Wire

variable {W W' : Type}

/-- **The values of the wires of `D`**: configurations vanishing outside `D`. -/
abbrev Lab (D : Finset W) : Type := {s : W → F2 // ∀ w, w ∉ D → s w = 0}

/-- The value of the wires of `D` in the configuration `σ`. -/
def labOf (D : Finset W) [DecidablePred (· ∈ D)] (σ : W → F2) : Lab D :=
  ⟨fun w => if w ∈ D then σ w else 0, fun _ hw => by simp only [hw, ↓reduceIte]⟩

/-- The values of the wires `ι '' S` from the values of the wires `S`. -/
noncomputable def labPush (ι : W ↪ W') (S : Finset W) (s : Lab S) : Lab (S.map ι) :=
  ⟨Function.extend ι s.val 0, fun w' hw' => by
    by_cases h : ∃ w, ι w = w'
    · obtain ⟨w, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact s.property w fun hw => hw' (Finset.mem_map_of_mem ι hw)
    · rw [Function.extend_apply' _ _ _ h]
      rfl⟩

/-- The values of the wires `S` from the values of the wires `ι '' S`. -/
def labPull (ι : W ↪ W') (S : Finset W) (s : Lab (S.map ι)) : Lab S :=
  ⟨s.val ∘ ι, fun w hw => s.property (ι w) fun h => hw (by simpa using h)⟩

/-- The values of the wires `S` and of the wires `ι '' S` correspond. -/
noncomputable def labEquiv (ι : W ↪ W') (S : Finset W) : Lab S ≃ Lab (S.map ι) where
  toFun := labPush ι S
  invFun := labPull ι S
  left_inv s := Subtype.ext (funext fun w => ι.injective.extend_apply _ _ _)
  right_inv s := Subtype.ext (funext fun w' => by
    by_cases h : ∃ w, ι w = w'
    · obtain ⟨w, rfl⟩ := h
      exact ι.injective.extend_apply _ _ _
    · refine (Function.extend_apply' _ _ _ h).trans (s.property w' fun hw' => h ?_).symm
      obtain ⟨w, -, hw⟩ := Finset.mem_map.1 hw'
      exact ⟨w, hw⟩)

variable [Fintype W] [DecidableEq W]

/-- **The projector on the value `s` of the wires of `D`.** -/
def projOn (D : Finset W) (s : Lab D) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.diagonal fun σ => if labOf D σ = s then 1 else 0

/-- **The gate `U` reading the wires of `D`**: the Kraus operators `U P_s`, one for every value
`s` of the wires of `D`. -/
def labFam (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W) : KFam (W → F2) :=
  ⟨Lab D, fun s => U * projOn D s⟩

/-- The Kraus operator `|ζ⟩⟨x|` on the wires of `S`. -/
def eraseOp (S : Finset W) (ζ : Lab S → ℂ) (x : Lab S) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun σ τ => if (∀ w, w ∉ S → σ w = τ w) ∧ labOf S τ = x then ζ (labOf S σ) else 0

/-- **The preparation of the wires of `S` in the state `ζ`**: the Kraus operators `|ζ⟩⟨x|`. -/
def eraseFam (S : Finset W) (ζ : Lab S → ℂ) : KFam (W → F2) :=
  ⟨Lab S, eraseOp S ζ⟩

/-- The single-qubit operator `e` on the wire `q`. -/
def on1 (q : W) (e : Matrix F2 F2 ℂ) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun σ τ => if ∀ w, w ≠ q → σ w = τ w then e (σ q) (τ q) else 0

/-- The Pauli matrix `X^a Z^b`. -/
def pauli1 (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun x y => if x = y + a then (if b = 1 ∧ y = 1 then -1 else 1) else 0

/-- The operator `P s` on the wire `q` for the value `s` of the wires of `S`. -/
def ctl1 (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ) : Matrix (W → F2) (W → F2) ℂ :=
  Matrix.of fun σ τ => if ∀ w, w ≠ q → σ w = τ w then P (labOf S τ) (σ q) (τ q) else 0

/-- The basis-state map of the `CNOT` from the wire `a` onto the wire `b`. -/
def cnotMap (a b : W) (σ : W → F2) : W → F2 :=
  Function.update σ b (σ b + σ a)

/-- The basis-state map of the gate `g` on the wires of `S`. -/
def bgMap (S : Finset W) (g : Equiv.Perm (Lab S)) (σ : W → F2) : W → F2 :=
  fun w => if w ∈ S then (g (labOf S σ)).val w else σ w

-- SKEL unit=g15.mw_loc size=M route=(U P_s)† U P_s = P_s; the P_s are orthogonal and sum to 1
/-- **A unitary gate reading wires is a projective instrument.** -/
theorem isProj_labFam {U : Matrix (W → F2) (W → F2) ℂ} (hU : Uᴴ * U = 1) (D : Finset W) :
    (labFam U D).IsProj := by
  sorry

-- SKEL unit=g15.mw_loc size=M route=entrywise: G_x† G_x' = ‖ζ‖² |x⟩⟨x'| on S, identity elsewhere
/-- **The preparation of wires in a normalized state is a projective instrument.** -/
theorem isProj_eraseFam (S : Finset W) {ζ : Lab S → ℂ} (hζ : ∑ s, Complex.normSq (ζ s) = 1) :
    (eraseFam S ζ).IsProj := by
  sorry

end Wire

open Wire

/-- **The locations of a circuit with classical wires** (Gottesman, Section 15.3.1), on wires
`W` each of which is a qubit or a bit (`WLoc.Ok`). -/
inductive WLoc (W : Type)
  /-- The qubits of `S` wait. -/
  | idle (S : Finset W)
  /-- The bits of `S` wait. -/
  | hold (S : Finset W)
  /-- The `CNOT` from the qubit `a` to the qubit `b`. -/
  | cnot (a b : W)
  /-- The Hadamard gate on the qubit `a`. -/
  | had (a : W)
  /-- The preparation of the qubits of `S` in the state `ζ`. -/
  | prep (S : Finset W) (ζ : Lab S → ℂ)
  /-- The reset of the bit `c` to `0`. -/
  | reset (c : W)
  /-- The `CNOT` from the qubit `q` onto the bit `c`. -/
  | copy (q c : W)
  /-- The reversible gate `g` on the bits of `S`. -/
  | bgate (S : Finset W) (g : Equiv.Perm (Lab S))
  /-- The Pauli `X^{a s} Z^{b s}` on the qubit `q` for the value `s` of the bits of `S`. -/
  | cpauli (S : Finset W) (q : W) (a b : Lab S → F2)

namespace WLoc

variable {W W' : Type}

/-- **The wires of a location.** -/
def supp [DecidableEq W] : WLoc W → Finset W
  | idle S => S
  | hold S => S
  | cnot a b => {a, b}
  | had a => {a}
  | prep S _ => S
  | reset c => {c}
  | copy q c => {q, c}
  | bgate S _ => S
  | cpauli S q _ _ => insert q S

/-- **The location is well typed** for the set `bit` of bits: quantum gates act on qubits,
classical gates on bits, a copy goes from a qubit onto a bit, a controlled Pauli is controlled
by bits and acts on a qubit; the two qubits of a `CNOT` differ and a prepared state is
normalized. -/
def Ok [Fintype W] [DecidableEq W] (bit : W → Bool) : WLoc W → Prop
  | idle S => ∀ w ∈ S, bit w = false
  | hold S => ∀ w ∈ S, bit w = true
  | cnot a b => a ≠ b ∧ bit a = false ∧ bit b = false
  | had a => bit a = false
  | prep S ζ => (∀ w ∈ S, bit w = false) ∧ ∑ s, Complex.normSq (ζ s) = 1
  | reset c => bit c = true
  | copy q c => bit q = false ∧ bit c = true
  | bgate S _ => ∀ w ∈ S, bit w = true
  | cpauli S q _ _ => (∀ w ∈ S, bit w = true) ∧ bit q = false

/-- **The ideal channel of a location**, with one Kraus operator for every value of the data it
reads: the bits of the location, and the qubit of a copy. -/
noncomputable def fam [Fintype W] [DecidableEq W] : WLoc W → KFam (W → F2)
  | idle _ => labFam 1 ∅
  | hold S => labFam 1 S
  | cnot a b => labFam (DepthOne.permM (cnotMap a b)) ∅
  | had a => labFam (on1 a hadM) ∅
  | prep S ζ => eraseFam S ζ
  | reset c => eraseFam {c} fun s => if s.val c = 0 then 1 else 0
  | copy q c => labFam (DepthOne.permM (cnotMap q c)) {q, c}
  | bgate S g => labFam (DepthOne.permM (bgMap S g)) S
  | cpauli S q a b => labFam (ctl1 S q fun s => pauli1 (a s) (b s)) S

/-- **The location placed on the wires `ι w`.** -/
noncomputable def map (ι : W ↪ W') : WLoc W → WLoc W'
  | idle S => idle (S.map ι)
  | hold S => hold (S.map ι)
  | cnot a b => cnot (ι a) (ι b)
  | had a => had (ι a)
  | prep S ζ => prep (S.map ι) fun s => ζ (labPull ι S s)
  | reset c => reset (ι c)
  | copy q c => copy (ι q) (ι c)
  | bgate S g => bgate (S.map ι) ((labEquiv ι S).permCongr g)
  | cpauli S q a b => cpauli (S.map ι) (ι q) (fun s => a (labPull ι S s))
      fun s => b (labPull ι S s)

variable [Fintype W] [DecidableEq W]

-- SKEL unit=g15.mw_loc size=M route=cases; isProj_labFam with the unitarity of each gate
/-- **The ideal channel of a well-typed location is a projective instrument.** -/
theorem isProj_fam {bit : W → Bool} {k : WLoc W} (h : k.Ok bit) : k.fam.IsProj := by
  sorry

-- SKEL unit=g15.mw_loc size=M route=cases; each gate and each P_s is supported; IsSupportedOn.mul
/-- **The Kraus operators of the ideal channel of a location act on its wires.** -/
theorem fam_local (k : WLoc W) (a : k.fam.idx) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (k.fam.op a) k.supp := by
  sorry

/-- A transition of a Kraus operator of a location changes only wires of the location. -/
theorem apply_off_supp (k : WLoc W) (a : k.fam.idx) {x y : W → F2} (h : k.fam.op a y x ≠ 0)
    {w : W} (hw : w ∉ k.supp) : y w = x w := by
  by_contra hne
  exact h ((k.fam_local a).1 y x ⟨w, hw, hne⟩)

omit [Fintype W] in
theorem supp_map [DecidableEq W'] (ι : W ↪ W') (k : WLoc W) :
    (k.map ι).supp = k.supp.map ι := by
  cases k <;> simp [map, supp, Finset.map_insert]

variable [Fintype W'] [DecidableEq W']

-- SKEL unit=g15.mw_loc size=S route=cases; membership in S.map ι; the sum over labEquiv ι S
/-- A well-typed location placed on other wires is well typed, if `ι` maps qubits to qubits
and bits to bits. -/
theorem ok_map (ι : W ↪ W') {bit : W → Bool} {bit' : W' → Bool} (hb : ∀ w, bit' (ι w) = bit w)
    {k : WLoc W} (h : k.Ok bit) : (k.map ι).Ok bit' := by
  sorry

-- SKEL unit=g15.mw_loc size=L route=cases; liftI of each gate and of P_s, labels through labEquiv
/-- **The ideal channel of a location placed on other wires**: every Kraus operator of the
channel of the location, placed on the wires `ι w`, is a Kraus operator of the channel of the
placed location. -/
theorem spanLE_liftK_map (ι : W ↪ W') (k : WLoc W) :
    KFam.SpanLE (liftK ι k.fam) (k.map ι).fam := by
  sorry

end WLoc

end HilbertMB
