/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Span
import FTQCLean.FT.Tower.Coherent.Clifford.LiftStep

/-!
# Lemma 15.7: the Pauli frame of a run with Pauli faults

A run of a Clifford circuit in which every location is the ideal location between two Pauli
operators, with its cell flipped or not (`QHam.gpM`), is the ideal run moved by a Pauli frame:
its amplitude at a configuration is, up to a constant, a sign that is a character of the
configuration times the ideal amplitude at the configuration shifted by a fixed vector
(`QHam.exists_runC_gpM_eq`). The frame is computed by pushing the faults forward through the
locations with the binary symplectic calculus of
`FTQCLean.FT.Tower.Coherent.Clifford.LiftStep` (`QHam.gfr`):

* the bits of the Pauli operator before a location are added to the bits of the frame;
* a preparation or a measurement in the basis `Z` (in the basis `X`) flips its cell by the `X`
  bit (the `Z` bit) of its qubit and multiplies the value of its cell by the sign of the other
  bit; a preparation clears both bits of its qubit, a measurement clears the bit that gives the
  sign;
* a gate conjugates the bits, and its cell is flipped by the flip of the fault only;
* the bits of the Pauli operator after the location are added.

This is the Pauli frame of Section 14.4.2 (Lemma 14.5) for the amplitude vectors of Lemma 15.7.

## Main definitions

* `QHam.BFr`: a binary frame on configurations (flips and sign bits of the cells, `X` and `Z`
  bits of the qubits), with its shift `QHam.BFr.sh` and its sign `QHam.BFr.sgn`.
* `QHam.gStep`, `QHam.gRun`, `QHam.gfr`: the frame of a pattern of Pauli faults.

## Main statements

* `QHam.exists_runC_gpM_eq`: the run with Pauli faults is the ideal run moved by its frame.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Section 14.4.2; Lemma 14.5; Sections 6.1 and 6.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- **A binary frame on configurations**: the cells it flips, the cells whose value gives a
sign, and the `X` and `Z` bits of a Pauli operator on the qubits. -/
structure BFr (L Q : Type) where
  /-- The flipped cells. -/
  c : L → Bool
  /-- The cells whose value `1` gives the sign `-1`. -/
  a : L → Bool
  /-- The `X` bits: the flipped qubits. -/
  x : Q → F2
  /-- The `Z` bits: the qubits whose value `1` gives the sign `-1`. -/
  z : Q → F2

namespace BFr

variable {L Q : Type}

/-- The shift of the configurations by a frame. -/
def sh (W : BFr L Q) (p : Cfg L Q) : Cfg L Q :=
  (p.1 + W.c, p.2 + W.x)

/-- The sign of a frame at a configuration. -/
noncomputable def sgn [Fintype L] [Fintype Q] (W : BFr L Q) (p : Cfg L Q) : ℂ :=
  (∏ l, if W.a l && p.1 l then (-1 : ℂ) else 1) * F2.sign ℂ (W.z ⬝ᵥ p.2)

/-- The shift of a frame is an involution. -/
theorem sh_sh (W : BFr L Q) (p : Cfg L Q) : W.sh (W.sh p) = p := by
  obtain ⟨s, u⟩ := p
  refine Prod.ext ?_ ?_
  · funext l
    change s l + W.c l + W.c l = s l
    cases s l <;> cases W.c l <;> rfl
  · change u + W.x + W.x = u
    rw [add_assoc, F2.vec_add_self, add_zero]

end BFr

section Step

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

/-- **The frame step of a location with a Pauli fault**, for a location with basis `β`,
Hadamard flag `h` and phase flag `ph`: from the bits of the frame before the location, the
bits after it, the flip of its cell and the sign bit of its cell. -/
def gStep (β h ph : Bool) (op : Op Q) (g : GFault Q) (w : (Q → F2) × (Q → F2)) :
    ((Q → F2) × (Q → F2)) × Bool × Bool :=
  let w₁ : (Q → F2) × (Q → F2) := (w.1 + g.xb, w.2 + g.zb)
  let r : ((Q → F2) × (Q → F2)) × Bool × Bool :=
    match op with
    | .prep q => ((Function.update w₁.1 q 0, Function.update w₁.2 q 0),
        F2.toBool (if β then w₁.2 q else w₁.1 q), F2.toBool (if β then w₁.1 q else w₁.2 q))
    | .meas q => ((if β then (Function.update w₁.1 q 0, w₁.2)
          else (w₁.1, Function.update w₁.2 q 0)),
        F2.toBool (if β then w₁.2 q else w₁.1 q), F2.toBool (if β then w₁.1 q else w₁.2 q))
    | .cnot c t _ => ((if β then cxz t c w₁ else cxz c t w₁), false, false)
    | .wait q => ((if ph then sxz q w₁ else if h then hxz q w₁ else w₁), false, false)
  ((r.1.1 + g.xa, r.1.2 + g.za), xor r.2.1 g.flip, r.2.2)

/-- **The frame of a pattern of Pauli faults along a program**, from a given frame. -/
def gRun (β h ph : L → Bool) (G : L → GFault Q) : List (L × Op Q) → BFr L Q → BFr L Q
  | [], W => W
  | y :: P, W =>
    gRun β h ph G P
      ⟨Function.update W.c y.1 (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).2.1,
        Function.update W.a y.1 (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).2.2,
        (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).1.1,
        (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).1.2⟩

end Step

/-- **The Pauli frame of a run with Pauli faults** (Section 14.4.2): the frame of the pattern
`G` along the program of `D`, from the trivial frame. -/
def gfr (D : STower.Circuit Out) (G : D.L → GFault D.Q) : BFr D.L D.Q :=
  gRun D.basis D.had D.ph G D.prog ⟨0, 0, 0, 0⟩

/-! ### A decidable instance: one qubit, a preparation of `|+⟩` and a measurement of `Z` -/

section Instance

/-- The program of the instance: the preparation `0` and the measurement `1` of one qubit. -/
def instProg : List (Fin 2 × Op (Fin 1)) := [(0, .prep 0), (1, .meas 0)]

/-- The bases of the instance: the preparation in the basis `X`, the measurement in the basis
`Z`. -/
def instBasis : Fin 2 → Bool := ![true, false]

/-- The fault after the preparation with the bits `x`, `z`. -/
def instFault (x z : F2) : Fin 2 → GFault (Fin 1) :=
  ![⟨0, 0, fun _ => x, fun _ => z, false⟩, GFault.one _]

/-- An `X` fault after the preparation flips the cell of the measurement and the qubit, with
no sign. -/
example : (gRun instBasis (fun _ => false) (fun _ => false) (instFault 1 0) instProg
    ⟨0, 0, 0, 0⟩).c 1 = true ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 1 0) instProg
      ⟨0, 0, 0, 0⟩).a 1 = false ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 1 0) instProg
      ⟨0, 0, 0, 0⟩).x 0 = 1 := by
  decide

/-- A `Z` fault after the preparation gives the sign of the cell of the measurement, flips
nothing and leaves no bit on the qubit. -/
example : (gRun instBasis (fun _ => false) (fun _ => false) (instFault 0 1) instProg
    ⟨0, 0, 0, 0⟩).c 1 = false ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 0 1) instProg
      ⟨0, 0, 0, 0⟩).a 1 = true ∧
    (gRun instBasis (fun _ => false) (fun _ => false) (instFault 0 1) instProg
      ⟨0, 0, 0, 0⟩).z 0 = 0 := by
  decide

end Instance

/-! ### The run with Pauli faults -/

/-! ### The push of a frame through the locations -/

section Push

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

open PFrame Matrix in
/-- **The frame push through a location, with two instruments**: if the frame is clean at the
cell of the location and `K' b π = ν b (π' K (b + a))` for both outcomes `b`, then the location
with the operators `K'` on the moved vector is the moved location with the operators `K`. -/
theorem slotC_act_pair {U : PFrame L Q} {l : L} (hU : U.Clean l)
    (K K' : Bool → Matrix (Q → F2) (Q → F2) ℂ) (a : Bool) (ν : Bool → ℂ)
    (π' : Pauli Q)
    (h : ∀ b, K' b * Pauli.toMatrix U.pauli = ν b • (Pauli.toMatrix π' * K (b + a)))
    (ξ : Cfg L Q → ℂ) : slotC l K' (U.act ξ) = (U.next l a ν π').act (slotC l K ξ) := by
  funext p
  obtain ⟨s, x⟩ := p
  rw [slotC_eq_mulVec, act, ph_next hU.2]
  simp only [act, slotC_eq_mulVec]
  rw [ph_update_of_clean hU.2]
  have e1 : (fun y => U.ph s * (Pauli.toMatrix U.pauli *ᵥ fun y' =>
      ξ (Function.update s l false + U.flip, y')) y) =
      U.ph s • (Pauli.toMatrix U.pauli *ᵥ fun y' =>
        ξ (Function.update (s + U.flip) l false, y')) := by
    funext y
    rw [update_add_of_false hU.1]
    rfl
  have e2 : (fun y => (K ((s + (U.next l a ν π').flip) l) *ᵥ fun y' =>
      ξ (Function.update (s + (U.next l a ν π').flip) l false, y')) y) =
      (K (s l + a) *ᵥ fun y' => ξ (Function.update (s + U.flip) l false, y')) := by
    have h1 : (s + (U.next l a ν π').flip) l = s l + a := by
      simp [next]
    have h2 : Function.update (s + (U.next l a ν π').flip) l false =
        Function.update (s + U.flip) l false := by
      funext l'
      by_cases h : l' = l
      · subst h
        simp
      · simp [next, Function.update_of_ne h]
    rw [h1, h2]
  rw [e1, e2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h (s l),
    Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring_nf
  rfl

end Push

section Step

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The frame step of an ideal location**, for a location with basis `β`, Hadamard flag `h`
and phase flag `ph`: from the bits before the location, the bits after it, the flip of its cell
and the sign bit of its cell. -/
def iStep (β h ph : Bool) (op : Op Q) (w : (Q → F2) × (Q → F2)) :
    ((Q → F2) × (Q → F2)) × Bool × Bool :=
  match op with
  | .prep q => ((Function.update w.1 q 0, Function.update w.2 q 0),
      F2.toBool (if β then w.2 q else w.1 q), F2.toBool (if β then w.1 q else w.2 q))
  | .meas q => ((if β then (Function.update w.1 q 0, w.2)
        else (w.1, Function.update w.2 q 0)),
      F2.toBool (if β then w.2 q else w.1 q), F2.toBool (if β then w.1 q else w.2 q))
  | .cnot c t _ => ((if β then cxz t c w else cxz c t w), false, false)
  | .wait q => ((if ph then sxz q w else if h then hxz q w else w), false, false)

omit [Fintype Q] in
/-- The frame step of a location with a Pauli fault is the step of the ideal location between
the two Pauli operators of the fault, with the flip of the fault. -/
theorem gStep_eq (β h ph : Bool) (op : Op Q) (g : GFault Q) (w : (Q → F2) × (Q → F2)) :
    gStep β h ph op g w =
      (((iStep β h ph op (w.1 + g.xb, w.2 + g.zb)).1.1 + g.xa,
        (iStep β h ph op (w.1 + g.xb, w.2 + g.zb)).1.2 + g.za),
        xor (iStep β h ph op (w.1 + g.xb, w.2 + g.zb)).2.1 g.flip,
        (iStep β h ph op (w.1 + g.xb, w.2 + g.zb)).2.2) := by
  cases op <;> rfl

/-- The `X` bits without the bit of `q`. -/
theorem update_eq_offQ_x (π : Pauli Q) (q : Q) : Function.update π.x q 0 = (offQ π q).x := by
  funext j
  rw [offQ_x, Function.update_apply]

/-- The `Z` bits without the bit of `q`. -/
theorem update_eq_offQ_z (π : Pauli Q) (q : Q) : Function.update π.z q 0 = (offQ π q).z := by
  funext j
  rw [offQ_z, Function.update_apply]

/-- **A measurement lets the operator through, possibly times the measured operator**, with
the sign of the outcome when it does. -/
theorem prj_push_sg (t : Bool) (q : Q) (π : Pauli Q) (γ b : Bool) :
    prj (Pauli.toMatrix (sq t q)) (F2.ofBool b) * Pauli.toMatrix π =
      F2.sign ℂ (F2.ofBool (γ && (b + F2.toBool (abit t π q)))) •
        (Pauli.toMatrix (if γ then π * sq t q else π) *
          prj (Pauli.toMatrix (sq t q)) (F2.ofBool (b + F2.toBool (abit t π q)))) := by
  cases γ
  · simp only [Bool.false_and, F2.ofBool_false, F2.sign_zero, one_smul, Bool.false_eq_true,
      ↓reduceIte]
    exact prj_push t π q b
  · simp only [Bool.true_and, ↓reduceIte]
    rw [prj_push, map_mul, Matrix.mul_assoc, mul_prj_self (sq_mul_self t q), Matrix.mul_smul,
      smul_smul, ← F2.sign_add, F2.add_self, F2.sign_zero, one_smul]

/-- **The push of a Pauli operator through an ideal location**: the bits after it, the flip of
its cell and its sign bit are those of `QHam.iStep`, and the phase of the value `b` of the cell
is the sign `(-1)^(s (b + c))` of the sign bit `s`, for some bit `c`. -/
theorem skraus_push (β h p d : Bool) (op : Op Q) (π : Pauli Q) :
    ∃ (c : Bool) (π₂ : Pauli Q), π₂.x = (iStep β h p op (π.x, π.z)).1.1 ∧
      π₂.z = (iStep β h p op (π.x, π.z)).1.2 ∧ ∀ b,
        skraus β h p d op 0 b * Pauli.toMatrix π =
          F2.sign ℂ (F2.ofBool ((iStep β h p op (π.x, π.z)).2.2 && (b + c))) •
            (Pauli.toMatrix π₂ *
              skraus β h p d op 0 (b + (iStep β h p op (π.x, π.z)).2.1)) := by
  cases op with
  | prep q =>
    have e : ∀ b, skraus β h p d (.prep q) 0 b = pkrS (!β) q b := fun b =>
      congrFun (skraus_prep β h p d q) b
    have hloc := pkrS_local (!β) q
    refine ⟨if β then false else F2.toBool (π.x q), offQ π q, (update_eq_offQ_x π q).symm,
      (update_eq_offQ_z π q).symm, fun b => ?_⟩
    simp only [e]
    rw [show Pauli.toMatrix π = _ from toMatrix_offQ π q]
    cases β
    · have e' : pkrS (!false) q = pkr (xq q) (zq q) := rfl
      rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) (ptriv_offQ π q),
        Matrix.mul_assoc, e', ← Matrix.mul_assoc (pkr _ _ b),
        pkr_mul_mpow_flip (pmatX_mul_self q) (xq_mul_zq q),
        pkr_mul_mpow_meas (pmatZ_mul_self q), Matrix.mul_smul]
      rfl
    · have e' : pkrS (!true) q = pkr (zq q) (xq q) := rfl
      rw [← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) (ptriv_offQ π q),
        Matrix.mul_assoc, e', ← Matrix.mul_assoc (pkr _ _ b),
        pkr_mul_mpow_meas (pmatX_mul_self q), Matrix.smul_mul,
        pkr_mul_mpow_flip (pmatZ_mul_self q) (zq_mul_xq q), Matrix.mul_smul]
      simp only [iStep, ↓reduceIte, Bool.add_false]
  | meas q =>
    have e : ∀ b, skraus β h p d (.meas q) 0 b = prj (Pauli.toMatrix (sq (!β) q)) (F2.ofBool b) :=
      fun b => congrFun (skraus_meas β h p d q) b
    obtain ⟨hx, hz⟩ := meas_xz β π q (iStep β h p (.meas q) (π.x, π.z)).1
      (F2.toBool (if β then π.x q else π.z q)) (by cases β <;> simp [iStep, F2.ofBool_decide])
      (fun j hj => by cases β <;> simp [iStep, Function.update_of_ne hj])
      (by cases β <;> simp [iStep])
    refine ⟨F2.toBool (abit (!β) π q), _, hx, hz, fun b => ?_⟩
    simp only [e]
    rw [prj_push_sg (!β) q π (F2.toBool (if β then π.x q else π.z q)) b]
    cases β <;> rfl
  | cnot c t hct =>
    obtain ⟨π'', hcomm, -, hxz⟩ := cnot_gate β hct π
    have e := skraus_cnot β h p d hct
    refine ⟨false, π'', congrArg Prod.fst hxz, congrArg Prod.snd hxz, fun b => ?_⟩
    have e' : ∀ b, skraus β h p d (.cnot c t hct) 0 b = _ := fun b => congrFun e b
    simp only [e', iStep, Bool.false_and, F2.ofBool_false, F2.sign_zero]
    exact unit_push hcomm b
  | wait q =>
    obtain ⟨π'', hcomm, -, hxz⟩ := wait_gate h p d q π
    have e := skraus_wait β h p d q
    refine ⟨false, π'', congrArg Prod.fst hxz, congrArg Prod.snd hxz, fun b => ?_⟩
    have e' : ∀ b, skraus β h p d (.wait q) 0 b = _ := fun b => congrFun e b
    simp only [e', iStep, Bool.false_and, F2.ofBool_false, F2.sign_zero]
    exact unit_push hcomm b

/-- **The push of a Pauli operator through a location with a Pauli fault**: the bits after
it, the flip of its cell and its sign bit are those of `QHam.gStep`, and the phase of the value
`b` of the cell is the sign `(-1)^(s (b + c))` of the sign bit `s`, for some bit `c`. -/
theorem gSand_push (β h p d : Bool) (op : Op Q) (g : GFault Q) (π : Pauli Q) :
    ∃ (c : Bool) (π' : Pauli Q), π'.x = (gStep β h p op g (π.x, π.z)).1.1 ∧
      π'.z = (gStep β h p op g (π.x, π.z)).1.2 ∧ ∀ b,
        gSand (fun b => skraus β h p d op 0 b) g b * Pauli.toMatrix π =
          F2.sign ℂ (F2.ofBool ((gStep β h p op g (π.x, π.z)).2.2 && (b + c))) •
            (Pauli.toMatrix π' *
              skraus β h p d op 0 (b + (gStep β h p op g (π.x, π.z)).2.1)) := by
  obtain ⟨c, π₂, hx, hz, hK⟩ := skraus_push β h p d op (⟨g.xb, g.zb, 0⟩ * π)
  have hw : ((⟨g.xb, g.zb, 0⟩ * π : Pauli Q).x, (⟨g.xb, g.zb, 0⟩ * π : Pauli Q).z) =
      (π.x + g.xb, π.z + g.zb) := by
    simp only [GenPauli.mul_x, GenPauli.mul_z, add_comm]
  rw [hw] at hx hz hK
  refine ⟨g.flip + c, ⟨g.xa, g.za, 0⟩ * π₂, ?_, ?_, fun b => ?_⟩
  · simp only [gStep_eq, GenPauli.mul_x, hx, add_comm]
  · simp only [gStep_eq, GenPauli.mul_z, hz, add_comm]
  · have e1 : ∀ x y z : Bool, x + y + z = x + (y + z) := by decide
    have e2 : ∀ x y z : Bool, x + y + z = x + xor z y := by decide
    simp only [gStep_eq, gSand, pmat]
    rw [Matrix.mul_assoc, ← map_mul, Matrix.mul_assoc, hK (b + g.flip), Matrix.mul_smul,
      ← Matrix.mul_assoc, ← map_mul, e1, e2]

end Step

section Run

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **A Pauli frame over a binary frame**: the same flips and bits, and on the value `b` of
every cell `l` the phase `(-1)^(a_l (b + k_l))` for some bits `k`. -/
def IsOver (U : PFrame L Q) (W : BFr L Q) : Prop :=
  U.flip = W.c ∧ U.pauli.x = W.x ∧ U.pauli.z = W.z ∧
    ∃ k : L → Bool, ∀ l b, U.cph l b = F2.sign ℂ (F2.ofBool (W.a l && (b + k l)))

/-- **The run with Pauli faults along a program is the ideal run moved by a Pauli frame over
the frame of the faults**, from any frame clean at the cells of the program. -/
theorem foldl_gSand_act (β h p d : L → Bool) (G : L → GFault Q)
    (M' M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ P : List (L × Op Q), (P.map Prod.fst).Nodup →
      (∀ x ∈ P, M x.1 = fun b => skraus (β x.1) (h x.1) (p x.1) (d x.1) x.2 0 b) →
      (∀ x ∈ P, M' x.1 = gSand (M x.1) (G x.1)) →
      ∀ (U : PFrame L Q) (W : BFr L Q) (ξ : Cfg L Q → ℂ), IsOver U W →
      (∀ l ∈ P.map Prod.fst, W.c l = false ∧ W.a l = false) →
      ∃ V : PFrame L Q, IsOver V (gRun β h p G P W) ∧
        P.foldl (fun ξ x => slotC x.1 (M' x.1) ξ) (U.act ξ) =
          V.act (P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ)
  | [], _, _, _, U, W, ξ, hU, _ => ⟨U, hU, rfl⟩
  | x :: P, hnd, hM, hM', U, W, ξ, ⟨hc, hx, hz, k, hk⟩, hcl => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hcl0 := hcl x.1 List.mem_cons_self
    have hclean : U.Clean x.1 := by
      refine ⟨hc ▸ hcl0.1, funext fun b => ?_⟩
      rw [hk, hcl0.2, Bool.false_and, F2.ofBool_false, F2.sign_zero]
    obtain ⟨c, π', hπx, hπz, hK⟩ :=
      gSand_push (β x.1) (h x.1) (p x.1) (d x.1) x.2 (G x.1) U.pauli
    rw [hx, hz] at hπx hπz hK
    have hK' : ∀ b, M' x.1 b * Pauli.toMatrix U.pauli =
        F2.sign ℂ (F2.ofBool ((gStep (β x.1) (h x.1) (p x.1) x.2 (G x.1) (W.x,
          W.z)).2.2 && (b + c))) •
          (Pauli.toMatrix π' *
            M x.1 (b + (gStep (β x.1) (h x.1) (p x.1) x.2 (G x.1) (W.x, W.z)).2.1)) := by
      intro b
      rw [hM' x List.mem_cons_self, hM x List.mem_cons_self]
      exact hK b
    simp only [List.foldl_cons]
    rw [slotC_act_pair hclean (M x.1) (M' x.1) _ _ π' hK' ξ]
    refine foldl_gSand_act β h p d G M' M P hnd.2 (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      (fun y hy => hM' y (List.mem_cons_of_mem _ hy)) _ _ _
      ⟨by simp only [PFrame.next, hc], hπx, hπz, Function.update k x.1 c, fun l b => ?_⟩
      fun l hl => ?_
    · by_cases hlx : l = x.1
      · subst hlx
        simp [PFrame.next]
      · simp [PFrame.next, Function.update_of_ne hlx, hk]
    · have hlx : l ≠ x.1 := fun e => hnd.1 (e ▸ hl)
      simp only [Function.update_of_ne hlx]
      exact hcl l (List.mem_cons_of_mem _ hl)

omit [DecidableEq L] in
/-- The trivial frame acts as the identity. -/
theorem pframe_act_one (ξ : Cfg L Q → ℂ) :
    (⟨0, fun _ _ => 1, 1⟩ : PFrame L Q).act ξ = ξ := by
  funext p
  simp [PFrame.act, PFrame.ph]

/-- The sign `(-1)^(a (s + k))` is the constant `(-1)^(a k)` times the sign `(-1)^(a s)`. -/
theorem sg_bf_and_add (a s k : Bool) :
    F2.sign ℂ (F2.ofBool (a && (s + k))) = F2.sign ℂ (F2.ofBool (a && k)) * (if a && s then -1 else
      1) := by
  cases a <;> cases s <;> cases k <;> simp [show (true + true : Bool) = false from rfl]

end Run

/-! ### The run with Pauli faults, continued -/

/-- **A run with Pauli faults is the ideal run moved by its Pauli frame** (Lemma 15.7,
eq. (15.63); Section 14.4.2): the amplitude of the run of `D` with the pattern `G` of Pauli
faults with flips is, up to a nonzero constant, the sign of the frame of `G` times the ideal
amplitude at the configuration shifted by the frame. -/
theorem exists_runC_gpM_eq (D : STower.Circuit Out) (G : D.L → GFault D.Q) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ p : Cfg D.L D.Q,
      runC D.prog (gpM D G) p =
        ε * ((gfr D G).sgn p * runC D.prog (idealM D) ((gfr D G).sh p)) := by
  obtain ⟨V, ⟨hc, hx, hz, k, hk⟩, hrun⟩ := foldl_gSand_act D.basis D.had D.ph D.dg G
    (gpM D G) (idealM D) D.prog D.nodup (fun x hx => idealM_eq D hx) (fun x _ => rfl)
    ⟨0, fun _ _ => 1, 1⟩ ⟨0, 0, 0, 0⟩ cfg0
    ⟨rfl, rfl, rfl, 0, fun _ _ => by
      change (1 : ℂ) = F2.sign ℂ (F2.ofBool (false && _))
      simp⟩ (fun _ _ => ⟨rfl, rfl⟩)
  rw [pframe_act_one] at hrun
  change runC D.prog (gpM D G) = V.act (runC D.prog (idealM D)) at hrun
  have hne : ∀ a : F2, F2.sign ℂ a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (F2.sign_mul_self
    (R := ℂ) a)
  refine ⟨(∏ l, F2.sign ℂ (F2.ofBool ((gfr D G).a l && k l))) *
    (Complex.I ^ V.pauli.phase.val * F2.sign ℂ ((gfr D G).z ⬝ᵥ (gfr D G).x)),
    mul_ne_zero (prod_ne_zero_iff.mpr fun l _ => hne _)
      (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (hne _)), fun p => ?_⟩
  rw [hrun, PFrame.act_eq_mono]
  have hsh : V.shiftE p = (gfr D G).sh p := by
    simp only [PFrame.shiftE, Equiv.coe_addRight, hc, hx]
    rfl
  have hph : V.ph p.1 = (∏ l, F2.sign ℂ (F2.ofBool ((gfr D G).a l && k l))) *
      ∏ l, (if (gfr D G).a l && p.1 l then (-1 : ℂ) else 1) := by
    simp only [PFrame.ph, hk, sg_bf_and_add, prod_mul_distrib]
    rfl
  have hsg : (-1 : ℂ) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val =
      F2.sign ℂ ((gfr D G).z ⬝ᵥ p.2) * F2.sign ℂ ((gfr D G).z ⬝ᵥ (gfr D G).x) := by
    rw [← F2.sign_add, hz, hx, dotProduct_add]
    rfl
  simp only [PFrame.mono, hsh, hph, hsg, BFr.sgn]
  ring


end QHam
