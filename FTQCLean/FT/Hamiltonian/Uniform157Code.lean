/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157SymFr
import FTQCLean.FT.Hamiltonian.Uniform157Exact
import FTQCLean.FT.Hamiltonian.Uniform157Fill

/-!
# Lemma 15.7: the stabilizers of the code fix the ideal run of the simulation

The ideal run of the Steane simulation is fixed by the stabilizers of the code on every data
block that has been prepared: after every block of the program (a gadget and its EC gadgets),
the `X` and the `Z` operators of the words of the simplex code on a prepared data block fix the
run (`QHam.act_code_prefix`). They come from the stabilizers of the encoders: through an EC
half and through a comparison of the verified preparation the operator is unchanged once the
stabilizers of the ancillas are added (the source bits of `QHam.xStep`).

The frames of the flips of the blocks of the \*-decoder (`QHam.flFrame`) fix the ideal run of
the simulation with waits: for the data block of a qubit this is the stabilizer of the code at
the end; for the cells of a measurement it is the stabilizer on the block before its coupling;
for the cells of the encoder of a preparation it is the stabilizer on the block that the
gadget replaces, or, at a first preparation in the basis `X`, the symmetry of the record of
`|0⟩` in the basis `X`.

## Main statements

* `QHam.act_code_prefix`: the stabilizers of the code fix the run after every block.
* `QHam.act_flFrame_data`: the frame of the flip of a data block fixes the run (the cells of
  the live locations are in `FTQCLean.FT.Hamiltonian.Uniform157CodeCells`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.67); Section 14.4.2; Sections 12.3 and 13.1.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The simplex code -/

/-- The words of the simplex code: the codewords of the Steane code of the logical value `0`. -/
def simplexWords : List W7 :=
  [0, ![true, false, true, false, true, false, true],
    ![false, true, true, false, false, true, true], ![true, true, false, false, true, true, false],
    ![false, false, false, true, true, true, true], ![true, false, true, true, false, true, false],
    ![false, true, true, true, true, false, false], ![true, true, false, true, false, false, true]]

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- Every codeword of the logical value `0` is a word of the simplex code. -/
theorem mem_simplexWords : ∀ w : W7, Exact w false → w ∈ simplexWords := by
  decide

-- The decision runs through the pairs of words of the simplex code.
set_option maxRecDepth 10000 in
/-- Two words of the simplex code overlap in an even number of positions. -/
theorem had_sum : ∀ w ∈ simplexWords, ∀ w' ∈ simplexWords,
    ((List.finRange 7).map fun j => if w j && w' j then (2 : ZMod 4) else 0).sum = 0 := by
  decide

/-- The phase `i` to the power of a bit. -/
def ph1 (b : Bool) : ZMod 4 := if b then 1 else 0

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The weight of a codeword of the logical value `0` is `0` modulo `4`. -/
theorem ph_sum : ∀ (s : Bool) (w : W7), Exact w false →
    ((List.finRange 7).map fun j => if s then -ph1 (w j) else ph1 (w j)).sum = 0 := by
  decide

section Pas

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **A clean pass along a program**: the operator `π` becomes `π'` along `P` with suitable source
bits, with no flip and no sign on any cell. -/
inductive Pas (β h p d : L → Bool) : List (L × Op Q) → Pauli Q → Pauli Q → Prop
  | nil (π : Pauli Q) : Pas β h p d [] π π
  | cons {y : L × Op Q} {P : List (L × Op Q)} {π π' π'' : Pauli Q} (g c : Bool) :
      xStep (β y.1) (h y.1) (p y.1) (d y.1) g y.2 π = (π', false, false, c) →
      Pas β h p d P π' π'' → Pas β h p d (y :: P) π π''

variable {β h p d : L → Bool}

omit [DecidableEq L] in
/-- Clean passes along two programs compose along their concatenation. -/
theorem Pas.append {P₁ P₂ : List (L × Op Q)} {π π' π'' : Pauli Q} :
    Pas β h p d P₁ π π' → Pas β h p d P₂ π' π'' → Pas β h p d (P₁ ++ P₂) π π''
  | .nil _, h₂ => h₂
  | .cons g c hy h₁, h₂ => .cons g c hy (h₁.append h₂)

/-- The exact frame along a program depends on the source bits of its cells only. -/
theorem xRun_congr {g g' : L → Bool} :
    ∀ (P : List (L × Op Q)) (W : XFr L Q), (∀ y ∈ P, g y.1 = g' y.1) →
      xRun β h p d g P W = xRun β h p d g' P W
  | [], _, _ => rfl
  | y :: P, W, hg => by
    simp only [xRun, hg y List.mem_cons_self]
    exact xRun_congr P _ fun z hz => hg z (List.mem_cons_of_mem _ hz)

/-- **A clean pass is an exact frame** with no flip and no sign, for some source bits. -/
theorem Pas.exists_xRun {P : List (L × Op Q)} {π π' : Pauli Q} (hP : Pas β h p d P π π')
    (hnd : (P.map Prod.fst).Nodup) :
    ∃ g : L → Bool, ∀ k, ∃ k', xRun β h p d g P ⟨0, 0, k, π⟩ = ⟨0, 0, k', π'⟩ := by
  induction hP with
  | nil π => exact ⟨0, fun k => ⟨k, rfl⟩⟩
  | @cons y P π π' π'' b c hy _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨g, hg⟩ := ih hnd.2
    refine ⟨Function.update g y.1 b, fun k => ?_⟩
    obtain ⟨k', e⟩ := hg (Function.update k y.1 c)
    refine ⟨k', ?_⟩
    have h0 : Function.update (0 : L → Bool) y.1 false = 0 := Function.update_eq_self _ _
    simp only [xRun, Function.update_self, hy, h0]
    rw [xRun_congr P _ fun z hz =>
      Function.update_of_ne (fun e => hnd.1 (by rw [← e]; exact List.mem_map_of_mem hz)) _ _]
    exact e

end Pas

section Bits

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The operator `i^φ X^x Z^z` of the bit vectors `x` and `z`. -/
def bp (x z : Q → Bool) (φ : ZMod 4) : Pauli Q :=
  ⟨fun r => bf (x r), fun r => bf (z r), φ⟩

omit [Fintype Q] in
/-- The bits of an updated bit vector, in `F2`. -/
theorem bf_update (x : Q → Bool) (r : Q) (c : Bool) :
    (fun r' => bf (Function.update x r c r')) = Function.update (fun r' => bf (x r')) r (bf c) := by
  funext r'
  by_cases h : r' = r
  · subst h
    simp
  · simp [h]

omit [Fintype Q] in
/-- Adding a single entry to a vector updates it at that entry. -/
theorem add_single_eq_update (f : Q → F2) (a : Q) (c : F2) :
    f + Pi.single a c = Function.update f a (f a + c) := by
  funext r
  by_cases hr : r = a
  · subst hr
    simp
  · simp [hr]

/-- Removing the operator at a qubit where it acts trivially changes nothing. -/
theorem offQ_bp (x z : Q → Bool) (φ : ZMod 4) (r : Q) (hx : x r = false) (hz : z r = false) :
    offQ (bp x z φ) r = bp x z φ := by
  have hx' : (bp x z φ).x r = 0 := by simp [bp, hx]
  have hz' : (bp x z φ).z r = 0 := by simp [bp, hz]
  rw [offQ, hx', hz', Pi.single_zero]
  change _ * (1 : Pauli Q)⁻¹ = _
  rw [inv_one, mul_one]

/-- **A preparation** of a qubit where the operator acts trivially, with the source bit `g`:
the operator `X` (basis `X`) or `Z` (basis `Z`) at the qubit is added when `g` is set. -/
theorem xStep_prep_bp (β h p d g : Bool) (x z : Q → Bool) (φ : ZMod 4) (r : Q)
    (hx : x r = false) (hz : z r = false) :
    xStep β h p d g (.prep r) (bp x z φ) =
      (bp (Function.update x r (β && g)) (Function.update z r (!β && g)) φ, false, false,
        false) := by
  have ex : Function.update x r false = x := by rw [← hx]; exact Function.update_eq_self _ _
  have ez : Function.update z r false = z := by rw [← hz]; exact Function.update_eq_self _ _
  have hx' : (bp x z φ).x r = 0 := by simp [bp, hx]
  have hz' : (bp x z φ).z r = 0 := by simp [bp, hz]
  simp only [xStep, offQ_bp x z φ r hx hz, hx', hz', ite_self, boolOf_zero]
  cases β <;> cases g
  · simp [ex, ez]
  · refine Prod.ext (GenPauli.ext ?_ ?_ ?_) rfl
    · simp [bp, sq_x, ex]
    · simp only [GenPauli.mul_z, sq_z, Bool.not_false, ↓reduceIte, bp, Bool.and_self]
      rw [add_single_eq_update, bf_update, hz]
      rfl
    · simp [bp, QCoh.sq]
  · simp [ex, ez]
  · refine Prod.ext (GenPauli.ext ?_ ?_ ?_) rfl
    · simp only [GenPauli.mul_x, sq_x, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bp,
        Bool.and_self]
      rw [add_single_eq_update, bf_update, hx]
      rfl
    · simp [bp, sq_z, ez]
    · simp [bp, QCoh.sq, dotProduct_single, hz]

/-- **A `CNOT`** from `a` to `c` adds the `X` bit of the control to the target and the `Z` bit
of the target to the control; in the basis `X` the roles are exchanged. -/
theorem xStep_cnot_bp (β h p d g : Bool) (x z : Q → Bool) (φ : ZMod 4) (a c : Q) (hac : a ≠ c) :
    xStep β h p d g (.cnot a c hac) (bp x z φ) =
      (if β then bp (Function.update x a (x a + x c)) (Function.update z c (z c + z a)) φ
        else bp (Function.update x c (x c + x a)) (Function.update z a (z a + z c)) φ,
        false, false, false) := by
  cases β
  · refine Prod.ext (GenPauli.ext ?_ ?_ rfl) rfl <;>
      simp only [xStep, Pauli.cnotFun, bp, Bool.false_eq_true, ↓reduceIte, bf_update, bf_add]
  · refine Prod.ext (GenPauli.ext ?_ ?_ rfl) rfl <;>
      simp only [xStep, Pauli.cnotFun, bp, ↓reduceIte, bf_update, bf_add]

/-- **A measurement** that commutes with the operator, with no source bit, changes nothing. -/
theorem xStep_meas_bp (β h p d : Bool) (x z : Q → Bool) (φ : ZMod 4) (r : Q)
    (hr : (if β then z r else x r) = false) :
    xStep β h p d false (.meas r) (bp x z φ) = (bp x z φ, false, false, false) := by
  cases β <;> simp_all [xStep, abit, bp] <;> rfl

/-- **A wait**: the phase gate adds the `X` bit to the `Z` bit with the phase `i` (`-i` for its
inverse), the Hadamard gate exchanges the two bits with the sign of `Y`. -/
theorem xStep_wait_bp (β h p d g : Bool) (x z : Q → Bool) (φ : ZMod 4) (r : Q) :
    xStep β h p d g (.wait r) (bp x z φ) =
      (if p then bp x (Function.update z r (z r + x r)) (if d then φ - ph1 (x r) else φ + ph1 (x r))
        else if h then bp (Function.update x r (z r)) (Function.update z r (x r))
          (φ + if x r && z r then 2 else 0)
        else bp x z φ, false, false, false) := by
  have e1 : ((bf (x r)).val : ZMod 4) = ph1 (x r) := by cases x r <;> rfl
  have e2 : F2.toPhase (bf (x r) * bf (z r)) = if x r && z r then 2 else 0 := by
    cases x r <;> cases z r <;> rfl
  cases p <;> cases h <;> cases d <;>
    simp only [xStep, Bool.false_eq_true, ↓reduceIte] <;>
    refine Prod.ext (GenPauli.ext ?_ ?_ ?_) rfl <;>
    simp only [Pauli.phaseFun, Pauli.phaseInvFun, Pauli.hadamardFun, bp, bf_update, bf_add, e1,
      e2]

end Bits

section Blocks

variable {L B : Type} [Fintype B] [DecidableEq B] {β h p d : L → Bool}

/-- The operator `i^φ X^x Z^z` of the words `x` and `z` of the blocks. -/
def bw (x z : B → W7) (φ : ZMod 4) : Pauli (B × Fin 7) :=
  bp (fun r => x r.1 r.2) (fun r => z r.1 r.2) φ

omit [Fintype B] in
/-- An update of the bits of the blocks at one position is an update of the word of its
block. -/
theorem uncurry_update (x : B → W7) (b : B) (i : Fin 7) (v : Bool) :
    Function.update (fun r : B × Fin 7 => x r.1 r.2) (b, i) v =
      fun r => Function.update x b (Function.update (x b) i v) r.1 r.2 := by
  funext ⟨b', i'⟩
  by_cases hb : b' = b
  · subst hb
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [hi]
  · simp [hb]

omit [Fintype B] in
/-- Updating a block on no position changes nothing. -/
theorem update_ite_nil (x : B → W7) (b : B) (f : Fin 7 → Bool) :
    Function.update x b (fun j => if j ∈ ([] : List (Fin 7)) then f j else x b j) = x := by
  simp

omit [Fintype B] in
/-- Updating a block on the positions `i :: is`, one position after the other. -/
theorem update_ite_cons (x : B → W7) (b : B) (f g : Fin 7 → Bool) (i : Fin 7)
    (is : List (Fin 7)) (hi : i ∉ is) (hg : ∀ j ∈ is, g j = f j) :
    Function.update (Function.update x b (Function.update (x b) i (f i))) b
        (fun j => if j ∈ is then g j else Function.update (x b) i (f i) j) =
      Function.update x b (fun j => if j ∈ i :: is then f j else x b j) := by
  rw [Function.update_idem]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · by_cases hjs : j ∈ is
    · simp [hj, hjs, hg j hjs]
    · simp [hj, hjs]

/-- **A transversal `CNOT`** from the block `u` to the block `v` on the positions `is`, with the
basis `bβ`: the effective control `c` and target `t` are exchanged in the basis `X`. -/
theorem pas_tcnot (lab : Fin 7 → L) (u v : B) (hne : ∀ i, (u, i) ≠ (v, i)) (bβ : Bool)
    (hβ : ∀ i, β (lab i) = bβ) (c t : B) (hct : (c, t) = if bβ then (v, u) else (u, v)) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (x z : B → W7) (φ : ZMod 4),
      Pas β h p d (is.map fun i => (lab i, .cnot (u, i) (v, i) (hne i))) (bw x z φ)
        (bw (Function.update x t fun j => if j ∈ is then x t j + x c j else x t j)
          (Function.update z c fun j => if j ∈ is then z c j + z t j else z c j) φ)
  | [], _, x, z, φ => by
    rw [update_ite_nil, update_ite_nil]
    exact Pas.nil _
  | i :: is, hnd, x, z, φ => by
    rw [List.nodup_cons] at hnd
    have huv : u ≠ v := fun e => hne 0 (by rw [e])
    have hct' : c ≠ t := by
      cases bβ <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hct <;>
        rw [hct.1, hct.2]
      exacts [huv, huv.symm]
    have hs : xStep (β (lab i)) (h (lab i)) (p (lab i)) (d (lab i)) false
        (.cnot (u, i) (v, i) (hne i)) (bw x z φ) =
        (bw (Function.update x t (Function.update (x t) i (x t i + x c i)))
          (Function.update z c (Function.update (z c) i (z c i + z t i))) φ, false, false,
          false) := by
      rw [bw, xStep_cnot_bp, hβ]
      cases bβ <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hct ⊢ <;>
        obtain ⟨rfl, rfl⟩ := hct <;> simp only [uncurry_update] <;> exact ⟨rfl, trivial⟩
    refine Pas.cons false false hs ?_
    have key := pas_tcnot lab u v hne bβ hβ c t hct is hnd.2
      (Function.update x t (Function.update (x t) i (x t i + x c i)))
      (Function.update z c (Function.update (z c) i (z c i + z t i))) φ
    have hji : ∀ j ∈ is, j ≠ i := fun j hj e => hnd.1 (e ▸ hj)
    simp only [Function.update_self, Function.update_of_ne hct', Function.update_of_ne hct'.symm]
      at key
    rwa [update_ite_cons x t (fun j => x t j + x c j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)]),
      update_ite_cons z c (fun j => z c j + z t j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)])] at key

/-- **A transversal measurement** of the block `b` in the basis `bβ` leaves an operator that
commutes with it. -/
theorem pas_tmeas (lab : Fin 7 → L) (b : B) (bβ : Bool) (hβ : ∀ i, β (lab i) = bβ)
    (x z : B → W7) (φ : ZMod 4) (hm : (if bβ then z b else x b) = 0) :
    ∀ is : List (Fin 7), Pas β h p d (is.map fun i => (lab i, .meas (b, i))) (bw x z φ) (bw x z φ)
  | [] => Pas.nil _
  | i :: is => by
    refine Pas.cons false false ?_ (pas_tmeas lab b bβ hβ x z φ hm is)
    rw [bw, xStep_meas_bp]
    have := congrFun hm i
    rw [hβ]
    cases bβ <;> exact this

/-- **Transversal preparations** of the block `b` with the source bits of `sx` in the basis `X`
and of `sz` in the basis `Z`. -/
theorem pas_tprep (lab : Fin 7 → L) (b : B) (sx sz : W7) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (x z : B → W7) (φ : ZMod 4),
      (∀ i ∈ is, x b i = false ∧ z b i = false) →
      Pas β h p d (is.map fun i => (lab i, .prep (b, i))) (bw x z φ)
        (bw (Function.update x b fun j => if j ∈ is then β (lab j) && sx j else x b j)
          (Function.update z b fun j => if j ∈ is then !β (lab j) && sz j else z b j) φ)
  | [], _, x, z, φ, _ => by
    rw [update_ite_nil, update_ite_nil]
    exact Pas.nil _
  | i :: is, hnd, x, z, φ, h0 => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx, hz⟩ := h0 i List.mem_cons_self
    have hs := xStep_prep_bp (β (lab i)) (h (lab i)) (p (lab i)) (d (lab i))
      (if β (lab i) then sx i else sz i) (fun r => x r.1 r.2) (fun r => z r.1 r.2) φ (b, i) hx hz
    have e1 : (β (lab i) && if β (lab i) then sx i else sz i) = (β (lab i) && sx i) := by
      cases β (lab i) <;> rfl
    have e2 : (!β (lab i) && if β (lab i) then sx i else sz i) = (!β (lab i) && sz i) := by
      cases β (lab i) <;> rfl
    rw [e1, e2, uncurry_update, uncurry_update] at hs
    refine Pas.cons _ false hs ?_
    have key := pas_tprep lab b sx sz is hnd.2
      (Function.update x b (Function.update (x b) i (β (lab i) && sx i)))
      (Function.update z b (Function.update (z b) i (!β (lab i) && sz i))) φ (fun j hj => by
        have hji : j ≠ i := fun e => hnd.1 (e ▸ hj)
        simpa [Function.update_of_ne hji] using h0 j (List.mem_cons_of_mem _ hj))
    simp only [Function.update_self] at key
    rwa [update_ite_cons x b (fun j => β (lab j) && sx j) _ i is hnd.1 (fun _ _ => rfl),
      update_ite_cons z b (fun j => !β (lab j) && sz j) _ i is hnd.1 (fun _ _ => rfl)] at key

/-- The step of a wait on a qubit where the operator acts trivially. -/
theorem xStep_wait_bw_triv (β h p d g : Bool) (x z : B → W7) (φ : ZMod 4) (b : B) (i : Fin 7)
    (hx : x b i = false) (hz : z b i = false) :
    xStep β h p d g (.wait (b, i)) (bw x z φ) = (bw x z φ, false, false, false) := by
  have ex : Function.update (fun r : B × Fin 7 => x r.1 r.2) (b, i) false =
      fun r => x r.1 r.2 := by rw [← hx]; exact Function.update_eq_self _ _
  have ez : Function.update (fun r : B × Fin 7 => z r.1 r.2) (b, i) false =
      fun r => z r.1 r.2 := by rw [← hz]; exact Function.update_eq_self _ _
  rw [bw, xStep_wait_bp]
  cases p
  · cases h
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, hx, hz, Bool.and_false, add_zero]
      rw [ex, ez]
  · have e : (false + false : Bool) = false := rfl
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, hx, hz, e, ph1, sub_zero,
      add_zero] <;> rw [ez]

/-- **Waits on a qubit where the operator acts trivially** leave it unchanged. -/
theorem pas_idle {α : Type} (f : α → L) (b : B) (i : Fin 7) (x z : B → W7) (φ : ZMod 4)
    (hx : x b i = false) (hz : z b i = false) :
    ∀ l : List α, Pas β h p d (l.map fun a => (f a, .wait (b, i))) (bw x z φ) (bw x z φ)
  | [] => Pas.nil _
  | _ :: l => Pas.cons false false (xStep_wait_bw_triv _ _ _ _ _ x z φ b i hx hz)
      (pas_idle f b i x z φ hx hz l)

/-- **A transversal phase gate** (`dd`: its inverse) on the positions `is` of the block `b`. -/
theorem pas_twait_ph (lab : Fin 7 → L) (b : B) (dd : Bool) (hp : ∀ i, p (lab i) = true)
    (hd : ∀ i, d (lab i) = dd) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (x z : B → W7) (φ : ZMod 4),
      Pas β h p d (is.map fun i => (lab i, .wait (b, i))) (bw x z φ)
        (bw x (Function.update z b fun j => if j ∈ is then z b j + x b j else z b j)
          (φ + (is.map fun j => if dd then -ph1 (x b j) else ph1 (x b j)).sum))
  | [], _, x, z, φ => by
    simp only [update_ite_nil, List.map_nil, List.sum_nil, add_zero]
    exact Pas.nil _
  | i :: is, hnd, x, z, φ => by
    rw [List.nodup_cons] at hnd
    have hs : xStep (β (lab i)) (h (lab i)) (p (lab i)) (d (lab i)) false (.wait (b, i))
        (bw x z φ) = (bw x (Function.update z b (Function.update (z b) i (z b i + x b i)))
          (φ + if dd then -ph1 (x b i) else ph1 (x b i)), false, false, false) := by
      rw [bw, xStep_wait_bp, hp, hd]
      cases dd <;> simp only [↓reduceIte, uncurry_update, Bool.false_eq_true, sub_eq_add_neg] <;>
        rfl
    refine Pas.cons false false hs ?_
    have hji : ∀ j ∈ is, j ≠ i := fun j hj e => hnd.1 (e ▸ hj)
    have key := pas_twait_ph lab b dd hp hd is hnd.2 x
      (Function.update z b (Function.update (z b) i (z b i + x b i)))
      (φ + if dd then -ph1 (x b i) else ph1 (x b i))
    simp only [Function.update_self] at key
    rwa [update_ite_cons z b (fun j => z b j + x b j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)]), add_assoc, ← List.sum_cons,
      ← List.map_cons (f := fun j => if dd then -ph1 (x b j) else ph1 (x b j))] at key

/-- **A transversal Hadamard gate** on the positions `is` of the block `b`. -/
theorem pas_twait_had (lab : Fin 7 → L) (b : B) (hp : ∀ i, p (lab i) = false)
    (hh : ∀ i, h (lab i) = true) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (x z : B → W7) (φ : ZMod 4),
      Pas β h p d (is.map fun i => (lab i, .wait (b, i))) (bw x z φ)
        (bw (Function.update x b fun j => if j ∈ is then z b j else x b j)
          (Function.update z b fun j => if j ∈ is then x b j else z b j)
          (φ + (is.map fun j => if x b j && z b j then (2 : ZMod 4) else 0).sum))
  | [], _, x, z, φ => by
    simp only [update_ite_nil, List.map_nil, List.sum_nil, add_zero]
    exact Pas.nil _
  | i :: is, hnd, x, z, φ => by
    rw [List.nodup_cons] at hnd
    have hs : xStep (β (lab i)) (h (lab i)) (p (lab i)) (d (lab i)) false (.wait (b, i))
        (bw x z φ) = (bw (Function.update x b (Function.update (x b) i (z b i)))
          (Function.update z b (Function.update (z b) i (x b i)))
          (φ + if x b i && z b i then 2 else 0), false, false, false) := by
      rw [bw, xStep_wait_bp, hp, hh]
      simp only [↓reduceIte, uncurry_update, Bool.false_eq_true]
      rfl
    refine Pas.cons false false hs ?_
    have hji : ∀ j ∈ is, j ≠ i := fun j hj e => hnd.1 (e ▸ hj)
    have key := pas_twait_had lab b hp hh is hnd.2
      (Function.update x b (Function.update (x b) i (z b i)))
      (Function.update z b (Function.update (z b) i (x b i)))
      (φ + if x b i && z b i then 2 else 0)
    simp only [Function.update_self] at key
    rw [update_ite_cons x b (fun j => z b j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)]),
      update_ite_cons z b (fun j => x b j) _ i is hnd.1
        (fun j hj => by rw [Function.update_of_ne (hji j hj)]), add_assoc] at key
    convert key using 3
    rw [List.map_cons, List.sum_cons]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    rw [Function.update_of_ne (hji j hj), Function.update_of_ne (hji j hj)]

/-- The words of type `X` after the `CNOT` `j` of an encoder with the basis `pol`. -/
def cxWx (pol : Bool) (j : Fin 9) (w : W7) : W7 :=
  if pol then Function.update w (src j) (w (src j) + w (tgt j))
  else Function.update w (tgt j) (w (tgt j) + w (src j))

/-- The words of type `Z` after the `CNOT` `j` of an encoder with the basis `pol`. -/
def cxWz (pol : Bool) (j : Fin 9) (w : W7) : W7 :=
  if pol then Function.update w (tgt j) (w (tgt j) + w (src j))
  else Function.update w (src j) (w (src j) + w (tgt j))

/-- **The `CNOT`s of an encoder** on the block `b` with the basis `pol`. -/
theorem pas_encCnot (lab : Fin 9 → L) (b : B) (pol : Bool) (hβ : ∀ j, β (lab j) = pol)
    (hne : ∀ j, (b, src j) ≠ (b, tgt j)) :
    ∀ (js : List (Fin 9)) (x z : B → W7) (φ : ZMod 4),
      Pas β h p d (js.map fun j => (lab j, .cnot (b, src j) (b, tgt j) (hne j))) (bw x z φ)
        (bw (Function.update x b (js.foldl (fun w j => cxWx pol j w) (x b)))
          (Function.update z b (js.foldl (fun w j => cxWz pol j w) (z b))) φ)
  | [], x, z, φ => by
    simp only [List.map_nil, List.foldl_nil, Function.update_eq_self]
    exact Pas.nil _
  | j :: js, x, z, φ => by
    have hs : xStep (β (lab j)) (h (lab j)) (p (lab j)) (d (lab j)) false
        (.cnot (b, src j) (b, tgt j) (hne j)) (bw x z φ) =
        (bw (Function.update x b (cxWx pol j (x b))) (Function.update z b (cxWz pol j (z b))) φ,
          false, false, false) := by
      rw [bw, xStep_cnot_bp, hβ]
      cases pol <;> simp only [cxWx, cxWz, Bool.false_eq_true, ↓reduceIte, uncurry_update] <;>
        rfl
    refine Pas.cons false false hs ?_
    have key := pas_encCnot lab b pol hβ hne js (Function.update x b (cxWx pol j (x b)))
      (Function.update z b (cxWz pol j (z b))) φ
    simpa only [Function.update_self, Function.update_idem, List.foldl_cons] using key

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The `X` part of the encoder: the sources in the basis `X` give every codeword. -/
theorem encX_mask : ∀ (pol : Bool) (w : W7), Exact w false →
    (List.finRange 9).foldl (fun v j => cxWx pol j v)
      (fun i => (pol + encBasis (Sum.inl i)) && w i) = w := by
  decide

-- The decision runs through the words of seven bits.
set_option maxRecDepth 10000 in
/-- The `Z` part of the encoder: the sources in the basis `Z` give every codeword. -/
theorem encZ_mask : ∀ (pol : Bool) (w : W7), Exact w false →
    (List.finRange 9).foldl (fun v j => cxWz pol j v)
      (fun i => !(pol + encBasis (Sum.inl i)) && w i) = w := by
  decide

/-- The location of a label of the encoder on the block `b`. -/
def encOp (b : B) : EncLoc → Op (B × Fin 7)
  | Sum.inl i => .prep (b, i)
  | Sum.inr j => .cnot (b, src j) (b, tgt j) fun e => src_ne_tgt j (congrArg Prod.snd e)

/-- **The encoder** of the block `b` with the basis `pol` creates any pair of codewords. -/
theorem pas_enc (le : EncLoc → L) (b : B) (pol : Bool) (hβ : ∀ e, β (le e) = pol + encBasis e)
    (x z : B → W7) (φ : ZMod 4) (hx : x b = 0) (hz : z b = 0) (ax az : W7)
    (hax : Exact ax false) (haz : Exact az false) :
    Pas β h p d (encLabels.map fun e => (le e, encOp b e)) (bw x z φ)
      (bw (Function.update x b ax) (Function.update z b az) φ) := by
  have hl : encLabels.map (fun e => (le e, encOp b e)) =
      (List.finRange 7).map (fun i => (le (Sum.inl i), Op.prep (b, i))) ++
        (List.finRange 9).map fun j => (le (Sum.inr j), Op.cnot (b, src j) (b, tgt j)
          fun e => src_ne_tgt j (congrArg Prod.snd e)) := by
    simp only [encLabels, List.map_append, List.map_map]
    rfl
  rw [hl]
  have h1 := pas_tprep (β := β) (h := h) (p := p) (d := d) (fun i => le (Sum.inl i)) b ax az
    (List.finRange 7) (List.nodup_finRange 7) x z φ
    (fun i _ => ⟨by rw [hx]; rfl, by rw [hz]; rfl⟩)
  have h2 := pas_encCnot (β := β) (h := h) (p := p) (d := d) (fun j => le (Sum.inr j)) b pol
    (fun j => by rw [hβ]; cases pol <;> rfl) (fun j e => src_ne_tgt j (congrArg Prod.snd e))
    (List.finRange 9)
  refine h1.append ?_
  convert h2 _ _ φ using 2
  · simp only [Function.update_idem, Function.update_self, List.mem_finRange, ↓reduceIte, hβ]
    rw [encX_mask pol ax hax]
  · simp only [Function.update_idem, Function.update_self, List.mem_finRange, ↓reduceIte, hβ]
    rw [encZ_mask pol az haz]

/-- A bit added to itself vanishes. -/
theorem add_self_bool (a : Bool) : a + a = false := by
  cases a <;> rfl

/-- Adding the bit `false` changes nothing. -/
theorem add_false_bool (a : Bool) : a + false = a := by
  cases a <;> rfl

/-- **A comparison of `P0`**: the transversal `CNOT` from the block `u` to the block `v` with the
basis `pol` and the measurement of `v` clear the block `v` when it carries the copy of the words
of `u` of the type that the measurement reads. -/
theorem pas_cmp (lc lm : Fin 7 → L) (u v : B) (hne : ∀ i, (u, i) ≠ (v, i)) (pol : Bool)
    (hc : ∀ i, β (lc i) = pol) (hm : ∀ i, β (lm i) = pol) (x z : B → W7) (φ : ZMod 4)
    (hxv : x v = if pol then 0 else x u) (hzv : z v = if pol then z u else 0) :
    Pas β h p d ((List.finRange 7).map (fun i => (lc i, .cnot (u, i) (v, i) (hne i))) ++
      (List.finRange 7).map fun i => (lm i, .meas (v, i))) (bw x z φ)
      (bw (Function.update x v 0) (Function.update z v 0) φ) := by
  have huv : u ≠ v := fun e => hne 0 (by rw [e])
  cases pol
  · have h1 := pas_tcnot (β := β) (h := h) (p := p) (d := d) lc u v hne false hc u v rfl
      (List.finRange 7) (List.nodup_finRange 7) x z φ
    simp only [Bool.false_eq_true, ↓reduceIte] at hxv hzv
    have e1 : (Function.update x v fun j => if j ∈ List.finRange 7 then x v j + x u j
        else x v j) = Function.update x v 0 := by
      congr 1
      funext j
      simp only [List.mem_finRange, ↓reduceIte, hxv, add_self_bool]
      rfl
    have e2 : (Function.update z u fun j => if j ∈ List.finRange 7 then z u j + z v j
        else z u j) = Function.update z v 0 := by
      have e : (fun j => if j ∈ List.finRange 7 then z u j + z v j else z u j) = z u := by
        funext j
        simp only [List.mem_finRange, ↓reduceIte, hzv]
        exact add_false_bool _
      rw [e, Function.update_eq_self, ← hzv, Function.update_eq_self]
    rw [e1, e2] at h1
    exact h1.append (pas_tmeas lm v false hm _ _ φ (by simp) _)
  · have h1 := pas_tcnot (β := β) (h := h) (p := p) (d := d) lc u v hne true hc v u rfl
      (List.finRange 7) (List.nodup_finRange 7) x z φ
    simp only [↓reduceIte] at hxv hzv
    have e1 : (Function.update x u fun j => if j ∈ List.finRange 7 then x u j + x v j
        else x u j) = Function.update x v 0 := by
      have e : (fun j => if j ∈ List.finRange 7 then x u j + x v j else x u j) = x u := by
        funext j
        simp only [List.mem_finRange, ↓reduceIte, hxv]
        exact add_false_bool _
      rw [e, Function.update_eq_self, ← hxv, Function.update_eq_self]
    have e2 : (Function.update z v fun j => if j ∈ List.finRange 7 then z v j + z u j
        else z v j) = Function.update z v 0 := by
      congr 1
      funext j
      simp only [List.mem_finRange, ↓reduceIte, hzv, add_self_bool]
      rfl
    rw [e1, e2] at h1
    exact h1.append (pas_tmeas lm v true hm _ _ φ (by simp) _)

/-- The labels of `P0`, in their order. -/
theorem pLabels_map {α : Type} (f : PLoc → α) : pLabels.map f =
    encLabels.map (fun e => f (Sum.inl (0, e))) ++ encLabels.map (fun e => f (Sum.inl (1, e))) ++
      encLabels.map (fun e => f (Sum.inl (2, e))) ++
      ((List.finRange 7).map (fun i => f (Sum.inr (0, false, i))) ++
        (List.finRange 7).map fun i => f (Sum.inr (0, true, i))) ++
      ((List.finRange 7).map (fun i => f (Sum.inr (1, false, i))) ++
        (List.finRange 7).map fun i => f (Sum.inr (1, true, i))) := by
  simp only [pLabels, cmpLabels, List.map_append, List.map_map]
  rfl

/-- The program of a gadget: `P0`, the transversal `CNOT` and the transversal measurement. -/
theorem gProg_eq {B' L' : Type} (lab : HLoc → L') (f : HLoc → Op B') : gProg lab f =
    pLabels.map (fun q => (lab (Sum.inl q), f (Sum.inl q))) ++
      (List.finRange 7).map (fun i => (lab (Sum.inr (false, i)), f (Sum.inr (false, i)))) ++
      (List.finRange 7).map fun i => (lab (Sum.inr (true, i)), f (Sum.inr (true, i))) := by
  simp only [gProg, hLabels, List.map_append, List.map_map]
  rfl

/-- **The verified preparation `P0`** with the basis `pol` on the copies `blk` creates any pair of
codewords on the output copy. -/
theorem pas_pOp (lab : PLoc → L) (blk : Fin 3 → B) (hblk : Function.Injective blk) (pol : Bool)
    (hβ : ∀ q, β (lab q) = pol + p0Basis q) (x z : B → W7) (φ : ZMod 4)
    (h0 : ∀ c, x (blk c) = 0 ∧ z (blk c) = 0) (dx dz : W7) (hdx : Exact dx false)
    (hdz : Exact dz false) :
    Pas β h p d (pLabels.map fun q => (lab q, pOp blk hblk q)) (bw x z φ)
      (bw (Function.update x (blk 0) dx) (Function.update z (blk 0) dz) φ) := by
  have h01 : blk 0 ≠ blk 1 := fun e => absurd (hblk e) (by decide)
  have h02 : blk 0 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  have h12 : blk 1 ≠ blk 2 := fun e => absurd (hblk e) (by decide)
  set cx : W7 := if pol then 0 else dx
  set cz : W7 := if pol then dz else 0
  have hcx : Exact cx false := by
    by_cases hp : pol
    · simp only [cx, hp, ↓reduceIte]
      exact exact_zero
    · simpa [cx, hp] using hdx
  have hcz : Exact cz false := by
    by_cases hp : pol
    · simpa [cz, hp] using hdz
    · simp only [cz, hp, Bool.false_eq_true, ↓reduceIte]
      exact exact_zero
  rw [pLabels_map]
  have e0 := pas_enc (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (0, e))) (blk 0)
    pol (fun e => hβ _) x z φ (h0 0).1 (h0 0).2 dx dz hdx hdz
  have e1 := pas_enc (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (1, e))) (blk 1)
    pol (fun e => hβ _) (Function.update x (blk 0) dx) (Function.update z (blk 0) dz) φ
    (by rw [Function.update_of_ne h01.symm]; exact (h0 1).1)
    (by rw [Function.update_of_ne h01.symm]; exact (h0 1).2) cx cz hcx hcz
  have e2 := pas_enc (β := β) (h := h) (p := p) (d := d) (fun e => lab (Sum.inl (2, e))) (blk 2)
    pol (fun e => hβ _) (Function.update (Function.update x (blk 0) dx) (blk 1) cx)
    (Function.update (Function.update z (blk 0) dz) (blk 1) cz) φ
    (by rw [Function.update_of_ne h12.symm, Function.update_of_ne h02.symm]; exact (h0 2).1)
    (by rw [Function.update_of_ne h12.symm, Function.update_of_ne h02.symm]; exact (h0 2).2)
    cx cz hcx hcz
  have c0 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (0, false, i)))
    (fun i => lab (Sum.inr (0, true, i))) (blk 0) (blk (0 : Fin 2).succ)
    (fun i e => Fin.succ_ne_zero (0 : Fin 2) (hblk (congrArg Prod.fst e)).symm) pol
    (fun i => by rw [hβ]; cases pol <;> rfl) (fun i => by rw [hβ]; cases pol <;> rfl)
    (Function.update (Function.update (Function.update x (blk 0) dx) (blk 1) cx) (blk 2) cx)
    (Function.update (Function.update (Function.update z (blk 0) dz) (blk 1) cz) (blk 2) cz) φ
    (by
      rw [show (0 : Fin 2).succ = 1 from rfl, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12,
        Function.update_self])
    (by
      rw [show (0 : Fin 2).succ = 1 from rfl, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self, Function.update_of_ne h12,
        Function.update_self])
  have c1 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (1, false, i)))
    (fun i => lab (Sum.inr (1, true, i))) (blk 0) (blk (1 : Fin 2).succ)
    (fun i e => Fin.succ_ne_zero (1 : Fin 2) (hblk (congrArg Prod.fst e)).symm) pol
    (fun i => by rw [hβ]; cases pol <;> rfl) (fun i => by rw [hβ]; cases pol <;> rfl)
    (Function.update (Function.update (Function.update (Function.update x (blk 0) dx) (blk 1)
      cx) (blk 2) cx) (blk 1) 0)
    (Function.update (Function.update (Function.update (Function.update z (blk 0) dz) (blk 1)
      cz) (blk 2) cz) (blk 1) 0) φ
    (by
      rw [show (1 : Fin 2).succ = 2 from rfl, Function.update_of_ne h12.symm,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self])
    (by
      rw [show (1 : Fin 2).succ = 2 from rfl, Function.update_of_ne h12.symm,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h02,
        Function.update_of_ne h01, Function.update_self])
  have hx1 : x (blk 1) = 0 := (h0 1).1
  have hx2 : x (blk 2) = 0 := (h0 2).1
  have hz1 : z (blk 1) = 0 := (h0 1).2
  have hz2 : z (blk 2) = 0 := (h0 2).2
  have fx : Function.update (Function.update (Function.update (Function.update
      (Function.update x (blk 0) dx) (blk 1) cx) (blk 2) cx) (blk 1) 0) (blk (1 : Fin 2).succ) 0 =
      Function.update x (blk 0) dx := by
    rw [show (1 : Fin 2).succ = 2 from rfl]
    funext b
    by_cases hb1 : b = blk 1
    · subst hb1
      simp [Function.update_of_ne h12, Function.update_of_ne h01.symm, hx1]
    · by_cases hb2 : b = blk 2
      · subst hb2
        simp [Function.update_of_ne h02.symm, hx2]
      · simp [Function.update_of_ne hb1, Function.update_of_ne hb2]
  have fz : Function.update (Function.update (Function.update (Function.update
      (Function.update z (blk 0) dz) (blk 1) cz) (blk 2) cz) (blk 1) 0) (blk (1 : Fin 2).succ) 0 =
      Function.update z (blk 0) dz := by
    rw [show (1 : Fin 2).succ = 2 from rfl]
    funext b
    by_cases hb1 : b = blk 1
    · subst hb1
      simp [Function.update_of_ne h12, Function.update_of_ne h01.symm, hz1]
    · by_cases hb2 : b = blk 2
      · subst hb2
        simp [Function.update_of_ne h02.symm, hz2]
      · simp [Function.update_of_ne hb1, Function.update_of_ne hb2]
  rw [fx, fz] at c1
  have l0 : (encLabels.map fun e => (lab (Sum.inl (0, e)), pOp blk hblk (Sum.inl (0, e)))) =
      encLabels.map fun e => (lab (Sum.inl (0, e)), encOp (blk 0) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  have l1 : (encLabels.map fun e => (lab (Sum.inl (1, e)), pOp blk hblk (Sum.inl (1, e)))) =
      encLabels.map fun e => (lab (Sum.inl (1, e)), encOp (blk 1) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  have l2 : (encLabels.map fun e => (lab (Sum.inl (2, e)), pOp blk hblk (Sum.inl (2, e)))) =
      encLabels.map fun e => (lab (Sum.inl (2, e)), encOp (blk 2) e) := by
    congr 1; funext e; rcases e with i | j <;> rfl
  rw [l0, l1, l2]
  exact (((e0.append e1).append e2).append c0).append c1

/-- **A coupling gadget** with the ancilla `P0` (`pol`) and the coupling in the basis `b`: an
operator with codewords on the data block and nothing on the ancillas passes unchanged. -/
theorem pas_hOp (lab : HLoc → L) (D : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, D ≠ blk c) (pol b : Bool) (hβ : ∀ g, β (lab g) = hBasis pol b g) (x z : B → W7)
    (φ : ZMod 4) (h0 : ∀ c, x (blk c) = 0 ∧ z (blk c) = 0) (hx : Exact (x D) false)
    (hz : Exact (z D) false) :
    Pas β h p d (gProg lab (hOp D blk hblk hd)) (bw x z φ) (bw x z φ) := by
  rw [gProg_eq]
  have hax : Exact (if b then 0 else x D) false := by
    cases b
    · exact hx
    · exact exact_zero
  have haz : Exact (if b then z D else 0) false := by
    cases b
    · exact exact_zero
    · exact hz
  have h1 := pas_pOp (β := β) (h := h) (p := p) (d := d) (fun q => lab (Sum.inl q)) blk hblk pol
    (fun q => hβ _) x z φ h0 _ _ hax haz
  have h2 := pas_cmp (β := β) (h := h) (p := p) (d := d) (fun i => lab (Sum.inr (false, i)))
    (fun i => lab (Sum.inr (true, i))) D (blk 0)
    (fun i e => hd 0 (congrArg Prod.fst e)) b (fun i => hβ _) (fun i => hβ _)
    (Function.update x (blk 0) (if b then 0 else x D))
    (Function.update z (blk 0) (if b then z D else 0)) φ
    (by rw [Function.update_self, Function.update_of_ne (hd 0)])
    (by rw [Function.update_self, Function.update_of_ne (hd 0)])
  have e1 : Function.update x (blk 0) (0 : W7) = x := by
    rw [← (h0 0).1]
    exact Function.update_eq_self _ _
  have e2 : Function.update z (blk 0) (0 : W7) = z := by
    rw [← (h0 0).2]
    exact Function.update_eq_self _ _
  rw [Function.update_idem, Function.update_idem, e1, e2] at h2
  exact h1.append h2

/-- **Idle transversal waits** (no phase gate, no Hadamard gate) change nothing. -/
theorem pas_twait_id (lab : Fin 7 → L) (b : B) (hp : ∀ i, p (lab i) = false)
    (hh : ∀ i, h (lab i) = false) (x z : B → W7) (φ : ZMod 4) :
    ∀ is : List (Fin 7), Pas β h p d (is.map fun i => (lab i, .wait (b, i))) (bw x z φ) (bw x z φ)
  | [] => Pas.nil _
  | i :: is => by
    refine Pas.cons false false ?_ (pas_twait_id lab b hp hh x z φ is)
    rw [bw, xStep_wait_bp, hp, hh]
    rfl

end Blocks

/-! ### The blocks of `FT(C)` -/

section FTBlocks

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)} (β₀ had₀ ph₀ dg₀ : L → Bool)

/-- The words of an operator on the data blocks only: codewords on the data blocks and nothing
on the ancillas. -/
def Good {Lk : Type} (x : BN Q L Lk → W7) : Prop :=
  (∀ q, Exact (x (Sum.inl q)) false) ∧ ∀ a, x (Sum.inr a) = 0

/-- **An EC gadget** passes an operator on the data blocks with codewords. -/
theorem pas_ecProg (k : Lnk P) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4) (hx : Good x)
    (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) (ecProg P k) (bw x z φ)
      (bw x z φ) := by
  rw [ecProg]
  refine (pas_hOp (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (es P k false) _ _ _ _ (false + false + 1) (false + false) (fun g => rfl)
    x z φ (fun c => ⟨hx.2 _, hz.2 _⟩) (hx.1 _) (hz.1 _)).append ?_
  exact pas_hOp (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (es P k true) _ _ _ _ (false + true + 1) (false + true) (fun g => rfl)
    x z φ (fun c => ⟨hx.2 _, hz.2 _⟩) (hx.1 _) (hz.1 _)

/-- **The EC gadgets of a location** pass an operator on the data blocks with codewords. -/
theorem pas_ecsOf (l : L) (x z : BN Q L (Lnk P) → W7) (φ : ZMod 4) (hx : Good x) (hz : Good z) :
    ∀ qs : List Q, Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (ecsOf P l qs) (bw x z φ) (bw x z φ)
  | [] => Pas.nil _
  | q :: qs => by
    rw [ecsOf, List.flatMap_cons]
    refine Pas.append ?_ (pas_ecsOf l x z φ hx hz qs)
    by_cases hl : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hl]
      exact pas_ecProg β₀ had₀ ph₀ dg₀ _ x z φ hx hz
    · rw [dite_eq_right hl]
      exact Pas.nil _

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
/-- A codeword on a data block keeps an operator on the data blocks with codewords. -/
theorem Good.update {Lk : Type} [DecidableEq Q] [DecidableEq L] [DecidableEq Lk]
    {x : BN Q L Lk → W7} (hx : Good x) (q : Q) {w : W7} (hw : Exact w false) :
    Good (Function.update x (Sum.inl q) w) := by
  refine ⟨fun q' => ?_, fun a => ?_⟩
  · by_cases hq : q' = q
    · subst hq
      rw [Function.update_self]
      exact hw
    · rw [Function.update_of_ne (fun e => hq (Sum.inl_injective e))]
      exact hx.1 q'
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    exact hx.2 a

/-- **The gadget of a preparation** creates the codewords on the data block of its qubit. -/
theorem pas_gad_prep (l : L) (q : Q) (x z : BN Q L (Lnk P) → W7) (hx : Good x) (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.prep q)))
      (bw (Function.update x (Sum.inl q) 0) (Function.update z (Sum.inl q) 0) 0) (bw x z 0) := by
  rw [gProg_eq]
  have h0 : ∀ c, Function.update x (Sum.inl q) 0 (prepBlk q l c) = 0 ∧
      Function.update z (Sum.inl q) 0 (prepBlk q l c) = 0 := by
    intro c
    fin_cases c <;> simp [prepBlk, gb, hx.2, hz.2]
  have h1 := pas_pOp (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun r => gs P l (Sum.inl r)) (prepBlk q l) (prepBlk_injective q l) (β₀ l)
    (fun r => rfl) _ _ 0 h0 (x (Sum.inl q)) (z (Sum.inl q)) (hx.1 q) (hz.1 q)
  rw [show prepBlk q l 0 = Sum.inl q from rfl, Function.update_idem, Function.update_idem,
    Function.update_eq_self, Function.update_eq_self] at h1
  have hx0 : x (gb l 0) 0 = false := congrFun (hx.2 _) 0
  have hz0 : z (gb l 0) 0 = false := congrFun (hz.2 _) 0
  exact (h1.append (pas_idle _ (gb l 0) 0 x z 0 hx0 hz0 _)).append
    (pas_idle _ (gb l 0) 0 x z 0 hx0 hz0 _)

/-- **The gadget of a `CNOT`**: the transversal `CNOT` between the data blocks, with the effective
control `c'` and target `t'` of its basis. -/
theorem pas_gad_cnot (l : L) (a c : Q) (hac : a ≠ c) (c' t' : Q)
    (hct : (c', t') = if β₀ l then (c, a) else (a, c)) (x z : BN Q L (Lnk P) → W7)
    (hx : Good x) (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.cnot a c hac)))
      (bw (Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')))
        (Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t'))) 0) (bw x z 0) := by
  rw [gProg_eq]
  have hct' : ((Sum.inl c' : BN Q L (Lnk P)), (Sum.inl t' : BN Q L (Lnk P))) =
      if β₀ l then (Sum.inl c, Sum.inl a) else (Sum.inl a, Sum.inl c) := by
    cases hb : β₀ l <;> rw [hb] at hct <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at hct ⊢ <;> rw [hct.1, hct.2] <;> exact ⟨rfl, rfl⟩
  have hne : c' ≠ t' := by
    cases hb : β₀ l <;> rw [hb] at hct <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq] at hct <;> rw [hct.1, hct.2]
    exacts [hac, hac.symm]
  have hne' : (Sum.inl c' : BN Q L (Lnk P)) ≠ Sum.inl t' := fun e => hne (Sum.inl_injective e)
  have h1 := pas_tcnot (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl a) (Sum.inl c)
    (fun i he => hac (Sum.inl_injective (congrArg Prod.fst he))) (β₀ l) (fun i => rfl) _ _ hct'
    (List.finRange 7) (List.nodup_finRange 7)
    (Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')))
    (Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t'))) 0
  have ex : (fun j => if j ∈ List.finRange 7 then
      Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')) (Sum.inl t') j +
        Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')) (Sum.inl c') j
      else Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')) (Sum.inl t') j) =
      x (Sum.inl t') := by
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Function.update_self, Function.update_of_ne hne',
      Pi.add_apply]
    cases x (Sum.inl t') j <;> cases x (Sum.inl c') j <;> rfl
  have ez : (fun j => if j ∈ List.finRange 7 then
      Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t')) (Sum.inl c') j +
        Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t')) (Sum.inl t') j
      else Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t')) (Sum.inl c') j) =
      z (Sum.inl c') := by
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Function.update_self,
      Function.update_of_ne hne'.symm, Pi.add_apply]
    cases z (Sum.inl c') j <;> cases z (Sum.inl t') j <;> rfl
  rw [ex, ez, Function.update_idem, Function.update_idem, Function.update_eq_self,
    Function.update_eq_self] at h1
  have hx0 : Function.update x (Sum.inl t') (x (Sum.inl t') + x (Sum.inl c')) (gb l 0) 0 =
      false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl t' from Sum.inr_ne_inl)]
    exact congrFun (hx.2 _) 0
  have hz0 : Function.update z (Sum.inl c') (z (Sum.inl c') + z (Sum.inl t')) (gb l 0) 0 =
      false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl c' from Sum.inr_ne_inl)]
    exact congrFun (hz.2 _) 0
  exact ((pas_idle _ (gb l 0) 0 _ _ 0 hx0 hz0 _).append h1).append
    (pas_idle _ (gb l 0) 0 x z 0 (congrFun (hx.2 _) 0) (congrFun (hz.2 _) 0) _)

/-- **The gadget of a measurement** passes an operator on the data blocks with codewords. -/
theorem pas_gad_meas (l : L) (q : Q) (x z : BN Q L (Lnk P) → W7) (hx : Good x) (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.meas q))) (bw x z 0) (bw x z 0) :=
  pas_hOp (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀) (d := ftDg P dg₀)
    (gs P l) (Sum.inl q) (gb l) (gb_injective l) (fun c h => by simp [gb] at h) (β₀ l) (β₀ l)
    (fun g => rfl) x z 0 (fun c => ⟨hx.2 _, hz.2 _⟩) (hx.1 _) (hz.1 _)

/-- **The gadget of a phase gate** (or of its inverse): `X^x Z^z` comes from `X^x Z^(z + x)`,
with no phase since the codewords of the simplex code have the weights `0` and `4`. -/
theorem pas_gad_wait_ph (l : L) (q : Q) (hp : isHAt P ph₀ l = true)
    (x z : BN Q L (Lnk P) → W7) (hx : Good x) (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.wait q)))
      (bw x (Function.update z (Sum.inl q) (z (Sum.inl q) + x (Sum.inl q))) 0) (bw x z 0) := by
  rw [gProg_eq]
  have h1 := pas_twait_ph (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (!dg₀ l) (fun i => hp)
    (fun i => rfl) (List.finRange 7) (List.nodup_finRange 7) x
    (Function.update z (Sum.inl q) (z (Sum.inl q) + x (Sum.inl q))) 0
  have ez : (fun j => if j ∈ List.finRange 7 then
      Function.update z (Sum.inl q) (z (Sum.inl q) + x (Sum.inl q)) (Sum.inl q) j +
        x (Sum.inl q) j
      else Function.update z (Sum.inl q) (z (Sum.inl q) + x (Sum.inl q)) (Sum.inl q) j) =
      z (Sum.inl q) := by
    funext j
    simp only [List.mem_finRange, ↓reduceIte, Function.update_self, Pi.add_apply]
    cases z (Sum.inl q) j <;> cases x (Sum.inl q) j <;> rfl
  rw [ez, Function.update_idem, Function.update_eq_self, zero_add,
    ph_sum _ _ (hx.1 q)] at h1
  have hz0 : Function.update z (Sum.inl q) (z (Sum.inl q) + x (Sum.inl q)) (gb l 0) 0 =
      false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q from Sum.inr_ne_inl)]
    exact congrFun (hz.2 _) 0
  exact ((pas_idle _ (gb l 0) 0 _ _ 0 (congrFun (hx.2 _) 0) hz0 _).append h1).append
    (pas_idle _ (gb l 0) 0 x z 0 (congrFun (hx.2 _) 0) (congrFun (hz.2 _) 0) _)

/-- **The gadget of a Hadamard gate**: `X^x Z^z` comes from `X^z Z^x`, with no phase since two
codewords of the simplex code overlap in an even number of positions. -/
theorem pas_gad_wait_had (l : L) (q : Q) (hp : isHAt P ph₀ l = false)
    (hh : isHAt P had₀ l = true) (x z : BN Q L (Lnk P) → W7) (hx : Good x) (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.wait q)))
      (bw (Function.update x (Sum.inl q) (z (Sum.inl q)))
        (Function.update z (Sum.inl q) (x (Sum.inl q))) 0) (bw x z 0) := by
  rw [gProg_eq]
  have h1 := pas_twait_had (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
    (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (fun i => hp)
    (fun i => hh) (List.finRange 7) (List.nodup_finRange 7)
    (Function.update x (Sum.inl q) (z (Sum.inl q)))
    (Function.update z (Sum.inl q) (x (Sum.inl q))) 0
  simp only [List.mem_finRange, ↓reduceIte, Function.update_self, Function.update_idem,
    Function.update_eq_self, zero_add] at h1
  rw [had_sum _ (mem_simplexWords _ (hz.1 q)) _ (mem_simplexWords _ (hx.1 q))] at h1
  have hx0 : Function.update x (Sum.inl q) (z (Sum.inl q)) (gb l 0) 0 = false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q from Sum.inr_ne_inl)]
    exact congrFun (hx.2 _) 0
  have hz0 : Function.update z (Sum.inl q) (x (Sum.inl q)) (gb l 0) 0 = false := by
    rw [Function.update_of_ne (show (gb l 0 : BN Q L (Lnk P)) ≠ Sum.inl q from Sum.inr_ne_inl)]
    exact congrFun (hz.2 _) 0
  exact ((pas_idle _ (gb l 0) 0 _ _ 0 hx0 hz0 _).append h1).append
    (pas_idle _ (gb l 0) 0 x z 0 (congrFun (hx.2 _) 0) (congrFun (hz.2 _) 0) _)

/-- **The gadget of a wait** with no gate passes every operator on the data blocks. -/
theorem pas_gad_wait_id (l : L) (q : Q) (hp : isHAt P ph₀ l = false)
    (hh : isHAt P had₀ l = false) (x z : BN Q L (Lnk P) → W7) (hx : Good x) (hz : Good z) :
    Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀)
      (gProg (gs P l) (gadOp l (.wait q))) (bw x z 0) (bw x z 0) := by
  rw [gProg_eq]
  exact ((pas_idle _ (gb l 0) 0 x z 0 (congrFun (hx.2 _) 0) (congrFun (hz.2 _) 0) _).append
    (pas_twait_id (β := ftBasis P β₀ false) (h := ftHad P had₀) (p := ftHad P ph₀)
      (d := ftDg P dg₀) (fun i => gs P l (Sum.inr (false, i))) (Sum.inl q) (fun i => hp)
      (fun i => hh) x z 0 _)).append
    (pas_idle _ (gb l 0) 0 x z 0 (congrFun (hx.2 _) 0) (congrFun (hz.2 _) 0) _)

/-- **The block of a location** of `C` in `FT(C)`: an operator on the data blocks with codewords
after the block comes from one before it, which vanishes on the qubit that the location prepares
and on every other qubit outside the location where the operator after it vanishes. -/
theorem pas_blockProg (y : L × Op Q) (x z : BN Q L (Lnk P) → W7) (hx : Good x) (hz : Good z) :
    ∃ x₀ z₀ : BN Q L (Lnk P) → W7, Good x₀ ∧ Good z₀ ∧
      (∀ q, (x₀ (Sum.inl q) ≠ 0 ∨ z₀ (Sum.inl q) ≠ 0) → y.2 ≠ .prep q ∧
        ((x (Sum.inl q) ≠ 0 ∨ z (Sum.inl q) ≠ 0) ∨ (q ∈ y.2.supp ∧ ∀ q', y.2 ≠ .prep q'))) ∧
      Pas (ftBasis P β₀ false) (ftHad P had₀) (ftHad P ph₀) (ftDg P dg₀) (blockProg P y)
        (bw x₀ z₀ 0) (bw x z 0) := by
  obtain ⟨l, op⟩ := y
  have hecs := pas_ecsOf β₀ had₀ ph₀ dg₀ (P := P) l x z 0 hx hz op.supp
  cases op with
  | prep q =>
    refine ⟨Function.update x (Sum.inl q) 0, Function.update z (Sum.inl q) 0,
      hx.update q exact_zero, hz.update q exact_zero, fun q' hq' => ?_,
      (pas_gad_prep β₀ had₀ ph₀ dg₀ l q x z hx hz).append hecs⟩
    have hne : q' ≠ q := by
      rintro rfl
      simp at hq'
    refine ⟨fun e => hne (Op.prep.inj e).symm, Or.inl ?_⟩
    rwa [Function.update_of_ne (fun e => hne (Sum.inl_injective e)),
      Function.update_of_ne (fun e => hne (Sum.inl_injective e))] at hq'
  | cnot a c hac =>
    obtain ⟨c', t', hct⟩ : ∃ c' t' : Q, (c', t') = if β₀ l then (c, a) else (a, c) :=
      ⟨_, _, rfl⟩
    have hmem : ∀ q', q' ≠ a → q' ≠ c → q' ≠ c' ∧ q' ≠ t' := by
      intro q' ha hc
      cases hb : β₀ l <;> rw [hb] at hct <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq] at hct <;> rw [hct.1, hct.2] <;> exact ⟨by assumption, by assumption⟩
    have hgood : ∀ u v : Q, Exact (x (Sum.inl u) + x (Sum.inl v)) false ∧
        Exact (z (Sum.inl u) + z (Sum.inl v)) false :=
      fun u v => ⟨(hx.1 u).add (hx.1 v), (hz.1 u).add (hz.1 v)⟩
    refine ⟨_, _, hx.update t' (hgood t' c').1, hz.update c' (hgood c' t').2, fun q' hq' => ?_,
      (pas_gad_cnot β₀ had₀ ph₀ dg₀ l a c hac c' t' hct x z hx hz).append hecs⟩
    refine ⟨nofun, ?_⟩
    by_cases hq : q' = a ∨ q' = c
    · refine Or.inr ⟨?_, fun _ => nofun⟩
      rcases hq with rfl | rfl <;> simp [Op.supp]
    · push Not at hq
      obtain ⟨h1, h2⟩ := hmem q' hq.1 hq.2
      left
      rwa [Function.update_of_ne (fun e => h2 (Sum.inl_injective e)),
        Function.update_of_ne (fun e => h1 (Sum.inl_injective e))] at hq'
  | meas q =>
    exact ⟨x, z, hx, hz, fun q' hq' => ⟨nofun, Or.inl hq'⟩,
      (pas_gad_meas β₀ had₀ ph₀ dg₀ l q x z hx hz).append hecs⟩
  | wait q =>
    have hsupp : ∀ q', (q' ∈ (Op.wait q).supp ∧ ∀ q'', Op.wait q ≠ .prep q'') ∨ q' ≠ q :=
      fun q' => by
        by_cases hq : q' = q
        · subst hq
          exact Or.inl ⟨by simp [Op.supp], fun _ => nofun⟩
        · exact Or.inr hq
    cases hp : isHAt P ph₀ l
    · cases hh : isHAt P had₀ l
      · exact ⟨x, z, hx, hz, fun q' hq' => ⟨nofun, Or.inl hq'⟩,
          (pas_gad_wait_id β₀ had₀ ph₀ dg₀ l q hp hh x z hx hz).append hecs⟩
      · refine ⟨_, _, hx.update q (hz.1 q), hz.update q (hx.1 q), fun q' hq' => ?_,
          (pas_gad_wait_had β₀ had₀ ph₀ dg₀ l q hp hh x z hx hz).append hecs⟩
        refine ⟨nofun, ?_⟩
        rcases hsupp q' with h1 | h1
        · exact Or.inr h1
        · left
          rwa [Function.update_of_ne (fun e => h1 (Sum.inl_injective e)),
            Function.update_of_ne (fun e => h1 (Sum.inl_injective e))] at hq'
    · refine ⟨_, _, hx, hz.update q ((hz.1 q).add (hx.1 q)), fun q' hq' => ?_,
        (pas_gad_wait_ph β₀ had₀ ph₀ dg₀ l q hp x z hx hz).append hecs⟩
      refine ⟨nofun, ?_⟩
      rcases hsupp q' with h1 | h1
      · exact Or.inr h1
      · left
        rwa [Function.update_of_ne (fun e => h1 (Sum.inl_injective e))] at hq'

end FTBlocks

/-- **The qubits of a location are prepared before it**, in a program whose locations other
than preparations act on qubits of `S` or prepared before. -/
theorem prepared_of_prepFirstS {L Q : Type} (y : L × Op Q)
    (hy : ∀ q', y.2 ≠ .prep q') (q : Q) (hq : q ∈ y.2.supp) :
    ∀ (P₁ P₂ : List (L × Op Q)) (S : Set Q), PrepFirstS S (P₁ ++ y :: P₂) →
      q ∈ S ∨ ∃ y' ∈ P₁, y'.2 = .prep q
  | [], P₂, S, hP => by
    left
    obtain ⟨l, op⟩ := y
    cases op with
    | prep q' => exact absurd rfl (hy q')
    | cnot a b _ =>
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [hP.1, hP.2.1]
    | meas q' =>
      simp only [Op.supp, List.mem_singleton] at hq
      exact hq ▸ hP.1
    | wait q' =>
      simp only [Op.supp, List.mem_singleton] at hq
      exact hq ▸ hP.1
  | x :: P₁, P₂, S, hP => by
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q' =>
      rcases prepared_of_prepFirstS y hy q hq P₁ P₂ _ hP with h | ⟨y', hy', e⟩
      · rcases Set.mem_insert_iff.mp h with rfl | h
        · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
        · exact Or.inl h
      · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', e⟩
    | cnot a b _ =>
      rcases prepared_of_prepFirstS y hy q hq P₁ P₂ S hP.2.2 with h | ⟨y', hy', e⟩
      · exact Or.inl h
      · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', e⟩
    | meas q' =>
      rcases prepared_of_prepFirstS y hy q hq P₁ P₂ S hP.2 with h | ⟨y', hy', e⟩
      · exact Or.inl h
      · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', e⟩
    | wait q' =>
      rcases prepared_of_prepFirstS y hy q hq P₁ P₂ S hP.2 with h | ⟨y', hy', e⟩
      · exact Or.inl h
      · exact Or.inr ⟨y', List.mem_cons_of_mem _ hy', e⟩

/-- **A clean pass from the identity fixes the ideal run**: the pure frame of its operator fixes
the ideal run of a prefix of the program. -/
theorem act_of_pas (D : STower.Circuit Out) (P₁ P₂ : List (D.L × Op D.Q))
    (hP : D.prog = P₁ ++ P₂) (T : Pauli D.Q) (h : Pas D.basis D.had D.ph D.dg P₁ 1 T) :
    (⟨0, fun _ _ => 1, T⟩ : PFrame D.L D.Q).act (runC P₁ (idealM D)) =
      runC P₁ (idealM D) := by
  have hnd : (P₁.map Prod.fst).Nodup := by
    have := D.nodup
    rw [hP, List.map_append] at this
    exact (List.nodup_append.mp this).1
  obtain ⟨g, hg⟩ := h.exists_xRun hnd
  obtain ⟨k', e⟩ := hg 0
  have key := foldl_slotC_xRun D.basis D.had D.ph D.dg g (idealM D) P₁ hnd
    (fun x hx => idealM_eq D (hP ▸ List.mem_append_left _ hx)) ⟨0, 0, 0, 1⟩ cfg0
    (fun _ _ => ⟨rfl, rfl⟩)
  have h0 : (⟨0, 0, 0, 1⟩ : XFr D.L D.Q).toP.act cfg0 = cfg0 := act_cfg0_z 0
  have hT : (⟨0, 0, k', T⟩ : XFr D.L D.Q).toP = ⟨0, fun _ _ => 1, T⟩ := by
    simp only [XFr.toP]
    congr 1
  rw [h0, e, hT] at key
  exact key.symm

/-- The word `d` on the seven qubits of the block `Sum.inl q`, as words of the blocks. -/
theorem qubWord_inl {Q' Lb : Type} [DecidableEq Q'] [DecidableEq Lb] (q : Q') (d : W7) :
    qubWord (fun i => ((Sum.inl q : Q' ⊕ Lb), i)) d =
      fun r => bf (Function.update (0 : Q' ⊕ Lb → W7) (Sum.inl q) d r.1 r.2) := by
  funext ⟨b, j⟩
  simp only [qubWord]
  by_cases hb : b = Sum.inl q
  · subst hb
    refine (Finset.sum_eq_single j
      (fun i _ hij => ite_eq_right fun e => hij (congrArg Prod.snd e))
      (fun h => absurd (Finset.mem_univ j) h)).trans ?_
    rw [ite_eq_left rfl, Function.update_self]
    rfl
  · refine (Finset.sum_eq_zero fun i _ =>
      ite_eq_right fun e => hb (congrArg Prod.fst e).symm).trans ?_
    rw [Function.update_of_ne hb]
    rfl

/-- **The stabilizers of the encoded data come from the identity** through every prefix of the
blocks of `FT(C)`: an operator with codewords on the data blocks of prepared qubits. -/
theorem pas_prefix (E : STower.Circuit Out) (hPS : PrepFirstS ∅ E.fixC.prog) :
    ∀ (P₁ P₂ : List (E.fixC.L × Op E.fixC.Q)), E.fixC.prog = P₁ ++ P₂ →
      ∀ x z : BN E.fixC.Q E.fixC.L (Lnk E.fixC.prog) → W7, Good x → Good z →
      (∀ q, (x (Sum.inl q) ≠ 0 ∨ z (Sum.inl q) ≠ 0) → ∃ y ∈ P₁, y.2 = .prep q) →
      Pas (ftBasis E.fixC.prog E.fixC.basis false) (ftHad E.fixC.prog E.fixC.had)
        (ftHad E.fixC.prog E.fixC.ph) (ftDg E.fixC.prog E.fixC.dg)
        (P₁.flatMap (blockProg E.fixC.prog)) 1 (bw x z 0) := by
  intro P₁
  induction P₁ using List.reverseRecOn with
  | nil =>
    intro P₂ _ x z hx hz hs
    have ex : x = 0 := funext fun b => by
      rcases b with q | a
      · by_contra hne
        obtain ⟨y, hy, -⟩ := hs q (Or.inl hne)
        simp at hy
      · exact hx.2 a
    have ez : z = 0 := funext fun b => by
      rcases b with q | a
      · by_contra hne
        obtain ⟨y, hy, -⟩ := hs q (Or.inr hne)
        simp at hy
      · exact hz.2 a
    subst ex ez
    exact Pas.nil _
  | append_singleton P₁ y ih =>
    intro P₂ hP x z hx hz hs
    obtain ⟨x₀, z₀, hx₀, hz₀, hsupp, hpas⟩ := pas_blockProg E.fixC.basis E.fixC.had E.fixC.ph
      E.fixC.dg (P := E.fixC.prog) y x z hx hz
    have hP' : E.fixC.prog = P₁ ++ y :: P₂ := by
      rw [hP, List.append_assoc, List.singleton_append]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine (ih (y :: P₂) hP' x₀ z₀ hx₀ hz₀ fun q hq => ?_).append hpas
    obtain ⟨hne, h1 | ⟨hmem, hnp⟩⟩ := hsupp q hq
    · obtain ⟨y', hy', e⟩ := hs q h1
      rcases List.mem_append.mp hy' with h | h
      · exact ⟨y', h, e⟩
      · rw [List.mem_singleton] at h
        subst h
        exact absurd e hne
    · rcases prepared_of_prepFirstS y hnp q hmem P₁ P₂ ∅ (hP' ▸ hPS) with h | h
      · exact absurd h (Set.notMem_empty q)
      · exact h

/-- **The stabilizers of the code fix the run after every block of the program** (Sections
12.3 and 13.1.2): for a prefix of the program of `E`, a qubit prepared in it and a word `d` of
the simplex code, the operator `X` (`t = false`) or `Z` (`t = true`) of `d` on the data block
of the qubit fixes the ideal run of the blocks of the prefix. -/
theorem act_code_prefix (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog)
    (P₁ P₂ : List (E.fixC.L × Op E.fixC.Q)) (h : E.fixC.prog = P₁ ++ P₂) (q : E.Q)
    (hq : ∃ x ∈ P₁, x.2 = Op.prep q) (d : W7) (hd : Exact d false) (t : Bool) :
    (⟨0, fun _ _ => 1, if t then ⟨0, qubWord (dataQub E σ q) d, 0⟩
        else ⟨qubWord (dataQub E σ q) d, 0, 0⟩⟩ : PFrame (sft E.fixC).L (sft E.fixC).Q).act
        (runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC))) =
      runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC)) := by
  have hPS : PrepFirstS ∅ E.fixC.prog := by
    have h' := prepFirstS_fixP (T := (∅ : Finset E.Q)) (S := ∅) (by simp) hE.prepFirst
    rwa [Finset.coe_empty] at h'
  set D : BN E.fixC.Q E.fixC.L (Lnk E.fixC.prog) → W7 := Function.update 0 (Sum.inl q) d
    with hD
  have hg0 : Good (0 : BN E.fixC.Q E.fixC.L (Lnk E.fixC.prog) → W7) :=
    ⟨fun _ => exact_zero, fun _ => rfl⟩
  have hgD : Good D := hg0.update q hd
  have hsD : ∀ q', D (Sum.inl q') ≠ 0 → q' = q := fun q' hq' => by
    by_contra hne
    rw [hD, Function.update_of_ne (fun e => hne (Sum.inl_injective e))] at hq'
    exact hq' rfl
  have key := pas_prefix E hPS P₁ P₂ h (if t then 0 else D) (if t then D else 0)
    (by cases t <;> assumption) (by cases t <;> assumption) fun q' hq' => by
      have : q' = q := by
        cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, ne_eq,
          not_true_eq_false, false_or, or_false] at hq' <;> exact hsD q' hq'
      exact this ▸ hq
  have hT : (if t then (⟨0, qubWord (dataQub E σ q) d, 0⟩ : Pauli (sft E.fixC).Q)
      else ⟨qubWord (dataQub E σ q) d, 0, 0⟩) = bw (if t then 0 else D) (if t then D else 0) 0 := by
    have hW := qubWord_inl (Lb := (E.L × Fin 3) ⊕ (Lnk E.fixC.prog × Bool × Fin 3)) q d
    cases t
    · exact congrArg (fun w => (⟨w, 0, 0⟩ : Pauli (sft E.fixC).Q)) hW
    · exact congrArg (fun w => (⟨0, w, 0⟩ : Pauli (sft E.fixC).Q)) hW
  rw [hT]
  exact act_of_pas (sft E.fixC) _ (P₂.flatMap (blockProg E.fixC.prog))
    ((congrArg (fun P => P.flatMap (blockProg E.fixC.prog)) h).trans List.flatMap_append) _ key

/-! ### The qubits flipped by a stabilizer are prepared -/

section Prepared

variable {L Q : Type} [DecidableEq Q]

/-- A qubit outside `T` that no preparation of `fixP T P` prepares is on no location of `P`,
if the locations of `P` that are not waits act on the qubits of `S ⊆ T` or prepared in `P`. -/
theorem notMem_supp_of_forall_ne_prep {had : L → Bool} (q : Q) :
    ∀ (P : List (L × Op Q)) (S : Set Q) (T : Finset Q), PrepFirstH had S P → S ⊆ ↑T →
      q ∉ T → (∀ y ∈ fixP T P, y.2 ≠ .prep q) → ∀ y ∈ P, q ∉ y.2.supp
  | [], _, _, _, _, _, _, _, hy, _ => absurd hy List.not_mem_nil
  | x :: P, S, T, hP, hST, hqT, hfix, y, hy, hqy => by
    obtain ⟨l, op⟩ := x
    rcases List.mem_cons.mp hy with rfl | hy'
    · cases op with
      | prep q' =>
        simp only [Op.supp, List.mem_singleton] at hqy
        subst hqy
        exact hfix _ List.mem_cons_self rfl
      | cnot a b _ =>
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hqy
        rcases hqy with rfl | rfl
        · exact hqT (hST hP.1)
        · exact hqT (hST hP.2.1)
      | meas q' =>
        simp only [Op.supp, List.mem_singleton] at hqy
        subst hqy
        exact hqT (hST hP.1)
      | wait q' =>
        simp only [Op.supp, List.mem_singleton] at hqy
        subst hqy
        simp only [fixP, hqT, ↓reduceIte] at hfix
        exact hfix _ List.mem_cons_self rfl
    · cases op with
      | prep q' =>
        refine notMem_supp_of_forall_ne_prep q P (insert q' S) (insert q' T) hP ?_ ?_
          (fun z hz => hfix z (List.mem_cons_of_mem _ hz)) y hy' hqy
        · rw [Finset.coe_insert]
          exact Set.insert_subset_insert hST
        · rw [Finset.mem_insert, not_or]
          refine ⟨fun e => ?_, hqT⟩
          subst e
          exact hfix _ List.mem_cons_self rfl
      | cnot a b _ =>
        exact notMem_supp_of_forall_ne_prep q P S T hP.2.2 hST hqT
          (fun z hz => hfix z (List.mem_cons_of_mem _ hz)) y hy' hqy
      | meas q' =>
        exact notMem_supp_of_forall_ne_prep q P S T hP.2 hST hqT
          (fun z hz => hfix z (List.mem_cons_of_mem _ hz)) y hy' hqy
      | wait q' =>
        by_cases hq' : q' ∈ T
        · simp only [fixP, hq', ↓reduceIte] at hfix
          exact notMem_supp_of_forall_ne_prep q P S T hP.2 hST hqT
            (fun z hz => hfix z (List.mem_cons_of_mem _ hz)) y hy' hqy
        · simp only [fixP, hq', ↓reduceIte] at hfix
          refine notMem_supp_of_forall_ne_prep q P S (insert q' T) hP.2
            (hST.trans (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)) ?_
            (fun z hz => hfix z (List.mem_cons_of_mem _ hz)) y hy' hqy
          rw [Finset.mem_insert, not_or]
          refine ⟨fun e => ?_, hqT⟩
          subst e
          exact hfix _ List.mem_cons_self rfl

variable [DecidableEq L]

/-- A binary symplectic path does not change the `X` bit of a qubit on which no location of the
program acts. -/
theorem spath_x_of_notMem {β h p : L → Bool} {A : Finset L} (q : Q) :
    ∀ (P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2)) (F : L → Bool),
      SPath β h p A P w w' F → (∀ y ∈ P, q ∉ y.2.supp) → w'.1 q = w.1 q
  | [], w, w', _, hs, _ => by
    change w' = w at hs
    rw [hs]
  | y :: P, w, w', F, hs, hq => by
    have hq' : ∀ z ∈ P, q ∉ z.2.supp := fun z hz => hq z (List.mem_cons_of_mem _ hz)
    have hy : q ∉ y.2.supp := hq y List.mem_cons_self
    unfold SPath at hs
    split_ifs at hs with hA
    · exact spath_x_of_notMem q P w w' F hs.2.2 hq'
    · obtain ⟨w₁, hst, hs⟩ := hs
      rw [spath_x_of_notMem q P w₁ w' F hs hq']
      obtain ⟨l, op⟩ := y
      cases op with
      | prep q' =>
        exact (hst.2.1 q fun e => hy (by simp [Op.supp, e])).1
      | meas q' =>
        exact (hst.2.1 q fun e => hy (by simp [Op.supp, e])).1
      | cnot a b _ =>
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [hst.2]
        split_ifs <;> simp [cxz, Function.update_of_ne hy.1, Function.update_of_ne hy.2]
      | wait q' =>
        simp only [Op.supp, List.mem_singleton] at hy
        rw [hst.2]
        split_ifs <;> simp [sxz, hxz, Function.update_of_ne hy]

end Prepared

/-- **A qubit whose `X` bit a stabilizer of `E` sets is prepared** in the program of `E` with
its waits on unprepared qubits turned into preparations. -/
theorem exists_prep_of_stab (E : STower.Circuit Out) (hE : PrepFirstH E.gates ∅ E.prog)
    {Ω : Finset E.L} {V : PFrame E.L E.Q} (hV : Stab E Ω V) (q : E.Q) (hq : V.pauli.x q = 1) :
    ∃ x ∈ E.fixC.prog, x.2 = Op.prep q := by
  by_contra hne
  push Not at hne
  obtain ⟨U, h0, hu, hch⟩ := hV
  have hs := spath_of_achain E E.nodup hch
  have hnot := notMem_supp_of_forall_ne_prep q E.prog ∅ ∅ hE (by simp) (by simp) hne
  have e := spath_x_of_notMem q E.prog _ _ V.flip hs hnot
  rw [pauli_x_eq_zero_of_act hu h0] at e
  simp only [hq, Pi.zero_apply] at e
  exact one_ne_zero e

/-- **The flip of the data block of a qubit that a stabilizer flips fixes the ideal run.** -/
theorem act_flFrame_data (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (q : E.Q)
    (hq : Sum.inr q ∈ flipped E (V.flip, V.pauli.x)) (d : W7) (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inr q) d) (blkX E σ (Sum.inr q) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  have hx : V.pauli.x q = 1 := by
    rw [flipped, Finset.mem_toList, Finset.mem_filter] at hq
    simpa [cfgIdx] using hq.2
  obtain ⟨x, hx₁, hx₂⟩ := exists_prep_of_stab E hE hV q hx
  have hU := act_code_prefix E σ hE E.fixC.prog [] (List.append_nil _).symm q ⟨x, hx₁, hx₂⟩
    d hd false
  have key := act_runC_ftW E σ hE hσ _ hU
  have hfr : flFrame E σ (blkT E σ (Sum.inr q) d) (blkX E σ (Sum.inr q) d) =
      ⟨Sum.elim (0 : (sft E.fixC).L → Bool) fun _ => false,
        Sum.elim (fun _ _ => (1 : ℂ)) fun _ _ => 1, ⟨qubWord (dataQub E σ q) d, 0, 0⟩⟩ := by
    simp only [flFrame, blkT, blkX, Sum.elim_inr]
    congr 1
    · funext l
      rcases l with l | l <;> exact ite_self false
    · funext l b
      rcases l with l | l <;> simp
    · simp only [GenPauli.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · funext z
        simp [mCopy, show (0 : Bool) = false from rfl]
      · funext z
        simp [mZ, show (0 : Bool) = false from rfl]
  rw [hfr]
  exact key

end QHam
