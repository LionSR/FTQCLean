/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordGramRecord

/-!
# Lemma 15.7: the amplitude-level frame push and spacetime stabilizers

`FTQCLean.FT.Tower.CoherentCliffordGramRecord` reduces Theorem 15.5 (coherent noise, as a
statistical distance) for every Clifford circuit to the translation form `QCoh.GramPeriodic` of
Lemma 15.7, and reduces that in turn to monomial symmetries of the good fault runs
(`QCoh.gramPeriodic_of_symm`). This file constructs the symmetries: Pauli frames acting on the
amplitude vectors of register and qubits, pushed through the locations of the circuit **at the
amplitude level**, and the spacetime stabilizers of a circuit avoiding a set of locations. It
reduces `GramPeriodic`, at every level, to two statements about the *ideal* tower only, with no
amplitudes, bath or noise: the base (the stabilizer formalism at level `0`, proved in
`FTQCLean.FT.Tower.CoherentCliffordStabilizer`) and the lifting step (one level of the Steane
simulation, `QCoh.LiftStab`).

## The model

* **Frames** (`QCoh.PFrame`): a flip `f` of the register cells, a phase `μ l b` for the value `b`
  of every cell `l`, and a Pauli operator `π` on the qubits (the library's `Pauli`, with its
  phase). A frame acts on amplitude vectors by
  `(U ξ)(s, x) = (∏ₗ μₗ(sₗ)) ∑_y π_{x y} ξ(s + f, y)` (`QCoh.PFrame.act`).
* **Frame steps** (`QCoh.FStep`): a location writing its cell `l` with the operators `K b` takes a
  frame clean at `l` to the frame flipping the cell by `a`, with the phase `ν b` on its value `b`
  and the Pauli operator `π'`, whenever `K b π = ν b (π' K (b + a))`; chains of steps along a
  program (`QCoh.Chain`).
* **Spacetime stabilizers avoiding `A`** (`QCoh.AChain`, `QCoh.Stab`): a chain along the program
  of the ideal circuit, from a frame fixing the initial state, which at the locations of `A` is
  clean at their cells and trivial on their qubits (`QCoh.PTriv`), and passes unchanged.

## Main statements

* `QCoh.slotC_act` (**the frame push through a location, at the amplitude level**) and
  `QCoh.act_runC_of_chain`: the last frame of a chain fixes the fault run if the first fixes the
  initial state.
* `QCoh.isLocalMat_mul_toMatrix`: a Pauli operator trivial on `S` commutes with every matrix acting
  on `S`; hence `QCoh.chain_of_achain` and `QCoh.Stab.act_runC` (**a spacetime stabilizer avoiding
  a fault path fixes every fault run on it**, whatever the operators at the faulty locations).
* `QCoh.PFrame.act_eq_mono`: a frame acts as a monomial `ξ ↦ ω · ξ ∘ σ`; `QCoh.regRec_add`.
* `QCoh.gramPeriodic_of_stab` (**the translation form from spacetime stabilizers**): if, for any
  two good fault paths of the level-`L` circuit and every period `t` of the ideal records, some
  spacetime stabilizer avoiding both paths shifts the decoded record by `t`, then
  `GramPeriodic C L`.
* `QCoh.BaseStab`, `QCoh.LiftStab`, `QCoh.exists_stab_of_lift`, `QCoh.gramPeriodic_of_lift`
  (**the induction on the levels**): from the base (every period of the ideal records of `C` is
  the record flip of a spacetime stabilizer of `C`) and the lifting step at every level,
  `GramPeriodic C L` holds for every `L`.

## What remains

`QCoh.LiftStab (towerS C k)` for every `k`: a spacetime stabilizer of the level-`k` circuit `D`
avoiding a set `Ψ` lifts, for any two fault paths of `FT(D.fixC)` whose bad locations
(Procedure 14.1) lie in `Ψ`, to a spacetime stabilizer of `FT(D.fixC)` avoiding both paths, whose
record flip the decoder `STower.decRecS` turns, for every record, into the record flip of the
stabilizer of `D`. It is a statement about Pauli frames on the ideal Steane gadgets (the
transversal logical operators, their representatives modulo the code stabilizers chosen to avoid
the faults of the good exRecs, routed through the three verified copies of `P0`), with no
amplitudes: the classical content of the book's \*-decoder argument (eq. (15.67)).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, eq. (15.67)), Section 6.1 (the action of Clifford gates
on Pauli operators), Section 6.2 (measurements of Pauli operators), Procedure 14.1.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower

/-! ### Pauli frames on configurations -/

section Frame

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **A Pauli frame on the configurations** of register and qubits: a flip of the register
cells, a phase for every value of every cell, and a Pauli operator on the qubits. It acts on
amplitude vectors by `(U ξ)(s, x) = (∏ₗ μₗ(sₗ)) ∑_y π_{x y} ξ(s + f, y)` (`QCoh.PFrame.act`). -/
structure PFrame (L Q : Type) where
  /-- The flipped cells. -/
  flip : L → Bool
  /-- The phase of every value of every cell. -/
  cph : L → Bool → ℂ
  /-- The Pauli operator on the qubits. -/
  pauli : Pauli Q

namespace PFrame

/-- The phase of a register. -/
noncomputable def ph (U : PFrame L Q) (s : L → Bool) : ℂ :=
  ∏ l, U.cph l (s l)

/-- **The action of a frame** on amplitude vectors. -/
noncomputable def act (U : PFrame L Q) (ξ : Cfg L Q → ℂ) : Cfg L Q → ℂ :=
  fun p => U.ph p.1 * (Pauli.toMatrix U.pauli *ᵥ fun y => ξ (p.1 + U.flip, y)) p.2

/-- A frame is **clean at the cell `l`** if it neither flips it nor reads it. -/
def Clean (U : PFrame L Q) (l : L) : Prop :=
  U.flip l = false ∧ U.cph l = fun _ => 1

/-- The frame after a location writing the cell `l`: the flip `a` and the phase `ν` of the cell,
and the new Pauli operator `π`. -/
def next (U : PFrame L Q) (l : L) (a : Bool) (ν : Bool → ℂ) (π : Pauli Q) : PFrame L Q :=
  ⟨Function.update U.flip l a, Function.update U.cph l ν, π⟩

omit [Fintype Q] [DecidableEq Q] in
theorem ph_update_of_clean {U : PFrame L Q} {l : L} (hU : U.cph l = fun _ => 1)
    (s : L → Bool) (c : Bool) : U.ph (Function.update s l c) = U.ph s := by
  unfold ph
  refine prod_congr rfl fun l' _ => ?_
  by_cases h : l' = l
  · subst h
    rw [hU]
  · rw [Function.update_of_ne h]

omit [Fintype Q] [DecidableEq Q] in
theorem ph_next {U : PFrame L Q} {l : L} (hU : U.cph l = fun _ => 1) (a : Bool)
    (ν : Bool → ℂ) (π : Pauli Q) (s : L → Bool) :
    (U.next l a ν π).ph s = ν (s l) * U.ph s := by
  unfold ph next
  have e : (fun l' => Function.update U.cph l ν l' (s l')) =
      Function.update (fun l' => U.cph l' (s l')) l (ν (s l)) := by
    funext l'
    by_cases h : l' = l
    · subst h
      simp
    · simp [Function.update_of_ne h]
  simp only
  rw [e, prod_update_of_mem (mem_univ l), ← mul_prod_erase univ (fun l' => U.cph l' (s l'))
    (mem_univ l), hU, one_mul, sdiff_singleton_eq_erase]

end PFrame

open PFrame

omit [Fintype L] in
theorem slotC_eq_mulVec (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (ξ : Cfg L Q → ℂ)
    (p : Cfg L Q) :
    slotC l M ξ p = (M (p.1 l) *ᵥ fun y => ξ (Function.update p.1 l false, y)) p.2 := rfl

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
theorem update_add_of_false {f : L → Bool} {l : L} (hf : f l = false) (s : L → Bool) :
    Function.update s l false + f = Function.update (s + f) l false := by
  funext l'
  by_cases h : l' = l
  · subst h
    simp [hf]
  · simp [Function.update_of_ne h]

/-- **The frame push through a location** (amplitude level): if the frame is clean at the cell of
the location and `K b π = ν b (π' K (b + a))` for both outcomes `b`, then pushing the frame
through the location gives the frame that flips the cell by `a`, multiplies its value `b` by
`ν b` and carries `π'`. -/
theorem slotC_act {U : PFrame L Q} {l : L} (hU : U.Clean l) (K : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (a : Bool) (ν : Bool → ℂ) (π' : Pauli Q)
    (h : ∀ b, K b * Pauli.toMatrix U.pauli = ν b • (Pauli.toMatrix π' * K (b + a)))
    (ξ : Cfg L Q → ℂ) : slotC l K (U.act ξ) = (U.next l a ν π').act (slotC l K ξ) := by
  funext p
  obtain ⟨s, x⟩ := p
  rw [slotC_eq_mulVec, act, ph_next hU.2]
  simp only [act, slotC_eq_mulVec]
  rw [ph_update_of_clean hU.2]
  have e1 : (fun y => U.ph s * (Pauli.toMatrix U.pauli *ᵥ fun y' =>
      ξ (Function.update s l false + U.flip, y')) y) =
      U.ph s • (Pauli.toMatrix U.pauli *ᵥ fun y' => ξ (Function.update (s + U.flip) l false, y'))
      := by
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
  rw [e1, e2, mulVec_smul, mulVec_mulVec, mulVec_mulVec, h (s l), smul_mulVec, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring_nf
  rfl

end Frame

/-! ### Chains of frames along a program -/

section Chain

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

open PFrame

/-- **One step of a frame through a location** writing the cell `l` with the operators `K`: the
frame is clean at `l` and `K b π = ν b (π' K (b + a))`, `ν` of modulus one; the frame after the
location is `U.next l a ν π'`. -/
def FStep (l : L) (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (U V : PFrame L Q) : Prop :=
  ∃ (a : Bool) (ν : Bool → ℂ) (π' : Pauli Q), U.Clean l ∧ (∀ b, star (ν b) * ν b = 1) ∧
    (∀ b, K b * Pauli.toMatrix U.pauli = ν b • (Pauli.toMatrix π' * K (b + a))) ∧
    V = U.next l a ν π'

/-- **A chain of frames** along a program with the location operators `M`: a frame step through
every location. -/
def Chain (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    List (L × Op Q) → PFrame L Q → PFrame L Q → Prop
  | [], U, V => U = V
  | x :: P, U, V => ∃ W, FStep x.1 (M x.1) U W ∧ Chain M P W V

/-- **The frame push along a program**: pushing the first frame of a chain through the program
gives its last frame. -/
theorem foldl_slotC_act (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (P : List (L × Op Q)) (U V : PFrame L Q) (ξ : Cfg L Q → ℂ), Chain M P U V →
      P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) (U.act ξ) =
        V.act (P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ)
  | [], U, V, ξ, h => by
    change U = V at h
    subst h
    rfl
  | x :: P, U, V, ξ, ⟨W, ⟨a, ν, π', hc, _, hK, hW⟩, hP⟩ => by
    subst hW
    simp only [List.foldl_cons]
    rw [slotC_act hc (M x.1) a ν π' hK]
    exact foldl_slotC_act M P _ V _ hP

/-- **A spacetime stabilizer fixes the fault run**: if the first frame of a chain fixes the
initial state, the last frame fixes the run. -/
theorem act_runC_of_chain {M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} {P : List (L × Op Q)}
    {U V : PFrame L Q} (h : Chain M P U V) (h0 : U.act cfg0 = cfg0) :
    V.act (runC P M) = runC P M := by
  unfold runC runF
  rw [← foldl_slotC_act M P U V cfg0 h, h0]

omit [Fintype L] in
theorem chain_cph_unit {M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} :
    ∀ {P : List (L × Op Q)} {U V : PFrame L Q}, Chain M P U V →
      (∀ l b, star (U.cph l b) * U.cph l b = 1) → ∀ l b, star (V.cph l b) * V.cph l b = 1
  | [], U, V, h, hU => by
    change U = V at h
    subst h
    exact hU
  | x :: P, U, V, ⟨W, ⟨a, ν, π', _, hν, _, hW⟩, hP⟩, hU => by
    refine chain_cph_unit hP fun l b => ?_
    subst hW
    by_cases hl : l = x.1
    · subst hl
      simp only [next, Function.update_self]
      exact hν b
    · simp only [next, Function.update_of_ne hl]
      exact hU l b

omit [Fintype L] in
/-- A chain only changes the cells of its locations. -/
theorem chain_flip_of_notMem {M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} :
    ∀ {P : List (L × Op Q)} {U V : PFrame L Q}, Chain M P U V →
      ∀ l, l ∉ P.map Prod.fst → V.flip l = U.flip l
  | [], U, V, h, _, _ => by
    change U = V at h
    subst h
    rfl
  | x :: P, U, V, ⟨W, ⟨a, ν, π', _, _, _, hW⟩, hP⟩, l, hl => by
    have hl' : l ∉ P.map Prod.fst := fun h => hl (List.mem_cons_of_mem _ h)
    have hx : l ≠ x.1 := fun h => hl (h ▸ List.mem_cons_self)
    rw [chain_flip_of_notMem hP l hl', hW]
    simp [next, Function.update_of_ne hx]

end Chain

/-! ### Pauli operators trivial on the qubits of a location -/

section Local

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A Pauli operator **trivial on `S`**. -/
def PTriv (π : Pauli Q) (S : Finset Q) : Prop :=
  ∀ q ∈ S, π.x q = 0 ∧ π.z q = 0

omit [Fintype Q] [DecidableEq Q] in
theorem vec_add_add_self (s x : Q → F2) : s + x + x = s := by
  rw [add_assoc, F2.vec_add_self, add_zero]

/-- **A Pauli operator trivial on `S` commutes with every matrix acting on `S`.** -/
theorem isLocalMat_mul_toMatrix {S : Finset Q} {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : IsLocalMat S N) {π : Pauli Q} (hπ : PTriv π S) :
    N * Pauli.toMatrix π = Pauli.toMatrix π * N := by
  ext t s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Pauli.toMatrix_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq' univ (s + π.x), ite_eq_left (mem_univ _)]
  have e : ∀ y : Q → F2, (t = y + π.x ↔ y = t + π.x) := fun y => by
    constructor
    · rintro rfl
      rw [vec_add_add_self]
    · rintro rfl
      rw [vec_add_add_self]
  simp only [e]
  rw [sum_ite_eq' univ (t + π.x), ite_eq_left (mem_univ _)]
  have htr : N (t + π.x) s = N t (s + π.x) := by
    have := hN.2 t (s + π.x) π.x fun q hq => (hπ q hq).1
    rw [vec_add_add_self] at this
    exact this
  rw [htr]
  by_cases h0 : N t (s + π.x) = 0
  · rw [h0]
    ring
  · have hagree : ∀ q ∉ S, t q = (s + π.x) q := by
      intro q hq
      by_contra hne
      exact h0 (hN.1 _ _ ⟨q, hq, hne⟩)
    have hdot : π.z ⬝ᵥ (t + π.x) = π.z ⬝ᵥ s := by
      unfold dotProduct
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ S
      · rw [(hπ q hq).2, zero_mul, zero_mul]
      · rw [Pi.add_apply, hagree q hq, Pi.add_apply, add_assoc, F2.add_self, add_zero]
    rw [hdot]
    ring

end Local

/-! ### The monomial form of a frame -/

section Mono

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

namespace PFrame

/-- The phase of a frame at a configuration. -/
noncomputable def mono (V : PFrame L Q) (p : Cfg L Q) : ℂ :=
  V.ph p.1 * (Complex.I ^ V.pauli.phase.val * (-1) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val)

/-- The permutation of the configurations of a frame: the flips of the register and the `X` part
on the qubits. -/
def shiftE (V : PFrame L Q) : Cfg L Q ≃ Cfg L Q :=
  Equiv.addRight (V.flip, V.pauli.x)

omit [DecidableEq L] in
/-- **A frame acts as a monomial**: `(V ξ)(p) = ω(p) ξ(σ p)`. -/
theorem act_eq_mono (V : PFrame L Q) (ξ : Cfg L Q → ℂ) :
    V.act ξ = fun p => V.mono p * ξ (V.shiftE p) := by
  funext p
  obtain ⟨s, x⟩ := p
  simp only [act, mono, shiftE, Equiv.coe_addRight, Prod.mk_add_mk]
  rw [mulVec, dotProduct]
  simp only [Pauli.toMatrix_apply, ite_mul, zero_mul]
  have e : ∀ y : Q → F2, (x = y + V.pauli.x ↔ y = x + V.pauli.x) := fun y => by
    constructor
    · rintro rfl
      rw [vec_add_add_self]
    · rintro rfl
      rw [vec_add_add_self]
  simp only [e]
  rw [sum_ite_eq' univ (x + V.pauli.x), ite_eq_left (mem_univ _)]
  ring

theorem star_mul_self_I_pow (n : ℕ) : star (Complex.I ^ n) * Complex.I ^ n = 1 := by
  rw [Complex.star_def, map_pow, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow]

theorem star_mul_self_neg_one_pow (n : ℕ) : star ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
  rw [Complex.star_def, map_pow, map_neg, map_one, ← mul_pow]
  norm_num

omit [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem star_mul_self_ph {V : PFrame L Q} (hV : ∀ l b, star (V.cph l b) * V.cph l b = 1)
    (s : L → Bool) : star (V.ph s) * V.ph s = 1 := by
  unfold ph
  rw [Complex.star_def, map_prod, ← prod_mul_distrib]
  exact prod_eq_one fun l _ => hV l (s l)

omit [DecidableEq L] [DecidableEq Q] in
theorem star_mul_self_mono {V : PFrame L Q} (hV : ∀ l b, star (V.cph l b) * V.cph l b = 1)
    (p : Cfg L Q) : star (V.mono p) * V.mono p = 1 := by
  unfold mono
  rw [star_mul', star_mul']
  calc star (V.ph p.1) * (star (Complex.I ^ V.pauli.phase.val) *
        star ((-1 : ℂ) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val)) *
        (V.ph p.1 * (Complex.I ^ V.pauli.phase.val *
          (-1) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val)) =
      (star (V.ph p.1) * V.ph p.1) *
        ((star (Complex.I ^ V.pauli.phase.val) * Complex.I ^ V.pauli.phase.val) *
          (star ((-1 : ℂ) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val) *
            (-1) ^ (V.pauli.z ⬝ᵥ (p.2 + V.pauli.x)).val)) := by ring
    _ = 1 := by
      rw [star_mul_self_ph hV, star_mul_self_I_pow, star_mul_self_neg_one_pow, one_mul, one_mul]

end PFrame

omit [Fintype L] in
theorem foldl_qupd_add {L Q : Type} [DecidableEq L] (s s' : L → Bool) :
    ∀ (P : List (L × Op Q)) (r r' : L → Bool),
      P.foldl (fun r x => qupd x.1 x.2 (s x.1) r) r +
          P.foldl (fun r x => qupd x.1 x.2 (s' x.1) r) r' =
        P.foldl (fun r x => qupd x.1 x.2 ((s + s') x.1) r) (r + r')
  | [], r, r' => rfl
  | x :: P, r, r' => by
    simp only [List.foldl_cons]
    rw [foldl_qupd_add s s' P]
    congr 1
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q =>
      funext l'
      by_cases h : l' = l
      · subst h
        simp [qupd]
      · simp [qupd, Function.update_of_ne h]
    | _ => rfl

/-- **The record read from the register is additive.** -/
theorem regRec_add {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) (s s' : L → Bool) :
    regRec P (s + s') = regRec P s + regRec P s' := by
  unfold regRec
  rw [foldl_qupd_add s s' P 0 0, add_zero]

end Mono

/-! ### Spacetime stabilizers of a circuit, avoiding a set of locations -/

section Stab

variable {Out : Type}

open PFrame

/-- **One step of a spacetime stabilizer avoiding `A`**: at a location of `A`, the frame is
clean at its cell, trivial on its qubits and passes unchanged; elsewhere it is pushed through
the ideal location. -/
def AStep (D : STower.Circuit Out) (A : Finset D.L) (x : D.L × Op D.Q)
    (U V : PFrame D.L D.Q) : Prop :=
  (x.1 ∈ A → U.Clean x.1 ∧ PTriv U.pauli (opSupp x.2) ∧ V = U.next x.1 false (fun _ => 1) U.pauli)
    ∧ (x.1 ∉ A → FStep x.1 (idealK D x) U V)

/-- **A chain of frames of a circuit avoiding the locations of `A`.** -/
def AChain (D : STower.Circuit Out) (A : Finset D.L) :
    List (D.L × Op D.Q) → PFrame D.L D.Q → PFrame D.L D.Q → Prop
  | [], U, V => U = V
  | x :: P, U, V => ∃ W, AStep D A x U W ∧ AChain D A P W V

/-- **A chain avoiding `A` is a chain of every fault run on a fault path inside `A`**: at the
locations of the path the fault run acts on the qubits of the location only, where the frame is
trivial. -/
theorem chain_of_achain (D : STower.Circuit Out) {A Φ : Finset D.L}
    {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ) (hΦ : Φ ⊆ A) :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A P U V →
      (∀ x ∈ P, x ∈ D.prog) → Chain M P U V
  | [], U, V, h, _ => h
  | x :: P, U, V, ⟨W, ⟨hA, hnA⟩, hP⟩, hsub => by
    have hx : x ∈ D.prog := hsub x List.mem_cons_self
    refine ⟨W, ?_, chain_of_achain D hM hΦ hP fun y hy => hsub y (List.mem_cons_of_mem _ hy)⟩
    by_cases hxA : x.1 ∈ A
    · obtain ⟨hc, htr, hW⟩ := hA hxA
      refine ⟨false, fun _ => 1, U.pauli, hc, fun _ => by simp, fun b => ?_, hW⟩
      have hloc : IsLocalMat (opSupp x.2) (M x.1 b) := by
        by_cases hxΦ : x.1 ∈ Φ
        · exact (hM x hx).2 hxΦ b
        · rw [(hM x hx).1 hxΦ]
          exact isLocalMat_skraus _ _ _ _ _ _
      rw [isLocalMat_mul_toMatrix hloc htr, one_smul, bool_add_false]
    · have hxΦ : x.1 ∉ Φ := fun h => hxA (hΦ h)
      rw [(hM x hx).1 hxΦ]
      exact hnA hxA

/-- **A spacetime stabilizer of the circuit `D` avoiding `A`**: a chain along the program of `D`
avoiding `A`, from a frame fixing the initial state, with phases of modulus one. -/
def Stab (D : STower.Circuit Out) (A : Finset D.L) (V : PFrame D.L D.Q) : Prop :=
  ∃ U : PFrame D.L D.Q, U.act cfg0 = cfg0 ∧ (∀ l b, star (U.cph l b) * U.cph l b = 1) ∧
    AChain D A D.prog U V

theorem Stab.cph_unit {D : STower.Circuit Out} {A : Finset D.L} {V : PFrame D.L D.Q}
    (h : Stab D A V) : ∀ l b, star (V.cph l b) * V.cph l b = 1 := by
  obtain ⟨U, _, hU, hch⟩ := h
  exact chain_cph_unit (chain_of_achain D (idealM_mem_frames D ∅) (empty_subset A) hch
    fun _ h => h) hU

/-- **A spacetime stabilizer avoiding a fault path fixes every fault run on it.** -/
theorem Stab.act_runC {D : STower.Circuit Out} {A Φ : Finset D.L} {V : PFrame D.L D.Q}
    (h : Stab D A V) (hΦ : Φ ⊆ A) {M : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hM : M ∈ Frames D Φ) : V.act (runC D.prog M) = runC D.prog M := by
  obtain ⟨U, h0, _, hch⟩ := h
  exact act_runC_of_chain (chain_of_achain D hM hΦ hch fun _ h => h) h0

/-- **The translation form of Lemma 15.7 from spacetime stabilizers**: if, for any two good fault
paths of the level-`L` circuit and every period `t` of the ideal records, a spacetime stabilizer
avoiding both paths shifts the decoded record by `t`, the translation form holds. -/
theorem gramPeriodic_of_stab (C : STower.Circuit Out) (L : ℕ)
    (h : ∀ Φ Φ' : Finset (towerS C L).L, cbadS C L Φ = ∅ → cbadS C L Φ' = ∅ →
      ∀ t, IsPeriod (C.recDist 0) t → ∃ V, Stab (towerS C L) (Φ ∪ Φ') V ∧
        ∀ r, decT C L (r + regRec (towerS C L).prog V.flip) = decT C L r + t) :
    GramPeriodic C L := by
  refine gramPeriodic_of_symm C L ?_
  rintro ξ ⟨Φ, hΦ, M, hM, rfl⟩ ξ' ⟨Φ', hΦ', M', hM', rfl⟩ t ht
  obtain ⟨V, hV, hdec⟩ := h Φ Φ' hΦ hΦ' t ht
  have e1 := hV.act_runC subset_union_left hM
  have e2 := hV.act_runC subset_union_right hM'
  rw [act_eq_mono] at e1 e2
  refine ⟨V.shiftE, V.mono, 1, star_mul_self_mono hV.cph_unit, fun p => ?_, by simp, ?_, ?_⟩
  · obtain ⟨s, x⟩ := p
    change decT C L (regRec (towerS C L).prog (s + V.flip)) = decT C L (regRec _ s) + t
    rw [regRec_add, hdec]
  · rw [one_smul]
    exact e1
  · rw [one_smul]
    exact e2

end Stab

/-! ### The induction on the levels -/

section Levels

variable {Out : Type}

/-- **The base of the induction** (the stabilizer formalism at level `0`): every period of the
ideal record distribution of `C` is the record flip of a spacetime stabilizer of `C`. -/
def BaseStab (C : STower.Circuit Out) : Prop :=
  ∀ t, IsPeriod (C.recDist 0) t → ∃ V, Stab C ∅ V ∧ regRec C.prog V.flip = t

/-- **The lifting step of the induction** (the fault tolerance of the Steane gadgets for
spacetime stabilizers): every spacetime stabilizer of `D` avoiding a set `Ψ` of locations lifts,
for any two fault paths of `FT(D')` (`D' = D.fixC`) whose bad locations lie in `Ψ`, to a
spacetime stabilizer of `FT(D')` avoiding both paths, whose record flip is decoded (by
`STower.decRecS`, for every record) into the record flip of the stabilizer of `D`. -/
def LiftStab (D : STower.Circuit Out) : Prop :=
  ∀ (Ψ : Finset D.L) (V : PFrame D.L D.Q), Stab D Ψ V →
    ∀ Φ Φ' : Finset (sft D.fixC).L,
      badX D.fixC.nodup Φ ∪ badX D.fixC.nodup Φ' ⊆ Ψ →
        ∃ V', Stab (sft D.fixC) (Φ ∪ Φ') V' ∧ ∀ r : (sft D.fixC).L → Bool,
          decRecS D.fixC.prog D.fixC.had D.fixC.ph D.fixC.basis false
              (r + regRec (sft D.fixC).prog V'.flip : (sft D.fixC).L → Bool) =
            (decRecS D.fixC.prog D.fixC.had D.fixC.ph D.fixC.basis false r : D.L → Bool) +
              regRec D.prog V.flip

/-- **The induction on the levels**: from the base and the lifting step at every level, every
period of the ideal records is the decoded record shift of a spacetime stabilizer of the
level-`L` circuit avoiding any two good fault paths. -/
theorem exists_stab_of_lift (C : STower.Circuit Out) (hB : BaseStab C)
    (hL : ∀ k, LiftStab (towerS C k)) :
    ∀ (L : ℕ) (Φ Φ' : Finset (towerS C L).L), cbadS C L Φ = ∅ → cbadS C L Φ' = ∅ →
      ∀ t, IsPeriod (C.recDist 0) t → ∃ V, Stab (towerS C L) (Φ ∪ Φ') V ∧
        ∀ r, decT C L (r + regRec (towerS C L).prog V.flip) = decT C L r + t
  | 0, Φ, Φ', hΦ, hΦ', t, ht => by
    change Φ = ∅ at hΦ
    change Φ' = ∅ at hΦ'
    subst hΦ hΦ'
    obtain ⟨V, hV, hflip⟩ := hB t ht
    refine ⟨V, by rw [union_empty]; exact hV, fun r => ?_⟩
    exact congrArg (fun x => r + x) hflip
  | L + 1, Φ, Φ', hΦ, hΦ', t, ht => by
    obtain ⟨V, hV, hdec⟩ := exists_stab_of_lift C hB hL L _ _ hΦ hΦ' t ht
    obtain ⟨V', hV', hdec'⟩ := hL L _ V hV Φ Φ' subset_rfl
    refine ⟨V', hV', fun r => ?_⟩
    exact (congrArg (decT C L) (hdec' r)).trans (hdec _)

/-- **Lemma 15.7 (translation form) from the base and the lifting step.** -/
theorem gramPeriodic_of_lift (C : STower.Circuit Out) (hB : BaseStab C)
    (hL : ∀ k, LiftStab (towerS C k)) (L : ℕ) : GramPeriodic C L :=
  gramPeriodic_of_stab C L (exists_stab_of_lift C hB hL L)

end Levels

end QCoh
