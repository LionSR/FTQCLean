/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.TwirledNoise
import FTQCLean.FT.Tower.QuantumLocal
import FTQCLean.FT.Tower.MagicTower

/-!
# All preparations at the start

Gottesman's Section 15.4.3 (p. 295) on dephasing noise without fresh ancillas: "If we prepare
ancillas at the beginning of the computation in the state `|0⟩`, they will stay there unchanged
until we need them. Therefore, in this case it is acceptable to have no fresh ancillas. However,
with dephasing noise, there is no way to reset used ancillas. For a computation of length `T`
using `n` qubits, we will need a total of `O(n T)` ancillas, and we must have them all from the
start. We get a weakened threshold theorem". `FTQCLean.FT.Tower.CliffordDephasing` proves the
dephasing threshold with fresh preparations, and the remark that a `Z` flip of a fresh `|0⟩` is
harmless. This file constructs the circuit with all its preparations at the start, by a
relabelling of the qubits, and proves that it has exactly the Born rule of the original circuit,
with the faults of the stored qubits moved to the preparations.

**The construction** (`Hoist.hoist`). The wires of `hoist B` are the qubits `inl q` of `B` and one
stored wire `inr l` per label `l` of `B`. Its program first prepares every stored wire in `|0⟩`,
then runs the locations of `B` on the current wires of their qubits (`Hoist.relab`): the
preparation of `q` at `l` becomes the first use of the stored wire `inr l` (a wait for `|0⟩`, a
Hadamard gate for `|+⟩`), after which `inr l` is the wire of `q`; every other location is moved
along the current wire map (`QLocal.mapOp`). Nothing is prepared after the start
(`Hoist.isPrep_body`); `hoist B` has `|Q_B| + |L_B|` qubits (`Hoist.card_hoist_Q`).

**The simulation** (`Hoist.sback_relab`). In the Heisenberg picture, the backward evolutions of
`B` and of the body of `hoist B` stay related (`Hoist.Rel`): the operator of `B` is the operator
on the wires read through the current wire map, with a phase from the `Z` parts on the stored
wires already prepared (`Hoist.offs`); the wires off the map carry no `X` part. The preparations
at the start then close the stored wires (`Hoist.sback_front`): an operator with an `X` part on a
stored wire is annihilated, and a `Z` part contributes the sign of the bit flip of the stored
wire. A bit flip `b` of the stored wire `inr l` is therefore the fault `Hoist.tau β b` of `B` at
`l` (an `X` flip after a preparation of `|0⟩`, a `Z` flip after a preparation of `|+⟩`).

## Main statements

* `Hoist.heis_hoist`, `Hoist.recDist_hoist`, `Hoist.bornLaw_hoist` (**exact simulation**): with
  faults `F` at the locations and `G` at the preparations at the start, `hoist B` has the
  record distribution of `B` with the faults `Hoist.hFault B F G` (the record of the preparations
  at the start is `0`), hence the Born-rule outcome distribution of `B` with these faults.
* `Hoist.bornLaw_hoist_noX` (**stored `|0⟩` stay fresh**): faults of the stored wires without
  `X` flips (dephasing of any strength while they wait) do not change the outcome distribution.
* `Hoist.towerS_hoist_deph_statDist_le`, `Hoist.towerS_hoist_deph_threshold` (**the weakened
  threshold theorem**): the level-`l` Clifford tower with all its preparations at the start, under
  dephasing `p_z` of every location, any adversarial local stochastic Pauli noise of rate `p`, and
  any dephasing of the stored wires, is within `T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the
  ideal distribution if `p + 2 p_z ≤ p_th = 1 / 327645`; non-vacuity: `Hoist.phaseMinus_hoist_deph`
  with completely dephased stored wires.
* `Hoist.adaptive_hoist_deph_statDist_le`: the same for Clifford circuits with feed-forward
  (`ATower`), the controller decoding the record of the locations.
* `Hoist.recDistI_hoist`, `Hoist.magic_hoist_deph_statDist_le`: on an input `ρ` (the stored wires
  in `|0⟩`, `Hoist.hoistIn`, `Hoist.isDensity_hoistIn`), and the Clifford + `T` tower `MTower`
  with encoded magic states; non-vacuity: `Hoist.tInj_hoist_deph_statDist_le`, the `T` gate by
  injection with completely dephased stored wires.

## Restrictions

* The stored wires are noiseless while they wait, except for the faults `G` at their preparations
  at the start, which carry any fault of the stored wire before its first use; only faults
  without `X` flips are allowed in the threshold theorems (dephasing). Idle noise of the live
  qubits is that of the locations of `B`, as in the rest of the library.
* One stored wire per label is allocated, `|L_B| ≤ 450 ^ l T` for the tower of a circuit with
  `T` locations: the `O(n T)` count of the book up to the size of the code; the optimality of
  polynomial overhead for dephasing without fresh ancillas (p. 295) is not formalized.
* As in `FTQCLean.FT.Tower.MagicTower`, the magic states are a noiseless input encoded `l` times.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, p. 295; Theorem 14.7.
-/

open Matrix Finset

namespace Hoist

open CSSTower HTower STower

/-! ### A location moved along an injective map of qubits -/

section Comap

variable {Q P : Type} [DecidableEq Q] [DecidableEq P]

/-- An operator on `P` read on `Q` through `φ`. -/
def comapW (φ : Q → P) (w : PV P) : PV Q := (w.1, w.2.1 ∘ φ, w.2.2 ∘ φ)

theorem single_dot_comp [Fintype Q] [Fintype P] {φ : Q → P} (q : Q) (b : Bool) (u : P → Bool) :
    Pi.single (φ q) b ⬝ᵥ u = Pi.single q b ⬝ᵥ (u ∘ φ) := by
  rw [single_dotProduct, single_dotProduct, Function.comp_apply]

theorem dot_single_comp [Fintype Q] [Fintype P] {φ : Q → P} (q : Q) (b : Bool) (u : P → Bool) :
    u ⬝ᵥ Pi.single (φ q) b = (u ∘ φ) ⬝ᵥ Pi.single q b := by
  rw [dotProduct_single, dotProduct_single, Function.comp_apply]

omit [DecidableEq Q] in
theorem mapOp_of_inj {φ : Q → P} (hφ : Function.Injective φ) {a b : Q} (hab : a ≠ b) :
    QLocal.mapOp φ (.cnot a b hab) = .cnot (φ a) (φ b) (fun h => hab (hφ h)) := by
  have h : φ a ≠ φ b := fun h => hab (hφ h)
  simp [QLocal.mapOp, h]

theorem fsgn_comap [Fintype Q] [Fintype P] {φ : Q → P} (hφ : Function.Injective φ) (β c : Bool)
    (op : Op Q) (f : Fault)
    (s : Bool) (u v : P → Bool) :
    fsgn β c (QLocal.mapOp φ op) f (s, u, v) = fsgn β c op f (s, u ∘ φ, v ∘ φ) := by
  cases op with
  | cnot a b hab =>
    simp only [fsgn, mapOp_of_inj hφ hab, faultX, faultZ, measFlip, add_dotProduct,
      dotProduct_add, single_dot_comp, dot_single_comp]
  | _ =>
    simp only [fsgn, QLocal.mapOp, faultX, faultZ, measFlip, single_dot_comp, dot_single_comp]

theorem hbase_comap {φ : Q → P} (hφ : Function.Injective φ) (β h c : Bool) (op : Op Q)
    (s : Bool) (u v : P → Bool) :
    (hbase β h c (QLocal.mapOp φ op) (s, u, v)).map (fun w => (w.1, w.2.1 ∘ φ, w.2.2 ∘ φ)) =
      hbase β h c op (s, u ∘ φ, v ∘ φ) := by
  cases op with
  | cnot a b hab =>
    rw [mapOp_of_inj hφ hab]
    cases β <;> simp [hbase, Function.update_comp_eq_of_injective _ hφ]
  | prep q =>
    cases β <;> simp only [hbase, QLocal.mapOp, Bool.false_eq_true, ↓reduceIte,
      Function.comp_apply] <;> split_ifs <;>
      simp [Function.update_comp_eq_of_injective _ hφ]
  | meas q =>
    cases β <;> simp only [hbase, QLocal.mapOp, Bool.false_eq_true, ↓reduceIte,
      Function.comp_apply] <;> split_ifs <;>
      simp [Function.update_comp_eq_of_injective _ hφ]
  | wait q =>
    cases h <;> simp [hbase, QLocal.mapOp, Function.update_comp_eq_of_injective _ hφ]

/-- **A location moved along an injective map of qubits, read back**: the Heisenberg step of the
moved location, read on the original qubits, is the step of the location. -/
theorem sstep_comap [Fintype Q] [Fintype P] {φ : Q → P} (hφ : Function.Injective φ)
    (β h p d c : Bool) (op : Op Q)
    (f : Fault) (k : ZMod 4) (u v : P → Bool) :
    (sstep β h p d c (QLocal.mapOp φ op) f (k, u, v)).map (comapW φ) =
      sstep β h p d c op f (k, u ∘ φ, v ∘ φ) := by
  have hns : ∀ op' : Op Q, (∀ q, op' ≠ .wait q) ∨ p = false →
      (sstep β h p d c (QLocal.mapOp φ op') f (k, u, v)).map (comapW φ) =
        sstep β h p d c op' f (k, u ∘ φ, v ∘ φ) := by
    intro op' hop'
    have e1 :
        sstep β h p d c (QLocal.mapOp φ op') f (k, u, v) =
          liftW k (hstep β h c (QLocal.mapOp φ op') f (false, u, v)) := by
      refine sstep_of_not _ _ _ _ _ _ _ _ ?_
      rcases hop' with h1 | h1
      · right
        cases op' with
        | wait q => exact absurd rfl (h1 q)
        | cnot a b hab => rw [mapOp_of_inj hφ hab]; rfl
        | _ => rfl
      · left; exact h1
    have e2 : sstep β h p d c op' f (k, u ∘ φ, v ∘ φ) =
        liftW k (hstep β h c op' f (false, u ∘ φ, v ∘ φ)) := by
      refine sstep_of_not _ _ _ _ _ _ _ _ ?_
      rcases hop' with h1 | h1
      · right
        cases op' with
        | wait q => exact absurd rfl (h1 q)
        | _ => rfl
      · left; exact h1
    rw [e1, e2, hstep, hstep, fsgn_comap hφ, ← hbase_comap hφ]
    rcases hbase β h c (QLocal.mapOp φ op') (false + fsgn β c op' f (false, u ∘ φ, v ∘ φ), u, v)
      with _ | ⟨s', u', v'⟩ <;> rfl
  cases op with
  | wait q =>
    cases p
    · exact hns _ (Or.inr rfl)
    · simp [sstep, QLocal.mapOp, comapW, sact, fsgn, faultX, faultZ, measFlip,
        Function.update_comp_eq_of_injective _ hφ]
  | prep q => exact hns _ (Or.inl fun _ h => by cases h)
  | cnot a b hab => exact hns _ (Or.inl fun _ h => by cases h)
  | meas q => exact hns _ (Or.inl fun _ h => by cases h)

omit [DecidableEq Q] in
theorem supp_mapOp_subset (φ : Q → P) (op : Op Q) {w : P}
    (hw : w ∈ (QLocal.mapOp φ op).supp) : w ∈ Set.range φ := by
  cases op with
  | cnot a b hab =>
    simp only [QLocal.mapOp] at hw
    split_ifs at hw
    · simp only [Op.supp, List.mem_singleton] at hw
      exact ⟨_, hw.symm⟩
    · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  | _ =>
    simp only [QLocal.mapOp, Op.supp, List.mem_singleton] at hw
    exact ⟨_, hw.symm⟩

end Comap

/-! ### The relabelling: one wire per preparation -/

section Relabel

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- Whether a location is a preparation. -/
def isPrep : Op Q → Bool
  | .prep _ => true
  | _ => false

/-- **The wires after a location**: a preparation of `q` at `l` puts `q` on the new wire
`inr l`; the other locations keep the wires. -/
def nextW (φ : Q → Q ⊕ L) (x : L × Op Q) : Q → Q ⊕ L :=
  match x.2 with
  | .prep q => Function.update φ q (.inr x.1)
  | _ => φ

/-- **A location on the wires**: a preparation at `l` becomes the first use of the stored wire
`inr l` (a wait, made a Hadamard gate for `|+⟩` by the flags of `hoist`); the other locations act
on the current wires of their qubits. -/
def hop (φ : Q → Q ⊕ L) (x : L × Op Q) : Op (Q ⊕ L) :=
  match x.2 with
  | .prep _ => .wait (.inr x.1)
  | op => QLocal.mapOp φ op

/-- **A program moved to the wires**, from the wires `φ`. -/
def relab : (Q → Q ⊕ L) → List (L × Op Q) → List (L × Op (Q ⊕ L))
  | _, [] => []
  | φ, x :: P => (x.1, hop φ x) :: relab (nextW φ x) P

theorem map_fst_relab : ∀ (φ : Q → Q ⊕ L) (P : List (L × Op Q)),
    (relab φ P).map Prod.fst = P.map Prod.fst
  | _, [] => rfl
  | φ, x :: P => by simp [relab, map_fst_relab (nextW φ x) P]

/-- Whether the label `l` is a preparation of the program. -/
def prepAt (P : List (L × Op Q)) (l : L) : Bool :=
  P.any fun x => x.1 == l && isPrep x.2

omit [DecidableEq Q] in
theorem prepAt_cons (x : L × Op Q) (P : List (L × Op Q)) (l : L) :
    prepAt (x :: P) l = ((x.1 == l && isPrep x.2) || prepAt P l) := by
  simp [prepAt]

omit [DecidableEq Q] in
theorem prepAt_of_notMem {P : List (L × Op Q)} {l : L} (h : l ∉ P.map Prod.fst) :
    prepAt P l = false := by
  rw [prepAt, List.any_eq_false]
  intro x hx
  have : x.1 ≠ l := fun he => h (he ▸ List.mem_map_of_mem hx)
  simp [this]

omit [DecidableEq Q] in
theorem prepAt_of_mem {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {x : L × Op Q}
    (hx : x ∈ P) : prepAt P x.1 = isPrep x.2 := by
  induction P with
  | nil => cases hx
  | cons y P ih =>
    rw [List.map_cons, List.nodup_cons] at hP
    rw [prepAt_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [prepAt_of_notMem hP.1]
      simp
    · have hne : y.1 ≠ x.1 := fun he => hP.1 (he ▸ List.mem_map_of_mem hx')
      simp [hne, ih hP.2 hx']

/-- **The Pauli fault of a stored wire, transported to the preparation it replaces**: an `X`
flip `b` of a stored `|0⟩` is an `X` fault after a preparation of `|0⟩` (`β = false`) and, after
the Hadamard gate of the first use, a `Z` fault after a preparation of `|+⟩` (`β = true`). -/
def tau (β b : Bool) : Fault :=
  if β then (0, ((b, false), false)) else (((b, false), false), 0)

/-- The phase still owed by the stored wires already closed: the `X` flips `g` of the stored
wires, against their `Z` parts. -/
def offs [Fintype L] (g cl : L → Bool) (v : Q ⊕ L → Bool) : ZMod 4 :=
  ∑ l, sgn4 (g l && cl l && v (.inr l))

/-- **The simulation relation** between an operator of the original circuit (on `Q`) and an
operator on the wires, at a time where the qubits are on the wires `φ` and the stored wires `cl`
are closed (their first use is later): the operator on the wires, read through `φ`, is the
original one up to the phase owed by the closed wires; off the current wires it has no `X` part
and its `Z` part lives on closed wires. When the original operator is zero, the operator on the
wires is zero or has an `X` part on a closed wire (its preparation will annihilate it). -/
def Rel [Fintype L] (φ : Q → Q ⊕ L) (cl g : L → Bool) : PW Q → PW (Q ⊕ L) → Prop
  | none, none => True
  | none, some w' => ∃ l, cl l = true ∧ w'.2.1 (.inr l) = true
  | some _, none => False
  | some w, some w' => w = (w'.1 + offs g cl w'.2.2, w'.2.1 ∘ φ, w'.2.2 ∘ φ) ∧
      ∀ x, x ∉ Set.range φ → w'.2.1 x = false ∧ (w'.2.2 x = true → ∃ l, x = .inr l ∧ cl l = true)

omit [DecidableEq Q] [DecidableEq L] in
theorem offs_congr [Fintype L] {g cl : L → Bool} {v v' : Q ⊕ L → Bool}
    (h : ∀ l, cl l = true → v (.inr l) = v' (.inr l)) : offs g cl v = offs g cl v' := by
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : cl l = true
  · rw [h l hl]
  · simp [Bool.eq_false_iff.mpr hl]

omit [DecidableEq Q] in
theorem offs_insert [Fintype L] (g cl : L → Bool) (v : Q ⊕ L → Bool) {l : L}
    (hl : cl l = false) :
    offs g (fun l' => cl l' || (l == l')) v = offs g cl v + sgn4 (g l && v (.inr l)) := by
  have e : ∀ x, sgn4 (g x && (cl x || (l == x)) && v (.inr x)) =
      sgn4 (g x && cl x && v (.inr x)) + if l = x then sgn4 (g l && v (.inr l)) else 0 := by
    intro x
    by_cases hx : l = x
    · subst hx
      simp [hl, sgn4]
    · have : (l == x) = false := beq_eq_false_iff_ne.mpr hx
      simp [hx, this]
  unfold offs
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end Relabel

/-! ### One location of the relabelled program -/

section Steps

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

section Single

variable {P : Type} [Fintype P] [DecidableEq P]

theorem sstep_prep_zero (h p d c : Bool) (q : P) (F : Fault) (k : ZMod 4) (u v : P → Bool) :
    sstep false h p d c (.prep q) F (k, u, v) = if u q = true then none else
      some (k + sgn4 (F.2.1.1 * u q + v q * F.1.1.1), u, Function.update v q false) := by
  cases hu : u q <;>
    simp [sstep, hstep, hbase, fsgn, faultX, faultZ, measFlip, single_dotProduct,
      dotProduct_single, hu]

theorem sstep_prep_plus (h p d c : Bool) (q : P) (F : Fault) (k : ZMod 4) (u v : P → Bool) :
    sstep true h p d c (.prep q) F (k, u, v) = if v q = true then none else
      some (k + sgn4 (F.2.1.1 * u q + v q * F.1.1.1), Function.update u q false, v) := by
  cases hv : v q <;>
    simp [sstep, hstep, hbase, fsgn, faultX, faultZ, measFlip, single_dotProduct,
      dotProduct_single, hv]

theorem sstep_wait_id (β d c : Bool) (x : P) (F : Fault) (k : ZMod 4) (u v : P → Bool) :
    sstep β false false d c (.wait x) F (k, u, v) =
      some (k + sgn4 (F.2.1.1 * u x + v x * F.1.1.1), u, v) := by
  simp [sstep, hstep, hbase, fsgn, faultX, faultZ, measFlip, single_dotProduct,
    dotProduct_single]

theorem sstep_wait_had (β d c : Bool) (x : P) (F : Fault) (k : ZMod 4) (u v : P → Bool) :
    sstep β true false d c (.wait x) F (k, u, v) =
      some (k + sgn4 (F.2.1.1 * u x + v x * F.1.1.1 + (u x && v x)),
        Function.update u x (v x), Function.update v x (u x)) := by
  simp [sstep, hstep, hbase, fsgn, faultX, faultZ, measFlip, single_dotProduct,
    dotProduct_single]

end Single

/-- **A location other than a preparation keeps the relation**, acting on the current wires. -/
theorem rel_step_mapOp {φ : Q → Q ⊕ L} (hφ : Function.Injective φ) {cl g : L → Bool}
    (hcl : ∀ l, cl l = true → (Sum.inr l : Q ⊕ L) ∉ Set.range φ)
    (β h p d c : Bool) (op : Op Q) (f : Fault) {V : PW Q} {V' : PW (Q ⊕ L)}
    (hR : Rel φ cl g V V') :
    Rel φ cl g (V.bind (sstep β h p d c op f))
      (V'.bind (sstep β h p d c (QLocal.mapOp φ op) f)) := by
  have hloc : ∀ {w w' : PV (Q ⊕ L)}, sstep β h p d c (QLocal.mapOp φ op) f w = some w' →
      ∀ x, x ∉ Set.range φ → w'.2.1 x = w.2.1 x ∧ w'.2.2 x = w.2.2 x :=
    fun hw x hx => sstep_local hw fun hs => hx (supp_mapOp_subset φ op hs)
  rcases V with _ | w <;> rcases V' with _ | w'
  · trivial
  · obtain ⟨l, hl, hu⟩ := hR
    simp only [Option.bind_none, Option.bind_some]
    rcases hs : sstep β h p d c (QLocal.mapOp φ op) f w' with _ | w''
    · trivial
    · exact ⟨l, hl, ((hloc hs _ (hcl l hl)).1).trans hu⟩
  · exact hR.elim
  · obtain ⟨hw, hoff⟩ := hR
    obtain ⟨k', u', v'⟩ := w'
    subst hw
    simp only [Option.bind_some]
    have e := sstep_addPh β h p d c op f (k', u' ∘ φ, v' ∘ φ) (offs g cl v')
    rw [e, ← sstep_comap hφ]
    rcases hs : sstep β h p d c (QLocal.mapOp φ op) f (k', u', v') with _ | ⟨k2, u2, v2⟩
    · trivial
    · have hl := hloc hs
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [comapW]
        rw [offs_congr fun l hl' => ((hl _ (hcl l hl')).2)]
      · obtain ⟨h1, h2⟩ := hl x hx
        rw [h1, h2]
        exact hoff x hx

/-- **A preparation keeps the relation**: the preparation of `q` at `l` in the original circuit
and the first use of the stored wire `inr l` (a wait for `|0⟩`, a Hadamard gate for `|+⟩`) in the
relabelled one; the wire `inr l` becomes closed, and the `X` flip `g l` of the stored wire is the
fault `tau β (g l)` of the preparation. -/
theorem rel_step_prep {φ : Q → Q ⊕ L} (hφ : Function.Injective φ) {cl g : L → Bool}
    (hcl : ∀ l', cl l' = true → (Sum.inr l' : Q ⊕ L) ∉ Set.range φ) {l : L}
    (hl : (Sum.inr l : Q ⊕ L) ∉ Set.range φ) (hcll : cl l = false)
    (β h p d c : Bool) (q : Q) (f : Fault) {V : PW Q} {V' : PW (Q ⊕ L)}
    (hR : Rel (Function.update φ q (.inr l)) cl g V V') :
    Rel φ (fun l' => cl l' || (l == l')) g (V.bind (sstep β h p d c (.prep q) (f + tau β (g l))))
      (V'.bind (sstep β β false d c (.wait (.inr l)) f)) := by
  set φ2 := Function.update φ q (.inr l) with hφ2
  have h2q : φ2 q = .inr l := Function.update_self _ _ _
  have h2ne : ∀ q', q' ≠ q → φ2 q' = φ q' := fun q' h => Function.update_of_ne h _ _
  have hnot : φ q ∉ Set.range φ2 := by
    rintro ⟨q', he⟩
    by_cases hq : q' = q
    · subst hq
      exact hl ⟨q', he.symm.trans h2q⟩
    · rw [h2ne q' hq] at he
      exact hq (hφ he)
  have hrange : ∀ x, x ∉ Set.range φ → x ≠ .inr l → x ∉ Set.range φ2 := by
    rintro x hx hxl ⟨q', rfl⟩
    by_cases hq : q' = q
    · subst hq
      exact hxl h2q
    · exact hx ⟨q', (h2ne q' hq).symm⟩
  have hcl2 : ∀ l', (cl l' || (l == l')) = true → (Sum.inr l' : Q ⊕ L) ∉ Set.range φ := by
    intro l' h'
    rcases Bool.or_eq_true_iff.mp h' with h' | h'
    · exact hcl l' h'
    · rw [beq_iff_eq] at h'
      exact h' ▸ hl
  rcases V with _ | w <;> rcases V' with _ | w'
  · trivial
  · obtain ⟨l', hl', hu⟩ := hR
    simp only [Option.bind_none, Option.bind_some]
    have hll : l' ≠ l := fun he => by rw [he, hcll] at hl'; cases hl'
    rcases hs : sstep β β false d c (.wait (.inr l)) f w' with _ | w''
    · rw [hs]
      trivial
    · rw [hs]
      refine ⟨l', by simp [hl'], ?_⟩
      have := sstep_local hs (q := .inr l') (by simp [Op.supp, hll])
      exact this.1.trans hu
  · exact hR.elim
  · obtain ⟨hw, hoff⟩ := hR
    obtain ⟨k', u', v'⟩ := w'
    subst hw
    simp only [Option.bind_some]
    have huq : u' (φ q) = false := (hoff _ hnot).1
    have hvq : v' (φ q) = false := by
      by_contra hc
      obtain ⟨l'', he, hl''⟩ := (hoff _ hnot).2 (by simpa using hc)
      exact hcl l'' hl'' ⟨q, he⟩
    have hcomp : ∀ (z : Q ⊕ L → Bool) (b : Bool), z (φ q) = b →
        Function.update (z ∘ φ2) q b = z ∘ φ := by
      intro z b hz
      funext q'
      by_cases hq : q' = q
      · subst hq
        simp [hz]
      · simp [Function.update_of_ne hq, h2ne q' hq]
    have hcomp' : ∀ (z : Q ⊕ L → Bool), z (.inr l) = z (φ q) → z ∘ φ2 = z ∘ φ := by
      intro z hz
      funext q'
      by_cases hq : q' = q
      · subst hq
        simp [h2q, hz]
      · simp [h2ne q' hq]
    have hoff2 : ∀ x, x ∉ Set.range φ → x ≠ .inr l → u' x = false ∧
        (v' x = true → ∃ l', x = .inr l' ∧ (cl l' || (l == l')) = true) := by
      intro x hx hxl
      obtain ⟨h1, h2⟩ := hoff x (hrange x hx hxl)
      refine ⟨h1, fun hv => ?_⟩
      obtain ⟨l', he, hl'⟩ := h2 hv
      exact ⟨l', he, by simp [hl']⟩
    have hcl' : (cl l || (l == l)) = true := by simp
    have e1 : ∀ b, Function.update u' (Sum.inr l) b ∘ φ = u' ∘ φ := by
      intro b
      funext q'
      have : φ q' ≠ .inr l := fun he => hl ⟨q', he⟩
      simp [Function.update_of_ne this]
    have e2 : ∀ b, Function.update v' (Sum.inr l) b ∘ φ = v' ∘ φ := by
      intro b
      funext q'
      have : φ q' ≠ .inr l := fun he => hl ⟨q', he⟩
      simp [Function.update_of_ne this]
    cases β
    · -- a preparation of `|0⟩`: the first use is a wait
      rw [sstep_prep_zero, sstep_wait_id]
      simp only [Function.comp_apply, h2q]
      cases hu : u' (.inr l)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun x hx => ?_⟩
        · simp only [Prod.mk.injEq]
          refine ⟨?_, hcomp' u' (by rw [hu, huq]), hcomp v' false hvq⟩
          rw [offs_insert _ _ _ hcll]
          simp only [tau, Bool.false_eq_true, ↓reduceIte, Prod.snd_add, Prod.fst_add, add_zero]
          generalize offs g cl v' = o
          generalize k' = K
          generalize v' (Sum.inr l) = a
          generalize g l = b
          generalize f.1.1.1 = x
          generalize f.2.1.1 = z
          revert K o a b x z
          decide
        · by_cases hxl : x = .inr l
          · subst hxl
            exact ⟨hu, fun _ => ⟨l, rfl, hcl'⟩⟩
          · exact hoff2 x hx hxl
      · exact ⟨l, hcl', hu⟩
    · -- a preparation of `|+⟩`: the first use is a Hadamard gate
      rw [sstep_prep_plus, sstep_wait_had]
      simp only [Function.comp_apply, h2q]
      cases hv : v' (.inr l)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, fun x hx => ?_⟩
        · simp only [Prod.mk.injEq]
          refine ⟨?_, (hcomp u' false huq).trans (e1 false).symm,
            (hcomp' v' (by rw [hv, hvq])).trans (e2 _).symm⟩
          rw [offs_insert _ _ _ hcll, Function.update_self]
          rw [offs_congr (v := Function.update v' (.inr l) (u' (.inr l))) (v' := v')
            fun l' hl' => by
            have : (Sum.inr l' : Q ⊕ L) ≠ .inr l := fun he => by
              rw [Sum.inr.inj he, hcll] at hl'
              cases hl'
            rw [Function.update_of_ne this]]
          simp only [tau, ↓reduceIte, Prod.snd_add, Prod.fst_add, add_zero]
          generalize offs g cl v' = o
          generalize k' = K
          generalize u' (Sum.inr l) = a
          generalize g l = b
          generalize f.1.1.1 = x
          generalize f.2.1.1 = z
          revert K o a b x z
          decide
        · by_cases hxl : x = .inr l
          · subst hxl
            simp only [Function.update_self]
            constructor
            · simp
            · exact fun _ => ⟨l, rfl, hcl'⟩
          · simp only [Function.update_of_ne hxl]
            exact hoff2 x hx hxl
      · exact ⟨l, hcl', by simp⟩

/-- The wires at the end of a program run from the wires `φ`. -/
def endW (φ : Q → Q ⊕ L) (P : List (L × Op Q)) : Q → Q ⊕ L :=
  P.foldl nextW φ

omit [Fintype Q] [DecidableEq Q] [Fintype L] in
theorem mem_of_prepAt {P : List (L × Op Q)} {l : L} (h : prepAt P l = true) :
    l ∈ P.map Prod.fst := by
  by_contra hc
  rw [prepAt_of_notMem hc] at h
  cases h

omit [Fintype Q] [Fintype L] [DecidableEq L] in
theorem injective_update {φ : Q → Q ⊕ L} (hφ : Function.Injective φ) {l : L}
    (hl : (Sum.inr l : Q ⊕ L) ∉ Set.range φ) (q : Q) :
    Function.Injective (Function.update φ q (.inr l)) := by
  intro a b he
  by_cases ha : a = q <;> by_cases hb : b = q
  · rw [ha, hb]
  · subst ha
    rw [Function.update_self, Function.update_of_ne hb] at he
    exact absurd ⟨b, he.symm⟩ hl
  · subst hb
    rw [Function.update_self, Function.update_of_ne ha] at he
    exact absurd ⟨a, he⟩ hl
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at he
    exact hφ he

omit [Fintype Q] [Fintype L] [DecidableEq L] in
theorem notMem_range_update {φ : Q → Q ⊕ L} {l l' : L} (hll : l' ≠ l)
    (hl' : (Sum.inr l' : Q ⊕ L) ∉ Set.range φ) (q : Q) :
    (Sum.inr l' : Q ⊕ L) ∉ Set.range (Function.update φ q (.inr l)) := by
  rintro ⟨q', he⟩
  by_cases hq : q' = q
  · subst hq
    rw [Function.update_self, Sum.inr.injEq] at he
    exact hll he.symm
  · rw [Function.update_of_ne hq] at he
    exact hl' ⟨q', he⟩

/-- **The relabelled program simulates the program** (Heisenberg picture, the last location
first): if the operators after the program are related, so are the operators before it, the
preparations of the program becoming closed stored wires. The flags of the relabelled program are
those of the program, except at the preparations, which become waits (Hadamard gates for `|+⟩`)
with the faults of the preparations less the transported faults `tau` of the stored wires. -/
theorem sback_relab (β had ph dg a hadH phH : L → Bool) (FB FH : L → Fault) (g : L → Bool) :
    ∀ (P : List (L × Op Q)) (φ : Q → Q ⊕ L) (cl : L → Bool) (W : PW Q) (W' : PW (Q ⊕ L)),
      (P.map Prod.fst).Nodup → Function.Injective φ →
      (∀ l ∈ P.map Prod.fst, (Sum.inr l : Q ⊕ L) ∉ Set.range φ) →
      (∀ l, cl l = true → l ∉ P.map Prod.fst ∧ (Sum.inr l : Q ⊕ L) ∉ Set.range φ) →
      (∀ x ∈ P, (isPrep x.2 = true → hadH x.1 = β x.1 ∧ phH x.1 = false ∧
          FB x.1 = FH x.1 + tau (β x.1) (g x.1)) ∧
        (isPrep x.2 = false → hadH x.1 = had x.1 ∧ phH x.1 = ph x.1 ∧ FB x.1 = FH x.1)) →
      Rel (endW φ P) cl g W W' →
      Rel φ (fun l => cl l || prepAt P l) g (sback β had ph dg a FB P W)
        (sback β hadH phH dg a FH (relab φ P) W')
  | [], φ, cl, W, W', _, _, _, _, _, hR => by
    have e : (fun l => cl l || prepAt ([] : List (L × Op Q)) l) = cl := by
      funext l
      simp [prepAt]
    rw [e]
    exact hR
  | (l, op) :: P, φ, cl, W, W', hnd, hφ, hfresh, hcl, hfl, hR => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hlP : l ∉ P.map Prod.fst := hnd.1
    have hl : (Sum.inr l : Q ⊕ L) ∉ Set.range φ := hfresh l (by simp)
    have hcll : cl l = false := Bool.eq_false_iff.mpr fun h => (hcl l h).1 (by simp)
    have hclP : ∀ l', (cl l' || prepAt P l') = true → (Sum.inr l' : Q ⊕ L) ∉ Set.range φ := by
      intro l' h'
      rcases Bool.or_eq_true_iff.mp h' with h' | h'
      · exact (hcl l' h').2
      · exact hfresh l' (List.mem_cons_of_mem _ (mem_of_prepAt h'))
    have hflP : ∀ x ∈ P, _ := fun y hy => hfl y (List.mem_cons_of_mem _ hy)
    have hcl' : ∀ l', cl l' = true → l' ∉ P.map Prod.fst := fun l' h' hm =>
      (hcl l' h').1 (List.mem_cons_of_mem _ hm)
    cases op with
    | prep q =>
      have hfx := (hfl (l, .prep q) List.mem_cons_self).1 rfl
      have ih := sback_relab β had ph dg a hadH phH FB FH g P (Function.update φ q (.inr l)) cl
        W W' hnd.2 (injective_update hφ hl q)
        (fun l' hl' => notMem_range_update (fun he => hlP (by rw [← he]; exact hl')) (hfresh l'
          (List.mem_cons_of_mem _ hl')) q)
        (fun l' hl' => ⟨hcl' l' hl', notMem_range_update
          (fun he => by rw [he, hcll] at hl'; cases hl') (hcl l' hl').2 q⟩) hflP hR
      have hst := rel_step_prep hφ hclP hl (by simp [hcll, prepAt_of_notMem hlP]) (β l)
        (had l) (ph l) (dg l) (a l) q (FH l) ih
      simp only at hfx
      simp only [sback_cons, relab, hop, nextW]
      rw [hfx.1, hfx.2.1, hfx.2.2]
      have e : (fun l' => (cl l' || prepAt P l') || (l == l')) =
          fun l' => cl l' || prepAt ((l, Op.prep q) :: P) l' := by
        funext l'
        rw [prepAt_cons]
        simp only [isPrep, Bool.and_true]
        cases cl l' <;> cases prepAt P l' <;> simp
      rw [e] at hst
      exact hst
    | cnot x y hxy =>
      have hfx := (hfl (l, .cnot x y hxy) List.mem_cons_self).2 rfl
      have ih := sback_relab β had ph dg a hadH phH FB FH g P φ cl W W' hnd.2 hφ
        (fun l' hl' => hfresh l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => ⟨hcl' l' hl', (hcl l' hl').2⟩) hflP hR
      have hst := rel_step_mapOp hφ hclP (β l) (had l) (ph l) (dg l) (a l) (.cnot x y hxy)
        (FH l) ih
      simp only at hfx
      simp only [sback_cons, relab, hop, nextW]
      rw [hfx.1, hfx.2.1, hfx.2.2]
      have e : (fun l' => cl l' || prepAt ((l, Op.cnot x y hxy) :: P) l') =
          fun l' => cl l' || prepAt P l' := by
        funext l'
        simp [prepAt_cons, isPrep]
      rw [e]
      exact hst
    | meas q =>
      have hfx := (hfl (l, .meas q) List.mem_cons_self).2 rfl
      have ih := sback_relab β had ph dg a hadH phH FB FH g P φ cl W W' hnd.2 hφ
        (fun l' hl' => hfresh l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => ⟨hcl' l' hl', (hcl l' hl').2⟩) hflP hR
      have hst := rel_step_mapOp hφ hclP (β l) (had l) (ph l) (dg l) (a l) (.meas q) (FH l) ih
      simp only at hfx
      simp only [sback_cons, relab, hop, nextW]
      rw [hfx.1, hfx.2.1, hfx.2.2]
      have e : (fun l' => cl l' || prepAt ((l, Op.meas q) :: P) l') =
          fun l' => cl l' || prepAt P l' := by
        funext l'
        simp [prepAt_cons, isPrep]
      rw [e]
      exact hst
    | wait q =>
      have hfx := (hfl (l, .wait q) List.mem_cons_self).2 rfl
      have ih := sback_relab β had ph dg a hadH phH FB FH g P φ cl W W' hnd.2 hφ
        (fun l' hl' => hfresh l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => ⟨hcl' l' hl', (hcl l' hl').2⟩) hflP hR
      have hst := rel_step_mapOp hφ hclP (β l) (had l) (ph l) (dg l) (a l) (.wait q) (FH l) ih
      simp only at hfx
      simp only [sback_cons, relab, hop, nextW]
      rw [hfx.1, hfx.2.1, hfx.2.2]
      have e : (fun l' => cl l' || prepAt ((l, Op.wait q) :: P) l') =
          fun l' => cl l' || prepAt P l' := by
        funext l'
        simp [prepAt_cons, isPrep]
      rw [e]
      exact hst

/-- The operator on the wires of an operator on `Q`: on the initial wires, nothing on the stored
ones. -/
def embW (w : PV Q) : PV (Q ⊕ L) := (w.1, Sum.elim w.2.1 0, Sum.elim w.2.2 0)

/-- The `Z` part `v` cleared on the stored wires of `Ls`. -/
def clr (Ls : List L) (v : Q ⊕ L → Bool) : Q ⊕ L → Bool :=
  fun x => if ∃ l ∈ Ls, x = .inr l then false else v x

omit [Fintype Q] [Fintype L] in
theorem clr_inr_of_notMem {Ls : List L} {l : L} (h : l ∉ Ls) (v : Q ⊕ L → Bool) :
    clr Ls v (.inr l) = v (.inr l) := by
  simp only [clr, Sum.inr.injEq]
  rw [ite_eq_right]
  rintro ⟨l', hl', rfl⟩
  exact h hl'

/-- **The preparations at the start, in the Heisenberg picture**: the stored wires of `Ls` are
prepared in `|0⟩` with the faults `G`; an operator with an `X` part on one of them is
annihilated, and otherwise each contributes the sign of its `X` flip against its `Z` part. -/
theorem sback_front (had dg a : L → Bool) (G : L → Fault) :
    ∀ (Ls : List L), Ls.Nodup → ∀ (k : ZMod 4) (u v : Q ⊕ L → Bool),
      sback (fun _ => false) had (fun _ => false) dg a G
          (Ls.map fun l => (l, Op.prep (Sum.inr l : Q ⊕ L))) (some (k, u, v)) =
        if ∀ l ∈ Ls, u (.inr l) = false then
          some (k + (Ls.map fun l => sgn4 ((G l).1.1.1 && v (.inr l))).sum, u, clr Ls v)
        else none
  | [], _, k, u, v => by
    have : clr ([] : List L) v = v := by
      funext x
      simp [clr]
    simp [sback_nil, this]
  | l :: Ls, hnd, k, u, v => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, sback_cons, sback_front had dg a G Ls hnd.2]
    by_cases hall : ∀ l' ∈ Ls, u (.inr l') = false
    · rw [ite_eq_left hall, Option.bind_some, sstep_prep_zero, clr_inr_of_notMem hnd.1]
      by_cases hu : u (.inr l) = false
      · rw [ite_eq_right (by simp [hu]), ite_eq_left (by simpa [hu] using hall)]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, List.map_cons, List.sum_cons]
        refine ⟨?_, ?_⟩
        · rw [hu]
          generalize (Ls.map fun l => sgn4 ((G l).1.1.1 && v (.inr l))).sum = t
          generalize v (Sum.inr l) = b
          generalize (G l).1.1.1 = x
          generalize (G l).2.1.1 = z
          revert k t b x z
          decide
        · funext x
          by_cases hx : x = .inr l
          · subst hx
            simp [clr]
          · rw [Function.update_of_ne hx]
            simp only [clr, List.mem_cons, exists_eq_or_imp, hx, false_or]
      · rw [ite_eq_left (by simpa using hu), ite_eq_right (by simp [hu])]
    · rw [ite_eq_right hall,
        ite_eq_right (fun h => hall fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]
      rfl

omit [Fintype L] [DecidableEq L] in
theorem sback_map_fst {L' : Type} (e : L → L') (β had ph dg a : L' → Bool) (F : L' → Fault)
    (P : List (L × Op Q)) (W : PW Q) :
    sback β had ph dg a F (P.map fun y => (e y.1, y.2)) W =
      sback (β ∘ e) (had ∘ e) (ph ∘ e) (dg ∘ e) (a ∘ e) (F ∘ e) P W := by
  induction P with
  | nil => rfl
  | cons y P ih => rw [List.map_cons, sback_cons, sback_cons, ih]; rfl

/-- **After the preparations at the start the relation is equality**: if the operator before the
relabelled program is related to that of the program (from the initial wires, every stored wire
of `Ls` closed or never used), then the preparations of all stored wires turn it into the
original operator on the initial wires. -/
theorem sback_front_rel (had dg a : L → Bool) (G : L → Fault) {Ls : List L} (hnd : Ls.Nodup)
    (hall : ∀ l, l ∈ Ls) {cl : L → Bool} {W : PW Q} {W' : PW (Q ⊕ L)}
    (hR : Rel Sum.inl cl (fun l => (G l).1.1.1) W W') :
    sback (fun _ => false) had (fun _ => false) dg a G
        (Ls.map fun l => (l, Op.prep (Sum.inr l : Q ⊕ L))) W' = W.map embW := by
  have hnr : ∀ l, (Sum.inr l : Q ⊕ L) ∉ Set.range Sum.inl := by
    rintro l ⟨q, hq⟩
    cases hq
  rcases W with _ | w <;> rcases W' with _ | ⟨k', u', v'⟩
  · exact sback_none _ _ _ _ _ _ _
  · obtain ⟨l, -, hu⟩ := hR
    rw [sback_front had dg a G Ls hnd, ite_eq_right fun h => by simp [h l (hall l)] at hu]
    rfl
  · exact hR.elim
  · obtain ⟨hw, hoff⟩ := hR
    subst hw
    rw [sback_front had dg a G Ls hnd, ite_eq_left fun l _ => (hoff _ (hnr l)).1]
    simp only [Option.map_some, embW, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · congr 1
      rw [offs, ← List.sum_toFinset _ hnd, show Ls.toFinset = Finset.univ from
        Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (hall l)]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hv : v' (.inr l) = true
      · obtain ⟨l'', he, hcl⟩ := (hoff _ (hnr l)).2 hv
        rw [Sum.inr.injEq] at he
        subst he
        simp [hcl]
      · simp [Bool.eq_false_iff.mpr hv]
    · funext x
      rcases x with q | l
      · rfl
      · exact (hoff _ (hnr l)).1
    · funext x
      rcases x with q | l
      · simp only [clr, Sum.elim_inl, Function.comp_apply]
        rw [ite_eq_right]
        rintro ⟨l, -, h⟩
        cases h
      · simp only [clr, Sum.elim_inr, Pi.zero_apply]
        rw [ite_eq_left ⟨l, hall l, rfl⟩]
        rfl

omit [DecidableEq L] in
theorem pmatO_some_apply_zero {Q' : Type} [Fintype Q'] [DecidableEq Q'] (w : PV Q') :
    pmatO (some w) (0 : Q' → F2) 0 = if w.2.1 = 0 then Pauli.phaseChar w.1 else 0 := by
  obtain ⟨k, u, v⟩ := w
  simp only [pmatO, pmat4, Matrix.smul_apply, pmat_apply, smul_eq_mul, zero_add,
    dotProduct_zero, sg_zero]
  by_cases hu : u = 0
  · subst hu; simp
  · have h0 : ¬ (0 : Q' → F2) = toF u := fun h => hu (toF_injective (by rw [← h, toF_zero]))
    simp [h0, hu]

theorem pmatO_map_embW (W : PW Q) :
    pmatO (W.map (embW (L := L))) (0 : Q ⊕ L → F2) 0 = pmatO W 0 0 := by
  rcases W with _ | ⟨k, u, v⟩
  · rfl
  · have : (Sum.elim u 0 : Q ⊕ L → Bool) = 0 ↔ u = 0 := by
      constructor
      · intro h
        funext q
        exact congrFun h (.inl q)
      · rintro rfl
        funext x
        rcases x with q | l <;> rfl
    rw [Option.map_some, pmatO_some_apply_zero, pmatO_some_apply_zero]
    simp [embW, this]

omit [Fintype Q] [DecidableEq Q] in
/-- A function on the records of the hoisted circuit concentrated on the records vanishing on the
stored wires has the Fourier transform of the function on the records of the circuit. -/
theorem fhat_ext (μ : (L → Bool) → ℝ) (a : L ⊕ L → Bool) :
    fhat (fun r : L ⊕ L → Bool => if r ∘ Sum.inr = 0 then μ (r ∘ Sum.inl) else 0) a =
      fhat μ (a ∘ Sum.inl) := by
  have hs : ∀ f g, (Equiv.sumArrowEquivProdArrow L L Bool).symm (f, g) = Sum.elim f g :=
    fun _ _ => rfl
  unfold fhat
  rw [← (Equiv.sumArrowEquivProdArrow L L Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp only [hs, Sum.elim_comp_inr, Sum.elim_comp_inl, ↓reduceIte]
    congr 1
    unfold chiR
    rw [Fintype.prod_sum_type]
    simp
  · intro r₂ _ h
    simp [hs, h]
  · simp

omit [Fintype Q] [DecidableEq Q] in
/-- Sums over the records of the hoisted circuit of a function of the record of the circuit. -/
theorem sum_ext {M : Type} [AddCommMonoid M] (μ : (L → Bool) → M) :
    ∑ r : L ⊕ L → Bool, (if r ∘ Sum.inr = 0 then μ (r ∘ Sum.inl) else 0) = ∑ r, μ r := by
  have hs : ∀ f g, (Equiv.sumArrowEquivProdArrow L L Bool).symm (f, g) = Sum.elim f g :=
    fun _ _ => rfl
  rw [← (Equiv.sumArrowEquivProdArrow L L Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp [hs]
  · intro r₂ _ h
    simp [hs, h]
  · simp

end Steps

/-! ### The circuit with all preparations at the start -/

section Hoisted

variable {Out : Type}

/-- The preparations at the start: every label `l` of `B` prepares the stored wire `inr l`
in `|0⟩`. -/
def frontProg (B : STower.Circuit Out) : List ((B.L ⊕ B.L) × Op (B.Q ⊕ B.L)) :=
  (B.prog.map Prod.fst).map fun l => (Sum.inr l, .prep (Sum.inr l))

/-- The locations of `B` on the wires, after the preparations at the start. -/
def bodyProg (B : STower.Circuit Out) : List ((B.L ⊕ B.L) × Op (B.Q ⊕ B.L)) :=
  (relab Sum.inl B.prog).map fun y => (Sum.inl y.1, y.2)

/-- **The circuit `B` with all its preparations at the start** (Gottesman, Section 15.4.3,
p. 295). Its qubits are the wires: the initial qubits `inl q` and one stored wire `inr l` for
every label `l`. Its program first prepares every stored wire in `|0⟩` (the labels `inr l`), then
runs the locations of `B` (the labels `inl l`) on the current wires of their qubits; the
preparation of `q` at `l` becomes the first use of the stored wire `inr l`, a wait for `|0⟩` and a
Hadamard gate for `|+⟩`, after which `inr l` is the wire of `q`. No preparation is done after the
start. The readout reads the record of `B` on the labels `inl l`. -/
def hoist (B : STower.Circuit Out) : STower.Circuit Out where
  Q := B.Q ⊕ B.L
  L := B.L ⊕ B.L
  prog := frontProg B ++ bodyProg B
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [frontProg, List.map_map]
      exact (B.nodup.map Sum.inr_injective)
    · rw [bodyProg, List.map_map]
      have : (Prod.fst ∘ fun y : B.L × Op (B.Q ⊕ B.L) => ((Sum.inl y.1 : B.L ⊕ B.L), y.2)) =
          (Sum.inl : B.L → B.L ⊕ B.L) ∘ Prod.fst := rfl
      rw [this, ← List.map_map, map_fst_relab]
      exact B.nodup.map Sum.inl_injective
    · intro a ha b hb hab
      subst hab
      simp only [frontProg, bodyProg, List.map_map, List.mem_map, Function.comp_apply] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, h⟩ := hb
      cases h
  complete := by
    rintro (l | l)
    · rw [List.map_append, List.mem_append]
      right
      rw [bodyProg, List.map_map]
      have : (Prod.fst ∘ fun y : B.L × Op (B.Q ⊕ B.L) => ((Sum.inl y.1 : B.L ⊕ B.L), y.2)) =
          (Sum.inl : B.L → B.L ⊕ B.L) ∘ Prod.fst := rfl
      rw [this, ← List.map_map, map_fst_relab]
      exact List.mem_map_of_mem (B.complete l)
    · rw [List.map_append, List.mem_append]
      left
      rw [frontProg, List.map_map]
      exact List.mem_map_of_mem (B.complete l)
  basis := Sum.elim B.basis fun _ => false
  readout r := B.readout (r ∘ Sum.inl)
  had := Sum.elim (fun l => if prepAt B.prog l then B.basis l else B.had l) fun _ => false
  ph := Sum.elim (fun l => !prepAt B.prog l && B.ph l) fun _ => false
  dg := Sum.elim B.dg fun _ => false

theorem hoist_prog (B : STower.Circuit Out) : (hoist B).prog = frontProg B ++ bodyProg B := rfl

/-- **Only the start prepares**: every preparation of `hoist B` is one of the preparations at the
start (a label `inr l`), and these come first. -/
theorem isPrep_body (B : STower.Circuit Out) : ∀ y ∈ bodyProg B, isPrep y.2 = false := by
  suffices h : ∀ (φ : B.Q → B.Q ⊕ B.L) (P : List (B.L × Op B.Q)), ∀ y ∈ relab φ P,
      isPrep y.2 = false by
    intro y hy
    simp only [bodyProg, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact h _ _ z hz
  intro φ P
  induction P generalizing φ with
  | nil => simp [relab]
  | cons x P ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨l, op⟩ := x
      cases op with
      | prep q => rfl
      | cnot a b hab =>
        simp only [hop, QLocal.mapOp]
        split_ifs <;> rfl
      | meas q => rfl
      | wait q => rfl
    · exact ih _ y hy

/-- **The wires**: the initial qubits and one stored wire per location. -/
theorem card_hoist_Q (B : STower.Circuit Out) :
    Fintype.card (hoist B).Q = Fintype.card B.Q + Fintype.card B.L :=
  Fintype.card_sum

theorem card_hoist_L (B : STower.Circuit Out) :
    Fintype.card (hoist B).L = 2 * Fintype.card B.L := by
  change Fintype.card (B.L ⊕ B.L) = _
  rw [Fintype.card_sum]
  ring

/-- **The fault of `B` equivalent to the faults `F` of the locations and `G` of the stored
wires** of `hoist B`: at a preparation, the `X` flip of its stored wire is the fault `tau`
(`X` after `|0⟩`, `Z` after `|+⟩`); the `Z` flips of the stored wires (dephasing of a stored
`|0⟩`) and every fault of an unused stored wire disappear. -/
def hFault (B : STower.Circuit Out) (F G : B.L → Fault) (l : B.L) : Fault :=
  F l + if prepAt B.prog l then tau (B.basis l) (G l).1.1.1 else 0

/-- **The Heisenberg evolution of the hoisted circuit is that of the circuit**, on the initial
wires, with the faults `hFault B F G`. -/
theorem heis_hoist (B : STower.Circuit Out) (F G : B.L → Fault) (a : B.L ⊕ B.L → Bool) :
    (hoist B).heis (Sum.elim F G) a = (B.heis (hFault B F G) (a ∘ Sum.inl)).map embW := by
  have hR := sback_relab (Q := B.Q) B.basis B.had B.ph B.dg (a ∘ Sum.inl)
    (fun l => if prepAt B.prog l then B.basis l else B.had l)
    (fun l => !prepAt B.prog l && B.ph l) (hFault B F G) F (fun l => (G l).1.1.1) B.prog
    Sum.inl (fun _ => false) (some (0, 0, 0)) (some (0, 0, 0)) B.nodup Sum.inl_injective
    (fun l _ ⟨q, hq⟩ => by cases hq) (fun _ h => by cases h) (fun x hx => by
      rw [prepAt_of_mem B.nodup hx]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp [h, hFault, prepAt_of_mem B.nodup hx]
      · simp [h, hFault, prepAt_of_mem B.nodup hx]) (by
      refine ⟨?_, fun x _ => ⟨rfl, fun h => by cases h⟩⟩
      simp [offs, sgn4])
  have e := sback_front_rel (Q := B.Q) (fun _ => false) (fun _ => false) (a ∘ Sum.inr) G
    B.nodup (B.complete) hR
  change sback (Sum.elim B.basis fun _ => false)
    (Sum.elim (fun l => if prepAt B.prog l then B.basis l else B.had l) fun _ => false)
    (Sum.elim (fun l => !prepAt B.prog l && B.ph l) fun _ => false) (Sum.elim B.dg fun _ => false)
    a (Sum.elim F G) (frontProg B ++ bodyProg B) (some (0, 0, 0)) = _
  have hf : frontProg B = ((B.prog.map Prod.fst).map fun l =>
      (l, Op.prep (Sum.inr l : B.Q ⊕ B.L))).map fun y => (Sum.inr y.1, y.2) := by
    simp [frontProg, List.map_map, Function.comp_def]
  rw [sback_append, bodyProg, sback_map_fst, hf, sback_map_fst]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact e

/-! ### The record distribution of the hoisted circuit -/

/-- **The record distribution of the circuit with all preparations at the start**: with the
faults `F` at the locations and `G` at the stored wires, the record is that of `B` with the faults
`hFault B F G` on the labels `inl l`, and `0` on the preparations at the start. -/
theorem recDist_hoist (B : STower.Circuit Out) (F G : B.L → Fault) :
    (hoist B).recDist (Sum.elim F G) = fun r : B.L ⊕ B.L → Bool =>
      if r ∘ Sum.inr = 0 then B.recDist (hFault B F G) (r ∘ Sum.inl) else 0 := by
  refine eq_of_fhat_eq fun a => ?_
  refine Eq.trans ?_ (fhat_ext (B.recDist (hFault B F G)) a).symm
  refine Complex.ofReal_injective ?_
  have h1 := (hoist B).fourier_recDist (Sum.elim F G) a
  have h2 := B.fourier_recDist (hFault B F G) (a ∘ Sum.inl)
  exact h1.trans ((congrArg (fun W => pmatO W (0 : B.Q ⊕ B.L → F2) 0)
    (heis_hoist B F G a)).trans ((pmatO_map_embW _).trans h2.symm))

/-- **The Born rule of the circuit with all preparations at the start is that of the circuit**,
with the faults `hFault B F G`. -/
theorem bornLaw_hoist [DecidableEq Out] (B : STower.Circuit Out) (F G : B.L → Fault) :
    (hoist B).bornLaw (Sum.elim F G) = B.bornLaw (hFault B F G) := by
  funext x
  change (∑ r : B.L ⊕ B.L → Bool, if B.readout (r ∘ Sum.inl) = x then
    (hoist B).recDist (Sum.elim F G) r else 0) = _
  rw [STower.Circuit.bornLaw_eq, recDist_hoist]
  rw [← sum_ext fun r => if B.readout r = x then B.recDist (hFault B F G) r else 0]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  split_ifs <;> rfl

/-- **Stored `|0⟩` stay fresh** (Gottesman, Section 15.4.3, p. 295): faults of the stored wires
without `X` flips (in particular dephasing of any strength and duration while they wait) do not
change the faults of the circuit. -/
theorem hFault_of_noX (B : STower.Circuit Out) (F G : B.L → Fault)
    (hG : ∀ l, (G l).1.1.1 = false) : hFault B F G = F := by
  funext l
  simp only [hFault, hG, tau]
  split_ifs <;> exact add_zero _

/-- **The circuit with all preparations at the start and stored `|0⟩` under any dephasing has the
Born rule of the circuit**: whatever the `Z` flips (and record flips) `G` of the stored wires. -/
theorem bornLaw_hoist_noX [DecidableEq Out] (B : STower.Circuit Out) (F G : B.L → Fault)
    (hG : ∀ l, (G l).1.1.1 = false) : (hoist B).bornLaw (Sum.elim F G) = B.bornLaw F := by
  rw [bornLaw_hoist, hFault_of_noX B F G hG]

end Hoisted

/-! ### The dephasing threshold with all preparations at the start -/

section Dephasing

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The outcome distribution of the hoisted tower under dephasing**: the level-`l` circuit of
the Clifford tower of `C` with all its preparations at the start, under an adversarial local
stochastic Pauli noise `ν` of its locations, dephasing `p_z` on every qubit of every location,
and faults `G j` of the stored wires drawn with the weights `μ j`. -/
noncomputable def hoistDephOut (B : STower.Circuit Out) (pz : ℝ) (ν : AdvNoise (snoisy B) I)
    {J : Type} [Fintype J] (μ : J → ℝ) (G : J → B.L → Fault) (o : Out) : ℝ :=
  ∑ i, ∑ c : B.L → Bool × Bool, ∑ j, ν.w i * (∏ x, WaitReset.zCoin pz (c x)) * μ j *
    (hoist B).bornLaw (Sum.elim ((ν.real i).val + fun x => WaitReset.zFault (c x)) (G j)) o

theorem hoistDephOut_eq (B : STower.Circuit Out) (pz : ℝ) (ν : AdvNoise (snoisy B) I)
    {J : Type} [Fintype J] (μ : J → ℝ) (hμ : ∑ j, μ j = 1) (G : J → B.L → Fault)
    (hG : ∀ j x, (G j x).1.1.1 = false) : hoistDephOut B pz ν μ G = dephOutS B pz ν := by
  funext o
  unfold hoistDephOut dephOutS
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  simp_rw [bornLaw_hoist_noX B _ _ (hG _)]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one]

/-- **The dephasing threshold without fresh ancillas** (Gottesman, Section 15.4.3, p. 295): "If we
prepare ancillas at the beginning of the computation in the state `|0⟩`, they will stay there
unchanged until we need them ... we will need a total of `O(n T)` ancillas, and we must have them
all from the start. We get a weakened threshold theorem". Let `C` be a Clifford circuit with `T`
locations, every qubit prepared before use, and `B` the level-`l` circuit of its tower with all
its preparations moved to the start (`hoist`: `|Q_B| + |L_B| ≤ |Q_B| + 450 ^ l T` qubits, no
preparation after the start, `Hoist.isPrep_body`). Under dephasing `p_z` on every qubit of every
location, any adversarial local stochastic Pauli noise of rate `p` of the locations, and any
faults without `X` flips of the stored wires (dephasing of any strength while they wait, drawn
with any weights `μ` summing to `1`), the Born-rule outcome distribution is within
`T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the ideal one if `p + 2 p_z ≤ p_th = 1 / 327645`. -/
theorem towerS_hoist_deph_statDist_le (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (hth : p + 2 * pz ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (towerS C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) {J : Type} [Fintype J] (μ : J → ℝ) (hμ : ∑ j, μ j = 1)
    (G : J → (towerS C l).L → Fault) (hG : ∀ j x, (G j x).1.1.1 = false) :
    totalVariationDistance (hoistDephOut (towerS C l) pz ν μ G) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  rw [hoistDephOut_eq _ _ _ _ hμ _ hG]
  exact towerS_deph_born_statDist_le C hC hp0 h0 h1 hth l ν hν

/-- **Dephasing is below threshold without fresh ancillas**: if `p + 2 p_z < 1 / 327645`, every
accuracy `ε > 0` is reached by all high enough levels of the tower with all preparations at the
start, whatever the dephasing of the stored wires. -/
theorem towerS_hoist_deph_threshold (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (hth : p + 2 * pz < towerThreshold)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I] (ν : AdvNoise (snoisy (towerS C l)) I),
      (∀ L, ν.rate L ≤ p) → ∀ (J : Type) [Fintype J] (μ : J → ℝ), ∑ j, μ j = 1 →
        ∀ G : J → (towerS C l).L → Fault, (∀ j x, (G j x).1.1.1 = false) →
          totalVariationDistance (hoistDephOut (towerS C l) pz ν μ G) (snoisy C).ideal ≤ ε := by
  obtain ⟨l₀, hl₀⟩ := towerS_deph_born_threshold C hC hp0 h0 h1 hth hε
  refine ⟨l₀, fun l hl I _ ν hν J _ μ hμ G hG => ?_⟩
  rw [hoistDephOut_eq _ _ _ _ hμ _ hG]
  exact hl₀ l hl I ν hν

/-- **Non-vacuity**: the phase circuit `S² H |0⟩` measured in the `X` basis (ideal outcome `1`),
its tower with all preparations at the start, dephasing `p_z = 10⁻⁶` on every location, any
adversarial noise of rate `10⁻⁶`, and the stored wires completely dephased (`Z` with probability
`1 / 2` on every stored wire, independently). -/
theorem phaseMinus_hoist_deph (l : ℕ) (ν : AdvNoise (snoisy (towerS phaseMinus l)) I)
    (hν : ∀ L, ν.rate L ≤ 1 / 1000000) :
    totalVariationDistance (hoistDephOut (towerS phaseMinus l) (1 / 1000000) ν
        (fun z : (towerS phaseMinus l).L → Bool => ∏ x, (if z x then (1 : ℝ) / 2 else 1 / 2))
        (fun z x => WaitReset.zFault (z x, false)))
      (fun b => if b then 1 else 0) ≤
      5 * (towerThreshold * ((3 / 1000000) / towerThreshold) ^ (2 ^ l)) := by
  have hμ : ∑ z : (towerS phaseMinus l).L → Bool, ∏ x, (if z x then (1 : ℝ) / 2 else 1 / 2) =
      1 := by
    rw [← Fintype.prod_sum (fun _ (b : Bool) => if b then (1 : ℝ) / 2 else 1 / 2)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num
  rw [hoistDephOut_eq _ _ _ _ hμ _ fun _ _ => rfl]
  exact STower.phaseMinus_towerS_deph l ν hν

end Dephasing

/-! ### Clifford circuits with feed-forward -/

section Adaptive

open ATower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : ACircuit Out} {I : Type} [Fintype I]

/-- **The physical outcome distribution of a level of the feed-forward tower with all
preparations at the start**: the record `r` of the hoisted slice, the controller decoding the
record of the locations `r ∘ inl` in time order. -/
noncomputable def hPhysLaw (lv : Level A) (F G : lv.B.L → Fault) (o : Out) : ℝ :=
  ∑ r : lv.B.L ⊕ lv.B.L → Bool, if A.C.readout (lv.dec (r ∘ Sum.inl)) = o then
    (hoist (lv.slice (lv.dec (r ∘ Sum.inl)))).recDist (Sum.elim F G) r else 0

omit [Fintype Out] in
theorem hPhysLaw_eq (lv : Level A) (F G : lv.B.L → Fault) :
    hPhysLaw lv F G = lv.physLaw (hFault lv.B F G) := by
  funext o
  unfold hPhysLaw Level.physLaw
  rw [← sum_ext fun ρ => if A.C.readout (lv.dec ρ) = o then
    (lv.slice (lv.dec ρ)).recDist (hFault lv.B F G) ρ else 0]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrFun (recDist_hoist (lv.slice (lv.dec (r ∘ Sum.inl))) F G) r
  by_cases ho : A.C.readout (lv.dec (r ∘ Sum.inl)) = o
  · rw [ite_eq_left ho]
    refine h.trans ?_
    by_cases hr : r ∘ Sum.inr = 0
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left ho]
      rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
  · rw [ite_eq_right ho]
    by_cases hr : r ∘ Sum.inr = 0
    · rw [ite_eq_left hr, ite_eq_right ho]
    · rw [ite_eq_right hr]

/-- The physical outcome distribution of a level of the feed-forward tower with all preparations
at the start, under adversarial Pauli noise `ν`, dephasing `p_z` of every location, and faults
`G j` (weights `μ j`) of the stored wires. -/
noncomputable def hDephPhysLaw (lv : Level A) (pz : ℝ) (ν : AdvNoise (snoisy lv.B) I) {J : Type}
    [Fintype J] (μ : J → ℝ) (G : J → lv.B.L → Fault) (o : Out) : ℝ :=
  ∑ i, ∑ c : lv.B.L → Bool × Bool, ∑ j, ν.w i * (∏ x, WaitReset.zCoin pz (c x)) * μ j *
    hPhysLaw lv ((ν.real i).val + fun x => WaitReset.zFault (c x)) (G j) o

/-- **The dephasing threshold without fresh ancillas, for Clifford circuits with feed-forward**:
with all preparations at the start, dephasing `p_z` of every location, any adversarial local
stochastic Pauli noise of rate `p`, and any faults without `X` flips of the stored wires, the
physical outcome distribution of the level `l` is within `|L| p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)`
of the adaptive Born law, if `p + 2 p_z ≤ p_th = 1 / 327645`. -/
theorem adaptive_hoist_deph_statDist_le {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (hth : p + 2 * pz ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (level A l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) {J : Type} [Fintype J] (μ : J → ℝ) (hμ : ∑ j, μ j = 1)
    (G : J → (level A l).B.L → Fault) (hG : ∀ j x, (G j x).1.1.1 = false) :
    totalVariationDistance (hDephPhysLaw (level A l) pz ν μ G) A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  have e : hDephPhysLaw (level A l) pz ν μ G = dephPhysLaw (level A l) pz ν := by
    funext o
    unfold hDephPhysLaw dephPhysLaw
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    simp_rw [hPhysLaw_eq, hFault_of_noX _ _ _ (hG _)]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one]
  rw [e]
  exact adaptive_deph_statDist_le hp0 h0 h1 hth l ν hν

end Adaptive

/-! ### Circuits on an input: the Clifford + `T` tower -/

section Input

open scoped ComplexOrder

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

/-- The isometry from the qubits `Q` to the wires, the stored wires in `|0⟩`. -/
noncomputable def embV : Matrix (Q ⊕ L → F2) (Q → F2) ℂ :=
  Matrix.of fun x c => if x = Sum.elim c 0 then 1 else 0

/-- **The input on the wires**: the input `ρ` on the initial wires, the stored wires in `|0⟩`. -/
noncomputable def hoistIn (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ :=
  embV * ρ * embVᴴ

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem sumElim_zero_inj {c d : Q → F2} :
    (Sum.elim c 0 : Q ⊕ L → F2) = Sum.elim d 0 ↔ c = d := by
  constructor
  · intro h
    funext q
    exact congrFun h (.inl q)
  · rintro rfl
    rfl

theorem embV_conj_apply (M : Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ) (c d : Q → F2) :
    ((embV (Q := Q) (L := L))ᴴ * M * embV : Matrix (Q → F2) (Q → F2) ℂ) c d =
      M (Sum.elim c 0) (Sum.elim d 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embV, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.elim d 0)]
  · rw [Finset.sum_eq_single (Sum.elim c 0)]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem embV_conj_one :
    (embV (Q := Q) (L := L))ᴴ * embV (Q := Q) (L := L) = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
  ext c d
  have h := embV_conj_apply (L := L) 1 c d
  rw [Matrix.mul_one] at h
  rw [h, Matrix.one_apply, Matrix.one_apply]
  simp only [sumElim_zero_inj]

theorem isDensity_hoistIn {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    MTower.IsDensity (hoistIn (L := L) ρ) where
  psd := hρ.psd.mul_mul_conjTranspose_same embV
  trace_eq := by
    rw [hoistIn, Matrix.trace_mul_cycle, embV_conj_one, Matrix.one_mul, hρ.trace_eq]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
theorem toF_sumElim (u : Q → Bool) : toF (Sum.elim u 0 : Q ⊕ L → Bool) = Sum.elim (toF u) 0 := by
  funext x
  rcases x with q | l <;> rfl

theorem embV_conj_pmatO (W : PW Q) :
    (embV (Q := Q) (L := L))ᴴ * pmatO (W.map (embW (L := L))) * embV = pmatO W := by
  ext c d
  rw [embV_conj_apply]
  rcases W with _ | ⟨k, u, v⟩
  · simp [pmatO]
  · simp only [Option.map_some, pmatO, pmat4, embW, Matrix.smul_apply, pmat_apply, toF_sumElim]
    have e : (Sum.elim d 0 : Q ⊕ L → F2) + Sum.elim (toF u) 0 = Sum.elim (d + toF u) 0 := by
      funext x
      rcases x with q | l <;> simp
    simp only [e, sumElim_zero_inj, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]

theorem trace_hoistIn_pmatO (ρ : Matrix (Q → F2) (Q → F2) ℂ) (W : PW Q) :
    Matrix.trace (hoistIn (L := L) ρ * pmatO (W.map embW)) = Matrix.trace (ρ * pmatO W) := by
  rw [hoistIn, Matrix.mul_assoc embV ρ, Matrix.mul_assoc embV, Matrix.trace_mul_comm embV,
    Matrix.mul_assoc ρ, Matrix.mul_assoc ρ _ embV, embV_conj_pmatO]

/-- **The record distribution of the hoisted circuit on an input**: the input on the initial
wires, the stored wires in `|0⟩`. -/
theorem recDistI_hoist {Out : Type} (B : STower.Circuit Out) (ρ : Matrix (B.Q → F2) (B.Q → F2) ℂ)
    (F G : B.L → Fault) :
    MTower.recDistI (hoist B) (hoistIn (L := B.L) ρ) (Sum.elim F G) = fun r : B.L ⊕ B.L → Bool =>
      if r ∘ Sum.inr = 0 then MTower.recDistI B ρ (hFault B F G) (r ∘ Sum.inl) else 0 := by
  refine eq_of_fhat_eq fun a => ?_
  refine Eq.trans ?_ (fhat_ext (MTower.recDistI B ρ (hFault B F G)) a).symm
  have h1 := MTower.fourier_recDistI (hoist B) (hoistIn (L := B.L) ρ) (Sum.elim F G) a
  have h2 := MTower.fourier_recDistI B ρ (hFault B F G) (a ∘ Sum.inl)
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  exact (congrArg (fun W : PW (B.Q ⊕ B.L) => Matrix.trace (hoistIn (L := B.L) ρ * pmatO W))
    (heis_hoist B F G a)).trans (trace_hoistIn_pmatO ρ _)

end Input

section Magic

open MTower ATower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {I : Type} [Fintype I]

/-- **The physical outcome distribution of a level of the Clifford + `T` tower with all
preparations at the start**: the input (with its encoded magic states) on the initial wires, the
stored wires in `|0⟩`, the controller decoding the record of the locations `r ∘ inl` in time
order. -/
noncomputable def hPhysLawI (lv : ILevel A) (F G : lv.B.L → Fault) (o : Out) : ℝ :=
  ∑ r : lv.B.L ⊕ lv.B.L → Bool, if A.C.readout (lv.dec (r ∘ Sum.inl)) = o then
    recDistI (hoist (lv.slice (lv.dec (r ∘ Sum.inl)))) (hoistIn (L := lv.B.L) lv.inp)
      (Sum.elim F G) r else 0

omit [Fintype Out] in
theorem hPhysLawI_eq (lv : ILevel A) (F G : lv.B.L → Fault) :
    hPhysLawI lv F G = lv.physLaw (hFault lv.B F G) := by
  funext o
  unfold hPhysLawI ILevel.physLaw
  rw [← sum_ext fun ρ => if A.C.readout (lv.dec ρ) = o then
    recDistI (lv.slice (lv.dec ρ)) lv.inp (hFault lv.B F G) ρ else 0]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := congrFun (recDistI_hoist (lv.slice (lv.dec (r ∘ Sum.inl))) lv.inp F G) r
  by_cases ho : A.C.readout (lv.dec (r ∘ Sum.inl)) = o
  · rw [ite_eq_left ho]
    refine h.trans ?_
    by_cases hr : r ∘ Sum.inr = 0
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left ho]
      rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
  · rw [ite_eq_right ho]
    by_cases hr : r ∘ Sum.inr = 0
    · rw [ite_eq_left hr, ite_eq_right ho]
    · rw [ite_eq_right hr]

/-- The physical outcome distribution of a level of the Clifford + `T` tower with all
preparations at the start, under adversarial Pauli noise `ν`, dephasing `p_z` of every location,
and faults `G j` (weights `μ j`) of the stored wires. -/
noncomputable def hDephPhysLawI (lv : ILevel A) (pz : ℝ) (ν : AdvNoise (snoisy lv.B) I)
    {J : Type} [Fintype J] (μ : J → ℝ) (G : J → lv.B.L → Fault) (o : Out) : ℝ :=
  ∑ i, ∑ c : lv.B.L → Bool × Bool, ∑ j, ν.w i * (∏ x, WaitReset.zCoin pz (c x)) * μ j *
    hPhysLawI lv ((ν.real i).val + fun x => WaitReset.zFault (c x)) (G j) o

/-- **The dephasing threshold without fresh ancillas for Clifford + `T` circuits** (with encoded
magic states): with all preparations at the start, dephasing `p_z` of every location, any
adversarial local stochastic Pauli noise of rate `p`, and any faults without `X` flips of the
stored wires, the physical outcome distribution of the level `l` on the input encoded `l` times
is within `|L| p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on `ρ`, if
`p + 2 p_z ≤ p_th = 1 / 327645`. -/
theorem magic_hoist_deph_statDist_le {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (hth : p + 2 * pz ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (ilevel A ρ l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) {J : Type} [Fintype J] (μ : J → ℝ) (hμ : ∑ j, μ j = 1)
    (G : J → (ilevel A ρ l).B.L → Fault) (hG : ∀ j x, (G j x).1.1.1 = false) :
    totalVariationDistance (hDephPhysLawI (ilevel A ρ l) pz ν μ G) (A.adaptLaw ρ) ≤
      Fintype.card A.C.L * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (ilevel A ρ l).B ν
    (fun _ => WaitReset.zCoin pz) (fun _ => WaitReset.zCoin_nonneg h0 h1)
    (fun _ => WaitReset.sum_zCoin pz) (fun _ => WaitReset.zFault) (fun _ => 2 * pz)
    (fun _ => sum_zCoin_zFault_le pz)
  have h := magic_statDist_le hρ (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl
  convert h using 2
  funext o
  unfold hDephPhysLawI
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  simp_rw [hPhysLawI_eq, hFault_of_noX _ _ _ (hG _)]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one, hw, hr]

/-- **Non-vacuity: the `T` gate by injection without fresh ancillas**: the tower of `tInj` on the
magic state encoded `l` times, all preparations at the start and the stored wires completely
dephased, dephasing `p_z` and adversarial noise `p` with `p + 2 p_z ≤ p_th`, reproduces the
statistics of `T† |+⟩` measured in the `X` basis. -/
theorem tInj_hoist_deph_statDist_le {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (hth : p + 2 * pz ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (ilevel tInj rhoA l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (hDephPhysLawI (ilevel tInj rhoA l) pz ν
        (fun z : (ilevel tInj rhoA l).B.L → Bool => ∏ x, (if z x then (1 : ℝ) / 2 else 1 / 2))
        (fun z x => WaitReset.zFault (z x, false)))
      (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
        6 * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  have hμ : ∑ z : (ilevel tInj rhoA l).B.L → Bool, ∏ x, (if z x then (1 : ℝ) / 2 else 1 / 2) =
      1 := by
    rw [← Fintype.prod_sum (fun _ (b : Bool) => if b then (1 : ℝ) / 2 else 1 / 2)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have h := magic_hoist_deph_statDist_le isDensity_rhoA hp0 h0 h1 hth l ν hν _ hμ
    (fun z x => WaitReset.zFault (z x, false)) fun _ _ => rfl
  rw [tInj_adaptLaw] at h
  simpa using h

end Magic

end Hoist
