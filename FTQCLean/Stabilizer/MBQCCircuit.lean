/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.MBQCComposition

/-!
# Every circuit of `mbqcGates` is one measurement pattern on one graph state

Gottesman's Chapter 20 ("Graph states", only titled in the 2026 draft; Section 15.3.1 notes
that measurement-based computation needs measurements during the computation).
`FTQCLean.Stabilizer.MBQC`, `MBQCCluster` and `MBQCComposition` give the single patterns (a
chain of one-bit teleportations, the four-qubit `CNOT` pattern) and the universality of the gate
set `MBQC.mbqcGates`. Here a whole circuit is compiled into **one** pattern on **one** graph
state, with register-level semantics.

## The model

* **Logical side.** A logical state of the register `ι` is a function `(ι → Fin 2) → ℂ`
  (`MBQC.LState`). A Pauli frame `X^a Z^b` acts by `(X^a Z^b φ)(y) = (-1)^{b·(y+a)} φ (y + a)`
  (`MBQC.pauliFrame`). One-qubit matrices act on a slice (`MBQC.applyAt`), the `CNOT` by a
  permutation of the basis (`MBQC.cnotAct`); these are the library's `Qubit.onSite` and
  `Clifford.cnot` (`MBQC.onSite_toF2_mulVec`, `MBQC.cnot_mulVec`).
* **The register** is the two-dimensional array `ι × Fin (K + 1)`: one *wire* per logical qubit,
  `K + 1` vertices per wire (`MBQC.vtx`). While the wire `j` is processed up to the depth
  `pos j`, the register state is `MBQC.encodedState`: measured vertices (depth `< pos j`) are in
  the basis state of their measurement, the current vertex (depth `pos j`) carries the logical
  qubit `j`, fresh vertices are in `|+⟩`.
* **A circuit** is a list of gates `MBQC.MGate` (`H R_z(θ)` on a qubit, or a `CNOT` on two
  distinct qubits; global phases are dropped), with unitary `MBQC.circOp`. A rotation on `j` uses
  the edge from the current vertex of the wire `j` to the next one and measures the current vertex
  at the angle `(-1)^{a_j} θ` adapted to the frame; a `CNOT c t` uses the next two edges of the
  target wire and the edge from the current control vertex to the middle target vertex, and
  measures the current and middle target vertices in the `X` basis (the pattern of
  `MBQC.cnotPattern_eq`). The classical control (`MBQC.Ctl`) carries the Pauli frame, updated
  through the gates (`MBQC.MGate.ctlStep`): through `H R_z(θ)` by `MBQC.step_byproduct`, through
  the `CNOT` by `MBQC.cnotOut_pauliFrame` (`X_c ↦ X_c X_t`, `Z_t ↦ Z_c Z_t`).
* **The pattern** of a circuit is `circEdges` (the edges, independent of the outcomes) followed by
  `circMeas` (the measurements, with outcomes given by an arbitrary function `s` on the vertices
  and adaptive angles). The commands are those of `MBQC.runPattern`; a measurement is the
  projector on its outcome (unnormalized post-measurement states).

## Main results

* `MBQC.runPattern_rot_step`, `MBQC.runPattern_cnot_step`: one gate on the register.
* `MBQC.applyAt_pauliFrame`, `MBQC.cnotOut_pauliFrame`: byproduct propagation, through one-qubit
  gates and through the `CNOT`, on the register.
* `MBQC.runPattern_circSeq`: the gate-by-gate pattern implements the circuit up to the final
  Pauli frame, a phase and the amplitude `2^{-m/2}`.
* `MBQC.runPattern_circSeq_eq` (**standardization**): it equals entangling all the edges first —
  one graph state (`MBQC.runPattern_circEdges`) — and measuring afterwards.
* `MBQC.runPattern_circuit` (**main theorem**): for every circuit of `mbqcGates`, every input `φ`
  and every outcome assignment `s`, the one pattern on the one graph state leaves
  `2^{-m/2} c X^a Z^b U_C φ` on the last vertices of the wires, with the byproduct `X^a Z^b`
  computed from the outcomes.
* `MBQC.circMeas_target_outcome`, `MBQC.circMeas_angle_take`: the measured vertices do not depend
  on the outcomes, and the angle of the `i`-th measurement depends only on the first `i`
  outcomes (adaptivity).
* `MBQC.exists_circuit`, `MBQC.exists_pattern_of_unitary`: every unitary of the register is, up to
  a phase, a circuit of `mbqcGates`, hence one adaptive pattern on one graph state.

## Restrictions

The graph lives on the two-dimensional array `ι × Fin (2 |C| + 1)`; the `CNOT` edges join the
control wire to the target wire directly, also when the two wires are not neighbours, so the graph
is a subgraph of a two-dimensional array with long-range vertical edges rather than of the square
lattice (removing qubits of a full square-lattice cluster by `Z` measurements and routing with
swaps is not formalized). Vertices that a short wire does not use stay isolated in `|+⟩`. The
uniform distribution of the outcomes (each outcome sequence has probability `2^{-m}`) is proved
only for the single patterns (`MBQC.normSq2_teleChain`, `MBQC.normSq4_cnotPattern`); fault
tolerance of measurement-based computation (Raussendorf–Harrington–Goyal) is research-level and
not formalized.

Sources: R. Raussendorf and H. J. Briegel, *A one-way quantum computer*, Phys. Rev. Lett. 86,
5188 (2001); R. Raussendorf, D. E. Browne and H. J. Briegel, *Measurement-based quantum
computation on cluster states*, Phys. Rev. A 68, 022312 (2003); V. Danos, E. Kashefi and
P. Panangaden, *The measurement calculus*, J. ACM 54 (2007); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (2026 draft), Chapter 20 (titled only).
-/

open Matrix Complex
open scoped Kronecker

namespace MBQC

/-! ### Logical states, Pauli frames and the gates on a register -/

section Logical

variable {ι : Type*}

/-- A logical state of the register `ι`, as its amplitudes. -/
abbrev LState (ι : Type*) := (ι → Fin 2) → ℂ

/-- The bit of a Boolean. -/
def bitOf (b : Bool) : Fin 2 := if b then 1 else 0

/-- The sign `(-1) ^ e`. -/
def neg1 (e : Fin 2) : ℂ := if e = 1 then -1 else 1

/-- The sign `(-1) ^ {b z}` of `Z ^ b` on the basis state `|z⟩`. -/
def zsgn (b : Bool) (z : Fin 2) : ℂ := neg1 (bitOf b * z)

theorem neg1_add (e f : Fin 2) : neg1 (e + f) = neg1 e * neg1 f := by
  fin_cases e <;> fin_cases f <;> simp [neg1]

theorem bitOf_xor (a b : Bool) : bitOf (xor a b) = bitOf a + bitOf b := by
  cases a <;> cases b <;> decide

theorem norm_neg1 (e : Fin 2) : ‖neg1 e‖ = 1 := by
  fin_cases e <;> simp [neg1]

theorem zsgn_false (z : Fin 2) : zsgn false z = 1 := by
  simp [zsgn, bitOf, neg1]

/-- Flipping the bits of `y` where `a` is set. -/
def flipBy (a : ι → Bool) (y : ι → Fin 2) : ι → Fin 2 := fun i => y i + bitOf (a i)

/-- **The Pauli frame** `X^a Z^b = ∏_i X_i^{a_i} Z_i^{b_i}` acting on a logical state:
`(X^a Z^b φ) (y) = (-1)^{b · (y + a)} φ (y + a)`. -/
def pauliFrame [Fintype ι] (a b : ι → Bool) (φ : LState ι) : LState ι :=
  fun y => (∏ i, zsgn (b i) (flipBy a y i)) * φ (flipBy a y)

/-- A one-qubit matrix acting on the qubit `j` of a logical state. -/
def applyAt [DecidableEq ι] (j : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : LState ι) : LState ι :=
  fun y => ∑ α : Fin 2, A (y j) α * φ (Function.update y j α)

/-- The controlled-`NOT` with control `c` and target `t` acting on a logical state. -/
def cnotAct [DecidableEq ι] (c t : ι) (φ : LState ι) : LState ι :=
  fun y => φ (Function.update y t (y t + y c))

theorem pauliFrame_false [Fintype ι] (φ : LState ι) :
    pauliFrame (fun _ => false) (fun _ => false) φ = φ := by
  funext y
  have hf : flipBy (fun _ : ι => false) y = y := by
    funext i
    simp [flipBy, bitOf]
  simp [pauliFrame, hf, zsgn_false]

theorem pauliFrame_smul [Fintype ι] (a b : ι → Bool) (κ : ℂ) (φ : LState ι) :
    pauliFrame a b (κ • φ) = κ • pauliFrame a b φ := by
  funext y
  simp only [pauliFrame, Pi.smul_apply, smul_eq_mul]
  ring

theorem applyAt_smul [DecidableEq ι] (j : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) (κ : ℂ) (φ : LState ι) :
    applyAt j A (κ • φ) = κ • applyAt j A φ := by
  funext y
  simp only [applyAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- `X^a Z^b` on one qubit, in coordinates. -/
theorem xPow_mul_zPow_mulVec (a b : Bool) (ψ : Fin 2 → ℂ) (β : Fin 2) :
    ((xPow a * zPow b) *ᵥ ψ) β = zsgn b (β + bitOf a) * ψ (β + bitOf a) := by
  cases a <;> cases b <;> fin_cases β <;>
    simp [xPow, zPow, pauliX, pauliZ, zsgn, bitOf, neg1, mulVec, dotProduct, Fin.sum_univ_two]

/-- The one-qubit slice of `applyAt`. -/
theorem applyAt_update [DecidableEq ι] (j : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : LState ι)
    (y : ι → Fin 2) (β : Fin 2) :
    applyAt j A φ (Function.update y j β) =
      (A *ᵥ fun α => φ (Function.update y j α)) β := by
  simp [applyAt, mulVec, dotProduct, Function.update_idem]

theorem flipBy_update [DecidableEq ι] (a : ι → Bool) (y : ι → Fin 2) (j : ι) (α : Fin 2) :
    flipBy a (Function.update y j α) =
      Function.update (flipBy a y) j (α + bitOf (a j)) := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipBy]
  · simp [flipBy, Function.update_of_ne h]

/-- The product over a register, with the factor of `j` split off. -/
theorem prod_split [Fintype ι] [DecidableEq ι] (j : ι) (f : ι → ℂ) :
    ∏ i, f i = f j * ∏ i ∈ Finset.univ.erase j, f i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

/-- **Propagating a Pauli frame through a one-qubit gate.** If
`M X^{a_j} Z^{b_j} = c X^{a₂} Z^{b₂} N` as one-qubit matrices, then applying `M` to the qubit `j`
of a state in the frame `X^a Z^b` gives `c` times the state `N φ` in the frame updated at `j`. -/
theorem applyAt_pauliFrame [Fintype ι] [DecidableEq ι] {j : ι} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {a b : ι → Bool} {a₂ b₂ : Bool} {c : ℂ}
    (hM : M * (xPow (a j) * zPow (b j)) = c • (xPow a₂ * zPow b₂ * N)) (φ : LState ι) :
    applyAt j M (pauliFrame a b φ) =
      c • pauliFrame (Function.update a j a₂) (Function.update b j b₂) (applyAt j N φ) := by
  funext y
  set F := flipBy a y with hF
  set ψ : Fin 2 → ℂ := fun β => φ (Function.update F j β) with hψ
  have hrest : ∀ (b' : ι → Bool) (a' : ι → Bool), (∀ i, i ≠ j → b' i = b i) →
      (∀ i, i ≠ j → a' i = a i) → ∀ z : ι → Fin 2, (∀ i, i ≠ j → z i = F i) →
      ∏ i ∈ Finset.univ.erase j, zsgn (b' i) (z i) =
        ∏ i ∈ Finset.univ.erase j, zsgn (b i) (F i) := by
    intro b' a' hb' _ z hz
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij := Finset.ne_of_mem_erase hi
    rw [hb' i hij, hz i hij]
  have hL : applyAt j M (pauliFrame a b φ) y =
      (∏ i ∈ Finset.univ.erase j, zsgn (b i) (F i)) * (M *ᵥ ((xPow (a j) * zPow (b j)) *ᵥ ψ))
        (y j) := by
    rw [show (M *ᵥ ((xPow (a j) * zPow (b j)) *ᵥ ψ)) (y j) =
      ∑ α, M (y j) α * ((xPow (a j) * zPow (b j)) *ᵥ ψ) α from rfl, Finset.mul_sum]
    simp only [applyAt, pauliFrame]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [xPow_mul_zPow_mulVec, flipBy_update, prod_split j, Function.update_self,
      hrest b a (fun _ _ => rfl) (fun _ _ => rfl) _ (fun i hi => Function.update_of_ne hi _ _)]
    simp only [hψ]
    ring
  have hR : pauliFrame (Function.update a j a₂) (Function.update b j b₂) (applyAt j N φ) y =
      (∏ i ∈ Finset.univ.erase j, zsgn (b i) (F i)) * ((xPow a₂ * zPow b₂) *ᵥ (N *ᵥ ψ)) (y j) := by
    have hfl : flipBy (Function.update a j a₂) y = Function.update F j (y j + bitOf a₂) := by
      funext i
      by_cases h : i = j
      · subst h; simp [flipBy]
      · simp [hF, flipBy, Function.update_of_ne h]
    rw [xPow_mul_zPow_mulVec, pauliFrame, hfl, prod_split j, Function.update_self,
      Function.update_self,
      hrest _ (Function.update a j a₂) (fun i hi => Function.update_of_ne hi _ _)
        (fun i hi => Function.update_of_ne hi _ _) _ (fun i hi => Function.update_of_ne hi _ _),
      applyAt_update]
    ring
  rw [hL, Pi.smul_apply, hR, smul_eq_mul, mulVec_mulVec, hM, smul_mulVec,
    ← mulVec_mulVec ψ (xPow a₂ * zPow b₂) N, Pi.smul_apply, smul_eq_mul]
  ring

/-- The output of the `CNOT` pattern on a register, before its scalar: the Pauli byproduct
`Z_c^{s₁} Z_t^{s₁} X_t^{s₂}` after the `CNOT`. -/
def cnotOut [DecidableEq ι] (s₁ s₂ : Bool) (c t : ι) (φ : LState ι) : LState ι :=
  fun y => zsgn s₁ (y c) * zsgn s₁ (y t) *
    φ (Function.update y t (y t + bitOf s₂ + y c))

/-- The frame bits after the `CNOT` pattern (`X` part). -/
def cnotFrameA [DecidableEq ι] (s₂ : Bool) (c t : ι) (a : ι → Bool) : ι → Bool :=
  Function.update a t (xor (xor (a t) (a c)) s₂)

/-- The frame bits after the `CNOT` pattern (`Z` part). -/
theorem cnotOut_smul [DecidableEq ι] (s₁ s₂ : Bool) (c t : ι) (κ : ℂ) (φ : LState ι) :
    cnotOut s₁ s₂ c t (κ • φ) = κ • cnotOut s₁ s₂ c t φ := by
  funext y
  simp only [cnotOut, Pi.smul_apply, smul_eq_mul]
  ring

def cnotFrameB [DecidableEq ι] (s₁ : Bool) (c t : ι) (b : ι → Bool) : ι → Bool :=
  Function.update (Function.update b c (xor (xor (b c) (b t)) s₁)) t (xor (b t) s₁)

private theorem cnot_exponent (yc yt : Fin 2) (ac at' bc bt s₁ s₂ : Bool) :
    bitOf s₁ * yc + bitOf s₁ * yt + (bitOf bc * (yc + bitOf ac) +
        bitOf bt * (yt + bitOf s₂ + yc + bitOf at')) =
      bitOf s₁ * (bitOf at' + bitOf s₂) + (bitOf (xor (xor bc bt) s₁) * (yc + bitOf ac) +
        bitOf (xor bt s₁) * (yt + bitOf (xor (xor at' ac) s₂))) := by
  revert yc yt ac at' bc bt s₁ s₂
  decide

/-- **Propagating a Pauli frame through the `CNOT` pattern**: the byproduct of the pattern after
the `CNOT` applied to a state in the frame `X^a Z^b` is, up to a sign, the `CNOT` of the state in
the updated frame (`CNOT` maps `X_c ↦ X_c X_t`, `Z_t ↦ Z_c Z_t`, and fixes `X_t`, `Z_c`). -/
theorem cnotOut_pauliFrame [Fintype ι] [DecidableEq ι] {c t : ι} (hct : c ≠ t) (s₁ s₂ : Bool)
    (a b : ι → Bool) (φ : LState ι) :
    cnotOut s₁ s₂ c t (pauliFrame a b φ) =
      zsgn s₁ (bitOf (a t) + bitOf s₂) •
        pauliFrame (cnotFrameA s₂ c t a) (cnotFrameB s₁ c t b) (cnotAct c t φ) := by
  funext y
  set w := Function.update y t (y t + bitOf s₂ + y c)
  set a' := cnotFrameA s₂ c t a
  set b' := cnotFrameB s₁ c t b
  have htc : t ≠ c := Ne.symm hct
  have hpt : flipBy a w = Function.update (flipBy a' y) t
      (flipBy a' y t + flipBy a' y c) := by
    funext i
    by_cases hi : i = t
    · subst hi
      simp only [flipBy, w, a', cnotFrameA, Function.update_self, Function.update_of_ne hct]
      generalize y i = yt, y c = yc
      revert yt yc
      generalize a i = ati, a c = ac
      revert ati ac s₂
      decide
    · simp [flipBy, w, a', cnotFrameA, Function.update_of_ne hi]
  have hsplit : ∀ (f : ι → ℂ), ∏ i, f i =
      f c * f t * ∏ i ∈ (Finset.univ.erase c).erase t, f i := by
    intro f
    rw [prod_split c, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨htc, Finset.mem_univ t⟩)]
    ring
  have hrest : ∏ i ∈ (Finset.univ.erase c).erase t, zsgn (b i) (flipBy a w i) =
      ∏ i ∈ (Finset.univ.erase c).erase t, zsgn (b' i) (flipBy a' y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit := Finset.ne_of_mem_erase hi
    have hic := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [b', a', w, cnotFrameA, cnotFrameB, flipBy, Function.update_of_ne hit,
      Function.update_of_ne hic]
  simp only [cnotOut, pauliFrame, cnotAct, Pi.smul_apply, smul_eq_mul]
  rw [← hpt, hsplit, hsplit, hrest]
  generalize (∏ i ∈ (Finset.univ.erase c).erase t, zsgn (b' i) (flipBy a' y i)) = P
  generalize φ (flipBy a w) = Φ
  simp only [flipBy, b', a', cnotFrameA, cnotFrameB, Function.update_self,
    Function.update_of_ne hct, zsgn]
  have key := congrArg neg1 (cnot_exponent (y c) (y t) (a c) (a t) (b c) (b t) s₁ s₂)
  simp only [neg1_add] at key
  linear_combination P * Φ * key


/-! ### The library's gates on logical states -/

theorem toF2_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : F2) : toF2 A a b = A a b := rfl

/-- **A one-qubit gate of the library acts on the slice of its qubit.** -/
theorem onSite_toF2_mulVec [Fintype ι] [DecidableEq ι] (j : ι) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : LState ι) : Qubit.onSite j (toF2 A) *ᵥ φ = applyAt j A φ := by
  funext y
  have hent : ∀ s : ι → F2, Qubit.onSite j (toF2 A) y s =
      if ∀ i ≠ j, y i = s i then A (y j) (s j) else 0 := by
    intro s
    simp only [Qubit.onSite_eq_piKronecker]
    rw [Matrix.piKronecker_update_apply]
    simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
      Finset.mem_singleton, mul_ite, mul_one, mul_zero, toF2_apply]
  simp only [mulVec, dotProduct, hent, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hli : ∀ s ∈ Finset.univ.filter (fun s : ι → F2 => ∀ i ≠ j, y i = s i),
      Function.update y j (s j) = s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    funext i
    by_cases hi : i = j
    · subst hi; exact Function.update_self _ _ _
    · exact (Function.update_of_ne hi _ _).trans (hs.2 i hi)
  refine Finset.sum_nbij' (fun s => s j) (fun α => Function.update y j α)
    (fun _ _ => Finset.mem_univ _) (fun α _ => ?_) hli (fun α _ => Function.update_self _ _ _)
    (fun s hs => ?_)
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun i hi => (Function.update_of_ne hi _ _).symm⟩
  · exact congrArg (fun z => A (y j) (s j) * φ z) (hli s hs).symm

/-- **The library's `CNOT` acts on logical states by permuting the basis.** -/
theorem cnot_mulVec [Fintype ι] [DecidableEq ι] {c t : ι} (hct : c ≠ t) (φ : LState ι) :
    Clifford.cnot c t *ᵥ φ = cnotAct c t φ := by
  funext y
  have hiff : ∀ s : ι → F2, (y = Function.update s t (s t + s c)) ↔
      (s = Function.update y t (y t + y c)) := by
    have hinv : ∀ z : ι → F2, Function.update (Function.update z t (z t + z c)) t
        ((Function.update z t (z t + z c)) t + (Function.update z t (z t + z c)) c) = z := by
      intro z
      funext i
      by_cases hi : i = t
      · subst hi
        simp only [Function.update_self, Function.update_of_ne hct]
        generalize z i = u, z c = v
        revert u v
        decide
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    intro s
    constructor
    · rintro rfl; exact (hinv s).symm
    · rintro rfl; exact (hinv y).symm
  simp only [mulVec, dotProduct, Clifford.cnot, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    hiff]
  refine (Fintype.sum_eq_single (Function.update y t (y t + y c)) fun s hs => ?_).trans ?_
  · exact ite_eq_right_iff.2 fun h => absurd h hs
  · exact ite_eq_left_iff.2 fun h => absurd rfl h

end Logical

/-! ### The register: wires of a two-dimensional array of qubits -/

section Register

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-- The vertex at depth `p` of the wire `j`, in the two-dimensional array `ι × Fin (K + 1)` of
qubits (depths are read modulo `K + 1`; all depths used are at most `K`). -/
def vtx (K : ℕ) (j : ι) (p : ℕ) : ι × Fin (K + 1) :=
  (j, ⟨p % (K + 1), Nat.mod_lt _ K.succ_pos⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem vtx_val {p : ℕ} (hp : p ≤ K) (j : ι) : ((vtx K j p).2 : ℕ) = p :=
  Nat.mod_eq_of_lt (by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem vtx_eq_vtx {i j : ι} {p q : ℕ} (hp : p ≤ K) (hq : q ≤ K) :
    vtx K i p = vtx K j q ↔ i = j ∧ p = q := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, ?_⟩
    have h2 := congrArg (fun v => (v.2 : ℕ)) h
    simpa [vtx, Nat.mod_eq_of_lt (show p < K + 1 by omega),
      Nat.mod_eq_of_lt (show q < K + 1 by omega)] using h2
  · rintro ⟨rfl, rfl⟩; rfl

/-- The factor of the vertex `v` in a state of the register while the wire `j` is processed up to
the depth `pos j`: a measured vertex (`depth < pos j`) is in the state `measVec (ang v) (s v)` of
its measurement, the current vertex carries the logical qubit, and a fresh vertex is in `|+⟩`. -/
noncomputable def vfac (pos : ι → ℕ) (ang : ι × Fin (K + 1) → ℝ) (s : ι × Fin (K + 1) → Bool)
    (v : ι × Fin (K + 1)) (z : Fin 2) : ℂ :=
  if (v.2 : ℕ) < pos v.1 then measVec (ang v) (s v) z else if (v.2 : ℕ) = pos v.1 then 1 else plus z

/-- **The register state encoding the logical state `Φ`** at the depths `pos`: the product of the
vertex factors, times `Φ` evaluated on the current vertices. -/
noncomputable def encodedState (K : ℕ) (pos : ι → ℕ) (ang : ι × Fin (K + 1) → ℝ)
    (s : ι × Fin (K + 1) → Bool) (Φ : LState ι) : RegState (ι × Fin (K + 1)) :=
  fun x => (∏ v, vfac pos ang s v (x v)) * Φ (fun j => x (vtx K j (pos j)))

omit [DecidableEq ι] in
theorem encodedState_smul (pos : ι → ℕ) (ang : ι × Fin (K + 1) → ℝ) (s : ι × Fin (K + 1) → Bool)
    (κ : ℂ) (Φ : LState ι) :
    encodedState K pos ang s (κ • Φ) = κ • encodedState K pos ang s Φ := by
  funext x
  simp only [encodedState, Pi.smul_apply, smul_eq_mul]
  ring

theorem prod_split_compl {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) {f g : V → ℂ}
    (h : ∀ w ∉ T, f w = g w) : ∏ w, f w = (∏ w ∈ T, f w) * ∏ w ∈ Tᶜ, g w := by
  rw [← Finset.prod_mul_prod_compl T]
  congr 1
  exact Finset.prod_congr rfl fun w hw => h w (Finset.mem_compl.1 hw)

omit [Fintype ι] [DecidableEq ι] in
theorem vfac_vtx {pos : ι → ℕ} {ang : ι × Fin (K + 1) → ℝ} {s : ι × Fin (K + 1) → Bool}
    {j : ι} {p : ℕ} (hp : p ≤ K) (z : Fin 2) :
    vfac pos ang s (vtx K j p) z = if p < pos j then measVec (ang (vtx K j p)) (s (vtx K j p)) z
      else if p = pos j then 1 else plus z := by
  simp only [vfac, vtx_val hp]
  rfl


omit [Fintype ι] in
/-- Away from the vertices `pos j, …, pos j + d` of the wire `j`, advancing the wire `j` by `d`
does not change the vertex factors. -/
theorem vfac_update_of_ne {pos : ι → ℕ} {ang ang' : ι × Fin (K + 1) → ℝ}
    {s : ι × Fin (K + 1) → Bool} {j : ι} {d : ℕ} (hd : pos j + d ≤ K) {w : ι × Fin (K + 1)}
    (hw : ∀ e ≤ d, w ≠ vtx K j (pos j + e)) (hang : ang' w = ang w) (z : Fin 2) :
    vfac (Function.update pos j (pos j + d)) ang' s w z = vfac pos ang s w z := by
  obtain ⟨i, q⟩ := w
  by_cases hi : i = j
  · subst hi
    have key : (q : ℕ) < pos i ∨ pos i + d < q := by
      by_contra h
      simp only [not_or, not_lt] at h
      refine hw ((q : ℕ) - pos i) (by omega) (Prod.ext rfl (Fin.ext ?_))
      simp only [vtx]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [vfac, Function.update_self, hang]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [vfac, Function.update_of_ne hi, hang]

/-- **One measured qubit of a wire, on the register** (one-bit teleportation inside the
two-dimensional array): entangling the current vertex of the wire `j` with the next one and
measuring it at the angle `θ` maps the encoded state of `Φ` to the encoded state of
`2^{-1/2} X^{s} H R_z(θ) Φ` on the advanced wire, the measured vertex being left in its basis
state. -/
theorem runPattern_rot_step (pos : ι → ℕ) (j : ι) (hj : pos j + 1 ≤ K)
    (ang : ι × Fin (K + 1) → ℝ) (s : ι × Fin (K + 1) → Bool) (θ : ℝ) (Φ : LState ι) :
    runPattern [Cmd.E (vtx K j (pos j)) (vtx K j (pos j + 1)),
        Cmd.M (vtx K j (pos j)) θ (s (vtx K j (pos j)))] (encodedState K pos ang s Φ) =
      encodedState K (Function.update pos j (pos j + 1))
        (Function.update ang (vtx K j (pos j)) θ) s
        (s2 • applyAt j (xPow (s (vtx K j (pos j))) * hadamard * rz θ) Φ) := by
  funext x
  set u := vtx K j (pos j) with hu
  set v := vtx K j (pos j + 1) with hv
  have hvu : v ≠ u := fun h => by
    have := (vtx_eq_vtx (by omega) (by omega)).1 h
    omega
  set y : ι → Fin 2 := fun i => x (vtx K i (pos i)) with hy
  set R := ∏ w ∈ ({u, v} : Finset (ι × Fin (K + 1)))ᶜ, vfac pos ang s w (x w) with hR
  have hout : ∀ w ∉ ({u, v} : Finset (ι × Fin (K + 1))), w ≠ u ∧ w ≠ v := by
    intro w hw
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hw
  have hfu : ∀ z, vfac pos ang s u z = 1 := fun z => by rw [hu, vfac_vtx (by omega)]; simp
  have hfv : ∀ z, vfac pos ang s v z = plus z := fun z => by
    rw [hv, vfac_vtx hj]; simp
  have hfu' : ∀ z, vfac (Function.update pos j (pos j + 1)) (Function.update ang u θ) s u z =
      measVec θ (s u) z := fun z => by
    rw [vfac_vtx (K := K) (j := j) (p := pos j) (by omega), ← hu]; simp
  have hfv' : ∀ z, vfac (Function.update pos j (pos j + 1)) (Function.update ang u θ) s v z = 1 :=
    fun z => by rw [hv, vfac_vtx hj]; simp
  have hold : ∀ α : Fin 2, ∏ w, vfac pos ang s w (Function.update x u α w) = plus (x v) * R := by
    intro α
    rw [prod_split_compl {u, v} (g := fun w => vfac pos ang s w (x w))
      (fun w hw => by rw [Function.update_of_ne (hout w hw).1]), Finset.prod_pair hvu.symm,
      Function.update_self, Function.update_of_ne hvu, hfu, hfv, one_mul]
  have hnew : ∏ w, vfac (Function.update pos j (pos j + 1)) (Function.update ang u θ) s w (x w) =
      measVec θ (s u) (x u) * R := by
    rw [prod_split_compl {u, v} (g := fun w => vfac pos ang s w (x w))
      (fun w hw => vfac_update_of_ne hj (fun e he => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
        · simpa using (hout w hw).1
        · exact (hout w hw).2) (Function.update_of_ne (hout w hw).1 _ _) _),
      Finset.prod_pair hvu.symm, hfu', hfv', mul_one]
  have hlog : ∀ α : Fin 2, (fun i => Function.update x u α (vtx K i (pos i))) =
      Function.update y j α := by
    intro α
    funext i
    by_cases hi : i = j
    · subst hi; simp [hu]
    · rw [Function.update_of_ne hi, Function.update_of_ne]
      intro h
      exact hi (congrArg Prod.fst h)
  have hlog' : (fun i => x (vtx K i (Function.update pos j (pos j + 1) i))) =
      Function.update y j (x v) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [hv]
    · simp [hy, Function.update_of_ne hi]
  simp only [runPattern, Cmd.run, measureAt, entangle, encodedState, Function.update_self,
    Function.update_of_ne hvu, hold, hlog, hnew, hlog', Pi.smul_apply, smul_eq_mul,
    applyAt_update]
  have hts := congrFun (teleStep_eq θ (s u) fun α => Φ (Function.update y j α)) (x v)
  rw [teleStep_apply, Pi.smul_apply, smul_eq_mul] at hts
  rw [← hts]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [cz, prodState, czSign_eq_ite]
  ring

/-- The output of the four-qubit `CNOT` pattern in coordinates. -/
theorem cnotPattern_out_apply (s₁ s₂ : Bool) (ψ : Fin 2 × Fin 2 → ℂ) (c o : Fin 2) :
    ((zPow s₁ ⊗ₖ (zPow s₁ * xPow s₂)) *ᵥ (MBQC.cnot *ᵥ ψ)) (c, o) =
      zsgn s₁ c * zsgn s₁ o * ψ (c, o + bitOf s₂ + c) := by
  cases s₁ <;> cases s₂ <;> fin_cases c <;> fin_cases o <;>
    simp [-mulVec_mulVec, mulVec, dotProduct, MBQC.cnot, zPow, xPow, pauliX, pauliZ, zsgn, bitOf,
      neg1, Fintype.sum_prod_type, kroneckerMap_apply, Fin.sum_univ_two]

/-- **The `CNOT` pattern on the register**: entangling the current vertex `t₀` of the target wire
with the next two vertices `m`, `o` and the current vertex of the control wire with `m`, and
measuring `t₀` and `m` in the `X` basis, maps the encoded state of `Φ` to the encoded state of
`(1/2) (-1)^{s₁ s₂} Z_c^{s₁} Z_t^{s₁} X_t^{s₂} CNOT Φ` (`cnotOut`) on the target wire advanced by
two, the measured vertices being left in their basis states. -/
theorem runPattern_cnot_step (pos : ι → ℕ) {c t : ι} (hct : c ≠ t) (ht : pos t + 2 ≤ K)
    (ang : ι × Fin (K + 1) → ℝ) (s : ι × Fin (K + 1) → Bool) (Φ : LState ι) :
    runPattern [Cmd.E (vtx K t (pos t)) (vtx K t (pos t + 1)),
        Cmd.E (vtx K t (pos t + 1)) (vtx K t (pos t + 2)),
        Cmd.E (vtx K c (pos c)) (vtx K t (pos t + 1)),
        Cmd.M (vtx K t (pos t)) 0 (s (vtx K t (pos t))),
        Cmd.M (vtx K t (pos t + 1)) 0 (s (vtx K t (pos t + 1)))] (encodedState K pos ang s Φ) =
      encodedState K (Function.update pos t (pos t + 2))
        (Function.update (Function.update ang (vtx K t (pos t)) 0) (vtx K t (pos t + 1)) 0) s
        (((1 / 2 : ℂ) * sgn (s (vtx K t (pos t)) && s (vtx K t (pos t + 1)))) •
          cnotOut (s (vtx K t (pos t))) (s (vtx K t (pos t + 1))) c t Φ) := by
  funext x
  set ut := vtx K t (pos t) with hut
  set m := vtx K t (pos t + 1) with hm
  set o := vtx K t (pos t + 2) with ho
  set uc := vtx K c (pos c) with huc
  have hne : ∀ {p q : ℕ}, p ≤ K → q ≤ K → p ≠ q → vtx K t p ≠ vtx K t q :=
    fun hp hq hpq h => hpq ((vtx_eq_vtx hp hq).1 h).2
  have hmu : m ≠ ut := hne (by omega) (by omega) (by omega)
  have hou : o ≠ ut := hne (by omega) (by omega) (by omega)
  have hom : o ≠ m := hne (by omega) (by omega) (by omega)
  have hcw : ∀ p, uc ≠ vtx K t p := fun p h => hct (congrArg Prod.fst h)
  have hcu : uc ≠ ut := hcw _
  have hcm : uc ≠ m := hcw _
  set y : ι → Fin 2 := fun i => x (vtx K i (pos i)) with hy
  set T : Finset (ι × Fin (K + 1)) := {ut, m, o} with hT
  set R := ∏ w ∈ Tᶜ, vfac pos ang s w (x w) with hR
  have hout : ∀ w ∉ T, w ≠ ut ∧ w ≠ m ∧ w ≠ o := by
    intro w hw
    simpa only [hT, Finset.mem_insert, Finset.mem_singleton, not_or] using hw
  have hprodT : ∀ f : ι × Fin (K + 1) → ℂ, ∏ w ∈ T, f w = f ut * f m * f o := by
    intro f
    rw [hT, Finset.prod_insert (by simp [hmu.symm, hou.symm]), Finset.prod_pair hom.symm, mul_assoc]
  have hf1 : ∀ z, vfac pos ang s ut z = 1 := fun z => by rw [hut, vfac_vtx (by omega)]; simp
  have hf2 : ∀ z, vfac pos ang s m z = plus z := fun z => by
    rw [hm, vfac_vtx (by omega)]; simp
  have hf3 : ∀ z, vfac pos ang s o z = plus z := fun z => by
    rw [ho, vfac_vtx (by omega)]; simp
  set pos' := Function.update pos t (pos t + 2) with hpos'
  set ang' := Function.update (Function.update ang ut 0) m 0 with hang'
  have hg1 : ∀ z, vfac pos' ang' s ut z = measVec 0 (s ut) z := fun z => by
    rw [vfac_vtx (K := K) (j := t) (p := pos t) (by omega), ← hut]
    simp [hpos', hang', Function.update_of_ne hmu.symm]
  have hg2 : ∀ z, vfac pos' ang' s m z = measVec 0 (s m) z := fun z => by
    rw [vfac_vtx (K := K) (j := t) (p := pos t + 1) (by omega), ← hm]
    simp [hpos', hang']
  have hg3 : ∀ z, vfac pos' ang' s o z = 1 := fun z => by
    rw [ho, vfac_vtx (by omega)]; simp [hpos']
  have hold : ∀ α β : Fin 2, ∏ w, vfac pos ang s w
      (Function.update (Function.update x m β) ut α w) = plus β * plus (x o) * R := by
    intro α β
    rw [prod_split_compl T (g := fun w => vfac pos ang s w (x w)) (fun w hw => by
      rw [Function.update_of_ne (hout w hw).1, Function.update_of_ne (hout w hw).2.1]), hprodT,
      Function.update_self, Function.update_of_ne hmu, Function.update_self,
      Function.update_of_ne hou, Function.update_of_ne hom, hf1, hf2, hf3, one_mul]
  have hnew : ∏ w, vfac pos' ang' s w (x w) =
      measVec 0 (s ut) (x ut) * measVec 0 (s m) (x m) * R := by
    rw [prod_split_compl T (g := fun w => vfac pos ang s w (x w))
      (fun w hw => vfac_update_of_ne ht (fun e he => by
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
        · simpa using (hout w hw).1
        · exact (hout w hw).2.1
        · exact (hout w hw).2.2)
        (by rw [hang', Function.update_of_ne (hout w hw).2.1,
          Function.update_of_ne (hout w hw).1]) _),
      hprodT, hg1, hg2, hg3, mul_one]
  have hlog : ∀ α β : Fin 2,
      (fun i => Function.update (Function.update x m β) ut α (vtx K i (pos i))) =
        Function.update y t α := by
    intro α β
    funext i
    by_cases hi : i = t
    · subst hi; simp [hut]
    · have h1 : vtx K i (pos i) ≠ ut := fun h => hi (congrArg Prod.fst h)
      have h2 : vtx K i (pos i) ≠ m := fun h => hi (congrArg Prod.fst h)
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne hi]
  have hlog' : (fun i => x (vtx K i (pos' i))) = Function.update y t (x o) := by
    funext i
    by_cases hi : i = t
    · subst hi; simp [hpos', ho]
    · simp [hy, hpos', Function.update_of_ne hi]
  simp only [runPattern, Cmd.run, measureAt, entangle, encodedState, Function.update_self,
    Function.update_of_ne hmu.symm, Function.update_of_ne hcu, Function.update_of_ne hcm,
    Function.update_of_ne hmu, Function.update_of_ne hou, Function.update_of_ne hom, hold, hlog,
    hnew, hlog', Pi.smul_apply, smul_eq_mul]
  set ψ : Fin 2 × Fin 2 → ℂ := fun p => Φ (Function.update (Function.update y c p.1) t p.2)
    with hψ
  have hyc : y c = x uc := rfl
  have hpat := congrFun (cnotPattern_eq (s ut) (s m) ψ) (y c, x o)
  rw [Pi.smul_apply, smul_eq_mul, cnotPattern_out_apply] at hpat
  have hψ' : ∀ a : Fin 2, ψ (y c, a) = Φ (Function.update y t a) := fun a => by
    simp [hψ, Function.update_eq_self]
  have hout' : cnotOut (s ut) (s m) c t Φ (Function.update y t (x o)) =
      zsgn (s ut) (y c) * zsgn (s ut) (x o) * ψ (y c, x o + bitOf (s m) + y c) := by
    rw [hψ', cnotOut, Function.update_self, Function.update_of_ne hct, Function.update_idem]
  rw [hout', ← hpat]
  simp only [cnotPattern, cnotPatternState, Finset.mul_sum, hψ', ← hyc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  ring

end Register

/-! ### Circuits of `mbqcGates` and their measurement patterns -/

/-- A gate of `MBQC.mbqcGates` (up to global phases): the gate `H R_z(θ)` of one measured qubit
of a wire on the qubit `j`, or the controlled-`NOT` of the four-qubit pattern. -/
inductive MGate (ι : Type*)
  | rot (j : ι) (θ : ℝ)
  | cnot (c t : ι)

/-- The classical control of an adaptive pattern: the Pauli frame `X^a Z^b` propagated so far
and the measurement angles already used. -/
structure Ctl (ι : Type*) (K : ℕ) where
  /-- The `X` part of the Pauli frame. -/
  a : ι → Bool
  /-- The `Z` part of the Pauli frame. -/
  b : ι → Bool
  /-- The angle at which each measured vertex was measured. -/
  ang : ι × Fin (K + 1) → ℝ

/-- The initial control: no byproduct. -/
def Ctl.init (ι : Type*) (K : ℕ) : Ctl ι K := ⟨fun _ => false, fun _ => false, fun _ => 0⟩

namespace MGate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-- A controlled-`NOT` acts on two distinct qubits. -/
def WF : MGate ι → Prop
  | rot _ _ => True
  | cnot c t => c ≠ t

/-- The unitary of a gate, as in `MBQC.mbqcGates`. -/
noncomputable def toMatrix : MGate ι → Matrix (ι → F2) (ι → F2) ℂ
  | rot j θ => Qubit.onSite j (toF2 (hadamard * rz θ))
  | cnot c t => Clifford.cnot c t

/-- The number of qubits measured by the pattern of a gate. -/
def nMeas : MGate ι → ℕ
  | rot _ _ => 1
  | cnot _ _ => 2

/-- The depths of the wires after the gate: one more on the wire of a rotation, two more on the
target wire of a `CNOT`. -/
def advance : MGate ι → (ι → ℕ) → ι → ℕ
  | rot j _, pos => Function.update pos j (pos j + 1)
  | cnot _ t, pos => Function.update pos t (pos t + 2)

/-- The edges of the graph contributed by a gate: the next edge of the wire of a rotation; the
next two edges of the target wire and the edge from the control to the middle vertex of the
target for a `CNOT`. They depend on the depths only, not on any measurement outcome. -/
def edges (K : ℕ) : MGate ι → (ι → ℕ) → List ((ι × Fin (K + 1)) × (ι × Fin (K + 1)))
  | rot j _, pos => [(vtx K j (pos j), vtx K j (pos j + 1))]
  | cnot c t, pos => [(vtx K t (pos t), vtx K t (pos t + 1)),
      (vtx K t (pos t + 1), vtx K t (pos t + 2)), (vtx K c (pos c), vtx K t (pos t + 1))]

/-- The measurements of a gate, with the outcomes `s`: a rotation measures the current vertex of
its wire at the angle `(-1)^{a_j} θ` adapted to the frame; a `CNOT` measures the current and the
middle vertex of the target wire in the `X` basis. -/
def meas (K : ℕ) (s : ι × Fin (K + 1) → Bool) :
    MGate ι → (ι → ℕ) → Ctl ι K → List (Cmd (ι × Fin (K + 1)))
  | rot j θ, pos, ctl => [Cmd.M (vtx K j (pos j)) (sgn (ctl.a j) * θ) (s (vtx K j (pos j)))]
  | cnot _ t, pos, _ => [Cmd.M (vtx K t (pos t)) 0 (s (vtx K t (pos t))),
      Cmd.M (vtx K t (pos t + 1)) 0 (s (vtx K t (pos t + 1)))]

/-- The update of the classical control by a gate: the propagation of the Pauli frame through the
gate, composed with the byproduct of its pattern, and the angles used. -/
def ctlStep (K : ℕ) (s : ι × Fin (K + 1) → Bool) :
    MGate ι → (ι → ℕ) → Ctl ι K → Ctl ι K
  | rot j θ, pos, ctl =>
      ⟨Function.update ctl.a j (xor (s (vtx K j (pos j))) (ctl.b j)),
        Function.update ctl.b j (ctl.a j),
        Function.update ctl.ang (vtx K j (pos j)) (sgn (ctl.a j) * θ)⟩
  | cnot c t, pos, ctl =>
      ⟨cnotFrameA (s (vtx K t (pos t + 1))) c t ctl.a,
        cnotFrameB (s (vtx K t (pos t))) c t ctl.b,
        Function.update (Function.update ctl.ang (vtx K t (pos t)) 0) (vtx K t (pos t + 1)) 0⟩

omit [Fintype ι] in
theorem advance_le (g : MGate ι) (pos : ι → ℕ) (i : ι) : g.advance pos i ≤ pos i + 2 := by
  cases g with
  | rot j _ =>
    by_cases hi : i = j
    · subst hi; simp [advance]
    · simp [advance, Function.update_of_ne hi]
  | cnot _ t =>
    by_cases hi : i = t
    · subst hi; simp [advance]
    · simp [advance, Function.update_of_ne hi]

omit [Fintype ι] in
theorem le_advance (g : MGate ι) (pos : ι → ℕ) (i : ι) : pos i ≤ g.advance pos i := by
  cases g with
  | rot j _ =>
    by_cases hi : i = j
    · subst hi; simp [advance]
    · simp [advance, Function.update_of_ne hi]
  | cnot _ t =>
    by_cases hi : i = t
    · subst hi; simp [advance]
    · simp [advance, Function.update_of_ne hi]

private theorem norm_sgn (b : Bool) : ‖((sgn b : ℝ) : ℂ)‖ = 1 := by
  cases b <;> simp [sgn]

/-- **One gate of the circuit as a pattern on the register.** Entangling and measuring the
vertices of a gate, at the angles adapted to the Pauli frame `X^a Z^b` of the classical control,
maps the encoded state of `κ X^a Z^b χ` to the encoded state of `κ' X^{a'} Z^{b'} U χ`, with `U`
the unitary of the gate, `(a', b')` the updated frame and `κ' = κ 2^{-m/2} c` for the `m`
measurements of the gate and a phase `c`. -/
theorem runPattern_gate (s : ι × Fin (K + 1) → Bool) (g : MGate ι) (hg : g.WF)
    (pos : ι → ℕ) (hpos : ∀ i, pos i + 2 ≤ K) (ctl : Ctl ι K) (χ : LState ι) (κ : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      runPattern ((g.edges K pos).map (fun e => Cmd.E e.1 e.2) ++ g.meas K s pos ctl)
          (encodedState K pos ctl.ang s (κ • pauliFrame ctl.a ctl.b χ)) =
        encodedState K (g.advance pos) (g.ctlStep K s pos ctl).ang s
          ((κ * s2 ^ g.nMeas * c) • pauliFrame (g.ctlStep K s pos ctl).a
            (g.ctlStep K s pos ctl).b (g.toMatrix *ᵥ χ)) := by
  cases g with
  | rot j θ =>
    obtain ⟨c, hc, h⟩ := step_byproduct θ (s (vtx K j (pos j))) (ctl.a j) (ctl.b j) 1
    simp only [Matrix.mul_one] at h
    refine ⟨c, hc, ?_⟩
    change runPattern [Cmd.E (vtx K j (pos j)) (vtx K j (pos j + 1)),
      Cmd.M (vtx K j (pos j)) (sgn (ctl.a j) * θ) (s (vtx K j (pos j)))] _ = _
    rw [runPattern_rot_step pos j (by linarith [hpos j]), applyAt_smul, applyAt_pauliFrame h,
      toMatrix, smul_smul, smul_smul]
    erw [onSite_toF2_mulVec]
    congr 2
    simp only [nMeas, pow_one]
    ring
  | cnot c t =>
    refine ⟨((sgn (s (vtx K t (pos t)) && s (vtx K t (pos t + 1))) : ℝ) : ℂ) *
      zsgn (s (vtx K t (pos t))) (bitOf (ctl.a t) + bitOf (s (vtx K t (pos t + 1)))), ?_, ?_⟩
    · rw [norm_mul, norm_sgn, zsgn, norm_neg1, one_mul]
    change runPattern [Cmd.E (vtx K t (pos t)) (vtx K t (pos t + 1)),
      Cmd.E (vtx K t (pos t + 1)) (vtx K t (pos t + 2)),
      Cmd.E (vtx K c (pos c)) (vtx K t (pos t + 1)),
      Cmd.M (vtx K t (pos t)) 0 (s (vtx K t (pos t))),
      Cmd.M (vtx K t (pos t + 1)) 0 (s (vtx K t (pos t + 1)))] _ = _
    rw [runPattern_cnot_step pos hg (hpos t), cnotOut_smul, cnotOut_pauliFrame hg, toMatrix,
      smul_smul, smul_smul]
    erw [cnot_mulVec hg]
    congr 2
    simp only [nMeas, pow_two, s2_mul_s2]
    ring

end MGate

section Circuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

/-- The unitary of a circuit, the head gate applied first. -/
noncomputable def circOp : List (MGate ι) → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | g :: C => circOp C * g.toMatrix

/-- The number of measured qubits of the pattern of a circuit. -/
def circNMeas : List (MGate ι) → ℕ
  | [] => 0
  | g :: C => g.nMeas + circNMeas C

/-- The depths of the wires after a circuit. -/
def finalPos : List (MGate ι) → (ι → ℕ) → ι → ℕ
  | [], pos => pos
  | g :: C, pos => finalPos C (g.advance pos)

/-- **The graph of a circuit**: the edges contributed by its gates, one after the other. They do
not depend on the measurement outcomes. -/
def circEdges (K : ℕ) : List (MGate ι) → (ι → ℕ) →
    List ((ι × Fin (K + 1)) × (ι × Fin (K + 1)))
  | [], _ => []
  | g :: C, pos => g.edges K pos ++ circEdges K C (g.advance pos)

/-- **The adaptive measurements of a circuit**, with the outcomes `s`: the measurements of its
gates, each at the angle adapted to the Pauli frame propagated through the earlier ones. -/
def circMeas (K : ℕ) (s : ι × Fin (K + 1) → Bool) :
    List (MGate ι) → (ι → ℕ) → Ctl ι K → List (Cmd (ι × Fin (K + 1)))
  | [], _, _ => []
  | g :: C, pos, ctl =>
      g.meas K s pos ctl ++ circMeas K s C (g.advance pos) (g.ctlStep K s pos ctl)

/-- The classical control after a circuit: the final Pauli frame (the byproduct, a function of
the outcomes) and the angles used. -/
def finalCtl (K : ℕ) (s : ι × Fin (K + 1) → Bool) :
    List (MGate ι) → (ι → ℕ) → Ctl ι K → Ctl ι K
  | [], _, ctl => ctl
  | g :: C, pos, ctl => finalCtl K s C (g.advance pos) (g.ctlStep K s pos ctl)

/-- The pattern run gate by gate: entangle and measure the first gate, then the next one. -/
def circSeq (K : ℕ) (s : ι × Fin (K + 1) → Bool) :
    List (MGate ι) → (ι → ℕ) → Ctl ι K → List (Cmd (ι × Fin (K + 1)))
  | [], _, _ => []
  | g :: C, pos, ctl => ((g.edges K pos).map (fun e => Cmd.E e.1 e.2) ++ g.meas K s pos ctl) ++
      circSeq K s C (g.advance pos) (g.ctlStep K s pos ctl)

/-- **The gate-by-gate pattern implements the circuit.** Running the patterns of the gates one
after the other on the encoded state of `κ X^a Z^b χ` gives the encoded state of
`κ 2^{-m/2} c X^{a'} Z^{b'} U χ`, with `U` the unitary of the circuit, `m` its number of measured
qubits, `c` a phase and `X^{a'} Z^{b'}` the final Pauli frame. -/
theorem runPattern_circSeq (s : ι × Fin (K + 1) → Bool) :
    ∀ (C : List (MGate ι)) (pos : ι → ℕ) (ctl : Ctl ι K) (χ : LState ι) (κ : ℂ),
      (∀ g ∈ C, g.WF) → (∀ i, pos i + 2 * C.length ≤ K) →
      ∃ c : ℂ, ‖c‖ = 1 ∧
        runPattern (circSeq K s C pos ctl)
            (encodedState K pos ctl.ang s (κ • pauliFrame ctl.a ctl.b χ)) =
          encodedState K (finalPos C pos) (finalCtl K s C pos ctl).ang s
            ((κ * s2 ^ circNMeas C * c) • pauliFrame (finalCtl K s C pos ctl).a
              (finalCtl K s C pos ctl).b (circOp C *ᵥ χ))
  | [], pos, ctl, χ, κ, _, _ => ⟨1, by simp, by
      simp only [circSeq, runPattern, finalPos, finalCtl, circNMeas, circOp, pow_zero, mul_one]
      erw [Matrix.one_mulVec]⟩
  | g :: C, pos, ctl, χ, κ, hC, hpos => by
    obtain ⟨c₁, hc₁, h₁⟩ := MGate.runPattern_gate s g (hC g (by simp)) pos
      (fun i => by have := hpos i; simp only [List.length_cons] at this; omega) ctl χ κ
    obtain ⟨c₂, hc₂, h₂⟩ := runPattern_circSeq s C (g.advance pos) (g.ctlStep K s pos ctl)
      (g.toMatrix *ᵥ χ) (κ * s2 ^ g.nMeas * c₁) (fun g' hg' => hC g' (by simp [hg']))
      (fun i => by
        have := hpos i
        have := g.advance_le pos i
        simp only [List.length_cons] at *
        omega)
    refine ⟨c₁ * c₂, by rw [norm_mul, hc₁, hc₂, one_mul], ?_⟩
    rw [circSeq, runPattern_append, h₁, h₂]
    simp only [finalPos, finalCtl, circNMeas, circOp, pow_add]
    erw [mulVec_mulVec]
    congr 2
    ring

/-! ### One graph state, then all the measurements -/

/-- The vertex `v` lies on some wire `i` at a depth between `pos i` and `K`. -/
def Late (K : ℕ) (pos : ι → ℕ) (v : ι × Fin (K + 1)) : Prop :=
  ∃ i q, v = vtx K i q ∧ pos i ≤ q ∧ q ≤ K

omit [Fintype ι] [DecidableEq ι] in
theorem Late.mono {pos pos' : ι → ℕ} (h : ∀ i, pos i ≤ pos' i) {v : ι × Fin (K + 1)}
    (hv : Late K pos' v) : Late K pos v := by
  obtain ⟨i, q, rfl, h1, h2⟩ := hv
  exact ⟨i, q, rfl, (h i).trans h1, h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem vtx_ne_of_late {pos : ι → ℕ} {j : ι} {p : ℕ} (hp : p ≤ K) (hpj : p < pos j)
    {v : ι × Fin (K + 1)} (hv : Late K pos v) : vtx K j p ≠ v := by
  obtain ⟨i, q, rfl, h1, h2⟩ := hv
  intro h
  obtain ⟨rfl, rfl⟩ := (vtx_eq_vtx hp h2).1 h
  omega

omit [Fintype ι] in
/-- The edges of a circuit join vertices at or after the current depths. -/
theorem circEdges_late : ∀ (C : List (MGate ι)) (pos : ι → ℕ),
    (∀ i, pos i + 2 * C.length ≤ K) → ∀ e ∈ circEdges K C pos, Late K pos e.1 ∧ Late K pos e.2
  | [], _, _, e, he => by simp [circEdges] at he
  | g :: C, pos, hpos, e, he => by
    have hp : ∀ i, pos i + 2 ≤ K := fun i => by
      have := hpos i; simp only [List.length_cons] at this; omega
    rw [circEdges, List.mem_append] at he
    rcases he with he | he
    · cases g with
      | rot j θ =>
        simp only [MGate.edges, List.mem_singleton] at he
        subst he
        exact ⟨⟨j, pos j, rfl, le_rfl, by linarith [hp j]⟩,
          ⟨j, pos j + 1, rfl, by omega, by linarith [hp j]⟩⟩
      | cnot c t =>
        simp only [MGate.edges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨⟨t, pos t, rfl, le_rfl, by linarith [hp t]⟩,
            ⟨t, pos t + 1, rfl, by omega, by linarith [hp t]⟩⟩
        · exact ⟨⟨t, pos t + 1, rfl, by omega, by linarith [hp t]⟩,
            ⟨t, pos t + 2, rfl, by omega, hp t⟩⟩
        · exact ⟨⟨c, pos c, rfl, le_rfl, by linarith [hp c]⟩,
            ⟨t, pos t + 1, rfl, by omega, by linarith [hp t]⟩⟩
    · have h := circEdges_late C (g.advance pos) (fun i => by
        have := hpos i
        have := g.advance_le pos i
        simp only [List.length_cons] at *
        omega) e he
      exact ⟨h.1.mono (g.le_advance pos), h.2.mono (g.le_advance pos)⟩

omit [Fintype ι] in
/-- The vertices measured by a gate are not touched by the edges of the later gates. -/
theorem MGate.meas_disjoint (s : ι × Fin (K + 1) → Bool) (g : MGate ι) (pos : ι → ℕ)
    (hpos : ∀ i, pos i + 2 ≤ K) (ctl : Ctl ι K) :
    ∀ cmd ∈ g.meas K s pos ctl, ∀ a b : ι × Fin (K + 1), Late K (g.advance pos) a →
      Late K (g.advance pos) b → cmd.Disjoint (Cmd.E a b) := by
  intro cmd hcmd a b ha hb
  cases g with
  | rot j θ =>
    simp only [MGate.meas, List.mem_singleton] at hcmd
    subst hcmd
    have hj : pos j < MGate.advance (MGate.rot j θ) pos j := by simp [MGate.advance]
    exact ⟨vtx_ne_of_late (by linarith [hpos j]) hj ha,
      vtx_ne_of_late (by linarith [hpos j]) hj hb⟩
  | cnot c t =>
    simp only [MGate.meas, List.mem_cons, List.not_mem_nil, or_false] at hcmd
    have h0 : pos t < MGate.advance (MGate.cnot c t) pos t := by simp [MGate.advance]
    have h1 : pos t + 1 < MGate.advance (MGate.cnot c t) pos t := by simp [MGate.advance]
    rcases hcmd with rfl | rfl
    · exact ⟨vtx_ne_of_late (by linarith [hpos t]) h0 ha,
        vtx_ne_of_late (by linarith [hpos t]) h0 hb⟩
    · exact ⟨vtx_ne_of_late (by linarith [hpos t]) h1 ha,
        vtx_ne_of_late (by linarith [hpos t]) h1 hb⟩

/-- **Standardization: one graph state first, all the measurements afterwards** (Danos–Kashefi–
Panangaden). Running the patterns of the gates one after the other is the same as entangling all
the edges of the circuit first, which prepares one graph state, and measuring afterwards: the
vertices measured by a gate are never touched by the edges of the later gates. -/
theorem runPattern_circSeq_eq (s : ι × Fin (K + 1) → Bool) :
    ∀ (C : List (MGate ι)) (pos : ι → ℕ) (ctl : Ctl ι K) (Ψ : RegState (ι × Fin (K + 1))),
      (∀ i, pos i + 2 * C.length ≤ K) →
      runPattern (circSeq K s C pos ctl) Ψ =
        runPattern ((circEdges K C pos).map (fun e => Cmd.E e.1 e.2) ++ circMeas K s C pos ctl) Ψ
  | [], _, _, _, _ => by simp [circSeq, circEdges, circMeas]
  | g :: C, pos, ctl, Ψ, hpos => by
    have hp : ∀ i, pos i + 2 ≤ K := fun i => by
      have := hpos i; simp only [List.length_cons] at this; omega
    have hbud : ∀ i, g.advance pos i + 2 * C.length ≤ K := fun i => by
      have := hpos i
      have := g.advance_le pos i
      simp only [List.length_cons] at *
      omega
    rw [circSeq, runPattern_append, runPattern_circSeq_eq s C _ _ _ hbud, runPattern_compose]
    · simp [circEdges, circMeas, List.map_append, List.append_assoc]
    · intro cmd hcmd d hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      have hl := circEdges_late C (g.advance pos) hbud e he
      exact g.meas_disjoint s pos hp ctl cmd hcmd _ _ hl.1 hl.2

/-- The input state of the pattern: the logical input `φ` on the first vertex of each wire, and
`|+⟩` on every other vertex. -/
noncomputable def inputState (K : ℕ) (φ : LState ι) : RegState (ι × Fin (K + 1)) :=
  fun x => (∏ v : ι × Fin (K + 1), if (v.2 : ℕ) = 0 then 1 else plus (x v)) *
    φ (fun j => x (j, 0))

omit [DecidableEq ι] in
theorem inputState_eq (φ : LState ι) (ang : ι × Fin (K + 1) → ℝ) (s : ι × Fin (K + 1) → Bool) :
    inputState K φ = encodedState K 0 ang s φ := by
  funext x
  have hv : ∀ j : ι, vtx K j 0 = (j, 0) := fun j => Prod.ext rfl (Fin.ext (by simp [vtx]))
  simp only [inputState, encodedState, vfac, Pi.zero_apply, Nat.not_lt_zero, ite_false, hv]

/-- **The resource state is one graph state.** The entangling stage of the pattern of a circuit
multiplies the input state by the controlled-`Z` phases of the edges of the circuit's graph,
which do not depend on the measurement outcomes; with the input `|+⟩^{⊗ ι}` it is the graph state
of these edges on the two-dimensional array `ι × Fin (K + 1)`. -/
theorem runPattern_circEdges (C : List (MGate ι)) (pos : ι → ℕ)
    (Ψ : RegState (ι × Fin (K + 1))) (x : ι × Fin (K + 1) → Fin 2) :
    runPattern ((circEdges K C pos).map fun e => Cmd.E e.1 e.2) Ψ x =
      ((circEdges K C pos).map fun e => czSign (x e.1) (x e.2)).prod * Ψ x :=
  runPattern_entangle _ Ψ x

/-- **Every circuit of `mbqcGates` is one measurement pattern on one graph state**
(Raussendorf–Briegel; Raussendorf–Browne–Briegel; Danos–Kashefi–Panangaden). Let `C` be a circuit
of the gates `H R_z(θ)` on a qubit and `CNOT` on two distinct qubits of the register `ι`, and let
`K = 2 |C|`. On the two-dimensional array of qubits `ι × Fin (K + 1)` (one wire per logical
qubit), prepare the input `φ` on the first vertices and `|+⟩` elsewhere, entangle all the edges
`circEdges K C 0` (one graph state, independent of the outcomes), then measure the vertices of
`circMeas K s C 0`, each at the angle adapted to the Pauli frame propagated through the earlier
gates (through `H` and `R_z` by `MBQC.step_byproduct`, through the `CNOT` by
`MBQC.cnotOut_pauliFrame`). For **every** outcome assignment `s`, the final state is the encoded
state of `2^{-m/2} c X^a Z^b U_C φ`: the unitary `U_C = circOp C` of the circuit, up to the
Pauli byproduct `X^a Z^b` computed from the outcomes (`finalCtl`), a phase `c` and the amplitude
`2^{-m/2}` of the `m` measurements, carried by the last vertices `finalPos C 0` of the wires; the
measured vertices are left in the basis states of their measurements and the unused vertices in
`|+⟩`. -/
theorem runPattern_circuit (C : List (MGate ι)) (hC : ∀ g ∈ C, g.WF)
    (s : ι × Fin (2 * C.length + 1) → Bool) (φ : LState ι) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      runPattern ((circEdges (2 * C.length) C 0).map (fun e => Cmd.E e.1 e.2) ++
          circMeas (2 * C.length) s C 0 (Ctl.init ι _)) (inputState (2 * C.length) φ) =
        encodedState (2 * C.length) (finalPos C 0)
          (finalCtl (2 * C.length) s C 0 (Ctl.init ι _)).ang s
          ((s2 ^ circNMeas C * c) • pauliFrame (finalCtl (2 * C.length) s C 0 (Ctl.init ι _)).a
            (finalCtl (2 * C.length) s C 0 (Ctl.init ι _)).b (circOp C *ᵥ φ)) := by
  have hbud : ∀ i, (0 : ι → ℕ) i + 2 * C.length ≤ 2 * C.length := fun i => by simp
  obtain ⟨c, hc, h⟩ := runPattern_circSeq s C 0 (Ctl.init ι _) φ 1 hC hbud
  refine ⟨c, hc, ?_⟩
  rw [inputState_eq φ (Ctl.init ι _).ang s, ← runPattern_circSeq_eq s C 0 _ _ hbud]
  have h0 : φ = (1 : ℂ) • pauliFrame (Ctl.init ι (2 * C.length)).a
      (Ctl.init ι (2 * C.length)).b φ := by
    rw [one_smul]
    exact (pauliFrame_false φ).symm
  conv_lhs => rw [h0]
  rw [h, one_mul]

/-! ### Adaptivity: each angle depends only on the earlier outcomes -/

/-- The vertex of a measurement command (the first vertex of an entangling command). -/
def Cmd.target {V : Type*} : Cmd V → V
  | .E a _ => a
  | .M i _ _ => i

/-- The angle of a measurement command (`0` for an entangling command). -/
def Cmd.angle {V : Type*} : Cmd V → ℝ
  | .E _ _ => 0
  | .M _ θ _ => θ

/-- The outcome of a measurement command (`false` for an entangling command). -/
def Cmd.outcome {V : Type*} : Cmd V → Bool
  | .E _ _ => false
  | .M _ _ b => b

/-- The vertices measured by a gate, in order. -/
def MGate.measVerts (K : ℕ) : MGate ι → (ι → ℕ) → List (ι × Fin (K + 1))
  | .rot j _, pos => [vtx K j (pos j)]
  | .cnot _ t, pos => [vtx K t (pos t), vtx K t (pos t + 1)]

/-- The vertices measured by a circuit, in order. They do not depend on the outcomes. -/
def circMeasVerts (K : ℕ) : List (MGate ι) → (ι → ℕ) → List (ι × Fin (K + 1))
  | [], _ => []
  | g :: C, pos => g.measVerts K pos ++ circMeasVerts K C (g.advance pos)

omit [Fintype ι] in
/-- The measurements of a circuit act on the vertices `circMeasVerts`, with the outcomes `s`. -/
theorem circMeas_target_outcome (s : ι × Fin (K + 1) → Bool) :
    ∀ (C : List (MGate ι)) (pos : ι → ℕ) (ctl : Ctl ι K),
      (circMeas K s C pos ctl).map Cmd.target = circMeasVerts K C pos ∧
        (circMeas K s C pos ctl).map Cmd.outcome = (circMeasVerts K C pos).map s
  | [], _, _ => ⟨rfl, rfl⟩
  | g :: C, pos, ctl => by
    obtain ⟨h1, h2⟩ := circMeas_target_outcome s C (g.advance pos) (g.ctlStep K s pos ctl)
    cases g <;>
      simp [circMeas, circMeasVerts, MGate.meas, MGate.measVerts, Cmd.target, Cmd.outcome, h1, h2]

omit [Fintype ι] [DecidableEq ι] in
theorem MGate.length_measVerts (g : MGate ι) (pos : ι → ℕ) :
    (g.measVerts K pos).length = g.nMeas := by
  cases g <;> rfl

omit [Fintype ι] in
/-- **The measurements are adaptive**: the angle of the `i`-th measurement of the pattern depends
only on the outcomes of the first `i` measurements. -/
theorem circMeas_angle_take {s s' : ι × Fin (K + 1) → Bool} :
    ∀ (C : List (MGate ι)) (pos : ι → ℕ) (ctl : Ctl ι K) (i : ℕ),
      (∀ v ∈ (circMeasVerts K C pos).take i, s v = s' v) →
      ((circMeas K s C pos ctl).map Cmd.angle).take (i + 1) =
        ((circMeas K s' C pos ctl).map Cmd.angle).take (i + 1)
  | [], _, _, _, _ => rfl
  | g :: C, pos, ctl, i, h => by
    have hlen : ∀ s₀ : ι × Fin (K + 1) → Bool,
        ((g.meas K s₀ pos ctl).map Cmd.angle).length = g.nMeas := by
      intro s₀; cases g <;> rfl
    have hg : (g.meas K s pos ctl).map Cmd.angle = (g.meas K s' pos ctl).map Cmd.angle := by
      cases g <;> rfl
    simp only [circMeas, List.map_append, List.take_append, hlen, hg]
    congr 1
    by_cases hi : i < g.nMeas
    · rw [show i + 1 - g.nMeas = 0 by omega, List.take_zero, List.take_zero]
    · have hpre : ∀ v ∈ g.measVerts K pos, s v = s' v := by
        intro v hv
        refine h v ?_
        rw [circMeasVerts, List.take_append, List.take_of_length_le
          (by rw [g.length_measVerts]; omega)]
        exact List.mem_append_left _ hv
      have hctl : g.ctlStep K s pos ctl = g.ctlStep K s' pos ctl := by
        cases g with
        | rot j θ =>
          simp only [MGate.measVerts, List.mem_singleton, forall_eq] at hpre
          simp only [MGate.ctlStep, hpre]
        | cnot c t =>
          simp only [MGate.measVerts, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq] at hpre
          simp only [MGate.ctlStep, hpre.1, hpre.2]
      rw [hctl, show i + 1 - g.nMeas = i - g.nMeas + 1 by omega]
      refine circMeas_angle_take C _ _ _ fun v hv => h v ?_
      rw [circMeasVerts, List.take_append, List.take_of_length_le
        (by rw [g.length_measVerts]; omega), g.length_measVerts]
      exact List.mem_append_right _ hv

end Circuit

/-! ### Every unitary is one pattern on one graph state -/

section Universality

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem circOp_append : ∀ C D : List (MGate ι), circOp (C ++ D) = circOp D * circOp C
  | [], D => by simp [circOp]
  | g :: C, D => by
    rw [List.cons_append, circOp, circOp, circOp_append C D, Matrix.mul_assoc]

private theorem sum_F2'' {α : Type*} [AddCommMonoid α] (f : F2 → α) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem toF2_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : toF2 (A * B) = toF2 A * toF2 B := by
  ext a b
  simp only [toF2, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, sum_F2'']
  rfl

theorem toF2_one : toF2 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext a b
  rfl

theorem rz_neg_mul_rz (θ : ℝ) : rz (-θ) * rz θ = 1 := by
  have h : Complex.exp (θ * I) * Complex.exp (-(θ * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- The inverse of `H R_z(θ)` is a circuit of three such gates. -/
theorem circOp_rot_inv (j : ι) (θ : ℝ) :
    circOp [MGate.rot j 0, MGate.rot j (-θ), MGate.rot j 0] * (MGate.rot j θ).toMatrix = 1 := by
  simp only [circOp, MGate.toMatrix, Matrix.one_mul, Qubit.onSite_mul, ← toF2_mul, rz_zero,
    Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc hadamard hadamard, hadamard_mul_hadamard, Matrix.one_mul,
    ← Matrix.mul_assoc hadamard hadamard, hadamard_mul_hadamard, Matrix.one_mul, rz_neg_mul_rz,
    toF2_one, Qubit.onSite_one]

/-- The controlled-`NOT` is its own inverse. -/
theorem cnot_mul_cnot {c t : ι} (hct : c ≠ t) : Clifford.cnot c t * Clifford.cnot c t = 1 := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  erw [cnot_mulVec hct, cnot_mulVec hct]
  funext y
  simp only [cnotAct, Function.update_self, Function.update_of_ne hct, Function.update_idem]
  congr 1
  funext i
  by_cases hi : i = t
  · subst hi
    simp only [Function.update_self]
    generalize y i = u, y c = w
    revert u w
    decide
  · rw [Function.update_of_ne hi]

private theorem star_eq_of_mul_eq_one {U : Matrix.unitaryGroup (ι → F2) ℂ}
    {M : Matrix (ι → F2) (ι → F2) ℂ} (h : M * U.val = 1) : star U.val = M := by
  calc star U.val = (M * U.val) * star U.val := by rw [h, Matrix.one_mul]
    _ = M := by rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.property, Matrix.mul_one]

/-- **Every unitary is a circuit of `mbqcGates` up to a phase**: from
`MBQC.unitary_mem_closure_mbqcGates`, with the inverses of the generators written as circuits
(`(H R_z(θ))⁻¹ = (H R_z(0)) (H R_z(-θ)) (H R_z(0))`, `CNOT⁻¹ = CNOT`). -/
theorem exists_circuit (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    ∃ C : List (MGate ι), (∀ g ∈ C, g.WF) ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • circOp C := by
  induction unitary_mem_closure_mbqcGates U using Subgroup.closure_induction'' with
  | mem x hx =>
    rcases hx with (⟨μ, hμ, h⟩ | ⟨j, θ, h⟩) | ⟨c, t, hct, h⟩
    · exact ⟨[], by simp, μ, hμ, by rw [h]; simp [circOp]⟩
    · exact ⟨[MGate.rot j θ], by simp [MGate.WF], 1, by simp, by
        rw [h]; simp [circOp, MGate.toMatrix]⟩
    · exact ⟨[MGate.cnot c t], by simp [MGate.WF, hct], 1, by simp, by
        rw [h]; simp [circOp, MGate.toMatrix]⟩
  | inv_mem x hx =>
    rw [Matrix.UnitaryGroup.inv_val]
    rcases hx with (⟨μ, hμ, h⟩ | ⟨j, θ, h⟩) | ⟨c, t, hct, h⟩
    · refine ⟨[], by simp, star μ, by rw [norm_star, hμ], ?_⟩
      rw [h, star_smul, star_one]
      simp [circOp]
    · refine ⟨[MGate.rot j 0, MGate.rot j (-θ), MGate.rot j 0], by simp [MGate.WF], 1,
        by simp, ?_⟩
      rw [one_smul]
      exact star_eq_of_mul_eq_one (by rw [h]; exact circOp_rot_inv j θ)
    · refine ⟨[MGate.cnot c t], by simp [MGate.WF, hct], 1, by simp, ?_⟩
      rw [one_smul]
      refine star_eq_of_mul_eq_one ?_
      rw [h]
      simpa [circOp, MGate.toMatrix] using cnot_mul_cnot hct
  | one => exact ⟨[], by simp, 1, by simp, by simp [circOp]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, μ, hμ, hxC⟩ := hx
    obtain ⟨D, hD, ν, hν, hyD⟩ := hy
    refine ⟨D ++ C, fun g hg => ?_, μ * ν, by rw [norm_mul, hμ, hν, one_mul], ?_⟩
    · rcases List.mem_append.1 hg with hg | hg
      · exact hD g hg
      · exact hC g hg
    · rw [show ((x * y : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
        x.val * y.val from rfl, hxC, hyD, circOp_append, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]

/-- **Universality of measurement-based computation with one pattern on one graph state**
(Raussendorf–Briegel 2001; Raussendorf–Browne–Briegel 2003). For every unitary `U` of the
register `ι` there is a circuit `C` of `mbqcGates` such that, on the two-dimensional array
`ι × Fin (2 |C| + 1)`, preparing the input `φ` and `|+⟩` elsewhere, entangling the edges
`circEdges` of one graph (independent of the outcomes) and measuring the vertices
`circMeasVerts` at the adaptive angles of `circMeas` leaves, for every outcome assignment `s`, the
encoded state of `2^{-m/2} c X^a Z^b U φ`, with the Pauli byproduct `X^a Z^b` computed from the
outcomes and a phase `c`. -/
theorem exists_pattern_of_unitary (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    ∃ C : List (MGate ι), (∀ g ∈ C, g.WF) ∧
      ∀ (s : ι × Fin (2 * C.length + 1) → Bool) (φ : LState ι), ∃ c : ℂ, ‖c‖ = 1 ∧
        runPattern ((circEdges (2 * C.length) C 0).map (fun e => Cmd.E e.1 e.2) ++
            circMeas (2 * C.length) s C 0 (Ctl.init ι _)) (inputState (2 * C.length) φ) =
          encodedState (2 * C.length) (finalPos C 0)
            (finalCtl (2 * C.length) s C 0 (Ctl.init ι _)).ang s
            ((s2 ^ circNMeas C * c) •
              pauliFrame (finalCtl (2 * C.length) s C 0 (Ctl.init ι _)).a
                (finalCtl (2 * C.length) s C 0 (Ctl.init ι _)).b
                ((U : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ φ)) := by
  obtain ⟨C, hC, μ, hμ, hU⟩ := exists_circuit U
  refine ⟨C, hC, fun s φ => ?_⟩
  obtain ⟨c, hc, h⟩ := runPattern_circuit C hC s φ
  have hμ0 : μ ≠ 0 := fun h0 => by simp [h0] at hμ
  refine ⟨c * μ⁻¹, by rw [norm_mul, hc, norm_inv, hμ, inv_one, one_mul], ?_⟩
  have hop : circOp C *ᵥ φ = μ⁻¹ • ((U : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ φ) := by
    rw [hU]
    erw [Matrix.smul_mulVec]
    rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  rw [h]
  erw [hop, pauliFrame_smul]
  rw [smul_smul]
  congr 2
  ring

end Universality

end MBQC
