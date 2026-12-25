/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianExists
import FTQCLean.FT.Generic.KitHamiltonianPrep
import FTQCLean.FT.Generic.KitStabMagicHam
import FTQCLean.FT.Generic.KitStabPrep
import FTQCLean.FT.Noise.HamiltonianBathDynamics

/-!
# Theorem 15.5 for a stabilizer code with an input prepared by noisy gadgets

Gottesman, Theorem 15.5 with Sections 13.3-13.5 and 15.8.3. The program of a Clifford + `T` word is
preceded by the preparation of its qubits (`StabKit.prepSpec`), and the whole program is simulated
by the concatenation of a stabilizer code: the encoded state `|0…0⟩` is prepared by the gadgets of
the code, which are subject to the noise. The simulation starts in an arbitrary mixed state of the
physical qubits and the bath. The outcome distribution is within `ε` of the measurement
distribution of the word on `|0…0⟩` below the thresholds of `StabKit.threshold_hamiltonian_tower_*`.

For an outcome `o` let `U o` be a unitary operator that maps `|0…0⟩` to the input that the word maps
to `|o⟩`. The logical operator of `U o` is inserted in the evolution after the preparation. The
decoder of Lemma 15.7 does not depend on `U o`; on the good fault paths the decoded state with `U o`
gives the outcome `o`, and the decoded state without an operator is the superposition of those with
`U o`, with the amplitudes of the state of the word (`Kit.cutClose_levSeq`).

The theorems are proved for all coherent families of fault-path operators; Hamiltonian noise is an
instance. Independent coherent errors are another (`FTQCLean.FT.Generic.KitStabCoherent`).

## Main definitions

* `StabKit.prepSpec`: the program of a word after the preparation of its qubits.
* `StabKit.prepCut`: the number of physical locations of the preparation.
* `StabKit.PrepCohClose`: the outcome distributions of all coherent families of the simulation are
  close to a distribution.
* `StabKit.PrepClose`: the outcome distributions of all Hamiltonian models of the simulation, from
  all initial states, are close to a distribution.

## Main statements

* `StabKit.threshold_prep_cliffordT`, `StabKit.threshold_prep_gateSet`,
  `StabKit.threshold_prep_shared_cliffordT`, `StabKit.threshold_prep_shared_gateSet`: **the
  threshold theorems for all coherent families.**
* `StabKit.threshold_hamiltonian_prep_cliffordT`, `StabKit.threshold_hamiltonian_prep_gateSet`:
  **Theorem 15.5 with the preparation of the input by noisy gadgets**, for Clifford + `T` words and
  for circuits over a finite gate set.
* `StabKit.threshold_hamiltonian_prep_shared_cliffordT`,
  `StabKit.threshold_hamiltonian_prep_shared_gateSet`: the same with raw magic states that share
  registers.
* `StabKit.PrepClose.statDist_bathEvolution_le`: the bound of `StabKit.PrepClose` for any
  dynamics of the bath, whose Hamiltonian may be unbounded.


**The schedule** is that of the book. The circuit starts with the preparation of its qubits: Theorem
10.4 is for circuits that start with preparation locations, and in Section 15.8.3 the computation
starts with the state after the preparations, those of qubits that are used later included. The
time steps of the circuit are simulated one after another, with the gadgets of a time step
synchronized (Section 15.5.2). So the physical locations of the preparation come at earlier time
steps than the others. The locations are listed in the order of time, and the hypothesis on the
schedule in `StabKit.PrepClose` excludes only a time step that contains locations of both kinds.

The classical control is without noise and the records are kept, which is part of Definition 15.2
and of Definition 10.1.

**The idle qubits** have a wait location after every location of the program of the word
(`StabKit.magicSpec`, Definition 10.1), and the gadgets have a wait location on every idle physical
qubit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Sections 13.3-13.5, 15.1.1, 15.8.3, Definition 15.2, Theorems 15.1 and 15.5,
Lemmas 15.6 and 15.7.
-/

open Finset Matrix

namespace HilbertStrip.CMCircuit

variable {L L' U : Type} [DecidableEq U]

theorem idleOp_one [DecidableEq L] [DecidableEq L'] (φ : L' ≃ L × U) :
    idleOp φ (1 : Matrix L L ℂ) = 1 := by
  rw [idleOp, one_kronecker_one, submatrix_one_equiv]

theorem idleOp_isometry [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] [Finite U]
    (φ : L' ≃ L × U) {N : Matrix L L ℂ} (hN : Nᴴ * N = 1) : (idleOp φ N)ᴴ * idleOp φ N = 1 := by
  rw [idleOp_conjTranspose, idleOp_mul, hN, idleOp_one]

theorem idleOp_one_sub_sum [DecidableEq L] [DecidableEq L'] (φ : L' ≃ L × U) {O : Type} [Fintype O]
    (c : O → ℂ) (N : O → Matrix L L ℂ) :
    idleOp φ (1 - ∑ o, c o • N o) = 1 - ∑ o, c o • idleOp φ (N o) := by
  rw [← idleOp_one φ]
  ext x y
  simp only [idleOp, submatrix_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, sub_mul, sum_mul, mul_assoc]

end HilbertStrip.CMCircuit

namespace HilbertMB

/-- Consecutive groups of locations are separated by a time. -/
theorem exists_time_cut {n : ℕ} {time : Fin n → ℕ} {k T : ℕ}
    (h : ∀ i j : Fin n, i.val < k → k ≤ j.val → time i < time j) (hT : ∀ i, time i < T) :
    ∃ c ≤ T, ∀ i, time i < c ↔ i.val < k := by
  refine ⟨(univ.filter fun i : Fin n => i.val < k).sup fun i => time i + 1,
    Finset.sup_le fun i _ => hT i, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra h'
    refine absurd hi (not_lt.2 (Finset.sup_le fun j hj => ?_))
    exact h j i (mem_filter.1 hj).2 (not_lt.1 h')
  · exact Finset.le_sup (f := fun i => time i + 1) (mem_filter.2 ⟨mem_univ i, hi⟩)

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower NonMarkovianModel Compile DistillTower CDist HamNoise

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-! ### The program after the preparation of its qubits -/

/-- **The program of a word after the preparation of its qubits.** -/
noncomputable def prepSpec (gl : List (RGate κ)) (r : ℕ) : KSpec (alph True fun _ => ()) (κ → F2) :=
  initSpec (fun _ => ()) (magicSpec gl r)

/-- A register in `|0…0⟩` beside qubits in `|0⟩`. -/
theorem regInp_ket0 {Q : Type} [Fintype Q] [DecidableEq Q] (reg : κ → Q) :
    regInp reg ket0 = ket0 := by
  funext τ
  have h : ∀ q, (MemTower.clr reg τ) q = if ∃ i, reg i = q then 0 else τ q := fun _ => rfl
  change (if MemTower.clr reg τ = 0 then (if τ ∘ reg = 0 then (1 : ℂ) else 0) else 0) =
    if τ = 0 then 1 else 0
  by_cases hτ : τ = 0
  · subst hτ
    have h1 : MemTower.clr reg 0 = 0 := funext fun q => by
      rw [h]
      split_ifs <;> rfl
    exact (ite_eq_left h1).trans ((ite_eq_left rfl).trans (ite_eq_left rfl).symm)
  · rw [ite_eq_right hτ]
    split_ifs with h1 h2
    · refine absurd (funext fun q => ?_) hτ
      by_cases hq : ∃ i, reg i = q
      · obtain ⟨i, rfl⟩ := hq
        exact congrFun h2 i
      · have h3 := congrFun h1 q
        rwa [h, ite_eq_right hq] at h3
    · rfl
    · rfl

/-- The input of the program is the state `|0…0⟩` of all its qubits. -/
theorem magicSpec_input_eq (gl : List (RGate κ)) (r : ℕ) :
    (magicSpec gl r).circ.input = ket0 :=
  regInp_ket0 fun i => (Sum.inl (wordReg gl r i) : WQ gl r)

/-- A unitary matrix maps `|0…0⟩` to a given unit vector. -/
theorem exists_isometry_mulVec_ket0 {X : Type} [Fintype X] [DecidableEq X] {φ : (X → F2) → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) :
    ∃ U : Matrix (X → F2) (X → F2) ℂ, Uᴴ * U = 1 ∧ U *ᵥ ket0 = φ := by
  obtain ⟨U, hU, h⟩ := exists_unitary_column (0 : X → F2)
    (G := fun a => (of fun _ _ => φ a : Matrix Unit Unit ℂ)) (by
      ext x y
      rw [Matrix.sum_apply, one_apply_eq, ← hφ, dotProduct]
      exact sum_congr rfl fun a _ => by simp [Matrix.mul_apply])
  let f : (X → F2) ≃ (X → F2) × Unit := (Equiv.prodPUnit _).symm
  refine ⟨U.submatrix f f, ?_, funext fun a => ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
      (Unitary.mem_iff.1 hU).1, submatrix_one_equiv]
  · rw [mulVec, dotProduct, sum_eq_single 0 (fun b _ hb => by rw [ket0, ite_eq_right hb, mul_zero])
      (fun h => absurd (mem_univ _) h), ket0, ite_eq_left rfl, mul_one]
    exact h a () ()

/-- **The operators that map the prepared state to the inputs of the outcomes.** -/
theorem exists_magicIn_op (gl : List (RGate κ)) (r : ℕ) :
    ∃ U : (κ → F2) → Matrix ((magicSpec gl r).B → F2) ((magicSpec gl r).B → F2) ℂ,
      (∀ o, (U o)ᴴ * U o = 1) ∧ (∀ o, U o *ᵥ ket0 = magicIn gl r o) ∧
        (1 - ∑ o, wordVec gl o • U o) *ᵥ ket0 = 0 := by
  choose U hU h using fun o => exists_isometry_mulVec_ket0 (magicIn_norm gl r o)
  refine ⟨U, hU, h, ?_⟩
  rw [sub_mulVec, one_mulVec, sum_mulVec, sub_eq_zero]
  refine ((magicSpec_input_eq gl r).symm.trans (magicSpec_input gl r)).trans
    (sum_congr rfl fun o _ => ?_)
  exact ((smul_mulVec _ _ _).trans (congrArg _ (h o))).symm

/-- The fault paths of the program with the preparation that have no fault at the preparations and
the Pauli locations after them, and whose part in the program is good after every fault is spread
over the raw magic states in its register. -/
def prepGood (gl : List (RGate κ)) (r : ℕ) {V lam : Type} [DecidableEq V]
    (e : (magicSpec gl r).B ↪ V × lam) : Set (Finset (Fin ((prepSpec gl r).n + 2))) :=
  {Φ | Disjoint Φ (univ.filter fun i : Fin ((prepSpec gl r).n + 2) =>
      Fintype.card (WQ gl r) ≤ i.val ∧ i.val < 3 * Fintype.card (WQ gl r)) ∧
    KSpec.tail Φ ∈ {Φ' : Finset (Fin ((magicSpec gl r).n + 2)) | (univ.filter fun j => j ∈ Φ' ∨
      isInj ((magicSpec gl r).circ.prog.sh j) = true ∧ ∃ i ∈ Φ',
        isInj ((magicSpec gl r).circ.prog.sh i) = true ∧
          (e (magicWire gl r i)).1 = (e (magicWire gl r j)).1) ∈ magicGood gl r}}

/-- **The total amplitude of the other fault paths.** -/
theorem ampLE_prep (gl : List (RGate κ)) (r : ℕ) {k L : ℕ} {V : Type} [DecidableEq V]
    {e : (magicSpec gl r).B ↪ V × Lam k L} {m : ℕ}
    (he : (magicSpec gl r).Apart e isInj m) {q ω ω' : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (h0 : 0 ≤ ω')
    (h1 : ω' ≤ 1) (h : (1 + ω) ^ m ≤ 1 + ω' ^ m) :
    AmpLE.{w} (L := Fin ((prepSpec gl r).n + 2)) (prepGood gl r e)
      (fun j => if isInj ((prepSpec gl r).circ.prog.sh j) = true then ω else q)
      ((1 + q) ^ (2 * Fintype.card (WQ gl r) + ((magicSpec gl r).n + 2)) *
        (1 + malCost r ω') ^ gl.length - 1) := by
  classical
  have hN : Fintype.card (magicSpec gl r).B = Fintype.card (WQ gl r) := rfl
  let f : Fin ((magicSpec gl r).n + 2) ↪ Fin ((prepSpec gl r).n + 2) :=
    Function.Embedding.inr.trans (KSpec.locE (3 * Fintype.card (magicSpec gl r).B)
      (magicSpec gl r).n).symm.toEmbedding
  have hf : ∀ l, (f l).val = 3 * Fintype.card (WQ gl r) + l.val := fun l => rfl
  set X : Finset (Fin ((prepSpec gl r).n + 2)) := univ.filter fun i =>
    Fintype.card (WQ gl r) ≤ i.val ∧ i.val < 3 * Fintype.card (WQ gl r) with hX
  have hXc : #X ≤ 2 * Fintype.card (WQ gl r) := by
    have h2 : #X ≤ #(Finset.Ico (Fintype.card (WQ gl r)) (3 * Fintype.card (WQ gl r))) :=
      card_le_card_of_injOn Fin.val (fun i hi => mem_coe.2 (Finset.mem_Ico.2 (mem_filter.1 hi).2))
        fun i _ j _ h => Fin.ext h
    rw [Nat.card_Ico] at h2
    omega
  have hρ : ∀ l : Fin ((prepSpec gl r).n + 2),
      0 ≤ if isInj ((prepSpec gl r).circ.prog.sh l) = true then ω else q := fun l => by
    split_ifs <;> assumption
  have hb := (ampLE_towPlace.{w} gl r he hq hω h0 h1 h).extend f (X := X)
    (ρ' := fun j => if isInj ((prepSpec gl r).circ.prog.sh j) = true then ω else q)
    (fun x hx l hl => by
      have h2 := (mem_filter.1 hx).2.2
      rw [← hl, hf] at h2
      omega)
    hρ (fun l => congrArg (fun σ : SSh True => if isInj σ = true then ω else q)
      (sh_initSpec_inr (magicSpec gl r) l))
  intro E _ _ W hW
  refine (hb E W hW).trans (sub_le_sub_right ?_ 1)
  rw [add_sub_cancel, pow_add (1 + q) (2 * Fintype.card (WQ gl r)), mul_assoc]
  have h2 := malCost_nonneg r h0
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (prod_le_prod₀ (fun x _ => add_nonneg zero_le_one (hρ x)) fun x hx => ?_).trans
    ((prod_const (1 + q)).le.trans (pow_le_pow_right₀ (by linarith) hXc))
  · have h3 : isInj ((prepSpec gl r).circ.prog.sh x) = false := by
      have h4 := (mem_filter.1 hx).2.2
      rcases sh_initSpec_or (magicSpec gl r) h4 with h5 | h5 <;>
        exact (congrArg isInj h5).trans rfl
    exact (congrArg (fun b : Bool => 1 + if b = true then ω else q) h3).trans_le le_rfl

section Good

variable {gl : List (RGate κ)} {r : ℕ} {V lam : Type} [DecidableEq V]
  {e : (magicSpec gl r).B ↪ V × lam} {Φ : Finset (Fin ((prepSpec gl r).n + 2))}

theorem lt_or_le_of_mem_prepGood (hΦ : Φ ∈ prepGood gl r e) (i) (hi : i ∈ Φ) :
    i.val < Fintype.card (WQ gl r) ∨ 3 * Fintype.card (WQ gl r) ≤ i.val := by
  by_contra h
  rw [not_or, not_lt, not_le] at h
  exact disjoint_left.1 hΦ.1 hi (mem_filter.2 ⟨mem_univ i, h⟩)

/-- **The Pauli locations after the preparations do nothing** without faults. -/
theorem prepIdle (j : Fin (3 * Fintype.card (magicSpec gl r).B))
    (hj : 2 * Fintype.card (WQ gl r) ≤ j.val) (w) :
    (locSp (initQ (u := True) (fun _ : F2 => ()) (magicSpec gl r).B j).1 False
      (initQ (fun _ => ()) (magicSpec gl r).B j).2.2 w).map
        (liftA (initQ (fun _ => ()) (magicSpec gl r).B j).2.1).toLinearMap ≤
          (1 : Submodule ℂ (Matrix ((magicSpec gl r).B → F2) ((magicSpec gl r).B → F2) ℂ)) := by
  classical
  have key : ∀ (y : Σ σ : (alph True fun _ : F2 => ()).Sh,
      (Fin ((alph True fun _ : F2 => ()).ar σ) ↪ (magicSpec gl r).B) ×
        (alph True fun _ : F2 => ()).P σ) (b : (magicSpec gl r).B),
      y = ⟨SSh.pauli, unary b, ((0 : F2), (0 : F2))⟩ → ∀ w,
        (locSp y.1 False y.2.2 w).map (liftA y.2.1).toLinearMap ≤
          (1 : Submodule ℂ (Matrix ((magicSpec gl r).B → F2) ((magicSpec gl r).B → F2) ℂ)) := by
    rintro _ b rfl w
    exact locSp_pauli_le_one b w
  refine key _ _ (initQ_pauli fun h => ?_) w
  have h1 : j.val / Fintype.card (WQ gl r) = 1 := congrArg Fin.val h
  have h2 : 0 < Fintype.card (WQ gl r) := Fintype.card_pos
  have h3 := (Nat.le_div_iff_mul_le h2).2 hj
  omega

variable [Fintype V] [Fintype lam] [DecidableEq lam]

theorem lt_of_nxt_prep {c : ℕ} (hc : c < 3) (hc' : c ≠ 1) (v : V) (i)
    (hi : ((prepSpec gl r).place e).circ.nxt (c * Fintype.card (WQ gl r)) v = some i) :
    i.val < (c + 1) * Fintype.card (WQ gl r) := by
  exact (nxt_initSpec (rdL := fun _ => ()) hc hc' hi).1

/-- **On the good fault paths an operator that maps the prepared state to zero leaves no fault
run.** -/
theorem prep_eq_zero (hΦ : Φ ∈ prepGood gl r e)
    {U : Matrix ((magicSpec gl r).B → F2) ((magicSpec gl r).B → F2) ℂ} (hU : U *ᵥ ket0 = 0)
    {ξ : ((prepSpec gl r).place e).circ.Rec × (V → lam → F2) → ℂ}
    (hξ : ξ ∈ ((prepSpec gl r).place e).circ.cutSpan (idleOp (splitAt e F2) U)
      (2 * Fintype.card (WQ gl r)) Φ) : ξ = 0 :=
  KSpec.cutSpan_eq_zero (s := magicSpec gl r) (N := Fintype.card (WQ gl r))
    (Nat.le_mul_of_pos_left _ two_pos)
    (Nat.mul_le_mul_right _ (by omega)) (act_ops_initSpec_le (magicSpec gl r)) prepIdle
    (lt_or_le_of_mem_prepGood hΦ)
    (fun v i hi => by
      have h := lt_of_nxt_prep (c := 0) (by omega) (by omega) v i (by rwa [Nat.zero_mul])
      omega)
    (fun v i hi => lt_of_nxt_prep (c := 2) (by omega) (by omega) v i hi) hU hξ

/-- **On the good fault paths the runs with the operator of the outcome `o`** after the preparation
give the outcome `o`, if the raw magic states are apart from the other qubits. -/
theorem prep_good {m : ℕ} (he : (magicSpec gl r).Apart e isInj m) (hΦ : Φ ∈ prepGood gl r e)
    {o : κ → F2} {U : Matrix ((magicSpec gl r).B → F2) ((magicSpec gl r).B → F2) ℂ}
    (hU : U *ᵥ ket0 = magicIn gl r o)
    {ξ : ((prepSpec gl r).place e).circ.Rec × (V → lam → F2) → ℂ}
    (hξ : ξ ∈ ((prepSpec gl r).place e).circ.cutSpan (idleOp (splitAt e F2) U)
      (2 * Fintype.card (WQ gl r)) Φ) (p)
    (hp : ((prepSpec gl r).place e).circ.readR p ≠ o) : ξ p = 0 := by
  have h1 : ∀ i ∈ KSpec.tail Φ, isInj ((magicSpec gl r).circ.prog.sh i) = true := fun i hi =>
    isInj_of_mem_magicGood gl r hΦ.2 (mem_filter.2 ⟨mem_univ i, .inl hi⟩)
  exact KSpec.Apart.eq_zero_of_cutSpan (s := magicSpec gl r) (N := Fintype.card (WQ gl r))
    (Nat.le_mul_of_pos_left _ two_pos) (Nat.mul_le_mul_right _ (by omega))
    (act_ops_initSpec_le (magicSpec gl r)) prepIdle
    (lt_or_le_of_mem_prepGood hΦ)
    (fun v i hi => by
      have h := lt_of_nxt_prep (c := 0) (by omega) (by omega) v i (by rwa [Nat.zero_mul])
      omega)
    (fun v i hi => lt_of_nxt_prep (c := 2) (by omega) (by omega) v i hi) he
    (fun i => lt_card_of_isInj gl r)
    (fun i hi => ⟨_, blk_magicSpec gl r (lt_card_of_isInj gl r hi)⟩) (disjoint_blk_magicSpec gl r)
    h1 (magicIn_norm gl r o) hU
    (fun ξ hξ p hp =>
      magicSpec_good gl r o hΦ.2 ((reach_magicSpec gl r (e := e) h1) ▸ hξ) p hp) hξ p hp

end Good

/-! ### The simulation -/

/-- **The number of the physical locations of the preparation of the qubits** in the simulation of
the program by `L + 1` levels: those of the gadgets of the first Pauli location and of the
preparation of every qubit. -/
noncomputable def prepCut (hk : 0 < S.numLogical) (t : ℕ) (gl : List (RGate κ)) (r L : ℕ)
    {V : Type} [Fintype V] [DecidableEq V] (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L) : ℕ :=
  cutSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e) (2 * Fintype.card (WQ gl r))

/-- **The outcome distributions of the simulation from all initial states are within `ε` of `τ`**:
for every Hamiltonian model of Definition 15.2 on the data of the simulation of the program with the
preparation of its qubits, with terms integrable in time, a bath on any Hilbert space, coupling
terms of norm at most `η` and at most `m` of them at each location, in which the locations of the
preparation come at earlier time steps than the others (Section 15.5.2), and for every mixed state
of the physical qubits and the bath. The Hamiltonian of the bath of such a model is a bounded
operator at each time; `StabKit.PrepClose.statDist_bathEvolution_le` gives the bound for any
dynamics of the bath, as in Definition 15.2. -/
def PrepClose (hk : 0 < S.numLogical) (t : ℕ) (gl : List (RGate κ)) (r L : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L) (η : ℝ) (m : ℕ)
    (τ : (κ → F2) → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (b : (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ.Rec)
    (Mh : HamModel (kitData
      (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ b) H n),
    Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
    (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) →
    (∀ i j, i.val < prepCut hk t gl r L e → prepCut hk t gl r L e ≤ j.val →
      Mh.time i < Mh.time j) →
    ∀ {β : Type} (ρ : BathMixture (StateSp ((levSeq (towK hk t True) (L + 1)
      (towPlace (prepSpec gl r) L e)).B → TowLb S.numLogical 0) H) β),
      statDist (ρ.law fun h => outDistQ
        (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ.readR
          (Mh.evolution (blankI b H h))) τ ≤ ε

/-- **The coherent families of the simulation are within `ε` of `τ`**, from all initial states:
every family of fault-path operators of the simulation of the program with the preparation of its
qubits, with the rate `p`, that allows a logical operator after the preparation
(`Kit.ACircuit.CutClose`). -/
abbrev PrepCohClose (hk : 0 < S.numLogical) (t : ℕ) (gl : List (RGate κ)) (r L : ℕ) {V : Type}
    [Fintype V] [DecidableEq V] (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L) (p : ℝ)
    (τ : (κ → F2) → ℝ) (ε : ℝ) : Prop :=
  (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ.CutClose.{w}
    (prepCut hk t gl r L e) p τ ε

theorem two_mul_card_le (gl : List (RGate κ)) (r L : ℕ) {k : ℕ} {V : Type} [Fintype V]
    [DecidableEq V] (e : (magicSpec gl r).B ↪ V × Lam k L) :
    2 * Fintype.card (WQ gl r) ≤ (towPlace (prepSpec gl r) L e).n + 2 := by
  change _ ≤ 3 * Fintype.card (WQ gl r) + (magicSpec gl r).n + 2
  omega

/-- **From the coherent families to Hamiltonian noise.** -/
theorem PrepCohClose.prepClose {hk : 0 < S.numLogical} {gl : List (RGate κ)} {r L : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] {e : (magicSpec gl r).B ↪ V × Lam S.numLogical L} {η : ℝ} {m : ℕ}
    {τ : (κ → F2) → ℝ} {ε : ℝ} (h : PrepCohClose.{w} hk t gl r L e (m * η) τ ε) :
    PrepClose.{w} hk t gl r L e η m τ ε := by
  intro H _ _ _ n b Mh hM hη hm hT β ρ
  refine statDist_law_le_of_isRegular_of_time (blankI b H).toContinuousLinearMap
    (fun M hM ht' hη hm => ρ.statDist_law_le fun h₀ h2 => ?_) hM hη hm
  obtain ⟨c, hc, hcT⟩ := exists_time_cut (time := M.time) (k := prepCut hk t gl r L e)
    (T := M.steps) (fun i j hi hj => by
      rw [ht']
      exact hT i j hi hj) M.time_lt
  exact h.statDist_of_hamModel hM hcT hc
    (cutSeq_le _ _ (towPlace (prepSpec gl r) L e) (two_mul_card_le gl r L e)) hη hm h2

/-- **Theorem 15.5 with the preparation of the input by noisy gadgets, for a given rate `ω'`**: the
statement of `StabKit.threshold_prep_shared_cliffordT` for every rate `ω' ≤ 1 / 420` with
`(1 + ω) ^ a ≤ 1 + ω' ^ a`, `ω` the rate at the preparations of the raw magic states and `a` the
number of raw magic states in one register. -/
theorem exists_level_prep_of_apart (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hle : p ≤ towThreshold S t) {a : ℕ} {ω' : ℝ}
    (h0 : 0 ≤ ω') (h1 : 210 * ω' ≤ 1 / 2)
    (ha : (1 + 9 * (6 * wL S t) * p) ^ a ≤ 1 + ω' ^ a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
        PrepCohClose.{w} hk t gl r L e p (wordLaw gl) ε := by
  obtain ⟨r, L₀, h⟩ := exists_rounds_levels hp0 h0 h1 gl.length
    (fun r => 2 * Fintype.card (WQ gl r) + ((magicSpec gl r).n + 2)) hε
  refine ⟨r, L₀, fun L hL V _ _ e he => ?_⟩
  obtain ⟨x, hx, hxe⟩ := h L hL
  have hA := ampLE_prep.{w} gl r he (q := p / 2 ^ (L + 1))
    (ω := 9 * (6 * wL S t) * p) (by positivity) (by positivity) h0
    (by linarith) ha
  rw [hxe] at hA
  obtain ⟨U, hU, hU', hU0⟩ := exists_magicIn_op gl r
  have hf := fun {c : ℕ} (hc : c < 3) (hc' : c ≠ 1) =>
    firstIn_initSpec (rdL := fun _ : F2 => ()) (s := magicSpec gl r) (e := e) hc hc'
  have h4 := cutClose_levSeq.{w} (s := towPlace (prepSpec gl r) L e)
    (towK_isFTF hk hd True) (fun m σ _ => succ_le_ng_towK hk t True m σ) (towK_idle hk t True)
    (k := 2 * Fintype.card (WQ gl r)) (two_mul_card_le gl r L e)
    ((congrArg (ACircuit.FirstIn _ _) (Nat.zero_mul _)).mp (hf (c := 0) (by omega) (by omega)))
    (hf (c := 2) (by omega) (by omega))
    (fun E _ _ Wt hW => isLocallyBounded_tower_magic hk ht True (L + 1) _ hp0 hle Wt hW) hA
    (U := fun o => idleOp (splitAt e F2) (U o)) (fun o => ?_) (sum_norm_wordVec_sq gl)
    (fun Φ hΦ ξ hξ => ?_) (fun o Φ hΦ ξ hξ p hp => prep_good he hΦ (hU' o) hξ p hp)
  · rw [show (fun o => ‖wordVec gl o‖ ^ 2) = wordLaw gl from funext (norm_wordVec_sq gl)] at h4
    exact h4.of_statDist_le fun P hP => hP.trans hx
  · exact idleOp_isometry (splitAt e F2) (hU o)
  · refine prep_eq_zero hΦ hU0 ((congrArg (fun U' => ξ ∈
      (towPlace (prepSpec gl r) L e).circ.cutSpan U' (2 * Fintype.card (WQ gl r)) Φ) ?_).mp hξ)
    exact (idleOp_one_sub_sum (splitAt e F2) (wordVec gl) U).symm

/-- **The threshold theorem for coherent families and Clifford + `T` words with an input prepared by
noisy gadgets** (Gottesman, Theorem 15.5 with Lemma 15.7 and Sections 13.3-13.5 and 15.8.2). Let `S`
be a stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let
`0 ≤ p ≤ StabKit.towThreshold S t`. For every Clifford + `T` word and every `ε > 0` there is a
number of rounds of distillation such that, from some level of concatenation on, for every placement
of the qubits of the program at logical qubits of blocks of the highest level in which the raw magic
states are alone in their blocks, every coherent family of the simulation of the program with the
preparation of its qubits, with the rate `p`, gives an outcome distribution within `ε` of the
measurement distribution of the word applied to `|0…0⟩`, from every initial state. All gadgets are
subject to the noise, those of the preparation of the input, of the magic states and of the final
measurement included. -/
theorem threshold_prep_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hle : p ≤ towThreshold S t) (gl : List (RGate κ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        PrepCohClose.{w} hk t gl r L e p (wordLaw gl) ε := by
  obtain ⟨r, L₀, h⟩ := exists_level_prep_of_apart.{w} hk hd ht hp0 hle (a := 1) (by positivity)
    (magicRate_tower_le hk ht hp0 hle) (by rw [pow_one, pow_one]) gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => h L hL V e
    (he.apart fun i hi => ⟨_, blk_magicSpec gl r (lt_card_of_isInj gl r hi)⟩)⟩

/-- **The threshold theorem for coherent families and Clifford + `T` words with an input prepared by
noisy gadgets and raw magic states that share registers**: the statement of
`StabKit.threshold_prep_cliffordT` for the placements and the threshold of
`StabKit.threshold_hamiltonian_tower_shared_cliffordT`, with at most `a` raw magic states in one
block. -/
theorem threshold_prep_shared_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) {a : ℕ} (hle : p ≤ shareThreshold S t a)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
        PrepCohClose.{w} hk t gl r L e p (wordLaw gl) ε :=
  exists_level_prep_of_apart.{w} hk hd ht hp0 (hle.trans (min_le_left _ _)) (by norm_num)
    (by norm_num) (shareRate_le hp0 hle) gl hε

/-- **The threshold theorem for coherent families and circuits over a finite gate set with an input
prepared by noisy gadgets** (Gottesman, Theorem 15.5 with Sections 13.3-13.5, 15.1.1, 15.8.2 and
Theorem 15.1): under the hypotheses of `StabKit.threshold_prep_cliffordT`, for every finite family
of unitary gates, every circuit `c` of gates of the family and every `ε > 0` there are a word over
`H`, `T`, `T†` and `CNOT`, a number of rounds and a number of levels from which on the outcome
distribution of the simulation of the program of the word, with the preparation of its qubits, is
within `ε` of the measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hle : p ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        PrepCohClose.{w} hk t gl r L e p (gateSetLaw U c) ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_prep_cliffordT.{w} hk hd ht hp0 hle gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).of_statDist_le hgl⟩

/-- **The threshold theorem for coherent families and circuits over a finite gate set with an input
prepared by noisy gadgets and raw magic states that share registers**: the statement of
`StabKit.threshold_prep_gateSet` for the placements and the threshold of
`StabKit.threshold_prep_shared_cliffordT`. -/
theorem threshold_prep_shared_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) {a : ℕ} (hle : p ≤ shareThreshold S t a)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
        PrepCohClose.{w} hk t gl r L e p (gateSetLaw U c) ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_prep_shared_cliffordT.{w} hk hd ht hp0 hle gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).of_statDist_le hgl⟩

/-! ### Hamiltonian noise -/

/-- **The threshold theorem for Hamiltonian noise and Clifford + `T` words with an input prepared by
noisy gadgets** (Gottesman, Theorem 15.5 with Sections 13.3-13.5). Let `S` be a stabilizer code with
a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let `m η ≤ StabKit.towThreshold S t`.
For every Clifford + `T` word and every `ε > 0` there is a number of rounds of distillation such
that, from some level of concatenation on, for every placement of the qubits of the program at
logical qubits of blocks of the highest level in which the raw magic states are alone in their
blocks, the outcome distribution of the simulation of the program with the preparation of its qubits
is within `ε` of the measurement distribution of the word applied to `|0…0⟩`, for every Hamiltonian
model and every mixed initial state of the physical qubits and the bath as in
`StabKit.PrepClose`. All gadgets are subject to the noise, those of the preparation of
the input, of the magic states and of the final measurement included. -/
theorem threshold_hamiltonian_prep_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ towThreshold S t)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        PrepClose.{w} hk t gl r L e η m (wordLaw gl) ε := by
  obtain ⟨r, L₀, h⟩ := threshold_prep_cliffordT.{w} hk hd ht (by positivity) hle gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => (h L hL V e he).prepClose⟩

/-- **The threshold theorem for Hamiltonian noise and Clifford + `T` words with an input prepared by
noisy gadgets and raw magic states that share registers** (Gottesman, Theorem 15.5 with Sections
13.3-13.5): the statement of `StabKit.threshold_hamiltonian_prep_cliffordT` for the placements and
the threshold of `StabKit.threshold_hamiltonian_tower_shared_cliffordT`, with at most `a` raw magic
states in one block. -/
theorem threshold_hamiltonian_prep_shared_cliffordT (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m a : ℕ}
    (hle : m * η ≤ shareThreshold S t a) (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
        PrepClose.{w} hk t gl r L e η m (wordLaw gl) ε := by
  obtain ⟨r, L₀, h⟩ := threshold_prep_shared_cliffordT.{w} hk hd ht (by positivity) hle gl hε
  exact ⟨r, L₀, fun L hL V _ _ e he => (h L hL V e he).prepClose⟩

/-- **The threshold theorem for Hamiltonian noise and circuits over a finite gate set with an input
prepared by noisy gadgets** (Gottesman, Theorem 15.5 with Sections 13.3-13.5, 15.1.1 and
Theorem 15.1): under the hypotheses of `StabKit.threshold_hamiltonian_prep_cliffordT`, for every
finite family of unitary gates, every circuit `c` of gates of the family and every `ε > 0` there are
a word over `H`, `T`, `T†` and `CNOT`, a number of rounds and a number of levels from which on the
outcome distribution of the simulation of the program of the word, with the preparation of its
qubits, is within `ε` of the measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_hamiltonian_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        PrepClose.{w} hk t gl r L e η m (gateSetLaw U c) ε := by
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_gateSet.{w} hk hd ht (by positivity) hle U c hε
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).prepClose⟩

/-- **The threshold theorem for Hamiltonian noise and circuits over a finite gate set with an input
prepared by noisy gadgets and raw magic states that share registers** (Gottesman, Theorem 15.5 with
Sections 13.3-13.5, 15.1.1 and Theorem 15.1): the statement of
`StabKit.threshold_hamiltonian_prep_gateSet` for the placements and the threshold of
`StabKit.threshold_hamiltonian_prep_shared_cliffordT`. -/
theorem threshold_hamiltonian_prep_shared_gateSet (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m a : ℕ}
    (hle : m * η ≤ shareThreshold S t a)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Apart e isInj a →
        PrepClose.{w} hk t gl r L e η m (gateSetLaw U c) ε := by
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_shared_gateSet.{w} hk hd ht (by positivity) hle U c hε
  exact ⟨gl, r, L₀, fun L hL V _ _ e he => (h L hL V e he).prepClose⟩

/-! ### Any dynamics of the bath -/

/-- **Theorem 15.5 with an input prepared by noisy gadgets, for any dynamics of the bath**
(Definition 15.2): the bound of `StabKit.PrepClose` holds for every bath whose own evolution is
given by unitary operators `U s`, whatever its Hamiltonian, when the coupling terms have norm at
most `η`, at most `m` of them act at each location, they are integrable in the interaction picture
of the bath, and the locations of the preparation come at earlier time steps than the others; the
evolution is `HamNoise.HamModel.bathEvolution`. -/
theorem PrepClose.statDist_bathEvolution_le {hk : 0 < S.numLogical} {gl : List (RGate κ)}
    {r L : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {e : (magicSpec gl r).B ↪ V × Lam S.numLogical L} {η : ℝ} {m : ℕ} {τ : (κ → F2) → ℝ}
    {ε : ℝ} (h : PrepClose.{w} hk t gl r L e η m τ ε) (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (b : (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ.Rec)
    (M : HamModel (kitData
      (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ b) H n)
    {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular)
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m)
    (hT : ∀ i j, i.val < prepCut hk t gl r L e → prepCut hk t gl r L e ≤ j.val →
      M.time i < M.time j)
    {β : Type} (ρ : BathMixture (StateSp ((levSeq (towK hk t True) (L + 1)
      (towPlace (prepSpec gl r) L e)).B → TowLb S.numLogical 0) H) β) :
    statDist (ρ.law fun h₀ => outDistQ
      (levSeq (towK hk t True) (L + 1) (towPlace (prepSpec gl r) L e)).circ.readR
        (M.bathEvolution U (blankI b H h₀))) τ ≤ ε := by
  have h' := h H b (M.interactionPicture U) hM
    (fun a x hx => (HamNoise.HamModel.norm_interactionPicture_hSB hU a x).trans_le (hη a x hx))
    hm hT ρ
  have hE : ∀ v, ‖U M.steps v‖ = ‖v‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (hU _)
  refine le_of_eq_of_le (congrArg (statDist · τ) (congrArg ρ.law (funext fun h₀ => ?_))) h'
  rw [HamNoise.HamModel.bathEvolution, mul_apply_eq_comp]
  funext o
  unfold outDistQ
  refine sum_congr rfl fun p _ => ?_
  rw [matB_apply, sum_eq_single p (fun y _ hy => by rw [Matrix.one_apply_ne' hy, zero_smul])
    (by simp), Matrix.one_apply_eq, one_smul, hE]

end StabKit

end HilbertMB
