/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSStateVector
import FTQCLean.FT.Tower.CSSInputEncoded
import FTQCLean.FT.Tower.UnencodeSize

/-!
# Encoded stabilizer states prepared by a logical Clifford circuit and two encoding networks

In Gottesman's construction (`arXiv:1310.2984v3`, Section 6, lines 441–449) a gate is applied by
teleportation through an encoded ancilla, which for a gate outside the CSS gates is an encoded
stabilizer state that is not a CSS state; the ancilla is prepared by a logical circuit, simulated
fault-tolerantly and then decoded. This file gives such a logical circuit (the circuit is our
choice) and the state it prepares.

For binary codes `V, W ≤ F₂^R`, pivot bases `D` of `V` and `D₀` of `W`, and a set `I ⊆ D.piv` of
logical pivots, `encGateState D D₀ gs` prepares `|+⟩` on the pivots of `D` and `|0⟩` elsewhere,
applies a list `gs` of Hadamard, phase and controlled-NOT gates on logical pivots (`EncGate`), and
then runs the controlled-NOT network of `D` followed by that of `D₀`, each as in the CSS state
preparation `cssState`. The gates act on the logical register before the encoding, so the circuit
prepares `E σ E†` for the logical stabilizer state `σ = U |+…+⟩⟨+…+| U†` on `I`, with `U` the
logical circuit of the gates, and `E = netIso D₀ V I` the encoding isometry `CSSInput.encIso V I`
followed by the permutation `D₀.encX` of basis states that the second network performs
(`encGateState_prepares`). The proof follows the state vector: after the preparations it is a
function of the logical coordinates on the configurations supported on the pivots (`liftVec`),
the gates act on that function as on the logical register (`instrMat_op_mulVec_liftVec`), and the
networks turn it into a multiple of `E` applied to it; the scalar is fixed by the traces.

With a second network without pivots (`D₀` a pivot basis of the zero code) the encoding isometry
is `CSSInput.encIso V I` (`netIso_of_piv_eq_empty`), and without gates the circuit is the CSS
state preparation `cssState V` (`encGateState_nil`). The second network serves the encoded
states of CSS codes of distance larger than one: in `encIso V I` the logical `Z` of a logical
pivot `p` is the one-qubit operator `Z_p`, so `encIso V I` alone never encodes into such a code
(`FTQCLean/FT/Tower/CSSPairGateState.lean`).

## Main definitions

* `FTQCLean.Tower.EncGate`: a Hadamard, phase or controlled-NOT gate on logical pivots.
* `FTQCLean.Tower.EncGate.gateRho`: the logical stabilizer state of a list of gates.
* `FTQCLean.Tower.netIso`, `FTQCLean.Tower.netRho`: the encoding isometry of the two networks and
  the encoded state.
* `FTQCLean.Tower.encGateState`: the preparation of the encoded state.

## Main statements

* `FTQCLean.Tower.encGateState_prepares`: the circuit, with no correction, prepares
  `netRho D₀ V I (gateRho gs)`.
* `FTQCLean.Tower.encGateState_wellFormed`, `FTQCLean.Tower.encGateState_out_mem`,
  `FTQCLean.Tower.encGateState_not_isMeas`, `FTQCLean.Tower.card_encGateState_loc_le`,
  `FTQCLean.Tower.encGateState_isTowerPrep`: the circuit hypotheses of the tower.
* `FTQCLean.Tower.encGateState_mem_stateStab`: every `Z`-type input error propagates to a
  stabilizer of the prepared state.
* `FTQCLean.Tower.netIso_of_piv_eq_empty`, `FTQCLean.Tower.encGateState_nil`,
  `FTQCLean.Tower.netRho_gateRho_nil`: with one network and without gates, the circuit is
  `cssState V` and the state is the CSS state of `V`.
-/

open Matrix Finset FTQCLean.Semantics

namespace FTQCLean.Tower

open CSSBell

/-- **A Hadamard, a phase or a controlled-NOT gate on logical pivots.** -/
inductive EncGate (I : Type) where
  /-- The Hadamard gate on `p`. -/
  | H (p : I)
  /-- The phase gate on `p`. -/
  | S (p : I)
  /-- The controlled-NOT gate with control `c` and target `t`. -/
  | CX (c t : I) (h : c ≠ t)

namespace EncGate

variable {R : Type} [Fintype R] [DecidableEq R] {I : Finset R}

/-- A gate as an operation on the qubits `R`. -/
def op : EncGate I → Op R
  | H p => ⟨.H, oneQ (p : R)⟩
  | S p => ⟨.S, oneQ (p : R)⟩
  | CX c t _ => cnotOr (c : R) t

/-- A gate as a Clifford gate of the logical register `I`. -/
def toCliff : EncGate I → CliffordGate I
  | H p => .H p
  | S p => .S p
  | CX c t h => .CNOT c t h

omit [Fintype R] in
theorem kind_op (g : EncGate I) : ¬ g.op.kind.IsPrep ∧ ¬ g.op.kind.IsMeas := by
  cases g with
  | H p => exact ⟨id, id⟩
  | S p => exact ⟨id, id⟩
  | CX c t _ => exact kind_cnotOr _ _

/-- **The logical stabilizer state of a list of gates**: `U |+…+⟩⟨+…+| U†` on the logical
register `I`, with `U` the logical circuit of the gates (the first gate rightmost). -/
noncomputable def gateRho (gs : List (EncGate I)) : Matrix (I → F2) (I → F2) ℂ :=
  CliffordCircuit.toMatrix (gs.map toCliff) * CSSInput.cssRho ⊤ *
    (CliffordCircuit.toMatrix (gs.map toCliff))ᴴ

end EncGate

open EncGate

/-! ### The encoding isometry of two networks -/

section Iso

variable {R : Type} [Fintype R] [DecidableEq R] {V W : LinearCode F2 R}

/-- **The encoding isometry of two networks**: the encoding isometry `CSSInput.encIso V I` of the
logical pivots `I`, followed by the permutation `D₀.encX` of basis states performed by the
controlled-NOT network of the pivot basis `D₀`. The basis state `|a⟩` goes to the normalized
superposition of the words `u` with `D₀.encX u ∈ V` equal to `a` on `I`. -/
noncomputable def netIso (D₀ : PivotBasis W) (V : LinearCode F2 R) (I : Finset R) :
    Matrix (R → F2) (I → F2) ℂ :=
  Matrix.of fun u a => CSSInput.encIso V I (D₀.encX u) a

/-- **The encoded state of two networks** `E σ E†`, with `E = netIso D₀ V I`. -/
noncomputable def netRho (D₀ : PivotBasis W) (V : LinearCode F2 R) (I : Finset R)
    (σ : Matrix (I → F2) (I → F2) ℂ) : Matrix (R → F2) (R → F2) ℂ :=
  netIso D₀ V I * σ * (netIso D₀ V I)ᴴ

variable (D₀ : PivotBasis W) (V : LinearCode F2 R) (I : Finset R)

theorem netIso_mulVec (φ : (I → F2) → ℂ) :
    netIso D₀ V I *ᵥ φ = fun u => (CSSInput.encIso V I *ᵥ φ) (D₀.encX u) :=
  rfl

theorem netRho_apply (σ : Matrix (I → F2) (I → F2) ℂ) (u v : R → F2) :
    netRho D₀ V I σ u v = CSSInput.encRho V I σ (D₀.encX u) (D₀.encX v) := by
  simp only [netRho, CSSInput.encRho, Matrix.mul_apply, conjTranspose_apply, netIso, of_apply]

/-- **The encoding of two networks preserves the trace**: the second network permutes the basis
states. -/
theorem trace_netRho {D : PivotBasis V} (hI : I ⊆ D.piv)
    (σ : Matrix (I → F2) (I → F2) ℂ) : trace (netRho D₀ V I σ) = trace σ := by
  rw [← CSSInput.trace_encRho D hI σ]
  unfold trace
  simp only [diag_apply, netRho_apply]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (CSSStateVec.encX_encX D₀))
    fun u => CSSInput.encRho V I σ u u

/-- A pivot basis of the zero code has no pivots. -/
theorem piv_eq_empty_of_bot (D : PivotBasis (⊥ : LinearCode F2 R)) : D.piv = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h0 : D.vec p = 0 := (Submodule.mem_bot F2).1 (D.vec_mem p hp)
  have h1 := D.vec_piv p hp p hp
  rw [h0, ite_eq_left rfl] at h1
  exact zero_ne_one h1

/-- **A network without pivots does nothing.** -/
theorem encX_of_piv_eq_empty (h : D₀.piv = ∅) (u : R → F2) : D₀.encX u = u := by
  funext j
  simp [PivotBasis.encX, h]

/-- **With a second network without pivots the encoding isometry is `CSSInput.encIso V I`.** -/
theorem netIso_of_piv_eq_empty (h : D₀.piv = ∅) : netIso D₀ V I = CSSInput.encIso V I := by
  ext u a
  rw [netIso, of_apply, encX_of_piv_eq_empty D₀ h]

end Iso

variable {R : Type} [Fintype R] [DecidableEq R] {V W : LinearCode F2 R} {I : Finset R}

/-- **The operations of the preparation of an encoded stabilizer state**: preparations of `|+⟩`
on the pivots of `D` and `|0⟩` elsewhere, the gates `gs` on logical pivots, the controlled-NOT
network of `D` and that of `D₀`. -/
noncomputable def encOps (D : PivotBasis V) (D₀ : PivotBasis W) (gs : List (EncGate I)) :
    List (Op R) :=
  (univ : Finset R).toList.map (prepAt D.piv) ++
    (gs.map EncGate.op ++
      (net (blockPairs D (Function.Embedding.refl R)) ++
        net (blockPairs D₀ (Function.Embedding.refl R))))

/-- **The preparation of an encoded stabilizer state** (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 441–449; the circuit is our choice): the fragment of `encOps D D₀ gs`, with every
qubit as an output. It prepares `netRho D₀ V I (gateRho gs)` (`encGateState_prepares`). -/
noncomputable def encGateState (D : PivotBasis V) (D₀ : PivotBasis W) (gs : List (EncGate I)) :
    OutCirc Unit R where
  circ :=
    { Q := R
      frag := Frag.ofOps (encOps D D₀ gs)
      post := fun _ => () }
  out := Function.Embedding.refl _

/-- **With one network and without gates, the preparation is that of the CSS state**, for the
pivot basis chosen by `cssState` and the second network of the zero code. -/
theorem encGateState_nil (V : LinearCode F2 R) (I : Finset R) :
    encGateState (PivotBasis.nonempty V).some (PivotBasis.nonempty (⊥ : LinearCode F2 R)).some
      ([] : List (EncGate I)) = cssState V := by
  have h0 : net (blockPairs (PivotBasis.nonempty (⊥ : LinearCode F2 R)).some
      (Function.Embedding.refl R)) = [] := by
    simp [net, blockPairs, PivotBasis.pairs, piv_eq_empty_of_bot]
  unfold encGateState cssState encOps CSSGate.ops
  rw [h0, List.map_nil, List.nil_append, List.append_nil]

omit [Fintype R] in
/-- **With one network and without gates, the encoded state is the CSS state of the code.** -/
theorem netRho_gateRho_nil [Fintype R] (D₀ : PivotBasis W) (h : D₀.piv = ∅)
    (V : LinearCode F2 R) (I : Finset R) :
    netRho D₀ V I (gateRho ([] : List (EncGate I))) = CSSInput.cssRho V := by
  have e : netRho D₀ V I (gateRho ([] : List (EncGate I))) =
      CSSInput.encRho V I (gateRho ([] : List (EncGate I))) := by
    rw [netRho, netIso_of_piv_eq_empty D₀ V I h]
    rfl
  rw [e]
  simp only [gateRho, List.map_nil, CliffordCircuit.toMatrix, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]
  exact CSSInput.encRho_cssRho_top V I

theorem encOps_kind {D : PivotBasis V} {D₀ : PivotBasis W} {gs : List (EncGate I)} {o : Op R}
    (h : o ∈ gs.map EncGate.op ++
      (net (blockPairs D (Function.Embedding.refl R)) ++
        net (blockPairs D₀ (Function.Embedding.refl R)))) :
    ¬ o.kind.IsPrep ∧ ¬ o.kind.IsMeas := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
    exact g.kind_op
  · rcases List.mem_append.1 h with h | h
    · exact kind_net h
    · exact kind_net h

variable (D : PivotBasis V) (D₀ : PivotBasis W) (gs : List (EncGate I))

/-- The preparation of an encoded stabilizer state has no measurement. -/
theorem encGateState_op_not_isMeas :
    ∀ l, ¬ ((encGateState D D₀ gs).circ.frag.op l).kind.IsMeas := by
  intro l
  have hl : (encGateState D D₀ gs).circ.frag.op l ∈ encOps D D₀ gs := List.getElem_mem _
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    rw [← e]
    exact not_isMeas_prepAt _ _
  · exact (encOps_kind h).2

/-- **The preparation of an encoded stabilizer state is well formed**: every qubit is prepared
once, first, and never measured. -/
theorem encGateState_wellFormed : (encGateState D D₀ gs).circ.frag.WellFormed :=
  wellFormed_prep_append _ _ (nodup_toList _) (fun q => mem_toList.2 (mem_univ q)) _
    fun _ h => encOps_kind h

/-- **Every output qubit of the preparation of an encoded stabilizer state is acted on.** -/
theorem encGateState_out_mem :
    ∀ o, ∃ L, (encGateState D D₀ gs).out o ∈ ((encGateState D D₀ gs).circ.frag.op L).support :=
  exists_mem_support_prep_append _ _ (fun q => mem_toList.2 (mem_univ q)) _

/-- **The preparation of an encoded stabilizer state measures no output qubit.** -/
theorem encGateState_not_isMeas :
    ∀ o L, (encGateState D D₀ gs).out o ∈ ((encGateState D D₀ gs).circ.frag.op L).support →
      ¬ ((encGateState D D₀ gs).circ.frag.op L).kind.IsMeas :=
  fun _ L _ => encGateState_op_not_isMeas D D₀ gs L

theorem card_encGateState_q : Fintype.card (encGateState D D₀ gs).circ.Q = Fintype.card R :=
  Fintype.card_congr (Equiv.refl _)

/-- The controlled-NOT gates of the network go from the pivots to the other qubits. -/
theorem card_blockPairs_le :
    #(blockPairs D (Function.Embedding.refl R)) ≤ #D.piv * (Fintype.card R - #D.piv) := by
  have h : blockPairs D (Function.Embedding.refl R) ⊆ D.piv ×ˢ D.pivᶜ := by
    intro pr hpr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hpr
    have ha' := (Finset.mem_filter.1 ha).2
    exact Finset.mem_product.2 ⟨ha'.1, Finset.mem_compl.2 ha'.2.1⟩
  refine (card_le_card h).trans ?_
  rw [card_product, card_compl]

/-- **A network on `m` qubits has at most `(m² - m) / 2` controlled-NOT gates**: with `P`
pivots it has at most `P (m - P)`, and `2 P (m - P) ≤ m² - m`. -/
theorem two_mul_card_blockPairs_add_le :
    2 * #(blockPairs D (Function.Embedding.refl R)) + Fintype.card R ≤ Fintype.card R ^ 2 := by
  have hp := card_blockPairs_le D
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (card_le_univ D.piv)
  rw [hb, Nat.add_sub_cancel_left] at hp
  rw [hb]
  nlinarith [Nat.le_self_pow two_ne_zero #D.piv, Nat.le_self_pow two_ne_zero b]

/-- **The preparation of an encoded stabilizer state on `m` qubits with at most `m` gates has at
most `m + m²` locations**: one preparation per qubit, the gates, and the controlled-NOT gates of
the two networks, at most `(m² - m) / 2` each. -/
theorem card_encGateState_loc_le (hgs : gs.length ≤ Fintype.card R) :
    Fintype.card (encGateState D D₀ gs).circ.Loc ≤ Fintype.card R + Fintype.card R ^ 2 := by
  have h : Fintype.card (encGateState D D₀ gs).circ.Loc = (encOps D D₀ gs).length :=
    (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_fin _)
  rw [h, encOps, List.length_append, List.length_append, List.length_append, List.length_map,
    length_toList, card_univ, List.length_map, net, net, List.length_map, List.length_map,
    length_toList, length_toList]
  have h1 := two_mul_card_blockPairs_add_le D
  have h2 := two_mul_card_blockPairs_add_le D₀
  generalize Fintype.card R ^ 2 = M at *
  omega

/-- **The preparation of an encoded stabilizer state with at most as many gates as qubits is fit
for a tower.** -/
theorem encGateState_isTowerPrep (hgs : gs.length ≤ Fintype.card R) :
    (encGateState D D₀ gs).IsTowerPrep where
  wellFormed := encGateState_wellFormed D D₀ gs
  out_mem := encGateState_out_mem D D₀ gs
  not_isMeas := encGateState_not_isMeas D D₀ gs
  card_le := by
    have := card_encGateState_loc_le D D₀ gs hgs
    rw [card_encGateState_q]
    omega

/-! ### The state vector -/

namespace EncGateState

open CSSStateVec Noiseless

/-- The vector equal to `φ (y|_I)` on the configurations `y` supported on `P`, and `0`
elsewhere. -/
noncomputable def liftVec (P I : Finset R) (φ : (I → F2) → ℂ) : (R → F2) → ℂ :=
  fun y => if ∀ q ∉ P, y q = 0 then φ (fun p : I => y p) else 0

omit [Fintype R] in
theorem restrict_update (y : R → F2) (j : I) (b : F2) :
    (fun p : I => Function.update y (j : R) b p) = Function.update (fun p : I => y p) j b := by
  funext p
  by_cases hp : p = j
  · subst hp
    simp
  · rw [Function.update_of_ne hp, Function.update_of_ne (fun h => hp (Subtype.ext h))]

omit [Fintype R] in
theorem forall_update_iff {P : Finset R} {j : R} (hj : j ∈ P) (y : R → F2) (b : F2) :
    (∀ q ∉ P, Function.update y j b q = 0) ↔ ∀ q ∉ P, y q = 0 :=
  forall₂_congr fun q hq => by
    rw [Function.update_of_ne (fun h => hq (by rw [h]; exact hj))]

/-- **A one-qubit gate on a logical pivot acts on the logical coordinates.** -/
theorem onSite_mulVec_liftVec {P : Finset R} {j : I} (hj : (j : R) ∈ P) (K : Matrix F2 F2 ℂ)
    (φ : (I → F2) → ℂ) :
    Qubit.onSite (j : R) K *ᵥ liftVec P I φ = liftVec P I (Qubit.onSite j K *ᵥ φ) := by
  funext y
  rw [ManyBody.placeAt_mulVec_apply]
  simp only [liftVec, forall_update_iff hj, restrict_update]
  split_ifs
  · rw [ManyBody.placeAt_mulVec_apply]
  · simp

/-- **A controlled-NOT gate between logical pivots acts on the logical coordinates.** -/
theorem cnot_mulVec_liftVec {P : Finset R} {c t : I} (ht : (t : R) ∈ P) (h : c ≠ t)
    (φ : (I → F2) → ℂ) :
    Clifford.cnot (c : R) t *ᵥ liftVec P I φ = liftVec P I (Clifford.cnot c t *ᵥ φ) := by
  funext y
  rw [cnot_mulVec_apply (fun e => h (Subtype.ext e))]
  simp only [liftVec, forall_update_iff ht, restrict_update]
  split_ifs
  · rw [cnot_mulVec_apply h]
  · rfl

/-- **A gate acts on the logical coordinates by its logical matrix.** -/
theorem instrMat_op_mulVec_liftVec {P : Finset R} (hI : I ⊆ P) (g : EncGate I)
    (φ : (I → F2) → ℂ) :
    instrMat g.op.instr 0 *ᵥ liftVec P I φ = liftVec P I (g.toCliff.toMatrix *ᵥ φ) := by
  cases g with
  | H p =>
    have e : instrMat (EncGate.H p : EncGate I).op.instr 0 =
        Qubit.onSite (p : R) Qubit.hadamard := by
      simp only [op, Op.instr, instrMat, ite_true, CliffordGate.toMatrix]
      rfl
    rw [e]
    exact onSite_mulVec_liftVec (hI p.property) _ φ
  | S p =>
    have e : instrMat (EncGate.S p : EncGate I).op.instr 0 =
        Qubit.onSite (p : R) (Qubit.rot (Real.pi / 4)) := by
      simp only [op, Op.instr, instrMat, ite_true, CliffordGate.toMatrix]
      rfl
    rw [e]
    exact onSite_mulVec_liftVec (hI p.property) _ φ
  | CX c t h =>
    rw [op, instrMat_cnotOr (fun e => h (Subtype.ext e))]
    exact cnot_mulVec_liftVec (hI t.property) h φ

/-- **The gates act on the logical coordinates by the logical circuit.** -/
theorem foldl_gates {P : Finset R} (hI : I ⊆ P) (gs : List (EncGate I)) (φ : (I → F2) → ℂ) :
    ((gs.map EncGate.op).map fun o => instrMat o.instr 0).foldl (fun w M => M *ᵥ w)
        (liftVec P I φ) =
      liftVec P I (CliffordCircuit.toMatrix (gs.map toCliff) *ᵥ φ) := by
  induction gs generalizing φ with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, instrMat_op_mulVec_liftVec hI, ih,
      CliffordCircuit.toMatrix, ← mulVec_mulVec]

/-- The branch operator of the zero record of a list of operations is the product of their
matrices, the first operation rightmost. -/
theorem locOp_ofOps_zero (l : List (Op R)) :
    (Frag.ofOps l).locOp 0 = (l.map fun o => instrMat o.instr 0).reverse.prod := by
  rw [Frag.locOp]
  congr 2
  conv_rhs => rw [← List.map_getElem_finRange l]
  rw [List.map_map]
  rfl

theorem mem_pairs_blockPairs {U : LinearCode F2 R} (B : PivotBasis U) :
    ∀ pr ∈ (blockPairs B (Function.Embedding.refl R)).toList, pr.1 ∈ B.piv ∧ pr.2 ∉ B.piv := by
  intro pr hpr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_toList.1 hpr)
  have ha' := (Finset.mem_filter.1 ha).2
  exact ⟨ha'.1, ha'.2.1⟩

open scoped Classical in
/-- **The branch vector of the preparation**: applied to `|0…0⟩`, the operations
`encOps D D₀ gs` give the vector `u ↦ κ (U |+…+⟩)((D₀.encX u)|_I)` on the words `u` with
`D₀.encX u ∈ V`, `0` elsewhere, for some `κ`. -/
theorem locOp_ofOps_mulVec (hI : I ⊆ D.piv) :
    ∃ κ : ℂ, (Frag.ofOps (encOps D D₀ gs)).locOp 0 *ᵥ Pi.single 0 1 = fun u =>
      if D₀.encX u ∈ V then
        κ * (CliffordCircuit.toMatrix (gs.map toCliff) *ᵥ fun _ => 1) (fun p : I => D₀.encX u p)
      else 0 := by
  have e0 : (Pi.single 0 1 : (R → F2) → ℂ) = flatVec ∅ 1 := by
    funext t
    simp [flatVec, Pi.single_apply, funext_iff]
  obtain ⟨κ, hκ⟩ := foldl_prepAt D.piv _ (nodup_toList (univ : Finset R)) ∅ (by simp) 1
  have hS : (∅ ∪ ((univ : Finset R).toList.toFinset.filter (· ∈ D.piv))) = D.piv := by
    ext q
    simp
  have hfl : flatVec D.piv κ = liftVec D.piv I fun _ => κ := rfl
  rw [locOp_ofOps_zero, CSSStateVec.reverse_prod_mulVec, encOps, List.map_append,
    List.foldl_append, e0, hκ, hS, hfl, List.map_append, List.foldl_append, foldl_gates hI,
    List.map_append, List.foldl_append, net, foldl_cnot_mulVec D.piv _ (mem_pairs_blockPairs D),
    net, foldl_cnot_mulVec D₀.piv _ (mem_pairs_blockPairs D₀)]
  refine ⟨κ, funext fun u => ?_⟩
  have hsm : (fun _ : I → F2 => κ) = κ • fun _ => (1 : ℂ) := by
    funext
    simp
  simp only [liftVec, cnotShift_blockPairs, encX_notMem_eq_zero_iff, hsm, mulVec_smul]
  split_ifs with hu
  · have he : (fun p : I => D.encX (D₀.encX u) p) = fun p : I => D₀.encX u p :=
      funext fun p => CSSInput.encX_apply_of_mem D _ (hI p.property)
    rw [he, Pi.smul_apply, smul_eq_mul]
  · rfl

omit [Fintype R] in
open scoped Classical in
theorem encIso_mulVec (V : LinearCode F2 R) (I : Finset R) (φ : (I → F2) → ℂ) :
    CSSInput.encIso V I *ᵥ φ = fun u => if u ∈ V then
      ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) * φ (fun p : I => u p) else 0 := by
  funext u
  simp only [mulVec, dotProduct, CSSInput.encIso_apply]
  by_cases hu : u ∈ V
  · simp [hu, ite_mul, zero_mul]
  · simp [hu]

/-- The trace of a CSS state is `1`. -/
theorem trace_cssRho {Q : Type} [Fintype Q] [DecidableEq Q] (W : LinearCode F2 Q) :
    Matrix.trace (CSSInput.cssRho W) = 1 := by
  classical
  have hs : ∑ u, Matrix.diag (CSSInput.cssRho W) u =
      (∑ u : Q → F2, if u ∈ W then (1 : ℂ) else 0) * (Nat.card W : ℂ)⁻¹ := by
    rw [sum_mul]
    exact sum_congr rfl fun u _ => by
      rw [Matrix.diag_apply, CSSInput.cssRho_apply]
      split_ifs <;> simp_all
  unfold Matrix.trace
  rw [hs, ← CSSInput.natCard_code_eq_sum, mul_inv_cancel₀ (CSSInput.natCard_code_ne_zero W)]

omit [Fintype R] in
/-- The trace of the logical stabilizer state is `1`. -/
theorem trace_gateRho (gs : List (EncGate I)) : Matrix.trace (gateRho gs) = 1 := by
  rw [gateRho, Matrix.trace_mul_cycle, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 (CliffordCircuit.toMatrix_mem_unitaryGroup _), Matrix.one_mul,
    trace_cssRho]

/-- The outer product of the all-ones vector is a multiple of the CSS state of the full code. -/
theorem vecMulVec_ones_eq_cssRho {Q : Type} [Finite Q] :
    vecMulVec (fun _ : Q → F2 => (1 : ℂ)) (star fun _ => 1) =
      (Nat.card (⊤ : LinearCode F2 Q) : ℂ) • CSSInput.cssRho ⊤ := by
  ext u v
  rw [Matrix.smul_apply, CSSInput.cssRho_apply, vecMulVec_apply]
  simp

end EncGateState

open EncGateState CSSStateVec Noiseless

/-- The record `0` of the preparation of an encoded stabilizer state has probability `1`. -/
theorem encGateState_recLaw_zero : (encGateState D D₀ gs).circ.frag.recLaw 0 = 1 := by
  rw [Frag.recLaw_eq_nsq,
    nsq_unitary_mulVec (locOp_zero_mem _ (encGateState_op_not_isMeas D D₀ gs))]
  simp [nsq, Pi.single_apply]

/-- **The output state of the preparation of an encoded stabilizer state**: the outer product of
its branch vector at the record `0` is the encoded state `netRho D₀ V I (gateRho gs)`. The branch
vector is a multiple of the encoding isometry applied to `U |+…+⟩`, and the scalar is fixed by the
traces, which are both `1`. -/
theorem vecMulVec_locOp_encOps (hI : I ⊆ D.piv) :
    vecMulVec ((Frag.ofOps (encOps D D₀ gs)).locOp 0 *ᵥ Pi.single 0 1)
        (star ((Frag.ofOps (encOps D D₀ gs)).locOp 0 *ᵥ Pi.single 0 1)) =
      netRho D₀ V I (gateRho gs) := by
  classical
  obtain ⟨κ, hκ⟩ := locOp_ofOps_mulVec D D₀ gs hI
  set U := CliffordCircuit.toMatrix (gs.map toCliff)
  set c := ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (Frag.ofOps (encOps D D₀ gs)).locOp 0 *ᵥ Pi.single 0 1 := ⟨_, rfl⟩
  rw [← hψ]
  have hc : c ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) :=
      Real.sqrt_pos.2 (div_pos (by positivity) (Nat.cast_pos.2 Nat.card_pos))
    exact Complex.ofReal_ne_zero.2 this.ne'
  have hψe : ψ = (κ * c⁻¹) • (netIso D₀ V I *ᵥ (U *ᵥ fun _ => 1)) := by
    rw [hψ, hκ, netIso_mulVec, encIso_mulVec]
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · field_simp
      rfl
    · simp
  have hl : vecMulVec ψ (star ψ) = (κ * c⁻¹ * star (κ * c⁻¹) *
      (Nat.card (⊤ : LinearCode F2 I) : ℂ)) • netRho D₀ V I (gateRho gs) := by
    rw [hψe, star_smul, smul_vecMulVec, vecMulVec_smul, vecMulVec_mulVec_star,
      vecMulVec_mulVec_star, vecMulVec_ones_eq_cssRho, netRho, gateRho]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  have htrψ : Matrix.trace (vecMulVec ψ (star ψ)) = 1 := by
    have hn : nsq ψ = 1 := by
      rw [hψ, ← Frag.recLaw_eq_nsq]
      exact encGateState_recLaw_zero D D₀ gs
    rw [trace_vecMulVec, dotProduct]
    have := congrArg (fun x : ℝ => (x : ℂ)) hn
    simp only [nsq, Complex.ofReal_sum, Complex.ofReal_one] at this
    rw [← this]
    exact sum_congr rfl fun u _ => by simp [Complex.mul_conj]
  rw [hl, Matrix.trace_smul, trace_netRho D₀ V I hI, trace_gateRho, smul_eq_mul,
    mul_one] at htrψ
  rw [hl, htrψ, one_smul]

/-- **The preparation of an encoded stabilizer state prepares it** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449): without correction, the output of the level-0
circuit `encGateState D D₀ gs` at every record is the probability of the record times the encoded
state `netRho D₀ V I (gateRho gs)` of the logical stabilizer state `U |+…+⟩⟨+…+| U†`, with `U` the
logical circuit of the gates `gs` on the logical pivots `I ⊆ D.piv`. -/
theorem encGateState_prepares (hI : I ⊆ D.piv) :
    (encGateState D D₀ gs).Prepares 0 (netRho D₀ V I (gateRho gs)) := by
  rw [OutCirc.prepares_iff]
  intro s
  have hP : Pauli.toMatrix (GenPauli.ofSymp ((encGateState D D₀ gs).extendOut
      ((0 : ((encGateState D D₀ gs).circ.Loc → F2) → Symp R F2) s))) = 1 := by
    have h : (GenPauli.ofSymp ((encGateState D D₀ gs).extendOut
        ((0 : ((encGateState D D₀ gs).circ.Loc → F2) → Symp R F2) s)) :
          Pauli (encGateState D D₀ gs).circ.Q) = 1 := by
      ext1 <;> simp [GenPauli.ofSymp, OutCirc.extendOut, LinearMap.map_zero]
    rw [h, map_one]
  have : IsEmpty (OutRest (encGateState D D₀ gs).out) := ⟨fun r => r.property r.val rfl⟩
  have htr : ∀ M : Matrix ((encGateState D D₀ gs).circ.Q → F2)
      ((encGateState D D₀ gs).circ.Q → F2) ℂ, outTrace (encGateState D D₀ gs).out M = M := by
    intro M
    ext a b
    have hj : ∀ (x : R → F2) (c : OutRest (encGateState D D₀ gs).out → F2),
        outJoin (encGateState D D₀ gs).out x c = x := fun x c => funext fun q => outJoin_out x c q
    simp only [outTrace, hj, Fintype.sum_unique]
  rw [hP, Matrix.one_mulVec, htr]
  by_cases hs : s = 0
  · subst hs
    rw [encGateState_recLaw_zero, Complex.ofReal_one, one_smul]
    exact vecMulVec_locOp_encOps D D₀ gs hI
  · rw [Frag.recLaw_eq_nsq, locOp_eq_zero_of_ne _ (encGateState_op_not_isMeas D D₀ gs) hs,
      zero_mulVec]
    ext u v
    simp only [vecMulVec_apply, Pi.zero_apply, star_zero, mul_zero, nsq, Complex.normSq_zero,
      sum_const_zero, Complex.ofReal_zero, zero_smul]
    rfl

/-- **Every `Z`-type input error of the preparation of an encoded stabilizer state propagates to
a stabilizer of the prepared state** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449):
its final error on the outputs is the symplectic vector of a Pauli operator fixing
`netRho D₀ V I (gateRho gs)`. -/
theorem encGateState_mem_stateStab (hI : I ⊆ D.piv) {v : Symp (encGateState D D₀ gs).circ.Q F2}
    (hv : Symp.x v = 0) :
    Symp.comap (encGateState D D₀ gs).out ((encGateState D D₀ gs).circ.frag.outFrame v 0) ∈
      stateStab (netRho D₀ V I (gateRho gs)) := by
  have h := (encGateState D D₀ gs).comap_outFrame_mem_stateStab 0 hv
    (Frag.flipIn_eq_zero_of_not_isMeas _ (encGateState_op_not_isMeas D D₀ gs) v 0) 0
  rwa [encGateState_prepares D D₀ gs hI 0, encGateState_recLaw_zero, Complex.ofReal_one,
    one_smul] at h

end FTQCLean.Tower
