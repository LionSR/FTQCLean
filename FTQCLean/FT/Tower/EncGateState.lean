/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSStateVector
import FTQCLean.FT.Tower.CSSInputEncoded
import FTQCLean.FT.Tower.UnencodeSize

/-!
# Encoded stabilizer states from Hadamard and phase gates on logical pivots

In Gottesman's construction (`arXiv:1310.2984v3`, Section 6, lines 441–449) a gate is applied by
teleportation through an encoded ancilla, which for a gate outside the CSS gates is an encoded
stabilizer state that is not a CSS state; the ancilla is prepared by a logical circuit, simulated
fault-tolerantly and then decoded. This file gives such a logical circuit (the circuit is our
choice) and the state it prepares.

For a binary code `V ≤ F₂^R`, a pivot basis `D` of `V` and a set `I ⊆ D.piv` of logical pivots,
`encGateState D gs` prepares `|+⟩` on the pivots and `|0⟩` elsewhere, applies a list `gs` of
Hadamard and phase gates on logical pivots (`EncGate`), and then runs the controlled-NOT network
of `D`, as the CSS state preparation `cssState` does. The gates act on the logical register before
the encoding, so the circuit prepares the encoded state `CSSInput.encRho V I σ` of the logical
stabilizer state `σ = U |+…+⟩⟨+…+| U†` on `I`, with `U` the logical circuit of the gates
(`encGateState_prepares`). The proof follows the state vector: after the preparations it is a
function of the logical coordinates on the configurations supported on the pivots (`liftVec`),
the gates act on that function as on the logical register (`onSite_mulVec_liftVec`), and the
network turns it into a multiple of the encoding isometry applied to it; the scalar is fixed by
the traces.

## Main definitions

* `FTQCLean.Tower.EncGate`: a Hadamard or phase gate on a logical pivot.
* `FTQCLean.Tower.encGateState`: the preparation of the encoded state.
* `FTQCLean.Tower.EncGate.gateRho`: the logical stabilizer state it encodes.

## Main statements

* `FTQCLean.Tower.encGateState_prepares`: the circuit, with no correction, prepares
  `encRho V I (gateRho gs)`.
* `FTQCLean.Tower.encGateState_wellFormed`, `FTQCLean.Tower.encGateState_out_mem`,
  `FTQCLean.Tower.encGateState_not_isMeas`, `FTQCLean.Tower.card_encGateState_loc_le`,
  `FTQCLean.Tower.encGateState_isTowerPrep`: the circuit hypotheses of the tower.
* `FTQCLean.Tower.encGateState_mem_stateStab`: every `Z`-type input error propagates to a
  stabilizer of the prepared state.
* `FTQCLean.Tower.encGateState_nil`, `FTQCLean.Tower.encRho_gateRho_nil`: without gates, the
  circuit is `cssState V` and the state is the CSS state of `V`.
-/

open Matrix Finset FTQCLean.Semantics

namespace FTQCLean.Tower

open CSSBell

/-- **A Hadamard or a phase gate on a logical pivot** `p ∈ I`. -/
inductive EncGate (I : Type) where
  /-- The Hadamard gate on `p`. -/
  | H (p : I)
  /-- The phase gate on `p`. -/
  | S (p : I)

namespace EncGate

variable {R : Type} [Fintype R] [DecidableEq R] {I : Finset R}

/-- The qubit of a gate. -/
def qubit : EncGate I → I
  | H p => p
  | S p => p

/-- The one-qubit matrix of a gate. -/
noncomputable def mat : EncGate I → Matrix F2 F2 ℂ
  | H _ => Qubit.hadamard
  | S _ => Qubit.rot (Real.pi / 4)

/-- A gate as an operation on the qubits `R`. -/
def op : EncGate I → Op R
  | H p => ⟨.H, oneQ (p : R)⟩
  | S p => ⟨.S, oneQ (p : R)⟩

/-- A gate as a Clifford gate of the logical register `I`. -/
def toCliff : EncGate I → CliffordGate I
  | H p => .H p
  | S p => .S p

omit [Fintype R] [DecidableEq R] in
theorem kind_op (g : EncGate I) : ¬ g.op.kind.IsPrep ∧ ¬ g.op.kind.IsMeas := by
  cases g <;> exact ⟨id, id⟩

theorem instrMat_op (g : EncGate I) :
    Noiseless.instrMat g.op.instr 0 = Qubit.onSite (g.qubit : R) g.mat := by
  cases g <;>
  · simp only [op, Op.instr, Noiseless.instrMat, ite_true, CliffordGate.toMatrix]
    rfl

omit [Fintype R] in
theorem toMatrix_toCliff (g : EncGate I) :
    g.toCliff.toMatrix = Qubit.onSite g.qubit g.mat := by
  cases g <;> rfl

/-- **The logical stabilizer state of a list of gates**: `U |+…+⟩⟨+…+| U†` on the logical
register `I`, with `U` the logical circuit of the gates (the first gate rightmost). -/
noncomputable def gateRho (gs : List (EncGate I)) : Matrix (I → F2) (I → F2) ℂ :=
  CliffordCircuit.toMatrix (gs.map toCliff) * CSSInput.cssRho ⊤ *
    (CliffordCircuit.toMatrix (gs.map toCliff))ᴴ

end EncGate

open EncGate

variable {R : Type} [Fintype R] [DecidableEq R] {V : LinearCode F2 R} {I : Finset R}

/-- **The operations of the preparation of an encoded stabilizer state**: preparations of `|+⟩`
on the pivots of `D` and `|0⟩` elsewhere, the gates `gs` on logical pivots, and the
controlled-NOT network of `D`. -/
noncomputable def encOps (D : PivotBasis V) (gs : List (EncGate I)) : List (Op R) :=
  (univ : Finset R).toList.map (prepAt D.piv) ++
    (gs.map EncGate.op ++ net (blockPairs D (Function.Embedding.refl R)))

/-- **The preparation of an encoded stabilizer state** (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 441–449; the circuit is our choice): the fragment of `encOps D gs`, with every
qubit as an output. It prepares `CSSInput.encRho V I (gateRho gs)` (`encGateState_prepares`). -/
noncomputable def encGateState (D : PivotBasis V) (gs : List (EncGate I)) : OutCirc Unit R where
  circ :=
    { Q := R
      frag := Frag.ofOps (encOps D gs)
      post := fun _ => () }
  out := Function.Embedding.refl _

/-- **Without gates, the preparation is that of the CSS state**, for the pivot basis chosen by
`cssState`. -/
theorem encGateState_nil (V : LinearCode F2 R) (I : Finset R) :
    encGateState (PivotBasis.nonempty V).some ([] : List (EncGate I)) = cssState V :=
  rfl

omit [Fintype R] in
/-- **Without gates, the encoded state is the CSS state of the code.** -/
theorem encRho_gateRho_nil [Finite R] (V : LinearCode F2 R) (I : Finset R) :
    CSSInput.encRho V I (gateRho ([] : List (EncGate I))) = CSSInput.cssRho V := by
  simp only [gateRho, List.map_nil, CliffordCircuit.toMatrix, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]
  exact CSSInput.encRho_cssRho_top V I

theorem encOps_kind {D : PivotBasis V} {gs : List (EncGate I)} {o : Op R}
    (h : o ∈ gs.map EncGate.op ++ net (blockPairs D (Function.Embedding.refl R))) :
    ¬ o.kind.IsPrep ∧ ¬ o.kind.IsMeas := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨g, _, rfl⟩ := List.mem_map.1 h
    exact g.kind_op
  · exact kind_net h

variable (D : PivotBasis V) (gs : List (EncGate I))

/-- The preparation of an encoded stabilizer state has no measurement. -/
theorem encGateState_op_not_isMeas : ∀ l, ¬ ((encGateState D gs).circ.frag.op l).kind.IsMeas := by
  intro l
  have hl : (encGateState D gs).circ.frag.op l ∈ encOps D gs := List.getElem_mem _
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨a, _, e⟩ := List.mem_map.1 h
    rw [← e]
    exact not_isMeas_prepAt _ _
  · exact (encOps_kind h).2

/-- **The preparation of an encoded stabilizer state is well formed**: every qubit is prepared
once, first, and never measured. -/
theorem encGateState_wellFormed : (encGateState D gs).circ.frag.WellFormed :=
  wellFormed_prep_append _ _ (nodup_toList _) (fun q => mem_toList.2 (mem_univ q)) _
    fun _ h => encOps_kind h

/-- **Every output qubit of the preparation of an encoded stabilizer state is acted on.** -/
theorem encGateState_out_mem :
    ∀ o, ∃ L, (encGateState D gs).out o ∈ ((encGateState D gs).circ.frag.op L).support :=
  exists_mem_support_prep_append _ _ (fun q => mem_toList.2 (mem_univ q)) _

/-- **The preparation of an encoded stabilizer state measures no output qubit.** -/
theorem encGateState_not_isMeas :
    ∀ o L, (encGateState D gs).out o ∈ ((encGateState D gs).circ.frag.op L).support →
      ¬ ((encGateState D gs).circ.frag.op L).kind.IsMeas :=
  fun _ L _ => encGateState_op_not_isMeas D gs L

theorem card_encGateState_q : Fintype.card (encGateState D gs).circ.Q = Fintype.card R :=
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

/-- **The preparation of an encoded stabilizer state on `m` qubits with at most `m` gates has at
most `m + m²` locations**: one preparation per qubit, the gates, and at most `|P| (m - |P|)`
controlled-NOT gates for the pivots `P`, which contain the qubit of every gate. -/
theorem card_encGateState_loc_le (hI : I ⊆ D.piv) (hgs : gs.length ≤ Fintype.card R) :
    Fintype.card (encGateState D gs).circ.Loc ≤ Fintype.card R + Fintype.card R ^ 2 := by
  have h : Fintype.card (encGateState D gs).circ.Loc = (encOps D gs).length :=
    (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_fin _)
  rw [h, encOps, List.length_append, List.length_append, List.length_map, length_toList,
    card_univ, List.length_map, net, List.length_map, length_toList]
  have hp := card_blockPairs_le D
  have hpiv : #D.piv ≤ Fintype.card R := card_le_univ _
  rcases gs with _ | ⟨g, gs⟩
  · have : #D.piv * (Fintype.card R - #D.piv) ≤ Fintype.card R ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hpiv (Nat.sub_le _ _)
    simp only [List.length_nil]
    omega
  · have h1 : 1 ≤ #D.piv := card_pos.2 ⟨_, hI g.qubit.2⟩
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hpiv
    rw [hb, Nat.add_sub_cancel_left] at hp
    rw [hb] at hgs ⊢
    nlinarith

/-- **The preparation of an encoded stabilizer state with at most as many gates as qubits is fit
for a tower.** -/
theorem encGateState_isTowerPrep (hI : I ⊆ D.piv) (hgs : gs.length ≤ Fintype.card R) :
    (encGateState D gs).IsTowerPrep where
  wellFormed := encGateState_wellFormed D gs
  out_mem := encGateState_out_mem D gs
  not_isMeas := encGateState_not_isMeas D gs
  card_le := by
    have := card_encGateState_loc_le D gs hI hgs
    rw [card_encGateState_q]
    omega

/-! ### The state vector -/

namespace EncGateState

open CSSStateVec Noiseless

/-- The vector equal to `φ (y|_I)` on the configurations `y` supported on `P`, and `0`
elsewhere. -/
noncomputable def liftVec (P I : Finset R) (φ : (I → F2) → ℂ) : (R → F2) → ℂ :=
  fun y => if ∀ q ∉ P, y q = 0 then φ (fun p : I => y p) else 0

/-- **A one-qubit gate on a logical pivot acts on the logical coordinates.** -/
theorem onSite_mulVec_liftVec {P : Finset R} {j : I} (hj : (j : R) ∈ P) (K : Matrix F2 F2 ℂ)
    (φ : (I → F2) → ℂ) :
    Qubit.onSite (j : R) K *ᵥ liftVec P I φ = liftVec P I (Qubit.onSite j K *ᵥ φ) := by
  funext y
  have hc : ∀ b, (∀ q ∉ P, Function.update y (j : R) b q = 0) ↔ ∀ q ∉ P, y q = 0 := fun b =>
    forall₂_congr fun q hq => by
      rw [Function.update_of_ne (fun h => hq (by rw [h]; exact hj))]
  have hr : ∀ b, (fun p : I => Function.update y (j : R) b p) =
      Function.update (fun p : I => y p) j b := by
    intro b
    funext p
    by_cases hp : p = j
    · subst hp
      simp
    · rw [Function.update_of_ne hp, Function.update_of_ne (fun h => hp (Subtype.ext h))]
  rw [ManyBody.placeAt_mulVec_apply]
  simp only [liftVec, hc, hr]
  split_ifs
  · rw [ManyBody.placeAt_mulVec_apply]
  · simp

/-- **The gates act on the logical coordinates by the logical circuit.** -/
theorem foldl_gates {P : Finset R} (hI : I ⊆ P) (gs : List (EncGate I)) (φ : (I → F2) → ℂ) :
    ((gs.map EncGate.op).map fun o => instrMat o.instr 0).foldl (fun w M => M *ᵥ w)
        (liftVec P I φ) =
      liftVec P I (CliffordCircuit.toMatrix (gs.map toCliff) *ᵥ φ) := by
  induction gs generalizing φ with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons, instrMat_op, onSite_mulVec_liftVec (hI g.qubit.2),
      ih, CliffordCircuit.toMatrix, ← mulVec_mulVec, toMatrix_toCliff]

open scoped Classical in
/-- **The branch vector of the preparation**: applied to `|0…0⟩`, the operations `encOps D gs`
give the vector `u ↦ κ (U |+…+⟩)(u|_I)` on `V`, `0` outside it, for some `κ`. -/
theorem locOp_ofOps_mulVec (hI : I ⊆ D.piv) :
    ∃ κ : ℂ, (Frag.ofOps (encOps D gs)).locOp 0 *ᵥ Pi.single 0 1 = fun u => if u ∈ V then
      κ * (CliffordCircuit.toMatrix (gs.map toCliff) *ᵥ fun _ => 1) (fun p : I => u p)
      else 0 := by
  have e1 : (Frag.ofOps (encOps D gs)).locOp 0 =
      ((encOps D gs).map fun o => instrMat o.instr 0).reverse.prod := by
    rw [Frag.locOp]
    congr 2
    conv_rhs => rw [← List.map_getElem_finRange (encOps D gs)]
    rw [List.map_map]
    rfl
  have e0 : (Pi.single 0 1 : (R → F2) → ℂ) = flatVec ∅ 1 := by
    funext t
    simp [flatVec, Pi.single_apply, funext_iff]
  have hpairs : ∀ pr ∈ (blockPairs D (Function.Embedding.refl R)).toList,
      pr.1 ∈ D.piv ∧ pr.2 ∉ D.piv := by
    intro pr hpr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_toList.1 hpr)
    have ha' := (Finset.mem_filter.1 ha).2
    exact ⟨ha'.1, ha'.2.1⟩
  obtain ⟨κ, hκ⟩ := foldl_prepAt D.piv _ (nodup_toList (univ : Finset R)) ∅ (by simp) 1
  have hS : (∅ ∪ ((univ : Finset R).toList.toFinset.filter (· ∈ D.piv))) = D.piv := by
    ext q
    simp
  have hfl : flatVec D.piv κ = liftVec D.piv I fun _ => κ := rfl
  rw [e1, CSSStateVec.reverse_prod_mulVec, encOps, List.map_append, List.foldl_append, e0, hκ,
    hS, hfl, List.map_append, List.foldl_append, foldl_gates hI, net,
    foldl_cnot_mulVec D.piv _ hpairs]
  refine ⟨κ, funext fun u => ?_⟩
  have hsm : (fun _ : I → F2 => κ) = κ • fun _ => (1 : ℂ) := by
    funext
    simp
  simp only [liftVec, cnotShift_blockPairs, encX_notMem_eq_zero_iff, hsm, mulVec_smul]
  split_ifs with hu
  · have he : (fun p : I => D.encX u p) = fun p : I => u p :=
      funext fun p => CSSInput.encX_apply_of_mem D _ (hI p.2)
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
theorem encGateState_recLaw_zero : (encGateState D gs).circ.frag.recLaw 0 = 1 := by
  rw [Frag.recLaw_eq_nsq,
    nsq_unitary_mulVec (locOp_zero_mem _ (encGateState_op_not_isMeas D gs))]
  simp [nsq, Pi.single_apply]

/-- **The output state of the preparation of an encoded stabilizer state**: the outer product of
its branch vector at the record `0` is the encoded state `CSSInput.encRho V I (gateRho gs)`. The
branch vector is a multiple of the encoding isometry applied to `U |+…+⟩`, and the scalar is
fixed by the traces, which are both `1`. -/
theorem vecMulVec_locOp_encOps (hI : I ⊆ D.piv) :
    vecMulVec ((Frag.ofOps (encOps D gs)).locOp 0 *ᵥ Pi.single 0 1)
        (star ((Frag.ofOps (encOps D gs)).locOp 0 *ᵥ Pi.single 0 1)) =
      CSSInput.encRho V I (gateRho gs) := by
  classical
  obtain ⟨κ, hκ⟩ := locOp_ofOps_mulVec D gs hI
  set U := CliffordCircuit.toMatrix (gs.map toCliff)
  set c := ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (Frag.ofOps (encOps D gs)).locOp 0 *ᵥ Pi.single 0 1 := ⟨_, rfl⟩
  rw [← hψ]
  have hc : c ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) :=
      Real.sqrt_pos.2 (div_pos (by positivity) (Nat.cast_pos.2 Nat.card_pos))
    exact Complex.ofReal_ne_zero.2 this.ne'
  have hψe : ψ = (κ * c⁻¹) • (CSSInput.encIso V I *ᵥ (U *ᵥ fun _ => 1)) := by
    rw [hψ, hκ, encIso_mulVec]
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · field_simp
      rfl
    · simp
  have hl : vecMulVec ψ (star ψ) = (κ * c⁻¹ * star (κ * c⁻¹) *
      (Nat.card (⊤ : LinearCode F2 I) : ℂ)) • CSSInput.encRho V I (gateRho gs) := by
    rw [hψe, star_smul, smul_vecMulVec, vecMulVec_smul, vecMulVec_mulVec_star,
      vecMulVec_mulVec_star, vecMulVec_ones_eq_cssRho, CSSInput.encRho, gateRho]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  have htrψ : Matrix.trace (vecMulVec ψ (star ψ)) = 1 := by
    have hn : nsq ψ = 1 := by
      rw [hψ, ← Frag.recLaw_eq_nsq]
      exact encGateState_recLaw_zero D gs
    rw [trace_vecMulVec, dotProduct]
    have := congrArg (fun x : ℝ => (x : ℂ)) hn
    simp only [nsq, Complex.ofReal_sum, Complex.ofReal_one] at this
    rw [← this]
    exact sum_congr rfl fun u _ => by simp [Complex.mul_conj]
  rw [hl, Matrix.trace_smul, CSSInput.trace_encRho D hI, trace_gateRho, smul_eq_mul,
    mul_one] at htrψ
  rw [hl, htrψ, one_smul]

/-- **The preparation of an encoded stabilizer state prepares it** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449): without correction, the output of the level-0
circuit `encGateState D gs` at every record is the probability of the record times the encoded
state `CSSInput.encRho V I (gateRho gs)` of the logical stabilizer state `U |+…+⟩⟨+…+| U†`, with
`U` the logical circuit of the Hadamard and phase gates `gs` on the logical pivots `I ⊆ D.piv`. -/
theorem encGateState_prepares (hI : I ⊆ D.piv) :
    (encGateState D gs).Prepares 0 (CSSInput.encRho V I (gateRho gs)) := by
  rw [OutCirc.prepares_iff]
  intro s
  have hP : Pauli.toMatrix (GenPauli.ofSymp ((encGateState D gs).extendOut
      ((0 : ((encGateState D gs).circ.Loc → F2) → Symp R F2) s))) = 1 := by
    have h : (GenPauli.ofSymp ((encGateState D gs).extendOut
        ((0 : ((encGateState D gs).circ.Loc → F2) → Symp R F2) s)) :
          Pauli (encGateState D gs).circ.Q) = 1 := by
      ext1 <;> simp [GenPauli.ofSymp, OutCirc.extendOut, LinearMap.map_zero]
    rw [h, map_one]
  have : IsEmpty (OutRest (encGateState D gs).out) := ⟨fun r => r.2 r.1 rfl⟩
  have htr : ∀ M : Matrix ((encGateState D gs).circ.Q → F2) ((encGateState D gs).circ.Q → F2) ℂ,
      outTrace (encGateState D gs).out M = M := by
    intro M
    ext a b
    have hj : ∀ (x : R → F2) (c : OutRest (encGateState D gs).out → F2),
        outJoin (encGateState D gs).out x c = x := fun x c => funext fun q => outJoin_out x c q
    simp only [outTrace, hj, Fintype.sum_unique]
  rw [hP, Matrix.one_mulVec, htr]
  by_cases hs : s = 0
  · subst hs
    rw [encGateState_recLaw_zero, Complex.ofReal_one, one_smul]
    exact vecMulVec_locOp_encOps D gs hI
  · rw [Frag.recLaw_eq_nsq, locOp_eq_zero_of_ne _ (encGateState_op_not_isMeas D gs) hs,
      zero_mulVec]
    ext u v
    simp only [vecMulVec_apply, Pi.zero_apply, star_zero, mul_zero, nsq, Complex.normSq_zero,
      sum_const_zero, Complex.ofReal_zero, zero_smul]
    rfl

/-- **Every `Z`-type input error of the preparation of an encoded stabilizer state propagates to
a stabilizer of the prepared state** (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449):
its final error on the outputs is the symplectic vector of a Pauli operator fixing
`CSSInput.encRho V I (gateRho gs)`. -/
theorem encGateState_mem_stateStab (hI : I ⊆ D.piv) {v : Symp (encGateState D gs).circ.Q F2}
    (hv : Symp.x v = 0) :
    Symp.comap (encGateState D gs).out ((encGateState D gs).circ.frag.outFrame v 0) ∈
      stateStab (CSSInput.encRho V I (gateRho gs)) := by
  have h := (encGateState D gs).comap_outFrame_mem_stateStab 0 hv
    (Frag.flipIn_eq_zero_of_not_isMeas _ (encGateState_op_not_isMeas D gs) v 0) 0
  rwa [encGateState_prepares D gs hI 0, encGateState_recLaw_zero, Complex.ofReal_one,
    one_smul] at h

end FTQCLean.Tower
