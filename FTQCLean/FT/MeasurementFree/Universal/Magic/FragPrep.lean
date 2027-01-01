/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.InjRect
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Prep
import FTQCLean.FT.MeasurementFree.Universal.Magic.PhaseInject
/-!
# The encoded magic state from a non-fault-tolerant encoder (Sections 13.5, 15.3.1)

Gottesman, Section 13.5: an encoded magic state is produced with errors by a circuit that is
not fault tolerant, then distilled. Here the gadget of the preparation of a qubit in the
magic state `T|+⟩` (`MFGad.prepT`) is the preparation of `T|+⟩` on the qubit `1` of the block,
followed by the encoder of the 7-qubit code with that qubit as input: preparations of `|0⟩` on
the six other qubits, the `CNOT`s from the qubit `1` to the qubits `2` and `4` (`X₁X₂X₄` is a
logical `X` commuting with the gates that follow on the state `|0⟩` of the qubits `3, 5, 6`),
and the gates of the encoder of `|0̄⟩` (`MFGad.encL`). No location of it is a measurement.

Without faults the gadget prepares the encoded magic state: the chain of its locations, all
ideal, satisfies the gate properties for the preparation of `T|+⟩` with no fault. One fault
may leave an encoded error: the gadget is fragile.

## Main definitions

* `MFGad.tPrepL`, `MFGad.tPrepG`: the encoder with input `T|+⟩`, and the gadget of `prepT`.

## Main statements

* `MFGad.prodUpTo_tPrepL`: without faults the encoder composes to `|Ā⟩⟨x|`, the encoded magic
  state, up to a nonzero constant.
* `MFGad.isGaCoh_place1_prepT`: an operator on one block whose decoded output is the magic state
  with trivial syndrome satisfies the gate properties of the preparation of the magic state.
* `MFGad.gadOK0_prepT`: the gadget is correct without faults.

## Implementation notes

The encoder is the encoder of an injected magic state of `MemEC.injOp` with its first two
locations, on different qubits, exchanged; `MemTower.injGad_eq` computes its product. The chain
of the gadget is the chain of the encoder on the data wires of the block of the qubit, and every
environment slice of it is a combination of products of the Kraus operators of the encoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.1, 13.5, 15.3.1 (pp. 286–291).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

open CompiledEC (WSb)

section Encoder

variable {X : Type}

/-- **The encoder of the 7-qubit code on the qubits `b` with the magic state as input**
(Gottesman, Sections 13.1, 13.5): the preparation of `T|+⟩` on the qubit `b 1`, the
preparations of `|0⟩` on the six other qubits, the `CNOT`s from `b 1` to `b 2` and `b 4`, the
Hadamard gates on the qubits `3, 5, 6` and the nine `CNOT`s of the encoder of `|0̄⟩`. -/
noncomputable def tPrepL (b : Fin 7 → X) : List (WLoc X) :=
  [prepT (b 1), prep0 (b 0), prep0 (b 2), prep0 (b 3), prep0 (b 4), prep0 (b 5), prep0 (b 6),
    WLoc.cnot (b 1) (b 2), WLoc.cnot (b 1) (b 4),
    WLoc.had (b 3), WLoc.had (b 5), WLoc.had (b 6),
    WLoc.cnot (b 3) (b 0), WLoc.cnot (b 3) (b 1), WLoc.cnot (b 3) (b 2),
    WLoc.cnot (b 5) (b 0), WLoc.cnot (b 5) (b 1), WLoc.cnot (b 5) (b 4),
    WLoc.cnot (b 6) (b 0), WLoc.cnot (b 6) (b 2), WLoc.cnot (b 6) (b 4)]

/-- The encoder has `21` locations. -/
theorem length_tPrepL (b : Fin 7 → X) : (tPrepL b).length = 21 :=
  rfl

/-- The first location of the encoder is the preparation of the magic state. -/
theorem tPrepL_getD_zero (b : Fin 7 → X) (d : WLoc X) : (tPrepL b).getD 0 d = prepT (b 1) :=
  rfl

end Encoder

/-! ### The encoder with the magic state as input on its own qubits -/

/-- The Kraus operator `|A⟩⟨m|` on the wire `c` is the Kraus operator of the preparation of `c`
in the magic state for the value `m`. -/
theorem on1_ketAbra {W : Type} [Fintype W] [DecidableEq W] (c : W) (m : F2) :
    on1 c (MemEC.ketAbra m) = eraseOp {c} (tState c) (labOf {c} fun _ => m) := by
  ext σ τ
  simp only [on1, eraseOp, MemEC.ketAbra, MemEC.magicAmp, tState, Matrix.of_apply,
    MFSteane.labOf_singleton_eq_iff, Finset.mem_singleton]
  have hl : (labOf {c} σ).val c = σ c := by simp [labOf]
  rw [hl]
  rcases F2.eq_zero_or_eq_one (σ c) with h | h <;> rw [h] <;> split_ifs <;>
    simp_all [div_eq_inv_mul]

/-- The location of the encoder with the magic state as input for a location of
`MemEC.injOp`. -/
noncomputable def tW {X : Type} [DecidableEq X] (b : Fin 7 → X) :
    MemEC.QOp (Fin 7) Unit → WLoc X
  | .inj q => prepT (b q)
  | a => encW b a

/-- The order of the locations of the encoder with the magic state as input. -/
def tOp : ℕ → MemEC.QOp (Fin 7) Unit
  | 0 => .inj 1
  | 1 => .prep 0
  | t => MemEC.injOp t

/-- The encoder with the magic state as input as a list of locations of `MemEC`. -/
theorem tPrepL_eq {X : Type} [DecidableEq X] (b : Fin 7 → X) :
    tPrepL b = (List.range 21).map fun n => tW b (tOp n) :=
  rfl

/-- The preparation of the magic state on the qubit `b q` is the preparation of the magic
state on `q` placed on the qubits `b`. -/
theorem exists_prepT_op {X : Type} [Fintype X] [DecidableEq X] {b : Fin 7 → X}
    (hb : Function.Injective b) (q : Fin 7) (k : (prepT (b q)).fam.idx) :
    ∃ o, (prepT (b q)).fam.op k =
      liftI b ((MemEC.QOp.inj q : MemEC.QOp (Fin 7) Unit).gate () o) := by
  change Lab ({b q} : Finset X) at k
  refine ⟨k.val (b q), ?_⟩
  change eraseOp {b q} (tState (b q)) k =
    liftI b (BlockCode.place1 q (MemEC.ketAbra (k.val (b q))))
  rw [MemEC.liftI_place1 hb]
  conv_lhs => rw [← labOf_singleton_val (b q) k, ← on1_ketAbra, ← piKron_update_one]
  rfl

/-- Every Kraus operator of a location of the encoder with the magic state as input is a Kraus
operator of the location of `MemEC` placed on the qubits `b`. -/
theorem exists_tW_op {X : Type} [Fintype X] [DecidableEq X] {b : Fin 7 → X}
    (hb : Function.Injective b) :
    ∀ (a : MemEC.QOp (Fin 7) Unit), (IsEncOp a ∨ ∃ q, a = .inj q) →
      ∀ k : (tW b a).fam.idx, ∃ o, (tW b a).fam.op k = liftI b (a.gate () o)
  | .prep q, _, k => exists_encW_op (a := .prep q) hb trivial k
  | .had q, _, k => exists_encW_op (a := .had q) hb trivial k
  | .cx q q', _, k => exists_encW_op (a := .cx q q') hb trivial k
  | .inj q, _, k => exists_prepT_op hb q k
  | .meas _ _, h, _ => by rcases h with h | ⟨_, h⟩ <;> cases h
  | .measX _ _, h, _ => by rcases h with h | ⟨_, h⟩ <;> cases h
  | .pauli _ _, h, _ => by rcases h with h | ⟨_, h⟩ <;> cases h
  | .phase _ _, h, _ => by rcases h with h | ⟨_, h⟩ <;> cases h

/-- The `21` locations of the encoder with the magic state as input are preparations, Hadamard
gates, `CNOT`s and the preparation of the magic state. -/
theorem isEncOp_or_tOp {n : ℕ} (hn : n < 21) : IsEncOp (tOp n) ∨ ∃ q, tOp n = .inj q := by
  interval_cases n
  exacts [Or.inr ⟨1, rfl⟩, Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial,
    Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial,
    Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial,
    Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial, Or.inl trivial,
    Or.inl trivial]

/-- **The encoder with the magic state as input composes to `|Ā⟩⟨x|`** up to the nonzero
constant `MemEC.encK`, placed on the qubits `b`. -/
theorem prodUpTo_tPrepL {X : Type} [Fintype X] [DecidableEq X] {b : Fin 7 → X}
    (hb : Function.Injective b) {Y : ℕ → Matrix (X → F2) (X → F2) ℂ}
    (hY : ∀ l < 21, Y l ∈ Set.range ((tPrepL b).getD l (WLoc.idle ∅)).fam.op) :
    ∃ x, prodUpTo Y 21 = liftI b (MemEC.encK • SteaneCh.colOp MemTower.magV x) := by
  have h : ∀ n < 21, ∃ M, Y n = liftI b M ∧ ∃ o, M = (tOp n).gate () o := by
    intro n hn
    have hYn := hY n hn
    rw [tPrepL_eq, MFSteane.getD_map_of_lt _ (by simpa using hn) 0,
      List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_range] at hYn
    obtain ⟨k, hk⟩ := hYn
    obtain ⟨o, ho⟩ := exists_tW_op hb _ (isEncOp_or_tOp hn) k
    exact ⟨_, by rw [← hk, ho], o, rfl⟩
  choose! M hM ho using h
  let M' : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
    fun t => if t = 0 then M 1 else if t = 1 then M 0 else M t
  have hM'o : ∀ t < 21, ∃ o, M' t = (MemEC.injOp t).gate () o := by
    intro t ht
    rcases t with _ | _ | t
    · exact ho 1 (by norm_num)
    · exact ho 0 (by norm_num)
    · exact ho (t + 2) ht
  obtain ⟨x, hx⟩ := MemTower.injGad_eq (fun _ => ()) M' hM'o
  refine ⟨x, ?_⟩
  have hswap : prodUpTo M 21 = prodUpTo M' 21 := by
    rw [show (21 : ℕ) = 2 + 19 from rfl, prodUpTo_add, prodUpTo_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact prodUpTo_congr fun t _ => by
        simp only [M', ite_eq_right (show 2 + t ≠ 0 by omega),
          ite_eq_right (show 2 + t ≠ 1 by omega)]
    · obtain ⟨o0, h0⟩ := ho 0 (by norm_num)
      obtain ⟨o1, h1⟩ := ho 1 (by norm_num)
      simp only [prodUpTo_succ, prodUpTo_zero, Matrix.mul_one, M', ite_eq_right one_ne_zero]
      rw [h0, h1]
      change BlockCode.place1 0 (Matrix.single (0 : F2) (o1 : F2) (1 : ℂ)) *
          BlockCode.place1 1 (MemEC.ketAbra o0) =
        BlockCode.place1 1 (MemEC.ketAbra o0) *
          BlockCode.place1 0 (Matrix.single (0 : F2) (o1 : F2) (1 : ℂ))
      rw [Stab.place1_mul_place1 (by decide), Stab.place1_mul_place1 (by decide)]
      congr 1
      funext c
      split_ifs with h1 h2 <;> simp_all
  rw [prodUpTo_congr hM, MemEC.prodUpTo_liftI' hb, hswap, hx]

/-! ### The encoder on the data wires of a block -/

/-- The data wires of a block are different wires. -/
theorem dW_injective : Function.Injective dW := fun i j h => by
  simpa [dW] using h

/-- **An operator on the data wires of a block with the identity on the workspace** is the
operator placed on the data wires. -/
theorem submatrix_wkEquiv_eq_liftI (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    (Φ ⊗ₖ (1 : Matrix WSb WSb ℂ)).submatrix wkEquiv.symm wkEquiv.symm = liftI dW Φ := by
  ext σ τ
  obtain ⟨⟨d, w⟩, rfl⟩ := wkEquiv.surjective σ
  obtain ⟨⟨d', w'⟩, rfl⟩ := wkEquiv.surjective τ
  have hd : ∀ (d : Fin 7 → F2) (w : WSb), wkEquiv (d, w) ∘ dW = d := fun _ _ => rfl
  have hoff : F2.EqOffRange dW (wkEquiv (d, w)) (wkEquiv (d', w')) ↔ w = w' := by
    constructor
    · intro h
      obtain ⟨a, b, r, x⟩ := w
      obtain ⟨a', b', r', x'⟩ := w'
      have h1 : ∀ c : Fin 3, c ≠ 0 → ∀ i, ∀ j, dW j ≠ Sum.inl (Sum.inl (c, i)) :=
        fun c hc i j hj => hc (by
          simp only [dW, Sum.inl.injEq, Prod.mk.injEq] at hj
          exact hj.1.symm)
      simp only [Prod.mk.injEq]
      refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun q => ?_, funext fun q => ?_⟩
      · simpa [wkEquiv, gl] using h _ (h1 1 (by decide) i)
      · simpa [wkEquiv, gl] using h _ (h1 2 (by decide) i)
      · exact h (Sum.inl (Sum.inr q)) fun j hj => by simp [dW] at hj
      · exact h (Sum.inr q) fun j hj => by simp [dW] at hj
    · rintro rfl b hb
      rcases b with (⟨c, i⟩ | ρ) | x
      · have hc : c ≠ 0 := fun h => hb i (by simp [dW, h])
        change gl d _ _ (c, i) = gl d' _ _ (c, i)
        simp [gl, hc]
      · rfl
      · rfl
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
    liftI, of_apply, hd, hd, Matrix.one_apply]
  by_cases h : w = w'
  · rw [ite_eq_left h, ite_eq_left (hoff.2 h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt hoff.1 h), mul_zero]

/-- A product of operators equal to the identity from the step `n` on is the product of the
first `n` operators. -/
theorem prodUpTo_eq_of_forall_eq_one {L : Type} [Fintype L] [DecidableEq L]
    {Y : ℕ → Matrix L L ℂ} {n : ℕ} :
    ∀ m, n ≤ m → (∀ l, n ≤ l → l < m → Y l = 1) → prodUpTo Y m = prodUpTo Y n
  | 0, h, _ => by rw [Nat.le_zero.1 h]
  | m + 1, h, hY => by
    rcases Nat.lt_or_ge m n with hm | hm
    · rw [show n = m + 1 by omega]
    · rw [prodUpTo_succ, hY m hm (by omega), Matrix.one_mul,
        prodUpTo_eq_of_forall_eq_one m hm fun l h1 h2 => hY l h1 (by omega)]

/-- The Kraus operators of the padding after the encoder are the identity. -/
theorem eq_one_of_mem_range_tPrepL {X : Type} [Fintype X] [DecidableEq X] {b : Fin 7 → X}
    {l : ℕ} (hl : 21 ≤ l) {M : Matrix (X → F2) (X → F2) ℂ}
    (hM : M ∈ Set.range ((tPrepL b).getD l (WLoc.idle ∅)).fam.op) : M = 1 := by
  rw [List.getD_eq_default _ _ (by rwa [length_tPrepL])] at hM
  obtain ⟨s, rfl⟩ := hM
  exact (Matrix.one_mul _).trans (projOn_empty s)

/-- **Products of Kraus operators of the encoder with the magic state as input**, over at least
its length, are multiples of `|Ā⟩⟨x|` placed on the qubits `b`. -/
theorem mem_prodSet_tPrepL {X : Type} [Fintype X] [DecidableEq X] {b : Fin 7 → X}
    (hb : Function.Injective b) {n : ℕ} (hn : 21 ≤ n) {M : Matrix (X → F2) (X → F2) ℂ}
    (hM : M ∈ prodSet (fun l => Set.range ((tPrepL b).getD l (WLoc.idle ∅)).fam.op) n) :
    ∃ x, M = liftI b (MemEC.encK • SteaneCh.colOp MemTower.magV x) := by
  obtain ⟨Y, hY, rfl⟩ := hM
  obtain ⟨x, hx⟩ := prodUpTo_tPrepL hb fun l hl => hY l (by omega)
  refine ⟨x, ?_⟩
  rw [prodUpTo_eq_of_forall_eq_one n hn fun l h1 h2 => eq_one_of_mem_range_tPrepL h1 (hY l h2),
    hx]

/-- An operator times `|ζ⟩⟨x|` is `|Φ ζ⟩⟨x|`. -/
theorem mul_ketBra (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (ζ : (Fin 7 → F2) → ℂ)
    (x : Fin 7 → F2) : Φ * SteaneCh.colOp ζ x = SteaneCh.colOp (Φ *ᵥ ζ) x := by
  ext w v
  by_cases h : v = x <;> simp [SteaneCh.colOp, Matrix.mul_apply, mulVec, dotProduct, h]

/-- **The data wires of an operator whose environment slices are products of the encoder with
the magic state as input are fixed by every operator of the data wires fixing `|Ā⟩`.** -/
theorem kron_mul_eq_of_esl_tPrepL {Eb : Type} [Fintype Eb] [DecidableEq Eb] {n : ℕ}
    (hn : 21 ≤ n) {N0 : Matrix (Reg2 × (ECQ2 → Eb)) (Reg2 × (ECQ2 → Eb)) ℂ}
    (hsl : ∀ e e', EnvSlice.esl e e' N0 ∈ Submodule.span ℂ
      (prodSet (fun l => Set.range ((tPrepL dW).getD l (WLoc.idle ∅)).fam.op) n))
    {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (hΦ : Φ *ᵥ MemTower.magV = MemTower.magV) :
    ((Φ ⊗ₖ (1 : Matrix WSb WSb ℂ)).submatrix wkEquiv.symm wkEquiv.symm ⊗ₖ
      (1 : Matrix (ECQ2 → Eb) (ECQ2 → Eb) ℂ)) * N0 = N0 := by
  refine EnvSlice.esl_ext fun e e' => ?_
  rw [EnvSlice.esl_kron_one_mul, submatrix_wkEquiv_eq_liftI]
  have h := hsl e e'
  generalize EnvSlice.esl e e' N0 = M at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := mem_prodSet_tPrepL dW_injective hn hy
    rw [← liftI_mul dW_injective, Matrix.mul_smul, mul_ketBra, hΦ]
  | zero => exact Matrix.mul_zero _
  | add y z _ _ hy hz => rw [Matrix.mul_add, hy, hz]
  | smul c y _ hy => rw [Matrix.mul_smul, hy]

/-! ### The preparation of a magic state on one block -/

/-- **A logical operator of the code of a qubit with the environments, pulled back**, is the
logical operator of the Steane code on the data wires. -/
theorem mfCode_conj_logOp {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb)
    (L : Matrix F2 F2 ℂ) :
    ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).Dᴴ *
        (L ⊗ₖ (1 : Matrix (MRb × (ECQ2 → Eb)) (MRb × (ECQ2 → Eb)) ℂ)) *
        ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).D =
      (MemTower.phiL (L.submatrix (Equiv.funUnique (Fin 1) F2) (Equiv.funUnique (Fin 1) F2)) ⊗ₖ
        (1 : Matrix WSb WSb ℂ)).submatrix wkEquiv.symm wkEquiv.symm ⊗ₖ
        (1 : Matrix (ECQ2 → Eb) (ECQ2 → Eb) ℂ) := by
  rw [MemTower.envExt_conj_log,
    show mfCodeOf false = (MemTower.sCodeF.envExt WSb wk0).reindexY wkEquiv.symm from rfl,
    BlockCode.reindexY_conj, MemTower.envExt_conj_log, MemTower.sCodeF_conj_log]
  rfl

section Block

variable {B Y Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Rb]
  [DecidableEq Rb]

/-- **An operator of a block whose decoded output is the magic state `|A⟩`** is a sum over the
logical input values `m` of `|A⟩⟨m|` times operators on the syndrome register. -/
theorem eq_sum_ketAbra_kron {Y0 : Matrix (F2 × Rb) (F2 × Rb) ℂ}
    (h : (MemTower.projA ⊗ₖ (1 : Matrix Rb Rb ℂ)) * Y0 = Y0) :
    Y0 = ∑ m : F2, MemEC.ketAbra m ⊗ₖ
      Matrix.of fun r r' => ∑ l, star (MemEC.magicAmp l) * Y0 (l, r) (m, r') := by
  conv_lhs => rw [← h]
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, MemEC.ketAbra, MemTower.projA_apply, of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **A preparation of the magic state on one block from its decoded output** (Gottesman,
Definitions 10.10, 10.11): an operator on the block `q` whose decoded output is the magic state
`|A⟩` on the logical qubit and passes the `0`-filter satisfies the gate propagation and
correctness properties of the preparation of `q` in the magic state with no fault. -/
theorem isGaCoh_place1_prepT (Q : B → BlockCode Y F2 Rb) (q : B) (N0 : Matrix Y Y ℂ)
    (hA : (Q q).Dᴴ * (MemTower.projA ⊗ₖ (1 : Matrix Rb Rb ℂ)) * (Q q).D * N0 = N0)
    (hF : (Q q).Dᴴ * ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q q).filt 0) * (Q q).D * N0 = N0) :
    BlockCode.IsGaCoh Q 1 {q} (prepT q).fam (BlockCode.place1 q N0) 0 := by
  set Y0 := (Q q).D * N0 * (Q q).Dᴴ with hY0
  have hX : BlockCode.fDec Q * BlockCode.place1 q N0 * (BlockCode.fDec Q)ᴴ =
      (BlockCode.place1 q Y0).submatrix (BlockCode.pairEquiv B F2 Rb).symm
        (BlockCode.pairEquiv B F2 Rb).symm := by
    rw [BlockCode.fDec_conj, BlockCode.piKron_place1_conj fun c => (Q c).D_unitary]
  let G' : KFam (B → F2) := ⟨F2, fun m => BlockCode.place1 q (MemEC.ketAbra m)⟩
  have key : BlockCode.IsGaCoh Q 1 {q} G' (BlockCode.place1 q N0) 0 := by
    refine ⟨BlockCode.isSupportedOn_place1 q N0, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [Finset.sum_singleton] at hr ⊢
      have hF' : ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q q).filt 0) * Y0 = Y0 := mul_D_conj_eq (Q q) hF
      have hs : ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q q).filt (r q + 0)) * Y0 = Y0 := by
        conv_lhs => rw [← hF']
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
          (Q q).filt_mono _ _ (by omega), hF']
      rw [hX, one_kronecker_fFilt_singleton, submatrix_mul_equiv, BlockCode.place1_mul, hs]
    · have hY : Y0 = ∑ m : F2, MemEC.ketAbra m ⊗ₖ Matrix.of fun r r' =>
          ∑ l, star (MemEC.magicAmp l) * Y0 (l, r) (m, r') :=
        eq_sum_ketAbra_kron (mul_D_conj_eq (Q q) hA)
      refine ⟨fun m => BlockCode.place1 q (Matrix.of fun r r' =>
        ∑ l, star (MemEC.magicAmp l) * Y0 (l, r) (m, r')) * BlockCode.fFilt Q {q} r, ?_⟩
      rw [hX]
      conv_lhs => rw [hY, place1_sum, Matrix.submatrix_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← BlockCode.place1_kronecker_place1, ← mul_kronecker_mul, Matrix.mul_one]
  refine key.of_spanLE fun m => Submodule.subset_span ⟨labOf {q} fun _ => m, ?_⟩
  change eraseOp {q} (tState q) (labOf {q} fun _ => m) = BlockCode.place1 q (MemEC.ketAbra m)
  rw [BlockCode.place1, piKron_update_one, on1_ketAbra]

end Block

variable {W : Type}

/-- **The gadget of the preparation of the qubit `a` in the magic state** (Gottesman,
Sections 13.5, 15.3.1): the encoder with input `T|+⟩` on the data wires of the block of
`a`. -/
noncomputable def tPrepG (a : W) : List (WLoc (W × ECQ2)) :=
  tPrepL fun i => (a, dW i)

/-- The locations of the gadget of a preparation of a magic state are the locations of the
encoder on the data wires of a block, placed on the block of the qubit. -/
theorem tPrepG_getD (a : W) (l : ℕ) :
    (tPrepG a).getD l (WLoc.idle ∅) =
      ((tPrepL dW).getD l (WLoc.idle ∅)).map (Function.Embedding.sectR a ECQ2) := by
  have h : tPrepG a = (tPrepL dW).map (WLoc.map (Function.Embedding.sectR a ECQ2)) := rfl
  rw [h, getD_map_wlocMap]

variable [Fintype W] [DecidableEq W]

/-- **The gadget of the preparation of a magic state is correct without faults** (Gottesman,
Definitions 10.17, 10.18 with Sections 13.5, 15.3.1): for every environment and every family
of Kraus operators on the locations of the gadget, block local and ideal up to operators
diagonal in the bits they read, every Kraus operator of the chain satisfies the gate
propagation and correctness properties, with no fault, for the preparation of the qubit `a`
in the state `T|+⟩`. -/
theorem gadOK0_prepT {bit : W → Bool} {a : W} (ha : bit a = false)
    {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × ECQ2 → Eb)
    (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb))) (a0 : ℕ)
    (h1 : ∀ l ≤ (mfGad W).M, ∀ x,
      IsBlockLocal ((f (a0 + l)).op x) ((tPrepG a).getD l (WLoc.idle ∅)).supp)
    (h2 : ∀ l ≤ (mfGad W).M,
      KFam.CohIdealOn ((tPrepG a).getD l (WLoc.idle ∅)).fam (f (a0 + l)))
    (p : (KFam.chain f a0 ((mfGad W).M + 1)).idx) :
    BlockCode.IsGaCoh (envCodes mfCode.code bit e) 1 (prepT a).supp (prepT a).fam
      (CompiledEC.gOp ((KFam.chain f a0 ((mfGad W).M + 1)).op p)) 0 := by
  set g0 : W → (ECQ2 → F2) × (ECQ2 → Eb) := fun c => (0, fun x => e (c, x))
  have hloc : ∀ l ≤ (mfGad W).M, ∀ x, IsBlockLocal ((f (a0 + l)).op x)
      ({a} ×ˢ ((tPrepL dW).getD l (WLoc.idle ∅)).supp) := by
    intro l hl x
    have h := h1 l hl x
    rwa [tPrepG_getD, WLoc.supp_map, ← Finset.singleton_product] at h
  have hsupp : ∀ i < (mfGad W).M + 1, ∀ x,
      Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb))
        (CompiledEC.gOp ((f (a0 + i)).op x)) {a} := fun i hi x =>
    CompiledEC.isSupportedOn_gOp (hloc i (by omega) x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := CompiledEC.res_chain a g0 f a0 _ hsupp _ le_rfl p
  have hsl : ∀ e1 e2, EnvSlice.esl e1 e2
      ((KFam.chain (fun l => CompiledEC.resK a g0 (f l)) a0 ((mfGad W).M + 1)).op p') ∈
        Submodule.span ℂ (prodSet (fun l => Set.range ((tPrepL dW).getD l (WLoc.idle ∅)).fam.op)
          ((mfGad W).M + 1)) := by
    refine esl_chain_mem (fun l => CompiledEC.resK a g0 (f l)) a0 _ ((mfGad W).M + 1)
      (fun l hl k e1 e2 => ?_) ((mfGad W).M + 1) le_rfl p'
    have hc := h2 l (by omega)
    rw [tPrepG_getD] at hc
    obtain ⟨A, hA⟩ := WSpec.cohIdealOn_resK a g0
      (KFam.CohIdealOn.of_spanLE hc (WLoc.spanLE_map_liftK _ _)) k
    rw [hA, esl_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [EnvSlice.esl_kron]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  have hn : 21 ≤ (mfGad W).M + 1 := by
    change 21 ≤ vList.length + 112 + 1
    omega
  have hQ : envCodes mfCode.code bit e a =
      (mfCodeOf false).envExt (ECQ2 → Eb) fun x => e (a, x) := by
    rw [envCodes, ha]
    rfl
  rw [(CompiledEC.eq_place1_res hs g0).trans (congrArg (BlockCode.place1 a) hres)]
  refine isGaCoh_place1_prepT _ a _ ?_ ?_
  · rw [hQ, mfCode_conj_logOp]
    exact kron_mul_eq_of_esl_tPrepL hn hsl MemTower.phiL_projA_mulVec_magV
  · rw [hQ, mfCode_conj_filt]
    exact kron_mul_eq_of_esl_tPrepL hn hsl (MemTower.phiF_mulVec_magV 0)

end MFGad

end HilbertMB
