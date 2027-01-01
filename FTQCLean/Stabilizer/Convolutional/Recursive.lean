/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.LogicalEncoder
import FTQCLean.Stabilizer.Convolutional.Encoding
import FTQCLean.Stabilizer.Convolutional.StateDiagram

/-!
# No quantum convolutional encoder is both recursive and non-catastrophic

This file applies the theorem of `Stabilizer/Convolutional/StateDiagram.lean` to Clifford encoders.
Gottesman remarks at the start of Section 9.2 that no quantum convolutional code has all the good
properties of the classical ones. The theorem behind the remark, due to Poulin, Tillich and
Ollivier, says that a recursive quantum convolutional encoder is catastrophic. The constituent codes
of a classical turbo code are chosen recursive and non-catastrophic; no quantum encoder is both
(`StateDiagram.not_recursive_and_not_catastrophic`).

**The encoder** is a Clifford circuit `C`, the seed, applied again and again. The seed acts on a
memory register `μ`, on the logical qubits `κ` and on the ancillas `σ` of one block. Consecutive
applications share the memory and use fresh logical qubits and ancillas (`StateDiagram.encCirc`,
with `N * |C|` gates for `N` blocks). The memory and the output that the state diagram computes are
those of this circuit (`StateDiagram.encCirc_apply`).

**Overlapping windows.** In Definition 9.3 a step acts on the `t` most recent qubits, which are the
last `t - r` qubits of the previous step and `r` new ones. This is `Convolutional.Frame`, with
windows of `m + 1` blocks. Such an encoder is the repeated application of a seed whose memory is
`m` blocks (`Frame.seed`, `Frame.enc_eq_state`), so the theorem holds for the encoders of
Definition 9.3 (`Frame.not_recursive_and_not_catastrophic`).

**Consequence for the distance.** In a non-catastrophic encoder every logical operator on the first
block has a representative whose weight is bounded for all lengths of the code
(`StateDiagram.exists_weight_encCirc_le`).

**An example** (`StateDiagram.Example`). A seed with four gates, two memory qubits, one logical
qubit and one ancilla has infinite response, so the theorem is not empty; the encoder is
catastrophic.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 9.2, p. 146, Definition 9.3 and Figure 9.2; D. Poulin, J.-P. Tillich and H. Ollivier,
*Quantum serial turbo-codes*, arXiv:0712.2888, the theorem that recursive encoders are
catastrophic.

## Main definitions

* `StateDiagram.seedMap`: the action of a Clifford operation on Pauli operators modulo phases, as
  a seed.
* `StateDiagram.wires`, `StateDiagram.encCirc`: the encoder of `N` blocks as a circuit.
* `StateDiagram.Example.circ`, `StateDiagram.Example.U`: the seed of the example.
* `Frame.memWires`, `Frame.seed`: the seed of an encoder with overlapping windows.

## Main statements

* `StateDiagram.encCirc_apply`: the circuit computes `StateDiagram.state` and
  `StateDiagram.output`.
* `StateDiagram.isCatastrophic_seedMap`: **recursive encoders are catastrophic**.
* `StateDiagram.not_recursive_and_not_catastrophic`, `Frame.not_recursive_and_not_catastrophic`:
  **no encoder is recursive and non-catastrophic**.
* `StateDiagram.exists_weight_encCirc_le`: logical operators of bounded weight.
* `StateDiagram.Example.hasInfiniteResponse`: an encoder with infinite response.
* `Frame.enc_eq_state`: the encoder of Definition 9.3 is the repeated seed.
-/

open Module Symp CliffordRelabel

noncomputable section

namespace Convolutional

namespace StateDiagram

/-! ### The encoder as a Clifford circuit -/

section Circuit

variable {μ κ σ : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

/-- The action of a Clifford operation on the Pauli operators modulo phases, as the seed of a
convolutional encoder. -/
def seedMap (φ : PauliAut (μ ⊕ (κ ⊕ σ))) : Symp (μ ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp (μ ⊕ (κ ⊕ σ)) F2 :=
  Matrix.mulVecLin φ.symplecticMatrix

theorem seedMap_toSymp (φ : PauliAut (μ ⊕ (κ ⊕ σ))) (P : Pauli (μ ⊕ (κ ⊕ σ))) :
    seedMap φ P.toSymp = (φ P).toSymp :=
  (φ.toSymp_apply P).symm

theorem form_seedMap (φ : PauliAut (μ ⊕ (κ ⊕ σ))) (v w : Symp (μ ⊕ (κ ⊕ σ)) F2) :
    form (seedMap φ v) (seedMap φ w) = form v w :=
  (mem_symplecticGroup_iff _).1 φ.symplecticMatrix_mem v w

/-- The wires of the `i`-th application of the seed: the memory and the block `i`. -/
def wires {N : ℕ} (i : Fin N) : μ ⊕ (κ ⊕ σ) ↪ μ ⊕ (Fin N × (κ ⊕ σ)) :=
  (Function.Embedding.refl μ).sumMap ⟨Prod.mk i, Prod.mk_right_injective i⟩

/-- **The encoder of `N` blocks**: the seed `C` is applied to the memory and the block `0`, then to
the memory and the block `1`, and so on. -/
def encCirc (C : CliffordCircuit (μ ⊕ (κ ⊕ σ))) (N : ℕ) :
    CliffordCircuit (μ ⊕ (Fin N × (κ ⊕ σ))) :=
  (List.finRange N).flatMap fun i => mapCirc (wires i) C

omit [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- The size of the encoder is linear in the number of blocks. -/
theorem length_encCirc (C : CliffordCircuit (μ ⊕ (κ ⊕ σ))) (N : ℕ) :
    (encCirc C N).length = N * C.length := by
  simp [encCirc, List.length_flatMap]

/-- One application of the seed: the memory and the block `i` change by the seed, the other blocks
do not change. -/
theorem apply_mapCirc_wires (C : CliffordCircuit (μ ⊕ (κ ⊕ σ))) {N : ℕ} (i : Fin N)
    (P : Pauli (μ ⊕ (Fin N × (κ ⊕ σ)))) :
    sumElim (fst (CliffordCircuit.apply (mapCirc (wires i) C) P).toSymp)
        (block i (snd (CliffordCircuit.apply (mapCirc (wires i) C) P).toSymp)) =
      seedMap C.toPauliAut (sumElim (fst P.toSymp) (block i (snd P.toSymp))) ∧
    ∀ j, j ≠ i → block j (snd (CliffordCircuit.apply (mapCirc (wires i) C) P).toSymp) =
      block j (snd P.toSymp) := by
  have hcomap : ∀ v : Symp (μ ⊕ (Fin N × (κ ⊕ σ))) F2,
      sumElim (fst v) (block i (snd v)) = comap (wires i) v := fun v => by
    funext j
    rcases j with (j | j) | (j | j) <;> rfl
  have hself : ∀ Q : Pauli (μ ⊕ (κ ⊕ σ)), comap (wires i) (extP (wires i) Q).toSymp = Q.toSymp :=
    fun Q => by
      funext j
      rcases j with j | j <;> exact extend_apply_emb _ _ _
  have hoff : ∀ j, j ≠ i → ∀ Q : Pauli (μ ⊕ (κ ⊕ σ)),
      block j (snd (extP (wires i) Q).toSymp) = 0 := fun j hj Q => by
    have h : ∀ u k, wires i k ≠ (Sum.inr (j, u) : μ ⊕ (Fin N × (κ ⊕ σ))) := by
      rintro u (k | k) h
      · exact absurd h (by simp [wires])
      · exact hj (congrArg Prod.fst (Sum.inr.inj h)).symm
    funext u
    rcases u with u | u <;> exact extend_apply_of_not _ (h u)
  have hP : (comapP (wires i) P).toSymp = comap (wires i) P.toSymp := by
    funext j
    rcases j with j | j <;> rfl
  rw [toSymp_mapCirc_apply]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hcomap, hcomap, map_add, map_sub, hself, hself, ← CliffordCircuit.toPauliAut_apply,
      ← seedMap_toSymp, hP, sub_self, zero_add]
  · simp only [map_add, map_sub, hoff j hj, sub_zero, add_zero]

/-- **The circuit of the encoder computes `state` and `output`.** Let the input `P` be the operator
`M` on the memory, `L i` on the logical qubits and the `Z` operators at the ones of `s i` on the
ancillas of the block `i`. Then the encoder leaves `state U M L s N` on the memory and
`output U M L s i` on the block `i`, where `U` is the action of the seed. -/
theorem encCirc_apply (C : CliffordCircuit (μ ⊕ (κ ⊕ σ))) (N : ℕ) (M : Symp μ F2)
    (L : ℕ → Symp κ F2) (s : ℕ → σ → F2) (P : Pauli (μ ⊕ (Fin N × (κ ⊕ σ))))
    (hM : fst P.toSymp = M)
    (hP : ∀ i : Fin N, block i (snd P.toSymp) = sumElim (L i) (mk 0 (s i))) :
    fst ((encCirc C N).apply P).toSymp = state (seedMap C.toPauliAut) M L s N ∧
      ∀ i : Fin N, block i (snd ((encCirc C N).apply P).toSymp) =
        output (seedMap C.toPauliAut) M L s i := by
  have key : ∀ n, n ≤ N →
      let Q := CliffordCircuit.apply (((List.finRange N).take n).flatMap
        fun i => mapCirc (wires i) C) P
      fst Q.toSymp = state (seedMap C.toPauliAut) M L s n ∧
        ∀ i : Fin N, block i (snd Q.toSymp) = if (i : ℕ) < n then
          output (seedMap C.toPauliAut) M L s i else sumElim (L i) (mk 0 (s i)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨hM, fun i => hP i⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hlen : n < (List.finRange N).length := by simpa using hn
      rw [List.take_succ_eq_append_getElem hlen, List.flatMap_append, List.flatMap_singleton,
        List.getElem_finRange]
      set Q := CliffordCircuit.apply (((List.finRange N).take n).flatMap
        fun i => mapCirc (wires i) C) P
      set i₀ : Fin N := Fin.cast (by simp) ⟨n, hlen⟩
      have hi₀ : (i₀ : ℕ) = n := rfl
      have happ : CliffordCircuit.apply (((List.finRange N).take n).flatMap
          (fun i => mapCirc (wires i) C) ++ mapCirc (wires i₀) C) P =
          CliffordCircuit.apply (mapCirc (wires i₀) C) Q := List.foldl_append
      rw [happ]
      obtain ⟨h3, h4⟩ := apply_mapCirc_wires C i₀ Q
      have h5 : seedMap C.toPauliAut (sumElim (fst Q.toSymp) (block i₀ (snd Q.toSymp))) =
          seedMap C.toPauliAut (input (state (seedMap C.toPauliAut) M L s n) (L n) (s n)) := by
        rw [h1, h2, ite_eq_right (by omega), hi₀, input]
      rw [h5] at h3
      refine ⟨?_, fun i => ?_⟩
      · exact (fst_sumElim _ _).symm.trans (congrArg fst h3)
      · by_cases hi : i = i₀
        · subst hi
          rw [ite_eq_left (by omega), hi₀]
          exact (snd_sumElim _ _).symm.trans (congrArg snd h3)
        · have : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
          rw [h4 i hi, h2]
          congr 1
          simp only [eq_iff_iff]
          omega
  obtain ⟨h1, h2⟩ := key N le_rfl
  rw [List.take_of_length_le (by simp)] at h1 h2
  exact ⟨h1, fun i => (h2 i).trans (ite_eq_left i.isLt)⟩

/-- **Recursive quantum convolutional encoders are catastrophic** (Poulin, Tillich and Ollivier),
for a seed given by a Clifford operation. -/
theorem isCatastrophic_seedMap [Nonempty κ] (φ : PauliAut (μ ⊕ (κ ⊕ σ)))
    (h : HasInfiniteResponse (seedMap φ)) : IsCatastrophic (seedMap φ) :=
  isCatastrophic_of_hasInfiniteResponse (form_seedMap φ) h

/-- **No quantum convolutional encoder has both good properties of the classical ones** (Gottesman,
Section 9.2, p. 146): for no Clifford seed is the encoder recursive and non-catastrophic. -/
theorem not_recursive_and_not_catastrophic [Nonempty κ] (φ : PauliAut (μ ⊕ (κ ⊕ σ))) :
    ¬(HasInfiniteResponse (seedMap φ) ∧ ¬IsCatastrophic (seedMap φ)) :=
  not_hasInfiniteResponse_and_not_isCatastrophic (form_seedMap φ)

/-- **Logical operators of bounded weight.** In a non-catastrophic encoder every logical operator
`L` on the first block has a constant `w` such that for every number `N` of blocks the encoder
sends some input, `L` on the logical qubits of the first block, `I` on the memory and on the other
logical qubits, and operators made of `I` and `Z` on the ancillas, to an operator of weight at most
`w` on the blocks. As the memory has a fixed number of qubits, the distance of the code stays
bounded when its length grows; this consequence is not stated here. -/
theorem exists_weight_encCirc_le (C : CliffordCircuit (μ ⊕ (κ ⊕ σ)))
    (hC : ¬IsCatastrophic (seedMap C.toPauliAut)) (L : Symp κ F2) :
    ∃ w : ℕ, ∀ N : ℕ, ∃ P : Pauli (μ ⊕ (Fin N × (κ ⊕ σ))), fst P.toSymp = 0 ∧
      (∀ i : Fin N, ∃ s : σ → F2,
        block i (snd P.toSymp) = sumElim (if (i : ℕ) = 0 then L else 0) (mk 0 s)) ∧
      weight (snd ((encCirc C N).apply P).toSymp) ≤ w := by
  obtain ⟨s, N₀, hs⟩ := exists_finite_response (form_seedMap C.toPauliAut) hC L
  set U := seedMap C.toPauliAut
  refine ⟨∑ i ∈ Finset.range N₀, weight (output U 0 (Pi.single 0 L) s i), fun N => ?_⟩
  let v : Symp (Fin N × (κ ⊕ σ)) F2 :=
    mk (fun q => x (sumElim ((Pi.single 0 L : ℕ → Symp κ F2) q.1) (mk 0 (s q.1))) q.2)
      (fun q => z (sumElim ((Pi.single 0 L : ℕ → Symp κ F2) q.1) (mk 0 (s q.1))) q.2)
  have hv : ∀ i : Fin N, block i v =
      sumElim ((Pi.single 0 L : ℕ → Symp κ F2) i) (mk 0 (s i)) := fun i => by
    funext u
    rcases u with u | u <;> rfl
  refine ⟨Pauli.ofSymp (sumElim 0 v), by simp, fun i => ⟨s i, ?_⟩, ?_⟩
  · rw [GenPauli.toSymp_ofSymp, snd_sumElim, hv, Pi.single_apply]
  · have h := (encCirc_apply C N 0 (Pi.single 0 L) s (Pauli.ofSymp (sumElim 0 v)) (by simp)
      fun i => by rw [GenPauli.toSymp_ofSymp, snd_sumElim, hv]).2
    rw [weight_eq_sum_block, Finset.sum_congr rfl fun i _ => congrArg weight (h i),
      Fin.sum_univ_eq_sum_range fun i => weight (output U 0 (Pi.single 0 L) s i)]
    refine (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left N N₀))).trans
      (Finset.sum_subset (Finset.range_mono (le_max_right N N₀)) fun i _ hi => ?_).ge
    rw [(hs i (by simpa using hi)).2, weight_zero]

end Circuit

/-! ### An encoder with infinite response -/

namespace Example

/-- The seed of the example, with a memory of two qubits, one logical qubit and one ancilla: a
controlled-NOT from the memory qubit `1` to the logical qubit, a Hadamard gate on the memory qubit
`1`, a controlled-NOT from the logical qubit to the memory qubit `0` and one from the memory qubit
`0` to the ancilla. -/
def circ : CliffordCircuit (Fin 2 ⊕ (Unit ⊕ Unit)) :=
  [.CNOT (.inl 1) (.inr (.inl ())) (by simp), .H (.inl 1),
    .CNOT (.inr (.inl ())) (.inl 0) (by simp), .CNOT (.inl 0) (.inr (.inr ())) (by simp)]

/-- The seed of the example, on Pauli operators modulo phases. -/
def U : Symp (Fin 2 ⊕ (Unit ⊕ Unit)) F2 →ₗ[F2] Symp (Fin 2 ⊕ (Unit ⊕ Unit)) F2 :=
  seedMap circ.toPauliAut

theorem U_apply (v : Symp (Fin 2 ⊕ (Unit ⊕ Unit)) F2) :
    U v = (circ.apply (Pauli.ofSymp v)).toSymp := by
  rw [U, ← CliffordCircuit.toPauliAut_apply, ← seedMap_toSymp, GenPauli.toSymp_ofSymp]

variable (M : Symp (Fin 2) F2) (L : Symp Unit F2) (s : Unit → F2)

theorem next_x0 : next U M L s (.inl 0) = M (.inl 0) + (L (.inl ()) + M (.inl 1)) := by
  rw [next, U_apply]
  rfl

theorem next_x1 : next U M L s (.inl 1) = M (.inr 1) + L (.inr ()) := by
  rw [next, U_apply]
  rfl

theorem next_z1 : next U M L s (.inr 1) = M (.inl 1) := by
  rw [next, U_apply]
  rfl

theorem phys_x0 : phys U M L s (.inl (.inl ())) = L (.inl ()) + M (.inl 1) := by
  rw [phys, U_apply]
  rfl

theorem phys_x1 :
    phys U M L s (.inl (.inr ())) = 0 + (M (.inl 0) + (L (.inl ()) + M (.inl 1))) := by
  rw [phys, U_apply]
  rfl

/-- The memory operators `I ⊗ I` and `Z ⊗ I`, which the ancillas can produce. -/
def Quiet : Prop := M (.inl 0) = 0 ∧ M (.inl 1) = 0 ∧ M (.inr 1) = 0

theorem quiet_next_iff : Quiet (next U M 0 s) ↔ Quiet M := by
  rw [Quiet, next_x0, next_x1, next_z1, Quiet]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h3] at h1
    exact ⟨by simpa using h1, h3, by simpa using h2⟩
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

theorem not_quiet_next (hM : Quiet M) (hL : weight L = 1) : ¬Quiet (next U M L s) := by
  rw [Quiet, next_x0, next_x1, next_z1]
  rintro ⟨h1, h2, -⟩
  obtain ⟨h3, h4, h5⟩ := hM
  have h0 : L = 0 := by
    funext j
    rcases j with ⟨⟩ | ⟨⟩
    · simpa [h3, h4] using h1
    · simpa [h5] using h2
  simp [h0] at hL

theorem phys_ne_zero (hM : ¬Quiet M) (h : phys U M 0 s = 0) (s' : Unit → F2) :
    phys U (next U M 0 s) 0 s' ≠ 0 := by
  intro h'
  have h1 := phys_x0 M 0 s
  have h2 := phys_x1 M 0 s
  have h3 := phys_x0 (next U M 0 s) 0 s'
  rw [h] at h1 h2
  rw [h', next_x1] at h3
  simp only [Pi.zero_apply, zero_add, add_zero] at h1 h2 h3
  rw [← h1, add_zero] at h2
  exact hM ⟨h2.symm, h1.symm, h3.symm⟩

/-- **An encoder with infinite response.** In the example a logical operator of weight one has a
response of infinite weight, whatever the `Z` operators on the ancillas are: after it the memory is
never again `I ⊗ I` or `Z ⊗ I`, and then no two consecutive blocks have a trivial output. -/
theorem hasInfiniteResponse : HasInfiniteResponse U := by
  intro L s i hL hj
  have h1 : ∀ j, j ≤ i → Quiet (state U 0 L s j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨rfl, rfl, rfl⟩
    | succ j ih =>
      intro h
      rw [state, hj j (by omega), quiet_next_iff]
      exact ih (by omega)
  have h2 : ∀ j, i < j → ¬Quiet (state U 0 L s j) := by
    intro j h
    induction j, h using Nat.le_induction with
    | base => exact not_quiet_next _ _ _ (h1 i le_rfl) hL
    | succ j h ih =>
      rw [state, hj j (by omega), quiet_next_iff]
      exact ih
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  have hlt : i < max N i + 1 := by omega
  by_cases h : output U 0 L s (max N i + 1) = 0
  · refine ⟨max N i + 2, ?_, by omega⟩
    rw [output, hj _ (by omega)] at h
    change output U 0 L s (max N i + 1 + 1) ≠ 0
    rw [output, state, hj (max N i + 1) (by omega), hj (max N i + 1 + 1) (by omega)]
    exact phys_ne_zero _ _ (h2 _ hlt) h _
  · exact ⟨max N i + 1, h, by omega⟩

/-- The example is catastrophic, as it has to be. -/
theorem isCatastrophic : IsCatastrophic U :=
  isCatastrophic_seedMap _ hasInfiniteResponse

end Example

end StateDiagram

/-! ### Encoders with overlapping windows -/

namespace Frame

open StateDiagram
open scoped AddMonoidAlgebra

variable {ι κ σ : Type*} [Fintype ι] {m : ℕ}

/-- The wires of a window of `m + 1` blocks as `m` memory blocks and one more block, whose
positions are given by `f`; the qubits of the block are divided by `e` into logical qubits and
ancillas. -/
def memWires (f : Fin m ⊕ Unit ≃ Fin (m + 1)) (e : κ ⊕ σ ≃ ι) :
    (Fin m × ι) ⊕ (κ ⊕ σ) ≃ Fin (m + 1) × ι :=
  (((Equiv.refl _).sumCongr (e.trans (Equiv.uniqueProd ι Unit).symm)).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans (f.prodCongr (Equiv.refl ι))

/-- At the input of a step the memory is the first `m` blocks and the new block is the last one. -/
def inPos (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
  (Equiv.optionEquivSumPUnit (Fin m)).symm.trans finSuccEquivLast.symm

/-- At the output of a step the block that is sent is the first one and the memory is the last `m`
blocks. -/
def outPos (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
  (Equiv.optionEquivSumPUnit (Fin m)).symm.trans (finSuccEquiv m).symm

@[simp] theorem inPos_inl (b : Fin m) : inPos m (Sum.inl b) = b.castSucc := by simp [inPos]

@[simp] theorem inPos_inr (u : Unit) : inPos m (Sum.inr u) = Fin.last m := by simp [inPos]

@[simp] theorem outPos_inl (b : Fin m) : outPos m (Sum.inl b) = b.succ := by simp [outPos]

@[simp] theorem outPos_inr (u : Unit) : outPos m (Sum.inr u) = 0 := by simp [outPos]

omit [Fintype ι] in
theorem block_reindex_inl (f : Fin m ⊕ Unit ≃ Fin (m + 1)) (e : κ ⊕ σ ≃ ι)
    (u : Symp ((Fin m × ι) ⊕ (κ ⊕ σ)) F2) (b : Fin m) :
    block (f (Sum.inl b)) (reindex (memWires f e) u) = block b (fst u) := by
  have h : ∀ i, (memWires f e).symm (f (Sum.inl b), i) = Sum.inl (b, i) := fun i =>
    (Equiv.symm_apply_eq _).2 rfl
  funext j
  rcases j with j | j
  · rw [block_apply_inl, reindex_apply_inl, h]
    rfl
  · rw [block_apply_inr, reindex_apply_inr, h]
    rfl

omit [Fintype ι] in
theorem block_reindex_inr (f : Fin m ⊕ Unit ≃ Fin (m + 1)) (e : κ ⊕ σ ≃ ι)
    (u : Symp ((Fin m × ι) ⊕ (κ ⊕ σ)) F2) :
    block (f (Sum.inr ())) (reindex (memWires f e) u) = reindex e (snd u) := by
  have h : ∀ i, (memWires f e).symm (f (Sum.inr ()), i) = Sum.inr (e.symm i) := fun i =>
    (Equiv.symm_apply_eq _).2 (by simp [memWires])
  funext j
  rcases j with j | j
  · rw [block_apply_inl, reindex_apply_inl, h]
    rfl
  · rw [block_apply_inr, reindex_apply_inr, h]
    rfl

variable (F : Frame ι m) (e : κ ⊕ σ ≃ ι)

/-- **The seed of an encoder with overlapping windows** (Gottesman, Definition 9.3 and
Figure 9.2). The Clifford of one step acts on `m + 1` blocks. At its input the first `m` blocks are
the memory and the last block is new, with logical qubits and ancillas given by `e`. At its output
the first block is sent and the last `m` blocks are the memory for the next step. -/
def seed : Symp ((Fin m × ι) ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp ((Fin m × ι) ⊕ (κ ⊕ σ)) F2 :=
  (reindex (memWires (outPos m) e)).symm.toLinearMap ∘ₗ F.U ∘ₗ
    (reindex (memWires (inPos m) e)).toLinearMap

theorem reindex_seed (u : Symp ((Fin m × ι) ⊕ (κ ⊕ σ)) F2) :
    reindex (memWires (outPos m) e) (F.seed e u) = F.U (reindex (memWires (inPos m) e) u) :=
  LinearEquiv.apply_symm_apply _ _

theorem form_seed [Fintype κ] [Fintype σ] (v w : Symp ((Fin m × ι) ⊕ (κ ⊕ σ)) F2) :
    form (F.seed e v) (F.seed e w) = form v w := by
  rw [← form_reindex (memWires (outPos m) e), reindex_seed, reindex_seed, F.form_U, form_reindex]

/-- One step of the encoder on the infinite chain is one application of the seed. -/
theorem act_eq_seed (o : ℤ) (w : Symp ι F2[ℤ]) {q : Symp (κ ⊕ σ) F2}
    (hq : blk w (o + m) = reindex e q) :
    windowSymp (o + 1) m (F.act o w) = fst (F.seed e (sumElim (windowSymp o m w) q)) ∧
      blk (F.act o w) o = reindex e (snd (F.seed e (sumElim (windowSymp o m w) q))) := by
  have hin : windowSymp o (m + 1) w =
      reindex (memWires (inPos m) e) (sumElim (windowSymp o m w) q) := by
    refine Symp.ext_block fun b => ?_
    obtain ⟨b | u, rfl⟩ := (inPos m).surjective b
    · rw [block_reindex_inl, fst_sumElim, block_windowSymp, block_windowSymp, inPos_inl,
        Fin.val_castSucc]
    · rw [block_reindex_inr, snd_sumElim, block_windowSymp, inPos_inr, Fin.val_last, hq]
  have hout := F.windowSymp_act o w
  rw [hin, ← reindex_seed] at hout
  refine ⟨Symp.ext_block fun b => ?_, ?_⟩
  · have h := congrArg (block (outPos m (Sum.inl b))) hout
    rw [block_reindex_inl, block_windowSymp, outPos_inl, Fin.val_succ] at h
    rw [block_windowSymp, ← h]
    congr 1
    push_cast
    ring
  · have h := congrArg (block (outPos m (Sum.inr ()))) hout
    rwa [block_reindex_inr, block_windowSymp, outPos_inr, Fin.val_zero, Nat.cast_zero,
      add_zero] at h

/-- **The encoder of Definition 9.3 is the repeated seed.** Let the input `v` carry any operator on
the first `m` blocks and the logical operator `L i` and the ancilla operator `s i` on the block
`m + i`. After the steps `0, …, N` the memory, the blocks `N + 1, …, N + m`, carries `state`, and
the blocks `i ≤ N`, which are sent, carry `output`. -/
theorem enc_eq_state (v : Symp ι F2[ℤ]) (L : ℕ → Symp κ F2) (s : ℕ → σ → F2)
    (hv : ∀ i : ℕ, blk v (m + i) = reindex e (sumElim (L i) (Symp.mk 0 (s i)))) (N : ℕ) :
    windowSymp (N + 1) m (F.enc N v) = state (F.seed e) (windowSymp 0 m v) L s (N + 1) ∧
      (∀ i : ℕ, i ≤ N → blk (F.enc N v) i =
        reindex e (output (F.seed e) (windowSymp 0 m v) L s i)) ∧
      ∀ i : ℕ, N < i → blk (F.enc N v) (m + i) = blk v (m + i) := by
  induction N with
  | zero =>
    obtain ⟨h1, h2⟩ := F.act_eq_seed e 0 v (by simpa using hv 0)
    refine ⟨by rw [Nat.cast_zero]; exact h1, fun i hi => ?_,
      fun i hi => F.blk_act_of_not v (by omega)⟩
    obtain rfl : i = 0 := by omega
    exact h2
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h4, h5⟩ := F.act_eq_seed e (N + 1 : ℕ) (F.enc N v) (q := sumElim (L (N + 1))
      (Symp.mk 0 (s (N + 1)))) (by rw [add_comm, h3 _ (Nat.lt_succ_self N), hv])
    rw [Nat.cast_succ, h1] at h4 h5
    refine ⟨by rw [Nat.cast_succ]; exact h4, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · obtain rfl : i = N + 1 := by omega
        rw [Nat.cast_succ]
        exact h5
      · exact (F.blk_act_of_not _ (by omega)).trans (h2 i h)
    · exact (F.blk_act_of_not _ (by omega)).trans (h3 i (by omega))

/-- **No encoder of Definition 9.3 is both recursive and non-catastrophic** (Gottesman,
Section 9.2, p. 146, after Poulin, Tillich and Ollivier), if it has at least one logical qubit per
block. -/
theorem not_recursive_and_not_catastrophic [Fintype κ] [Fintype σ] [Nonempty κ] :
    ¬(HasInfiniteResponse (F.seed e) ∧ ¬StateDiagram.IsCatastrophic (F.seed e)) :=
  not_hasInfiniteResponse_and_not_isCatastrophic (F.form_seed e)

end Frame

end Convolutional
