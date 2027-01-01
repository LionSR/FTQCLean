/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Symplectic.Reindex

/-!
# The state diagram of a quantum convolutional encoder; recursive encoders are catastrophic

This file proves the theorem of Poulin, Tillich and Ollivier that **a quantum convolutional encoder
that is recursive is catastrophic**. It is the precise statement behind the remark of Gottesman at
the start of Section 9.2 that no quantum convolutional code has all the good properties of the
classical ones. `Stabilizer/Convolutional/Recursive.lean` applies it to Clifford circuits and to the
encoders of Definition 9.3.

**The encoder.** A convolutional encoder applies one Clifford, the seed, again and again. The seed
acts on a memory register `μ`, on the logical qubits `κ` and on the ancillas `σ` of one block; then
the block `κ ⊕ σ` is sent and the memory is kept for the next application, which uses fresh logical
qubits and ancillas. Which output wires are called the memory is no restriction, as a permutation of
the wires is a Clifford. On Pauli operators modulo phases the seed is a linear map `U` that
preserves the symplectic form; the definitions below are for such a map.

**The state diagram.** Its vertices are the Pauli operators `M` of the memory. There is an edge
from `M` to `M'` with labels `L` (logical) and `P` (physical) when `U` maps `(M, L, S)` to
`(M', P)` for some `S` made of `I` and `Z` only (`Edge`). Such an `S` acts trivially on ancillas in
`|0⟩`, so `L` with any of these `S` is the same logical operator. A path has a logical and a
physical weight, the sums over its edges.

* The encoder is **catastrophic** if some closed path has physical weight `0` and nonzero logical
  weight (`IsCatastrophic`). Then an error of bounded weight on the physical qubits can become a
  logical error of unbounded weight. (`Convolutional.IsCatastrophic` is the classical notion for a
  polynomial generator matrix, and `QConvCode.Decoder.IsCatastrophic` is Definition 9.4, on
  decoders.)
* The encoder is **recursive** if a logical operator of weight one on one block always has a
  response of infinite weight, for every choice of the `S` in every block (`HasInfiniteResponse`).

Poulin, Tillich and Ollivier explain recursiveness in this way and then define it by paths. A path
is admissible if its first edge is not on a closed path of physical weight `0`. The encoder is
recursive if no admissible path of logical weight one that starts at a vertex on such a closed path
contains such a closed path (`IsRecursive`). Both notions imply that the encoder is catastrophic
(`isCatastrophic_of_hasInfiniteResponse`, `isCatastrophic_of_isRecursive`).

**Read literally, the definition by paths is satisfied by no encoder** with a logical qubit
(`not_isRecursive`). For example, it also excludes a path that leaves the identity and returns to
it by operators on the ancillas only, waits there, and only then meets the logical operator of
weight one. `HasInfiniteResponse` is satisfied by a small example
(`StateDiagram.Example.hasInfiniteResponse` in `Stabilizer/Convolutional/Recursive.lean`), so the
theorem for it is not empty.

**The proof.** Write `T`, `Λ` and `B` for the maps from the old memory operator, from the logical
operator and from the ancilla operator to the new memory operator (`memMap`, `logMap`, `ancMap`).
There is a `T`-invariant subspace `R` with `range B ≤ R` and `range T ⊔ R = ⊤`, all of whose
elements can be led to the identity by operators on the ancillas (`exists_absorbing`). As `U`
preserves the symplectic form, a vertex `M'` in the dual of `R` has a predecessor in the dual of `R`
along an edge with trivial physical label (`exists_pred`). The predecessor map is injective on a
finite set, so `M'` is on a closed path of physical weight `0`, and the logical label `L'` of its
last edge satisfies `c(L', L) = c(M', Λ L)` for all `L` (`exists_zeroPath`). If the encoder is not
catastrophic, all these labels are `0`, so `Λ L` is in the double dual of `R`, which is `R`: every
logical operator has a finite response (`exists_finite_response`). The published proof uses the same
closed paths; the subspace `R` replaces its two spaces of reachable and of vanishing memory
operators.

Source: D. Poulin, J.-P. Tillich and H. Ollivier, *Quantum serial turbo-codes*, arXiv:0712.2888, the
definitions of the state diagram and of non-catastrophic and recursive encoders, and the theorem
that recursive encoders are catastrophic, with its proof in the appendix; D. Gottesman, *Surviving
as a Quantum Computer in a Classical World* (draft of 2026), Section 9.2, p. 146.

## Main definitions

* `StateDiagram.input`, `StateDiagram.Edge`, `StateDiagram.Path`, `StateDiagram.logicalWeight`,
  `StateDiagram.physicalWeight`: the state diagram.
* `StateDiagram.state`, `StateDiagram.output`: the memory and the output of the encoder for a
  sequence of inputs.
* `StateDiagram.IsZeroCycle`, `StateDiagram.IsCatastrophic`, `StateDiagram.HasInfiniteResponse`,
  `StateDiagram.IsRecursive`.

## Main statements

* `StateDiagram.exists_finite_response`: in a non-catastrophic encoder every logical operator has a
  finite response.
* `StateDiagram.isCatastrophic_of_hasInfiniteResponse`,
  `StateDiagram.isCatastrophic_of_isRecursive`: **recursive encoders are catastrophic**.
* `StateDiagram.not_hasInfiniteResponse_and_not_isCatastrophic`: no encoder is recursive and
  non-catastrophic.
* `StateDiagram.not_isRecursive`: the definition by paths, read literally, is satisfied by no
  encoder.
-/

open Module Symp

noncomputable section

namespace Convolutional

namespace StateDiagram

variable {μ κ σ : Type*}

/-! ### The state diagram -/

/-- The Pauli operator on the input wires of the seed with component `M` on the memory, `L` on the
logical qubits and the `Z` operators at the ones of `s` on the ancillas. -/
def input (M : Symp μ F2) (L : Symp κ F2) (s : σ → F2) : Symp (μ ⊕ (κ ⊕ σ)) F2 :=
  sumElim M (sumElim L (mk 0 s))

theorem input_add (M M' : Symp μ F2) (L L' : Symp κ F2) (s s' : σ → F2) :
    input (M + M') (L + L') (s + s') = input M L s + input M' L' s' := by
  rw [input, input, input, ← sumElim_add, ← sumElim_add, mk_add, add_zero]

@[simp] theorem input_zero : input (0 : Symp μ F2) (0 : Symp κ F2) (0 : σ → F2) = 0 := by
  funext j
  rcases j with (j | j | j) | (j | j | j) <;> rfl

theorem input_eq_zero {M : Symp μ F2} {L : Symp κ F2} {s : σ → F2} (h : input M L s = 0) :
    M = 0 ∧ L = 0 ∧ s = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [input] using congrArg fst h
  · simpa [input] using congrArg (fun v => fst (snd v)) h
  · simpa [input] using congrArg (fun v => z (snd (snd v))) h

section Defs

variable (U : Symp (μ ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp (μ ⊕ (κ ⊕ σ)) F2)

/-- The memory operator after one application of the seed. -/
def next (M : Symp μ F2) (L : Symp κ F2) (s : σ → F2) : Symp μ F2 := fst (U (input M L s))

/-- The physical operator produced by one application of the seed. -/
def phys (M : Symp μ F2) (L : Symp κ F2) (s : σ → F2) : Symp (κ ⊕ σ) F2 := snd (U (input M L s))

/-- **The edges of the state diagram**: there is an edge from `M` to `M'` with logical label `a.1`
and physical label `a.2` when the seed maps `(M, a.1, S)` to `(M', a.2)` for some operator `S` on
the ancillas made of `I` and `Z`. -/
def Edge (M : Symp μ F2) (a : Symp κ F2 × Symp (κ ⊕ σ) F2) (M' : Symp μ F2) : Prop :=
  ∃ s : σ → F2, U (input M a.1 s) = sumElim M' a.2

/-- The paths of the state diagram, with the list of the labels of their edges. -/
inductive Path : Symp μ F2 → List (Symp κ F2 × Symp (κ ⊕ σ) F2) → Symp μ F2 → Prop
  /-- The path without edges. -/
  | nil (M : Symp μ F2) : Path M [] M
  /-- An edge followed by a path. -/
  | cons {M M' M'' : Symp μ F2} {a : Symp κ F2 × Symp (κ ⊕ σ) F2}
      {l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)} (h : Edge U M a M') (p : Path M' l M'') :
      Path M (a :: l) M''

/-- The memory operator before block `i` when the encoder is started with the memory operator `M`
and is given the logical operators `L` and the ancilla operators `s`. -/
def state (M : Symp μ F2) (L : ℕ → Symp κ F2) (s : ℕ → σ → F2) : ℕ → Symp μ F2
  | 0 => M
  | i + 1 => next U (state M L s i) (L i) (s i)

/-- The physical operator on block `i`. -/
def output (M : Symp μ F2) (L : ℕ → Symp κ F2) (s : ℕ → σ → F2) (i : ℕ) : Symp (κ ⊕ σ) F2 :=
  phys U (state U M L s i) (L i) (s i)

end Defs

section Weights

variable [Fintype κ] [Fintype σ]

/-- The logical weight of a path with the given labels. -/
def logicalWeight (l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) : ℕ := (l.map fun a => weight a.1).sum

/-- The physical weight of a path with the given labels. -/
def physicalWeight (l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) : ℕ := (l.map fun a => weight a.2).sum

variable (U : Symp (μ ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp (μ ⊕ (κ ⊕ σ)) F2)

/-- A closed path at `M` with at least one edge and physical weight `0`. -/
def IsZeroCycle (M : Symp μ F2) (l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) : Prop :=
  l ≠ [] ∧ Path U M l M ∧ physicalWeight l = 0

/-- **Catastrophic encoders** (Poulin, Tillich and Ollivier): some closed path of the state
diagram has physical weight `0` and nonzero logical weight. -/
def IsCatastrophic : Prop := ∃ M l, IsZeroCycle U M l ∧ logicalWeight l ≠ 0

/-- **Recursive encoders**, with the meaning given by Poulin, Tillich and Ollivier: a logical
operator of weight one on one block has a response of infinite weight, for every choice of the
operators made of `I` and `Z` on the ancillas of all blocks. This is required only for the encoder
that starts with the identity on the memory. -/
def HasInfiniteResponse : Prop :=
  ∀ (L : ℕ → Symp κ F2) (s : ℕ → σ → F2) (i : ℕ), weight (L i) = 1 → (∀ j, j ≠ i → L j = 0) →
    {j | output U 0 L s j ≠ 0}.Infinite

/-- An edge that is on a closed path of physical weight `0`. -/
def EdgeOnZeroCycle (M : Symp μ F2) (a : Symp κ F2 × Symp (κ ⊕ σ) F2) (M' : Symp μ F2) : Prop :=
  ∃ l, IsZeroCycle U M (a :: l) ∧ Path U M' l M

/-- **Recursive encoders, the definition by paths** (Poulin, Tillich and Ollivier), read
literally: consider a path of logical weight one that starts at a vertex `M` on a closed path of
physical weight `0` and is admissible, that is, whose first edge is not on a closed path of
physical weight `0`. Then it contains no closed path of physical weight `0`. (Such a closed path
cannot start with the first edge, so it is a part `l₂` of the rest `l₁ ++ l₂ ++ l₃`.) No encoder
satisfies this, see `not_isRecursive`; the meaning explained in the paper is
`HasInfiniteResponse`. -/
def IsRecursive : Prop :=
  ∀ M l₀ a M₁ l₁ N l₂ l₃ M₂, IsZeroCycle U M l₀ → Edge U M a M₁ → ¬EdgeOnZeroCycle U M a M₁ →
    Path U M₁ l₁ N → IsZeroCycle U N l₂ → Path U N l₃ M₂ →
      logicalWeight (a :: (l₁ ++ l₂ ++ l₃)) ≠ 1

end Weights

/-! ### Paths -/

section Paths

variable {U : Symp (μ ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp (μ ⊕ (κ ⊕ σ)) F2}

theorem edge_iff {M M' : Symp μ F2} {a : Symp κ F2 × Symp (κ ⊕ σ) F2} :
    Edge U M a M' ↔ ∃ s, next U M a.1 s = M' ∧ phys U M a.1 s = a.2 := by
  refine exists_congr fun s => ⟨fun h => ?_, fun h => ?_⟩
  · rw [next, phys, h, fst_sumElim, snd_sumElim]
    exact ⟨rfl, rfl⟩
  · rw [← h.1, ← h.2, next, phys, sumElim_fst_snd]

theorem edge_next (M : Symp μ F2) (L : Symp κ F2) (s : σ → F2) :
    Edge U M (L, phys U M L s) (next U M L s) :=
  edge_iff.2 ⟨s, rfl, rfl⟩

/-- Two paths, one after the other. -/
theorem Path.append {M M' M'' : Symp μ F2} {l l' : List (Symp κ F2 × Symp (κ ⊕ σ) F2)}
    (h : Path U M l M') (h' : Path U M' l' M'') : Path U M (l ++ l') M'' := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e (ih h')

theorem Path.single {M M' : Symp μ F2} {a : Symp κ F2 × Symp (κ ⊕ σ) F2} (h : Edge U M a M') :
    Path U M [a] M' :=
  .cons h (.nil _)

variable [Fintype κ]

@[simp] theorem logicalWeight_nil :
    logicalWeight ([] : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) = 0 := rfl

@[simp] theorem logicalWeight_cons (a : Symp κ F2 × Symp (κ ⊕ σ) F2)
    (l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) :
    logicalWeight (a :: l) = weight a.1 + logicalWeight l := by simp [logicalWeight]

@[simp] theorem physicalWeight_nil [Fintype σ] :
    physicalWeight ([] : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) = 0 := rfl

@[simp] theorem physicalWeight_cons [Fintype σ] (a : Symp κ F2 × Symp (κ ⊕ σ) F2)
    (l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) :
    physicalWeight (a :: l) = weight a.2 + physicalWeight l := by simp [physicalWeight]

@[simp] theorem logicalWeight_append (l l' : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) :
    logicalWeight (l ++ l') = logicalWeight l + logicalWeight l' := by simp [logicalWeight]

@[simp] theorem physicalWeight_append [Fintype σ] (l l' : List (Symp κ F2 × Symp (κ ⊕ σ) F2)) :
    physicalWeight (l ++ l') = physicalWeight l + physicalWeight l' := by simp [physicalWeight]

/-- The loop at the identity: nothing goes in and nothing comes out. -/
theorem isZeroCycle_zero [Fintype σ] : IsZeroCycle U 0 [(0, 0)] := by
  refine ⟨List.cons_ne_nil _ _, .single ⟨0, ?_⟩, by simp⟩
  rw [input_zero, map_zero, eq_comm]
  exact map_zero (sumEquiv (ι := μ) (κ := κ ⊕ σ) (K := F2))

/-- A path of logical weight `0` that ends at the identity is a choice of the operators on the
ancillas that leads the memory to the identity and keeps it there. -/
theorem Path.exists_state {M M' : Symp μ F2} {l : List (Symp κ F2 × Symp (κ ⊕ σ) F2)}
    (h : Path U M l M') (hl : logicalWeight l = 0) (hM : M' = 0) :
    ∃ s : ℕ → σ → F2, ∀ j, l.length ≤ j → state U M 0 s j = 0 ∧ s j = 0 := by
  induction h with
  | nil M =>
    refine ⟨0, fun j _ => ⟨?_, rfl⟩⟩
    induction j with
    | zero => exact hM
    | succ j ih => simp [state, ih, next]
  | @cons M M₁ _ a l e _ ih =>
    rw [logicalWeight_cons, Nat.add_eq_zero_iff, weight_eq_zero] at hl
    obtain ⟨s, hs⟩ := ih hl.2 hM
    obtain ⟨s₀, h₀, -⟩ := edge_iff.1 e
    rw [hl.1] at h₀
    refine ⟨fun j => Nat.casesOn j s₀ s, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp at hj; omega⟩
    have key : ∀ i, state U M 0 (fun j => Nat.casesOn j s₀ s) (i + 1) = state U M₁ 0 s i := by
      intro i
      induction i with
      | zero => exact h₀
      | succ i ih => rw [state, ih]; rfl
    rw [key]
    exact hs j (by simpa using hj)

end Paths

/-! ### The memory operators that can be led to the identity -/

section Linear

variable (U : Symp (μ ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp (μ ⊕ (κ ⊕ σ)) F2)

/-- The map from the old to the new memory operator. -/
def memMap : Symp μ F2 →ₗ[F2] Symp μ F2 where
  toFun M := next U M 0 0
  map_add' M M' := by
    rw [next, next, next, ← map_add, ← map_add, ← input_add, add_zero, add_zero]
  map_smul' c M := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp [next]
    · simp

/-- The map from the logical to the new memory operator. -/
def logMap : Symp κ F2 →ₗ[F2] Symp μ F2 where
  toFun L := next U 0 L 0
  map_add' M M' := by
    rw [next, next, next, ← map_add, ← map_add, ← input_add, add_zero, add_zero]
  map_smul' c M := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp [next]
    · simp

/-- The map from the ancilla to the new memory operator. -/
def ancMap : (σ → F2) →ₗ[F2] Symp μ F2 where
  toFun s := next U 0 0 s
  map_add' M M' := by
    rw [next, next, next, ← map_add, ← map_add, ← input_add, add_zero, add_zero]
  map_smul' c M := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp [next]
    · simp

theorem next_eq (M : Symp μ F2) (L : Symp κ F2) (s : σ → F2) :
    next U M L s = memMap U M + logMap U L + ancMap U s := by
  change _ = next U M 0 0 + next U 0 L 0 + next U 0 0 s
  have h : input M L s = input M 0 0 + input 0 L 0 + input 0 0 s := by
    rw [← input_add, ← input_add]
    simp
  rw [next, h, map_add, map_add, map_add, map_add, next, next, next]

/-- The memory operators that `n` applications of the seed can produce from the identity with
operators on the ancillas only. -/
def reach : ℕ → Submodule F2 (Symp μ F2)
  | 0 => ⊥
  | n + 1 => (reach n).map (memMap U) ⊔ LinearMap.range (ancMap U)

theorem reach_le_succ : ∀ n, reach U n ≤ reach U (n + 1)
  | 0 => bot_le
  | n + 1 => sup_le_sup_right (Submodule.map_mono (reach_le_succ n)) _

variable [Fintype κ]

/-- Adding an operator of `reach U n` on the way. -/
theorem exists_path_of_mem_reach : ∀ (n : ℕ) (M v : Symp μ F2), v ∈ reach U n →
    ∃ l, Path U M l ((memMap U ^ n) M + v) ∧ logicalWeight l = 0
  | 0, M, v, hv => by
    rw [reach, Submodule.mem_bot] at hv
    exact ⟨[], by simpa [hv] using Path.nil M, rfl⟩
  | n + 1, M, v, hv => by
    obtain ⟨_, ⟨w, hw, rfl⟩, _, ⟨s, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨l, hl, h0⟩ := exists_path_of_mem_reach n M w hw
    refine ⟨l ++ [(0, phys U ((memMap U ^ n) M + w) 0 s)], hl.append (.single ?_), by simp [h0]⟩
    have h := edge_next (U := U) ((memMap U ^ n) M + w) 0 s
    rwa [next_eq, map_zero, add_zero, map_add, ← mul_apply_eq_comp, ← pow_succ',
      add_assoc] at h

variable [Finite μ]

/-- **The memory operators that can be led to the identity** by operators on the ancillas contain a
subspace that is invariant under the seed, contains everything the ancillas produce, and together
with the range of `memMap U` spans all memory operators. -/
theorem exists_absorbing : ∃ R : Submodule F2 (Symp μ F2),
    (∀ s, ancMap U s ∈ R) ∧ (∀ v ∈ R, memMap U v ∈ R) ∧
      LinearMap.range (memMap U) ⊔ R = ⊤ ∧
        ∀ v ∈ R, ∃ l, Path U v l 0 ∧ logicalWeight l = 0 := by
  have := Fintype.ofFinite μ
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
    ⟨reach U, monotone_nat_of_le_succ (reach_le_succ U)⟩
  replace hN : reach U (N + 1) = reach U N := (hN (N + 1) (Nat.le_succ N)).symm
  have hT : ∀ v ∈ reach U N, memMap U v ∈ reach U N := fun v hv =>
    hN ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem hv)
  have hTn : ∀ n, ∀ v ∈ reach U N, (memMap U ^ n) v ∈ reach U N := by
    intro n
    induction n with
    | zero => exact fun v hv => hv
    | succ n ih =>
      intro v hv
      rw [pow_succ', mul_apply_eq_comp]
      exact hT _ (ih v hv)
  obtain ⟨J, hJ, hJ1⟩ := ((memMap U).eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨(reach U N).comap (memMap U ^ J), fun s => hTn J _ ?_, fun v hv => ?_, ?_,
    fun v hv => ?_⟩
  · exact hN ▸ Submodule.mem_sup_right (LinearMap.mem_range_self _ s)
  · rw [Submodule.mem_comap, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
    exact hT _ hv
  · refine top_le_iff.1 (hJ.sup_eq_top ▸ sup_le ?_ ?_)
    · refine le_sup_of_le_right fun v hv => ?_
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hv]
      exact zero_mem _
    · refine le_sup_of_le_left ?_
      rintro _ ⟨v, rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
      rw [pow_succ', mul_apply_eq_comp]
      exact LinearMap.mem_range_self _ _
  · obtain ⟨l, hl, h0⟩ := exists_path_of_mem_reach U 0 v 0 (zero_mem _)
    have key : ∀ n (w : Symp μ F2), ∃ l, Path U w l ((memMap U ^ n) w) ∧ logicalWeight l = 0 := by
      intro n
      induction n with
      | zero => exact fun w => ⟨[], by simpa using Path.nil w, rfl⟩
      | succ n ih =>
        intro w
        obtain ⟨l, hl, h0⟩ := ih (memMap U w)
        refine ⟨(0, phys U w 0 0) :: l, .cons (edge_next w 0 0) ?_, by simp [h0]⟩
        rw [pow_succ, mul_apply_eq_comp]
        exact hl
    obtain ⟨l₁, h₁, h₁'⟩ := key J v
    obtain ⟨l₂, h₂, h₂'⟩ := exists_path_of_mem_reach U N ((memMap U ^ J) v) _ (hTn N _ hv)
    refine ⟨l₁ ++ l₂, h₁.append ?_, by simp [h₁', h₂']⟩
    rwa [F2.vec_add_self] at h₂

end Linear

/-! ### Closed paths of physical weight zero -/

section Symplectic

variable [Fintype μ] [Fintype κ] [Fintype σ]
  {U : Symp (μ ⊕ (κ ⊕ σ)) F2 →ₗ[F2] Symp (μ ⊕ (κ ⊕ σ)) F2}
  (hU : ∀ v w, form (U v) (U w) = form v w)

include hU

/-- A map that preserves the symplectic form is injective. -/
theorem injective_of_form : Function.Injective U := by
  refine (injective_iff_map_eq_zero U).2 fun v hv => form_nondegenerate.1 v fun w => ?_
  rw [← hU, hv, map_zero, LinearMap.zero_apply]

theorem eq_zero_of_apply_input_eq_zero {M : Symp μ F2} {L : Symp κ F2} {s : σ → F2}
    (h1 : next U M L s = 0) (h2 : phys U M L s = 0) : M = 0 ∧ L = 0 ∧ s = 0 := by
  refine input_eq_zero (injective_of_form hU ?_)
  rw [map_zero, ← sumElim_fst_snd (U (input M L s)),
    show fst (U (input M L s)) = 0 from h1, show snd (U (input M L s)) = 0 from h2]
  exact map_zero (sumEquiv (ι := μ) (κ := κ ⊕ σ) (K := F2))

/-- **The predecessor along an edge of physical weight zero.** A memory operator `M'` that
commutes with everything the ancillas produce is the end of an edge with trivial physical label.
The start `M` and the logical label `L` of the edge are the adjoint images of `M'`. -/
theorem exists_pred {M' : Symp μ F2} (hM' : ∀ s, form M' (ancMap U s) = 0) :
    ∃ M L, Edge U M (L, 0) M' ∧ (∀ v, form M v = form M' (memMap U v)) ∧
      ∀ v, form L v = form M' (logMap U v) := by
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 (injective_of_form hU)) (sumElim M' 0)
  have key : ∀ M L s, form u (input M L s) = form M' (next U M L s) := fun M L s => by
    rw [← hU, hu, ← sumElim_fst_snd (U (input M L s)), form_sumElim, map_zero,
      LinearMap.zero_apply, add_zero, next]
  have hdec : ∀ M L s, form u (input M L s) =
      form (fst u) M + (form (fst (snd u)) L + form (snd (snd u)) (mk 0 s)) := fun M L s => by
    conv_lhs => rw [← sumElim_fst_snd u, ← sumElim_fst_snd (snd u)]
    rw [input, form_sumElim, form_sumElim]
  have hx : x (snd (snd u)) = 0 := by
    refine dotProduct_eq_zero _ fun s => ?_
    have h := (hdec 0 0 s).symm.trans ((key 0 0 s).trans (hM' s))
    rw [map_zero, map_zero, zero_add, zero_add, form_apply, x_mk, z_mk, dotProduct_zero,
      zero_sub, neg_eq_zero] at h
    exact h
  refine ⟨fst u, fst (snd u), ⟨z (snd (snd u)), ?_⟩, fun v => ?_, fun v => ?_⟩
  · rw [← hu, input, ← hx, mk_x_z, sumElim_fst_snd, sumElim_fst_snd]
  · have h := (hdec v 0 0).symm.trans (key v 0 0)
    rwa [map_zero, mk_zero, map_zero, add_zero, add_zero] at h
  · have h := (hdec 0 v 0).symm.trans (key 0 v 0)
    rwa [map_zero, mk_zero, map_zero, add_zero, zero_add] at h

/-- **Closed paths of physical weight zero.** Let `R` be an invariant subspace as in
`exists_absorbing`. Every memory operator `M'` in the dual of `R` is on a closed path of physical
weight `0`, and the logical label of the last edge of the path is the adjoint image of `M'`. -/
theorem exists_zeroPath {R : Submodule F2 (Symp μ F2)} (hB : ∀ s, ancMap U s ∈ R)
    (hT : ∀ v ∈ R, memMap U v ∈ R) (hR : LinearMap.range (memMap U) ⊔ R = ⊤)
    {M' : Symp μ F2} (hM' : M' ∈ dual R) :
    ∃ l L, Path U M' (l ++ [(L, 0)]) M' ∧ physicalWeight l = 0 ∧
      ∀ v, form L v = form M' (logMap U v) := by
  have hpred : ∀ M' : dual R, ∃ M : dual R, ∃ L, Edge U M (L, 0) M' ∧
      (∀ v, form M.val v = form M'.val (memMap U v)) ∧
        ∀ v, form L v = form M'.val (logMap U v) := by
    rintro ⟨M', h⟩
    obtain ⟨M, L, h1, h2, h3⟩ := exists_pred hU fun s => mem_dual'.1 h _ (hB s)
    exact ⟨⟨M, mem_dual'.2 fun v hv => (h2 v).trans (mem_dual'.1 h _ (hT v hv))⟩, L, h1, h2, h3⟩
  choose A Lab hE hA hLab using hpred
  have hinj : Function.Injective A := by
    intro M₁ M₂ h
    refine Subtype.ext (sub_eq_zero.1 (form_nondegenerate.1 _ fun v => ?_))
    obtain ⟨_, ⟨w, rfl⟩, r, hr, rfl⟩ :=
      Submodule.mem_sup.1 (hR ▸ Submodule.mem_top : v ∈ LinearMap.range (memMap U) ⊔ R)
    rw [map_sub, LinearMap.sub_apply, map_add, map_add, ← hA, ← hA, h,
      mem_dual'.1 M₁.property r hr, mem_dual'.1 M₂.property r hr, sub_self]
  have hpath : ∀ (n : ℕ) (M : dual R),
      ∃ l, Path U (A^[n] M).val l M.val ∧ physicalWeight l = 0 := by
    intro n
    induction n with
    | zero => exact fun M => ⟨[], .nil _, rfl⟩
    | succ n ih =>
      intro M
      obtain ⟨l, hl, h0⟩ := ih (A M)
      exact ⟨l ++ [(Lab M, 0)], hl.append (.single (hE M)), by simp [h0]⟩
  have : Finite (Symp μ F2) := inferInstanceAs (Finite (μ ⊕ μ → ZMod 2))
  obtain ⟨n, m, hnm, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => A^[n] ⟨M', hM'⟩
  obtain ⟨p, hp⟩ : ∃ p, A^[p + 1] ⟨M', hM'⟩ = ⟨M', hM'⟩ := by
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · refine ⟨m - n - 1, ?_⟩
      rw [show m - n - 1 + 1 = m - n by omega]
      exact Function.iterate_cancel hinj h.symm
    · refine ⟨n - m - 1, ?_⟩
      rw [show n - m - 1 + 1 = n - m by omega]
      exact Function.iterate_cancel hinj h
  obtain ⟨l, hl, h0⟩ := hpath p (A ⟨M', hM'⟩)
  rw [← Function.iterate_succ_apply, hp] at hl
  exact ⟨l, Lab ⟨M', hM'⟩, hl.append (.single (hE ⟨M', hM'⟩)), h0, hLab ⟨M', hM'⟩⟩

/-! ### Recursive encoders are catastrophic -/

/-- In a non-catastrophic encoder the memory operator produced by any logical operator can be led
to the identity by operators on the ancillas. -/
theorem exists_path_next_zero (hcat : ¬IsCatastrophic U) (L : Symp κ F2) :
    ∃ l, Path U (next U 0 L 0) l 0 ∧ logicalWeight l = 0 := by
  obtain ⟨R, hB, hT, hR, h0⟩ := exists_absorbing U
  refine h0 _ ?_
  rw [← dual_dual R]
  refine mem_dual.2 fun M' hM' => ?_
  obtain ⟨l, L', hp, hl, hL'⟩ := exists_zeroPath hU hB hT hR hM'
  refine (hL' L).symm.trans ?_
  have h : logicalWeight (l ++ [(L', 0)]) = 0 := by
    by_contra h
    exact hcat ⟨M', _, ⟨by simp, hp, by simp [hl]⟩, h⟩
  have hz : L' = 0 := by simpa using (Nat.add_eq_zero_iff.1 ((logicalWeight_append _ _).symm.trans
    h)).2
  rw [hz, map_zero, LinearMap.zero_apply]

/-- **Finite response.** In a non-catastrophic encoder every logical operator `L` on the first
block has, for a suitable choice of the `Z` operators on the ancillas, a response that ends: from
some block on the memory and the output are trivial. -/
theorem exists_finite_response (hcat : ¬IsCatastrophic U) (L : Symp κ F2) :
    ∃ (s : ℕ → σ → F2) (N : ℕ), ∀ j, N ≤ j →
      state U 0 (Pi.single 0 L) s j = 0 ∧ output U 0 (Pi.single 0 L) s j = 0 := by
  obtain ⟨l, hl, h0⟩ := exists_path_next_zero hU hcat L
  obtain ⟨s, hs⟩ := hl.exists_state h0 rfl
  have key : ∀ i, state U 0 (Pi.single 0 L) (fun j => Nat.casesOn j 0 s) (i + 1) =
      state U (next U 0 L 0) 0 s i := by
    intro i
    induction i with
    | zero => simp [state]
    | succ i ih => rw [state, ih]; simp [state]
  refine ⟨fun j => Nat.casesOn j 0 s, l.length + 1, fun j hj => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨h1, h2⟩ := hs j (by omega)
  refine ⟨(key j).trans h1, ?_⟩
  rw [output, key, h1]
  simp [h2, phys]

omit hU [Fintype μ] [Fintype σ] in
/-- There is a logical operator of weight one as soon as there is a logical qubit. -/
theorem exists_weight_eq_one [Nonempty κ] : ∃ L : Symp κ F2, weight L = 1 := by
  classical
  obtain ⟨k⟩ := ‹Nonempty κ›
  refine ⟨mk (Pi.single k 1) 0, ?_⟩
  rw [weight, support_mk, Finset.card_eq_one]
  exact ⟨k, by ext i; simp [Pi.single_apply]⟩

/-- **Recursive quantum convolutional encoders are catastrophic** (Poulin, Tillich and Ollivier).
The encoder needs at least one logical qubit per block. -/
theorem isCatastrophic_of_hasInfiniteResponse [Nonempty κ] (h : HasInfiniteResponse U) :
    IsCatastrophic U := by
  by_contra hcat
  obtain ⟨L, hL⟩ := exists_weight_eq_one (κ := κ)
  obtain ⟨s, N, hs⟩ := exists_finite_response hU hcat L
  refine h (Pi.single 0 L) s 0 (by simpa using hL) (fun j hj => by simp [hj])
    ((Set.finite_lt_nat N).subset fun j hj => ?_)
  by_contra hj'
  exact hj (hs j (not_lt.1 hj')).2

/-- **No quantum convolutional encoder is both recursive and non-catastrophic**, the two properties
of the constituent codes of classical turbo codes (Gottesman, Section 9.2, p. 146, after Poulin,
Tillich and Ollivier). -/
theorem not_hasInfiniteResponse_and_not_isCatastrophic [Nonempty κ] :
    ¬(HasInfiniteResponse U ∧ ¬IsCatastrophic U) :=
  fun h => h.2 (isCatastrophic_of_hasInfiniteResponse hU h.1)

/-- The theorem for the definition by paths. -/
theorem isCatastrophic_of_isRecursive [Nonempty κ] (h : IsRecursive U) : IsCatastrophic U := by
  by_contra hcat
  obtain ⟨L, hL⟩ := exists_weight_eq_one (κ := κ)
  obtain ⟨l, hl, h0⟩ := exists_path_next_zero hU hcat L
  refine h 0 _ _ _ l 0 _ [] 0 isZeroCycle_zero (edge_next 0 L 0) ?_ hl isZeroCycle_zero (.nil _)
    (by simp [h0, hL])
  rintro ⟨l', hl', -⟩
  exact hcat ⟨0, _, hl', by simp [hL]⟩

/-- **Read literally, the definition by paths is satisfied by no encoder** with a logical qubit.
If it holds, every edge of logical weight `0` from a vertex on a closed path of physical weight `0`
that can be led to the identity has a trivial physical label, so such a vertex is the identity.
Hence `R` meets its dual only in `0`, and some operator `w` in the dual of `R` is sent into `R` by a
logical operator of weight one. The edge is not on a closed path of physical weight `0`, but the
path continues to the identity. -/
theorem not_isRecursive [Nonempty κ] : ¬IsRecursive U := by
  intro hrec
  obtain ⟨L, hL⟩ := exists_weight_eq_one (κ := κ)
  obtain ⟨R, hB, hT, hR, h0⟩ := exists_absorbing U
  -- edges of logical weight `0` from a vertex of `R` on a closed path of physical weight `0`
  have hedge : ∀ v ∈ R, (∃ l, IsZeroCycle U v l) → ∀ s,
      phys U v 0 s = 0 ∧ ∃ l, IsZeroCycle U (next U v 0 s) l := by
    rintro v hv ⟨l₀, hl₀⟩ s
    have hv' : next U v 0 s ∈ R := by
      rw [next_eq, map_zero, add_zero]
      exact add_mem (hT v hv) (hB s)
    by_contra hcon
    obtain ⟨l, hl, h0'⟩ := h0 _ hv'
    refine hrec v l₀ _ _ l 0 _ _ _ hl₀ (edge_next v 0 s) ?_ hl isZeroCycle_zero
      (.single (edge_next 0 L 0)) (by simp [h0', hL])
    rintro ⟨l', ⟨-, -, h2⟩, h3⟩
    replace h2 : phys U v 0 s = 0 ∧ physicalWeight l' = 0 := by simpa using h2
    exact hcon ⟨h2.1, l' ++ [(0, phys U v 0 s)], by simp, h3.append (.single (edge_next v 0 s)),
      by simp [h2.1, h2.2]⟩
  -- such a vertex is the identity
  have hzero : ∀ {v v' : Symp μ F2} {l}, Path U v l v' → logicalWeight l = 0 → v' = 0 → v ∈ R →
      (∃ l, IsZeroCycle U v l) → v = 0 := by
    intro v v' l hp
    induction hp with
    | nil => exact fun _ h _ _ => h
    | @cons v v₁ _ a l e _ ih =>
      intro hl hv' hv hc
      rw [logicalWeight_cons, Nat.add_eq_zero_iff, weight_eq_zero] at hl
      obtain ⟨s, hs, -⟩ := edge_iff.1 e
      rw [hl.1] at hs
      obtain ⟨h1, h2⟩ := hedge v hv hc s
      rw [hs] at h2
      have hv₁ : v₁ ∈ R := by
        rw [← hs, next_eq, map_zero, add_zero]
        exact add_mem (hT v hv) (hB s)
      exact (eq_zero_of_apply_input_eq_zero hU (hs.trans (ih hl.2 hv' hv₁ h2)) h1).1
  have hzero' : ∀ v ∈ R, (∃ l, IsZeroCycle U v l) → v = 0 := fun v hv hc => by
    obtain ⟨l, hl, h⟩ := h0 v hv
    exact hzero hl h rfl hv hc
  have hdual : ∀ v ∈ dual R, ∃ l, IsZeroCycle U v l := fun v hv => by
    obtain ⟨l, L', hp, hl, -⟩ := exists_zeroPath hU hB hT hR hv
    exact ⟨_, by simp, hp, by simp [hl]⟩
  have hdisj : R ⊓ dual R = ⊥ := by
    rw [eq_bot_iff]
    exact fun v hv => hzero' v hv.1 (hdual v hv.2)
  have hsup : R ⊔ dual R = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq R (dual R)
    rw [hdisj, finrank_bot, add_zero, finrank_add_finrank_dual] at h1
    rw [h1, Module.finrank_pi]
    simp [two_mul]
  -- an operator of the dual of `R` that `L` sends into `R`
  obtain ⟨w, hw, hwL⟩ : ∃ w ∈ dual R, next U w L 0 ∈ R := by
    obtain ⟨_, ⟨w', rfl⟩, r, hr, hw'⟩ := Submodule.mem_sup.1
      (hR ▸ Submodule.mem_top : logMap U L ∈ LinearMap.range (memMap U) ⊔ R)
    obtain ⟨r', hr', w, hw, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w' ∈ R ⊔ dual R)
    refine ⟨w, hw, ?_⟩
    rw [next_eq, map_zero, add_zero, ← hw', map_add,
      show memMap U w + (memMap U r' + memMap U w + r) =
        memMap U r' + r + (memMap U w + memMap U w) by abel, F2.vec_add_self, add_zero]
    exact add_mem (hT _ hr') hr
  obtain ⟨l₀, hl₀⟩ := hdual w hw
  obtain ⟨l, hl, h0'⟩ := h0 _ hwL
  refine hrec w l₀ _ _ l 0 _ [] _ hl₀ (edge_next w L 0) ?_ hl isZeroCycle_zero (.nil _)
    (by simp [h0', hL])
  rintro ⟨l', ⟨-, -, h2⟩, h3⟩
  replace h2 : phys U w L 0 = 0 ∧ physicalWeight l' = 0 := by simpa using h2
  have hv : next U w L 0 = 0 := hzero' _ hwL
    ⟨l' ++ [(L, phys U w L 0)], by simp, h3.append (.single (edge_next w L 0)),
      by simp [h2.1, h2.2]⟩
  have := (eq_zero_of_apply_input_eq_zero hU hv h2.1).2.1
  simp [this] at hL

end Symplectic

end StateDiagram

end Convolutional
