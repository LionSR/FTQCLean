/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.GadgetRun
import FTQCLean.FT.Threshold.Fibonacci.Stage

/-!
# Circuits of repeated parity measurements

Against biased noise a gate of the encoded circuit is not built from separate gadgets for its
locations. The blocks of `n` qubits of the repetition code meet in measurements of parities
`Z ⊗ ⋯ ⊗ Z` of a few blocks, each made `r` times with one ancilla qubit and coupled by `CPHASE`
gates, and the blocks that are consumed are then measured qubit by qubit in the basis `X`. This
file defines such a circuit for any set `β` of blocks and any set `κ` of parities, where `S z b`
says that the block `b` is in the parity `z`.

The circuit is a CSS circuit (`CSSTower.Circuit`) with a Hadamard on the ancilla, as for the gadgets
of `BiasedRep`: a `CPHASE` gate is a `CNOT` from a block to the ancilla. The blocks with `fr b` are
prepared in `|+⟩` at the start, the blocks with `mxd b` are measured at the end. A round couples
the blocks in the order of the list `ord`, qubit by qubit; the order fixes which blocks a fault on
the ancilla in the middle of a round disturbs.

## Main definitions

* `BiasedDirect.Lab`, `BiasedDirect.Qb`: the labels and the qubits.
* `BiasedDirect.parOp`, `BiasedDirect.parBasis`, `BiasedDirect.labList`: the locations, their
  bases and their order.
* `BiasedDirect.parCirc`: the circuit.
* `BiasedDirect.pre`: the sum of a function over the entries of a list before a given one.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III and Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace BiasedDirect

open CSSTower

/-! ### Pairs in lexicographic order -/

section Lex

variable {α γ : Type}

/-- The pairs in the lexicographic order of two lists. -/
def lexList (C : List α) (C' : List γ) : List (α × γ) :=
  C.flatMap fun c => C'.map (Prod.mk c)

theorem mem_lexList {C : List α} {C' : List γ} {y : α × γ} :
    y ∈ lexList C C' ↔ y.1 ∈ C ∧ y.2 ∈ C' := by
  simp only [lexList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨hc, hd⟩
  · exact fun h => ⟨y.1, h.1, y.2, h.2, rfl⟩

theorem nodup_lexList {C : List α} {C' : List γ} (h : C.Nodup) (h' : C'.Nodup) :
    (lexList C C').Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => h'.map (Prod.mk_right_injective c), h.imp ?_⟩
  intro a b hab y hy hy'
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨_, -, h⟩ := List.mem_map.mp hy'
  exact hab (Prod.ext_iff.mp h).1.symm

theorem sum_lexList (C : List α) (C' : List γ) (g : α × γ → Bool) :
    ((lexList C C').map g).sum = (C.map fun c => (C'.map fun d => g (c, d)).sum).sum := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [lexList, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_map]
    exact congrArg (_ + ·) ih

end Lex

/-! ### Sums over the entries before a given one -/

section Pre

variable {α : Type} [DecidableEq α]

/-- **The sum of `g` over the entries of a list before the entry `y`.** -/
def pre (g : α → Bool) : List α → α → Bool
  | [], _ => 0
  | c :: C, y => if c = y then 0 else g c + pre g C y

theorem pre_append_of_mem (g : α → Bool) {C : List α} (C' : List α) {y : α} (h : y ∈ C) :
    pre g (C ++ C') y = pre g C y := by
  induction C with
  | nil => exact absurd h List.not_mem_nil
  | cons c C ih =>
    by_cases hc : c = y
    · simp [pre, hc]
    · simp only [List.cons_append, pre, hc, ite_false]
      rw [ih ((List.mem_cons.mp h).resolve_left (Ne.symm hc))]

theorem pre_append_of_notMem (g : α → Bool) {C : List α} (C' : List α) {y : α} (h : y ∉ C) :
    pre g (C ++ C') y = (C.map g).sum + pre g C' y := by
  induction C with
  | nil => exact (zero_add _).symm
  | cons c C ih =>
    have hc : c ≠ y := fun hc => h (hc ▸ List.mem_cons_self)
    simp only [List.cons_append, pre, hc, ite_false, List.map_cons, List.sum_cons]
    rw [ih fun hy => h (List.mem_cons_of_mem _ hy), add_assoc]

theorem pre_map {γ : Type} [DecidableEq γ] (e : γ → α) (he : Function.Injective e) (g : α → Bool)
    (C : List γ) (y : γ) : pre g (C.map e) (e y) = pre (fun c => g (e c)) C y := by
  induction C with
  | nil => rfl
  | cons c C ih => simp only [List.map_cons, pre, he.eq_iff, ih]

/-- The sum is zero if the function is zero on the list. -/
theorem pre_eq_zero {g : α → Bool} {C : List α} (h : ∀ c ∈ C, g c = 0) (y : α) :
    pre g C y = 0 := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [pre, h c List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp

/-- **The entries before a pair** in the lexicographic order. -/
theorem pre_lexList {γ : Type} [DecidableEq γ] {C : List α} (hC : C.Nodup) {C' : List γ}
    (g : α × γ → Bool) {y : α × γ} (h1 : y.1 ∈ C) (h2 : y.2 ∈ C') :
    pre g (lexList C C') y =
      pre (fun c => (C'.map fun d => g (c, d)).sum) C y.1 + pre (fun d => g (y.1, d)) C' y.2 := by
  induction C with
  | nil => exact absurd h1 List.not_mem_nil
  | cons c C ih =>
    rw [List.nodup_cons] at hC
    rw [lexList, List.flatMap_cons]
    by_cases hc : c = y.1
    · subst hc
      rw [pre_append_of_mem _ _ (List.mem_map.mpr ⟨y.2, h2, rfl⟩), pre, ite_eq_left rfl, zero_add]
      exact pre_map (Prod.mk y.1) (Prod.mk_right_injective y.1) g C' y.2
    · rw [pre_append_of_notMem _ _ fun hy => hc ?_, pre, ite_eq_right hc, add_assoc,
        List.map_map]
      · exact congrArg (_ + ·) (ih hC.2 ((List.mem_cons.mp h1).resolve_left (Ne.symm hc)))
      · obtain ⟨d, -, hd⟩ := List.mem_map.mp hy
        exact (Prod.ext_iff.mp hd).1

end Pre

/-! ### The circuit -/

/-- **The labels of a circuit of parity measurements**: the preparation of a qubit of a block, the
preparation, the couplings and the measurement of the ancilla in the round `k` of the parity `z`,
and the `X` measurement of a qubit of a block. -/
inductive Lab (β κ : Type) (n r : ℕ) where
  /-- The preparation of a qubit of a block. -/
  | fresh (b : β) (i : Fin n)
  /-- The preparation of the ancilla. -/
  | anc (z : κ) (k : Fin r)
  /-- The coupling of a qubit of a block to the ancilla. -/
  | cpl (z : κ) (k : Fin r) (b : β) (i : Fin n)
  /-- The measurement of the ancilla. -/
  | read (z : κ) (k : Fin r)
  /-- The measurement of a qubit of a block. -/
  | mx (b : β) (i : Fin n)
  deriving DecidableEq, Fintype

/-- **The qubits**: the blocks, the ancilla and spare qubits. -/
inductive Qb (β : Type) (n : ℕ) where
  /-- A qubit of a block. -/
  | data (b : β) (i : Fin n)
  /-- The ancilla. -/
  | anc
  /-- The spare qubits. -/
  | spare (c : Bool)
  deriving DecidableEq, Fintype

/-- **The frame**: the ancilla, and one of the spare qubits, carry a Hadamard. -/
def parFrame {β : Type} {n : ℕ} : Qb β n → Bool
  | .data _ _ => false
  | .anc => true
  | .spare c => c

variable {β κ : Type} {n r : ℕ}

/-- **The location at a label.** -/
def parOp (S : κ → β → Bool) (fr mxd : β → Bool) : Lab β κ n r → Op (Qb β n)
  | .fresh b i => if fr b then .prep (.data b i) else .prep (.spare false)
  | .anc _ _ => .prep .anc
  | .cpl z _ b i => if S z b then .cnot (.data b i) .anc (by simp) else .prep (.spare true)
  | .read _ _ => .meas .anc
  | .mx b i => if mxd b then .meas (.data b i) else .prep (.spare false)

/-- **The bases**: `X` for the locations on the blocks, `Z` for those on the ancilla. -/
def parBasis : Lab β κ n r → Bool
  | .fresh _ _ => true
  | .anc _ _ => false
  | .cpl _ _ _ _ => false
  | .read _ _ => false
  | .mx _ _ => true

/-- The couplings of a round. -/
def cplList (ord : List β) (w : κ × Fin r) : List (Lab β κ n r) :=
  (lexList ord (List.finRange n)).map fun y => .cpl w.1 w.2 y.1 y.2

/-- **A round**: the measurement `k` of the parity `z`. -/
def roundList (ord : List β) (w : κ × Fin r) : List (Lab β κ n r) :=
  .anc w.1 w.2 :: (cplList ord w ++ [.read w.1 w.2])

variable (κ r) in
/-- The rounds, in some order. -/
noncomputable def rounds [Fintype κ] : List (κ × Fin r) := (univ : Finset (κ × Fin r)).toList

variable (n r) in
/-- **The labels in the order of the circuit.** -/
noncomputable def labList (κ : Type) [Fintype κ] (ord : List β) :
    List (Lab β κ n r) :=
  (lexList ord (List.finRange n)).map (fun y => .fresh y.1 y.2) ++
    ((rounds κ r).flatMap (roundList ord) ++
      (lexList ord (List.finRange n)).map fun y => .mx y.1 y.2)

theorem mem_labList [Fintype κ] {ord : List β} (ho : ∀ b, b ∈ ord)
    (g : Lab β κ n r) : g ∈ labList n r κ ord := by
  unfold labList roundList cplList rounds
  cases g <;> simp [mem_lexList, ho]

theorem nodup_labList [Fintype κ] {ord : List β} (hn : ord.Nodup) :
    (labList n r κ ord).Nodup := by
  have hl : (lexList ord (List.finRange n)).Nodup := nodup_lexList hn (List.nodup_finRange n)
  unfold labList rounds
  refine List.nodup_append.mpr ⟨hl.map fun x y h => ?_, List.nodup_append.mpr
    ⟨List.nodup_flatMap.mpr ⟨fun w _ => ?_, ?_⟩, hl.map fun x y h => ?_, ?_⟩, ?_⟩
  · simpa [Prod.ext_iff] using h
  · unfold roundList cplList
    rw [List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨hl.map fun x y h => ?_,
      List.nodup_singleton _, by simp⟩⟩
    simpa [Prod.ext_iff] using h
  · refine (nodup_toList _).imp fun {w w'} h g hg hg' => h ?_
    unfold roundList cplList at hg hg'
    cases g <;> simp_all [Prod.ext_iff]
  · simpa [Prod.ext_iff] using h
  · unfold roundList cplList
    simp
    aesop
  · unfold roundList cplList
    simp
    aesop

/-- **The circuit of repeated parity measurements** of the blocks `β`: the blocks with `fr b` are
prepared, every parity `z` of the blocks with `S z b` is measured `r` times, and the blocks with
`mxd b` are measured qubit by qubit. -/
noncomputable abbrev parCirc [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (n r : ℕ)
    (S : κ → β → Bool) (fr mxd : β → Bool) (ord : List β) (hn : ord.Nodup)
    (ho : ∀ b, b ∈ ord) : Circuit Unit where
  Q := Qb β n
  L := Lab β κ n r
  prog := (labList n r κ ord).map fun g => (g, parOp S fr mxd g)
  nodup := by
    rw [List.map_map]
    exact (nodup_labList hn).map fun _ _ h => h
  complete l := List.mem_map.mpr ⟨_, List.mem_map_of_mem (mem_labList ho l), rfl⟩
  basis := parBasis
  readout _ := ()

end BiasedDirect
