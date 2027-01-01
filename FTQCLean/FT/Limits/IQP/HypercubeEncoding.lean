/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.Cube832Gates
import FTQCLean.FT.Limits.IQP.GateSequence

/-!
# Transversal `CNOT`s on a hypercube of `[[8, 3, 2]]` code blocks

Bluvstein et al., arXiv:2312.03982, main text (Fig. 5) and Methods: logical qubits are encoded
three to a block in `2^D` blocks of the `[[8, 3, 2]]` cube code, the blocks sitting on the
vertices `v ∈ F₂^D` of a `D`-dimensional hypercube, and transversal `CNOT`s act between the blocks
`v` and `v + e_k` along one direction `k`, with the control on the block with `v_k = 0`.

The physical register is `F₂^D × F₂^3` (block, cube vertex); the logical register is
`F₂^D × Fin 3`. The encoder `IQP.Hypercube.enc` is the tensor product of the `[[8, 3, 2]]`
encoders `Cube832.encoder` of the blocks.

## Main statements

* `IQP.circuitMatrix_append`, `IQP.circuitMap_cnots`: concatenation of circuits, and the bit-string
  map of a circuit of `CNOT`s whose controls are never targets.
* `IQP.Hypercube.coupled_iff_hammingDist`: two blocks are coupled by a `CNOT` layer iff they
  are adjacent in the hypercube (Hamming distance one): the hypercube connectivity.
* `IQP.Hypercube.transCNOT_mul_enc`: a layer of physical transversal `CNOT`s between blocks
  (eight `Clifford.cnot` gates per block pair) acts on the code space as the three logical
  `CNOT`s between the corresponding logical qubits.
-/

open Matrix Finset

namespace IQP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Circuit lemmas -/

/-- The matrix of a concatenation of circuits: `l₁` is applied first. -/
theorem circuitMatrix_append (l₁ l₂ : List (Gate ι)) :
    circuitMatrix (l₁ ++ l₂) = circuitMatrix l₂ * circuitMatrix l₁ := by
  induction l₁ with
  | nil => simp [circuitMatrix]
  | cons g l ih => rw [List.cons_append, circuitMatrix, ih, circuitMatrix, Matrix.mul_assoc]

/-- The complex sign of a sum is the product of the complex signs. -/
theorem csgn_sum {κ : Type*} (s : Finset κ) (g : κ → F2) :
    csgn (∑ i ∈ s, g i) = ∏ i ∈ s, csgn (g i) := by
  simp [csgn, sgn_sum, Complex.ofReal_prod]

/-- Relabel the qubits of a gate along `e` (arXiv:2312.03982, Methods: in-block gates applied
block by block). -/
def Gate.map {ι' : Type*} (e : ι → ι') : Gate ι → Gate ι'
  | .inl S => .inl (S.map e)
  | .inr p => .inr (e p.1, e p.2)

omit [Fintype ι] [DecidableEq ι] in
/-- The phase of a relabelled gate. -/
theorem Gate.phase_map {ι' : Type*} (e : ι → ι') (g : Gate ι) (s : ι' → F2) :
    (g.map e).phase s = g.phase (s ∘ e) := by
  rcases g with S | p
  · simp [Gate.map, Gate.phase]
  · rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Relabelling preserves diagonality. -/
theorem Gate.isDiag_map {ι' : Type*} (e : ι → ι') {g : Gate ι} (h : g.IsDiag) :
    (g.map e).IsDiag := by
  rcases g with S | p
  · simpa [Gate.map, Gate.IsDiag] using h
  · exact h

omit [Fintype ι] in
/-- **A circuit of `CNOT`s whose controls are never targets** adds to each target bit the
control bits of the `CNOT`s acting on it. -/
theorem circuitMap_cnots (l : List (ι × ι)) (hl : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2)
    (s : ι → F2) :
    circuitMap (l.map fun p => Gate.cnot p.1 p.2) s =
      s + fun i => (l.map fun p => if p.2 = i then s p.1 else 0).sum := by
  induction l generalizing s with
  | nil => funext i; simp [circuitMap]
  | cons p l ih =>
    have hl' : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2 := fun a ha b hb =>
      hl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, circuitMap, Function.comp_apply, ih hl']
    have hs : ∀ q ∈ l, Gate.bitMap (Gate.cnot p.1 p.2) s q.1 = s q.1 := fun q hq => by
      simp [Gate.bitMap, Function.update_of_ne (hl q (List.mem_cons_of_mem _ hq) p
        List.mem_cons_self)]
    funext i
    rw [Pi.add_apply, Pi.add_apply, List.map_congr_left (g := fun q => if q.2 = i then s q.1
      else 0) (fun q hq => by simp only [hs q hq]), List.map_cons, List.sum_cons]
    by_cases hi : i = p.2
    · subst hi
      simp [Gate.bitMap]
      ring
    · simp [Gate.bitMap, Function.update_of_ne hi, Ne.symm hi]

omit [Fintype ι] in
/-- A circuit of `CNOT`s has no signs. -/
theorem circuitPhase_cnots (l : List (ι × ι)) :
    circuitPhase (l.map fun p => Gate.cnot p.1 p.2) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => funext s; simp [circuitPhase, Gate.phase, ih]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Intertwining of bit-string permutations.** If `M` is a bijection and the matrix `E`
satisfies `E g a = E (M g) (M' a)`, then `P_M E = E P_{M'}`. -/
theorem phasedMap_zero_mul_eq {M : (ι → F2) → (ι → F2)} (hM : Function.Bijective M)
    (M' : (κ → F2) → (κ → F2)) (E : Matrix (ι → F2) (κ → F2) ℂ)
    (h : ∀ g a, E g a = E (M g) (M' a)) :
    phasedMap M 0 * E = E * phasedMap M' 0 := by
  ext f a
  obtain ⟨g, rfl⟩ := hM.2 f
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single g, Finset.sum_eq_single (M' a)]
  · simp [phasedMap, h g a]
  · intro b _ hb
    simp [phasedMap, hb]
  · simp
  · intro g' _ hg'
    have hne : M g ≠ M g' := fun he => hg' (hM.1 he).symm
    simp [phasedMap, hne]
  · simp

/-- **Intertwining of diagonal gates.** If `d g = (-1)^{ψ a}` whenever `E g a ≠ 0`, then
`diag(d) E = E D_ψ`. -/
theorem diagonal_mul_eq {d : (ι → F2) → ℂ} {ψ : (κ → F2) → F2}
    (E : Matrix (ι → F2) (κ → F2) ℂ) (h : ∀ g a, E g a ≠ 0 → d g = csgn (ψ a)) :
    diagonal d * E = E * phasedMap id ψ := by
  ext g a
  rw [diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [phasedMap, of_apply, id, ite_true]
    by_cases hE : E g a = 0
    · simp [hE]
    · rw [h g a hE, mul_comm]
  · intro b _ hb
    simp [phasedMap, hb]
  · simp

namespace Hypercube

open Cube832

variable {D : ℕ}

/-! ### Hypercube connectivity -/

/-- The block pairs `(v, v + e_k)`, `v_k = 0`, coupled by the `CNOT` layer along the direction
`k` of the hypercube, control first (arXiv:2312.03982, Methods and ED Fig. 6b). -/
noncomputable def blockPairs (k : Fin D) : List ((Fin D → F2) × (Fin D → F2)) :=
  (univ.filter fun v : Fin D → F2 => v k = 0).toList.map fun v => (v, v + Pi.single k 1)

/-- Membership in the block pairs of direction `k`. -/
theorem mem_blockPairs (k : Fin D) (u w : Fin D → F2) :
    (u, w) ∈ blockPairs k ↔ u k = 0 ∧ w = u + Pi.single k 1 := by
  simp only [blockPairs, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨hv, rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, rfl, rfl⟩

/-- Two distinct bits differ by one. -/
private theorem ne_add_one : ∀ x y : F2, x ≠ y → y = x + 1 := by decide

/-- Two vertices of the hypercube are adjacent iff they differ by a unit vector. -/
theorem hammingDist_eq_one_iff (u w : Fin D → F2) :
    hammingDist u w = 1 ↔ ∃ k, w = u + Pi.single k 1 := by
  rw [hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, funext fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      have : i ∈ univ.filter fun j => u j ≠ w j := by rw [hk]; exact Finset.mem_singleton_self _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      simpa using ne_add_one _ _ this
    · have : i ∉ univ.filter fun j => u j ≠ w j := by rw [hk]; simpa using hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      simp [hi, this]
  · rintro ⟨k, rfl⟩
    refine ⟨k, Finset.ext fun i => ?_⟩
    by_cases hi : i = k
    · subst hi; simp
    · simp [Pi.single_apply, hi]

/-- Adding a unit vector twice is the identity. -/
private theorem add_single_add_single (u : Fin D → F2) (k : Fin D) :
    u + Pi.single k 1 + Pi.single k 1 = u := by
  rw [add_assoc, F2.vec_add_self, add_zero]

/-- **Hypercube connectivity** (arXiv:2312.03982, Methods: "entangling logical blocks on up to
4D hypercubes"; ED Fig. 6b): two blocks are coupled by one of the `D` layers of transversal
`CNOT`s iff they are adjacent in the `D`-dimensional hypercube. -/
theorem coupled_iff_hammingDist (u w : Fin D → F2) :
    (∃ k, (u, w) ∈ blockPairs k ∨ (w, u) ∈ blockPairs k) ↔ hammingDist u w = 1 := by
  rw [hammingDist_eq_one_iff]
  simp only [mem_blockPairs]
  constructor
  · rintro ⟨k, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨k, rfl⟩
    · exact ⟨k, (add_single_add_single w k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rcases F2.eq_zero_or_eq_one (u k) with hu | hu
    · exact Or.inl ⟨hu, rfl⟩
    · refine Or.inr ⟨?_, (add_single_add_single u k).symm⟩
      simp [hu]
      rfl

/-- The two blocks of a pair are distinct. -/
theorem fst_ne_snd_of_mem_blockPairs {k : Fin D} {e : (Fin D → F2) × (Fin D → F2)}
    (he : e ∈ blockPairs k) : e.1 ≠ e.2 := by
  obtain ⟨u, w⟩ := e
  rw [mem_blockPairs] at he
  obtain ⟨-, rfl⟩ := he
  intro h
  have := congrFun h k
  simp at this

/-! ### Transversal `CNOT`s between blocks -/

/-- The bit map of the transversal `CNOT` from block `u` to block `w` on a register
`F₂^D × Q`: bit `(w, x)` is flipped by bit `(u, x)`. -/
def transMap {Q : Type*} (u w : Fin D → F2) (s : (Fin D → F2) × Q → F2) :
    (Fin D → F2) × Q → F2 :=
  fun p => s p + if p.1 = w then s (u, p.2) else 0

/-- The transversal `CNOT` from block `u` to block `w`: one `CNOT` `(u, x) → (w, x)` for every
position `x` of the block (arXiv:2312.03982, Methods: "The transversal CNOT between blocks
immediately follows from the fact that the [[8,3,2]] code is a CSS code"). -/
noncomputable def blockCNOT (Q : Type*) [Fintype Q] (u w : Fin D → F2) :
    List (Gate ((Fin D → F2) × Q)) :=
  (univ : Finset Q).toList.map fun x => Gate.cnot (u, x) (w, x)

/-- The transversal `CNOT`s of a list of block pairs, in list order. -/
noncomputable def transCNOT (Q : Type*) [Fintype Q] :
    List ((Fin D → F2) × (Fin D → F2)) → List (Gate ((Fin D → F2) × Q))
  | [] => []
  | e :: E => blockCNOT Q e.1 e.2 ++ transCNOT Q E

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The matrix of a transversal `CNOT` between two distinct blocks is the permutation of bit
strings `transMap u w`. -/
theorem circuitMatrix_blockCNOT {u w : Fin D → F2} (huw : u ≠ w) :
    circuitMatrix (blockCNOT Q u w) = phasedMap (transMap u w) 0 := by
  have hl : blockCNOT Q u w = ((univ : Finset Q).toList.map fun x => ((u, x), (w, x))).map
      fun p => Gate.cnot p.1 p.2 := by
    simp [blockCNOT, List.map_map, Function.comp_def]
  have hcn : ∀ p ∈ (univ : Finset Q).toList.map (fun x => ((u, x), (w, x))),
      ∀ q ∈ (univ : Finset Q).toList.map (fun x => ((u, x), (w, x))), p.1 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
    simp [huw]
  rw [circuitMatrix_eq, hl, circuitPhase_cnots]
  congr 1
  funext s p
  rw [circuitMap_cnots _ hcn s]
  simp only [Pi.add_apply, List.map_map, Function.comp_def, Finset.sum_map_toList]
  obtain ⟨v, y⟩ := p
  by_cases hv : v = w
  · subst hv
    simp [transMap, Prod.ext_iff]
  · simp [transMap, Prod.ext_iff, hv, Ne.symm hv]

omit [Fintype Q] [DecidableEq Q] in
/-- `transMap u w` is an involution for distinct blocks. -/
theorem transMap_involutive {u w : Fin D → F2} (huw : u ≠ w) :
    Function.Involutive (transMap (Q := Q) u w) := by
  intro s
  funext p
  by_cases hp : p.1 = w
  · simp only [transMap, hp, ite_true, huw, ite_false, add_zero]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · simp [transMap, hp]

/-! ### The encoded states -/

/-- The words `h` of the coset of the `[[8, 3, 2]]` logical basis state `|b⟩`:
`h ∈ {linWord b, 1 + linWord b}`, written as `h + linWord b ∈ {0, 1}`. -/
abbrev InCoset (b : Fin 3 → F2) (h : (Fin 3 → ZMod 2) → F2) : Prop :=
  h + linWord b = 0 ∨ h + linWord b = 1

/-- `linWord` is additive. -/
theorem linWord_add (a b : Fin 3 → F2) : linWord (a + b) = linWord a + linWord b := by
  funext x
  simp only [linWord, Pi.add_apply]
  ring

/-- The coset condition in the form of `Cube832.logicalBasis_apply`. -/
theorem inCoset_iff (b : Fin 3 → F2) (h : (Fin 3 → ZMod 2) → F2) :
    InCoset b h ↔ h = linWord b ∨ h = 1 + linWord b := by
  have hc : ∀ c, h + linWord b = c ↔ h = c + linWord b := fun c => by
    constructor
    · rintro rfl; rw [add_assoc, F2.vec_add_self, add_zero]
    · rintro rfl; rw [add_assoc, F2.vec_add_self, add_zero]
  change (h + linWord b = 0 ∨ h + linWord b = 1) ↔ _
  rw [hc, hc, zero_add]

/-- **Additivity of the cosets**: if `g` is in the coset of `|a⟩`, then `h` is in the coset of
`|b⟩` iff `h + g` is in the coset of `|b + a⟩`. -/
theorem inCoset_add {a b : Fin 3 → F2} {g h : (Fin 3 → ZMod 2) → F2} (hg : InCoset a g) :
    InCoset b h ↔ InCoset (b + a) (h + g) := by
  have key : h + g + linWord (b + a) = (h + linWord b) + (g + linWord a) := by
    rw [linWord_add]; abel
  simp only [InCoset, key]
  generalize h + linWord b = x
  have h11 : (1 : (Fin 3 → ZMod 2) → F2) + 1 = 0 := F2.vec_add_self 1
  rcases hg with hy | hy <;> rw [hy]
  · simp
  · constructor
    · rintro (rfl | rfl)
      · right; rw [zero_add]
      · left; exact h11
    · rintro (hx | hx)
      · right
        calc x = x + 1 + 1 := by rw [add_assoc, h11, add_zero]
          _ = 1 := by rw [hx, zero_add]
      · left
        calc x = x + 1 + 1 := by rw [add_assoc, h11, add_zero]
          _ = 0 := by rw [hx, h11]

/-- The encoded basis state `|a⟩_L` of the logical register: the tensor product over the blocks
`v` of the `[[8, 3, 2]]` logical basis states `|a(v, ·)⟩` (arXiv:2312.03982, Methods). -/
noncomputable def encState (a : (Fin D → F2) × Fin 3 → F2)
    (f : (Fin D → F2) × (Fin 3 → ZMod 2) → F2) : ℂ :=
  ∏ v, logicalBasis (fun i => a (v, i)) (fun x => f (v, x))

/-- The encoder of the hypercube register: column `a` is `|a⟩_L`; its entries are the products
of the entries of the block encoders `Cube832.encoder`. -/
noncomputable def enc :
    Matrix ((Fin D → F2) × (Fin 3 → ZMod 2) → F2) ((Fin D → F2) × Fin 3 → F2) ℂ :=
  of fun f a => encState a f

/-- The entries of `enc` are products of entries of `Cube832.encoder`. -/
theorem enc_apply (f : (Fin D → F2) × (Fin 3 → ZMod 2) → F2) (a : (Fin D → F2) × Fin 3 → F2) :
    (enc : Matrix _ _ ℂ) f a = ∏ v, encoder (fun x => f (v, x)) (fun i => a (v, i)) :=
  rfl

/-- The encoded state is the indicator of the product of the cosets. -/
theorem encState_eq_ite (a : (Fin D → F2) × Fin 3 → F2)
    (f : (Fin D → F2) × (Fin 3 → ZMod 2) → F2) :
    encState a f =
      if ∀ v, InCoset (fun i => a (v, i)) (fun x => f (v, x)) then 1 else 0 := by
  rw [encState, ← Fintype.prod_boole]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [logicalBasis_apply]
  simp only [← inCoset_iff]

/-- Two encoded entries agree when their coset conditions are equivalent. -/
theorem encState_congr {a a' : (Fin D → F2) × Fin 3 → F2}
    {f f' : (Fin D → F2) × (Fin 3 → ZMod 2) → F2}
    (h : (∀ v, InCoset (fun i => a (v, i)) (fun x => f (v, x))) ↔
      ∀ v, InCoset (fun i => a' (v, i)) (fun x => f' (v, x))) :
    encState a f = encState a' f' := by
  rw [encState_eq_ite, encState_eq_ite]
  simp only [h]

/-- The coset conditions are invariant under the transversal `CNOT` between distinct blocks,
applied to the physical word and to the logical label. -/
theorem forall_inCoset_transMap {u w : Fin D → F2} (huw : u ≠ w)
    (a : (Fin D → F2) × Fin 3 → F2) (g : (Fin D → F2) × (Fin 3 → ZMod 2) → F2) :
    (∀ v, InCoset (fun i => a (v, i)) (fun x => g (v, x))) ↔
      ∀ v, InCoset (fun i => transMap u w a (v, i)) (fun x => transMap u w g (v, x)) := by
  have ew : (fun i => transMap u w a (w, i)) = (fun i => a (w, i)) + fun i => a (u, i) := by
    funext i; simp [transMap]
  have ew' : (fun x => transMap u w g (w, x)) = (fun x => g (w, x)) + fun x => g (u, x) := by
    funext x; simp [transMap]
  have ev : ∀ v, v ≠ w → (fun i => transMap u w a (v, i)) = fun i => a (v, i) := by
    intro v hv; funext i; simp [transMap, hv]
  have ev' : ∀ v, v ≠ w → (fun x => transMap u w g (v, x)) = fun x => g (v, x) := by
    intro v hv; funext x; simp [transMap, hv]
  constructor
  · intro H v
    by_cases hv : v = w
    · subst hv
      rw [ew, ew']
      exact (inCoset_add (H u)).1 (H v)
    · rw [ev v hv, ev' v hv]
      exact H v
  · intro H v
    have Hu := H u
    rw [ev u huw, ev' u huw] at Hu
    by_cases hv : v = w
    · subst hv
      have Hw := H v
      rw [ew, ew'] at Hw
      exact (inCoset_add Hu).2 Hw
    · have Hv := H v
      rwa [ev v hv, ev' v hv] at Hv

/-- **A physical transversal `CNOT` between two blocks is the logical transversal `CNOT`**
(arXiv:2312.03982, Methods): the eight physical `CNOT`s `(u, x) → (w, x)` act on the encoded
states as the three logical `CNOT`s `(u, i) → (w, i)`. -/
theorem blockCNOT_mul_enc {u w : Fin D → F2} (huw : u ≠ w) :
    circuitMatrix (blockCNOT (Fin 3 → ZMod 2) u w) * enc =
      enc * circuitMatrix (blockCNOT (Fin 3) u w) := by
  rw [circuitMatrix_blockCNOT huw, circuitMatrix_blockCNOT huw]
  refine phasedMap_zero_mul_eq (transMap_involutive huw).bijective _ _ fun g a => ?_
  exact encState_congr (forall_inCoset_transMap huw a g)

/-- **A layer of transversal `CNOT`s between blocks** acts on the code space as the
corresponding layer of logical `CNOT`s (arXiv:2312.03982, Methods, "out-block transversal
CNOTs"). -/
theorem transCNOT_mul_enc (E : List ((Fin D → F2) × (Fin D → F2)))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    circuitMatrix (transCNOT (Fin 3 → ZMod 2) E) * enc =
      enc * circuitMatrix (transCNOT (Fin 3) E) := by
  induction E with
  | nil => simp [transCNOT, circuitMatrix]
  | cons e E ih =>
    rw [transCNOT, transCNOT, circuitMatrix_append, circuitMatrix_append, Matrix.mul_assoc,
      blockCNOT_mul_enc (hE e List.mem_cons_self), ← Matrix.mul_assoc,
      ih fun e' he' => hE e' (List.mem_cons_of_mem _ he'), Matrix.mul_assoc]

end Hypercube

end IQP
