/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Phantom.Hilbert
import FTQCLean.Codes.Phantom.InterblockPerm

/-!
# Physical Hilbert-space assembly of multi-block phantom CNOT circuits

arXiv:2601.20927 (phantom codes), Thm. `thm:phantom_css_interblock_cnot_circuits` and
Remark `remark:phantom_css_interblock_cnot_circuits`: lifts the multi-block matrix depth model
`CSSCode.MultiBlock.Achievable` (`Codes/Phantom/InterblockMulti.lean`,
`Codes/Phantom/InterblockGeneral.lean`, `Codes/Phantom/InterblockPerm.lean`) directly to explicit
physical qubit circuits acting on the multi-block code Hilbert space `ℂ^{F₂^{β × ι}}`.

For any CSS code `C : CSSCode ι`, complete CSS logical basis `B : C.IsLogicalBasis lx lz`, and
finite block index type `β`:

* `CSSCode.IsLogicalBasis.multiEncoder B β` is the tensor-product encoder across `β` codeblocks,
  mapping each logical basis state `|a⟩` (`a : β × lam → F₂`) to `⨂_b |B.word (a_b) + C_X⟩`.
* `CSSCode.MultiBlock.IsDepthOneCNOTLayer gates` certifies that all physical `CNOT` gates in a
  layer act on pairwise-disjoint physical qubits (`(gates.flatMap fun p => [p.1, p.2]).Nodup`),
  so the layer executes in physical `CNOT` depth `1`.
* `CSSCode.MultiBlock.PhysMultiCircuit β ι` is an explicit alternating physical circuit of
  global qubit permutations (`CSSCode.permQubits`, depth `0`) and depth-`1` physical `CNOT`
  layers (`cnotLayerMatrix`, product of `Clifford.cnot` gates).

## Main results

* `CSSCode.IsLogicalBasis.PhantomIn.exists_physMultiCircuit_of_achievable`: every `X` with
  `MultiBlock.Achievable d X` is realized **exactly** on the multi-block Hilbert space by an
  explicit `PhysMultiCircuit` of physical `CNOT` depth `d`:
  `circ.unitary * B.multiEncoder β = B.multiEncoder β * logicalPerm (comp β β lam lam F2 X)`.
* `CSSCode.IsLogicalBasis.PhantomIn.exists_physMultiCircuit_of_isBlockUpper`: every unidirectional
  logical `CNOT` circuit on `2^a` phantom codeblocks is realized on Hilbert space in physical
  `CNOT` depth `2 (2^a - 1)`.
* `CSSCode.IsLogicalBasis.PhantomIn.exists_physMultiCircuit_of_isLogicalPerm`: every logical
  permutation across any number `|β|` of phantom codeblocks is realized on Hilbert space in
  physical `CNOT` depth `8 k` (`k = |lam|`, independent of `|β|`).
* `CSSCode.IsLogicalBasis.PhantomIn.exists_physMultiCircuit_up_to_perm` and
  `CSSCode.IsLogicalBasis.PhantomIn.exists_physMultiCircuit_of_isUnit`: every invertible logical
  `CNOT` circuit on `2^a` phantom codeblocks is realized on Hilbert space in physical `CNOT`
  depth `4 (2^a - 1)` up to a logical permutation, and in depth `4 (2^a - 1) + 8 k` with no
  residual permutation.
-/

open Matrix Module Finset

namespace CSSCode

/-! ### Multi-block encoder and logical permutations -/

section MultiEncoder

variable {ι lam β : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype β] [DecidableEq β] {C : CSSCode ι} {lx lz : lam → ι → F2}

/-- Multi-block tensor-product encoder for `β` independent copies of a CSS code `C` with logical
basis `B`. Column `a : β × lam → F₂` is the product of the single-block coset states
`B.encoder · (a (b, ·))`. -/
noncomputable def IsLogicalBasis.multiEncoder (B : C.IsLogicalBasis lx lz)
    (β : Type*) [Fintype β] : Matrix (β × ι → F2) (β × lam → F2) ℂ :=
  Matrix.of fun f a => ∏ b : β, B.encoder (fun i => f (b, i)) (fun l => a (b, l))

omit [DecidableEq lam] in
/-- Distinct logical basis columns of `multiEncoder` are orthogonal. -/
theorem IsLogicalBasis.star_multiEncoder_col_dotProduct_eq_zero (B : C.IsLogicalBasis lx lz)
    {a a' : β × lam → F2} (h : a ≠ a') :
    star (fun f => B.multiEncoder β f a) ⬝ᵥ (fun f => B.multiEncoder β f a') = 0 := by
  classical
  have hex : ∃ b₀ : β, (fun l => a (b₀, l)) ≠ (fun l => a' (b₀, l)) := by
    by_contra hall
    push Not at hall
    exact h (funext fun p => congrFun (hall p.1) p.2)
  obtain ⟨b₀, hb₀⟩ := hex
  let e : (β × ι → F2) ≃ (β → ι → F2) := Equiv.curry β ι F2
  let term (b : β) (v : ι → F2) : ℂ :=
    star (B.encoder v (fun l => a (b, l))) * B.encoder v (fun l => a' (b, l))
  have hsum : star (fun f => B.multiEncoder β f a) ⬝ᵥ (fun f => B.multiEncoder β f a') =
      ∑ g : β → ι → F2, ∏ b : β, term b (g b) := by
    rw [dotProduct, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [IsLogicalBasis.multiEncoder, of_apply, Pi.star_apply, star_prod,
      ← Finset.prod_mul_distrib, term]
    rfl
  rw [hsum, ← Fintype.prod_sum term]
  exact Finset.prod_eq_zero (Finset.mem_univ b₀)
    (B.star_encoder_col_dotProduct_eq_zero hb₀)

/-- `logicalPerm` is an anti-homomorphism: `L(B) · L(A) = L(A · B)`. -/
theorem IsLogicalBasis.logicalPerm_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α F2) :
    IsLogicalBasis.logicalPerm B * IsLogicalBasis.logicalPerm A =
      IsLogicalBasis.logicalPerm (A * B) := by
  ext a' a
  simp only [Matrix.mul_apply, IsLogicalBasis.logicalPerm, of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.vecMul_vecMul]

/-- `logicalPerm 1 = 1`. -/
theorem IsLogicalBasis.logicalPerm_one {α : Type*} [Fintype α] [DecidableEq α] :
    IsLogicalBasis.logicalPerm (1 : Matrix α α F2) = 1 := by
  ext a' a
  simp [IsLogicalBasis.logicalPerm, Matrix.one_apply]

end MultiEncoder

namespace MultiBlock

/-! ### Depth-1 physical CNOT layers and alternating physical multi-block circuits -/

section PhysicalLayers

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- A list of physical `CNOT` gates `(control, target)` on qubits `Q` has **physical depth `1`**
when all participating physical qubits are pairwise distinct (in particular, every gate has
distinct control and target, and no two gates share any qubit). -/
def IsDepthOneCNOTLayer (gates : List (Q × Q)) : Prop :=
  (gates.flatMap fun p => [p.1, p.2]).Nodup

/-- The Hilbert-space unitary matrix of a list of physical `CNOT` gates on `Q`. -/
def cnotLayerMatrix (gates : List (Q × Q)) : Matrix (Q → F2) (Q → F2) ℂ :=
  (gates.map fun p => Clifford.cnot p.1 p.2).prod

/-- Computational-basis action of a list of physical `CNOT` gates. -/
def applyCNOTList (gates : List (Q × Q)) (s : Q → F2) : Q → F2 :=
  gates.foldr (fun p f => Function.update f p.2 (f p.2 + f p.1)) s

/-- `cnotLayerMatrix gates` is the permutation matrix of `applyCNOTList gates`. -/
theorem cnotLayerMatrix_eq (gates : List (Q × Q)) :
    cnotLayerMatrix gates = Matrix.of fun s' s => if s' = applyCNOTList gates s then 1 else 0 := by
  induction gates with
  | nil =>
    ext s' s
    by_cases h : s' = s <;> simp [cnotLayerMatrix, applyCNOTList, h]
  | cons p rest ih =>
    ext s' s
    rw [cnotLayerMatrix, List.map_cons, List.prod_cons, ← cnotLayerMatrix, ih]
    simp only [Matrix.mul_apply, Clifford.cnot, of_apply]
    rw [Finset.sum_eq_single (applyCNOTList rest s)]
    · simp only [ite_true, mul_one, applyCNOTList, List.foldr_cons]
      split_ifs <;> rfl
    · intro g _ hg
      simp [hg]
    · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype Q] in
private theorem applyCNOTList_eq_self_of_not_target {gates : List (Q × Q)} {q : Q}
    (hq : ∀ p ∈ gates, p.2 ≠ q) (s : Q → F2) :
    applyCNOTList gates s q = s q := by
  induction gates with
  | nil => rfl
  | cons p rest ih =>
    simp only [applyCNOTList, List.foldr_cons]
    rw [Function.update_of_ne (hq p List.mem_cons_self).symm]
    exact ih fun r hr => hq r (List.mem_cons_of_mem _ hr)

omit [Fintype Q] in
/-- On a depth-1 layer of pairwise-disjoint physical `CNOT` gates, a target qubit `t` with
`(c, t) ∈ gates` is XORed with the original control bit `s c`. -/
theorem applyCNOTList_target {gates : List (Q × Q)} (h : IsDepthOneCNOTLayer gates)
    {c t : Q} (hct : (c, t) ∈ gates) (s : Q → F2) :
    applyCNOTList gates s t = s t + s c := by
  induction gates with
  | nil => simp at hct
  | cons p rest ih =>
    have hnd : (p.1 :: p.2 :: rest.flatMap fun r => [r.1, r.2]).Nodup := by
      simpa [IsDepthOneCNOTLayer] using h
    rw [List.nodup_cons, List.nodup_cons] at hnd
    obtain ⟨hp1_not, hp2_not, hrest⟩ := hnd
    have hp1_rest : ∀ r ∈ rest, r.1 ≠ p.1 ∧ r.2 ≠ p.1 := by
      intro r hr
      have : p.1 ∉ rest.flatMap fun r => [r.1, r.2] :=
        fun hm => hp1_not (List.mem_cons_of_mem _ hm)
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists,
        not_and, not_or] at this
      exact ⟨Ne.symm (this r hr).1, Ne.symm (this r hr).2⟩
    have hp2_rest : ∀ r ∈ rest, r.1 ≠ p.2 ∧ r.2 ≠ p.2 := by
      intro r hr
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists,
        not_and, not_or] at hp2_not
      exact ⟨Ne.symm (hp2_not r hr).1, Ne.symm (hp2_not r hr).2⟩
    rcases List.mem_cons.1 hct with rfl | hmem
    · simp only [applyCNOTList, List.foldr_cons, Function.update_self]
      change applyCNOTList rest s (c, t).2 + applyCNOTList rest s (c, t).1 = _
      rw [applyCNOTList_eq_self_of_not_target (fun r hr => (hp2_rest r hr).2),
        applyCNOTList_eq_self_of_not_target (fun r hr => (hp1_rest r hr).2)]
    · have ht_ne : t ≠ p.2 := (hp2_rest (c, t) hmem).2
      simp only [applyCNOTList, List.foldr_cons]
      rw [Function.update_of_ne ht_ne]
      exact ih hrest hmem

omit [Fintype Q] in
/-- Every depth-1 physical `CNOT` layer is an involution on computational basis states. -/
theorem applyCNOTList_involutive {gates : List (Q × Q)} (h : IsDepthOneCNOTLayer gates)
    (s : Q → F2) : applyCNOTList gates (applyCNOTList gates s) = s := by
  funext q
  by_cases ht : ∃ c, (c, q) ∈ gates
  · obtain ⟨c, hc⟩ := ht
    have hc_not_tgt : ∀ p ∈ gates, p.2 ≠ c := by
      intro p hp heq
      have hnd := h
      rw [IsDepthOneCNOTLayer, List.nodup_flatMap] at hnd
      by_cases hpeq : p = (c, q)
      · subst hpeq
        have hpair := hnd.1 (c, q) hc
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hpair
        exact hpair.1 heq.symm
      · have hdisj := hnd.2
        rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
        rcases List.mem_iff_getElem.1 hc with ⟨j, hj, hjeq⟩
        have hij : i ≠ j := fun h' => hpeq (by subst h'; exact hjeq)
        have hd : List.Disjoint [gates[i].1, gates[i].2] [gates[j].1, gates[j].2] := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact List.pairwise_iff_getElem.1 hdisj i j hi hj hlt
          · exact (List.pairwise_iff_getElem.1 hdisj j i hj hi hgt).symm
        have hc1 : c ∈ [gates[i].1, gates[i].2] := by simp [heq]
        have hc2 : c ∈ [gates[j].1, gates[j].2] := by simp [hjeq]
        exact hd hc1 hc2
    rw [applyCNOTList_target h hc, applyCNOTList_target h hc,
      applyCNOTList_eq_self_of_not_target hc_not_tgt, add_assoc, F2.add_self, add_zero]
  · push Not at ht
    have hnt : ∀ p ∈ gates, p.2 ≠ q := fun p hp heq => ht p.1 (by rwa [← heq])
    rw [applyCNOTList_eq_self_of_not_target hnt, applyCNOTList_eq_self_of_not_target hnt]

/-- An explicit physical multi-block circuit on `β × ι`: an alternating sequence of global qubit
permutations (physical depth `0`) and depth-`1` layers of pairwise-disjoint physical `CNOT`
gates. -/
structure PhysMultiCircuit (β ι : Type*) [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    where
  finalPerm : Equiv.Perm (β × ι)
  layers : List (List ((β × ι) × (β × ι)) × Equiv.Perm (β × ι))
  depthOne : ∀ l ∈ layers, IsDepthOneCNOTLayer l.1

/-- Physical `CNOT` depth of a `PhysMultiCircuit`: the number of depth-`1` `CNOT` layers
(qubit permutations contribute depth `0`). -/
def PhysMultiCircuit.depth {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (circ : PhysMultiCircuit β ι) : ℕ :=
  circ.layers.length

/-- Hilbert-space unitary matrix of a `PhysMultiCircuit` on `ℂ^{F₂^{β × ι}}`. -/
def PhysMultiCircuit.unitary {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (circ : PhysMultiCircuit β ι) : Matrix (β × ι → F2) (β × ι → F2) ℂ :=
  permQubits circ.finalPerm * (circ.layers.map fun l => cnotLayerMatrix l.1 * permQubits l.2).prod

end PhysicalLayers

/-! ### Realizing in-block and transversal layers on the multi-block Hilbert space -/

section Realization

variable {ι lam β : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype β] [DecidableEq β] {C : CSSCode ι} {lx lz : lam → ι → F2}

/-- Combine blockwise physical qubit permutations `σ : β → Equiv.Perm ι` into a single global
qubit permutation on `β × ι`. -/
def blockPerm (σ : β → Equiv.Perm ι) : Equiv.Perm (β × ι) where
  toFun p := (p.1, σ p.1 p.2)
  invFun p := (p.1, (σ p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Blockwise permutation automorphisms implement the block-diagonal logical matrix
`diag(permXMatrix (σ b))` on the multi-block Hilbert space. -/
theorem permQubits_blockPerm_mul_multiEncoder (B : C.IsLogicalBasis lx lz)
    (σ : β → Equiv.Perm ι) (hσ : ∀ b, C.IsPermAut (σ b)) :
    permQubits (blockPerm σ) * B.multiEncoder β =
      B.multiEncoder β * IsLogicalBasis.logicalPerm
        (comp β β lam lam F2 (diagonal fun b => permXMatrix lx lz (σ b))) := by
  ext f a
  have hlhs : (permQubits (blockPerm σ) * B.multiEncoder β) f a =
      B.multiEncoder β (f ∘ (blockPerm σ).symm) a := by
    have := congrFun (permQubits_mulVec (blockPerm σ) (fun g => B.multiEncoder β g a)) f
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have hvec : a ᵥ* comp β β lam lam F2 (diagonal fun b => permXMatrix lx lz (σ b)) =
      fun p => ((fun l => a (p.1, l)) ᵥ* permXMatrix lx lz (σ p.1)) p.2 := by
    funext ⟨b, l⟩
    simp only [vecMul, dotProduct, comp_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ b) h
  rw [hlhs]
  simp only [Matrix.mul_apply, IsLogicalBasis.logicalPerm, of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hvec]
  simp only [IsLogicalBasis.multiEncoder, of_apply]
  refine Finset.prod_congr rfl fun b _ => ?_
  have hcol := congrFun (B.permQubits_mulVec_encoder_col (hσ b) (fun l => a (b, l)))
    (fun i => f (b, i))
  rw [permQubits_mulVec] at hcol
  exact hcol

omit [DecidableEq ι] [DecidableEq lam] in
private theorem word_add (B : C.IsLogicalBasis lx lz) (a b : lam → F2) :
    B.word (a + b) = B.word a + B.word b := by
  funext i
  simp [IsLogicalBasis.word, Finset.sum_apply, add_smul, Finset.sum_add_distrib]

/-- Physical `CNOT` gates `(t, i) → (s, i)` for every block pair `(t, s)` with `N t s ≠ 0`. -/
private noncomputable def transversalGates (ι : Type*) [Fintype ι]
    (N : Matrix β β (Matrix lam lam F2)) : List ((β × ι) × (β × ι)) :=
  letI := Classical.decPred fun p : β × β => N p.1 p.2 ≠ 0
  ((Finset.univ.filter fun p : β × β => N p.1 p.2 ≠ 0).toList).flatMap
    fun p => Finset.univ.toList.map fun i => ((p.1, i), (p.2, i))

omit [DecidableEq ι] [Fintype lam] [DecidableEq lam] [DecidableEq β] in
private theorem mem_transversalGates (N : Matrix β β (Matrix lam lam F2)) (c t : β × ι) :
    (c, t) ∈ transversalGates ι N ↔ c.2 = t.2 ∧ N c.1 t.1 ≠ 0 := by
  classical
  rcases c with ⟨c1, c2⟩
  rcases t with ⟨t1, t2⟩
  simp only [transversalGates, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p1, p2⟩, hp, i, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨rfl, hp⟩
  · rintro ⟨rfl, hne'⟩
    exact ⟨(c1, t1), hne', c2, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

omit [DecidableEq ι] [Fintype lam] [DecidableEq lam] [DecidableEq β] in
private theorem transversalGates_isDepthOne {N : Matrix β β (Matrix lam lam F2)}
    (hrow : ∀ t s s', N t s ≠ 0 → N t s' ≠ 0 → s = s')
    (hcol : ∀ t t' s, N t s ≠ 0 → N t' s ≠ 0 → t = t')
    (hdisj : ∀ t s, N t s ≠ 0 → t ≠ s)
    (hno_chain : ∀ u t s, N u t ≠ 0 → N t s ≠ 0 → False) :
    IsDepthOneCNOTLayer (transversalGates ι N) := by
  classical
  let _ := Classical.decPred fun p : β × β => N p.1 p.2 ≠ 0
  let blockPairs : List (β × β) := (Finset.univ.filter fun p : β × β => N p.1 p.2 ≠ 0).toList
  have hbp_nodup : blockPairs.Nodup := Finset.nodup_toList _
  have hi_nodup : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have hgates_nodup : (transversalGates ι N).Nodup := by
    change (blockPairs.flatMap fun p => Finset.univ.toList.map fun i => ((p.1, i), (p.2, i))).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun p _ =>
      hi_nodup.map (fun i j hij => by simpa using congrArg (fun g => g.1.2) hij), ?_⟩
    refine hbp_nodup.imp_of_mem fun {p q} _ _ hpq => ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro g hgp hgq
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hgp hgq
    obtain ⟨i, rfl⟩ := hgp
    obtain ⟨j, hj⟩ := hgq
    exact hpq (Prod.ext (congrArg (fun x => x.1.1) hj).symm
      (congrArg (fun x => x.2.1) hj).symm)
  rw [IsDepthOneCNOTLayer, List.nodup_flatMap]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨_, hN⟩ := (mem_transversalGates N g.1 g.2).1 hg
    have hne_g : g.1 ≠ g.2 := fun heq => hdisj g.1.1 g.2.1 hN (congrArg Prod.fst heq)
    simp [hne_g]
  · refine hgates_nodup.imp_of_mem fun {g₁ g₂} hg₁ hg₂ hne12 => ?_
    obtain ⟨hc1, hN1⟩ := (mem_transversalGates N g₁.1 g₁.2).1 hg₁
    obtain ⟨hc2, hN2⟩ := (mem_transversalGates N g₂.1 g₂.2).1 hg₂
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro q hq1 hq2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1 hq2
    rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
    · have hb : g₁.1.1 = g₂.1.1 := congrArg Prod.fst h
      have hi : g₁.1.2 = g₂.1.2 := congrArg Prod.snd h
      have ht : g₁.2.1 = g₂.2.1 := hrow g₁.1.1 g₁.2.1 g₂.2.1 hN1 (hb ▸ hN2)
      exact hne12 (Prod.ext h (Prod.ext ht (by rw [← hc1, ← hc2, hi])))
    · exact hno_chain g₂.1.1 g₁.1.1 g₁.2.1 (congrArg Prod.fst h ▸ hN2) hN1
    · exact hno_chain g₁.1.1 g₂.1.1 g₂.2.1 (congrArg Prod.fst h ▸ hN1) hN2
    · have hb : g₁.2.1 = g₂.2.1 := congrArg Prod.fst h
      have hc : g₁.1.1 = g₂.1.1 := hcol g₁.1.1 g₂.1.1 g₁.2.1 hN1 (hb ▸ hN2)
      exact hne12 (Prod.ext (Prod.ext hc (by rw [hc1, hc2, congrArg Prod.snd h])) h)

/-- **Physical realization of a transversal `CNOT` layer** on `β` copies of any CSS code `C`:
every `IsTransversal X` is realized **exactly** on the multi-block Hilbert space by a single
depth-`1` layer of pairwise-disjoint physical `CNOT` gates. -/
theorem exists_depthOneCNOTLayer_of_isTransversal (B : C.IsLogicalBasis lx lz)
    {X : Matrix β β (Matrix lam lam F2)} (hX : IsTransversal X) :
    ∃ gates : List ((β × ι) × (β × ι)), IsDepthOneCNOTLayer gates ∧
      cnotLayerMatrix gates * B.multiEncoder β =
        B.multiEncoder β * IsLogicalBasis.logicalPerm (comp β β lam lam F2 X) := by
  classical
  obtain ⟨N, rfl, hN01, hrow, hcol, hsq⟩ := hX
  by_cases hne : Nonempty lam
  · obtain ⟨l₀⟩ := hne
    have hone_ne : (1 : Matrix lam lam F2) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 l₀) l₀
      simp at this
    have hdisj_pairs : ∀ t s, N t s ≠ 0 → t ≠ s := by
      intro t s hts heq
      subst heq
      have h1 : N t t = 1 := (hN01 t t).resolve_left hts
      have hmul := congrFun (congrFun hsq t) t
      rw [Matrix.mul_apply, Finset.sum_eq_single t] at hmul
      · rw [h1, mul_one, Matrix.zero_apply] at hmul
        exact hone_ne hmul
      · intro r _ hrt
        have htr : N t r = 0 := by
          by_contra hr
          exact hrt (hrow t r t hr hts)
        simp [htr]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hno_chain : ∀ u t s, N u t ≠ 0 → N t s ≠ 0 → False := by
      intro u t s hut hts
      have h1 : N u t = 1 := (hN01 u t).resolve_left hut
      have h2 : N t s = 1 := (hN01 t s).resolve_left hts
      have hmul := congrFun (congrFun hsq u) s
      rw [Matrix.mul_apply, Finset.sum_eq_single t] at hmul
      · rw [h1, h2, mul_one, Matrix.zero_apply] at hmul
        exact hone_ne hmul
      · intro r _ hrt
        have hur : N u r = 0 := by
          by_contra hr
          exact hrt (hrow u r t hr hut)
        simp [hur]
      · intro h; exact absurd (Finset.mem_univ t) h
    let gates := transversalGates ι N
    have hmem_gates := mem_transversalGates (ι := ι) N
    have hdepth : IsDepthOneCNOTLayer gates :=
      transversalGates_isDepthOne hrow hcol hdisj_pairs hno_chain
    refine ⟨gates, hdepth, ?_⟩
    ext g a
    have hlhs : (cnotLayerMatrix gates * B.multiEncoder β) g a =
        B.multiEncoder β (applyCNOTList gates g) a := by
      rw [cnotLayerMatrix_eq, Matrix.mul_apply]
      rw [Finset.sum_eq_single (applyCNOTList gates g)]
      · simp [applyCNOTList_involutive hdepth]
      · intro f _ hf
        have hne' : g ≠ applyCNOTList gates f := fun heq => hf (by
          rw [heq, applyCNOTList_involutive hdepth])
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : (B.multiEncoder β *
        IsLogicalBasis.logicalPerm (comp β β lam lam F2 (1 + N))) g a =
        B.multiEncoder β g (a ᵥ* comp β β lam lam F2 (1 + N)) := by
      simp only [Matrix.mul_apply, IsLogicalBasis.logicalPerm, of_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlhs, hrhs]
    set a' := a ᵥ* comp β β lam lam F2 (1 + N)
    have ha'_eq : ∀ b l, a' (b, l) =
        a (b, l) + ∑ t : β, if N t b ≠ 0 then a (t, l) else 0 := by
      intro b l
      simp only [a', vecMul, dotProduct, comp_apply, Matrix.add_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single b]
        · simp [Matrix.one_apply]
        · intro t _ htb; simp [htb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · refine Finset.sum_congr rfl fun t _ => ?_
        rcases hN01 t b with h0 | h1
        · simp [h0]
        · simp [h1, hone_ne, Matrix.one_apply]
    have hprod_eq (f : β × ι → F2) (u : β × lam → F2) :
        B.multiEncoder β f u =
          if ∀ b : β, (fun i => f (b, i)) - B.word (fun l => u (b, l)) ∈ C.C_X
          then 1 else 0 := by
      simp only [IsLogicalBasis.multiEncoder, IsLogicalBasis.encoder, of_apply, cosetState]
      by_cases hall : ∀ b : β, (fun i => f (b, i)) - B.word (fun l => u (b, l)) ∈ C.C_X
      · simp [hall]
      · have hneg : (if ∀ b : β, (fun i => f (b, i)) - B.word (fun l => u (b, l)) ∈ C.C_X
            then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.2 fun h => absurd h hall
        rw [hneg]
        push Not at hall
        obtain ⟨b₀, hb₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
    rw [hprod_eq, hprod_eq]
    have hiff : (∀ b : β,
        (fun i => applyCNOTList gates g (b, i)) - B.word (fun l => a (b, l)) ∈ C.C_X) ↔
        (∀ b : β, (fun i => g (b, i)) - B.word (fun l => a' (b, l)) ∈ C.C_X) := by
      refine ⟨fun hL b => ?_, fun hR b => ?_⟩
      · by_cases hinc : ∃ t : β, N t b ≠ 0
        · obtain ⟨t, ht⟩ := hinc
          have hfg_b : (fun i => applyCNOTList gates g (b, i)) =
              (fun i => g (b, i)) + (fun i => g (t, i)) := by
            funext i
            exact applyCNOTList_target hdepth ((hmem_gates (t, i) (b, i)).2 ⟨rfl, ht⟩) g
          have hfg_t : (fun i => applyCNOTList gates g (t, i)) = fun i => g (t, i) := by
            funext i
            refine applyCNOTList_eq_self_of_not_target (fun p hp heq => ?_) g
            obtain ⟨_, hNp⟩ := (hmem_gates p.1 p.2).1 hp
            exact hno_chain p.1.1 t b (by rwa [congrArg Prod.fst heq] at hNp) ht
          have ha'_b : (fun l => a' (b, l)) = (fun l => a (b, l)) + (fun l => a (t, l)) := by
            funext l
            rw [ha'_eq b l, Finset.sum_eq_single t]
            · simp [ht]
            · intro u _ hut
              have : N u b = 0 := by
                by_contra hu
                exact hut (hcol u t b hu ht)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ t) h
          have hLb := hL b
          have hLt := hL t
          rw [hfg_b] at hLb
          rw [hfg_t] at hLt
          rw [ha'_b, word_add]
          have hsub : (fun i => g (b, i)) -
              (B.word (fun l => a (b, l)) + B.word (fun l => a (t, l))) =
              ((fun i => g (b, i)) + (fun i => g (t, i)) - B.word (fun l => a (b, l))) -
                ((fun i => g (t, i)) - B.word (fun l => a (t, l))) := by
            have hF2 : ∀ x y z w : F2, x - (z + w) = (x + y - z) - (y - w) := by decide
            funext i
            exact hF2 _ _ _ _
          rw [hsub]
          exact C.C_X.sub_mem hLb hLt
        · push Not at hinc
          have hfg_b : (fun i => applyCNOTList gates g (b, i)) = fun i => g (b, i) := by
            funext i
            refine applyCNOTList_eq_self_of_not_target (fun p hp heq => ?_) g
            obtain ⟨_, hNp⟩ := (hmem_gates p.1 p.2).1 hp
            have hne0 : N p.1.1 b ≠ 0 := by rwa [congrArg Prod.fst heq] at hNp
            exact hne0 (hinc p.1.1)
          have ha'_b : (fun l => a' (b, l)) = fun l => a (b, l) := by
            funext l
            simp [ha'_eq b l, hinc]
          have hLb := hL b
          rwa [hfg_b, ← ha'_b] at hLb
      · by_cases hinc : ∃ t : β, N t b ≠ 0
        · obtain ⟨t, ht⟩ := hinc
          have hfg_b : (fun i => applyCNOTList gates g (b, i)) =
              (fun i => g (b, i)) + (fun i => g (t, i)) := by
            funext i
            exact applyCNOTList_target hdepth ((hmem_gates (t, i) (b, i)).2 ⟨rfl, ht⟩) g
          have ha'_t : (fun l => a' (t, l)) = fun l => a (t, l) := by
            funext l
            have hno : ∀ u, N u t = 0 := fun u => by
              by_contra hu
              exact hno_chain u t b hu ht
            simp [ha'_eq t l, hno]
          have ha'_b : (fun l => a' (b, l)) = (fun l => a (b, l)) + (fun l => a (t, l)) := by
            funext l
            rw [ha'_eq b l, Finset.sum_eq_single t]
            · simp [ht]
            · intro u _ hut
              have : N u b = 0 := by
                by_contra hu
                exact hut (hcol u t b hu ht)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ t) h
          have hRb := hR b
          have hRt := hR t
          rw [ha'_t] at hRt
          rw [ha'_b, word_add] at hRb
          rw [hfg_b]
          have hadd : (fun i => g (b, i)) + (fun i => g (t, i)) - B.word (fun l => a (b, l)) =
              ((fun i => g (b, i)) -
                (B.word (fun l => a (b, l)) + B.word (fun l => a (t, l)))) +
                ((fun i => g (t, i)) - B.word (fun l => a (t, l))) := by
            have hF2 : ∀ x y z w : F2, x + y - z = (x - (z + w)) + (y - w) := by decide
            funext i
            exact hF2 _ _ _ _
          rw [hadd]
          exact C.C_X.add_mem hRb hRt
        · push Not at hinc
          have hfg_b : (fun i => applyCNOTList gates g (b, i)) = fun i => g (b, i) := by
            funext i
            refine applyCNOTList_eq_self_of_not_target (fun p hp heq => ?_) g
            obtain ⟨_, hNp⟩ := (hmem_gates p.1 p.2).1 hp
            have hne0 : N p.1.1 b ≠ 0 := by rwa [congrArg Prod.fst heq] at hNp
            exact hne0 (hinc p.1.1)
          have ha'_b : (fun l => a' (b, l)) = fun l => a (b, l) := by
            funext l
            simp [ha'_eq b l, hinc]
          have hRb := hR b
          rwa [ha'_b, ← hfg_b] at hRb
    simp only [hiff]
  · rw [not_nonempty_iff] at hne
    refine ⟨[], by simp [IsDepthOneCNOTLayer], ?_⟩
    have hX1 : (1 : Matrix β β (Matrix lam lam F2)) + N = 1 := by
      ext b c l m
      exact hne.elim l
    rw [hX1, comp_one, IsLogicalBasis.logicalPerm_one, cnotLayerMatrix, List.map_nil,
      List.prod_nil, Matrix.one_mul, Matrix.mul_one]

end Realization

end MultiBlock

/-! ### Physical Hilbert-space theorems for phantom CSS codes -/

namespace IsLogicalBasis.PhantomIn

variable {ι lam β : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype β] [DecidableEq β] {C : CSSCode ι} {lx lz : lam → ι → F2}

/-- In a phantom CSS code, every in-block layer `MultiBlock.IsInBlock X` is realized on the
multi-block Hilbert space by a single global physical qubit permutation (physical `CNOT`
depth `0`). -/
theorem exists_permQubits_of_isInBlock {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    {X : Matrix β β (Matrix lam lam F2)} (hX : MultiBlock.IsInBlock X) :
    ∃ σ : Equiv.Perm (β × ι),
      permQubits σ * B.multiEncoder β =
        B.multiEncoder β * IsLogicalBasis.logicalPerm (comp β β lam lam F2 X) := by
  obtain ⟨M, hM, rfl⟩ := hX
  have hex : ∀ b, ∃ τ : Equiv.Perm ι, C.IsPermAut τ ∧ permXMatrix lx lz τ = M b :=
    fun b => (B.phantomIn_iff.1 h) (M b) (hM b)
  choose τ hτ_aut hτ_eq using hex
  refine ⟨MultiBlock.blockPerm τ, ?_⟩
  have hdiag : (diagonal fun b => permXMatrix lx lz (τ b)) = diagonal M := by
    ext b c i j
    simp [Matrix.diagonal_apply, hτ_eq]
  rw [MultiBlock.permQubits_blockPerm_mul_multiEncoder B τ hτ_aut, hdiag]

/-- **Physical Hilbert-space assembly of `MultiBlock.Achievable`** (arXiv:2601.20927,
Thm. `thm:phantom_css_interblock_cnot_circuits`): for any phantom CSS code `C`, logical basis `B`,
and any logical `CNOT` matrix `X` achievable in depth `d`, there exists an explicit physical
multi-block circuit `circ : MultiBlock.PhysMultiCircuit β ι` of physical `CNOT` depth `d`
(alternating qubit permutations of depth `0` and `d` depth-`1` layers of pairwise-disjoint
physical `CNOT` gates) satisfying
`circ.unitary * B.multiEncoder β = B.multiEncoder β * L(X)`. -/
theorem exists_physMultiCircuit_of_achievable {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    {d : ℕ} {X : Matrix β β (Matrix lam lam F2)} (hX : MultiBlock.Achievable d X) :
    ∃ circ : MultiBlock.PhysMultiCircuit β ι, circ.depth = d ∧
      circ.unitary * B.multiEncoder β =
        B.multiEncoder β * IsLogicalBasis.logicalPerm (comp β β lam lam F2 X) := by
  obtain ⟨l, Cf, hlen, hl, hCf, rfl⟩ := hX
  obtain ⟨σf, hσf⟩ := exists_permQubits_of_isInBlock h hCf
  have hcomp_mul (A D : Matrix β β (Matrix lam lam F2)) :
      comp β β lam lam F2 (A * D) = comp β β lam lam F2 A * comp β β lam lam F2 D := by
    rw [← compRingEquiv_apply, map_mul, compRingEquiv_apply, compRingEquiv_apply]
  have hlist : ∀ (ms : List (Matrix β β (Matrix lam lam F2) × Matrix β β (Matrix lam lam F2))),
      (∀ p ∈ ms, MultiBlock.IsInBlock p.1 ∧ MultiBlock.IsTransversal p.2) →
      ∃ ls : List (List ((β × ι) × (β × ι)) × Equiv.Perm (β × ι)),
        ls.length = ms.length ∧ (∀ q ∈ ls, MultiBlock.IsDepthOneCNOTLayer q.1) ∧
        (ls.map fun q => MultiBlock.cnotLayerMatrix q.1 * permQubits q.2).prod *
            B.multiEncoder β =
          B.multiEncoder β *
            IsLogicalBasis.logicalPerm (comp β β lam lam F2 (ms.map fun p => p.1 * p.2).prod) := by
    intro ms hms
    induction ms with
    | nil =>
      refine ⟨[], rfl, by simp, ?_⟩
      simp [comp_one, IsLogicalBasis.logicalPerm_one]
    | cons p rest ih =>
      have hp := hms p List.mem_cons_self
      obtain ⟨σp, hσp⟩ := exists_permQubits_of_isInBlock h hp.1
      obtain ⟨gp, hgp_d, hgp_eq⟩ := MultiBlock.exists_depthOneCNOTLayer_of_isTransversal B hp.2
      obtain ⟨ls, hls_len, hls_d, hls_eq⟩ := ih fun r hr => hms r (List.mem_cons_of_mem _ hr)
      refine ⟨ls ++ [(gp, σp)], by simp [hls_len], ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hls_d q hq
        · simp only [List.mem_singleton] at hq
          subst hq
          exact hgp_d
      · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          Matrix.mul_assoc, Matrix.mul_assoc, hσp,
          ← Matrix.mul_assoc (MultiBlock.cnotLayerMatrix gp), hgp_eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc _ (B.multiEncoder β), hls_eq, Matrix.mul_assoc,
          IsLogicalBasis.logicalPerm_mul, IsLogicalBasis.logicalPerm_mul,
          ← hcomp_mul, ← hcomp_mul]
        rfl
  obtain ⟨ls, hls_len, hls_d, hls_eq⟩ := hlist l hl
  refine ⟨⟨σf, ls, hls_d⟩, by simp [MultiBlock.PhysMultiCircuit.depth, hls_len, hlen], ?_⟩
  rw [MultiBlock.PhysMultiCircuit.unitary, Matrix.mul_assoc, hls_eq, ← Matrix.mul_assoc, hσf,
    Matrix.mul_assoc, IsLogicalBasis.logicalPerm_mul, ← hcomp_mul]

/-- **Unidirectional multi-block `CNOT` circuits on Hilbert space** (arXiv:2601.20927,
Thm. `thm:phantom_css_interblock_cnot_circuits`, unidirectional part): every unidirectional
logical `CNOT` circuit on `2^a` phantom codeblocks is realized on Hilbert space in physical
`CNOT` depth `2 (2^a - 1)`. -/
theorem exists_physMultiCircuit_of_isBlockUpper {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    (a : ℕ) {X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)}
    (hX : MultiBlock.IsBlockUpper X) :
    ∃ circ : MultiBlock.PhysMultiCircuit (Fin (2 ^ a)) ι, circ.depth = 2 * (2 ^ a - 1) ∧
      circ.unitary * B.multiEncoder (Fin (2 ^ a)) =
        B.multiEncoder (Fin (2 ^ a)) * IsLogicalBasis.logicalPerm (comp _ _ _ _ F2 X) :=
  exists_physMultiCircuit_of_achievable h (MultiBlock.achievable_of_isBlockUpper a X hX)

/-- **Logical permutations on Hilbert space in depth independent of block count**
(arXiv:2601.20927, Remark `remark:phantom_css_interblock_cnot_circuits`, sharpened to `8k`):
every logical permutation across `|β|` phantom codeblocks is realized on Hilbert space in
physical `CNOT` depth `8 k` (`k = |lam|`). -/
theorem exists_physMultiCircuit_of_isLogicalPerm {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    {P : Matrix β β (Matrix lam lam F2)} (hP : MultiBlock.IsLogicalPerm P) :
    ∃ circ : MultiBlock.PhysMultiCircuit β ι, circ.depth = 8 * Fintype.card lam ∧
      circ.unitary * B.multiEncoder β =
        B.multiEncoder β * IsLogicalBasis.logicalPerm (comp β β lam lam F2 P) :=
  exists_physMultiCircuit_of_achievable h (MultiBlock.achievable_of_isLogicalPerm hP)

/-- **General multi-block `CNOT` circuits on Hilbert space up to a logical permutation**
(arXiv:2601.20927, Thm. `thm:phantom_css_interblock_cnot_circuits`): every invertible logical
`CNOT` circuit on `2^a` phantom codeblocks is realized on Hilbert space up to a logical
permutation in physical `CNOT` depth `4 (2^a - 1)`. -/
theorem exists_physMultiCircuit_up_to_perm {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    (a : ℕ) {X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)} (hX : IsUnit X) :
    ∃ (P Y : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2))
      (circ : MultiBlock.PhysMultiCircuit (Fin (2 ^ a)) ι),
      MultiBlock.IsLogicalPerm P ∧ X = P * Y ∧ circ.depth = 4 * (2 ^ a - 1) ∧
      circ.unitary * B.multiEncoder (Fin (2 ^ a)) =
        B.multiEncoder (Fin (2 ^ a)) * IsLogicalBasis.logicalPerm (comp _ _ _ _ F2 Y) := by
  obtain ⟨P, Y, hP, hY, rfl⟩ := MultiBlock.exists_isLogicalPerm_mul_achievable a X hX
  obtain ⟨circ, hd, hu⟩ := exists_physMultiCircuit_of_achievable h hY
  exact ⟨P, Y, circ, hP, rfl, hd, hu⟩

/-- **Exact permutation-free multi-block `CNOT` synthesis on Hilbert space** (arXiv:2601.20927,
Thm. `thm:phantom_css_interblock_cnot_circuits` +
Remark `remark:phantom_css_interblock_cnot_circuits`): every invertible logical `CNOT` circuit on
`2^a` phantom codeblocks is realized **exactly** on the multi-block Hilbert space by an explicit
physical circuit of qubit permutations and `4 (2^a - 1) + 8 k` depth-`1` layers of
pairwise-disjoint physical `CNOT` gates. -/
theorem exists_physMultiCircuit_of_isUnit {B : C.IsLogicalBasis lx lz} (h : B.PhantomIn)
    (a : ℕ) {X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)} (hX : IsUnit X) :
    ∃ circ : MultiBlock.PhysMultiCircuit (Fin (2 ^ a)) ι,
      circ.depth = 4 * (2 ^ a - 1) + 8 * Fintype.card lam ∧
      circ.unitary * B.multiEncoder (Fin (2 ^ a)) =
        B.multiEncoder (Fin (2 ^ a)) * IsLogicalBasis.logicalPerm (comp _ _ _ _ F2 X) :=
  exists_physMultiCircuit_of_achievable h (MultiBlock.achievable_of_isUnit a hX)

end IsLogicalBasis.PhantomIn

end CSSCode
