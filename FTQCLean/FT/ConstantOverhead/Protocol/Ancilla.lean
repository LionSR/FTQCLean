/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.BlockPair
import FTQCLean.FT.Counting.Peierls.BadFamily

/-!
# Ancilla blocks prepared by a concatenated code and unencoding

In Gottesman's constant-overhead scheme the encoded ancilla blocks that carry the teleported gates
are prepared by simulating a (non-fault-tolerant) encoding circuit of the LDPC code
fault-tolerantly inside a concatenated code, and then decoding the concatenated code level by
level, separately for every physical qubit of the LDPC block (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502 and Figure `fig:FTprep`; Fawzi–Grospellier–Leverrier,
`arXiv:1808.03821`, Lemma 5 (`lem:concat`, line 477)). The result is the ideal state up to a
local stochastic error of rate `O(p)` from the unencoding step, except on a logical failure
event of the concatenated computation, whose probability is made small by the choice of level.

This file states the quality of a supplied ancilla pair (`CircuitMemory.AncillaQuality`) and the
unencoding step as an interface at the level of Pauli errors of the output block; the Steane
unencoding tower of `FT/Tower/Unencode*.lean` constructs it.

## Main definitions

* `CircuitMemory.AncillaQuality`: the residual of an ancilla pair is supported, up to an element
  of the stabilizer subspace of the pair, in a random region with a local stochastic law, except
  with a given probability.
* `CircuitMemory.UnencodeGadget`: for every output qubit, a set of locations (the gadget that
  unencodes that qubit) and a bad family of sets of its own locations; the location sets of
  different qubits are disjoint.
* `CircuitMemory.UnencodeGadget.region`: the output qubits whose gadget contains a bad set of a
  fault set.
* `CircuitMemory.UnencodeGadget.restrict`: an unencoding gadget carried along embeddings of the
  locations and of the output qubits.

## Main statements

* `CircuitMemory.UnencodeGadget.region_mono`: the bad region grows with the fault path.
* `CircuitMemory.UnencodeGadget.mem_region_restrict`: the bad region of a carried gadget.
* `CircuitMemory.UnencodeGadget.isLocalStochasticSet_region`: if the faults have a local
  stochastic law of rate `p ≥ 0` and the enumerator of the bad family of every qubit at rate `p`
  is at most `c p`, the bad region has a local stochastic law of rate `c p`. No independence is
  used: the bad sets of distinct qubits are disjoint, so the event that a set `A` of qubits is
  bad is witnessed by the union of disjoint bad sets, whose enumerator is the product of the
  enumerators (He–Nguyen–Pattison, `2508.08246v2`, Proposition 2.8).
-/

open Finset Matrix

namespace CircuitMemory

open SmallSetFlip

/-! ## Supplied ancilla blocks -/

section Quality

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

open Classical in
/-- **The quality of a supplied ancilla block pair** (Gottesman `1310.2984v3`, Section 6,
lines 441–502): the region `J` of the disjoint union of the two blocks has a local stochastic
law of rate `b` (on the probability space of all errors, no independence assumed), and the
residual `A` of the pair fails to be supported in `J`, up to an element of the stabilizer
subspace `Sp` of the pair, with probability at most `δ`. The subspace `Sp` is that of the ideal
ancilla state, which may contain logical operators of each block, such as `Z̄ ⊗ Z̄` for the
encoded Bell pair (`graphStab`). -/
structure AncillaQuality {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (Sp : Submodule F2 (Q ⊕ Q → F2))
    (A : Ω → Q ⊕ Q → F2) (J : Ω → Finset (Q ⊕ Q)) (b δ : ℝ) : Prop where
  /-- The region of the pair has a local stochastic law of rate `b`. -/
  region : IsLocalStochasticSet w J b
  /-- The residual fails to be supported in its region modulo `Sp` with probability at most
  `δ`. -/
  fail_le : ∑ ω with ¬ IsSupportedMod Sp (A ω) (J ω), w ω ≤ δ

end Quality

/-! ## The unencoding gadget -/

/-- **An unencoding gadget** with locations `Λ` and output qubits `Q` (Gottesman `1310.2984v3`,
Section 6, lines 449–502: every physical qubit of the prepared block is decoded from its own
block of the concatenated code). Every output qubit `q` has its own set of locations `loc q`,
and a bad family `bad q` of sets of those locations: the output error on `q` can be nonzero only
if a member of `bad q` is faulty. Distinct qubits have disjoint location sets. -/
structure UnencodeGadget (Λ Q : Type*) where
  /-- The locations of the gadget that unencodes the qubit `q`. -/
  loc : Q → Finset Λ
  /-- The bad family of the gadget that unencodes the qubit `q`. -/
  bad : Q → BadFamily Λ
  /-- The bad sets of `q` lie in the locations of `q`. -/
  bad_subset : ∀ q, ∀ f ∈ bad q, f ⊆ loc q
  /-- Distinct qubits have disjoint location sets. -/
  disjoint : ∀ q q', q ≠ q' → Disjoint (loc q) (loc q')

namespace UnencodeGadget

variable {Λ Q : Type*} (U : UnencodeGadget Λ Q)

/-- The bad sets of distinct qubits are disjoint. -/
theorem disjoint_bad {q q' : Q} (h : q ≠ q') {f g : Finset Λ} (hf : f ∈ U.bad q)
    (hg : g ∈ U.bad q') : Disjoint f g :=
  Disjoint.mono (U.bad_subset q f hf) (U.bad_subset q' g hg) (U.disjoint q q' h)

variable [DecidableEq Λ] [Fintype Q] [DecidableEq Q]

/-- **The bad region** of a fault set `Φ`: the output qubits whose gadget contains a faulty bad
set. -/
def region (Φ : Finset Λ) : Finset Q := univ.filter fun q ↦ ¬ (U.bad q).Avoiding Φ

/-- **The bad region of local stochastic faults is local stochastic** at rate `c p`, when the
enumerator of the bad family of every qubit at rate `p` is at most `c p` (Gottesman
`1310.2984v3`, Section 6, line 455: "a physical error rate per physical qubit … bounded by some
constant value"; FGL `1808.03821`, Lemma 5). The proof uses only the disjointness of the bad
sets of distinct qubits: `A ⊆ region Φ` means that `Φ` contains a member of the substituted
family `{A}.comp bad`, whose enumerator is at most `∏_{q ∈ A}` of the enumerators
(He–Nguyen–Pattison `2508.08246v2`, Proposition 2.8). -/
theorem isLocalStochasticSet_region {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {F : Ω → Finset Λ} {p c : ℝ} (hp : 0 ≤ p)
    (hF : IsLocalStochasticSet w F p)
    (henum : ∀ q, (U.bad q).enumerator (fun _ ↦ p) ≤ c * p) :
    IsLocalStochasticSet w (fun ω ↦ U.region (F ω)) (c * p) := by
  classical
  intro A
  set 𝒮 : BadFamily Λ := ({A} : BadFamily Q).comp U.bad with h𝒮
  have hev : ∀ ω, A ⊆ U.region (F ω) → ∃ S ∈ 𝒮, S ⊆ F ω := by
    intro ω h
    refine (BadFamily.not_avoiding_iff 𝒮 (F ω)).1 fun hav ↦ ?_
    rw [h𝒮, BadFamily.avoiding_comp_iff] at hav
    exact hav A (mem_singleton_self A) h
  have hen0 : ∀ q, 0 ≤ (U.bad q).enumerator (fun _ ↦ p) :=
    fun q ↦ BadFamily.enumerator_nonneg _ fun _ ↦ hp
  calc ∑ ω with A ⊆ U.region (F ω), w ω
      ≤ ∑ ω ∈ 𝒮.biUnion (fun S ↦ univ.filter fun ω ↦ S ⊆ F ω), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦ hw0 ω
        obtain ⟨S, hS, hSF⟩ := hev ω (mem_filter.1 hω).2
        exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, hSF⟩⟩
    _ ≤ ∑ S ∈ 𝒮, ∑ ω with S ⊆ F ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ S ∈ 𝒮, ∏ _ ∈ S, p := sum_le_sum fun S _ ↦ by rw [prod_const]; exact hF S
    _ ≤ ({A} : BadFamily Q).enumerator fun q ↦ (U.bad q).enumerator fun _ ↦ p :=
        BadFamily.enumerator_comp_le _ _ (fun _ ↦ hp)
          fun _ _ h _ hf _ hg ↦ U.disjoint_bad h hf hg
    _ = ∏ q ∈ A, (U.bad q).enumerator fun _ ↦ p := BadFamily.enumerator_singleton _ _
    _ ≤ ∏ _ ∈ A, c * p := prod_le_prod₀ (fun q _ ↦ hen0 q) fun q _ ↦ henum q
    _ = (c * p) ^ #A := prod_const _

end UnencodeGadget

namespace UnencodeGadget

/-! ### Monotonicity, and gadgets carried along embeddings -/

variable {Λ Λ' O O' : Type*}

/-- **The bad region of an unencoding gadget grows with the fault path.** -/
theorem region_mono [DecidableEq Λ] [Fintype O] (U : UnencodeGadget Λ O) {Φ Ψ : Finset Λ}
    (h : Φ ⊆ Ψ) : U.region Φ ⊆ U.region Ψ :=
  fun _ ho => mem_filter.2 ⟨mem_univ _, fun hA => (mem_filter.1 ho).2 (hA.mono h)⟩

/-- **An unencoding gadget carried along embeddings**: for an embedding `e` of the locations and
an embedding `f` of the output qubits, the output qubit `o` gets the locations and the bad family
of `f o`, carried along `e`. -/
def restrict (U : UnencodeGadget Λ O) (e : Λ ↪ Λ') (f : O' ↪ O) : UnencodeGadget Λ' O' where
  loc o := (U.loc (f o)).map e
  bad o := (U.bad (f o)).map (Finset.mapEmbedding e).toEmbedding
  bad_subset o g hg := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.1 hg
    exact Finset.map_subset_map.2 (U.bad_subset (f o) S hS)
  disjoint o o' h := (Finset.disjoint_map e).2 (U.disjoint (f o) (f o') (f.injective.ne h))

/-- The bad family of a carried gadget has the enumerator of the original one. -/
theorem enumerator_bad_restrict (U : UnencodeGadget Λ O) (e : Λ ↪ Λ') (f : O' ↪ O) (o : O')
    (p : Λ' → ℝ) : ((U.restrict e f).bad o).enumerator p = (U.bad (f o)).enumerator (p ∘ e) := by
  simp only [restrict, BadFamily.enumerator, Finset.sum_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, Finset.prod_map, Function.comp_apply]

/-- **The bad region of a carried gadget**: `o` is in it exactly when `f o` is in the bad region
of the original gadget for the locations that `e` sends into the fault path. -/
theorem mem_region_restrict [DecidableEq Λ] [DecidableEq Λ'] [Fintype O] [Fintype O']
    (U : UnencodeGadget Λ O) (e : Λ ↪ Λ') (f : O' ↪ O)
    (Φ : Finset Λ') (o : O') :
    o ∈ (U.restrict e f).region Φ ↔ f o ∈ U.region (Φ.preimage e e.injective.injOn) := by
  simp only [region, mem_filter, mem_univ, true_and, BadFamily.not_avoiding_iff]
  constructor
  · rintro ⟨g, hg, hgΦ⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.1 hg
    exact ⟨S, hS, fun x hx => mem_preimage.2 (hgΦ (Finset.mem_map_of_mem e hx))⟩
  · rintro ⟨S, hS, hSΦ⟩
    refine ⟨S.map e, Finset.mem_map_of_mem _ hS, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact mem_preimage.1 (hSΦ hx)

end UnencodeGadget

end CircuitMemory
