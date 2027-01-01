/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.LocalCodeGrid
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting

/-!
# Separator bounds: connectivity limits the distance and the rate

No geometry is needed for the Bravyi–Poulin–Terhal argument, only the *connectivity* of the
generators. Fix a generating set `G` of a stabilizer code. Call regions `U`, `V` *unlinked* when
they are disjoint and no generator acts on both (`StabCode.Unlinked`).

**Theorem** (`StabCode.separator_bound`). Let `F_1, …, F_m` be pairwise unlinked regions, each of
fewer than `d` qubits, `d` a lower bound for the distance, and `C` the rest of the qubits. Then
`k ≤ |C|`, and if `k ≥ 1` then `d ≤ |C|`.

The pieces are correctable (fewer than `d` qubits), so their union is correctable
(`StabCode.correctsErasure_biUnion_of_unlinked`, the separated-union lemma for the `0/1`
connectivity metric), and by the cleaning identity all `2 k` logical operators live on `C`.

Applied to a recursive separator decomposition of the connectivity graph (pieces of size `< d`
separated by a set `C` of separators), this is the Baspin–Krishna bound: the distance of a code is
at most the total size of the separators needed to cut its connectivity graph into pieces smaller
than `d`. The simplest case is a single separator (`StabCode.le_of_separator`): if `A` and `B` are
unlinked and `C` covers the rest, then `d ≤ max (|A|, |B|, |C|)` whenever `k ≥ 1`.

Source: N. Baspin and A. Krishna, *Connectivity constrains quantum codes*, Quantum 6, 711 (2022),
arXiv:2106.00765; S. Bravyi, D. Poulin and B. Terhal, Phys. Rev. Lett. 104, 050503 (2010).
-/

namespace StabCode

open LocalCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The connectivity metric of a set of generators: `0` between two qubits acted on by a common
generator (and on the diagonal), `1` otherwise. -/
noncomputable def genDist (G : Set (Pauli ι)) (p q : ι) : ℕ :=
  open scoped Classical in if p = q ∨ ∃ g ∈ G, p ∈ g.support ∧ q ∈ g.support then 0 else 1

theorem genDist_self (G : Set (Pauli ι)) (p : ι) : genDist G p p = 0 := by
  simp [genDist]

/-- Two regions are unlinked by `G` when they are disjoint and no element of `G` acts on both. -/
def Unlinked (G : Set (Pauli ι)) (U V : Finset ι) : Prop :=
  ∀ p ∈ U, ∀ q ∈ V, p ≠ q ∧ ∀ g ∈ G, ¬ (p ∈ g.support ∧ q ∈ g.support)

theorem Unlinked.isSeparated {G : Set (Pauli ι)} {U V : Finset ι} (h : Unlinked G U V) :
    IsSeparated (genDist G) 1 U V := by
  intro p hp q hq
  obtain ⟨hpq, hg⟩ := h p hp q hq
  have : ¬ (p = q ∨ ∃ g ∈ G, p ∈ g.support ∧ q ∈ g.support) := by
    rintro (h | ⟨g, hgG, hgpq⟩)
    · exact hpq h
    · exact hg g hgG hgpq
  unfold genDist
  split_ifs
  omega

theorem isLocal_genDist {S : StabCode ι} {G : Set (Pauli ι)}
    (hG : Subgroup.closure G = S.toSubgroup) : IsLocal (genDist G) 1 S := by
  refine ⟨G, hG, fun g hg p hp q hq => ?_⟩
  have : p = q ∨ ∃ g ∈ G, p ∈ g.support ∧ q ∈ g.support := Or.inr ⟨g, hg, hp, hq⟩
  unfold genDist
  split_ifs
  omega

variable {S : StabCode ι} {G : Set (Pauli ι)}

/-- **Unlinked union lemma.** The union of pairwise unlinked correctable regions is correctable. -/
theorem correctsErasure_biUnion_of_unlinked (hG : Subgroup.closure G = S.toSubgroup)
    {α : Type*} (I : Finset α) (F : α → Finset ι) (hcorr : ∀ i ∈ I, S.CorrectsErasure (F i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Unlinked G (F i) (F j)) :
    S.CorrectsErasure (I.biUnion F) :=
  correctsErasure_biUnion_of_separated (genDist_self G) (isLocal_genDist hG) le_rfl I F hcorr
    fun i hi j hj hij => (hsep i hi j hj hij).isSeparated

/-- **Separator bound.** If the pairwise unlinked regions `F i` (`i ∈ I`) each have fewer than `d`
qubits, `d` a lower bound for the distance, then all logical operators live on the rest `C` of the
qubits: `k ≤ |C|`, and `d ≤ |C|` if `k ≥ 1`. -/
theorem separator_bound (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ} (hd : S.DistGE d)
    {α : Type*} (I : Finset α) (F : α → Finset ι) (hsmall : ∀ i ∈ I, (F i).card < d)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Unlinked G (F i) (F j)) :
    S.numLogical ≤ (I.biUnion F)ᶜ.card ∧ (0 < S.numLogical → d ≤ (I.biUnion F)ᶜ.card) := by
  have hA : S.CorrectsErasure (I.biUnion F) :=
    correctsErasure_biUnion_of_unlinked hG I F
      (fun i hi => correctsErasure_of_card_lt hd (hsmall i hi)) hsep
  refine ⟨S.numLogical_le_card_compl_of_correctsErasure hA, fun hk => ?_⟩
  by_contra hlt
  push Not at hlt
  have := S.numLogical_eq_zero_of_correctsErasure_compl hA (correctsErasure_of_card_lt hd hlt)
  omega

omit [DecidableEq ι] in
/-- **One separator.** If `A` and `B` are unlinked and every qubit lies in `A`, `B` or `C`, a code
encoding a qubit has `d ≤ |A|`, `d ≤ |B|` or `d ≤ |C|`. -/
theorem le_of_separator (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ} (hd : S.DistGE d)
    (hk : 0 < S.numLogical) {A B C : Finset ι} (hAB : Unlinked G A B)
    (hcover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C) :
    d ≤ A.card ∨ d ≤ B.card ∨ d ≤ C.card := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hA, hB, hC⟩ := h
  have hsep := separator_bound (S := S) hG hd (Finset.univ : Finset (Fin 2))
    (fun i => if i = 0 then A else B) (fun i _ => by fin_cases i <;> simpa) (by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hAB
      · intro p hp q hq
        obtain ⟨hpq, hg⟩ := hAB q (by simpa using hq) p (by simpa using hp)
        exact ⟨fun h => hpq h.symm, fun g hgG h => hg g hgG ⟨h.2, h.1⟩⟩
      · exact absurd rfl hij)
  have hsub : (Finset.univ.biUnion fun i : Fin 2 => if i = 0 then A else B)ᶜ ⊆ C := by
    intro p hp
    rw [Finset.mem_compl, Finset.mem_biUnion] at hp
    rcases hcover p with h | h | h
    · exact absurd ⟨0, Finset.mem_univ _, by simpa using h⟩ hp
    · exact absurd ⟨1, Finset.mem_univ _, by simpa using h⟩ hp
    · exact h
  have := (hsep.2 hk).trans (Finset.card_le_card hsub)
  omega

omit [DecidableEq ι] in
/-- **One separator, rate.** If `A` and `B` are unlinked, each of fewer than `d` qubits, and every
qubit lies in `A`, `B` or `C`, then `k ≤ |C|`. -/
theorem numLogical_le_of_separator (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ}
    (hd : S.DistGE d) {A B C : Finset ι} (hAB : Unlinked G A B) (hA : A.card < d)
    (hB : B.card < d) (hcover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C) : S.numLogical ≤ C.card := by
  classical
  have hU : S.CorrectsErasure (A ∪ B) := by
    have := correctsErasure_biUnion_of_unlinked (S := S) hG (Finset.univ : Finset (Fin 2))
      (fun i => if i = 0 then A else B)
      (fun i _ => by
        fin_cases i
        · simpa using correctsErasure_of_card_lt hd hA
        · simpa using correctsErasure_of_card_lt hd hB) (by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa using hAB
        · intro p hp q hq
          obtain ⟨hpq, hg⟩ := hAB q (by simpa using hq) p (by simpa using hp)
          exact ⟨fun h => hpq h.symm, fun g hgG h => hg g hgG ⟨h.2, h.1⟩⟩
        · exact absurd rfl hij)
    refine correctsErasure_of_subset (fun p hp => ?_) this
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨0, Finset.mem_univ _, by simpa using h⟩
    · exact ⟨1, Finset.mem_univ _, by simpa using h⟩
  refine (S.numLogical_le_card_compl_of_correctsErasure hU).trans (Finset.card_le_card ?_)
  intro p hp
  rw [Finset.mem_compl, Finset.mem_union, not_or] at hp
  rcases hcover p with h | h | h
  · exact absurd h hp.1
  · exact absurd h hp.2
  · exact h

end StabCode
