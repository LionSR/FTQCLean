/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistFine
import FTQCSkel.FT.Hamiltonian.DistGlue
import FTQCLean.FT.Hamiltonian.DistanceSupport

/-!
# The factories output `|T⟩` in every good slice

The good part of a slice of the scheduled tower of the composite circuit is a combination of
fault runs on good fault paths, tensored with bath vectors. Their decoded Gram forms are those of
the level `0`, with operators on the bad leaves of each run (`QHam.gram_leaf_jlevelW`). Neither
bad leaf set contains a malignant set of a factory.

So on every branch whose factory flags are read from its own record, every factory outputs
`|T⟩` (the field `output` of a factory, Section 13.4). Take the logical records that share the
factory part of the slice. On these records, the decoded law of the good part is the consumer's
law under the flags of the slice, times a weight. This is the factorization that the gluing
lemma `QHam.statDist_le_of_qlaw` needs.

## Main definitions

* `QHam.goodW A M F n Ω`: no malignant set of the composite lies in the level-`0` bad set of `Ω`.
* `QHam.NoMal F S`: the set `S` of raw magic qubits contains no malignant set of any factory.

## Main statements

* `QHam.exists_qlaw_factor`: the factorization of the slices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Sections 13.4-13.5 (distillation, malignant sets).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

section Span

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Gram form on a set of outcomes gives the operator form there**: if every pair of vectors
of `S` has a Gram form proportional to `P` on the outcomes of `T`, then on `T` every vector in
the span of the `ξ ⊗ h`, `ξ ∈ S`, has an outcome distribution proportional to `P`. -/
theorem factor_of_gram_on {Out : Type} [DecidableEq Out] (f : X → Out) {P : Out → ℝ}
    (T : Set Out) {S : Set (X → ℂ)}
    (hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o ∈ T, gramQ f ξ ξ' o = c * P o)
    {v : StateSp X H} (hv : v ∈ Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h}) :
    ∃ κ : ℝ, ∀ o ∈ T, outDistQ f v o = κ * P o := by
  obtain ⟨n, ξ, h, hξ, rfl⟩ := exists_sum_tensV hv
  have hc : ∀ i j, ∃ c : ℂ, ∀ o ∈ T, gramQ f (ξ i) (ξ j) o = c * P o := fun i j =>
    hS _ (hξ i) _ (hξ j)
  choose c hc using hc
  refine ⟨(∑ i, ∑ j, inner ℂ (h i) (h j) * c i j).re, fun o ho => ?_⟩
  have e' : ((outDistQ f (∑ i, tensV (ξ i) (h i)) o : ℝ) : ℂ) =
      (∑ i, ∑ j, inner ℂ (h i) (h j) * c i j) * (P o : ℂ) := by
    rw [outDistQ_sum_tensV, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [hc i j o ho]; ring
  have := congrArg Complex.re e'
  rwa [Complex.ofReal_re, Complex.re_mul_ofReal] at this

end Span

section Model

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

-- SKEL unit=g15.dist_factor size=M route=as HamModel.W_mem_runSpan with runF from cfgOf φ
/-- **The fault-path operator of `Ω` from any register state**: from `vec 0 φ h₀` it gives a
combination of fault runs on `Ω` from the configuration with register `φ`, tensored with bath
vectors. -/
theorem HamModel.W_mem_runSpanF {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)
    (Ω : Finset D.L) (φ : (D.Q → F2) → ℂ) (h₀ : H) :
    M.W Ω (vec 0 φ h₀) ∈ QRead.runSpanF D Ω (QRead.cfgOf φ) D.prog := by
  sorry

end Model

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The good fault paths of the level `n`**: no malignant set of the composite (a location other
than an input wait, or a malignant set of leaves of a factory) lies in the level-`0` bad set. -/
def goodW (n : ℕ) (Ω : Finset (lvn A M F n).B.L) : Prop :=
  ¬ ∃ S ∈ malSet A M F, S ⊆ jbadToW (compMagic A M F) n Ω

noncomputable instance (n : ℕ) : DecidablePred (goodW A M F n) := Classical.decPred _

/-- **A set of raw magic qubits without malignant set**: for every magic qubit `r` of the
consumer, the leaves of its factory in the set contain no malignant set of the factory. -/
def NoMal (S : Finset (Rm × F.Lv)) : Prop :=
  ∀ r, ∀ T ∈ F.mal, ¬ ∀ v ∈ T, (r, v) ∈ S

/-- The level-`0` bad set of a good fault path consists of leaves. -/
theorem jbadToW_subset_leafW {n : ℕ} {Ω : Finset (lvn A M F n).B.L}
    (hΩ : goodW A M F n Ω) : jbadToW (compMagic A M F) n Ω ⊆ leafW A M F := by
  intro l hl
  rcases l with x | l
  · exact mem_image_of_mem _ (mem_univ x)
  · exact absurd ⟨{Sum.inr l}, mem_union_left _ (mem_image_of_mem _ (mem_univ l)),
      singleton_subset_iff.mpr hl⟩ hΩ

/-- The bad leaves of a good fault path contain no malignant set of a factory. -/
theorem noMal_leafBad {n : ℕ} {Ω : Finset (lvn A M F n).B.L}
    (hΩ : goodW A M F n Ω) : NoMal F (leafBad A M F n Ω) := by
  classical
  intro r T hT hall
  refine hΩ ⟨_, mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, mem_image_of_mem _ hT⟩), ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact (mem_filter.mp (hall v hv)).2

/-- **The consumer's Kraus operator of the branch `mc` under the flags of `f`.** -/
noncomputable def consKf (f mc : A.C.L → Bool) : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had f) (A.ph f) A.C.dg 0 A.C.prog mc

-- SKEL unit=g15.dist_factor size=M route=as comp_branch, factory flags from κ = record of m (hκ)
/-- **A branch of a slice of the composite**: with the flags of a record `κ` whose factory part
is the record of the branch `m`, the factories act on their own records, then the consumer acts
with the flags of the consumer's part of `κ`. -/
theorem comp_branch_slice (κ m : (Rm × F.L) ⊕ A.C.L → Bool)
    (hκ : ∀ rl, κ (.inl rl) = qrec (compC A M F).basis 0 (compProg A M F) m (.inl rl))
    (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    skprod (compC A M F).basis (compHad A F κ) (compPh A F κ) (compC A M F).dg 0
        (compProg A M F) m *ᵥ ψ =
      liftM Sum.inl (consKf A (κ ∘ Sum.inr) (m ∘ Sum.inr)) *ᵥ
        facState A M F (fun rl => m (.inl rl)) ψ := by
  sorry

-- SKEL unit=g15.dist_factor size=L route=branches of gE; comp_branch_slice; Fac.output per branch
/-- **Leaf faults do not change the consumer's law in a slice.** Let `X` and `Y` act on sets of
raw magic qubits without malignant set. On the logical records with the factory part of `κ'`,
the ideal level-`0` effect in the slice `κ'`, between `X |T⟩^{⊗}` and `Y |T⟩^{⊗}`, is the
consumer's law under the flags of `κ'` times a constant. -/
theorem leaf_factor (κ' : (compW A M F).C.L → Bool) {S₁ S₂ : Finset (Rm × F.Lv)}
    (hS₁ : NoMal F S₁) (hS₂ : NoMal F S₂) {X Y : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ}
    (hX : IsLocalMat S₁ X) (hY : IsLocalMat S₂ Y) :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      star (X *ᵥ tT) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y *ᵥ tT)) =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- SKEL unit=g15.dist_factor size=M route=W_mem_runSpanF; factor_of_gram_on; gram_leaf_jlevelW
/-- **The factorization of the good slices** (Lemma 15.7 with the factories). For a model with
feed-forward of the level `n` and a bath state `h₀`, consider the good part of every slice `κ'`,
started from perfect `|T⟩` states. On the logical records with the factory part of `κ'`, its
decoded law is the consumer's law under the flags of `κ'` times a weight. -/
theorem exists_qlaw_factor (n : ℕ) {k : ℕ} (Mh : FFHamModel (lvn A M F n) H k) (h₀ : H)
    (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodW A M F n) (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  sorry

end Factor

end QHam
